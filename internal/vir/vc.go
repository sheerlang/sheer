package vir

import (
	"fmt"
	"math/big"
	"slices"
	"strings"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/sir"
)

// recordedMapOp tracks a Map.insert or Map.remove operation in a VC for Z3 frame lemmas.
type recordedMapOp struct {
	kind  string // "insert" or "remove"
	entry *TypeEntry
	m1    Expr
	m2    Expr
	key   Expr
	val   Expr // valid for "insert"
	guard Expr // optional path condition (invalid = unconditional)
}

// recordedSetOp tracks a Set.insert or Set.remove operation in a VC for frame lemmas.
type recordedSetOp struct {
	kind  string // "insert" or "remove"
	entry *TypeEntry
	s1    Expr
	s2    Expr
	elem  Expr
	guard Expr // optional path condition (invalid = unconditional)
}

// recordedSameOp tracks an opaque Set.sameElements or Map.sameEntries call.
type recordedSameOp struct {
	isMap bool
	entry *TypeEntry
	a     Expr
	b     Expr
	call  Expr
}

// trackedTerm associates a lowered VIR expression with its semantic type and
// whether it carries ParamInv (includes <= MaxInt32 length bounds) or only StructuralInv.
type trackedTerm struct {
	expr    Expr
	typ     sir.Type
	isParam bool
}

// vcBuildInput bundles everything needed by buildVC to finalize a VC into SMT-LIB2.
type vcBuildInput struct {
	id                       string
	kind                     VCKind
	polarity                 VCPolarity
	module                   string
	pkgName                  string
	isDependency             bool
	declName                 string
	file                     string
	span                     cst.Span
	message                  string
	clause                   *cst.ContractClause
	decls                    []SymDecl
	hyps                     []Expr
	goal                     Expr
	witnessSyms              []WitnessSym
	tracked                  []trackedTerm
	mapOps                   []recordedMapOp
	setOps                   []recordedSetOp
	sameOps                  []recordedSameOp
	invBuilder               func(term Expr, t sir.Type, isParam bool, truncated *bool) []Expr
	hasTruncatedRecursiveInv bool
	env                      *progEnv
}

// finalizeVC runs M5 quantifier Skolemization, P0-4/M2/Map-frame ground instantiation,
// M3 vacuity exactness classification + capped retry generation, and SMT-LIB2 serialization.
func finalizeVC(in vcBuildInput) *VC {
	reg := in.env.reg
	// Ensure inhabitation / NeedsBottom is up-to-date before generating bottom exclusions.
	reg.FinalizeInhabitation()

	decls := make([]SymDecl, len(in.decls))
	copy(decls, in.decls)
	declSet := make(map[string]bool, len(decls))
	for _, d := range decls {
		declSet[d.Name] = true
	}

	addDecl := func(name, sort string, typ sir.Type) {
		if !declSet[name] {
			declSet[name] = true
			decls = append(decls, SymDecl{Name: name, Sort: sort, Type: typ})
		}
	}

	hyps := make([]Expr, 0, len(in.hyps)+16)
	for _, h := range in.hyps {
		if h.IsValid() {
			hyps = append(hyps, Fold(h))
		}
	}

	goal := in.goal
	if goal.IsValid() {
		goal = Fold(goal)
	}

	tracked := make([]trackedTerm, 0, len(in.tracked)+16)
	tracked = append(tracked, in.tracked...)
	skCounter := 0

	// Helper to get sequence expression for a List or Set.
	seqOfColl := func(coll Expr, collType sir.Type) (Expr, *TypeEntry, bool) {
		if elemT, ok := sir.IsListType(collType); ok {
			return coll, reg.Register(elemT, in.env.lookupType), false
		}
		if elemT, ok := sir.IsSetType(collType); ok {
			setEntry := reg.Register(collType, in.env.lookupType)
			return CallExpr(setEntry.SetSeqSel, nil, coll), reg.Register(elemT, in.env.lookupType), true
		}
		return coll, nil, false
	}

	// Skolemize an existential assertion (or negated universal goal) per M5.
	var skolemizePositive func(e Expr, out *[]Expr)
	skolemizePositive = func(e Expr, out *[]Expr) {
		e = Fold(e)
		switch {
		case e.Kind == ExprCall && e.Op == "and":
			for _, a := range e.Args {
				skolemizePositive(a, out)
			}
		case e.Kind == ExprCall && e.Op == "not" && len(e.Args) == 1:
			inner := e.Args[0]
			switch {
			case inner.Kind == ExprForall:
				// !(forall x in D => P) === exists x in D, !P -> Skolemize!
				skName := fmt.Sprintf("__sk_%d", skCounter)
				skCounter++
				addDecl(skName, "Int", sir.TypeInt32)
				skSym := SymExpr(skName, sir.TypeInt32)
				if inner.QIsRange {
					lo := IntExpr(0)
					if inner.QLo != nil {
						lo = *inner.QLo
					}
					hi := IntExpr(0)
					if inner.QHi != nil {
						hi = *inner.QHi
					}
					*out = append(*out, Le(lo, skSym), Lt(skSym, hi))
					if inner.Body != nil {
						inst := SubstExpr(*inner.Body, inner.QVar, skSym)
						skolemizePositive(Not(inst), out)
					}
				} else if inner.QColl != nil {
					seqExpr, elemEntry, _ := seqOfColl(*inner.QColl, inner.QCollType)
					*out = append(*out, Le(IntExpr(0), skSym), Lt(skSym, SeqLen(seqExpr)))
					nthExpr := SeqNth(seqExpr, skSym, inner.QElemType)
					if elemEntry != nil {
						isParam := isTrackedAsParam(*inner.QColl, tracked)
						tracked = append(tracked, trackedTerm{expr: nthExpr, typ: inner.QElemType, isParam: isParam})
					}
					if inner.Body != nil {
						inst := SubstExpr(*inner.Body, inner.QVar, nthExpr)
						skolemizePositive(Not(inst), out)
					}
				}
			case inner.Kind == ExprCall && inner.Op == "=>" && len(inner.Args) == 2:
				// !(A => B) === A /\ !B
				skolemizePositive(inner.Args[0], out)
				skolemizePositive(Not(inner.Args[1]), out)
			case inner.Kind == ExprCall && inner.Op == "or":
				// !(A \/ B) === !A /\ !B
				for _, a := range inner.Args {
					skolemizePositive(Not(a), out)
				}
			case inner.Kind == ExprCall && inner.Op == "not" && len(inner.Args) == 1:
				skolemizePositive(inner.Args[0], out)
			default:
				*out = append(*out, e)
			}
		case e.Kind == ExprExists:
			// exists x in D, P -> Skolemize!
			skName := fmt.Sprintf("__sk_%d", skCounter)
			skCounter++
			addDecl(skName, "Int", sir.TypeInt32)
			skSym := SymExpr(skName, sir.TypeInt32)
			if e.QIsRange {
				lo := IntExpr(0)
				if e.QLo != nil {
					lo = *e.QLo
				}
				hi := IntExpr(0)
				if e.QHi != nil {
					hi = *e.QHi
				}
				*out = append(*out, Le(lo, skSym), Lt(skSym, hi))
				if e.Body != nil {
					inst := SubstExpr(*e.Body, e.QVar, skSym)
					skolemizePositive(inst, out)
				}
			} else if e.QColl != nil {
				seqExpr, elemEntry, _ := seqOfColl(*e.QColl, e.QCollType)
				*out = append(*out, Le(IntExpr(0), skSym), Lt(skSym, SeqLen(seqExpr)))
				nthExpr := SeqNth(seqExpr, skSym, e.QElemType)
				if elemEntry != nil {
					isParam := isTrackedAsParam(*e.QColl, tracked)
					tracked = append(tracked, trackedTerm{expr: nthExpr, typ: e.QElemType, isParam: isParam})
				}
				if e.Body != nil {
					inst := SubstExpr(*e.Body, e.QVar, nthExpr)
					skolemizePositive(inst, out)
				}
			}
		default:
			*out = append(*out, e)
		}
	}

	// Build working assertion list.
	var assertions []Expr
	for _, h := range hyps {
		skolemizePositive(h, &assertions)
	}
	if in.polarity == VCPolarityUnsat && goal.IsValid() {
		skolemizePositive(Not(goal), &assertions)
	}

	// Emit StructuralInv / ParamInv for any newly added Skolemized tracked terms.
	invTruncated := in.hasTruncatedRecursiveInv
	if in.invBuilder != nil {
		for i := len(in.tracked); i < len(tracked); i++ {
			t := tracked[i]
			invs := in.invBuilder(t.expr, t.typ, t.isParam, &invTruncated)
			for _, inv := range invs {
				assertions = append(assertions, Fold(inv))
			}
		}
	}

	// Save base Skolemized assertions BEFORE adding ground seq.nth lemmas so
	// M3's CappedRetryScript can replace symbolic collections cleanly without seq.nth blowup.
	baseAssertions := append([]Expr(nil), assertions...)

	// -------------------------------------------------------------------------
	// Ground Term Harvesting & Quantifier-Free Ground Instantiation (P0-4, M2, M5)
	// -------------------------------------------------------------------------
	extraLemmas := buildGroundLemmas(in.env, decls, assertions, tracked, in.mapOps, in.setOps, in.sameOps, in.invBuilder, &invTruncated)
	for _, l := range extraLemmas {
		fl := Fold(l)
		if fl.IsValid() && !(fl.Kind == ExprBool && fl.BoolVal) {
			assertions = append(assertions, fl)
		}
	}

	// Emit SMT-LIB2 script (inside push/pop).
	setSeqAcc := func(t sir.Type) string {
		e := reg.Register(t, in.env.lookupType)
		return e.SetSeqSel
	}

	script := formatVCScript(decls, assertions, setSeqAcc)

	vc := &VC{
		ID:           in.id,
		Kind:         in.kind,
		Polarity:     in.polarity,
		Module:       in.module,
		Package:      in.pkgName,
		IsDependency: in.isDependency,
		DeclName:     in.declName,
		File:        in.file,
		Span:        in.span,
		Message:     in.message,
		Clause:      in.clause,
		Decls:       decls,
		Hypotheses:  hyps,
		Goal:        goal,
		WitnessSyms: in.witnessSyms,
		Script:      script,
	}

	// -------------------------------------------------------------------------
	// M3: VC-VACUITY ExactForSat / ExactUnderCap / CappedRetryScript
	// -------------------------------------------------------------------------
	if in.polarity == VCPolaritySat {
		computeVacuityExactnessAndRetry(vc, in, decls, baseAssertions, setSeqAcc, invTruncated)
	}

	return vc
}

func isTrackedAsParam(coll Expr, tracked []trackedTerm) bool {
	collSMT := coll.SMT()
	for _, t := range tracked {
		if t.isParam && t.expr.SMT() == collSMT {
			return true
		}
	}
	return false
}

func formatVCScript(decls []SymDecl, assertions []Expr, setSeqAcc func(sir.Type) string) string {
	var b strings.Builder
	for _, d := range decls {
		fmt.Fprintf(&b, "(declare-const %s %s)\n", d.Name, d.Sort)
	}
	seen := make(map[string]bool, len(assertions))
	for _, a := range assertions {
		if !a.IsValid() {
			continue
		}
		if a.Kind == ExprBool && a.BoolVal {
			continue
		}
		s := a.SMTWithSeqAccessor(setSeqAcc)
		if seen[s] {
			continue
		}
		seen[s] = true
		fmt.Fprintf(&b, "(assert %s)\n", s)
	}
	return b.String()
}

// -----------------------------------------------------------------------------
// Ground Lemmas: Element Invariants, Uniqueness, Z3 Map.insert Frame, M2 sameEntries
// -----------------------------------------------------------------------------

type groundColl struct {
	expr    Expr
	typ     sir.Type
	entry   *TypeEntry
	isParam bool
	smt     string
}

type groundTerm struct {
	expr Expr
	sort string
	smt  string
}

func buildGroundLemmas(
	env *progEnv,
	decls []SymDecl,
	assertions []Expr,
	tracked []trackedTerm,
	mapOps []recordedMapOp,
	setOps []recordedSetOp,
	sameOps []recordedSameOp,
	invBuilder func(term Expr, t sir.Type, isParam bool, truncated *bool) []Expr,
	invTruncated *bool,
) []Expr {
	reg := env.reg
	var lemmas []Expr

	// Collect ground collections, indices, typed ground terms, trim calls, fmt calls, seq_eq calls.
	var colls []groundColl
	collSeen := make(map[string]bool)
	var intIndices []Expr
	idxSeen := make(map[string]bool)
	var termsBySortOrder []string
	termsBySort := make(map[string][]groundTerm)
	termSortSeen := make(map[string]bool)
	collKeysBySort := make(map[string][]groundTerm)
	collKeySeen := make(map[string]bool)
	var trimCalls []Expr
	trimSeen := make(map[string]bool)
	var fmtCalls []Expr
	fmtSeen := make(map[string]bool)
	var seqEqCalls []Expr
	seqEqSeen := make(map[string]bool)

	addIndex := func(e Expr) {
		s := e.SMT()
		if !idxSeen[s] {
			idxSeen[s] = true
			intIndices = append(intIndices, e)
		}
	}
	addIndex(IntExpr(0))

	addTerm := func(e Expr, sort string) {
		if sort == "" {
			return
		}
		s := e.SMT()
		key := sort + "\x00" + s
		if termSortSeen[key] {
			return
		}
		termSortSeen[key] = true
		if _, exists := termsBySort[sort]; !exists {
			termsBySortOrder = append(termsBySortOrder, sort)
		}
		termsBySort[sort] = append(termsBySort[sort], groundTerm{expr: e, sort: sort, smt: s})
	}

	addCollKey := func(e Expr, sort string) {
		if sort == "" {
			return
		}
		addTerm(e, sort)
		s := e.SMT()
		key := sort + "\x00" + s
		if collKeySeen[key] {
			return
		}
		collKeySeen[key] = true
		collKeysBySort[sort] = append(collKeysBySort[sort], groundTerm{expr: e, sort: sort, smt: s})
	}

	addColl := func(e Expr, t sir.Type, isParam bool) {
		if t == nil {
			return
		}
		entry := reg.Register(t, env.lookupType)
		if entry.Kind != TEList && entry.Kind != TESet && entry.Kind != TEMap {
			return
		}
		s := e.SMT()
		if collSeen[s] {
			return
		}
		collSeen[s] = true
		colls = append(colls, groundColl{expr: e, typ: t, entry: entry, isParam: isParam, smt: s})
	}

	// Seed from decls and tracked terms.
	for _, d := range decls {
		if d.Type != nil {
			sym := SymExpr(d.Name, d.Type)
			addTerm(sym, d.Sort)
			addColl(sym, d.Type, isTrackedAsParam(sym, tracked))
		}
	}
	for _, tr := range tracked {
		if tr.typ != nil {
			en := reg.Register(tr.typ, env.lookupType)
			addTerm(tr.expr, en.Sort)
			addColl(tr.expr, tr.typ, tr.isParam)
		}
	}
	for _, op := range mapOps {
		addColl(op.m1, op.entry.Type, isTrackedAsParam(op.m1, tracked))
		addColl(op.m2, op.entry.Type, isTrackedAsParam(op.m2, tracked))
		addCollKey(op.key, op.entry.Key.Sort)
		if op.kind == "insert" && op.val.IsValid() {
			addTerm(op.val, op.entry.Val.Sort)
		}
	}
	for _, op := range setOps {
		addColl(op.s1, op.entry.Type, isTrackedAsParam(op.s1, tracked))
		addColl(op.s2, op.entry.Type, isTrackedAsParam(op.s2, tracked))
		addCollKey(op.elem, op.entry.Elem.Sort)
	}
	for _, op := range sameOps {
		addColl(op.a, op.entry.Type, isTrackedAsParam(op.a, tracked))
		addColl(op.b, op.entry.Type, isTrackedAsParam(op.b, tracked))
	}

	// Walk assertions to collect ground indices, terms, trim/fmt/seq_eq calls, and seq.nth indices.
	var walk func(e Expr, boundVars []string)
	walk = func(e Expr, boundVars []string) {
		switch e.Kind {
		case ExprInt:
			addTerm(e, "Int")
		case ExprBool:
			addTerm(e, "Bool")
		case ExprString:
			addTerm(e, "String")
		case ExprFloat:
			addTerm(e, "Float64")
		case ExprSym:
			if slices.Contains(boundVars, e.StrVal) {
				return
			}
			if e.Type != nil {
				en := reg.Register(e.Type, env.lookupType)
				addTerm(e, en.Sort)
				addColl(e, e.Type, isTrackedAsParam(e, tracked))
			}
		case ExprCall:
			if e.Op == "seq.nth" && len(e.Args) == 2 && !exprMentionsAny(e.Args[1], boundVars) {
				addIndex(e.Args[1])
			}
			if e.Op == "seq.unit" && len(e.Args) == 1 {
				u := e.Args[0]
				if !exprMentionsAny(u, boundVars) {
					if u.Type != nil {
						addCollKey(u, reg.Register(u.Type, env.lookupType).Sort)
					} else if u.Kind == ExprInt {
						addCollKey(u, "Int")
					} else if u.Kind == ExprString {
						addCollKey(u, "String")
					} else if u.Kind == ExprBool {
						addCollKey(u, "Bool")
					}
				}
			}
			if e.Op == "shr_str_trim" && len(e.Args) == 1 && !exprMentionsAny(e, boundVars) {
				s := e.SMT()
				if !trimSeen[s] {
					trimSeen[s] = true
					trimCalls = append(trimCalls, e)
				}
			}
			if strings.HasPrefix(e.Op, "shr_fmt_") && len(e.Args) == 1 && !exprMentionsAny(e, boundVars) {
				s := e.SMT()
				if !fmtSeen[s] {
					fmtSeen[s] = true
					fmtCalls = append(fmtCalls, e)
				}
			}
			if strings.HasPrefix(e.Op, "shr_seq_eq_") && len(e.Args) == 2 && !exprMentionsAny(e, boundVars) {
				s := e.SMT()
				if !seqEqSeen[s] {
					seqEqSeen[s] = true
					seqEqCalls = append(seqEqCalls, e)
				}
			}
			if e.Type != nil && !exprMentionsAny(e, boundVars) {
				en := reg.Register(e.Type, env.lookupType)
				if en.Kind == TEList || en.Kind == TESet || en.Kind == TEMap {
					// P0-4: NEVER collect raw internal mk_set / mk_map constructor applications
					// (which may appear inside untaken ite branches of Set.insert / Map.insert /
					// Set.remove / Map.remove with duplicate elements/keys!) or raw ite terms
					// (whose results are already bound to SSA symbols in decls/tracked).
					if e.Op != "ite" && !((en.Kind == TESet || en.Kind == TEMap) && e.Op == en.Ctor) {
						addColl(e, e.Type, isTrackedAsParam(e, tracked))
					}
				}
			}
			for _, a := range e.Args {
				walk(a, boundVars)
			}
		case ExprLet:
			nextBound := append([]string(nil), boundVars...)
			for _, bd := range e.Bindings {
				walk(bd.Value, boundVars)
				nextBound = append(nextBound, bd.Name)
			}
			if e.Body != nil {
				walk(*e.Body, nextBound)
			}
		case ExprForall, ExprExists:
			if e.QLo != nil {
				walk(*e.QLo, boundVars)
			}
			if e.QHi != nil {
				walk(*e.QHi, boundVars)
			}
			if e.QColl != nil {
				walk(*e.QColl, boundVars)
			}
			nextBound := append(append([]string(nil), boundVars...), e.QVar)
			if e.Body != nil {
				walk(*e.Body, nextBound)
			}
		}
	}
	for _, a := range assertions {
		walk(a, nil)
	}

	// Add Skolem index symbols (e.g. __sk_0) to ground indices too.
	for _, d := range decls {
		if d.Sort == "Int" && strings.HasPrefix(d.Name, "__sk_") {
			addIndex(SymExpr(d.Name, sir.TypeInt32))
		}
	}

	// 1. Element StructuralInv / ParamInv at ground indices (List, Set, Map).
	if invBuilder != nil {
		for _, c := range colls {
			switch c.entry.Kind {
			case TEList:
				elemType := c.entry.Elem.Type
				if hasNonTrivialInv(env, elemType) || c.isParam {
					for _, idx := range intIndices {
						nth := SeqNth(c.expr, idx, elemType)
						invs := invBuilder(nth, elemType, c.isParam, invTruncated)
						if len(invs) > 0 {
							guard := And(Le(IntExpr(0), idx), Lt(idx, SeqLen(c.expr)))
							lemmas = append(lemmas, Implies(guard, And(invs...)))
						}
					}
				}
			case TESet:
				q := CallExpr(c.entry.SetSeqSel, nil, c.expr)
				elemType := c.entry.Elem.Type
				if hasNonTrivialInv(env, elemType) || c.isParam {
					for _, idx := range intIndices {
						nth := SeqNth(q, idx, elemType)
						invs := invBuilder(nth, elemType, c.isParam, invTruncated)
						if len(invs) > 0 {
							guard := And(Le(IntExpr(0), idx), Lt(idx, SeqLen(q)))
							lemmas = append(lemmas, Implies(guard, And(invs...)))
						}
					}
				}
			case TEMap:
				ks := CallExpr(c.entry.MapKeysSel, nil, c.expr)
				vs := CallExpr(c.entry.MapValsSel, nil, c.expr)
				kType := c.entry.Key.Type
				vType := c.entry.Val.Type
				needK := hasNonTrivialInv(env, kType) || c.isParam
				needV := hasNonTrivialInv(env, vType) || c.isParam
				if needK || needV {
					for _, idx := range intIndices {
						var conj []Expr
						if needK {
							conj = append(conj, invBuilder(SeqNth(ks, idx, kType), kType, c.isParam, invTruncated)...)
						}
						if needV {
							conj = append(conj, invBuilder(SeqNth(vs, idx, vType), vType, c.isParam, invTruncated)...)
						}
						if len(conj) > 0 {
							guard := And(Le(IntExpr(0), idx), Lt(idx, SeqLen(ks)))
							lemmas = append(lemmas, Implies(guard, And(conj...)))
						}
					}
					// Also instantiate at (seq.indexof ks (seq.unit k) 0) for every ground key k.
					for _, kt := range collKeysBySort[c.entry.Key.Sort] {
						idx := SeqIndexOf(ks, SeqUnit(kt.expr), IntExpr(0))
						var conj []Expr
						if needK {
							conj = append(conj, invBuilder(SeqNth(ks, idx, kType), kType, c.isParam, invTruncated)...)
						}
						if needV {
							conj = append(conj, invBuilder(SeqNth(vs, idx, vType), vType, c.isParam, invTruncated)...)
						}
						if len(conj) > 0 {
							lemmas = append(lemmas, Implies(Ge(idx, IntExpr(0)), And(conj...)))
						}
					}
				}
			}
		}
	}

	// 2. Ground Uniqueness Lemmas for Set / Map (P0-4: remove(k) => !contains(k), distinct at ground indices).
	for _, c := range colls {
		var seqExpr Expr
		var elemSort string
		var elemType sir.Type
		switch c.entry.Kind {
		case TESet:
			seqExpr = CallExpr(c.entry.SetSeqSel, nil, c.expr)
			elemSort = c.entry.Elem.Sort
			elemType = c.entry.Elem.Type
		case TEMap:
			seqExpr = CallExpr(c.entry.MapKeysSel, nil, c.expr)
			elemSort = c.entry.Key.Sort
			elemType = c.entry.Key.Type
		default:
			continue
		}
		for _, kt := range collKeysBySort[elemSort] {
			idx := SeqIndexOf(seqExpr, SeqUnit(kt.expr), IntExpr(0))
			afterOff := Add(idx, IntExpr(1))
			afterLen := Sub(Sub(SeqLen(seqExpr), idx), IntExpr(1))
			tail := SeqExtract(seqExpr, afterOff, afterLen)
			// If k occurs at idx >= 0, k does not appear again after idx.
			lemmas = append(lemmas, Implies(
				Ge(idx, IntExpr(0)),
				Not(SeqContains(tail, SeqUnit(kt.expr))),
			))
		}
		// Distinctness across pairs of ground indices (cap pairs for compactness).
		maxIdx := len(intIndices)
		if maxIdx > 6 {
			maxIdx = 6
		}
		for i := 0; i < maxIdx; i++ {
			for j := i + 1; j < maxIdx; j++ {
				ii, jj := intIndices[i], intIndices[j]
				lemmas = append(lemmas, Implies(
					And(Le(IntExpr(0), ii), Lt(ii, jj), Lt(jj, SeqLen(seqExpr))),
					Neq(SeqNth(seqExpr, ii, elemType), SeqNth(seqExpr, jj, elemType)),
				))
				lemmas = append(lemmas, Implies(
					And(Le(IntExpr(0), jj), Lt(jj, ii), Lt(ii, SeqLen(seqExpr))),
					Neq(SeqNth(seqExpr, jj, elemType), SeqNth(seqExpr, ii, elemType)),
				))
			}
		}
	}

	emitGuarded := func(guard, lemma Expr) {
		if guard.IsValid() {
			lemmas = append(lemmas, Implies(guard, lemma))
		} else {
			lemmas = append(lemmas, lemma)
		}
	}

	// 3. Z3 Map.insert / Map.remove Frame Completeness Lemmas (Mandatory Patch #5).
	for _, op := range mapOps {
		optEntry := reg.Register(&sir.NamedType{Name: "Option", Kind: sir.SymEnum, Args: []sir.Type{op.entry.Val.Type}}, env.lookupType)
		ks1 := CallExpr(op.entry.MapKeysSel, nil, op.m1)
		ks2 := CallExpr(op.entry.MapKeysSel, nil, op.m2)
		if op.kind == "insert" {
			// Direct hit: map_get(m2, k1) == Some(v1) and containsKey(m2, k1) == true.
			emitGuarded(op.guard, Eq(mapGetExpr(op.entry, optEntry, op.m2, op.key), CallExpr(optEntry.SomeCtor, optEntry.Type, op.val)))
			emitGuarded(op.guard, SeqContains(ks2, SeqUnit(op.key)))
			// Frame preservation for every ground key k2 of matching sort.
			for _, kt := range collKeysBySort[op.entry.Key.Sort] {
				if kt.smt == op.key.SMT() {
					continue
				}
				emitGuarded(op.guard,
					Implies(
						Neq(op.key, kt.expr),
						And(
							Eq(mapGetExpr(op.entry, optEntry, op.m2, kt.expr), mapGetExpr(op.entry, optEntry, op.m1, kt.expr)),
							Eq(SeqContains(ks2, SeqUnit(kt.expr)), SeqContains(ks1, SeqUnit(kt.expr))),
						),
					),
				)
			}
		} else if op.kind == "remove" {
			emitGuarded(op.guard, Eq(mapGetExpr(op.entry, optEntry, op.m2, op.key), SymExpr(optEntry.NoneCtor, optEntry.Type)))
			emitGuarded(op.guard, Not(SeqContains(ks2, SeqUnit(op.key))))
			for _, kt := range collKeysBySort[op.entry.Key.Sort] {
				if kt.smt == op.key.SMT() {
					continue
				}
				emitGuarded(op.guard,
					Implies(
						Neq(op.key, kt.expr),
						And(
							Eq(mapGetExpr(op.entry, optEntry, op.m2, kt.expr), mapGetExpr(op.entry, optEntry, op.m1, kt.expr)),
							Eq(SeqContains(ks2, SeqUnit(kt.expr)), SeqContains(ks1, SeqUnit(kt.expr))),
						),
					),
				)
			}
		}
	}

	// 4. Set.insert / Set.remove Frame Completeness Lemmas.
	for _, op := range setOps {
		q1 := CallExpr(op.entry.SetSeqSel, nil, op.s1)
		q2 := CallExpr(op.entry.SetSeqSel, nil, op.s2)
		if op.kind == "insert" {
			emitGuarded(op.guard, SeqContains(q2, SeqUnit(op.elem)))
			for _, et := range collKeysBySort[op.entry.Elem.Sort] {
				if et.smt == op.elem.SMT() {
					continue
				}
				emitGuarded(op.guard, Implies(
					Neq(op.elem, et.expr),
					Eq(SeqContains(q2, SeqUnit(et.expr)), SeqContains(q1, SeqUnit(et.expr))),
				))
			}
		} else if op.kind == "remove" {
			emitGuarded(op.guard, Not(SeqContains(q2, SeqUnit(op.elem))))
			for _, et := range collKeysBySort[op.entry.Elem.Sort] {
				if et.smt == op.elem.SMT() {
					continue
				}
				emitGuarded(op.guard, Implies(
					Neq(op.elem, et.expr),
					Eq(SeqContains(q2, SeqUnit(et.expr)), SeqContains(q1, SeqUnit(et.expr))),
				))
			}
		}
	}

	// 5. M2 sameElements / sameEntries Ground Lemmas.
	for _, op := range sameOps {
		if !op.isMap {
			// Set.sameElements: T: Eq never contains Float64, so reflexivity is sound.
			qa := CallExpr(op.entry.SetSeqSel, nil, op.a)
			qb := CallExpr(op.entry.SetSeqSel, nil, op.b)
			uf := reg.SetSameUFName(op.entry)
			lemmas = append(lemmas,
				CallExpr(uf, sir.TypeBool, op.a, op.a),
				CallExpr(uf, sir.TypeBool, op.b, op.b),
				Eq(CallExpr(uf, sir.TypeBool, op.a, op.b), CallExpr(uf, sir.TypeBool, op.b, op.a)),
				Implies(op.call, Eq(SeqLen(qa), SeqLen(qb))),
				Implies(And(Eq(SeqLen(qa), IntExpr(0)), Eq(SeqLen(qb), IntExpr(0))), op.call),
				Implies(
					And(Eq(SeqLen(qa), IntExpr(1)), Eq(SeqLen(qb), IntExpr(1))),
					Eq(op.call, Eq(SeqNth(qa, IntExpr(0), op.entry.Elem.Type), SeqNth(qb, IntExpr(0), op.entry.Elem.Type))),
				),
			)
			for _, et := range termsBySort[op.entry.Elem.Sort] {
				lemmas = append(lemmas, Implies(
					op.call,
					Eq(SeqContains(qa, SeqUnit(et.expr)), SeqContains(qb, SeqUnit(et.expr))),
				))
			}
		} else {
			// Map.sameEntries (M2 CRITICAL):
			// Emit reflexivity ONLY when !ContainsFloat64(V)!
			// ALWAYS compare values using reg.emitEqualityEntry(V, ...) (fp.eq for Float64), NEVER raw =!
			ksa := CallExpr(op.entry.MapKeysSel, nil, op.a)
			vsa := CallExpr(op.entry.MapValsSel, nil, op.a)
			ksb := CallExpr(op.entry.MapKeysSel, nil, op.b)
			vsb := CallExpr(op.entry.MapValsSel, nil, op.b)
			uf := reg.MapSameUFName(op.entry)
			valEntry := op.entry.Val
			optEntry := reg.Register(&sir.NamedType{Name: "Option", Kind: sir.SymEnum, Args: []sir.Type{valEntry.Type}}, env.lookupType)

			if !valEntry.ContainsFloat64 {
				// Reflexivity ONLY when V does not contain Float64 (M2).
				lemmas = append(lemmas,
					CallExpr(uf, sir.TypeBool, op.a, op.a),
					CallExpr(uf, sir.TypeBool, op.b, op.b),
				)
			}
			// Symmetry, length equality, empty-map equivalence, singleton exact equivalence, 2-element exact equivalence.
			lemmas = append(lemmas,
				Eq(CallExpr(uf, sir.TypeBool, op.a, op.b), CallExpr(uf, sir.TypeBool, op.b, op.a)),
				Implies(op.call, Eq(SeqLen(ksa), SeqLen(ksb))),
				Implies(And(Eq(SeqLen(ksa), IntExpr(0)), Eq(SeqLen(ksb), IntExpr(0))), op.call),
				Implies(
					And(Eq(SeqLen(ksa), IntExpr(1)), Eq(SeqLen(ksb), IntExpr(1))),
					Eq(op.call, And(
						Eq(SeqNth(ksa, IntExpr(0), op.entry.Key.Type), SeqNth(ksb, IntExpr(0), op.entry.Key.Type)),
						reg.emitEqualityEntry(valEntry, SeqNth(vsa, IntExpr(0), valEntry.Type), SeqNth(vsb, IntExpr(0), valEntry.Type)),
					)),
				),
				Implies(
					And(Eq(SeqLen(ksa), IntExpr(2)), Eq(SeqLen(ksb), IntExpr(2))),
					Eq(op.call, Or(
						And(
							Eq(SeqNth(ksa, IntExpr(0), op.entry.Key.Type), SeqNth(ksb, IntExpr(0), op.entry.Key.Type)),
							reg.emitEqualityEntry(valEntry, SeqNth(vsa, IntExpr(0), valEntry.Type), SeqNth(vsb, IntExpr(0), valEntry.Type)),
							Eq(SeqNth(ksa, IntExpr(1), op.entry.Key.Type), SeqNth(ksb, IntExpr(1), op.entry.Key.Type)),
							reg.emitEqualityEntry(valEntry, SeqNth(vsa, IntExpr(1), valEntry.Type), SeqNth(vsb, IntExpr(1), valEntry.Type)),
						),
						And(
							Eq(SeqNth(ksa, IntExpr(0), op.entry.Key.Type), SeqNth(ksb, IntExpr(1), op.entry.Key.Type)),
							reg.emitEqualityEntry(valEntry, SeqNth(vsa, IntExpr(0), valEntry.Type), SeqNth(vsb, IntExpr(1), valEntry.Type)),
							Eq(SeqNth(ksa, IntExpr(1), op.entry.Key.Type), SeqNth(ksb, IntExpr(0), op.entry.Key.Type)),
							reg.emitEqualityEntry(valEntry, SeqNth(vsa, IntExpr(1), valEntry.Type), SeqNth(vsb, IntExpr(0), valEntry.Type)),
						),
					)),
				),
			)
			// Lookup congruence at every ground key using shr_eq_<V> (NEVER raw =!).
			for _, kt := range termsBySort[op.entry.Key.Sort] {
				getA := mapGetExpr(op.entry, optEntry, op.a, kt.expr)
				getB := mapGetExpr(op.entry, optEntry, op.b, kt.expr)
				lemmas = append(lemmas, Implies(
					op.call,
					And(
						Eq(SeqContains(ksa, SeqUnit(kt.expr)), SeqContains(ksb, SeqUnit(kt.expr))),
						Implies(
							SeqContains(ksa, SeqUnit(kt.expr)),
							reg.emitEqualityEntry(valEntry, CallExpr(optEntry.SomeSel, valEntry.Type, getA), CallExpr(optEntry.SomeSel, valEntry.Type, getB)),
						),
					),
				))
			}
			// Index congruence at ground index 0 (catches Float64 NaN at index 0 even when no ground key appears).
			for _, idx := range intIndices {
				kAt := SeqNth(ksa, idx, op.entry.Key.Type)
				vAt := SeqNth(vsa, idx, valEntry.Type)
				getB := mapGetExpr(op.entry, optEntry, op.b, kAt)
				lemmas = append(lemmas, Implies(
					And(op.call, Le(IntExpr(0), idx), Lt(idx, SeqLen(ksa))),
					And(
						SeqContains(ksb, SeqUnit(kAt)),
						reg.emitEqualityEntry(valEntry, vAt, CallExpr(optEntry.SomeSel, valEntry.Type, getB)),
					),
				))
			}
		}
	}

	// 6. shr_str_trim sound over-approximation axioms (byte_re, len <= input len, idempotence).
	for _, tc := range trimCalls {
		inStr := tc.Args[0]
		lemmas = append(lemmas,
			StrInByteRe(tc),
			Le(StrLen(tc), StrLen(inStr)),
			Eq(CallExpr("shr_str_trim", sir.TypeString, tc), tc),
		)
	}

	// 7. shr_fmt_* byte_re constraint ONLY (P1-9: NO <= MaxInt32 length bound!).
	for _, fc := range fmtCalls {
		lemmas = append(lemmas, StrInByteRe(fc))
	}

	// 8. shr_seq_eq_* ground congruence (Float64-containing sequences — NO reflexivity!).
	for _, sc := range seqEqCalls {
		a, b := sc.Args[0], sc.Args[1]
		var elemID int
		if _, err := fmt.Sscanf(sc.Op, "shr_seq_eq_%d", &elemID); err == nil {
			elemEntry := reg.ByID(elemID)
			if elemEntry != nil {
				lemmas = append(lemmas,
					Implies(sc, Eq(SeqLen(a), SeqLen(b))),
					Implies(And(Eq(SeqLen(a), IntExpr(0)), Eq(SeqLen(b), IntExpr(0))), sc),
					Implies(
						And(Eq(SeqLen(a), IntExpr(1)), Eq(SeqLen(b), IntExpr(1))),
						Eq(sc, reg.emitEqualityEntry(elemEntry, SeqNth(a, IntExpr(0), elemEntry.Type), SeqNth(b, IntExpr(0), elemEntry.Type))),
					),
				)
				for _, idx := range intIndices {
					lemmas = append(lemmas, Implies(
						And(sc, Le(IntExpr(0), idx), Lt(idx, SeqLen(a))),
						reg.emitEqualityEntry(elemEntry, SeqNth(a, idx, elemEntry.Type), SeqNth(b, idx, elemEntry.Type)),
					))
				}
			}
		}
	}

	_ = termsBySortOrder
	return lemmas
}

func mapGetExpr(mapEntry, optEntry *TypeEntry, m, k Expr) Expr {
	ks := CallExpr(mapEntry.MapKeysSel, nil, m)
	vs := CallExpr(mapEntry.MapValsSel, nil, m)
	idx := SeqIndexOf(ks, SeqUnit(k), IntExpr(0))
	return Ite(
		Lt(idx, IntExpr(0)),
		SymExpr(optEntry.NoneCtor, optEntry.Type),
		CallExpr(optEntry.SomeCtor, optEntry.Type, SeqNth(vs, idx, mapEntry.Val.Type)),
	)
}

func hasNonTrivialInv(env *progEnv, t sir.Type) bool {
	return hasNonTrivialInvRec(env, t, nil)
}

func hasNonTrivialInvRec(env *progEnv, t sir.Type, visited []string) bool {
	if t == nil {
		return false
	}
	t = sir.Prune(t)
	if t == nil {
		return false
	}
	entry := env.reg.Register(t, env.lookupType)
	if entry.NeedsBottom {
		return true
	}
	if slices.Contains(visited, entry.ShapeKey) {
		return false
	}
	nextVisited := append(visited, entry.ShapeKey)
	switch v := t.(type) {
	case *sir.PrimType:
		return v.Kind == sir.PrimInt32 || v.Kind == sir.PrimInt64 || v.Kind == sir.PrimString || v.Kind == sir.PrimBytes
	case *sir.NamedType:
		if v.Module == "" {
			switch v.Name {
			case "Int32", "Int64", "String", "Bytes", "Set", "Map":
				return true
			case "List", "Option", "Range", "Task":
				if len(v.Args) >= 1 {
					return hasNonTrivialInvRec(env, v.Args[0], nextVisited)
				}
				return false
			case "Result":
				for _, a := range v.Args {
					if hasNonTrivialInvRec(env, a, nextVisited) {
						return true
					}
				}
				return false
			default:
				return false
			}
		}
		td := env.lookupType(v.Module, v.Name)
		if td == nil {
			return false
		}
		switch td.Kind {
		case sir.SymTypeWrapper:
			if env.lookupTypeAST(v.Module, v.Name) != nil && env.lookupTypeAST(v.Module, v.Name).Where != nil {
				return true
			}
			inner := substTypeParams(td.InnerType, td.TypeParams, v.Args)
			return hasNonTrivialInvRec(env, inner, nextVisited)
		case sir.SymActor:
			if ad := env.lookupActorAST(v.Module, v.Name); ad != nil && len(ad.Requires) > 0 {
				return true
			}
			for _, cp := range td.CtorParams {
				ct := substTypeParams(cp.Type, td.TypeParams, v.Args)
				if hasNonTrivialInvRec(env, ct, nextVisited) {
					return true
				}
			}
			return false
		case sir.SymStruct:
			for _, f := range td.Fields {
				ft := substTypeParams(f.Type, td.TypeParams, v.Args)
				if hasNonTrivialInvRec(env, ft, nextVisited) {
					return true
				}
			}
			return false
		case sir.SymEnum:
			for _, vr := range td.Variants {
				for _, pt := range vr.Payload {
					sub := substTypeParams(pt, td.TypeParams, v.Args)
					if hasNonTrivialInvRec(env, sub, nextVisited) {
						return true
					}
				}
			}
			return false
		}
	}
	return false
}

// -----------------------------------------------------------------------------
// M3: Sound VC-VACUITY Exactness & Fully-Unrolled Capped Retry (len <= 2)
// -----------------------------------------------------------------------------

func computeVacuityExactnessAndRetry(
	vc *VC,
	in vcBuildInput,
	decls []SymDecl,
	assertions []Expr,
	setSeqAcc func(sir.Type) string,
	invTruncated bool,
) {
	env := in.env
	reg := env.reg

	// 1. Scan assertions for over-approximating UFs and quantifiers.
	hasOverApproxUF := false
	hasQuant := false
	var scanExpr func(e Expr)
	scanExpr = func(e Expr) {
		switch e.Kind {
		case ExprCall:
			if isOverApproxOp(e.Op) {
				hasOverApproxUF = true
			}
			for _, a := range e.Args {
				scanExpr(a)
			}
		case ExprLet:
			for _, bd := range e.Bindings {
				scanExpr(bd.Value)
			}
			if e.Body != nil {
				scanExpr(*e.Body)
			}
		case ExprForall, ExprExists:
			hasQuant = true
			if e.QLo != nil {
				scanExpr(*e.QLo)
			}
			if e.QHi != nil {
				scanExpr(*e.QHi)
			}
			if e.QColl != nil {
				scanExpr(*e.QColl)
			}
			if e.Body != nil {
				scanExpr(*e.Body)
			}
		}
	}
	for _, a := range assertions {
		scanExpr(a)
	}

	// 2. Check whether any declared/tracked type contains Set/Map, bottom constructor,
	//    or a collection whose element type carries non-trivial StructuralInv.
	hasSetOrMap := false
	hasNonTrivialColl := false
	hasBottomColl := false

	var checkType func(t sir.Type, insideColl bool, visited []string)
	checkType = func(t sir.Type, insideColl bool, visited []string) {
		if t == nil {
			return
		}
		t = sir.Prune(t)
		en := reg.Register(t, env.lookupType)
		if en.NeedsBottom && insideColl {
			hasBottomColl = true
		}
		if slices.Contains(visited, en.ShapeKey) {
			return
		}
		nextVisited := append(visited, en.ShapeKey)
		switch en.Kind {
		case TESet, TEMap:
			hasSetOrMap = true
			if en.Kind == TESet {
				if hasNonTrivialInv(env, en.Elem.Type) {
					hasNonTrivialColl = true
				}
				checkType(en.Elem.Type, true, nextVisited)
			} else {
				if hasNonTrivialInv(env, en.Key.Type) || hasNonTrivialInv(env, en.Val.Type) {
					hasNonTrivialColl = true
				}
				checkType(en.Key.Type, true, nextVisited)
				checkType(en.Val.Type, true, nextVisited)
			}
		case TEList:
			if hasNonTrivialInv(env, en.Elem.Type) {
				hasNonTrivialColl = true
			}
			checkType(en.Elem.Type, true, nextVisited)
		case TEOption, TERange, TETask, TEWrapper:
			checkType(en.Elem.Type, insideColl, nextVisited)
		case TEResult:
			checkType(en.Key.Type, insideColl, nextVisited)
			checkType(en.Val.Type, insideColl, nextVisited)
		case TEStruct, TEActor:
			for _, f := range en.Fields {
				checkType(f.Type, insideColl, nextVisited)
			}
		case TEEnum:
			for _, vr := range en.Variants {
				for _, pt := range vr.Types {
					checkType(pt, insideColl, nextVisited)
				}
			}
		}
	}

	for _, d := range decls {
		if d.Type != nil {
			checkType(d.Type, false, nil)
		}
	}
	for _, tr := range in.tracked {
		if tr.typ != nil {
			checkType(tr.typ, false, nil)
		}
	}

	// M3 rule 1 + P0-7: ExactForSat == true ONLY when no recursive invariant truncation,
	// no Set/Map, no non-trivial/bottom collection elements, no over-approximating UFs,
	// and no quantifiers.
	vc.ExactForSat = !invTruncated && !hasOverApproxUF && !hasSetOrMap && !hasNonTrivialColl && !hasBottomColl && !hasQuant
	if vc.ExactForSat {
		return
	}

	// M3 rule 3: Build capped retry script (all nested collections capped <= 2,
	// element invariants + uniqueness + bounded quantifiers fully unrolled,
	// ZERO quantifiers left, ZERO over-approximating UFs).
	if hasOverApproxUF {
		vc.ExactUnderCap = false
		vc.CappedRetryScript = ""
		return
	}

	const capLen = 2
	capDecls := append([]SymDecl(nil), decls...)
	capDeclSet := make(map[string]bool, len(capDecls))
	for _, d := range capDecls {
		capDeclSet[d.Name] = true
	}
	capSymSeq := 0
	freshCapSym := func(prefix, sort string, typ sir.Type) Expr {
		for {
			name := fmt.Sprintf("__cap_%s_%d", prefix, capSymSeq)
			capSymSeq++
			if !capDeclSet[name] {
				capDeclSet[name] = true
				capDecls = append(capDecls, SymDecl{Name: name, Sort: sort, Type: typ})
				return SymExpr(name, typ)
			}
		}
	}

	var capAssertions []Expr
	unrollExact := true

	// Step A: Unroll all bounded quantifiers in base assertions under capLen = 2.
	for _, a := range assertions {
		ua, ok := unrollQuantifiersUnderCap(env, a, capLen)
		if !ok {
			unrollExact = false
		}
		capAssertions = append(capAssertions, Fold(ua))
	}

	// Step B: Recursively cap every collection reachable from every declared symbol
	// using positive-polarity concrete finite sequence constructors:
	//   (or (= q empty)
	//       (and (= q (seq.unit e0)) Inv(e0) Cap(e0))
	//       (and (= q (seq.++ (seq.unit e0) (seq.unit e1))) Inv(e0) Inv(e1) [e0!=e1] Cap(e0) Cap(e1)))
	// Keeping element invariants (especially `str.in_re ... shr_byte_re`) in strictly
	// positive polarity avoids Z3/cvc5 regex-complement stalls while maintaining 100% exactness!
	var capTerm func(term Expr, t sir.Type, isParam bool, visited []string) Expr
	capTerm = func(term Expr, t sir.Type, isParam bool, visited []string) Expr {
		if t == nil {
			return BoolExpr(true)
		}
		t = sir.Prune(t)
		en := reg.Register(t, env.lookupType)
		if slices.Contains(visited, en.ShapeKey) {
			unrollExact = false
			return BoolExpr(true)
		}
		nextVisited := append(visited, en.ShapeKey)
		var conj []Expr
		if en.NeedsBottom {
			conj = append(conj, Not(CallExpr("(_ is "+en.BottomCtor+")", sir.TypeBool, term)))
		}
		elemInvAndCap := func(el Expr, et sir.Type) Expr {
			var parts []Expr
			if in.invBuilder != nil {
				var elTrunc bool
				parts = append(parts, in.invBuilder(el, et, isParam, &elTrunc)...)
				if elTrunc {
					unrollExact = false
				}
			}
			parts = append(parts, capTerm(el, et, isParam, nextVisited))
			return Fold(And(parts...))
		}
		switch en.Kind {
		case TEList:
			e0 := freshCapSym("el", en.Elem.Sort, en.Elem.Type)
			e1 := freshCapSym("el", en.Elem.Sort, en.Elem.Type)
			ic0 := elemInvAndCap(e0, en.Elem.Type)
			ic1 := elemInvAndCap(e1, en.Elem.Type)
			conj = append(conj, Or(
				Eq(term, EmptySeqExpr(en.Elem, t)),
				And(Eq(term, SeqUnit(e0)), ic0),
				And(Eq(term, SeqConcat(SeqUnit(e0), SeqUnit(e1))), ic0, ic1),
			))
		case TESet:
			q := CallExpr(en.SetSeqSel, nil, term)
			e0 := freshCapSym("sel", en.Elem.Sort, en.Elem.Type)
			e1 := freshCapSym("sel", en.Elem.Sort, en.Elem.Type)
			ic0 := elemInvAndCap(e0, en.Elem.Type)
			ic1 := elemInvAndCap(e1, en.Elem.Type)
			conj = append(conj, Or(
				Eq(q, EmptySeqExpr(en.Elem, nil)),
				And(Eq(q, SeqUnit(e0)), ic0),
				And(Eq(q, SeqConcat(SeqUnit(e0), SeqUnit(e1))), Neq(e0, e1), ic0, ic1),
			))
		case TEMap:
			ks := CallExpr(en.MapKeysSel, nil, term)
			vs := CallExpr(en.MapValsSel, nil, term)
			k0 := freshCapSym("mk", en.Key.Sort, en.Key.Type)
			k1 := freshCapSym("mk", en.Key.Sort, en.Key.Type)
			v0 := freshCapSym("mv", en.Val.Sort, en.Val.Type)
			v1 := freshCapSym("mv", en.Val.Sort, en.Val.Type)
			ick0 := elemInvAndCap(k0, en.Key.Type)
			icv0 := elemInvAndCap(v0, en.Val.Type)
			ick1 := elemInvAndCap(k1, en.Key.Type)
			icv1 := elemInvAndCap(v1, en.Val.Type)
			conj = append(conj, Or(
				And(Eq(ks, EmptySeqExpr(en.Key, nil)), Eq(vs, EmptySeqExpr(en.Val, nil))),
				And(Eq(ks, SeqUnit(k0)), Eq(vs, SeqUnit(v0)), ick0, icv0),
				And(Eq(ks, SeqConcat(SeqUnit(k0), SeqUnit(k1))), Eq(vs, SeqConcat(SeqUnit(v0), SeqUnit(v1))), Neq(k0, k1), ick0, icv0, ick1, icv1),
			))
		case TEWrapper:
			conj = append(conj, capTerm(CallExpr(en.WrapValSel, en.Elem.Type, term), en.Elem.Type, isParam, nextVisited))
		case TEOption:
			sub := capTerm(CallExpr(en.SomeSel, en.Elem.Type, term), en.Elem.Type, isParam, nextVisited)
			if !(sub.Kind == ExprBool && sub.BoolVal) {
				conj = append(conj, Or(
					CallExpr("(_ is "+en.NoneCtor+")", sir.TypeBool, term),
					And(CallExpr("(_ is "+en.SomeCtor+")", sir.TypeBool, term), sub),
				))
			}
		case TEResult:
			subOk := capTerm(CallExpr(en.OkSel, en.Key.Type, term), en.Key.Type, isParam, nextVisited)
			subErr := capTerm(CallExpr(en.ErrSel, en.Val.Type, term), en.Val.Type, isParam, nextVisited)
			if !(subOk.Kind == ExprBool && subOk.BoolVal) || !(subErr.Kind == ExprBool && subErr.BoolVal) {
				conj = append(conj, Or(
					And(CallExpr("(_ is "+en.OkCtor+")", sir.TypeBool, term), subOk),
					And(CallExpr("(_ is "+en.ErrCtor+")", sir.TypeBool, term), subErr),
				))
			}
		case TEStruct, TEActor:
			for _, f := range en.Fields {
				conj = append(conj, capTerm(CallExpr(f.Selector, f.Type, term), f.Type, isParam, nextVisited))
			}
		case TEEnum:
			var varDisj []Expr
			anyNonTrivial := false
			for _, vr := range en.Variants {
				var parts []Expr
				parts = append(parts, CallExpr("(_ is "+vr.Ctor+")", sir.TypeBool, term))
				for pi, sel := range vr.Selectors {
					sub := capTerm(CallExpr(sel, vr.Types[pi], term), vr.Types[pi], isParam, nextVisited)
					if !(sub.Kind == ExprBool && sub.BoolVal) {
						anyNonTrivial = true
						parts = append(parts, sub)
					}
				}
				varDisj = append(varDisj, And(parts...))
			}
			if anyNonTrivial && len(varDisj) > 0 {
				conj = append(conj, Or(varDisj...))
			}
		}
		return Fold(And(conj...))
	}

	for _, d := range decls {
		if d.Type != nil {
			sym := SymExpr(d.Name, d.Type)
			c := capTerm(sym, d.Type, isTrackedAsParam(sym, in.tracked), nil)
			if c.IsValid() && !(c.Kind == ExprBool && c.BoolVal) {
				capAssertions = append(capAssertions, c)
			}
		}
	}

	// Verify zero quantifiers and zero over-approximating UFs remain in capAssertions.
	stillHasQuantOrUF := false
	var verifyCap func(e Expr)
	verifyCap = func(e Expr) {
		switch e.Kind {
		case ExprForall, ExprExists:
			stillHasQuantOrUF = true
		case ExprCall:
			if isOverApproxOp(e.Op) {
				stillHasQuantOrUF = true
			}
			for _, a := range e.Args {
				verifyCap(a)
			}
		case ExprLet:
			for _, bd := range e.Bindings {
				verifyCap(bd.Value)
			}
			if e.Body != nil {
				verifyCap(*e.Body)
			}
		}
	}
	for _, a := range capAssertions {
		verifyCap(a)
	}

	vc.CappedRetryScript = formatVCScript(capDecls, capAssertions, setSeqAcc)
	vc.ExactUnderCap = unrollExact && !stillHasQuantOrUF
}

func unrollQuantifiersUnderCap(env *progEnv, e Expr, capLen int) (Expr, bool) {
	switch e.Kind {
	case ExprCall:
		if len(e.Args) == 0 {
			return e, true
		}
		args := make([]Expr, len(e.Args))
		allOk := true
		for i, a := range e.Args {
			ua, ok := unrollQuantifiersUnderCap(env, a, capLen)
			args[i] = ua
			if !ok {
				allOk = false
			}
		}
		out := e
		out.Args = args
		return out, allOk
	case ExprLet:
		allOk := true
		binds := make([]LetBinding, len(e.Bindings))
		for i, bd := range e.Bindings {
			uv, ok := unrollQuantifiersUnderCap(env, bd.Value, capLen)
			binds[i] = LetBinding{Name: bd.Name, Value: uv, Type: bd.Type}
			if !ok {
				allOk = false
			}
		}
		var body Expr
		if e.Body != nil {
			ub, ok := unrollQuantifiersUnderCap(env, *e.Body, capLen)
			body = ub
			if !ok {
				allOk = false
			}
		}
		return LetExpr(binds, body), allOk
	case ExprForall, ExprExists:
		if e.QIsRange {
			// Only unroll if lo and hi are small constant integers (<= 8 iterations).
			if e.QLo != nil && e.QHi != nil && e.QLo.Kind == ExprInt && e.QHi.Kind == ExprInt &&
				e.QLo.IntVal != nil && e.QHi.IntVal != nil {
				diff := new(big.Int).Sub(e.QHi.IntVal, e.QLo.IntVal)
				if diff.Sign() <= 0 {
					return BoolExpr(e.Kind == ExprForall), true
				}
				if diff.Cmp(big.NewInt(8)) <= 0 {
					n := int(diff.Int64())
					terms := make([]Expr, 0, n)
					allOk := true
					for i := 0; i < n; i++ {
						val := BigIntExpr(new(big.Int).Add(e.QLo.IntVal, big.NewInt(int64(i))))
						inst := SubstExpr(*e.Body, e.QVar, val)
						ui, ok := unrollQuantifiersUnderCap(env, inst, capLen)
						if !ok {
							allOk = false
						}
						terms = append(terms, ui)
					}
					if e.Kind == ExprForall {
						return And(terms...), allOk
					}
					return Or(terms...), allOk
				}
			}
			// Symbolic range quantifier cannot be exactly unrolled without bounding width.
			return e, false
		}
		if e.QColl == nil || e.Body == nil {
			return e, false
		}
		seqExpr := *e.QColl
		if _, isSet := sir.IsSetType(e.QCollType); isSet {
			se := env.reg.Register(e.QCollType, env.lookupType)
			seqExpr = CallExpr(se.SetSeqSel, nil, seqExpr)
		}
		terms := make([]Expr, 0, capLen)
		allOk := true
		for idx := 0; idx < capLen; idx++ {
			elem := SeqNth(seqExpr, IntExpr(int64(idx)), e.QElemType)
			guard := Gt(SeqLen(seqExpr), IntExpr(int64(idx)))
			inst := SubstExpr(*e.Body, e.QVar, elem)
			ui, ok := unrollQuantifiersUnderCap(env, inst, capLen)
			if !ok {
				allOk = false
			}
			if e.Kind == ExprForall {
				terms = append(terms, Implies(guard, ui))
			} else {
				terms = append(terms, And(guard, ui))
			}
		}
		if e.Kind == ExprForall {
			return And(terms...), allOk
		}
		return Or(terms...), allOk
	default:
		return e, true
	}
}

func isOverApproxOp(op string) bool {
	return op == "shr_str_trim" ||
		strings.HasPrefix(op, "shr_fmt_") ||
		strings.HasPrefix(op, "shr_set_same_") ||
		strings.HasPrefix(op, "shr_map_same_") ||
		strings.HasPrefix(op, "shr_seq_eq_") ||
		strings.HasPrefix(op, "shr_iface_") ||
		strings.HasPrefix(op, "shr_fn_") ||
		strings.HasPrefix(op, "shr_fnapp_")
}

func exprMentionsAny(e Expr, names []string) bool {
	if len(names) == 0 {
		return false
	}
	switch e.Kind {
	case ExprSym:
		return slices.Contains(names, e.StrVal)
	case ExprCall:
		for _, a := range e.Args {
			if exprMentionsAny(a, names) {
				return true
			}
		}
		return false
	case ExprLet:
		for _, bd := range e.Bindings {
			if exprMentionsAny(bd.Value, names) {
				return true
			}
		}
		if e.Body != nil {
			return exprMentionsAny(*e.Body, names)
		}
		return false
	case ExprForall, ExprExists:
		if e.QLo != nil && exprMentionsAny(*e.QLo, names) {
			return true
		}
		if e.QHi != nil && exprMentionsAny(*e.QHi, names) {
			return true
		}
		if e.QColl != nil && exprMentionsAny(*e.QColl, names) {
			return true
		}
		if e.Body != nil {
			return exprMentionsAny(*e.Body, names)
		}
		return false
	default:
		return false
	}
}
