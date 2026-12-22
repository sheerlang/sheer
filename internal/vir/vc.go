package vir

import (
	"fmt"
	"math/big"
	"slices"
	"strings"
	"unicode/utf8"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/sir"
	"github.com/sheerlang/sheer/internal/stdembed"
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

// recordedUtf8Term tracks a String-producing term guaranteed to be valid UTF-8
// (such as String.slice after boundary AoRTE, String.replace, String.trim, interpolation).
type recordedUtf8Term struct {
	term  Expr
	guard Expr
}

// recordedByteRead tracks an in-bounds Bytes byte extraction (`Bytes.byteAt`,
// `Bytes.get`, or `Bytes[i]`) for the #G5 quantifier-free 0..255 ground lemma.
type recordedByteRead struct {
	raw   Expr
	idx   Expr
	guard Expr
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
	hostOp                   stdembed.HostOpID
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
	utf8Terms                []recordedUtf8Term
	byteReads                []recordedByteRead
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

	// Helper to get sequence length & element expression for List, Set, or Map.
	collLenAndElem := func(coll Expr, collType, elemType sir.Type, idx Expr) (lenSeq Expr, elem Expr, elemEntry *TypeEntry) {
		if elemT, ok := sir.IsListType(collType); ok {
			return coll, SeqNth(coll, idx, elemT), reg.Register(elemT, in.env.lookupType)
		}
		if elemT, ok := sir.IsSetType(collType); ok {
			setEntry := reg.Register(collType, in.env.lookupType)
			q := CallExpr(setEntry.SetSeqSel, nil, coll)
			return q, SeqNth(q, idx, elemT), reg.Register(elemT, in.env.lookupType)
		}
		if kT, vT, ok := sir.IsMapType(collType); ok {
			mapEntry := reg.Register(collType, in.env.lookupType)
			ks := CallExpr(mapEntry.MapKeysSel, nil, coll)
			vs := CallExpr(mapEntry.MapValsSel, nil, coll)
			et := elemType
			if et == nil {
				et = &sir.NamedType{Module: "", Name: "MapEntry", Kind: sir.SymStruct, Args: []sir.Type{kT, vT}}
			}
			entryEn := reg.Register(et, in.env.lookupType)
			return ks, CallExpr(entryEn.Ctor, et, SeqNth(ks, idx, kT), SeqNth(vs, idx, vT)), entryEn
		}
		return coll, SeqNth(coll, idx, elemType), nil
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
					lenSeq, nthExpr, elemEntry := collLenAndElem(*inner.QColl, inner.QCollType, inner.QElemType, skSym)
					*out = append(*out, Le(IntExpr(0), skSym), Lt(skSym, SeqLen(lenSeq)))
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
				lenSeq, nthExpr, elemEntry := collLenAndElem(*e.QColl, e.QCollType, e.QElemType, skSym)
				*out = append(*out, Le(IntExpr(0), skSym), Lt(skSym, SeqLen(lenSeq)))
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

	// Save base Skolemized assertions and decls BEFORE adding ground seq.nth lemmas
	// or lifting regex selectors so M3's CappedRetryScript can operate on the clean base.
	baseDecls := append([]SymDecl(nil), decls...)
	baseAssertions := append([]Expr(nil), assertions...)

	// -------------------------------------------------------------------------
	// Ground Term Harvesting & Quantifier-Free Ground Instantiation (P0-4, M2, M5, M1)
	// -------------------------------------------------------------------------
	extraLemmas, rawAxioms := buildGroundLemmas(in.env, in.polarity, decls, assertions, tracked, in.mapOps, in.setOps, in.sameOps, in.utf8Terms, in.byteReads, in.invBuilder, &invTruncated)
	for _, l := range extraLemmas {
		fl := Fold(l)
		if fl.IsValid() && !(fl.Kind == ExprBool && fl.BoolVal) {
			assertions = append(assertions, fl)
		}
	}
	for _, ax := range rawAxioms {
		if ax.IsValid() {
			assertions = append(assertions, ax)
		}
	}

	// Lift guarded positive-polarity `(str.in_re <selector> shr_byte_re)` to top-level
	// fresh raw String constants (`(= <selector> __re_s_N)` + `(str.in_re __re_s_N shr_byte_re)`).
	// Equisatisfiable for both SAT and UNSAT (since `""` matches `shr_byte_re`), and
	// eliminates Z3 5.5.0 seq-regex solver hangs on guarded nested datatype selectors
	// such as `Result<Bytes, String>`.
	liftGuardedByteRegexSelectors(&decls, &assertions)

	// Emit SMT-LIB2 script (inside push/pop).
	collAcc := &CollQuantAccessors{
		SetSeq: func(t sir.Type) string {
			e := reg.Register(t, in.env.lookupType)
			return e.SetSeqSel
		},
		MapAccess: func(collType, elemType sir.Type) (string, string, string) {
			me := reg.Register(collType, in.env.lookupType)
			et := elemType
			if et == nil && me.Key != nil && me.Val != nil {
				et = &sir.NamedType{Module: "", Name: "MapEntry", Kind: sir.SymStruct, Args: []sir.Type{me.Key.Type, me.Val.Type}}
			}
			ee := reg.Register(et, in.env.lookupType)
			return me.MapKeysSel, me.MapValsSel, ee.Ctor
		},
	}

	script := formatVCScript(decls, assertions, collAcc)

	vc := &VC{
		ID:           in.id,
		Kind:         in.kind,
		Polarity:     in.polarity,
		Module:       in.module,
		Package:      in.pkgName,
		IsDependency: in.isDependency,
		HostOp:       in.hostOp,
		DeclName:     in.declName,
		File:         in.file,
		Span:         in.span,
		Message:      in.message,
		Clause:       in.clause,
		Decls:        decls,
		Hypotheses:   hyps,
		Goal:         goal,
		WitnessSyms:  in.witnessSyms,
		Script:       script,
	}

	// -------------------------------------------------------------------------
	// M3: VC-VACUITY ExactForSat / ExactUnderCap / CappedRetryScript
	// -------------------------------------------------------------------------
	if in.polarity == VCPolaritySat {
		computeVacuityExactnessAndRetry(vc, in, baseDecls, baseAssertions, collAcc, invTruncated)
	}

	return vc
}

// liftGuardedByteRegexSelectors rewrites positive-polarity `(str.in_re X shr_byte_re)`
// occurring under a positive implication guard `(=> guard ...)` when X is a non-symbol
// (e.g. nested datatype selector `(bytes_raw (sel_Ok r))`), introducing a fresh raw SMT
// String constant `__re_s_N` with `(= X __re_s_N)` under the guard and `(str.in_re __re_s_N shr_byte_re)`
// at top level. Because `""` satisfies `shr_byte_re`, this transformation is strictly
// equisatisfiable for both SAT and UNSAT while avoiding Z3's seq-regex stalls on guarded selectors.
func liftGuardedByteRegexSelectors(decls *[]SymDecl, assertions *[]Expr) {
	used := make(map[string]bool, len(*decls))
	for _, d := range *decls {
		used[d.Name] = true
	}
	seq := 0
	var extra []Expr
	freshRawStr := func() Expr {
		for {
			name := fmt.Sprintf("__re_s_%d", seq)
			seq++
			if !used[name] {
				used[name] = true
				// Type: nil (raw SMT String, never Sheer UTF-8 String).
				*decls = append(*decls, SymDecl{Name: name, Sort: "String", Type: nil})
				return SymExpr(name, nil)
			}
		}
	}
	var rewritePos func(e Expr, underGuard bool) Expr
	rewritePos = func(e Expr, underGuard bool) Expr {
		if e.Kind != ExprCall {
			return e
		}
		switch e.Op {
		case "and":
			changed := false
			lifted := make(map[string]Expr)
			out := make([]Expr, 0, len(e.Args))
			// First pass: lift `(str.in_re X shr_byte_re)` conjuncts under guard.
			for _, a := range e.Args {
				if underGuard && a.Kind == ExprCall && a.Op == "str.in_re" && len(a.Args) == 2 &&
					a.Args[0].Kind != ExprSym && a.Args[0].Kind != ExprString &&
					a.Args[1].Kind == ExprSym && a.Args[1].SMT() == "shr_byte_re" {
					key := a.Args[0].SMT()
					s, exists := lifted[key]
					if !exists {
						s = freshRawStr()
						lifted[key] = s
						extra = append(extra, StrInByteRe(s))
						out = append(out, Eq(a.Args[0], s))
					}
					changed = true
					continue
				}
				out = append(out, a)
			}
			// Second pass: lift sibling `(<= (str.len X) K)` (with K >= 0) for lifted X
			// to top level as `(<= (str.len __re_s_N) K)`, and recurse on remaining args.
			finalArgs := make([]Expr, 0, len(out))
			for _, a := range out {
				if len(lifted) > 0 && a.Kind == ExprCall && a.Op == "<=" && len(a.Args) == 2 &&
					a.Args[0].Kind == ExprCall && a.Args[0].Op == "str.len" && len(a.Args[0].Args) == 1 &&
					a.Args[1].Kind == ExprInt && a.Args[1].IntVal != nil && a.Args[1].IntVal.Sign() >= 0 {
					if s, ok := lifted[a.Args[0].Args[0].SMT()]; ok {
						extra = append(extra, Le(StrLen(s), a.Args[1]))
						changed = true
						continue
					}
				}
				na := rewritePos(a, underGuard)
				if na.SMT() != a.SMT() {
					changed = true
				}
				finalArgs = append(finalArgs, na)
			}
			if !changed {
				return e
			}
			if len(finalArgs) == 0 {
				return BoolExpr(true)
			}
			return And(finalArgs...)
		case "=>":
			if len(e.Args) == 2 {
				rhs := rewritePos(e.Args[1], true)
				if rhs.SMT() != e.Args[1].SMT() {
					return Implies(e.Args[0], rhs)
				}
			}
		case "str.in_re":
			if underGuard && len(e.Args) == 2 &&
				e.Args[0].Kind != ExprSym && e.Args[0].Kind != ExprString &&
				e.Args[1].Kind == ExprSym && e.Args[1].SMT() == "shr_byte_re" {
				s := freshRawStr()
				extra = append(extra, StrInByteRe(s))
				return Eq(e.Args[0], s)
			}
		}
		return e
	}
	for i, a := range *assertions {
		(*assertions)[i] = rewritePos(a, false)
	}
	if len(extra) > 0 {
		*assertions = append(*assertions, extra...)
	}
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

func formatVCScript(decls []SymDecl, assertions []Expr, collAcc *CollQuantAccessors) string {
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
		s := a.SMTWithCollAccessors(collAcc)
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
	polarity VCPolarity,
	decls []SymDecl,
	assertions []Expr,
	tracked []trackedTerm,
	mapOps []recordedMapOp,
	setOps []recordedSetOp,
	sameOps []recordedSameOp,
	utf8Terms []recordedUtf8Term,
	byteReads []recordedByteRead,
	invBuilder func(term Expr, t sir.Type, isParam bool, truncated *bool) []Expr,
	invTruncated *bool,
) ([]Expr, []Expr) {
	reg := env.reg
	var lemmas []Expr
	var rawAxioms []Expr

	// Collect ground collections, indices, typed ground terms, trim/fmt/seq_eq/M1 UF calls, string literals.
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
	var ordRankCalls []Expr
	ordRankSeen := make(map[string]bool)
	var bytesAtCalls []Expr
	bytesAtSeen := make(map[string]bool)
	var m1Calls []Expr
	m1Seen := make(map[string]bool)
	var strLits []Expr
	strLitSeen := make(map[string]bool)
	hasUtf8Valid := false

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
			if !strLitSeen[e.StrVal] {
				strLitSeen[e.StrVal] = true
				strLits = append(strLits, e)
			}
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
			if strings.HasPrefix(e.Op, "shr_ord_rank_") && len(e.Args) == 1 && !exprMentionsAny(e, boundVars) {
				s := e.SMT()
				if !ordRankSeen[s] {
					ordRankSeen[s] = true
					ordRankCalls = append(ordRankCalls, e)
				}
			}
			if e.Op == "str.to_code" && len(e.Args) == 1 &&
				e.Args[0].Kind == ExprCall && e.Args[0].Op == "str.at" && len(e.Args[0].Args) == 2 &&
				e.Args[0].Args[0].Kind == ExprCall && e.Args[0].Args[0].Op == "bytes_raw" &&
				!exprMentionsAny(e, boundVars) {
				s := e.SMT()
				if !bytesAtSeen[s] {
					bytesAtSeen[s] = true
					bytesAtCalls = append(bytesAtCalls, e)
				}
			}
			if e.Op == "shr_utf8_valid" {
				hasUtf8Valid = true
			}
			if isM1GroundLemmaOp(e.Op) && !exprMentionsAny(e, boundVars) {
				s := e.SMT()
				if !m1Seen[s] {
					m1Seen[s] = true
					m1Calls = append(m1Calls, e)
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

	// 8b. #G1 (L1) Injective Real rank embedding ground injectivity lemmas:
	//     (= (shr_ord_inv_<ID> (shr_ord_rank_<ID> t)) t)
	for _, rc := range ordRankCalls {
		var typeID int
		if _, err := fmt.Sscanf(rc.Op, "shr_ord_rank_%d", &typeID); err == nil {
			invOp := fmt.Sprintf("shr_ord_inv_%d", typeID)
			t := rc.Args[0]
			lemmas = append(lemmas, Eq(CallExpr(invOp, t.Type, rc), t))
		}
	}

	// 8c. #G5 (B5) Quantifier-free byte-range (0..255) ground lemmas for Bytes reads.
	byteReadEmitted := make(map[string]bool)
	emitByteRange := func(raw, idx, guard Expr) {
		if !raw.IsValid() || !idx.IsValid() {
			return
		}
		val := StrToCode(StrAt(raw, idx))
		key := raw.SMT() + "\x00" + idx.SMT() + "\x00" + guard.SMT()
		if byteReadEmitted[key] {
			return
		}
		byteReadEmitted[key] = true
		lemma := Implies(
			And(Le(IntExpr(0), idx), Lt(idx, StrLen(raw))),
			And(Le(IntExpr(0), val), Le(val, IntExpr(255))),
		)
		emitGuarded(guard, lemma)
	}
	for _, br := range byteReads {
		emitByteRange(br.raw, br.idx, br.guard)
	}
	for _, bc := range bytesAtCalls {
		emitByteRange(bc.Args[0].Args[0], bc.Args[0].Args[1], Expr{})
	}

	// 9. M1 Opus B4/B5/B3/B2 Guarded Ground Lemmas.
	for _, mc := range m1Calls {
		lemmas = append(lemmas, buildM1CallGroundLemmas(env, mc, intIndices, hasUtf8Valid)...)
	}

	// 10. Opus B2: Safe UTF-8 validity assertions ONLY when `shr_utf8_valid` is referenced in this VC!
	// NEVER assert shr_utf8_valid on Bytes / bytes_raw or arbitrary ite arms!
	if hasUtf8Valid {
		// Concrete string literals (including raw bytes inside mk_bytes!) get exact utf8.ValidString truth values.
		// Placed in rawAxioms so Fold does not simplify `(shr_utf8_valid lit)` to `true` and drop the axiom!
		for _, lit := range strLits {
			if utf8.ValidString(lit.StrVal) {
				rawAxioms = append(rawAxioms, CallExpr("shr_utf8_valid", sir.TypeBool, lit))
			} else {
				rawAxioms = append(rawAxioms, Not(CallExpr("shr_utf8_valid", sir.TypeBool, lit)))
			}
		}
		// String-typed decls & tracked terms (recursively traversing composites, NEVER descending into Bytes!).
		utf8TermSeen := make(map[string]bool)
		emitUtf8ForTyped := func(term Expr, t sir.Type) {
			if !term.IsValid() || t == nil {
				return
			}
			key := term.SMT()
			if utf8TermSeen[key] {
				return
			}
			utf8TermSeen[key] = true
			lemmas = append(lemmas, buildUtf8ValidForTypedTerm(env, term, t, intIndices, nil)...)
		}
		for _, d := range decls {
			if d.Type != nil {
				sym := SymExpr(d.Name, d.Type)
				emitUtf8ForTyped(sym, d.Type)
				if polarity == VCPolaritySat && isStringType(d.Type) {
					lemmas = append(lemmas, StrInUtf8Re(sym))
				}
			}
		}
		for _, tr := range tracked {
			if tr.typ != nil {
				emitUtf8ForTyped(tr.expr, tr.typ)
			}
		}
		for _, ut := range utf8Terms {
			if ut.term.IsValid() {
				emitGuarded(ut.guard, CallExpr("shr_utf8_valid", sir.TypeBool, ut.term))
			}
		}
		for _, tc := range trimCalls {
			lemmas = append(lemmas, CallExpr("shr_utf8_valid", sir.TypeBool, tc))
		}
		for _, fc := range fmtCalls {
			lemmas = append(lemmas, CallExpr("shr_utf8_valid", sir.TypeBool, fc))
		}
	}

	_ = termsBySortOrder
	return lemmas, rawAxioms
}

func isM1GroundLemmaOp(op string) bool {
	switch op {
	case "shr_wmul_i32", "shr_wmul_i64",
		"shr_band_i32", "shr_band_i64",
		"shr_bor_i32", "shr_bor_i64",
		"shr_bxor_i32", "shr_bxor_i64",
		"shr_shl_i32", "shr_shl_i64",
		"shr_shru_i32", "shr_shru_i64",
		"shr_shrs_i32", "shr_shrs_i64",
		"shr_rotl_i32", "shr_rotl_i64",
		"shr_rotr_i32", "shr_rotr_i64",
		"shr_mul_hi_u64",
		"shr_i64_to_f64",
		"shr_f64_to_bits", "shr_f64_from_bits",
		"shr_is_utf8_boundary",
		"shr_str_split",
		"shr_bytes_from_list":
		return true
	}
	return strings.HasPrefix(op, "shr_map_entries_")
}

func isStringType(t sir.Type) bool {
	if t == nil {
		return false
	}
	t = sir.Prune(t)
	if pt, ok := t.(*sir.PrimType); ok {
		return pt.Kind == sir.PrimString
	}
	if nt, ok := t.(*sir.NamedType); ok {
		return nt.Module == "" && nt.Name == "String"
	}
	return false
}

// buildUtf8ValidForTypedTerm emits `(shr_utf8_valid ...)` ONLY for String-typed leaves
// reachable from a typed Sheer value, strictly skipping TEBytes so Bytes raw data
// NEVER leaks shr_utf8_valid (Opus B2).
func buildUtf8ValidForTypedTerm(env *progEnv, term Expr, t sir.Type, intIndices []Expr, visited []string) []Expr {
	if !term.IsValid() || t == nil {
		return nil
	}
	t = sir.Prune(t)
	if t == nil || sir.IsErrorType(t) {
		return nil
	}
	en := env.reg.Register(t, env.lookupType)
	if slices.Contains(visited, en.ShapeKey) {
		return nil
	}
	nextVisited := append(visited, en.ShapeKey)

	switch en.Kind {
	case TEPrim:
		if isStringType(t) {
			return []Expr{CallExpr("shr_utf8_valid", sir.TypeBool, term)}
		}
		return nil
	case TEBytes:
		// CRITICAL (Opus B2): NEVER assert shr_utf8_valid on Bytes!
		return nil
	case TEList:
		var out []Expr
		for _, idx := range intIndices {
			sub := buildUtf8ValidForTypedTerm(env, SeqNth(term, idx, en.Elem.Type), en.Elem.Type, intIndices, nextVisited)
			if len(sub) > 0 {
				out = append(out, Implies(And(Le(IntExpr(0), idx), Lt(idx, SeqLen(term))), And(sub...)))
			}
		}
		return out
	case TESet:
		var out []Expr
		q := CallExpr(en.SetSeqSel, nil, term)
		for _, idx := range intIndices {
			sub := buildUtf8ValidForTypedTerm(env, SeqNth(q, idx, en.Elem.Type), en.Elem.Type, intIndices, nextVisited)
			if len(sub) > 0 {
				out = append(out, Implies(And(Le(IntExpr(0), idx), Lt(idx, SeqLen(q))), And(sub...)))
			}
		}
		return out
	case TEMap:
		var out []Expr
		ks := CallExpr(en.MapKeysSel, nil, term)
		vs := CallExpr(en.MapValsSel, nil, term)
		for _, idx := range intIndices {
			var conj []Expr
			conj = append(conj, buildUtf8ValidForTypedTerm(env, SeqNth(ks, idx, en.Key.Type), en.Key.Type, intIndices, nextVisited)...)
			conj = append(conj, buildUtf8ValidForTypedTerm(env, SeqNth(vs, idx, en.Val.Type), en.Val.Type, intIndices, nextVisited)...)
			if len(conj) > 0 {
				out = append(out, Implies(And(Le(IntExpr(0), idx), Lt(idx, SeqLen(ks))), And(conj...)))
			}
		}
		return out
	case TEOption:
		sub := buildUtf8ValidForTypedTerm(env, CallExpr(en.SomeSel, en.Elem.Type, term), en.Elem.Type, intIndices, nextVisited)
		if len(sub) > 0 {
			return []Expr{Implies(CallExpr("(_ is "+en.SomeCtor+")", sir.TypeBool, term), And(sub...))}
		}
		return nil
	case TEResult:
		var out []Expr
		subOk := buildUtf8ValidForTypedTerm(env, CallExpr(en.OkSel, en.Key.Type, term), en.Key.Type, intIndices, nextVisited)
		if len(subOk) > 0 {
			out = append(out, Implies(CallExpr("(_ is "+en.OkCtor+")", sir.TypeBool, term), And(subOk...)))
		}
		subErr := buildUtf8ValidForTypedTerm(env, CallExpr(en.ErrSel, en.Val.Type, term), en.Val.Type, intIndices, nextVisited)
		if len(subErr) > 0 {
			out = append(out, Implies(CallExpr("(_ is "+en.ErrCtor+")", sir.TypeBool, term), And(subErr...)))
		}
		return out
	case TEWrapper:
		return buildUtf8ValidForTypedTerm(env, CallExpr(en.WrapValSel, en.Elem.Type, term), en.Elem.Type, intIndices, nextVisited)
	case TETask:
		return buildUtf8ValidForTypedTerm(env, CallExpr(en.TaskValSel, en.Elem.Type, term), en.Elem.Type, intIndices, nextVisited)
	case TEStruct, TEActor:
		var out []Expr
		for _, f := range en.Fields {
			sub := buildUtf8ValidForTypedTerm(env, CallExpr(f.Selector, f.Type, term), f.Type, intIndices, nextVisited)
			if en.NeedsBottom && len(sub) > 0 {
				out = append(out, Implies(CallExpr("(_ is "+en.Ctor+")", sir.TypeBool, term), And(sub...)))
			} else {
				out = append(out, sub...)
			}
		}
		return out
	case TEEnum:
		var out []Expr
		for _, vr := range en.Variants {
			var conj []Expr
			for pi, sel := range vr.Selectors {
				conj = append(conj, buildUtf8ValidForTypedTerm(env, CallExpr(sel, vr.Types[pi], term), vr.Types[pi], intIndices, nextVisited)...)
			}
			if len(conj) > 0 {
				out = append(out, Implies(CallExpr("(_ is "+vr.Ctor+")", sir.TypeBool, term), And(conj...)))
			}
		}
		return out
	default:
		return nil
	}
}

func buildM1CallGroundLemmas(env *progEnv, t Expr, intIndices []Expr, hasUtf8Valid bool) []Expr {
	reg := env.reg
	var out []Expr

	switch t.Op {
	case "shr_wmul_i32", "shr_wmul_i64":
		if len(t.Args) != 2 {
			return nil
		}
		a, b := t.Args[0], t.Args[1]
		inW, wsub, typ := InI32, "shr_wsub_i32", sir.TypeInt32
		if t.Op == "shr_wmul_i64" {
			inW, wsub, typ = InI64, "shr_wsub_i64", sir.TypeInt64
		}
		g := And(inW(a), inW(b))
		out = append(out,
			Implies(g, inW(t)),
			Implies(And(g, Eq(a, IntExpr(0))), Eq(t, IntExpr(0))),
			Implies(And(g, Eq(b, IntExpr(0))), Eq(t, IntExpr(0))),
			Implies(And(g, Eq(a, IntExpr(1))), Eq(t, b)),
			Implies(And(g, Eq(b, IntExpr(1))), Eq(t, a)),
			Implies(And(g, Eq(a, IntExpr(-1))), Eq(t, CallExpr(wsub, typ, IntExpr(0), b))),
			Implies(And(g, Eq(b, IntExpr(-1))), Eq(t, CallExpr(wsub, typ, IntExpr(0), a))),
			Implies(g, Eq(t, CallExpr(t.Op, typ, b, a))),
		)

	case "shr_band_i32", "shr_band_i64":
		if len(t.Args) != 2 {
			return nil
		}
		a, b := t.Args[0], t.Args[1]
		inW, typ := InI32, sir.TypeInt32
		if t.Op == "shr_band_i64" {
			inW, typ = InI64, sir.TypeInt64
		}
		g := And(inW(a), inW(b))
		out = append(out,
			Implies(g, inW(t)),
			Implies(And(g, Or(Ge(a, IntExpr(0)), Ge(b, IntExpr(0)))), Ge(t, IntExpr(0))),
			Implies(And(g, Lt(a, IntExpr(0)), Lt(b, IntExpr(0))), Lt(t, IntExpr(0))),
			Implies(And(g, Ge(a, IntExpr(0))), Le(t, a)),
			Implies(And(g, Ge(b, IntExpr(0))), Le(t, b)),
			Implies(And(g, Lt(a, IntExpr(0)), Lt(b, IntExpr(0))), And(Le(t, a), Le(t, b))),
			Implies(And(g, Eq(a, b)), Eq(t, a)),
			Implies(And(g, Or(Eq(a, IntExpr(0)), Eq(b, IntExpr(0)))), Eq(t, IntExpr(0))),
			Implies(And(g, Eq(a, IntExpr(-1))), Eq(t, b)),
			Implies(And(g, Eq(b, IntExpr(-1))), Eq(t, a)),
			Implies(g, Eq(t, CallExpr(t.Op, typ, b, a))),
		)

	case "shr_bor_i32", "shr_bor_i64":
		if len(t.Args) != 2 {
			return nil
		}
		a, b := t.Args[0], t.Args[1]
		inW, typ := InI32, sir.TypeInt32
		if t.Op == "shr_bor_i64" {
			inW, typ = InI64, sir.TypeInt64
		}
		g := And(inW(a), inW(b))
		out = append(out,
			Implies(g, inW(t)),
			Implies(And(g, Or(Lt(a, IntExpr(0)), Lt(b, IntExpr(0)))), Lt(t, IntExpr(0))),
			Implies(And(g, Ge(a, IntExpr(0)), Ge(b, IntExpr(0))), And(Ge(t, a), Ge(t, b), Le(t, Add(a, b)))),
			Implies(And(g, Lt(a, IntExpr(0))), Ge(t, a)),
			Implies(And(g, Lt(b, IntExpr(0))), Ge(t, b)),
			Implies(And(g, Eq(a, b)), Eq(t, a)),
			Implies(And(g, Eq(a, IntExpr(0))), Eq(t, b)),
			Implies(And(g, Eq(b, IntExpr(0))), Eq(t, a)),
			Implies(And(g, Or(Eq(a, IntExpr(-1)), Eq(b, IntExpr(-1)))), Eq(t, IntExpr(-1))),
			Implies(g, Eq(t, CallExpr(t.Op, typ, b, a))),
		)

	case "shr_bxor_i32", "shr_bxor_i64":
		if len(t.Args) != 2 {
			return nil
		}
		a, b := t.Args[0], t.Args[1]
		inW, typ := InI32, sir.TypeInt32
		if t.Op == "shr_bxor_i64" {
			inW, typ = InI64, sir.TypeInt64
		}
		g := And(inW(a), inW(b))
		out = append(out,
			Implies(g, inW(t)),
			Implies(g, Eq(Lt(t, IntExpr(0)), CallExpr("xor", sir.TypeBool, Lt(a, IntExpr(0)), Lt(b, IntExpr(0))))),
			Implies(And(g, Eq(a, IntExpr(0))), Eq(t, b)),
			Implies(And(g, Eq(b, IntExpr(0))), Eq(t, a)),
			Implies(And(g, Eq(a, IntExpr(-1))), Eq(t, Sub(IntExpr(-1), b))),
			Implies(And(g, Eq(b, IntExpr(-1))), Eq(t, Sub(IntExpr(-1), a))),
			Implies(And(g, Eq(a, b)), Eq(t, IntExpr(0))),
			Implies(g, Eq(t, CallExpr(t.Op, typ, b, a))),
		)

	case "shr_shl_i32", "shr_shl_i64":
		if len(t.Args) != 2 {
			return nil
		}
		a, k := t.Args[0], t.Args[1]
		inW, width := InI32, int64(32)
		if t.Op == "shr_shl_i64" {
			inW, width = InI64, 64
		}
		g := And(inW(a), Le(IntExpr(0), k), Lt(k, IntExpr(width)))
		out = append(out,
			Implies(g, inW(t)),
			Implies(And(g, Eq(k, IntExpr(0))), Eq(t, a)),
			Implies(And(g, Eq(a, IntExpr(0))), Eq(t, IntExpr(0))),
		)

	case "shr_shru_i32", "shr_shru_i64":
		if len(t.Args) != 2 {
			return nil
		}
		a, k := t.Args[0], t.Args[1]
		inW, width := InI32, int64(32)
		if t.Op == "shr_shru_i64" {
			inW, width = InI64, 64
		}
		g := And(inW(a), Le(IntExpr(0), k), Lt(k, IntExpr(width)))
		out = append(out,
			Implies(g, inW(t)),
			Implies(And(g, Eq(k, IntExpr(0))), Eq(t, a)),
			Implies(And(g, Ge(k, IntExpr(1))), Ge(t, IntExpr(0))),
			Implies(And(g, Ge(k, IntExpr(1)), Ge(a, IntExpr(0))), Le(t, a)),
			Implies(And(g, Eq(a, IntExpr(0))), Eq(t, IntExpr(0))),
		)

	case "shr_shrs_i32", "shr_shrs_i64":
		if len(t.Args) != 2 {
			return nil
		}
		a, k := t.Args[0], t.Args[1]
		inW, width := InI32, int64(32)
		if t.Op == "shr_shrs_i64" {
			inW, width = InI64, 64
		}
		g := And(inW(a), Le(IntExpr(0), k), Lt(k, IntExpr(width)))
		out = append(out,
			Implies(g, inW(t)),
			Implies(And(g, Eq(k, IntExpr(0))), Eq(t, a)),
			Implies(And(g, Ge(a, IntExpr(0))), And(Le(IntExpr(0), t), Le(t, a))),
			Implies(And(g, Lt(a, IntExpr(0))), And(Le(a, t), Le(t, IntExpr(-1)))),
		)

	case "shr_rotl_i32", "shr_rotl_i64", "shr_rotr_i32", "shr_rotr_i64":
		if len(t.Args) != 2 {
			return nil
		}
		a, k := t.Args[0], t.Args[1]
		inW, width := InI32, int64(32)
		if strings.HasSuffix(t.Op, "_i64") {
			inW, width = InI64, 64
		}
		g := And(inW(a), Le(IntExpr(0), k), Lt(k, IntExpr(width)))
		out = append(out,
			Implies(g, inW(t)),
			Implies(And(g, Eq(k, IntExpr(0))), Eq(t, a)),
			Implies(And(g, Eq(a, IntExpr(0))), Eq(t, IntExpr(0))),
			Implies(And(g, Eq(a, IntExpr(-1))), Eq(t, IntExpr(-1))),
		)

	case "shr_mul_hi_u64":
		if len(t.Args) != 2 {
			return nil
		}
		a, b := t.Args[0], t.Args[1]
		g := And(InI64(a), InI64(b))
		out = append(out,
			Implies(g, InI64(t)),
			Implies(And(g, Or(Ge(a, IntExpr(0)), Ge(b, IntExpr(0)))), Ge(t, IntExpr(0))),
			Implies(And(g, Ge(a, IntExpr(0))), Le(t, a)),
			Implies(And(g, Ge(b, IntExpr(0))), Le(t, b)),
			Implies(And(g, Or(Eq(a, IntExpr(0)), Eq(a, IntExpr(1)), Eq(b, IntExpr(0)), Eq(b, IntExpr(1)))), Eq(t, IntExpr(0))),
			Implies(g, Eq(t, CallExpr("shr_mul_hi_u64", sir.TypeInt64, b, a))),
		)

	case "shr_i64_to_f64":
		if len(t.Args) != 1 {
			return nil
		}
		a := t.Args[0]
		g := InI64(a)
		exactFP := CallExpr("(_ to_fp 11 53)", sir.TypeFloat64, SymExpr("RNE", nil), CallExpr("to_real", nil, a))
		out = append(out,
			Implies(g, Not(CallExpr("fp.isNaN", sir.TypeBool, t))),
			Implies(g, Not(CallExpr("fp.isInfinite", sir.TypeBool, t))),
			Implies(And(g, Ge(a, IntExpr(-9007199254740992)), Le(a, IntExpr(9007199254740992))), Eq(t, exactFP)),
			Implies(And(g, Eq(a, IntExpr(0))), Eq(t, RawExpr("(_ +zero 11 53)", sir.TypeFloat64))),
			Implies(And(g, Gt(a, IntExpr(0))), And(CallExpr("fp.isPositive", sir.TypeBool, t), Not(CallExpr("fp.isZero", sir.TypeBool, t)))),
			Implies(And(g, Lt(a, IntExpr(0))), And(CallExpr("fp.isNegative", sir.TypeBool, t), Not(CallExpr("fp.isZero", sir.TypeBool, t)))),
		)

	case "shr_f64_to_bits":
		if len(t.Args) != 1 {
			return nil
		}
		x := t.Args[0]
		out = append(out,
			InI64(t),
			Eq(CallExpr("fp.isNaN", sir.TypeBool, x), Eq(t, IntExpr(9221120237041090560))),
			Implies(Not(CallExpr("fp.isNaN", sir.TypeBool, x)), Not(CallExpr("shr_is_f64_nan_bits", sir.TypeBool, t))),
			Eq(CallExpr("fp.isInfinite", sir.TypeBool, x), Or(Eq(t, IntExpr(9218868437227405312)), Eq(t, IntExpr(-4503599627370496)))),
			Eq(Eq(x, RawExpr("(_ +zero 11 53)", sir.TypeFloat64)), Eq(t, IntExpr(0))),
			Eq(Eq(x, RawExpr("(_ -zero 11 53)", sir.TypeFloat64)), Eq(t, IntExpr(minInt64Val))),
			Eq(CallExpr("shr_f64_from_bits", sir.TypeFloat64, t), x),
		)

	case "shr_f64_from_bits":
		if len(t.Args) != 1 {
			return nil
		}
		b := t.Args[0]
		isNanBits := CallExpr("shr_is_f64_nan_bits", sir.TypeBool, b)
		out = append(out,
			Implies(
				InI64(b),
				And(
					Eq(CallExpr("fp.isNaN", sir.TypeBool, t), isNanBits),
					Eq(CallExpr("fp.isInfinite", sir.TypeBool, t), Or(Eq(b, IntExpr(9218868437227405312)), Eq(b, IntExpr(-4503599627370496)))),
					Eq(Eq(t, RawExpr("(_ +zero 11 53)", sir.TypeFloat64)), Eq(b, IntExpr(0))),
					Eq(Eq(t, RawExpr("(_ -zero 11 53)", sir.TypeFloat64)), Eq(b, IntExpr(minInt64Val))),
					Eq(CallExpr("shr_f64_to_bits", sir.TypeInt64, t), Ite(isNanBits, IntExpr(9221120237041090560), b)),
				),
			),
		)

	case "shr_is_utf8_boundary":
		if len(t.Args) != 2 {
			return nil
		}
		str, idx := t.Args[0], t.Args[1]
		code := StrToCode(StrAt(str, idx))
		isCont := And(Le(IntExpr(128), code), Le(code, IntExpr(191)))
		out = append(out,
			Implies(Or(Lt(idx, IntExpr(0)), Gt(idx, StrLen(str))), Not(t)),
			Implies(Eq(idx, IntExpr(0)), t),
			Implies(Eq(idx, StrLen(str)), t),
			Implies(And(Le(IntExpr(0), idx), Lt(idx, StrLen(str))), Eq(t, Not(isCont))),
		)

	case "shr_str_split":
		if len(t.Args) != 2 {
			return nil
		}
		s, sep := t.Args[0], t.Args[1]
		sepPos := Gt(StrLen(sep), IntExpr(0))
		out = append(out,
			Implies(sepPos, And(Ge(SeqLen(t), IntExpr(1)), Le(SeqLen(t), Add(StrLen(s), IntExpr(1))))),
			Implies(And(sepPos, Not(StrContains(s, sep))), Eq(t, SeqUnit(s))),
		)
		for _, idx := range intIndices {
			el := SeqNth(t, idx, sir.TypeString)
			inB := And(Le(IntExpr(0), idx), Lt(idx, SeqLen(t)))
			out = append(out, Implies(inB, StrInByteRe(el)))
			if hasUtf8Valid {
				out = append(out, Implies(inB, CallExpr("shr_utf8_valid", sir.TypeBool, el)))
			}
		}

	case "shr_bytes_from_list":
		if len(t.Args) != 1 {
			return nil
		}
		items := t.Args[0]
		resID := reg.BytesFromListResID()
		if resID < 0 {
			return nil
		}
		resEn := reg.ByID(resID)
		if resEn == nil {
			return nil
		}
		isOk := CallExpr("(_ is "+resEn.OkCtor+")", sir.TypeBool, t)
		isErr := CallExpr("(_ is "+resEn.ErrCtor+")", sir.TypeBool, t)
		okRaw := CallExpr("bytes_raw", sir.TypeString, CallExpr(resEn.OkSel, sir.TypeBytes, t))
		out = append(out,
			Implies(Eq(SeqLen(items), IntExpr(0)), Eq(t, CallExpr(resEn.OkCtor, resEn.Type, CallExpr("mk_bytes", sir.TypeBytes, StringExpr(""))))),
			Implies(isOk, And(Eq(StrLen(okRaw), SeqLen(items)), StrInByteRe(okRaw))),
		)
		for _, idx := range intIndices {
			el := SeqNth(items, idx, sir.TypeInt32)
			inB := And(Le(IntExpr(0), idx), Lt(idx, SeqLen(items)))
			out = append(out,
				Implies(And(isOk, inB), And(Le(IntExpr(0), el), Le(el, IntExpr(255)), Eq(StrToCode(StrAt(okRaw, idx)), el))),
				Implies(And(inB, Or(Lt(el, IntExpr(0)), Gt(el, IntExpr(255)))), isErr),
			)
		}

	default:
		if strings.HasPrefix(t.Op, "shr_map_entries_") && len(t.Args) == 1 {
			var mapID int
			if _, err := fmt.Sscanf(t.Op, "shr_map_entries_%d", &mapID); err == nil {
				mapEntry := reg.ByID(mapID)
				if mapEntry != nil && mapEntry.Kind == TEMap {
					m := t.Args[0]
					ks := CallExpr(mapEntry.MapKeysSel, nil, m)
					vs := CallExpr(mapEntry.MapValsSel, nil, m)
					entryType := &sir.NamedType{Module: "", Name: "MapEntry", Kind: sir.SymStruct, Args: []sir.Type{mapEntry.Key.Type, mapEntry.Val.Type}}
					entryEn := reg.Register(entryType, env.lookupType)
					out = append(out,
						Eq(SeqLen(t), SeqLen(ks)),
						Implies(Eq(SeqLen(ks), IntExpr(0)), Eq(t, EmptySeqExpr(entryEn, nil))),
					)
					for _, idx := range intIndices {
						out = append(out, Implies(
							And(Le(IntExpr(0), idx), Lt(idx, SeqLen(ks))),
							Eq(
								SeqNth(t, idx, entryType),
								CallExpr(entryEn.Ctor, entryType, SeqNth(ks, idx, mapEntry.Key.Type), SeqNth(vs, idx, mapEntry.Val.Type)),
							),
						))
					}
				}
			}
		}
	}

	return out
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
			case "Result", "MapEntry":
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
	collAcc *CollQuantAccessors,
	invTruncated bool,
) {
	env := in.env
	reg := env.reg

	// 1. Scan assertions for over-approximating UFs, quantifiers, and byte-regex constraints.
	hasOverApproxUF := false
	hasQuant := false
	hasByteRegex := false
	var scanExpr func(e Expr)
	scanExpr = func(e Expr) {
		switch e.Kind {
		case ExprCall:
			if isOverApproxOp(reg, e.Op) {
				hasOverApproxUF = true
			}
			if e.Op == "str.in_re" {
				hasByteRegex = true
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
		if hasByteRegex {
			// Build a strictly strengthened length-capped retry script (`str.len <= 4` on
			// byte-regex strings) for Z3's seq-regex solver when an unconstrained SAT
			// query times out. Sound because every model of the strengthened formula is
			// a model of the exact original formula; if capped retry returns unsat or
			// unknown, RunL2 stays fail-closed (never claiming StatusRefuted).
			capDecls := append([]SymDecl(nil), decls...)
			capAssertions := append([]Expr(nil), assertions...)
			liftGuardedByteRegexSelectors(&capDecls, &capAssertions)
			addByteRegexLenCaps(&capAssertions, 4)
			vc.CappedRetryScript = formatVCScript(capDecls, capAssertions, collAcc)
			vc.ExactUnderCap = true
		}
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
			if isOverApproxOp(reg, e.Op) {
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

	vc.CappedRetryScript = formatVCScript(capDecls, capAssertions, collAcc)
	vc.ExactUnderCap = unrollExact && !stillHasQuantOrUF
}

// addByteRegexLenCaps appends sound strengthening bounds `(<= (str.len target) maxLen)`
// for every deterministic distinct `target` occurring in `(str.in_re target shr_byte_re)`
// inside `assertions` that does not reference any let- or quantifier-bound variable.
// Used exclusively in VC-VACUITY `CappedRetryScript` (timeout/unknown fallback) so Z3's
// seq-regex solver can find a short valid byte witness without unrolling `re.*` across
// `2^31 - 1` lengths.
func addByteRegexLenCaps(assertions *[]Expr, maxLen int64) {
	seen := make(map[string]bool)
	var targets []Expr
	var scan func(e Expr, bound []string)
	scan = func(e Expr, bound []string) {
		switch e.Kind {
		case ExprCall:
			if e.Op == "str.in_re" && len(e.Args) == 2 && e.Args[1].SMT() == "shr_byte_re" {
				if exprMentionsAny(e.Args[0], bound) {
					return
				}
				key := e.Args[0].SMT()
				if !seen[key] {
					seen[key] = true
					targets = append(targets, e.Args[0])
				}
				return
			}
			for _, a := range e.Args {
				scan(a, bound)
			}
		case ExprLet:
			nextBound := slices.Clone(bound)
			for _, bd := range e.Bindings {
				scan(bd.Value, bound)
				if bd.Name != "" {
					nextBound = append(nextBound, bd.Name)
				}
			}
			if e.Body != nil {
				scan(*e.Body, nextBound)
			}
		case ExprForall, ExprExists:
			nextBound := slices.Clone(bound)
			if e.QVar != "" {
				nextBound = append(nextBound, e.QVar)
			}
			if e.Body != nil {
				scan(*e.Body, nextBound)
			}
		}
	}
	for _, a := range *assertions {
		scan(a, nil)
	}
	for _, tgt := range targets {
		*assertions = append(*assertions, Le(StrLen(tgt), IntExpr(maxLen)))
	}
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
		if kT, vT, isMap := sir.IsMapType(e.QCollType); isMap {
			me := env.reg.Register(e.QCollType, env.lookupType)
			ks := CallExpr(me.MapKeysSel, nil, *e.QColl)
			vs := CallExpr(me.MapValsSel, nil, *e.QColl)
			et := e.QElemType
			if et == nil {
				et = &sir.NamedType{Module: "", Name: "MapEntry", Kind: sir.SymStruct, Args: []sir.Type{kT, vT}}
			}
			entryEn := env.reg.Register(et, env.lookupType)
			terms := make([]Expr, 0, capLen)
			allOk := true
			for idx := 0; idx < capLen; idx++ {
				elem := CallExpr(entryEn.Ctor, et, SeqNth(ks, IntExpr(int64(idx)), kT), SeqNth(vs, IntExpr(int64(idx)), vT))
				guard := Gt(SeqLen(ks), IntExpr(int64(idx)))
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

func isOverApproxOp(reg *TypeRegistry, op string) bool {
	switch op {
	case "shr_str_trim",
		"shr_wmul_i32", "shr_wmul_i64",
		"shr_band_i32", "shr_band_i64",
		"shr_bor_i32", "shr_bor_i64",
		"shr_bxor_i32", "shr_bxor_i64",
		"shr_shl_i32", "shr_shl_i64",
		"shr_shru_i32", "shr_shru_i64",
		"shr_shrs_i32", "shr_shrs_i64",
		"shr_rotl_i32", "shr_rotl_i64",
		"shr_rotr_i32", "shr_rotr_i64",
		"shr_mul_hi_u64",
		"shr_i64_to_f64",
		"shr_f64_to_bits", "shr_f64_from_bits",
		"shr_utf8_valid", "shr_is_utf8_boundary",
		"shr_str_split", "shr_bytes_from_list":
		return true
	}
	if reg != nil && reg.IsRecursiveEqOp(op) {
		return true
	}
	return strings.HasPrefix(op, "shr_fmt_") ||
		strings.HasPrefix(op, "shr_set_same_") ||
		strings.HasPrefix(op, "shr_map_same_") ||
		strings.HasPrefix(op, "shr_map_entries_") ||
		strings.HasPrefix(op, "shr_seq_eq_") ||
		strings.HasPrefix(op, "shr_ord_rank_") ||
		strings.HasPrefix(op, "shr_ord_inv_") ||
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
