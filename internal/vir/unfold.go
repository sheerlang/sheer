package vir

import (
	"fmt"
	"math"
	"math/big"
	"slices"
	"strconv"
	"strings"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/sir"
	"github.com/sheerlang/sheer/internal/stdembed"
)

const (
	maxUnfoldDepth       = 32
	maxListWithCapacity  = 16 * 1024 * 1024
	maxBytesWithCapacity = 64 * 1024 * 1024
	minInt32Val          = -2147483648
	maxInt32Val          = 2147483647
	minInt64Val          = -9223372036854775808
	maxInt64Val          = 9223372036854775807
)

// progEnv holds indexed read-only AST/SIR lookups and shared TypeRegistry for lowering.
type progEnv struct {
	prog       *sir.Program
	reg        *TypeRegistry
	nsPrefix   string // "", "base__", or "head__"
	diags      *[]cst.Diagnostic
	constAST   map[string]*cst.ConstDecl
	typeAST    map[string]*cst.TypeDecl
	actorAST   map[string]*cst.ActorDecl
	fnAST      map[string]*cst.FnDecl
	constModOf map[string]*sir.Module
}

func newProgEnv(prog *sir.Program, reg *TypeRegistry, nsPrefix string, diags *[]cst.Diagnostic) *progEnv {
	env := &progEnv{
		prog:       prog,
		reg:        reg,
		nsPrefix:   nsPrefix,
		diags:      diags,
		constAST:   make(map[string]*cst.ConstDecl),
		typeAST:    make(map[string]*cst.TypeDecl),
		actorAST:   make(map[string]*cst.ActorDecl),
		fnAST:      make(map[string]*cst.FnDecl),
		constModOf: make(map[string]*sir.Module),
	}
	if prog == nil {
		return env
	}
	indexMod := func(mod *sir.Module) {
		if mod == nil || mod.File == nil {
			return
		}
		for _, decl := range mod.File.Decls {
			switch d := decl.(type) {
			case *cst.ConstDecl:
				key := mod.Path + "." + d.Name
				env.constAST[key] = d
				env.constModOf[key] = mod
			case *cst.TypeDecl:
				env.typeAST[mod.Path+"."+d.Name] = d
			case *cst.ActorDecl:
				env.actorAST[mod.Path+"."+d.Name] = d
			case *cst.FnDecl:
				if d.ReceiverType != "" {
					env.fnAST[mod.Path+"."+d.ReceiverType+"."+d.Name] = d
				} else {
					env.fnAST[mod.Path+"."+d.Name] = d
				}
			}
		}
	}
	for _, mod := range prog.StdModules {
		indexMod(mod)
	}
	for _, mod := range prog.Modules {
		indexMod(mod)
	}
	return env
}

func (e *progEnv) lookupType(mod, name string) *sir.TypeDeclInfo {
	if e.prog == nil {
		return nil
	}
	return e.prog.LookupType(mod, name)
}

func (e *progEnv) lookupConstAST(mod, name string) *cst.ConstDecl {
	return e.constAST[mod+"."+name]
}

func (e *progEnv) lookupTypeAST(mod, name string) *cst.TypeDecl {
	return e.typeAST[mod+"."+name]
}

func (e *progEnv) lookupActorAST(mod, name string) *cst.ActorDecl {
	return e.actorAST[mod+"."+name]
}

func (e *progEnv) addDiag(file string, span cst.Span, code, msg string) {
	if e.diags == nil {
		return
	}
	*e.diags = append(*e.diags, cst.Diagnostic{
		Code:     code,
		Severity: cst.SeverityError,
		File:     file,
		Span:     span,
		Message:  msg,
	})
}

// -----------------------------------------------------------------------------
// Lowering Context & Pure SSA State
// -----------------------------------------------------------------------------

type localVar struct {
	name      string
	expr      Expr
	typ       sir.Type
	mutable   bool
	isParam   bool // true if derived from entry param / actor s_pre / external return
	isOld     bool // true if part of entry snapshot
	inEnsures bool // true if bound inside an ensures clause (visible inside old(...))
}

type actorStateVar struct {
	name string
	expr Expr
	typ  sir.Type
}

type mapSpineEntry struct {
	key Expr
	val Expr
}

type spineEntry struct {
	sym      string
	isMap    bool
	setElems []Expr
	mapPairs []mapSpineEntry
}

type returnBranch struct {
	cond       Expr
	val        Expr
	selfVal    Expr
	actorState []actorStateVar
	mutParams  []localVar
}

// fnLowerCtx holds shared mutable collections across all forked paths of one declaration.
type fnLowerCtx struct {
	env           *progEnv
	mod           *sir.Module
	declName      string
	file          string
	fnSig         *sir.FnSig
	fnReturnType  sir.Type
	ensures       []*cst.ContractClause
	lspTargetMod  string
	lspTargetOps  *sir.FnSig
	lspEnsures    []*cst.ContractClause
	lspParamSyms  []string
	lspTypeNames  []string
	lspTypeArgs   []sir.Type
	actorInfo     *sir.TypeDeclInfo
	actorDecl     *cst.ActorDecl
	inActorExcl   bool
	emitVCs       bool
	nextSym       int
	vcSeq         int
	decls         []SymDecl
	declSet       map[string]bool
	witnessSyms   []WitnessSym
	vcs           *[]*VC
	hadError      bool
}

func (c *fnLowerCtx) freshSym(prefix string, typ sir.Type) Expr {
	id := c.nextSym
	c.nextSym++
	name := fmt.Sprintf("%s%s_%d", c.env.nsPrefix, prefix, id)
	en := c.env.reg.Register(typ, c.env.lookupType)
	if !c.declSet[name] {
		c.declSet[name] = true
		c.decls = append(c.decls, SymDecl{Name: name, Sort: en.Sort, Type: typ})
	}
	return SymExpr(name, typ)
}

func (c *fnLowerCtx) declareFixedSym(name string, typ sir.Type) Expr {
	en := c.env.reg.Register(typ, c.env.lookupType)
	if !c.declSet[name] {
		c.declSet[name] = true
		c.decls = append(c.decls, SymDecl{Name: name, Sort: en.Sort, Type: typ})
	}
	return SymExpr(name, typ)
}

func (c *fnLowerCtx) addWitness(sym, role, sheerVar string, typ sir.Type, paramIdx int) {
	c.witnessSyms = append(c.witnessSyms, WitnessSym{
		SMTSym:     sym,
		Role:       role,
		SheerVar:   sheerVar,
		Type:       typ,
		ParamIndex: paramIdx,
	})
}

func (c *fnLowerCtx) nextVCID(kind VCKind) string {
	idx := c.vcSeq
	c.vcSeq++
	modPath := ""
	if c.mod != nil {
		modPath = c.mod.Path
	}
	return fmt.Sprintf("%s.%s#%d:%s", modPath, c.declName, idx, string(kind))
}

// lowerState holds path-sensitive SSA environment for one execution path.
type lowerState struct {
	ctx                      *fnLowerCtx
	curMod                   *sir.Module
	hyps                     []Expr
	locals                   []localVar
	oldLocals                []localVar
	ctorParamCount           int
	paramCount               int
	currentRetType           sir.Type
	selfVal                  Expr
	selfType                 sir.Type
	oldSelfVal               Expr
	actorState               []actorStateVar
	oldActorState            []actorStateVar
	ctorParams               []localVar
	resultVal                Expr
	hasResult                bool
	tracked                  []trackedTerm
	mapOps                   []recordedMapOp
	setOps                   []recordedSetOp
	sameOps                  []recordedSameOp
	utf8Terms                []recordedUtf8Term
	byteReads                []recordedByteRead
	spines                   []spineEntry
	returned                 bool
	inContract               bool
	inQuantBody              bool
	quantDepth               int
	quantVars                []Expr
	inOld                    bool
	inEnsures                bool
	inUnfold                 bool
	unfoldReturns            *[]returnBranch
	unfoldLets               []LetBinding
	unfoldConds              []Expr
	unfoldBaseLet            int
	unfoldBaseCond           int
	hasTruncatedRecursiveInv bool
	callStack                []string
	constStack               []string
	typeSubstNames           []string
	typeSubstVals            []sir.Type
}

func (s *lowerState) fork() *lowerState {
	cp := *s
	cp.hyps = append([]Expr(nil), s.hyps...)
	cp.locals = append([]localVar(nil), s.locals...)
	cp.oldLocals = append([]localVar(nil), s.oldLocals...)
	cp.actorState = append([]actorStateVar(nil), s.actorState...)
	cp.oldActorState = append([]actorStateVar(nil), s.oldActorState...)
	cp.ctorParams = append([]localVar(nil), s.ctorParams...)
	cp.tracked = append([]trackedTerm(nil), s.tracked...)
	cp.mapOps = append([]recordedMapOp(nil), s.mapOps...)
	cp.setOps = append([]recordedSetOp(nil), s.setOps...)
	cp.sameOps = append([]recordedSameOp(nil), s.sameOps...)
	cp.utf8Terms = append([]recordedUtf8Term(nil), s.utf8Terms...)
	cp.byteReads = append([]recordedByteRead(nil), s.byteReads...)
	cp.spines = append([]spineEntry(nil), s.spines...)
	cp.unfoldLets = append([]LetBinding(nil), s.unfoldLets...)
	cp.unfoldConds = append([]Expr(nil), s.unfoldConds...)
	cp.callStack = append([]string(nil), s.callStack...)
	cp.constStack = append([]string(nil), s.constStack...)
	cp.typeSubstNames = append([]string(nil), s.typeSubstNames...)
	cp.typeSubstVals = append([]sir.Type(nil), s.typeSubstVals...)
	cp.quantVars = append([]Expr(nil), s.quantVars...)
	return &cp
}

func (s *lowerState) addHyp(e Expr) {
	if !e.IsValid() {
		return
	}
	fe := Fold(e)
	if fe.Kind == ExprBool && fe.BoolVal {
		return
	}
	s.hyps = append(s.hyps, fe)
}

func (s *lowerState) addPathCond(e Expr) {
	if !e.IsValid() {
		return
	}
	fe := Fold(e)
	if fe.Kind == ExprBool && fe.BoolVal {
		return
	}
	if s.inUnfold {
		s.unfoldConds = append(s.unfoldConds, fe)
	} else {
		s.hyps = append(s.hyps, fe)
	}
}

func (s *lowerState) bindUnfoldLet(prefix string, val Expr, typ sir.Type) Expr {
	id := s.ctx.nextSym
	s.ctx.nextSym++
	name := fmt.Sprintf("__%s_%d", prefix, id)
	fv := Fold(val)
	if fv.Type == nil {
		fv.Type = typ
	}
	s.unfoldLets = append(s.unfoldLets, LetBinding{Name: name, Value: fv, Type: typ})
	return SymExpr(name, typ)
}

// wrapUnfoldLets nests sequential SMT-LIB2 `(let ((k v)) ...)` bindings around body,
// skipping bindings that are not referenced in the inner body.
func wrapUnfoldLets(lets []LetBinding, body Expr) Expr {
	if len(lets) == 0 || !body.IsValid() {
		return body
	}
	res := body
	for i := len(lets) - 1; i >= 0; i-- {
		if !exprMentionsAny(res, []string{lets[i].Name}) {
			continue
		}
		res = LetExpr([]LetBinding{lets[i]}, res)
	}
	return res
}

// expandUnfoldLets substitutes active unfold let-bindings in reverse order (last-bound first)
// so an expression contains zero free unfold-let symbols.
func expandUnfoldLets(e Expr, lets []LetBinding) Expr {
	if !e.IsValid() || len(lets) == 0 {
		return e
	}
	res := e
	for i := len(lets) - 1; i >= 0; i-- {
		if exprMentionsAny(res, []string{lets[i].Name}) {
			res = SubstExpr(res, lets[i].Name, lets[i].Value)
		}
	}
	return Fold(res)
}

// closeOverUnfoldLets closes e over all active s.unfoldLets bindings (preserving linear DAG size
// via SMT-LIB2 let bindings) so e contains zero free unfold-let symbols when placed in top-level assertions.
func (s *lowerState) closeOverUnfoldLets(e Expr) Expr {
	if !e.IsValid() || len(s.unfoldLets) == 0 {
		return e
	}
	return Fold(wrapUnfoldLets(s.unfoldLets, e))
}

func (s *lowerState) recordUtf8Valid(term Expr) {
	if !term.IsValid() || s.quantDepth > 0 {
		return
	}
	rec := recordedUtf8Term{term: s.closeOverUnfoldLets(term)}
	if len(s.unfoldConds) > 0 {
		rec.guard = s.closeOverUnfoldLets(And(s.unfoldConds...))
	}
	s.utf8Terms = append(s.utf8Terms, rec)
}

func (s *lowerState) recordByteRead(raw, idx Expr) {
	if !raw.IsValid() || !idx.IsValid() || s.quantDepth > 0 {
		return
	}
	rec := recordedByteRead{
		raw: s.closeOverUnfoldLets(raw),
		idx: s.closeOverUnfoldLets(idx),
	}
	if len(s.unfoldConds) > 0 {
		rec.guard = s.closeOverUnfoldLets(And(s.unfoldConds...))
	}
	s.byteReads = append(s.byteReads, rec)
}

func (s *lowerState) trackTerm(e Expr, t sir.Type, isParam bool) {
	if !e.IsValid() || t == nil {
		return
	}
	t = s.substType(t)
	if len(s.unfoldLets) > 0 {
		s.tracked = append(s.tracked, trackedTerm{expr: s.closeOverUnfoldLets(e), typ: t, isParam: isParam})
		invs := s.buildTypeInv(e, t, isParam, &s.hasTruncatedRecursiveInv)
		for _, inv := range invs {
			s.addPathCond(inv)
		}
		return
	}
	s.tracked = append(s.tracked, trackedTerm{expr: e, typ: t, isParam: isParam})
	invs := s.buildTypeInv(e, t, isParam, &s.hasTruncatedRecursiveInv)
	for _, inv := range invs {
		s.addHyp(inv)
	}
}

func (s *lowerState) substType(t sir.Type) sir.Type {
	if t == nil {
		return nil
	}
	t = sir.Prune(t)
	if len(s.typeSubstNames) == 0 {
		return t
	}
	return substTypeParamsByNames(t, s.typeSubstNames, s.typeSubstVals)
}

func (s *lowerState) exprType(expr cst.Expr) sir.Type {
	if expr == nil || s.ctx.env.prog == nil {
		return sir.TypeUnit
	}
	t := s.ctx.env.prog.ExprTypes[expr]
	if t == nil {
		if pe, ok := expr.(*cst.ParenExpr); ok && pe != nil {
			t = s.ctx.env.prog.ExprTypes[pe.Inner]
		}
	}
	if t == nil {
		return sir.TypeUnit
	}
	return s.substType(sir.Prune(t))
}

func (s *lowerState) lookupLocal(name string) (*localVar, int) {
	if s.inOld {
		// Inside old(...): check ensures-local bindings first (match pattern vars / quantifier vars),
		// then fall back to entry snapshot oldLocals (matches interp reparentScopesAbove!).
		for i := len(s.locals) - 1; i >= 0; i-- {
			if s.locals[i].name == name && s.locals[i].inEnsures {
				return &s.locals[i], i
			}
		}
		for i := len(s.oldLocals) - 1; i >= 0; i-- {
			if s.oldLocals[i].name == name {
				return &s.oldLocals[i], i
			}
		}
	}
	for i := len(s.locals) - 1; i >= 0; i-- {
		if s.locals[i].name == name {
			return &s.locals[i], i
		}
	}
	for i := len(s.ctorParams) - 1; i >= 0; i-- {
		if s.ctorParams[i].name == name {
			return &s.ctorParams[i], -1
		}
	}
	return nil, -1
}

func (s *lowerState) bindLocal(name string, expr Expr, typ sir.Type, mutable, isParam bool) {
	st := s.substType(typ)
	s.locals = append(s.locals, localVar{
		name:      name,
		expr:      expr,
		typ:       st,
		mutable:   mutable,
		isParam:   isParam,
		inEnsures: s.inEnsures,
	})
	// P0-1: keep s.selfVal strictly synchronized with the "self" local binding.
	if name == "self" {
		s.selfVal = expr
		if s.selfType == nil {
			s.selfType = st
		}
	}
}

func (s *lowerState) updateLocal(name string, expr Expr, isParam bool) bool {
	updated := false
	for i := len(s.locals) - 1; i >= 0; i-- {
		if s.locals[i].name == name {
			s.locals[i].expr = expr
			s.locals[i].isParam = isParam
			updated = true
			break
		}
	}
	// P0-1: ALWAYS synchronize s.selfVal when the "self" local slot is updated!
	if name == "self" {
		s.selfVal = expr
		updated = true
	}
	return updated
}

func (s *lowerState) lookupActorState(name string) (Expr, sir.Type, bool) {
	list := s.actorState
	if s.inOld {
		list = s.oldActorState
	}
	for i := range list {
		if list[i].name == name {
			return list[i].expr, list[i].typ, true
		}
	}
	return Expr{}, nil, false
}

func (s *lowerState) updateActorState(name string, expr Expr) bool {
	for i := range s.actorState {
		if s.actorState[i].name == name {
			s.actorState[i].expr = expr
			return true
		}
	}
	return false
}

func (s *lowerState) setSpine(sym string, isMap bool, setElems []Expr, mapPairs []mapSpineEntry) {
	for i := range s.spines {
		if s.spines[i].sym == sym {
			s.spines[i] = spineEntry{sym: sym, isMap: isMap, setElems: setElems, mapPairs: mapPairs}
			return
		}
	}
	s.spines = append(s.spines, spineEntry{sym: sym, isMap: isMap, setElems: setElems, mapPairs: mapPairs})
}

func (s *lowerState) getSpine(e Expr) (*spineEntry, bool) {
	if e.Kind != ExprSym {
		return nil, false
	}
	for i := range s.spines {
		if s.spines[i].sym == e.StrVal {
			return &s.spines[i], true
		}
	}
	return nil, false
}

func (s *lowerState) clearSpine(sym string) {
	for i := range s.spines {
		if s.spines[i].sym == sym {
			s.spines = append(s.spines[:i], s.spines[i+1:]...)
			return
		}
	}
}

// emitVC builds and records a VC on the current path (when emitVCs is enabled).
func (s *lowerState) emitVC(kind VCKind, polarity VCPolarity, span cst.Span, msg string, clause *cst.ContractClause, goal Expr) {
	if !s.ctx.emitVCs || s.ctx.vcs == nil {
		return
	}
	modPath := ""
	pkgName := ""
	isDep := false
	if s.ctx.mod != nil {
		modPath = s.ctx.mod.Path
		pkgName = s.ctx.mod.Package
		isDep = s.ctx.mod.IsExternal
	}
	// P0-6: When emitting an AoRTE / requires / assert VC from inside pure helper unfolding,
	// close the goal over all active unfold let-bindings and path conditions!
	if polarity == VCPolarityUnsat && goal.IsValid() && (len(s.unfoldLets) > 0 || len(s.unfoldConds) > 0) {
		g := goal
		if len(s.unfoldConds) > 0 {
			g = Implies(And(s.unfoldConds...), g)
		}
		goal = wrapUnfoldLets(s.unfoldLets, g)
	}
	var hostOp stdembed.HostOpID
	if s.ctx.fnSig != nil {
		hostOp = s.ctx.fnSig.HostOp
	}
	vc := finalizeVC(vcBuildInput{
		id:                       s.ctx.nextVCID(kind),
		kind:                     kind,
		polarity:                 polarity,
		module:                   modPath,
		pkgName:                  pkgName,
		isDependency:             isDep,
		hostOp:                   hostOp,
		declName:                 s.ctx.declName,
		file:                     s.ctx.file,
		span:                     span,
		message:                  msg,
		clause:                   clause,
		decls:                    s.ctx.decls,
		hyps:                     pruneDeadTesterImplications(s.hyps),
		goal:                     goal,
		witnessSyms:              s.ctx.witnessSyms,
		tracked:                  s.tracked,
		mapOps:                   s.mapOps,
		setOps:                   s.setOps,
		sameOps:                  s.sameOps,
		utf8Terms:                s.utf8Terms,
		byteReads:                s.byteReads,
		invBuilder:               s.makeInvBuilder(),
		hasTruncatedRecursiveInv: s.hasTruncatedRecursiveInv,
		env:                      s.ctx.env,
	})
	*s.ctx.vcs = append(*s.ctx.vcs, vc)
}

// pruneDeadTesterImplications drops tautologically true implications of the form
// `(=> ((_ is C2) x) body)` when `((_ is C1) x)` with `C1 != C2` (or `(not ((_ is C2) x))`)
// is already asserted in `hyps`. Because SMT-LIB2 datatype constructors are pairwise
// disjoint, such implications are logically equivalent to `true`, and removing them
// prevents Z3's `seq` regex solver from splitting on dead-branch selector terms
// (e.g., `str.in_re (sel_Err_2_0 r) shr_byte_re` when `((_ is mk_Ok_2) r)` holds).
func pruneDeadTesterImplications(hyps []Expr) []Expr {
	if len(hyps) < 2 {
		return hyps
	}
	posTesters := make(map[string]map[string]bool)
	negTesters := make(map[string]map[string]bool)
	for _, h := range hyps {
		if h.Kind == ExprCall && strings.HasPrefix(h.Op, "(_ is ") && len(h.Args) == 1 {
			k := h.Args[0].SMT()
			if posTesters[k] == nil {
				posTesters[k] = make(map[string]bool)
			}
			posTesters[k][h.Op] = true
		} else if h.Kind == ExprCall && h.Op == "not" && len(h.Args) == 1 {
			inner := h.Args[0]
			if inner.Kind == ExprCall && strings.HasPrefix(inner.Op, "(_ is ") && len(inner.Args) == 1 {
				k := inner.Args[0].SMT()
				if negTesters[k] == nil {
					negTesters[k] = make(map[string]bool)
				}
				negTesters[k][inner.Op] = true
			}
		}
	}
	if len(posTesters) == 0 && len(negTesters) == 0 {
		return hyps
	}
	out := make([]Expr, 0, len(hyps))
	for _, h := range hyps {
		if h.Kind == ExprCall && h.Op == "=>" && len(h.Args) == 2 {
			ant := h.Args[0]
			if ant.Kind == ExprCall && strings.HasPrefix(ant.Op, "(_ is ") && len(ant.Args) == 1 {
				k := ant.Args[0].SMT()
				dead := false
				if negTesters[k][ant.Op] {
					dead = true
				} else if ps := posTesters[k]; len(ps) > 1 || (len(ps) == 1 && !ps[ant.Op]) {
					dead = true
				}
				if dead {
					continue
				}
			}
		}
		out = append(out, h)
	}
	return out
}

func (s *lowerState) makeInvBuilder() func(term Expr, t sir.Type, isParam bool, truncated *bool) []Expr {
	return func(term Expr, t sir.Type, isParam bool, truncated *bool) []Expr {
		return s.buildTypeInv(term, t, isParam, truncated)
	}
}

// -----------------------------------------------------------------------------
// Recursive StructuralInv & ParamInv (M5 + P1-8 + P0-7 + Spec §5.2)
// -----------------------------------------------------------------------------

// buildTypeInv generates StructuralInv (and ParamInv length bounds when isParam == true)
// recursively through arbitrary finite nesting of struct fields, enum payloads, Option/Result,
// wrappers, and actor ctors (P0-7: no arbitrary depth cutoff; tracks active recursion cycles).
func (s *lowerState) buildTypeInv(term Expr, t sir.Type, isParam bool, truncated *bool) []Expr {
	return s.buildTypeInvRec(term, t, isParam, nil, truncated)
}

func (s *lowerState) buildTypeInvRec(term Expr, t sir.Type, isParam bool, visited []string, truncated *bool) []Expr {
	if !term.IsValid() || t == nil {
		return nil
	}
	t = s.substType(sir.Prune(t))
	if t == nil || sir.IsErrorType(t) {
		return nil
	}
	env := s.ctx.env
	reg := env.reg
	en := reg.Register(t, env.lookupType)

	// P0-7: Stop ONLY on genuine recursive type cycles (same ShapeKey on active DFS stack),
	// recording truncation so VC-VACUITY sets ExactForSat = false.
	if slices.Contains(visited, en.ShapeKey) {
		if truncated != nil {
			*truncated = true
		}
		return nil
	}
	nextVisited := append(visited, en.ShapeKey)
	var out []Expr

	// P0-3: exclude synthetic mk_bottom_<TypeID> constructor on nested-recursive datatypes.
	if en.NeedsBottom && en.BottomCtor != "" {
		out = append(out, Not(CallExpr("(_ is "+en.BottomCtor+")", sir.TypeBool, term)))
	}

	switch en.Kind {
	case TEPrim:
		if pt, ok := t.(*sir.PrimType); ok {
			switch pt.Kind {
			case sir.PrimInt32:
				out = append(out, InI32(term))
			case sir.PrimInt64:
				out = append(out, InI64(term))
			case sir.PrimString:
				out = append(out, StrInByteRe(term))
				if isParam {
					// P1-8: ONLY ParamInv carries <= MaxInt32 length bound!
					out = append(out, Le(StrLen(term), IntExpr(maxInt32Val)))
				}
			}
		} else if nt, ok := t.(*sir.NamedType); ok && nt.Module == "" {
			switch nt.Name {
			case "Int32":
				out = append(out, InI32(term))
			case "Int64":
				out = append(out, InI64(term))
			case "String":
				out = append(out, StrInByteRe(term))
				if isParam {
					out = append(out, Le(StrLen(term), IntExpr(maxInt32Val)))
				}
			}
		}
	case TEBytes:
		raw := CallExpr("bytes_raw", sir.TypeString, term)
		out = append(out, StrInByteRe(raw))
		if isParam {
			out = append(out, Le(StrLen(raw), IntExpr(maxInt32Val)))
		}
	case TEList:
		if isParam {
			out = append(out, Le(SeqLen(term), IntExpr(maxInt32Val)))
		}
	case TESet:
		q := CallExpr(en.SetSeqSel, nil, term)
		if isParam {
			out = append(out, Le(SeqLen(q), IntExpr(maxInt32Val)))
		}
	case TEMap:
		ks := CallExpr(en.MapKeysSel, nil, term)
		vs := CallExpr(en.MapValsSel, nil, term)
		out = append(out, Eq(SeqLen(ks), SeqLen(vs)))
		if isParam {
			out = append(out, Le(SeqLen(ks), IntExpr(maxInt32Val)))
		}
	case TEOption:
		sub := s.buildTypeInvRec(CallExpr(en.SomeSel, en.Elem.Type, term), en.Elem.Type, isParam, nextVisited, truncated)
		if len(sub) > 0 {
			out = append(out, Implies(CallExpr("(_ is "+en.SomeCtor+")", sir.TypeBool, term), And(sub...)))
		}
	case TEResult:
		subOk := s.buildTypeInvRec(CallExpr(en.OkSel, en.Key.Type, term), en.Key.Type, isParam, nextVisited, truncated)
		if len(subOk) > 0 {
			out = append(out, Implies(CallExpr("(_ is "+en.OkCtor+")", sir.TypeBool, term), And(subOk...)))
		}
		subErr := s.buildTypeInvRec(CallExpr(en.ErrSel, en.Val.Type, term), en.Val.Type, isParam, nextVisited, truncated)
		if len(subErr) > 0 {
			out = append(out, Implies(CallExpr("(_ is "+en.ErrCtor+")", sir.TypeBool, term), And(subErr...)))
		}
	case TERange:
		out = append(out, s.buildTypeInvRec(CallExpr(en.RangeStart, en.Elem.Type, term), en.Elem.Type, isParam, nextVisited, truncated)...)
		out = append(out, s.buildTypeInvRec(CallExpr(en.RangeEnd, en.Elem.Type, term), en.Elem.Type, isParam, nextVisited, truncated)...)
	case TETask:
		out = append(out, s.buildTypeInvRec(CallExpr(en.TaskValSel, en.Elem.Type, term), en.Elem.Type, isParam, nextVisited, truncated)...)
	case TEWrapper:
		innerExpr := CallExpr(en.WrapValSel, en.Elem.Type, term)
		out = append(out, s.buildTypeInvRec(innerExpr, en.Elem.Type, isParam, nextVisited, truncated)...)
		if nt, ok := t.(*sir.NamedType); ok {
			if td := env.lookupTypeAST(nt.Module, nt.Name); td != nil && td.Where != nil {
				whereExpr := s.evalWrapperWhere(nt, td, innerExpr)
				if whereExpr.IsValid() {
					out = append(out, whereExpr)
				}
			}
		}
	case TEStruct:
		for _, f := range en.Fields {
			fldExpr := CallExpr(f.Selector, f.Type, term)
			sub := s.buildTypeInvRec(fldExpr, f.Type, isParam, nextVisited, truncated)
			if en.NeedsBottom && len(sub) > 0 {
				out = append(out, Implies(CallExpr("(_ is "+en.Ctor+")", sir.TypeBool, term), And(sub...)))
			} else {
				out = append(out, sub...)
			}
		}
	case TEEnum:
		for _, vr := range en.Variants {
			var conj []Expr
			for pi, sel := range vr.Selectors {
				conj = append(conj, s.buildTypeInvRec(CallExpr(sel, vr.Types[pi], term), vr.Types[pi], isParam, nextVisited, truncated)...)
			}
			if len(conj) > 0 {
				out = append(out, Implies(CallExpr("(_ is "+vr.Ctor+")", sir.TypeBool, term), And(conj...)))
			}
		}
	case TEActor:
		// Spec §5.2: an actor handle in caller scope carries immutable ghost ctor params
		// satisfying both ctor param invariants and ctor `requires`!
		for _, f := range en.Fields {
			out = append(out, s.buildTypeInvRec(CallExpr(f.Selector, f.Type, term), f.Type, isParam, nextVisited, truncated)...)
		}
		if nt, ok := t.(*sir.NamedType); ok {
			if ad := env.lookupActorAST(nt.Module, nt.Name); ad != nil && len(ad.Requires) > 0 {
				reqs := s.evalActorCtorRequiresOnHandle(nt, en, ad, term)
				out = append(out, reqs...)
			}
		}
	}
	return out
}

func (s *lowerState) evalWrapperWhere(nt *sir.NamedType, td *cst.TypeDecl, innerVal Expr) Expr {
	env := s.ctx.env
	mod := env.prog.CanonicalModule(nt.Module)
	tInfo := env.lookupType(nt.Module, nt.Name)
	sub := s.fork()
	sub.curMod = mod
	sub.locals = nil
	sub.oldLocals = nil
	sub.ctorParams = nil
	sub.ctorParamCount = 0
	sub.paramCount = 0
	sub.currentRetType = nil
	sub.selfVal = Expr{}
	sub.selfType = nil
	sub.oldSelfVal = Expr{}
	sub.actorState = nil
	sub.oldActorState = nil
	sub.resultVal = Expr{}
	sub.hasResult = false
	sub.returned = false
	sub.inContract = true
	sub.inOld = false
	sub.inEnsures = false
	sub.unfoldReturns = nil
	sub.unfoldBaseLet = len(s.unfoldLets)
	sub.unfoldBaseCond = len(s.unfoldConds)
	sub.typeSubstNames = nil
	sub.typeSubstVals = nil
	// Suppress emitting duplicate AoRTE VCs inside TypeInv expansion (where AoRTE is checked once on the TypeDecl itself).
	savedEmit := sub.ctx.emitVCs
	sub.ctx.emitVCs = false
	defer func() { sub.ctx.emitVCs = savedEmit }()

	if tInfo != nil {
		var names []string
		for _, tp := range tInfo.TypeParams {
			if tp != nil && !tp.IsEffectRow {
				names = append(names, tp.Name)
			}
		}
		sub.typeSubstNames = names
		substArgs := make([]sir.Type, len(nt.Args))
		for i, a := range nt.Args {
			substArgs[i] = s.substType(a)
		}
		sub.typeSubstVals = substArgs
	}
	sub.bindLocal("value", innerVal, innerVal.Type, false, false)
	baseLet := len(s.unfoldLets)
	res := sub.lowerExpr(td.Where)
	s.mergeSideEffects(sub)
	return wrapUnfoldLets(sub.unfoldLets[baseLet:], res)
}

func (s *lowerState) evalActorCtorRequiresOnHandle(nt *sir.NamedType, en *TypeEntry, ad *cst.ActorDecl, handle Expr) []Expr {
	env := s.ctx.env
	mod := env.prog.CanonicalModule(nt.Module)
	tInfo := env.lookupType(nt.Module, nt.Name)
	sub := s.fork()
	sub.curMod = mod
	sub.locals = nil
	sub.oldLocals = nil
	sub.ctorParams = nil
	sub.ctorParamCount = 0
	sub.paramCount = 0
	sub.currentRetType = nil
	sub.selfVal = Expr{}
	sub.selfType = nil
	sub.oldSelfVal = Expr{}
	sub.actorState = nil
	sub.oldActorState = nil
	sub.resultVal = Expr{}
	sub.hasResult = false
	sub.returned = false
	sub.inContract = true
	sub.inOld = false
	sub.inEnsures = false
	sub.unfoldReturns = nil
	sub.unfoldBaseLet = len(s.unfoldLets)
	sub.unfoldBaseCond = len(s.unfoldConds)
	sub.typeSubstNames = nil
	sub.typeSubstVals = nil
	savedEmit := sub.ctx.emitVCs
	sub.ctx.emitVCs = false
	defer func() { sub.ctx.emitVCs = savedEmit }()

	if tInfo != nil {
		var names []string
		for _, tp := range tInfo.TypeParams {
			if tp != nil && !tp.IsEffectRow {
				names = append(names, tp.Name)
			}
		}
		sub.typeSubstNames = names
		substArgs := make([]sir.Type, len(nt.Args))
		for i, a := range nt.Args {
			substArgs[i] = s.substType(a)
		}
		sub.typeSubstVals = substArgs
	}
	for _, f := range en.Fields {
		sub.bindLocal(f.Name, CallExpr(f.Selector, f.Type, handle), f.Type, false, false)
	}
	var out []Expr
	for _, c := range ad.Requires {
		if c != nil && c.Kind == cst.ClauseRequires {
			clauseLet := len(sub.unfoldLets)
			e := sub.lowerExpr(c.Expr)
			if e.IsValid() {
				out = append(out, wrapUnfoldLets(sub.unfoldLets[clauseLet:], e))
			}
		}
	}
	s.mergeSideEffects(sub)
	return out
}

// -----------------------------------------------------------------------------
// P0-1: Pure Helper & Module const Inline Unfolding
// -----------------------------------------------------------------------------

func (s *lowerState) unfoldConst(modPath, constName string, span cst.Span) Expr {
	env := s.ctx.env
	key := modPath + "." + constName
	if slices.Contains(s.constStack, key) {
		s.ctx.hadError = true
		env.addDiag(s.ctx.file, span, "SHR-VERIFY-CONTRACT-RECURSION",
			fmt.Sprintf("cyclic constant reference `%s` during verification unfolding", key))
		return s.ctx.freshSym("const_err", sir.TypeInt32)
	}
	cd := env.lookupConstAST(modPath, constName)
	if cd == nil || cd.Value == nil {
		// Fallback to fresh constant symbol if external const AST is unavailable.
		var ct sir.Type = sir.TypeInt32
		if m := env.prog.CanonicalModule(modPath); m != nil {
			if t, ok := m.Consts[constName]; ok && t != nil {
				ct = t
			}
		}
		return s.ctx.declareFixedSym(env.nsPrefix+"const_"+SanitizeIdent(key), ct)
	}
	sub := s.fork()
	sub.curMod = env.prog.CanonicalModule(modPath)
	sub.locals = nil
	sub.oldLocals = nil
	sub.ctorParams = nil
	sub.ctorParamCount = 0
	sub.paramCount = 0
	sub.currentRetType = nil
	sub.selfVal = Expr{}
	sub.selfType = nil
	sub.oldSelfVal = Expr{}
	sub.actorState = nil
	sub.oldActorState = nil
	sub.resultVal = Expr{}
	sub.hasResult = false
	sub.returned = false
	sub.inContract = true
	sub.inQuantBody = false
	sub.quantDepth = 0
	sub.quantVars = nil
	sub.inOld = false
	sub.inEnsures = false
	sub.inUnfold = true
	sub.unfoldReturns = nil
	sub.unfoldBaseLet = len(s.unfoldLets)
	sub.unfoldBaseCond = len(s.unfoldConds)
	sub.typeSubstNames = nil
	sub.typeSubstVals = nil
	sub.constStack = append(sub.constStack, key)
	// Const initializer AoRTE is checked once on the top-level const itself;
	// suppress duplicate AoRTE when unfolding into another expression.
	savedEmit := sub.ctx.emitVCs
	sub.ctx.emitVCs = false
	val := sub.lowerExpr(cd.Value)
	sub.ctx.emitVCs = savedEmit
	s.mergeSideEffects(sub)
	return Fold(wrapUnfoldLets(sub.unfoldLets[sub.unfoldBaseLet:], val))
}

// unfoldPureHelper unfolds a concrete pure (`effects {}`) function or method inline
// by exact body definition inside contracts (P0-1). Emits fail-closed diagnostics on
// recursion/cycles (`SHR-VERIFY-CONTRACT-RECURSION`) or loops (`SHR-VERIFY-CONTRACT-LOOP`).
// Returns (retVal, postSelf, postArgs, ok) so callers can write back `mut self` and `mut` args (Audit #2 P0-C).
func (s *lowerState) unfoldPureHelper(
	calleeMod string,
	sig *sir.FnSig,
	typeInsts []sir.Type,
	selfVal *Expr,
	argVals []Expr,
	callSpan cst.Span,
) (Expr, Expr, []Expr, bool) {
	env := s.ctx.env
	retType := s.substCalleeType(sig.Return, sig.TypeParams, typeInsts)

	calleeKey := calleeMod + "." + sig.Name
	if sig.ReceiverType != "" {
		calleeKey = calleeMod + "." + sig.ReceiverType + "." + sig.Name
	}

	// Cycle / depth > 32 check -> SHR-VERIFY-CONTRACT-RECURSION (P0-1).
	if slices.Contains(s.callStack, calleeKey) || len(s.callStack) >= maxUnfoldDepth {
		s.ctx.hadError = true
		env.addDiag(s.ctx.file, callSpan, "SHR-VERIFY-CONTRACT-RECURSION",
			fmt.Sprintf("recursive or overly deep (>%d) pure helper `%s` cannot be unfolded in contract", maxUnfoldDepth, calleeKey))
		return s.ctx.freshSym("unfold_rec_err", retType), Expr{}, nil, false
	}

	if sig.Decl == nil || sig.Decl.Body == nil {
		// Uninstantiated / bodyless helper inside contract -> fail closed.
		s.ctx.hadError = true
		env.addDiag(s.ctx.file, callSpan, "SHR-VERIFY-CONTRACT-ABSTRACT-CALL",
			fmt.Sprintf("abstract or bodyless call `%s` cannot be unfolded in contract", calleeKey))
		return s.ctx.freshSym("unfold_abs_err", retType), Expr{}, nil, false
	}

	// Loop check inside contract helper -> SHR-VERIFY-CONTRACT-LOOP (P0-1).
	if blockContainsLoop(sig.Decl.Body) {
		s.ctx.hadError = true
		env.addDiag(s.ctx.file, callSpan, "SHR-VERIFY-CONTRACT-LOOP",
			fmt.Sprintf("loop inside pure contract helper `%s` is not permitted for contract unfolding", calleeKey))
		return s.ctx.freshSym("unfold_loop_err", retType), Expr{}, nil, false
	}

	// Build isolated sub-state for unfolding the helper body.
	sub := s.fork()
	sub.curMod = env.prog.CanonicalModule(calleeMod)
	sub.locals = nil
	sub.oldLocals = nil
	sub.ctorParams = nil
	sub.ctorParamCount = 0
	sub.paramCount = 0
	sub.currentRetType = retType
	sub.selfVal = Expr{}
	sub.selfType = nil
	sub.oldSelfVal = Expr{}
	sub.actorState = nil
	sub.oldActorState = nil
	sub.resultVal = Expr{}
	sub.hasResult = false
	sub.returned = false
	sub.inContract = true
	sub.inQuantBody = false
	sub.inOld = false
	sub.inEnsures = false
	sub.inUnfold = true
	sub.unfoldBaseLet = len(s.unfoldLets)
	sub.unfoldBaseCond = len(s.unfoldConds)
	var rets []returnBranch
	sub.unfoldReturns = &rets
	sub.callStack = append(sub.callStack, calleeKey)

	// Type parameter substitution for generic pure helpers (compose with caller's typeSubst!).
	var tpNames []string
	for _, tp := range sig.TypeParams {
		if tp != nil && !tp.IsEffectRow {
			tpNames = append(tpNames, tp.Name)
		}
	}
	sub.typeSubstNames = tpNames
	substInsts := make([]sir.Type, len(typeInsts))
	for i, ti := range typeInsts {
		substInsts[i] = s.substType(ti)
	}
	sub.typeSubstVals = substInsts

	// Bind self and non-self parameters, recording exact slot indices for post-call write-back (P0-C).
	selfLocalSlot := -1
	argLocalSlot := make([]int, len(argVals))
	for i := range argLocalSlot {
		argLocalSlot[i] = -1
	}
	argIdx := 0
	for _, p := range sig.Params {
		if p == nil {
			continue
		}
		pt := sub.substType(p.Type)
		if p.IsSelf {
			if selfVal != nil {
				sub.selfVal = *selfVal
				sub.selfType = pt
				sub.oldSelfVal = *selfVal
				selfLocalSlot = len(sub.locals)
				sub.bindLocal("self", *selfVal, pt, p.Mutable, false)
			}
			continue
		}
		if argIdx < len(argVals) {
			argLocalSlot[argIdx] = len(sub.locals)
			sub.bindLocal(p.Name, argVals[argIdx], pt, p.Mutable, false)
			argIdx++
		}
	}
	sub.paramCount = len(sub.locals)
	sub.oldLocals = append([]localVar(nil), sub.locals...)

	// Check helper's `requires` clauses as VC-REQUIRES on the caller path!
	for _, c := range sig.Decl.Contracts {
		if c != nil && c.Kind == cst.ClauseRequires {
			reqS := sub.fork()
			reqS.unfoldReturns = nil
			reqExpr := reqS.lowerExpr(c.Expr)
			if reqExpr.IsValid() {
				reqS.emitVC(VCRequires, VCPolarityUnsat, callSpan,
					fmt.Sprintf("precondition of contract helper `%s`", calleeKey), c, reqExpr)
			}
			sub.mergeSideEffects(reqS)
		}
	}

	// Lower helper body, capturing all path-sensitive return values (and AoRTE VCs inside!).
	tailVal := sub.lowerBlock(sig.Decl.Body)
	if !sub.returned {
		if !tailVal.IsValid() {
			tailVal = SymExpr("mk_unit", retType)
		}
		branchLets := sub.unfoldLets[sub.unfoldBaseLet:]
		branchConds := sub.unfoldConds[sub.unfoldBaseCond:]
		var postSelfBranch Expr
		if sub.selfVal.IsValid() {
			postSelfBranch = wrapUnfoldLets(branchLets, sub.selfVal)
		}
		limit := min(sub.paramCount, len(sub.locals))
		postParams := make([]localVar, limit)
		for i := 0; i < limit; i++ {
			lv := sub.locals[i]
			lv.expr = wrapUnfoldLets(branchLets, lv.expr)
			postParams[i] = lv
		}
		rets = append(rets, returnBranch{
			cond:      wrapUnfoldLets(branchLets, And(branchConds...)),
			val:       wrapUnfoldLets(branchLets, tailVal),
			selfVal:   postSelfBranch,
			mutParams: postParams,
		})
	}

	// Propagate recorded map/set/same ops (already closed over unfoldLets) and recursive-inv truncation back to caller state.
	s.mergeSideEffects(sub)

	if len(rets) == 0 {
		return s.ctx.freshSym("unfold_unit", retType), Expr{}, nil, false
	}
	res := rets[len(rets)-1].val
	for i := len(rets) - 2; i >= 0; i-- {
		res = Ite(rets[i].cond, rets[i].val, res)
	}

	var postSelf Expr
	if selfVal != nil {
		getBranchSelf := func(rb returnBranch) Expr {
			if selfLocalSlot >= 0 && selfLocalSlot < len(rb.mutParams) && rb.mutParams[selfLocalSlot].expr.IsValid() {
				return rb.mutParams[selfLocalSlot].expr
			}
			if rb.selfVal.IsValid() {
				return rb.selfVal
			}
			return *selfVal
		}
		ps := getBranchSelf(rets[len(rets)-1])
		for i := len(rets) - 2; i >= 0; i-- {
			ps = Ite(rets[i].cond, getBranchSelf(rets[i]), ps)
		}
		postSelf = Fold(ps)
	}

	postArgs := make([]Expr, len(argVals))
	for k, slot := range argLocalSlot {
		if slot < 0 {
			postArgs[k] = argVals[k]
			continue
		}
		getBranchArg := func(rb returnBranch) Expr {
			if slot < len(rb.mutParams) && rb.mutParams[slot].expr.IsValid() {
				return rb.mutParams[slot].expr
			}
			return argVals[k]
		}
		pa := getBranchArg(rets[len(rets)-1])
		for i := len(rets) - 2; i >= 0; i-- {
			pa = Ite(rets[i].cond, getBranchArg(rets[i]), pa)
		}
		postArgs[k] = Fold(pa)
	}

	return Fold(res), postSelf, postArgs, true
}

func (s *lowerState) substCalleeType(t sir.Type, params []*sir.TypeParamInfo, insts []sir.Type) sir.Type {
	if t == nil {
		return sir.TypeUnit
	}
	sub := substTypeParams(t, params, insts)
	return s.substType(sub)
}

func blockContainsLoop(blk *cst.BlockExpr) bool {
	if blk == nil {
		return false
	}
	for _, st := range blk.Stmts {
		if stmtContainsLoop(st) {
			return true
		}
	}
	return false
}

func stmtContainsLoop(st cst.Stmt) bool {
	switch n := st.(type) {
	case *cst.WhileStmt, *cst.ForStmt:
		return true
	case *cst.LetStmt:
		return exprContainsLoop(n.Value)
	case *cst.AssignStmt:
		return exprContainsLoop(n.Value)
	case *cst.ReturnStmt:
		return exprContainsLoop(n.Value)
	case *cst.AssertStmt:
		return exprContainsLoop(n.Expr)
	case *cst.ExprStmt:
		return exprContainsLoop(n.Expr)
	default:
		return false
	}
}

func exprContainsLoop(e cst.Expr) bool {
	if e == nil {
		return false
	}
	switch n := e.(type) {
	case *cst.BlockExpr:
		return blockContainsLoop(n)
	case *cst.IfExpr:
		if exprContainsLoop(n.Cond) || blockContainsLoop(n.Then) {
			return true
		}
		return exprContainsLoop(n.Else)
	case *cst.MatchExpr:
		if exprContainsLoop(n.Scrutinee) {
			return true
		}
		for _, arm := range n.Arms {
			if arm != nil && exprContainsLoop(arm.Body) {
				return true
			}
		}
		return false
	case *cst.WithExpr:
		for _, bd := range n.Bindings {
			if bd != nil && exprContainsLoop(bd.Handler) {
				return true
			}
		}
		return blockContainsLoop(n.Body)
	case *cst.TaskScopeExpr:
		return blockContainsLoop(n.Body)
	case *cst.SpawnExpr:
		return blockContainsLoop(n.Body)
	case *cst.ParenExpr:
		return exprContainsLoop(n.Inner)
	case *cst.UnaryExpr:
		return exprContainsLoop(n.Operand)
	case *cst.BinaryExpr:
		return exprContainsLoop(n.Left) || exprContainsLoop(n.Right)
	case *cst.CallExpr:
		if exprContainsLoop(n.Callee) {
			return true
		}
		for _, a := range n.Args {
			if a != nil && exprContainsLoop(a.Value) {
				return true
			}
		}
		return false
	case *cst.ReturnExpr:
		return exprContainsLoop(n.Value)
	default:
		return false
	}
}

// -----------------------------------------------------------------------------
// Expression & Statement Lowering (Shared by Normal Lowering, Contracts, Unfold)
// -----------------------------------------------------------------------------

func (s *lowerState) lowerBlock(blk *cst.BlockExpr) Expr {
	if blk == nil {
		return SymExpr("mk_unit", sir.TypeUnit)
	}
	savedLen := len(s.locals)
	// Inside a contract expression outside helper unfolding (e.g., `requires { let y = ...; y > 0 }`),
	// bind block-local `let`s as scoped SMT let-bindings so no `__ul_*` or dropped hyp leaks out.
	scopedContractUnfold := s.inContract && !s.inUnfold
	var savedReturns *[]returnBranch
	letStart := len(s.unfoldLets)
	condStart := len(s.unfoldConds)
	if scopedContractUnfold {
		savedReturns = s.unfoldReturns
		s.inUnfold = true
		s.unfoldReturns = nil
	}
	var lastVal Expr
	for i, st := range blk.Stmts {
		if s.returned {
			break
		}
		isLast := i == len(blk.Stmts)-1
		val := s.lowerStmt(st, isLast)
		if isLast {
			lastVal = val
		}
	}
	// Restore lexical scope while preserving mutations to outer locals.
	if len(s.locals) > savedLen {
		s.locals = s.locals[:savedLen]
	}
	if !lastVal.IsValid() {
		lastVal = SymExpr("mk_unit", sir.TypeUnit)
	}
	if scopedContractUnfold {
		lastVal = wrapUnfoldLets(s.unfoldLets[letStart:], lastVal)
		s.unfoldLets = s.unfoldLets[:letStart]
		s.unfoldConds = s.unfoldConds[:condStart]
		s.inUnfold = false
		s.unfoldReturns = savedReturns
	}
	return lastVal
}

func (s *lowerState) lowerStmt(st cst.Stmt, isLast bool) Expr {
	switch n := st.(type) {
	case *cst.LetStmt:
		val := s.lowerExpr(n.Value)
		if s.returned {
			return Expr{}
		}
		typ := s.substType(s.ctx.env.prog.LetTypes[n])
		if typ == nil || sir.IsErrorType(typ) {
			typ = s.exprType(n.Value)
		}
		s.bindLetPattern(n.Pattern, val, typ, n.Mutable)
		return SymExpr("mk_unit", sir.TypeUnit)

	case *cst.AssignStmt:
		s.lowerAssignStmt(n)
		return SymExpr("mk_unit", sir.TypeUnit)

	case *cst.ReturnStmt:
		var retVal Expr
		if n.Value != nil {
			retVal = s.lowerExpr(n.Value)
			if s.returned {
				return Expr{}
			}
		} else {
			retVal = SymExpr("mk_unit", sir.TypeUnit)
		}
		s.handleReturn(retVal, n.Span)
		return retVal

	case *cst.AssertStmt:
		cond := s.lowerExpr(n.Expr)
		if s.returned {
			return Expr{}
		}
		s.emitVC(VCAssert, VCPolarityUnsat, n.Span, "assert statement", nil, cond)
		s.addPathCond(cond)
		return SymExpr("mk_unit", sir.TypeUnit)

	case *cst.WhileStmt:
		s.lowerWhileStmt(n)
		return SymExpr("mk_unit", sir.TypeUnit)

	case *cst.ForStmt:
		s.lowerForStmt(n)
		return SymExpr("mk_unit", sir.TypeUnit)

	case *cst.ExprStmt:
		val := s.lowerExpr(n.Expr)
		if isLast {
			return val
		}
		return SymExpr("mk_unit", sir.TypeUnit)

	default:
		return SymExpr("mk_unit", sir.TypeUnit)
	}
}

func (s *lowerState) bindLetPattern(pat cst.Pattern, val Expr, typ sir.Type, mutable bool) {
	switch p := pat.(type) {
	case *cst.WildcardPattern:
		return
	case *cst.IdentPattern:
		// P0-6 / P1-1: Inside pure helper unfolding, bind locals as exact SMT let-bindings
		// so `let` definitions are never lost under negation, VC-VACUITY, quantifiers, or diff!
		if s.inUnfold {
			sym := s.bindUnfoldLet("ul_"+SanitizeIdent(p.Name), val, typ)
			if sp, ok := s.getSpine(val); ok {
				s.setSpine(sym.StrVal, sp.isMap, sp.setElems, sp.mapPairs)
			}
			isParam := isTrackedAsParam(val, s.tracked)
			s.bindLocal(p.Name, sym, typ, mutable, isParam)
			return
		}
		// Bind to a fresh SSA symbol equated to val so updates & spine tracking are crisp.
		sym := s.ctx.freshSym("v_"+SanitizeIdent(p.Name), typ)
		s.addHyp(Eq(sym, val))
		// Propagate finite spine if val has one.
		if sp, ok := s.getSpine(val); ok {
			s.setSpine(sym.StrVal, sp.isMap, sp.setElems, sp.mapPairs)
		}
		// Keep track of whether this value carries ParamInv (if val itself was param-bounded).
		isParam := isTrackedAsParam(val, s.tracked)
		if isParam {
			s.tracked = append(s.tracked, trackedTerm{expr: sym, typ: typ, isParam: true})
		} else {
			s.tracked = append(s.tracked, trackedTerm{expr: sym, typ: typ, isParam: false})
		}
		s.bindLocal(p.Name, sym, typ, mutable, isParam)
	}
}

func (s *lowerState) handleReturn(retVal Expr, span cst.Span) {
	if s.inQuantBody {
		s.ctx.hadError = true
		s.ctx.env.addDiag(s.ctx.file, span, "SHR-VERIFY-QUANT-IMPURE",
			"`return` is not permitted inside a quantifier body")
		s.returned = true
		return
	}
	if s.inUnfold && s.unfoldReturns != nil {
		// Inside pure helper unfolding: close branch condition, return value, and post-call mut params over active unfold lets!
		branchLets := s.unfoldLets[s.unfoldBaseLet:]
		branchConds := s.unfoldConds[s.unfoldBaseCond:]
		var postSelf Expr
		if s.selfVal.IsValid() {
			postSelf = wrapUnfoldLets(branchLets, s.selfVal)
		}
		limit := min(s.paramCount, len(s.locals))
		postParams := make([]localVar, limit)
		for i := 0; i < limit; i++ {
			lv := s.locals[i]
			lv.expr = wrapUnfoldLets(branchLets, lv.expr)
			postParams[i] = lv
		}
		*s.unfoldReturns = append(*s.unfoldReturns, returnBranch{
			cond:      wrapUnfoldLets(branchLets, And(branchConds...)),
			val:       wrapUnfoldLets(branchLets, retVal),
			selfVal:   postSelf,
			mutParams: postParams,
		})
		s.returned = true
		return
	}

	s.resultVal = retVal
	s.hasResult = true

	// Check actor invariants on @exclusive return!
	// Audit #2 P0-A: Strictly evaluate in actor ctor scope (self + actor ctor params + actor state ONLY;
	// ZERO method parameters and ZERO body locals!).
	if s.ctx.inActorExcl && s.ctx.actorDecl != nil {
		for _, inv := range s.ctx.actorDecl.Invariants {
			if inv == nil {
				continue
			}
			invState := s.fork()
			if len(invState.locals) > s.ctorParamCount {
				invState.locals = invState.locals[:s.ctorParamCount]
			}
			if len(invState.oldLocals) > s.ctorParamCount {
				invState.oldLocals = invState.oldLocals[:s.ctorParamCount]
			}
			invState.inContract = true
			invState.inOld = false
			invState.inEnsures = false
			invState.hasResult = false
			invState.resultVal = Expr{}
			invExpr := invState.lowerExpr(inv.Expr)
			if invExpr.IsValid() {
				invState.emitVC(VCActorInv, VCPolarityUnsat, inv.Span,
					fmt.Sprintf("actor `%s` invariant preserved by `%s`", s.ctx.actorDecl.Name, s.ctx.declName),
					inv, invExpr)
			}
		}
	}

	// Check function/method `ensures` clauses.
	// Audit #2 P0-A: Strictly evaluate in declaration parameter scope (ZERO body locals!).
	for _, c := range s.ctx.ensures {
		if c == nil || c.Kind != cst.ClauseEnsures {
			continue
		}
		ensState := s.fork()
		if len(ensState.locals) > s.paramCount {
			ensState.locals = ensState.locals[:s.paramCount]
		}
		ensState.inContract = true
		ensState.inEnsures = true
		ensExpr := ensState.lowerExpr(c.Expr)
		if ensExpr.IsValid() {
			ensState.emitVC(VCEnsures, VCPolarityUnsat, c.Span,
				fmt.Sprintf("postcondition of `%s`", s.ctx.declName), c, ensExpr)
		}
	}

	// Check `VC-LSP-ENSURES` against target effect/interface `ensures` (P1-5)!
	if len(s.ctx.lspEnsures) > 0 && s.ctx.lspTargetOps != nil {
		for _, c := range s.ctx.lspEnsures {
			if c == nil || c.Kind != cst.ClauseEnsures {
				continue
			}
			lspState := s.fork()
			lspState.curMod = s.ctx.env.prog.CanonicalModule(s.ctx.lspTargetMod)
			lspState.inContract = true
			// P0-8: Keep inEnsures = false while binding pre-call oldLocals and post-call
			// parameters so `old(a)` resolves to pre-call `a_old` (not post-call `a`)!
			lspState.inEnsures = false
			lspState.typeSubstNames = s.ctx.lspTypeNames
			lspState.typeSubstVals = s.ctx.lspTypeArgs
			// Bind target op's positional parameter names to impl's corresponding params (old & post).
			lspState.locals = nil
			lspState.oldLocals = nil
			lspState.ctorParams = nil
			lspState.ctorParamCount = 0
			lspState.actorState = nil
			lspState.oldActorState = nil
			if s.selfVal.IsValid() {
				lspState.bindLocal("self", s.selfVal, s.selfType, false, true)
			}
			if s.oldSelfVal.IsValid() {
				lspState.oldLocals = append(lspState.oldLocals, localVar{
					name: "self", expr: s.oldSelfVal, typ: s.selfType, isParam: true,
				})
			}
			pi := 0
			paramLimit := min(s.paramCount, len(s.locals))
			for _, tp := range s.ctx.lspTargetOps.Params {
				if tp.IsSelf {
					continue
				}
				if pi < len(s.ctx.lspParamSyms) {
					implName := s.ctx.lspParamSyms[pi]
					// Audit #2 P0-A: Look up strictly within declaration parameter slots s.locals[:s.paramCount]!
					for i := paramLimit - 1; i >= 0; i-- {
						if s.locals[i].name == implName {
							lv := s.locals[i]
							lspState.bindLocal(tp.Name, lv.expr, lv.typ, lv.mutable, lv.isParam)
							break
						}
					}
					for _, olv := range s.oldLocals {
						if olv.name == implName {
							lspState.oldLocals = append(lspState.oldLocals, localVar{
								name: tp.Name, expr: olv.expr, typ: olv.typ, mutable: olv.mutable, isParam: olv.isParam,
							})
							break
						}
					}
				}
				pi++
			}
			lspState.paramCount = len(lspState.locals)
			lspState.inEnsures = true
			ensExpr := lspState.lowerExpr(c.Expr)
			if ensExpr.IsValid() {
				lspState.emitVC(VCLSPEnsures, VCPolarityUnsat, span,
					fmt.Sprintf("LSP postcondition for `%s`", s.ctx.declName), c, ensExpr)
			}
		}
	}

	s.returned = true
}

// -----------------------------------------------------------------------------
// Place Assignment & CoW Reconstruction (MVS -> Pure SSA)
// -----------------------------------------------------------------------------

type placeStep struct {
	isIndex bool
	field   string
	index   Expr
	span    cst.Span
	objType sir.Type
}

type resolvedPlace struct {
	rootIdent      string
	isActorField   bool
	actorFieldName string
	steps          []placeStep
	span           cst.Span
	ok             bool
}

func (s *lowerState) resolvePlace(target cst.Expr) resolvedPlace {
	rootIdent, isActorField, actorFieldName, steps, ok := s.decomposePlace(target)
	if !ok {
		return resolvedPlace{}
	}
	return resolvedPlace{
		rootIdent:      rootIdent,
		isActorField:   isActorField,
		actorFieldName: actorFieldName,
		steps:          steps,
		span:           target.NodeSpan(),
		ok:             true,
	}
}

func (s *lowerState) readPlace(p resolvedPlace, fallbackType sir.Type, emitBounds bool) Expr {
	if !p.ok {
		return s.ctx.freshSym("place_err", fallbackType)
	}
	var cur Expr
	var curType sir.Type
	if p.isActorField {
		v, t, exists := s.lookupActorState(p.actorFieldName)
		if !exists {
			return s.ctx.freshSym("place_st_err", fallbackType)
		}
		cur, curType = v, t
	} else {
		lv, _ := s.lookupLocal(p.rootIdent)
		if lv != nil {
			cur, curType = lv.expr, lv.typ
		} else if p.rootIdent == "self" && s.selfVal.IsValid() {
			cur, curType = s.selfVal, s.selfType
		} else {
			return s.ctx.freshSym("place_loc_err", fallbackType)
		}
	}

	for _, step := range p.steps {
		en := s.ctx.env.reg.Register(curType, s.ctx.env.lookupType)
		if !step.isIndex {
			found := false
			for _, f := range en.Fields {
				if f.Name == step.field {
					cur = CallExpr(f.Selector, f.Type, cur)
					curType = f.Type
					found = true
					break
				}
			}
			if !found {
				return s.ctx.freshSym("place_fld_err", fallbackType)
			}
			continue
		}
		if elemT, ok := sir.IsListType(curType); ok {
			if emitBounds {
				s.emitVC(VCAORTEBounds, VCPolarityUnsat, step.span, "List index out of bounds", nil,
					And(Le(IntExpr(0), step.index), Lt(step.index, SeqLen(cur))))
			}
			cur = SeqNth(cur, step.index, elemT)
			curType = elemT
			continue
		}
		if en.Kind == TEBytes {
			raw := CallExpr("bytes_raw", sir.TypeString, cur)
			if emitBounds {
				s.emitVC(VCAORTEBounds, VCPolarityUnsat, step.span, "Bytes index out of bounds", nil,
					And(Le(IntExpr(0), step.index), Lt(step.index, StrLen(raw))))
			}
			cur = StrToCode(StrAt(raw, step.index))
			curType = sir.TypeInt32
			continue
		}
		return s.ctx.freshSym("place_idx_err", fallbackType)
	}
	return cur
}

func (s *lowerState) writePlace(p resolvedPlace, newVal Expr, leafType sir.Type, isParam bool, emitIndexBounds bool, trackWrite bool) Expr {
	if !p.ok {
		if s.inUnfold {
			return s.bindUnfoldLet("mut_recv", newVal, leafType)
		}
		sym := s.ctx.freshSym("mut_recv", leafType)
		s.addHyp(Eq(sym, newVal))
		return sym
	}
	if p.isActorField {
		curRoot, rootType, exists := s.lookupActorState(p.actorFieldName)
		if !exists {
			sym := s.ctx.freshSym("mut_st", leafType)
			s.addHyp(Eq(sym, newVal))
			return sym
		}
		leafVal := newVal
		if trackWrite && len(p.steps) > 0 {
			leafSym := s.ctx.freshSym("mut_fld", leafType)
			s.addHyp(Eq(leafSym, newVal))
			s.tracked = append(s.tracked, trackedTerm{expr: leafSym, typ: leafType, isParam: isParam})
			leafVal = leafSym
		}
		updated := s.reconstructPlace(curRoot, rootType, p.steps, leafVal, p.span, emitIndexBounds)
		sym := s.ctx.freshSym("st_"+SanitizeIdent(p.actorFieldName), rootType)
		s.addHyp(Eq(sym, updated))
		s.updateActorState(p.actorFieldName, sym)
		if trackWrite {
			s.tracked = append(s.tracked, trackedTerm{expr: sym, typ: rootType, isParam: isParam && len(p.steps) == 0})
		}
		if len(p.steps) == 0 {
			return sym
		}
		return leafVal
	}
	lv, _ := s.lookupLocal(p.rootIdent)
	if lv == nil {
		if s.inUnfold {
			return s.bindUnfoldLet("mut_recv", newVal, leafType)
		}
		sym := s.ctx.freshSym("mut_recv", leafType)
		s.addHyp(Eq(sym, newVal))
		return sym
	}
	if s.inUnfold {
		updated := s.reconstructPlace(lv.expr, lv.typ, p.steps, newVal, p.span, emitIndexBounds)
		sym := s.bindUnfoldLet("ul_"+SanitizeIdent(p.rootIdent), updated, lv.typ)
		if len(p.steps) == 0 {
			if sp, hasSp := s.getSpine(updated); hasSp {
				s.setSpine(sym.StrVal, sp.isMap, sp.setElems, sp.mapPairs)
			}
		}
		s.updateLocal(p.rootIdent, sym, isParam && len(p.steps) == 0)
		if len(p.steps) == 0 {
			return sym
		}
		return newVal
	}
	leafVal := newVal
	if trackWrite && len(p.steps) > 0 {
		leafSym := s.ctx.freshSym("mut_fld", leafType)
		s.addHyp(Eq(leafSym, newVal))
		s.tracked = append(s.tracked, trackedTerm{expr: leafSym, typ: leafType, isParam: isParam})
		leafVal = leafSym
	}
	updated := s.reconstructPlace(lv.expr, lv.typ, p.steps, leafVal, p.span, emitIndexBounds)
	sym := s.ctx.freshSym("v_"+SanitizeIdent(p.rootIdent), lv.typ)
	s.addHyp(Eq(sym, updated))
	if len(p.steps) == 0 {
		if sp, hasSp := s.getSpine(updated); hasSp {
			s.setSpine(sym.StrVal, sp.isMap, sp.setElems, sp.mapPairs)
		}
	}
	s.updateLocal(p.rootIdent, sym, isParam && len(p.steps) == 0)
	if trackWrite {
		s.tracked = append(s.tracked, trackedTerm{expr: sym, typ: lv.typ, isParam: isParam && len(p.steps) == 0})
	}
	if len(p.steps) == 0 {
		return sym
	}
	return leafVal
}

func (s *lowerState) lowerAssignStmt(n *cst.AssignStmt) {
	if s.inQuantBody {
		s.ctx.hadError = true
		s.ctx.env.addDiag(s.ctx.file, n.Span, "SHR-VERIFY-QUANT-IMPURE",
			"assignment is not permitted inside a quantifier body")
		return
	}
	// Audit #3 P0-3: Match internal/interp/eval.go evaluation order byte-for-byte:
	//   1. Resolve target place (evaluating index expressions ONCE, left-to-right, before RHS).
	//   2. Evaluate RHS ONCE.
	//   3. For `+=` / `-=`, read curVal through ALREADY-RESOLVED `place.steps` (NEVER re-lowering n.Target!),
	//      then apply checked arithmetic.
	//   4. Write back through those exact same `place.steps`.
	place := s.resolvePlace(n.Target)
	if s.returned || !place.ok {
		return
	}

	rhs := s.lowerExpr(n.Value)
	if s.returned {
		return
	}

	targetType := s.exprType(n.Target)
	newVal := rhs
	emitIndexBounds := true
	if n.Op == cst.TokPlusAssign || n.Op == cst.TokMinusAssign {
		curVal := s.readPlace(place, targetType, true)
		emitIndexBounds = false
		if n.Op == cst.TokPlusAssign {
			newVal = s.lowerCheckedArith(cst.TokPlus, curVal, rhs, targetType, n.Span)
		} else {
			newVal = s.lowerCheckedArith(cst.TokMinus, curVal, rhs, targetType, n.Span)
		}
	}

	place.span = n.Span
	s.writePlace(place, newVal, targetType, len(place.steps) == 0 && isTrackedAsParam(newVal, s.tracked), emitIndexBounds, false)
}

func (s *lowerState) decomposePlace(target cst.Expr) (rootIdent string, isActorField bool, actorField string, steps []placeStep, ok bool) {
	var rawSteps []cst.Expr
	cur := target
	for {
		switch e := cur.(type) {
		case *cst.ParenExpr:
			cur = e.Inner
		case *cst.FieldExpr:
			// Check for `self.<actorStateField>`.
			if _, isSelf := unwrapParens(e.X).(*cst.SelfExpr); isSelf && s.ctx.inActorExcl {
				if _, _, exists := s.lookupActorState(e.Field); exists {
					isActorField = true
					actorField = e.Field
					goto buildSteps
				}
			}
			rawSteps = append(rawSteps, e)
			cur = e.X
		case *cst.IndexExpr:
			rawSteps = append(rawSteps, e)
			cur = e.X
		case *cst.IdentExpr:
			rootIdent = e.Name
			goto buildSteps
		case *cst.SelfExpr:
			rootIdent = "self"
			goto buildSteps
		default:
			return "", false, "", nil, false
		}
	}

buildSteps:
	// Reverse rawSteps to left-to-right evaluation order.
	slices.Reverse(rawSteps)
	for _, rs := range rawSteps {
		switch e := rs.(type) {
		case *cst.FieldExpr:
			steps = append(steps, placeStep{
				isIndex: false,
				field:   e.Field,
				span:    e.Span,
				objType: s.exprType(e.X),
			})
		case *cst.IndexExpr:
			idx := s.lowerExpr(e.Index)
			if s.returned {
				return "", false, "", nil, false
			}
			steps = append(steps, placeStep{
				isIndex: true,
				index:   idx,
				span:    e.Span,
				objType: s.exprType(e.X),
			})
		}
	}
	return rootIdent, isActorField, actorField, steps, true
}

func (s *lowerState) reconstructPlace(cur Expr, curType sir.Type, steps []placeStep, leafVal Expr, assignSpan cst.Span, emitIndexBounds bool) Expr {
	if len(steps) == 0 {
		return leafVal
	}
	step := steps[0]
	en := s.ctx.env.reg.Register(curType, s.ctx.env.lookupType)
	if !step.isIndex {
		// Struct field CoW update.
		var fieldIdx int = -1
		for i, f := range en.Fields {
			if f.Name == step.field {
				fieldIdx = i
				break
			}
		}
		if fieldIdx < 0 {
			return cur
		}
		subCur := CallExpr(en.Fields[fieldIdx].Selector, en.Fields[fieldIdx].Type, cur)
		subNew := s.reconstructPlace(subCur, en.Fields[fieldIdx].Type, steps[1:], leafVal, assignSpan, emitIndexBounds)
		args := make([]Expr, len(en.Fields))
		for i, f := range en.Fields {
			if i == fieldIdx {
				args[i] = subNew
			} else {
				args[i] = CallExpr(f.Selector, f.Type, cur)
			}
		}
		return CallExpr(en.Ctor, curType, args...)
	}

	// Index CoW update (`List<T>` or `Bytes`).
	if elemT, ok := sir.IsListType(curType); ok {
		if emitIndexBounds {
			s.emitVC(VCAORTEBounds, VCPolarityUnsat, step.span, "List index assignment out of bounds", nil,
				And(Le(IntExpr(0), step.index), Lt(step.index, SeqLen(cur))))
		}
		subCur := SeqNth(cur, step.index, elemT)
		subNew := s.reconstructPlace(subCur, elemT, steps[1:], leafVal, assignSpan, emitIndexBounds)
		prefix := SeqExtract(cur, IntExpr(0), step.index)
		suffixOff := Add(step.index, IntExpr(1))
		suffixLen := Sub(Sub(SeqLen(cur), step.index), IntExpr(1))
		suffix := SeqExtract(cur, suffixOff, suffixLen)
		return SeqConcat(prefix, SeqUnit(subNew), suffix)
	}
	if en.Kind == TEBytes {
		raw := CallExpr("bytes_raw", sir.TypeString, cur)
		if emitIndexBounds {
			s.emitVC(VCAORTEBounds, VCPolarityUnsat, step.span, "Bytes index assignment out of bounds", nil,
				And(Le(IntExpr(0), step.index), Lt(step.index, StrLen(raw))))
		}
		s.emitVC(VCAORTEBounds, VCPolarityUnsat, assignSpan, "Bytes element value out of range 0..255", nil,
			And(Le(IntExpr(0), leafVal), Le(leafVal, IntExpr(255))))
		prefix := StrSubstr(raw, IntExpr(0), step.index)
		suffixOff := Add(step.index, IntExpr(1))
		suffixLen := Sub(Sub(StrLen(raw), step.index), IntExpr(1))
		suffix := StrSubstr(raw, suffixOff, suffixLen)
		ch := CallExpr("str.from_code", sir.TypeString, leafVal)
		return CallExpr("mk_bytes", sir.TypeBytes, StrConcat(prefix, ch, suffix))
	}
	return cur
}

// -----------------------------------------------------------------------------
// Loops: while, for i in lo..<hi, for x in coll (P1-10 Entry Snapshot)
// -----------------------------------------------------------------------------

func (s *lowerState) lowerWhileStmt(n *cst.WhileStmt) {
	if s.inQuantBody {
		s.ctx.hadError = true
		s.ctx.env.addDiag(s.ctx.file, n.Span, "SHR-VERIFY-QUANT-IMPURE",
			"`while` loop is not permitted inside a quantifier body")
		return
	}
	preLoopLen := len(s.locals)
	var invClauses []*cst.ContractClause
	var decClause *cst.ContractClause
	for _, c := range n.Contracts {
		if c == nil {
			continue
		}
		if c.Kind == cst.ClauseInvariant {
			invClauses = append(invClauses, c)
		} else if c.Kind == cst.ClauseDecreases {
			decClause = c
		}
	}

	// 1. Check VC-LOOP-INV-INIT at loop entry.
	for _, inv := range invClauses {
		invS := s.fork()
		invS.inContract = true
		ie := invS.lowerExpr(inv.Expr)
		if ie.IsValid() {
			invS.emitVC(VCLoopInvInit, VCPolarityUnsat, inv.Span, "loop invariant holds at entry", inv, ie)
		}
	}

	// 2. Compute modified local & actor-state variables in loop condition AND body (P0-2!).
	modVars, modActorStates := s.collectModified([]cst.Expr{n.Cond}, n.Body)

	// 3. Havoc modified variables to M# assuming StructuralInv(M#) /\ I(M#) (P1-8: NO ParamInv on havoced containers!).
	havocState := s.fork()
	for _, name := range modVars {
		if lv, _ := havocState.lookupLocal(name); lv != nil {
			sym := s.ctx.freshSym("lh_"+SanitizeIdent(name), lv.typ)
			havocState.clearSpine(lv.expr.StrVal)
			havocState.updateLocal(name, sym, false)
			havocState.trackTerm(sym, lv.typ, false)
		}
	}
	for _, sf := range modActorStates {
		if _, stType, ok := havocState.lookupActorState(sf); ok {
			sym := s.ctx.freshSym("lh_st_"+SanitizeIdent(sf), stType)
			havocState.updateActorState(sf, sym)
			havocState.trackTerm(sym, stType, false)
		}
	}
	for _, inv := range invClauses {
		invS := havocState.fork()
		invS.inContract = true
		savedEmit := invS.ctx.emitVCs
		invS.ctx.emitVCs = false
		ie := invS.lowerExpr(inv.Expr)
		invS.ctx.emitVCs = savedEmit
		havocState.mergeSideEffects(invS)
		havocState.addHyp(ie)
	}

	// 4. Evaluate loop condition under havocState (emits condition AoRTE).
	condExpr := havocState.lowerExpr(n.Cond)

	// 5. Loop-body verification path (under condExpr).
	bodyState := havocState.fork()
	bodyState.addHyp(condExpr)

	var decStart Expr
	if decClause != nil {
		decS := bodyState.fork()
		decS.inContract = true
		decStart = decS.lowerExpr(decClause.Expr)
		decS.emitVC(VCLoopDecreasesNeg, VCPolarityUnsat, decClause.Span, "loop decreases measure non-negative", decClause,
			Ge(decStart, IntExpr(0)))
	}

	bodyState.lowerBlock(n.Body)

	if !bodyState.returned {
		// Check VC-LOOP-INV-STEP on loop-back paths.
		for _, inv := range invClauses {
			invS := bodyState.fork()
			invS.inContract = true
			ie := invS.lowerExpr(inv.Expr)
			if ie.IsValid() {
				invS.emitVC(VCLoopInvStep, VCPolarityUnsat, inv.Span, "loop invariant preserved by iteration", inv, ie)
			}
		}
		// Check VC-LOOP-DECREASES-STEP guarded by cond(M') (matches interp eval.go!).
		// Audit #4 P0-1: Fork decAfterS from condAfterS (NOT bodyState!) so side effects
		// performed during re-evaluation of n.Cond are reflected in decAfter, matching
		// evalWhileStmt in internal/interp/eval.go (both decStart and decAfter are post-cond!).
		if decClause != nil {
			condAfterS := bodyState.fork()
			savedEmit := condAfterS.ctx.emitVCs
			condAfterS.ctx.emitVCs = false
			condAfter := condAfterS.lowerExpr(n.Cond)
			condAfterS.ctx.emitVCs = savedEmit
			if !condAfterS.returned {
				decAfterS := condAfterS.fork()
				decAfterS.inContract = true
				decAfterS.addHyp(condAfter)
				decAfter := decAfterS.lowerExpr(decClause.Expr)
				decAfterS.emitVC(VCLoopDecreasesStep, VCPolarityUnsat, decClause.Span, "loop decreases measure strictly decreases", decClause,
					And(Ge(decAfter, IntExpr(0)), Lt(decAfter, decStart)))
			}
		}
	}

	// 6. Post-loop continuation state: havoced M# with I(M#) /\ !cond(M#).
	exitState := havocState.fork()
	exitState.addHyp(Not(condExpr))
	if len(exitState.locals) > preLoopLen {
		exitState.locals = exitState.locals[:preLoopLen]
	}
	*s = *exitState
}

func (s *lowerState) lowerForStmt(n *cst.ForStmt) {
	if s.inQuantBody {
		s.ctx.hadError = true
		s.ctx.env.addDiag(s.ctx.file, n.Span, "SHR-VERIFY-QUANT-IMPURE",
			"`for` loop is not permitted inside a quantifier body")
		return
	}
	preLoopLen := len(s.locals)
	var invClauses []*cst.ContractClause
	var decClause *cst.ContractClause
	for _, c := range n.Contracts {
		if c == nil {
			continue
		}
		if c.Kind == cst.ClauseInvariant {
			invClauses = append(invClauses, c)
		} else if c.Kind == cst.ClauseDecreases {
			decClause = c
		}
	}

	iterType := s.exprType(n.Iter)
	modVars, modActorStates := s.collectModified(nil, n.Body)

	// Case A: Range loop `for i in lo..<hi`.
	if elemT, isRange := sir.IsRangeType(iterType); isRange {
		var lo, hi Expr
		if re, ok := unwrapParens(n.Iter).(*cst.RangeExpr); ok && re != nil {
			lo = s.lowerExpr(re.Start)
			if s.returned {
				return
			}
			hi = s.lowerExpr(re.End)
			if s.returned {
				return
			}
		} else {
			rv := s.lowerExpr(n.Iter)
			if s.returned {
				return
			}
			en := s.ctx.env.reg.Register(iterType, s.ctx.env.lookupType)
			lo = CallExpr(en.RangeStart, elemT, rv)
			hi = CallExpr(en.RangeEnd, elemT, rv)
		}

		endClamp := Ite(Lt(hi, lo), lo, hi)

		// 1. VC-LOOP-INV-INIT at i = lo.
		initS := s.fork()
		initS.bindLocal(n.Var, lo, elemT, false, false)
		for _, inv := range invClauses {
			invS := initS.fork()
			invS.inContract = true
			ie := invS.lowerExpr(inv.Expr)
			if ie.IsValid() {
				invS.emitVC(VCLoopInvInit, VCPolarityUnsat, inv.Span, "for-loop invariant holds at entry", inv, ie)
			}
		}

		// 2. Havoc modified outer vars FIRST, then bind fresh loop index `i_h` with `lo <= i_h < hi`.
		havocState := s.fork()
		for _, name := range modVars {
			if lv, _ := havocState.lookupLocal(name); lv != nil {
				sym := s.ctx.freshSym("lh_"+SanitizeIdent(name), lv.typ)
				havocState.clearSpine(lv.expr.StrVal)
				havocState.updateLocal(name, sym, false)
				havocState.trackTerm(sym, lv.typ, false)
			}
		}
		for _, sf := range modActorStates {
			if _, stType, ok := havocState.lookupActorState(sf); ok {
				sym := s.ctx.freshSym("lh_st_"+SanitizeIdent(sf), stType)
				havocState.updateActorState(sf, sym)
				havocState.trackTerm(sym, stType, false)
			}
		}
		idxSym := s.ctx.freshSym("for_"+SanitizeIdent(n.Var), elemT)
		havocState.bindLocal(n.Var, idxSym, elemT, false, false)
		havocState.trackTerm(idxSym, elemT, false)

		bodyState := havocState.fork()
		bodyState.addHyp(Le(lo, idxSym))
		bodyState.addHyp(Lt(idxSym, hi))
		for _, inv := range invClauses {
			invS := bodyState.fork()
			invS.inContract = true
			savedEmit := invS.ctx.emitVCs
			invS.ctx.emitVCs = false
			ie := invS.lowerExpr(inv.Expr)
			invS.ctx.emitVCs = savedEmit
			bodyState.addHyp(ie)
		}

		var decStart Expr
		if decClause != nil {
			decS := bodyState.fork()
			decS.inContract = true
			decStart = decS.lowerExpr(decClause.Expr)
			decS.emitVC(VCLoopDecreasesNeg, VCPolarityUnsat, decClause.Span, "for-loop decreases non-negative", decClause,
				Ge(decStart, IntExpr(0)))
		}

		bodyState.lowerBlock(n.Body)

		if !bodyState.returned {
			nextIdx := Add(idxSym, IntExpr(1))
			bodyState.updateLocal(n.Var, nextIdx, false)
			for _, inv := range invClauses {
				invS := bodyState.fork()
				invS.inContract = true
				ie := invS.lowerExpr(inv.Expr)
				if ie.IsValid() {
					invS.emitVC(VCLoopInvStep, VCPolarityUnsat, inv.Span, "for-loop invariant preserved by iteration", inv, ie)
				}
			}
			if decClause != nil {
				decAfterS := bodyState.fork()
				decAfterS.inContract = true
				decAfterS.addHyp(Lt(nextIdx, hi))
				decAfter := decAfterS.lowerExpr(decClause.Expr)
				decAfterS.emitVC(VCLoopDecreasesStep, VCPolarityUnsat, decClause.Span, "for-loop decreases strictly decreases", decClause,
					And(Ge(decAfter, IntExpr(0)), Lt(decAfter, decStart)))
			}
		}

		// 3. Post-loop state: i = endClamp, modified vars havoced satisfying I(endClamp, M_exit).
		exitState := s.fork()
		for _, name := range modVars {
			if lv, _ := exitState.lookupLocal(name); lv != nil {
				sym := s.ctx.freshSym("le_"+SanitizeIdent(name), lv.typ)
				exitState.clearSpine(lv.expr.StrVal)
				exitState.updateLocal(name, sym, false)
				exitState.trackTerm(sym, lv.typ, false)
			}
		}
		for _, sf := range modActorStates {
			if _, stType, ok := exitState.lookupActorState(sf); ok {
				sym := s.ctx.freshSym("le_st_"+SanitizeIdent(sf), stType)
				exitState.updateActorState(sf, sym)
				exitState.trackTerm(sym, stType, false)
			}
		}
		// Bind i = endClamp temporarily so invariants referencing i hold at exit!
		savedLocals := len(exitState.locals)
		exitState.bindLocal(n.Var, endClamp, elemT, false, false)
		for _, inv := range invClauses {
			invS := exitState.fork()
			invS.inContract = true
			savedEmit := invS.ctx.emitVCs
			invS.ctx.emitVCs = false
			ie := invS.lowerExpr(inv.Expr)
			invS.ctx.emitVCs = savedEmit
			exitState.addHyp(ie)
		}
		exitState.locals = exitState.locals[:min(savedLocals, preLoopLen)]
		*s = *exitState
		return
	}

	// Case B: Collection loop `for x in coll` (`List<T>`, `Set<T>`, or `Map<K, V>`) — P1-10 Entry Snapshot!
	collVal := s.lowerExpr(n.Iter)
	if s.returned {
		return
	}
	collIsParam := isTrackedAsParam(collVal, s.tracked)
	// Evaluate coll ONCE into immutable snapshot symbol `__snap` (not in M!).
	snapSym := s.ctx.freshSym("__snap", iterType)
	s.addHyp(Eq(snapSym, collVal))
	s.tracked = append(s.tracked, trackedTerm{expr: snapSym, typ: iterType, isParam: collIsParam})

	var lenSeqExpr Expr
	var elemType sir.Type
	var elemAt func(idx Expr) Expr
	if et, ok := sir.IsListType(iterType); ok {
		lenSeqExpr = snapSym
		elemType = et
		elemAt = func(idx Expr) Expr { return SeqNth(snapSym, idx, elemType) }
	} else if et, ok := sir.IsSetType(iterType); ok {
		se := s.ctx.env.reg.Register(iterType, s.ctx.env.lookupType)
		seqExpr := CallExpr(se.SetSeqSel, nil, snapSym)
		lenSeqExpr = seqExpr
		elemType = et
		elemAt = func(idx Expr) Expr { return SeqNth(seqExpr, idx, elemType) }
	} else if kT, vT, ok := sir.IsMapType(iterType); ok {
		me := s.ctx.env.reg.Register(iterType, s.ctx.env.lookupType)
		ks := CallExpr(me.MapKeysSel, nil, snapSym)
		vs := CallExpr(me.MapValsSel, nil, snapSym)
		lenSeqExpr = ks
		elemType = &sir.NamedType{Module: "", Name: "MapEntry", Kind: sir.SymStruct, Args: []sir.Type{kT, vT}}
		entryEn := s.ctx.env.reg.Register(elemType, s.ctx.env.lookupType)
		elemAt = func(idx Expr) Expr {
			return CallExpr(entryEn.Ctor, elemType, SeqNth(ks, idx, kT), SeqNth(vs, idx, vT))
		}
	} else {
		return
	}

	// P0-5: Check VC-LOOP-INV-INIT for ALL invariants — including those mentioning loop var `x`!
	for _, inv := range invClauses {
		invS := s.fork()
		invS.inContract = true
		if exprMentionsIdent(inv.Expr, n.Var) {
			// Guard with 0 < seq.len(__snap) and bind x = elemAt(0).
			invS.addHyp(Lt(IntExpr(0), SeqLen(lenSeqExpr)))
			elem0 := elemAt(IntExpr(0))
			invS.bindLocal(n.Var, elem0, elemType, false, collIsParam)
			invS.trackTerm(elem0, elemType, collIsParam)
		}
		ie := invS.lowerExpr(inv.Expr)
		if ie.IsValid() {
			invS.emitVC(VCLoopInvInit, VCPolarityUnsat, inv.Span, "for-in loop invariant holds at entry", inv, ie)
		}
	}

	// Body step with 0 <= __idx < (seq.len __snap) and x = elemAt(__idx).
	// Havoc modified outer vars BEFORE binding loop variable `n.Var` so inner shadows never clobber `x`.
	bodyState := s.fork()
	for _, name := range modVars {
		if lv, _ := bodyState.lookupLocal(name); lv != nil {
			sym := s.ctx.freshSym("lh_"+SanitizeIdent(name), lv.typ)
			bodyState.clearSpine(lv.expr.StrVal)
			bodyState.updateLocal(name, sym, false)
			bodyState.trackTerm(sym, lv.typ, false)
		}
	}
	for _, sf := range modActorStates {
		if _, stType, ok := bodyState.lookupActorState(sf); ok {
			sym := s.ctx.freshSym("lh_st_"+SanitizeIdent(sf), stType)
			bodyState.updateActorState(sf, sym)
			bodyState.trackTerm(sym, stType, false)
		}
	}
	idxSym := s.ctx.freshSym("__idx", sir.TypeInt32)
	bodyState.addHyp(Le(IntExpr(0), idxSym))
	bodyState.addHyp(Lt(idxSym, SeqLen(lenSeqExpr)))
	elemExpr := elemAt(idxSym)
	bodyState.bindLocal(n.Var, elemExpr, elemType, false, collIsParam)
	bodyState.trackTerm(elemExpr, elemType, collIsParam)
	for _, inv := range invClauses {
		invS := bodyState.fork()
		invS.inContract = true
		savedEmit := invS.ctx.emitVCs
		invS.ctx.emitVCs = false
		ie := invS.lowerExpr(inv.Expr)
		invS.ctx.emitVCs = savedEmit
		bodyState.addHyp(ie)
	}

	var decStart Expr
	if decClause != nil {
		decS := bodyState.fork()
		decS.inContract = true
		decStart = decS.lowerExpr(decClause.Expr)
		decS.emitVC(VCLoopDecreasesNeg, VCPolarityUnsat, decClause.Span, "for-in loop decreases non-negative", decClause,
			Ge(decStart, IntExpr(0)))
	}

	bodyState.lowerBlock(n.Body)

	if !bodyState.returned {
		// P0-5: Check VC-LOOP-INV-STEP for ALL invariants — including those mentioning loop var `x`!
		for _, inv := range invClauses {
			invS := bodyState.fork()
			invS.inContract = true
			if exprMentionsIdent(inv.Expr, n.Var) {
				nextIdx := Add(idxSym, IntExpr(1))
				invS.addHyp(Lt(nextIdx, SeqLen(lenSeqExpr)))
				nextElem := elemAt(nextIdx)
				invS.updateLocal(n.Var, nextElem, collIsParam)
				invS.trackTerm(nextElem, elemType, collIsParam)
			}
			ie := invS.lowerExpr(inv.Expr)
			if ie.IsValid() {
				invS.emitVC(VCLoopInvStep, VCPolarityUnsat, inv.Span, "for-in loop invariant preserved by iteration", inv, ie)
			}
		}
		if decClause != nil {
			decAfterS := bodyState.fork()
			decAfterS.inContract = true
			decAfterS.addHyp(Lt(Add(idxSym, IntExpr(1)), SeqLen(lenSeqExpr)))
			decAfter := decAfterS.lowerExpr(decClause.Expr)
			decAfterS.emitVC(VCLoopDecreasesStep, VCPolarityUnsat, decClause.Span, "for-in loop decreases strictly decreases", decClause,
				And(Ge(decAfter, IntExpr(0)), Lt(decAfter, decStart)))
		}
	}

	// Exit state carries invariants not mentioning x.
	exitState := s.fork()
	for _, name := range modVars {
		if lv, _ := exitState.lookupLocal(name); lv != nil {
			sym := s.ctx.freshSym("le_"+SanitizeIdent(name), lv.typ)
			exitState.clearSpine(lv.expr.StrVal)
			exitState.updateLocal(name, sym, false)
			exitState.trackTerm(sym, lv.typ, false)
		}
	}
	for _, sf := range modActorStates {
		if _, stType, ok := exitState.lookupActorState(sf); ok {
			sym := s.ctx.freshSym("le_st_"+SanitizeIdent(sf), stType)
			exitState.updateActorState(sf, sym)
			exitState.trackTerm(sym, stType, false)
		}
	}
	for _, inv := range invClauses {
		if !exprMentionsIdent(inv.Expr, n.Var) {
			invS := exitState.fork()
			invS.inContract = true
			savedEmit := invS.ctx.emitVCs
			invS.ctx.emitVCs = false
			ie := invS.lowerExpr(inv.Expr)
			invS.ctx.emitVCs = savedEmit
			exitState.addHyp(ie)
		}
	}
	if len(exitState.locals) > preLoopLen {
		exitState.locals = exitState.locals[:preLoopLen]
	}
	*s = *exitState
}

// -----------------------------------------------------------------------------
// Expression Lowering
// -----------------------------------------------------------------------------

func (s *lowerState) lowerExpr(expr cst.Expr) Expr {
	if expr == nil {
		return SymExpr("mk_unit", sir.TypeUnit)
	}

	// M1: Check if this expression is a named function / method used as a first-class function value!
	if s.ctx.env.prog != nil {
		if fnSig, isFnRef := s.ctx.env.prog.FnRefSigs[expr]; isFnRef && fnSig != nil {
			s.emitFnRefPreconditionVC(expr, fnSig)
			return s.ctx.freshSym("fnref_"+SanitizeIdent(fnSig.Name), s.exprType(expr))
		}
	}

	switch e := expr.(type) {
	case *cst.ParenExpr:
		return s.lowerExpr(e.Inner)

	case *cst.BoolLit:
		return BoolExpr(e.Value)

	case *cst.UnitLit:
		return SymExpr("mk_unit", sir.TypeUnit)

	case *cst.IntLit:
		n, ok := cst.ParseIntLitValue(e.Raw, false)
		if !ok {
			return IntExpr(0)
		}
		res := BigIntExpr(n)
		res.Type = s.exprType(e)
		return res

	case *cst.FloatLit:
		v, err := strconv.ParseFloat(strings.ReplaceAll(e.Raw, "_", ""), 64)
		if err != nil {
			v = 0
		}
		return FloatExpr(v)

	case *cst.StringLit:
		return s.lowerStringLit(e)

	case *cst.SelfExpr:
		if s.inOld && s.oldSelfVal.IsValid() {
			return s.oldSelfVal
		}
		// P0-1: Check local "self" binding first (kept synced with s.selfVal).
		if lv, _ := s.lookupLocal("self"); lv != nil {
			return lv.expr
		}
		if s.selfVal.IsValid() {
			return s.selfVal
		}
		return s.ctx.freshSym("self", s.exprType(e))

	case *cst.IdentExpr:
		return s.lowerIdentExpr(e)

	case *cst.ListLit:
		listType := s.exprType(e)
		elemT, _ := sir.IsListType(listType)
		elemEn := s.ctx.env.reg.Register(elemT, s.ctx.env.lookupType)
		if len(e.Elements) == 0 {
			return EmptySeqExpr(elemEn, listType)
		}
		units := make([]Expr, 0, len(e.Elements))
		for _, el := range e.Elements {
			v := s.lowerExpr(el)
			if s.returned {
				return Expr{}
			}
			units = append(units, SeqUnit(v))
		}
		return SeqConcat(units...)

	case *cst.StructLit:
		stType := s.exprType(e)
		en := s.ctx.env.reg.Register(stType, s.ctx.env.lookupType)
		// Evaluate fields in AST source order, then assemble in declaration order.
		evalByName := make(map[string]Expr, len(e.Fields))
		for _, f := range e.Fields {
			if f == nil {
				continue
			}
			v := s.lowerExpr(f.Value)
			if s.returned {
				return Expr{}
			}
			evalByName[f.Name] = v
		}
		args := make([]Expr, len(en.Fields))
		for i, f := range en.Fields {
			if v, ok := evalByName[f.Name]; ok {
				args[i] = v
			} else {
				args[i] = s.ctx.freshSym("fld_def", f.Type)
			}
		}
		return CallExpr(en.Ctor, stType, args...)

	case *cst.RangeExpr:
		lo := s.lowerExpr(e.Start)
		if s.returned {
			return Expr{}
		}
		hi := s.lowerExpr(e.End)
		if s.returned {
			return Expr{}
		}
		rt := s.exprType(e)
		en := s.ctx.env.reg.Register(rt, s.ctx.env.lookupType)
		return CallExpr(en.Ctor, rt, lo, hi)

	case *cst.UnaryExpr:
		return s.lowerUnaryExpr(e)

	case *cst.BinaryExpr:
		return s.lowerBinaryExpr(e)

	case *cst.FieldExpr:
		return s.lowerFieldExpr(e)

	case *cst.IndexExpr:
		return s.lowerIndexExpr(e)

	case *cst.CallExpr:
		return s.lowerCallExpr(e)

	case *cst.AwaitExpr:
		inner := s.lowerExpr(e.X)
		if s.returned {
			return Expr{}
		}
		xt := s.exprType(e.X)
		if elemT, isTask := sir.IsTaskType(xt); isTask {
			en := s.ctx.env.reg.Register(xt, s.ctx.env.lookupType)
			return CallExpr(en.TaskValSel, elemT, inner)
		}
		// Direct `.await` on an async effect/fn call: inner already holds the result value!
		return inner

	case *cst.TryExpr:
		return s.lowerTryExpr(e)

	case *cst.BlockExpr:
		return s.lowerBlock(e)

	case *cst.IfExpr:
		return s.lowerIfExpr(e)

	case *cst.MatchExpr:
		return s.lowerMatchExpr(e)

	case *cst.WithExpr:
		preLen := len(s.locals)
		for _, bd := range e.Bindings {
			if bd != nil && bd.Handler != nil {
				s.lowerExpr(bd.Handler)
				if s.returned {
					if len(s.locals) > preLen {
						s.locals = s.locals[:preLen]
					}
					return Expr{}
				}
			}
		}
		res := s.lowerBlock(e.Body)
		if len(s.locals) > preLen {
			s.locals = s.locals[:preLen]
		}
		return res

	case *cst.TaskScopeExpr:
		return s.lowerBlock(e.Body)

	case *cst.SpawnExpr:
		if s.inQuantBody {
			s.ctx.hadError = true
			s.ctx.env.addDiag(s.ctx.file, e.Span, "SHR-VERIFY-QUANT-IMPURE",
				"`spawn` is not permitted inside a quantifier body")
			return s.ctx.freshSym("quant_impure_err", s.exprType(e))
		}
		// Spawn captures immutable bindings only; verify body under current immutable facts!
		spawnS := s.fork()
		spawnS.inUnfold = false
		spawnS.unfoldReturns = nil
		spawnS.inContract = false
		spawnS.inQuantBody = false
		spawnS.quantDepth = 0
		spawnS.quantVars = nil
		spawnS.inOld = false
		spawnS.inEnsures = false
		spawnVal := spawnS.lowerBlock(e.Body)
		taskType := s.exprType(e)
		en := s.ctx.env.reg.Register(taskType, s.ctx.env.lookupType)
		return CallExpr(en.Ctor, taskType, spawnVal)

	case *cst.ClosureExpr:
		return s.lowerClosureExpr(e)

	case *cst.ReturnExpr:
		var rv Expr
		if e.Value != nil {
			rv = s.lowerExpr(e.Value)
			if s.returned {
				return Expr{}
			}
		} else {
			rv = SymExpr("mk_unit", sir.TypeUnit)
		}
		s.handleReturn(rv, e.Span)
		return rv

	case *cst.QuantifierExpr:
		return s.lowerQuantifierExpr(e)

	default:
		return s.ctx.freshSym("expr", s.exprType(e))
	}
}

// M1: Emit VC-REQUIRES: ParamInv(fresh_params) => requires(fresh_params) whenever a
// named function or method is referenced as a first-class function value!
func (s *lowerState) emitFnRefPreconditionVC(expr cst.Expr, sig *sir.FnSig) {
	if !s.ctx.emitVCs || sig.Decl == nil {
		return
	}
	var reqClauses []*cst.ContractClause
	for _, c := range sig.Decl.Contracts {
		if c != nil && c.Kind == cst.ClauseRequires {
			reqClauses = append(reqClauses, c)
		}
	}
	if len(reqClauses) == 0 {
		return
	}

	typeInsts := s.ctx.env.prog.FnRefTypeInsts[expr]
	var tpNames []string
	for _, tp := range sig.TypeParams {
		if tp != nil && !tp.IsEffectRow {
			tpNames = append(tpNames, tp.Name)
		}
	}

	fnCtx := &fnLowerCtx{
		env:      s.ctx.env,
		mod:      s.ctx.mod,
		declName: s.ctx.declName,
		file:     s.ctx.file,
		emitVCs:  true,
		declSet:  make(map[string]bool),
		vcs:      s.ctx.vcs,
	}
	fnCtx.vcSeq = s.ctx.vcSeq
	st := &lowerState{
		ctx:            fnCtx,
		curMod:         s.ctx.env.prog.CanonicalModule(sig.Module),
		inContract:     true,
		typeSubstNames: tpNames,
		typeSubstVals:  typeInsts,
	}

	pIdx := 0
	for _, p := range sig.Params {
		pt := st.substType(p.Type)
		sym := fnCtx.freshSym("fnref_p_"+SanitizeIdent(p.Name), pt)
		role := "param"
		idx := pIdx
		if p.IsSelf {
			role = "self"
			idx = -1
			st.selfVal = sym
			st.selfType = pt
			st.oldSelfVal = sym
		} else {
			pIdx++
		}
		fnCtx.addWitness(sym.StrVal, role, p.Name, pt, idx)
		st.bindLocal(p.Name, sym, pt, p.Mutable, true)
		st.trackTerm(sym, pt, true)
	}
	st.oldLocals = append([]localVar(nil), st.locals...)

	for _, c := range reqClauses {
		reqExpr := st.lowerExpr(c.Expr)
		if reqExpr.IsValid() {
			st.emitVC(VCRequires, VCPolarityUnsat, expr.NodeSpan(),
				fmt.Sprintf("precondition of function value `%s` must hold for all valid inputs (M1)", sig.Name),
				c, reqExpr)
		}
	}
	s.ctx.vcSeq = fnCtx.vcSeq
}

// M1: Closure bodies are verified under ParamInv of their parameters + captured immutable facts only.
func (s *lowerState) lowerClosureExpr(e *cst.ClosureExpr) Expr {
	fnType, ok := s.exprType(e).(*sir.FnType)
	if !ok || fnType == nil {
		return s.ctx.freshSym("closure", s.exprType(e))
	}

	// Verify closure body in an isolated child state retaining immutable captured bindings & path facts.
	// Audit #3 P0-2 & P1:
	//   - Clear inUnfold / unfoldReturns / inContract / inOld / inEnsures so `return` or `?` inside
	//     a closure NEVER hijacks an enclosing contract helper's return branches!
	//   - Materialize outer unfoldLets / unfoldConds into clCtx / clS.hyps so closure VCs stay
	//     well-scoped over captured helper locals without free `__ul_*` symbols.
	//   - Keep clS.tracked / mapOps / setOps / sameOps completely isolated from s so `cl_*`
	//     symbols NEVER leak into the enclosing helper or function's SMT assertions!
	clS := s.fork()
	clS.returned = false
	clS.hasResult = false
	clS.resultVal = Expr{}
	clS.inUnfold = false
	clS.unfoldReturns = nil
	clS.inContract = false
	clS.inQuantBody = false
	clS.quantDepth = 0
	clS.quantVars = nil
	clS.inOld = false
	clS.inEnsures = false
	// Clear outer function's ensures/actor-inv while verifying closure body.
	clCtx := *s.ctx
	clCtx.ensures = nil
	clCtx.lspEnsures = nil
	clCtx.inActorExcl = false
	clCtx.fnReturnType = fnType.Return
	clCtx.decls = append([]SymDecl(nil), s.ctx.decls...)
	clCtx.declSet = make(map[string]bool, len(clCtx.decls))
	for _, d := range clCtx.decls {
		clCtx.declSet[d.Name] = true
	}
	clCtx.witnessSyms = append([]WitnessSym(nil), s.ctx.witnessSyms...)
	clS.ctx = &clCtx
	clS.currentRetType = fnType.Return

	for _, lb := range clS.unfoldLets {
		lt := lb.Type
		if lt == nil {
			lt = lb.Value.Type
		}
		if lt == nil {
			lt = sir.TypeInt32
		}
		sym := clCtx.declareFixedSym(lb.Name, lt)
		clS.addHyp(Eq(sym, lb.Value))
	}
	for _, cond := range clS.unfoldConds {
		clS.addHyp(cond)
	}
	clS.unfoldLets = nil
	clS.unfoldConds = nil
	clS.unfoldBaseLet = 0
	clS.unfoldBaseCond = 0

	for i, cp := range e.Params {
		var pt sir.Type = sir.TypeUnit
		if i < len(fnType.Params) && fnType.Params[i].Type != nil {
			pt = clS.substType(fnType.Params[i].Type)
		}
		sym := clCtx.freshSym("cl_"+SanitizeIdent(cp.Name), pt)
		clCtx.addWitness(sym.StrVal, "param", cp.Name, pt, i)
		clS.bindLocal(cp.Name, sym, pt, false, true)
		clS.trackTerm(sym, pt, true)
	}
	clS.paramCount = len(clS.locals)
	clS.lowerExpr(e.Body)
	s.ctx.vcSeq = clCtx.vcSeq
	s.ctx.nextSym = clCtx.nextSym
	if clCtx.hadError {
		s.ctx.hadError = true
	}

	if s.quantDepth > 0 && len(s.quantVars) > 0 {
		fnEntry := s.ctx.env.reg.Register(fnType, s.ctx.env.lookupType)
		paramSorts := make([]string, len(s.quantVars))
		for i, qv := range s.quantVars {
			paramSorts[i] = s.ctx.env.reg.Register(qv.Type, s.ctx.env.lookupType).Sort
		}
		ufName := fmt.Sprintf("shr_fn_mk_%s%d_%d", s.ctx.env.nsPrefix, fnEntry.ID, s.ctx.nextSym)
		s.ctx.nextSym++
		s.ctx.env.reg.RegisterIfaceUF(ufName, paramSorts, fnEntry.Sort)
		return CallExpr(ufName, fnType, s.quantVars...)
	}

	return s.ctx.freshSym("closure_val", fnType)
}

func (s *lowerState) lowerIdentExpr(e *cst.IdentExpr) Expr {
	// `result` keyword inside `ensures`.
	if e.Name == "result" && s.inEnsures && s.hasResult {
		return s.resultVal
	}
	if lv, _ := s.lookupLocal(e.Name); lv != nil {
		return lv.expr
	}
	// Canonical SIR ResolvedRefs (P0-1: module/imported consts, unit enums, actor ctor params).
	if s.ctx.env.prog != nil {
		if ref := s.ctx.env.prog.ResolvedRefs[e]; ref != nil {
			switch ref.Kind {
			case sir.RefConst:
				return s.unfoldConst(ref.Module, ref.Name, e.Span)
			case sir.RefEnumUnit:
				et := s.exprType(e)
				en := s.ctx.env.reg.Register(et, s.ctx.env.lookupType)
				if ref.Module == "" && ref.TypeName == "Option" && ref.Name == "None" {
					return SymExpr(en.NoneCtor, et)
				}
				for _, vr := range en.Variants {
					if vr.Name == ref.Name && len(vr.Payloads) == 0 {
						return SymExpr(vr.Ctor, et)
					}
				}
			case sir.RefActorCtorParam:
				if lv, _ := s.lookupLocal(ref.Name); lv != nil {
					return lv.expr
				}
			}
		}
	}
	// Prelude nullary enum variants (`None`) fallback for synthetic AST nodes.
	if e.Name == "None" {
		optType := s.exprType(e)
		en := s.ctx.env.reg.Register(optType, s.ctx.env.lookupType)
		return SymExpr(en.NoneCtor, optType)
	}
	return s.ctx.freshSym("id_"+SanitizeIdent(e.Name), s.exprType(e))
}

func (s *lowerState) lowerUnaryExpr(e *cst.UnaryExpr) Expr {
	t := s.exprType(e)
	if e.Op == cst.TokMinus {
		if lit, isLit := e.Operand.(*cst.IntLit); isLit && lit != nil {
			if n, ok := cst.ParseIntLitValue(lit.Raw, true); ok {
				res := BigIntExpr(n)
				res.Type = t
				return res
			}
		}
	}
	operand := s.lowerExpr(e.Operand)
	if s.returned {
		return Expr{}
	}
	switch e.Op {
	case cst.TokBang:
		return Not(operand)
	case cst.TokMinus:
		if pt, ok := t.(*sir.PrimType); ok {
			switch pt.Kind {
			case sir.PrimInt32:
				s.emitVC(VCAORTEOverflow, VCPolarityUnsat, e.Span, "Int32 unary negation overflow", nil,
					Neq(operand, IntExpr(minInt32Val)))
				return Neg(operand)
			case sir.PrimInt64:
				s.emitVC(VCAORTEOverflow, VCPolarityUnsat, e.Span, "Int64 unary negation overflow", nil,
					Neq(operand, IntExpr(minInt64Val)))
				return Neg(operand)
			case sir.PrimFloat64:
				return CallExpr("fp.neg", sir.TypeFloat64, operand)
			}
		}
		return Neg(operand)
	default:
		return operand
	}
}

func (s *lowerState) lowerBinaryExpr(e *cst.BinaryExpr) Expr {
	// Short-circuit path-sensitive boolean connectives (critical for contract AoRTE & P0-3!).
	if e.Op == cst.TokAnd || e.Op == cst.TokOr || (e.Op == cst.TokIdent && e.OpText == "implies") {
		lhs := s.lowerExpr(e.Left)
		if s.returned {
			return Expr{}
		}
		takeRHS := lhs
		if e.Op == cst.TokOr {
			takeRHS = Not(lhs)
		}
		rhsS := s.fork()
		rhsS.addPathCond(takeRHS)
		rhsHypStart := len(rhsS.hyps)
		rhsLetStart := len(rhsS.unfoldLets)
		rhs := rhsS.lowerExpr(e.Right)
		if rhsS.returned {
			if s.inUnfold {
				s.mergeSideEffectsGuarded(rhsS, takeRHS)
			}
			// Whenever takeRHS is true, RHS returned early; continuation only holds under !takeRHS.
			s.addPathCond(Not(takeRHS))
			if e.Op == cst.TokAnd {
				return BoolExpr(false)
			}
			return BoolExpr(true)
		}
		if s.inUnfold {
			rhs = wrapUnfoldLets(rhsS.unfoldLets[rhsLetStart:], rhs)
		}
		s.mergeShortCircuit(takeRHS, rhsS, rhsHypStart, rhsLetStart)
		if e.Op == cst.TokAnd {
			return And(lhs, rhs)
		}
		if e.Op == cst.TokOr {
			return Or(lhs, rhs)
		}
		return Implies(lhs, rhs)
	}

	lhs := s.lowerExpr(e.Left)
	if s.returned {
		return Expr{}
	}
	rhs := s.lowerExpr(e.Right)
	if s.returned {
		return Expr{}
	}
	lt := s.exprType(e.Left)
	rt := s.exprType(e)

	switch e.Op {
	case cst.TokPlus, cst.TokMinus, cst.TokStar, cst.TokSlash, cst.TokPercent:
		return s.lowerCheckedArith(e.Op, lhs, rhs, rt, e.Span)
	case cst.TokEq:
		return s.ctx.env.reg.EmitEquality(lt, s.ctx.env.lookupType, lhs, rhs)
	case cst.TokNeq:
		return Not(s.ctx.env.reg.EmitEquality(lt, s.ctx.env.lookupType, lhs, rhs))
	case cst.TokLt, cst.TokLe, cst.TokGt, cst.TokGe:
		return s.lowerComparison(e.Op, lhs, rhs, lt)
	default:
		return s.ctx.freshSym("binop", rt)
	}
}

func (s *lowerState) mergeSideEffects(sub *lowerState) {
	s.mergeSideEffectsFrom(sub, len(s.mapOps), len(s.setOps), len(s.sameOps), len(s.utf8Terms), len(s.byteReads), Expr{})
}

func (s *lowerState) mergeSideEffectsGuarded(sub *lowerState, guard Expr) {
	s.mergeSideEffectsFrom(sub, len(s.mapOps), len(s.setOps), len(s.sameOps), len(s.utf8Terms), len(s.byteReads), guard)
}

func (s *lowerState) mergeSideEffectsFrom(sub *lowerState, baseMap, baseSet, baseSame, baseUtf8, baseByteReads int, guard Expr) {
	if guard.IsValid() && len(s.unfoldLets) > 0 {
		guard = s.closeOverUnfoldLets(guard)
	}
	if len(sub.mapOps) > baseMap {
		for _, op := range sub.mapOps[baseMap:] {
			if guard.IsValid() {
				if op.guard.IsValid() {
					op.guard = And(op.guard, guard)
				} else {
					op.guard = guard
				}
			}
			s.mapOps = append(s.mapOps, op)
		}
	}
	if len(sub.setOps) > baseSet {
		for _, op := range sub.setOps[baseSet:] {
			if guard.IsValid() {
				if op.guard.IsValid() {
					op.guard = And(op.guard, guard)
				} else {
					op.guard = guard
				}
			}
			s.setOps = append(s.setOps, op)
		}
	}
	if len(sub.sameOps) > baseSame {
		s.sameOps = append(s.sameOps, sub.sameOps[baseSame:]...)
	}
	if len(sub.utf8Terms) > baseUtf8 {
		for _, ut := range sub.utf8Terms[baseUtf8:] {
			if guard.IsValid() {
				if ut.guard.IsValid() {
					ut.guard = And(ut.guard, guard)
				} else {
					ut.guard = guard
				}
			}
			s.utf8Terms = append(s.utf8Terms, ut)
		}
	}
	if len(sub.byteReads) > baseByteReads {
		for _, br := range sub.byteReads[baseByteReads:] {
			if guard.IsValid() {
				if br.guard.IsValid() {
					br.guard = And(br.guard, guard)
				} else {
					br.guard = guard
				}
			}
			s.byteReads = append(s.byteReads, br)
		}
	}
	if sub.hasTruncatedRecursiveInv {
		s.hasTruncatedRecursiveInv = true
	}
}

// mergeShortCircuit conditionally merges every local variable, selfVal, actor state field,
// path hypothesis, and set/map op modified on the RHS of `&&`, `||`, or `implies` (P0-3).
func (s *lowerState) mergeShortCircuit(takeRHS Expr, rhsS *lowerState, rhsHypStart, rhsLetStart int) {
	if !s.inUnfold {
		for i := rhsHypStart; i < len(rhsS.hyps); i++ {
			s.addHyp(Implies(takeRHS, rhsS.hyps[i]))
		}
	}
	for i := range s.locals {
		if i < len(rhsS.locals) {
			preE := s.locals[i].expr
			postE := rhsS.locals[i].expr
			if s.inUnfold {
				postE = wrapUnfoldLets(rhsS.unfoldLets[rhsLetStart:], postE)
			}
			if preE.SMT() != postE.SMT() {
				merged := Fold(Ite(takeRHS, postE, preE))
				var sym Expr
				if s.inUnfold {
					sym = s.bindUnfoldLet("sc_"+SanitizeIdent(s.locals[i].name), merged, s.locals[i].typ)
				} else {
					sym = s.ctx.freshSym("sc_"+SanitizeIdent(s.locals[i].name), s.locals[i].typ)
					s.addHyp(Eq(sym, merged))
				}
				s.clearSpine(preE.StrVal)
				s.clearSpine(sym.StrVal)
				s.locals[i].expr = sym
				s.locals[i].isParam = s.locals[i].isParam && rhsS.locals[i].isParam
				if !s.inUnfold {
					s.tracked = append(s.tracked, trackedTerm{expr: sym, typ: s.locals[i].typ, isParam: s.locals[i].isParam})
				}
				if s.locals[i].name == "self" {
					s.selfVal = sym
				}
			}
		}
	}
	if s.selfVal.IsValid() && rhsS.selfVal.IsValid() && s.selfVal.SMT() != rhsS.selfVal.SMT() {
		// In case selfVal was modified independently of locals.
		if lv, _ := s.lookupLocal("self"); lv != nil {
			s.selfVal = lv.expr
		} else {
			postSelf := rhsS.selfVal
			if s.inUnfold {
				postSelf = wrapUnfoldLets(rhsS.unfoldLets[rhsLetStart:], postSelf)
			}
			s.selfVal = Fold(Ite(takeRHS, postSelf, s.selfVal))
		}
	}
	for i := range s.actorState {
		if i < len(rhsS.actorState) {
			preE := s.actorState[i].expr
			postE := rhsS.actorState[i].expr
			if preE.SMT() != postE.SMT() {
				sym := s.ctx.freshSym("scst_"+SanitizeIdent(s.actorState[i].name), s.actorState[i].typ)
				s.addHyp(Eq(sym, Fold(Ite(takeRHS, postE, preE))))
				s.actorState[i].expr = sym
				s.tracked = append(s.tracked, trackedTerm{expr: sym, typ: s.actorState[i].typ, isParam: false})
			}
		}
	}
	s.mergeSideEffectsGuarded(rhsS, takeRHS)
}

func (s *lowerState) lowerCheckedArith(op cst.TokenKind, lhs, rhs Expr, typ sir.Type, span cst.Span) Expr {
	pt, isPrim := sir.Prune(typ).(*sir.PrimType)
	if isPrim && pt.Kind == sir.PrimFloat64 {
		rm := SymExpr("RNE", nil)
		switch op {
		case cst.TokPlus:
			return CallExpr("fp.add", sir.TypeFloat64, rm, lhs, rhs)
		case cst.TokMinus:
			return CallExpr("fp.sub", sir.TypeFloat64, rm, lhs, rhs)
		case cst.TokStar:
			return CallExpr("fp.mul", sir.TypeFloat64, rm, lhs, rhs)
		case cst.TokSlash:
			return CallExpr("fp.div", sir.TypeFloat64, rm, lhs, rhs)
		case cst.TokPercent:
			return CallExpr("fp.rem", sir.TypeFloat64, lhs, rhs)
		}
	}

	isI64 := isPrim && pt.Kind == sir.PrimInt64
	inRange := InI32
	minVal := IntExpr(minInt32Val)
	typeLabel := "Int32"
	if isI64 {
		inRange = InI64
		minVal = IntExpr(minInt64Val)
		typeLabel = "Int64"
	}

	switch op {
	case cst.TokPlus:
		res := Add(lhs, rhs)
		res.Type = typ
		s.emitVC(VCAORTEOverflow, VCPolarityUnsat, span, typeLabel+" addition overflow", nil, inRange(res))
		return res
	case cst.TokMinus:
		res := Sub(lhs, rhs)
		res.Type = typ
		s.emitVC(VCAORTEOverflow, VCPolarityUnsat, span, typeLabel+" subtraction overflow", nil, inRange(res))
		return res
	case cst.TokStar:
		res := Mul(lhs, rhs)
		res.Type = typ
		s.emitVC(VCAORTEOverflow, VCPolarityUnsat, span, typeLabel+" multiplication overflow", nil, inRange(res))
		return res
	case cst.TokSlash:
		s.emitVC(VCAORTEDivZero, VCPolarityUnsat, span, typeLabel+" division by zero", nil, Neq(rhs, IntExpr(0)))
		s.emitVC(VCAORTEOverflow, VCPolarityUnsat, span, typeLabel+" division overflow (MinInt / -1)", nil,
			Not(And(Eq(lhs, minVal), Eq(rhs, IntExpr(-1)))))
		res := TDiv(lhs, rhs)
		res.Type = typ
		return res
	case cst.TokPercent:
		s.emitVC(VCAORTEDivZero, VCPolarityUnsat, span, typeLabel+" modulo by zero", nil, Neq(rhs, IntExpr(0)))
		s.emitVC(VCAORTEOverflow, VCPolarityUnsat, span, typeLabel+" modulo overflow (MinInt % -1)", nil,
			Not(And(Eq(lhs, minVal), Eq(rhs, IntExpr(-1)))))
		res := TMod(lhs, rhs)
		res.Type = typ
		return res
	default:
		return lhs
	}
}

func (s *lowerState) lowerComparison(op cst.TokenKind, lhs, rhs Expr, operandType sir.Type) Expr {
	en := s.ctx.env.reg.Register(operandType, s.ctx.env.lookupType)
	if en.Kind == TEPrim && en.Sort == "Float64" {
		switch op {
		case cst.TokLt:
			return CallExpr("fp.lt", sir.TypeBool, lhs, rhs)
		case cst.TokLe:
			return CallExpr("fp.leq", sir.TypeBool, lhs, rhs)
		case cst.TokGt:
			return CallExpr("fp.gt", sir.TypeBool, lhs, rhs)
		case cst.TokGe:
			return CallExpr("fp.geq", sir.TypeBool, lhs, rhs)
		}
	}
	if en.Kind == TEPrim && en.Sort == "String" {
		switch op {
		case cst.TokLt:
			return CallExpr("str.<", sir.TypeBool, lhs, rhs)
		case cst.TokLe:
			return CallExpr("str.<=", sir.TypeBool, lhs, rhs)
		case cst.TokGt:
			return CallExpr("str.<", sir.TypeBool, rhs, lhs)
		case cst.TokGe:
			return CallExpr("str.<=", sir.TypeBool, rhs, lhs)
		}
	}
	if en.Kind == TEPrim && en.Sort == "Int" {
		switch op {
		case cst.TokLt:
			return Lt(lhs, rhs)
		case cst.TokLe:
			return Le(lhs, rhs)
		case cst.TokGt:
			return Gt(lhs, rhs)
		case cst.TokGe:
			return Ge(lhs, rhs)
		default:
			return BoolExpr(true)
		}
	}
	// #G1 (L1): Strict total order via injective Real rank embedding for generic
	// `T: Ord` and all non-Int/Float64/String concrete Ord types (Bool, Unit, Bytes,
	// struct, enum, List, Option, Result, Map, Set, wrapper).
	rankUF := s.ctx.env.reg.OrdRankUFName(en)
	rankL := CallExpr(rankUF, nil, lhs)
	rankR := CallExpr(rankUF, nil, rhs)
	switch op {
	case cst.TokLt:
		return Lt(rankL, rankR)
	case cst.TokLe:
		return Le(rankL, rankR)
	case cst.TokGt:
		return Lt(rankR, rankL)
	case cst.TokGe:
		return Le(rankR, rankL)
	default:
		return BoolExpr(true)
	}
}

func (s *lowerState) lowerFieldExpr(e *cst.FieldExpr) Expr {
	// Canonical SIR ResolvedRefs (P0-1: qualified consts, actor states, unit enums, struct fields).
	if s.ctx.env.prog != nil {
		if ref := s.ctx.env.prog.ResolvedRefs[e]; ref != nil {
			switch ref.Kind {
			case sir.RefConst:
				return s.unfoldConst(ref.Module, ref.Name, e.Span)
			case sir.RefActorState:
				if sv, _, ok := s.lookupActorState(ref.Name); ok {
					return sv
				}
			case sir.RefEnumUnit:
				ft := s.exprType(e)
				en := s.ctx.env.reg.Register(ft, s.ctx.env.lookupType)
				if ref.Module == "" && ref.TypeName == "Option" && ref.Name == "None" {
					return SymExpr(en.NoneCtor, ft)
				}
				for _, vr := range en.Variants {
					if vr.Name == ref.Name && len(vr.Payloads) == 0 {
						return SymExpr(vr.Ctor, ft)
					}
				}
			case sir.RefStructField:
				recv := s.lowerExpr(e.X)
				if s.returned {
					return Expr{}
				}
				recvType := s.exprType(e.X)
				en := s.ctx.env.reg.Register(recvType, s.ctx.env.lookupType)
				for _, f := range en.Fields {
					if f.Name == ref.Name {
						return CallExpr(f.Selector, f.Type, recv)
					}
				}
				return s.ctx.freshSym("fld_"+SanitizeIdent(ref.Name), s.exprType(e))
			}
		}
	}

	// 1. Actor `self.<stateField>` inside `@exclusive` method or actor invariant.
	if _, isSelf := e.X.(*cst.SelfExpr); isSelf && len(s.actorState) > 0 {
		if sv, _, ok := s.lookupActorState(e.Field); ok {
			return sv
		}
	}

	// 2. Nullary enum variant access (`Tier.Standard`, `Mod.Tier.Standard`).
	ft := s.exprType(e)
	if nt, ok := sir.Prune(ft).(*sir.NamedType); ok {
		td := s.ctx.env.lookupType(nt.Module, nt.Name)
		if td != nil && td.Kind == sir.SymEnum {
			en := s.ctx.env.reg.Register(ft, s.ctx.env.lookupType)
			for _, vr := range en.Variants {
				if vr.Name == e.Field && len(vr.Payloads) == 0 {
					return SymExpr(vr.Ctor, ft)
				}
			}
		}
	}

	// 3. Struct field projection.
	recv := s.lowerExpr(e.X)
	if s.returned {
		return Expr{}
	}
	recvType := s.exprType(e.X)
	en := s.ctx.env.reg.Register(recvType, s.ctx.env.lookupType)
	for _, f := range en.Fields {
		if f.Name == e.Field {
			return CallExpr(f.Selector, f.Type, recv)
		}
	}
	return s.ctx.freshSym("fld_"+SanitizeIdent(e.Field), ft)
}

func (s *lowerState) lowerIndexExpr(e *cst.IndexExpr) Expr {
	target := s.lowerExpr(e.X)
	if s.returned {
		return Expr{}
	}
	idx := s.lowerExpr(e.Index)
	if s.returned {
		return Expr{}
	}
	xt := s.exprType(e.X)
	if elemT, ok := sir.IsListType(xt); ok {
		s.emitVC(VCAORTEBounds, VCPolarityUnsat, e.Span, "List index out of bounds", nil,
			And(Le(IntExpr(0), idx), Lt(idx, SeqLen(target))))
		return SeqNth(target, idx, elemT)
	}
	en := s.ctx.env.reg.Register(xt, s.ctx.env.lookupType)
	if en.Kind == TEBytes {
		raw := CallExpr("bytes_raw", sir.TypeString, target)
		s.emitVC(VCAORTEBounds, VCPolarityUnsat, e.Span, "Bytes index out of bounds", nil,
			And(Le(IntExpr(0), idx), Lt(idx, StrLen(raw))))
		s.recordByteRead(raw, idx)
		return StrToCode(StrAt(raw, idx))
	}
	return s.ctx.freshSym("idx", s.exprType(e))
}

// -----------------------------------------------------------------------------
// String Literal & Interpolation Lowering (P1-8, P1-9)
// -----------------------------------------------------------------------------

func (s *lowerState) lowerStringLit(lit *cst.StringLit) Expr {
	if lit.Multiline {
		raw := lit.Raw
		if strings.HasPrefix(raw, `"""`) && strings.HasSuffix(raw, `"""`) && len(raw) >= 6 {
			raw = raw[3 : len(raw)-3]
		}
		return StringExpr(raw)
	}
	raw := lit.Raw
	if strings.HasPrefix(raw, `"`) {
		raw = raw[1:]
	}
	if strings.HasSuffix(raw, `"`) {
		raw = raw[:len(raw)-1]
	}

	var interpRefs []sir.InterpSegmentRef
	if s.ctx.env.prog != nil {
		interpRefs = s.ctx.env.prog.ResolvedInterps[lit]
	}
	segIdx := 0

	var parts []Expr
	var litBuf strings.Builder
	flushLit := func() {
		if litBuf.Len() > 0 {
			parts = append(parts, StringExpr(litBuf.String()))
			litBuf.Reset()
		}
	}

	for i := 0; i < len(raw); {
		if raw[i] == '\\' {
			if r, nextIdx, ok := cst.DecodeStringEscape(raw, i); ok {
				litBuf.WriteRune(r)
				i = nextIdx
				continue
			}
			if i+1 < len(raw) {
				litBuf.WriteByte(raw[i+1])
				i += 2
				continue
			}
		}
		if raw[i] == '$' && i+1 < len(raw) && raw[i+1] == '{' {
			flushLit()
			i += 2
			start := i
			depth := 1
			for i < len(raw) && depth > 0 {
				if raw[i] == '\\' && i+1 < len(raw) {
					i += 2
					continue
				}
				if raw[i] == '{' {
					depth++
				} else if raw[i] == '}' {
					depth--
					if depth == 0 {
						break
					}
				}
				i++
			}
			pathText := strings.TrimSpace(raw[start:i])
			if i < len(raw) && raw[i] == '}' {
				i++
			}
			var interpExpr Expr
			if segIdx < len(interpRefs) {
				interpExpr = s.lowerStringInterpSegment(&interpRefs[segIdx], lit.Span)
			} else {
				interpExpr = s.lowerStringInterpPath(pathText, lit.Span)
			}
			segIdx++
			parts = append(parts, interpExpr)
			continue
		}
		litBuf.WriteByte(raw[i])
		i++
	}
	flushLit()

	if len(parts) == 0 {
		return StringExpr("")
	}
	if len(parts) == 1 {
		return parts[0]
	}
	// P1-8: String interpolation NEVER emits a MaxInt32 overflow VC!
	res := Fold(StrConcat(parts...))
	s.recordUtf8Valid(res)
	return res
}

func (s *lowerState) lowerStringInterpSegment(seg *sir.InterpSegmentRef, span cst.Span) Expr {
	if seg == nil {
		return StringExpr("")
	}
	var cur Expr
	var curType sir.Type
	startFieldIdx := 0

	if seg.RootConst != nil && seg.RootConst.Kind == sir.RefConst {
		cur = s.unfoldConst(seg.RootConst.Module, seg.RootConst.Name, span)
		curType = s.substType(seg.RootConst.Type)
	} else if seg.RootLocal == "self" {
		if len(seg.FieldRefs) > 0 && seg.FieldRefs[0] != nil && seg.FieldRefs[0].Kind == sir.RefActorState && len(s.actorState) > 0 {
			if sv, st, ok := s.lookupActorState(seg.FieldRefs[0].Name); ok {
				cur = sv
				curType = st
				startFieldIdx = 1
			}
		}
		if !cur.IsValid() {
			if s.inOld && s.oldSelfVal.IsValid() {
				cur = s.oldSelfVal
				curType = s.selfType
			} else if lv, _ := s.lookupLocal("self"); lv != nil {
				cur = lv.expr
				curType = lv.typ
			} else if s.selfVal.IsValid() {
				cur = s.selfVal
				curType = s.selfType
			}
		}
	} else if seg.RootLocal != "" {
		if lv, _ := s.lookupLocal(seg.RootLocal); lv != nil {
			cur = lv.expr
			curType = lv.typ
		}
	}

	if !cur.IsValid() {
		return s.ctx.freshSym("interp_unknown", sir.TypeString)
	}

	for i := startFieldIdx; i < len(seg.FieldRefs); i++ {
		fr := seg.FieldRefs[i]
		if fr == nil {
			break
		}
		en := s.ctx.env.reg.Register(curType, s.ctx.env.lookupType)
		found := false
		for _, f := range en.Fields {
			if f.Name == fr.Name {
				cur = CallExpr(f.Selector, f.Type, cur)
				curType = f.Type
				found = true
				break
			}
		}
		if !found {
			break
		}
	}
	return s.formatInterpValue(cur, curType)
}

func (s *lowerState) lowerStringInterpPath(pathText string, span cst.Span) Expr {
	segs := strings.Split(pathText, ".")
	if len(segs) == 0 || segs[0] == "" {
		return StringExpr("")
	}
	var cur Expr
	var curType sir.Type
	startIdx := 1
	root := segs[0]

	if root == "self" {
		if len(segs) >= 2 && len(s.actorState) > 0 {
			if sv, st, ok := s.lookupActorState(segs[1]); ok {
				cur = sv
				curType = st
				startIdx = 2
			}
		}
		if !cur.IsValid() {
			if s.inOld && s.oldSelfVal.IsValid() {
				cur = s.oldSelfVal
				curType = s.selfType
			} else if lv, _ := s.lookupLocal("self"); lv != nil {
				cur = lv.expr
				curType = lv.typ
			} else if s.selfVal.IsValid() {
				cur = s.selfVal
				curType = s.selfType
			}
		}
	} else if lv, _ := s.lookupLocal(root); lv != nil {
		cur = lv.expr
		curType = lv.typ
	}

	if !cur.IsValid() {
		return s.ctx.freshSym("interp_unknown", sir.TypeString)
	}

	for i := startIdx; i < len(segs); i++ {
		en := s.ctx.env.reg.Register(curType, s.ctx.env.lookupType)
		found := false
		for _, f := range en.Fields {
			if f.Name == segs[i] {
				cur = CallExpr(f.Selector, f.Type, cur)
				curType = f.Type
				found = true
				break
			}
		}
		if !found {
			break
		}
	}
	return s.formatInterpValue(cur, curType)
}

// formatInterpValue lowers a typed interpolated value per P1-9.
func (s *lowerState) formatInterpValue(val Expr, typ sir.Type) Expr {
	typ = s.substType(sir.Prune(typ))
	en := s.ctx.env.reg.Register(typ, s.ctx.env.lookupType)
	switch en.Kind {
	case TEPrim:
		if pt, ok := typ.(*sir.PrimType); ok {
			switch pt.Kind {
			case sir.PrimString:
				return val
			case sir.PrimInt32, sir.PrimInt64:
				return CallExpr("shr_int_str", sir.TypeString, val)
			case sir.PrimBool:
				return Ite(val, StringExpr("true"), StringExpr("false"))
			}
		}
	case TEUnit:
		return StringExpr("()")
	case TEWrapper:
		inner := CallExpr(en.WrapValSel, en.Elem.Type, val)
		return StrConcat(StringExpr(en.Name+"("), s.formatInterpValue(inner, en.Elem.Type), StringExpr(")"))
	}
	// P1-9: Non-int/string/bool/unit/wrapper values lower to typed UF `shr_fmt_<TypeID>`
	// constrained ONLY by `shr_byte_re` (NO <= MaxInt32 bound!).
	uf := s.ctx.env.reg.FormatUFName(en)
	return CallExpr(uf, sir.TypeString, val)
}

// -----------------------------------------------------------------------------
// Call Lowering (Builtins, Prelude, Pure Helper Unfold, Modular Calls, Actors)
// -----------------------------------------------------------------------------

func (s *lowerState) lowerCallExpr(e *cst.CallExpr) Expr {
	// Special contextual form `old(expr)` inside `ensures`!
	if id, ok := unwrapParens(e.Callee).(*cst.IdentExpr); ok && id.Name == "old" && len(e.Args) == 1 {
		if s.inEnsures {
			oldS := s.fork()
			oldS.inOld = true
			res := oldS.lowerExpr(e.Args[0].Value)
			s.mergeSideEffects(oldS)
			return res
		}
	}

	res := s.ctx.env.prog.CallTargets[e]
	if res == nil {
		// Fallback for untyped call expression.
		for _, a := range e.Args {
			if a != nil {
				s.lowerExpr(a.Value)
			}
		}
		if s.quantDepth > 0 {
			s.ctx.hadError = true
			s.ctx.env.addDiag(s.ctx.file, e.Span, "SHR-VERIFY-QUANT-CALL",
				"untyped call is not permitted inside a quantifier body")
		}
		return s.ctx.freshSym("call", s.exprType(e))
	}

	// Prelude / wrapper built-ins (`List.*`, `Map.*`, `Set.*`, `String.*`, `Bytes.*`, `T.from`, `T.value`)
	// have res.Sig.IsBuiltin == true even when res.Kind is CallMethod or CallAssocFn.
	// Closed Host ABI v1 `HttpServer.default()` has HostOp == HostOpHttpServerDefault.
	if res.Kind == sir.CallBuiltin ||
		(res.Kind != sir.CallEffectOp && res.Sig != nil && (res.Sig.IsBuiltin || res.Sig.HostOp == stdembed.HostOpHttpServerDefault)) {
		return s.lowerBuiltinCall(e, res)
	}

	switch res.Kind {
	case sir.CallVariant:
		return s.lowerVariantCall(e, res)
	case sir.CallActorCtor:
		return s.lowerActorCtorCall(e, res)
	case sir.CallClosure:
		return s.lowerClosureCall(e, res)
	case sir.CallEffectOp:
		return s.lowerEffectOpCall(e, res)
	case sir.CallInterfaceMethod:
		return s.lowerInterfaceCall(e, res)
	case sir.CallFn, sir.CallAssocFn, sir.CallMethod:
		return s.lowerFnOrMethodCall(e, res)
	default:
		if s.quantDepth > 0 {
			s.ctx.hadError = true
			s.ctx.env.addDiag(s.ctx.file, e.Span, "SHR-VERIFY-QUANT-CALL",
				"unsupported call kind is not permitted inside a quantifier body")
		}
		return s.ctx.freshSym("call", s.exprType(e))
	}
}

func (s *lowerState) lowerVariantCall(e *cst.CallExpr, res *sir.CallResolution) Expr {
	args := make([]Expr, len(e.Args))
	for i, a := range e.Args {
		args[i] = s.lowerExpr(a.Value)
		if s.returned {
			return Expr{}
		}
	}
	retType := s.exprType(e)
	en := s.ctx.env.reg.Register(retType, s.ctx.env.lookupType)
	switch en.Kind {
	case TEOption:
		if res.Name == "Some" && len(args) == 1 {
			return CallExpr(en.SomeCtor, retType, args[0])
		}
		return SymExpr(en.NoneCtor, retType)
	case TEResult:
		if res.Name == "Ok" && len(args) == 1 {
			return CallExpr(en.OkCtor, retType, args[0])
		}
		if res.Name == "Err" && len(args) == 1 {
			return CallExpr(en.ErrCtor, retType, args[0])
		}
	case TEEnum:
		for _, vr := range en.Variants {
			if vr.Name == res.Name {
				if len(args) == 0 {
					return SymExpr(vr.Ctor, retType)
				}
				return CallExpr(vr.Ctor, retType, args...)
			}
		}
	}
	if s.quantDepth > 0 {
		s.ctx.hadError = true
		s.ctx.env.addDiag(s.ctx.file, e.Span, "SHR-VERIFY-QUANT-CALL",
			fmt.Sprintf("unsupported variant call `%s` inside a quantifier body", res.Name))
	}
	return s.ctx.freshSym("variant", retType)
}

func (s *lowerState) lowerBuiltinCall(e *cst.CallExpr, res *sir.CallResolution) Expr {
	retType := s.exprType(e)

	// Wrapper `.from(v)` and `.value()`!
	if res.Name == "from" && res.ReceiverType != "" && res.Module != "" {
		argVal := s.lowerExpr(e.Args[0].Value)
		if s.returned {
			return Expr{}
		}
		resEn := s.ctx.env.reg.Register(retType, s.ctx.env.lookupType)
		okType, _, _ := sir.IsResultType(retType)
		wrapEn := s.ctx.env.reg.Register(okType, s.ctx.env.lookupType)
		okVal := CallExpr(resEn.OkCtor, retType, CallExpr(wrapEn.Ctor, okType, argVal))
		if nt, ok := sir.Prune(okType).(*sir.NamedType); ok {
			if td := s.ctx.env.lookupTypeAST(nt.Module, nt.Name); td != nil && td.Where != nil {
				// P0-9: Match interpreter/codegen exact refinement error message!
				errVal := CallExpr(resEn.ErrCtor, retType, StringExpr("refinement constraint failed for "+td.Name))
				pred := s.evalWrapperWhere(nt, td, argVal)
				return Ite(pred, okVal, errVal)
			}
		}
		return okVal
	}
	if res.Name == "value" && res.ReceiverType != "" && res.Module != "" {
		if fe, ok := unwrapParens(e.Callee).(*cst.FieldExpr); ok {
			recv := s.lowerExpr(fe.X)
			if s.returned {
				return Expr{}
			}
			recvT := s.exprType(fe.X)
			en := s.ctx.env.reg.Register(recvT, s.ctx.env.lookupType)
			return CallExpr(en.WrapValSel, retType, recv)
		}
	}

	// Prelude associated functions: Int32.*, Int64.*, Float64.*, String.fromUtf8,
	// Bytes.*, List.*, Map.new, Set.new, HttpServer.default.
	if res.Sig == nil || !res.Sig.HasSelf {
		args := make([]Expr, len(e.Args))
		for i, a := range e.Args {
			args[i] = s.lowerExpr(a.Value)
			if s.returned {
				return Expr{}
			}
		}
		if res.Sig != nil {
			_, args, _ = alignCallArgsWithPlaces(res.Sig, e.Args, args, nil)
		}
		switch res.ReceiverType {
		case "Int32":
			switch res.Name {
			case "truncFrom":
				if len(args) == 1 {
					s.ctx.env.reg.MarkTruncI64I32Used()
					return CallExpr("shr_trunc_i64_to_i32", sir.TypeInt32, args[0])
				}
			case "tryFrom":
				if len(args) == 1 {
					optEn := s.ctx.env.reg.Register(retType, s.ctx.env.lookupType)
					v := args[0]
					return Ite(
						And(Ge(v, IntExpr(minInt32Val)), Le(v, IntExpr(maxInt32Val))),
						CallExpr(optEn.SomeCtor, retType, v),
						SymExpr(optEn.NoneCtor, retType),
					)
				}
			}
		case "Int64":
			switch res.Name {
			case "fromInt32":
				if len(args) == 1 {
					v := args[0]
					v.Type = sir.TypeInt64
					return v
				}
			case "fromInt32Unsigned":
				if len(args) == 1 {
					v := args[0]
					out := Ite(Ge(v, IntExpr(0)), v, Add(v, BigIntExpr(bigPow2_32)))
					out.Type = sir.TypeInt64
					return out
				}
			case "fromHiLo":
				if len(args) == 2 {
					hi, lo := args[0], args[1]
					loU := Ite(Ge(lo, IntExpr(0)), lo, Add(lo, BigIntExpr(bigPow2_32)))
					out := Add(Mul(hi, BigIntExpr(bigPow2_32)), loU)
					out.Type = sir.TypeInt64
					return out
				}
			}
		case "Float64":
			if res.Name == "fromBits" && len(args) == 1 {
				s.ctx.env.reg.MarkF64BitsUsed()
				return CallExpr("shr_f64_from_bits", sir.TypeFloat64, args[0])
			}
		case "String":
			if res.Name == "fromUtf8" && len(args) == 1 {
				s.ctx.env.reg.MarkUtf8ValidUsed()
				raw := CallExpr("bytes_raw", sir.TypeString, args[0])
				resEn := s.ctx.env.reg.Register(retType, s.ctx.env.lookupType)
				return Ite(
					CallExpr("shr_utf8_valid", sir.TypeBool, raw),
					CallExpr(resEn.OkCtor, retType, raw),
					CallExpr(resEn.ErrCtor, retType, StringExpr("invalid UTF-8 byte sequence")),
				)
			}
		case "Bytes":
			switch res.Name {
			case "new":
				return CallExpr("mk_bytes", sir.TypeBytes, StringExpr(""))
			case "withCapacity":
				if len(args) == 1 {
					capVal := args[0]
					s.emitVC(VCAORTEBounds, VCPolarityUnsat, e.Span, "Bytes.withCapacity capacity out of bounds (0..67108864)", nil,
						And(Le(IntExpr(0), capVal), Le(capVal, IntExpr(maxBytesWithCapacity))))
					return CallExpr("mk_bytes", sir.TypeBytes, StringExpr(""))
				}
			case "fromList":
				if len(args) == 1 {
					resEn := s.ctx.env.reg.Register(retType, s.ctx.env.lookupType)
					if vals, ok := extractConcreteIntSeq(Fold(args[0])); ok {
						buf := make([]byte, len(vals))
						allValid := true
						for i, iv := range vals {
							if iv == nil || iv.Sign() < 0 || iv.Cmp(big.NewInt(255)) > 0 {
								allValid = false
								break
							}
							buf[i] = byte(iv.Int64())
						}
						if allValid {
							return CallExpr(resEn.OkCtor, retType, CallExpr("mk_bytes", sir.TypeBytes, StringExpr(string(buf))))
						}
						return CallExpr(resEn.ErrCtor, retType, StringExpr("byte value out of range 0..255"))
					}
					s.ctx.env.reg.MarkBytesFromListUsed(resEn.ID)
					return CallExpr("shr_bytes_from_list", retType, args[0])
				}
			}
		case "List":
			elemT, _ := sir.IsListType(retType)
			elemEn := s.ctx.env.reg.Register(elemT, s.ctx.env.lookupType)
			if res.Name == "new" {
				return EmptySeqExpr(elemEn, retType)
			}
			if res.Name == "withCapacity" && len(args) == 1 {
				capVal := args[0]
				s.emitVC(VCAORTEBounds, VCPolarityUnsat, e.Span, "List.withCapacity capacity out of bounds (0..16777216)", nil,
					And(Le(IntExpr(0), capVal), Le(capVal, IntExpr(maxListWithCapacity))))
				return EmptySeqExpr(elemEn, retType)
			}
		case "Set":
			if res.Name == "new" {
				en := s.ctx.env.reg.Register(retType, s.ctx.env.lookupType)
				initExpr := CallExpr(en.Ctor, retType, EmptySeqExpr(en.Elem, nil))
				var sym Expr
				if s.inUnfold {
					sym = s.bindUnfoldLet("set_empty", initExpr, retType)
				} else {
					sym = s.ctx.freshSym("set_empty", retType)
					s.addHyp(Eq(sym, initExpr))
				}
				s.setSpine(sym.StrVal, false, nil, nil)
				return sym
			}
		case "Map":
			if res.Name == "new" {
				en := s.ctx.env.reg.Register(retType, s.ctx.env.lookupType)
				initExpr := CallExpr(en.Ctor, retType, EmptySeqExpr(en.Key, nil), EmptySeqExpr(en.Val, nil))
				var sym Expr
				if s.inUnfold {
					sym = s.bindUnfoldLet("map_empty", initExpr, retType)
				} else {
					sym = s.ctx.freshSym("map_empty", retType)
					s.addHyp(Eq(sym, initExpr))
				}
				s.setSpine(sym.StrVal, true, nil, nil)
				return sym
			}
		case "HttpServer":
			if res.Name == "default" {
				en := s.ctx.env.reg.Register(retType, s.ctx.env.lookupType)
				return SymExpr(en.Ctor, retType)
			}
		}
		if s.quantDepth > 0 {
			s.ctx.hadError = true
			s.ctx.env.addDiag(s.ctx.file, e.Span, "SHR-VERIFY-QUANT-CALL",
				fmt.Sprintf("unsupported builtin call `%s.%s` is not permitted inside a quantifier body", res.ReceiverType, res.Name))
		}
		return s.ctx.freshSym("builtin_assoc", retType)
	}

	// Prelude receiver methods: Int32, Int64, Float64, String, Bytes, List, Set, Map, Option, Result.
	fe, ok := unwrapParens(e.Callee).(*cst.FieldExpr)
	if !ok {
		if s.quantDepth > 0 {
			s.ctx.hadError = true
			s.ctx.env.addDiag(s.ctx.file, e.Span, "SHR-VERIFY-QUANT-CALL",
				fmt.Sprintf("unsupported builtin method `%s` inside a quantifier body", res.Name))
		}
		return s.ctx.freshSym("builtin_meth", retType)
	}
	recvType := s.exprType(fe.X)
	isMutRecv := res.Sig != nil && res.Sig.SelfMutable
	if isMutRecv && s.inQuantBody {
		s.ctx.hadError = true
		s.ctx.env.addDiag(s.ctx.file, e.Span, "SHR-VERIFY-QUANT-IMPURE",
			fmt.Sprintf("mutating method `%s.%s` is not permitted inside a quantifier body", res.ReceiverType, res.Name))
		return s.ctx.freshSym("quant_impure_err", retType)
	}
	var recvPlace resolvedPlace
	var recv Expr
	if isMutRecv {
		// Audit #3 class-wide single-eval: resolve mut receiver place ONCE before args,
		// then read through already-resolved steps AFTER args (matching interp/eval.go!).
		recvPlace = s.resolvePlace(fe.X)
		if s.returned {
			return Expr{}
		}
		if !recvPlace.ok {
			recv = s.lowerExpr(fe.X)
			if s.returned {
				return Expr{}
			}
		}
	} else {
		recv = s.lowerExpr(fe.X)
		if s.returned {
			return Expr{}
		}
	}
	args := make([]Expr, len(e.Args))
	for i, a := range e.Args {
		args[i] = s.lowerExpr(a.Value)
		if s.returned {
			return Expr{}
		}
	}
	if res.Sig != nil {
		_, args, _ = alignCallArgsWithPlaces(res.Sig, e.Args, args, nil)
	}
	if isMutRecv && recvPlace.ok {
		recv = s.readPlace(recvPlace, recvType, true)
	}

	switch res.ReceiverType {
	case "Int32":
		switch res.Name {
		case "wrappingAdd":
			s.ctx.env.reg.MarkWAddI32Used()
			return CallExpr("shr_wadd_i32", sir.TypeInt32, recv, args[0])
		case "wrappingSub":
			s.ctx.env.reg.MarkWSubI32Used()
			return CallExpr("shr_wsub_i32", sir.TypeInt32, recv, args[0])
		case "wrappingMul":
			s.ctx.env.reg.MarkM1OpUsed("shr_wmul_i32")
			return CallExpr("shr_wmul_i32", sir.TypeInt32, recv, args[0])
		case "toFloat64":
			return CallExpr("(_ to_fp 11 53)", sir.TypeFloat64, SymExpr("RNE", nil), CallExpr("to_real", nil, recv))
		case "bitAnd":
			return s.lowerBitAndExactOrUF(recv, args[0], 32, sir.TypeInt32, "shr_band_i32")
		case "bitOr":
			s.ctx.env.reg.MarkM1OpUsed("shr_bor_i32")
			return CallExpr("shr_bor_i32", sir.TypeInt32, recv, args[0])
		case "bitXor":
			s.ctx.env.reg.MarkM1OpUsed("shr_bxor_i32")
			return CallExpr("shr_bxor_i32", sir.TypeInt32, recv, args[0])
		case "bitNot":
			out := Sub(IntExpr(-1), recv)
			out.Type = sir.TypeInt32
			return out
		case "shl":
			s.emitVC(VCAORTEBounds, VCPolarityUnsat, e.Span, "Int32.shl shift count out of bounds (0..31)", nil,
				And(Le(IntExpr(0), args[0]), Lt(args[0], IntExpr(32))))
			s.ctx.env.reg.MarkM1OpUsed("shr_shl_i32")
			return CallExpr("shr_shl_i32", sir.TypeInt32, recv, args[0])
		case "shrU":
			return s.lowerShrUExactOrUF(recv, args[0], 32, sir.TypeInt32, "shr_shru_i32", e.Span)
		case "shrS":
			return s.lowerShrSExactOrUF(recv, args[0], 32, sir.TypeInt32, "shr_shrs_i32", e.Span)
		case "rotl":
			s.emitVC(VCAORTEBounds, VCPolarityUnsat, e.Span, "Int32.rotl rotate count out of bounds (0..31)", nil,
				And(Le(IntExpr(0), args[0]), Lt(args[0], IntExpr(32))))
			s.ctx.env.reg.MarkM1OpUsed("shr_rotl_i32")
			return CallExpr("shr_rotl_i32", sir.TypeInt32, recv, args[0])
		case "rotr":
			s.emitVC(VCAORTEBounds, VCPolarityUnsat, e.Span, "Int32.rotr rotate count out of bounds (0..31)", nil,
				And(Le(IntExpr(0), args[0]), Lt(args[0], IntExpr(32))))
			s.ctx.env.reg.MarkM1OpUsed("shr_rotr_i32")
			return CallExpr("shr_rotr_i32", sir.TypeInt32, recv, args[0])
		}

	case "Int64":
		switch res.Name {
		case "wrappingAdd":
			s.ctx.env.reg.MarkWAddI64Used()
			return CallExpr("shr_wadd_i64", sir.TypeInt64, recv, args[0])
		case "wrappingSub":
			s.ctx.env.reg.MarkWSubI64Used()
			return CallExpr("shr_wsub_i64", sir.TypeInt64, recv, args[0])
		case "wrappingMul":
			s.ctx.env.reg.MarkM1OpUsed("shr_wmul_i64")
			return CallExpr("shr_wmul_i64", sir.TypeInt64, recv, args[0])
		case "mulHiU":
			s.ctx.env.reg.MarkM1OpUsed("shr_mul_hi_u64")
			return CallExpr("shr_mul_hi_u64", sir.TypeInt64, recv, args[0])
		case "toFloat64":
			s.ctx.env.reg.MarkM1OpUsed("shr_i64_to_f64")
			return CallExpr("shr_i64_to_f64", sir.TypeFloat64, recv)
		case "bitAnd":
			return s.lowerBitAndExactOrUF(recv, args[0], 64, sir.TypeInt64, "shr_band_i64")
		case "bitOr":
			s.ctx.env.reg.MarkM1OpUsed("shr_bor_i64")
			return CallExpr("shr_bor_i64", sir.TypeInt64, recv, args[0])
		case "bitXor":
			s.ctx.env.reg.MarkM1OpUsed("shr_bxor_i64")
			return CallExpr("shr_bxor_i64", sir.TypeInt64, recv, args[0])
		case "bitNot":
			out := Sub(IntExpr(-1), recv)
			out.Type = sir.TypeInt64
			return out
		case "shl":
			s.emitVC(VCAORTEBounds, VCPolarityUnsat, e.Span, "Int64.shl shift count out of bounds (0..63)", nil,
				And(Le(IntExpr(0), args[0]), Lt(args[0], IntExpr(64))))
			s.ctx.env.reg.MarkM1OpUsed("shr_shl_i64")
			return CallExpr("shr_shl_i64", sir.TypeInt64, recv, args[0])
		case "shrU":
			return s.lowerShrUExactOrUF(recv, args[0], 64, sir.TypeInt64, "shr_shru_i64", e.Span)
		case "shrS":
			return s.lowerShrSExactOrUF(recv, args[0], 64, sir.TypeInt64, "shr_shrs_i64", e.Span)
		case "rotl":
			s.emitVC(VCAORTEBounds, VCPolarityUnsat, e.Span, "Int64.rotl rotate count out of bounds (0..63)", nil,
				And(Le(IntExpr(0), args[0]), Lt(args[0], IntExpr(64))))
			s.ctx.env.reg.MarkM1OpUsed("shr_rotl_i64")
			return CallExpr("shr_rotl_i64", sir.TypeInt64, recv, args[0])
		case "rotr":
			s.emitVC(VCAORTEBounds, VCPolarityUnsat, e.Span, "Int64.rotr rotate count out of bounds (0..63)", nil,
				And(Le(IntExpr(0), args[0]), Lt(args[0], IntExpr(64))))
			s.ctx.env.reg.MarkM1OpUsed("shr_rotr_i64")
			return CallExpr("shr_rotr_i64", sir.TypeInt64, recv, args[0])
		}

	case "Float64":
		switch res.Name {
		case "toBits":
			s.ctx.env.reg.MarkF64BitsUsed()
			return CallExpr("shr_f64_to_bits", sir.TypeInt64, recv)
		case "isNaN":
			return CallExpr("fp.isNaN", sir.TypeBool, recv)
		case "isInfinite":
			return CallExpr("fp.isInfinite", sir.TypeBool, recv)
		case "isFinite":
			return And(Not(CallExpr("fp.isNaN", sir.TypeBool, recv)), Not(CallExpr("fp.isInfinite", sir.TypeBool, recv)))
		}

	case "String":
		switch res.Name {
		case "len":
			// P1-8: Every `.len()` emits VC-AORTE-OVERFLOW (<= len 2147483647)!
			ln := StrLen(recv)
			s.emitVC(VCAORTEOverflow, VCPolarityUnsat, e.Span, "String.len() overflows Int32", nil,
				Le(ln, IntExpr(maxInt32Val)))
			return ln
		case "isEmpty":
			return Eq(StrLen(recv), IntExpr(0))
		case "startsWith":
			return StrPrefixOf(args[0], recv)
		case "endsWith":
			return StrSuffixOf(args[0], recv)
		case "contains":
			return StrContains(recv, args[0])
		case "indexOf":
			optEn := s.ctx.env.reg.Register(retType, s.ctx.env.lookupType)
			idxName := fmt.Sprintf("__iof_%d", s.ctx.nextSym)
			s.ctx.nextSym++
			idxSym := SymExpr(idxName, sir.TypeInt32)
			return LetExpr(
				[]LetBinding{{Name: idxName, Value: StrIndexOf(recv, args[0], IntExpr(0)), Type: sir.TypeInt32}},
				Ite(Ge(idxSym, IntExpr(0)), CallExpr(optEn.SomeCtor, retType, idxSym), SymExpr(optEn.NoneCtor, retType)),
			)
		case "trim":
			if recv.Kind == ExprString {
				return StringExpr(strings.TrimSpace(recv.StrVal))
			}
			s.ctx.env.reg.MarkTrimUsed()
			out := CallExpr("shr_str_trim", sir.TypeString, recv)
			s.recordUtf8Valid(out)
			return out
		case "byteAt":
			s.emitVC(VCAORTEBounds, VCPolarityUnsat, e.Span, "String.byteAt index out of bounds", nil,
				And(Le(IntExpr(0), args[0]), Lt(args[0], StrLen(recv))))
			return StrToCode(StrAt(recv, args[0]))
		case "getByte":
			optEn := s.ctx.env.reg.Register(retType, s.ctx.env.lookupType)
			return Ite(
				And(Le(IntExpr(0), args[0]), Lt(args[0], StrLen(recv))),
				CallExpr(optEn.SomeCtor, retType, StrToCode(StrAt(recv, args[0]))),
				SymExpr(optEn.NoneCtor, retType),
			)
		case "slice":
			s.ctx.env.reg.MarkUtf8BoundaryUsed()
			rngT := s.exprType(e.Args[0].Value)
			rngEn := s.ctx.env.reg.Register(rngT, s.ctx.env.lookupType)
			lo := CallExpr(rngEn.RangeStart, rngEn.Elem.Type, args[0])
			hi := CallExpr(rngEn.RangeEnd, rngEn.Elem.Type, args[0])
			s.emitVC(VCAORTEBounds, VCPolarityUnsat, e.Span, "String.slice range out of bounds or not on UTF-8 char boundary", nil,
				And(
					Le(IntExpr(0), lo),
					Le(lo, hi),
					Le(hi, StrLen(recv)),
					CallExpr("shr_is_utf8_boundary", sir.TypeBool, recv, lo),
					CallExpr("shr_is_utf8_boundary", sir.TypeBool, recv, hi),
				))
			out := StrSubstr(recv, lo, Sub(hi, lo))
			s.recordUtf8Valid(out)
			return out
		case "toBytes":
			return CallExpr("mk_bytes", sir.TypeBytes, recv)
		case "split":
			s.emitVC(VCAORTEBounds, VCPolarityUnsat, e.Span, "String.split separator must be non-empty", nil,
				Gt(StrLen(args[0]), IntExpr(0)))
			s.ctx.env.reg.MarkStrSplitUsed()
			return CallExpr("shr_str_split", retType, recv, args[0])
		case "replace":
			s.emitVC(VCAORTEBounds, VCPolarityUnsat, e.Span, "String.replace old pattern must be non-empty", nil,
				Gt(StrLen(args[0]), IntExpr(0)))
			out := StrReplaceAll(recv, args[0], args[1])
			s.recordUtf8Valid(out)
			return out
		}

	case "Bytes":
		raw := CallExpr("bytes_raw", sir.TypeString, recv)
		switch res.Name {
		case "len":
			ln := StrLen(raw)
			s.emitVC(VCAORTEOverflow, VCPolarityUnsat, e.Span, "Bytes.len() overflows Int32", nil,
				Le(ln, IntExpr(maxInt32Val)))
			return ln
		case "isEmpty":
			return Eq(StrLen(raw), IntExpr(0))
		case "compact":
			return recv
		case "byteAt":
			s.emitVC(VCAORTEBounds, VCPolarityUnsat, e.Span, "Bytes.byteAt index out of bounds", nil,
				And(Le(IntExpr(0), args[0]), Lt(args[0], StrLen(raw))))
			s.recordByteRead(raw, args[0])
			return StrToCode(StrAt(raw, args[0]))
		case "get":
			optEn := s.ctx.env.reg.Register(retType, s.ctx.env.lookupType)
			s.recordByteRead(raw, args[0])
			return Ite(
				And(Le(IntExpr(0), args[0]), Lt(args[0], StrLen(raw))),
				CallExpr(optEn.SomeCtor, retType, StrToCode(StrAt(raw, args[0]))),
				SymExpr(optEn.NoneCtor, retType),
			)
		case "slice":
			rngT := s.exprType(e.Args[0].Value)
			rngEn := s.ctx.env.reg.Register(rngT, s.ctx.env.lookupType)
			lo := CallExpr(rngEn.RangeStart, rngEn.Elem.Type, args[0])
			hi := CallExpr(rngEn.RangeEnd, rngEn.Elem.Type, args[0])
			s.emitVC(VCAORTEBounds, VCPolarityUnsat, e.Span, "Bytes.slice range out of bounds", nil,
				And(Le(IntExpr(0), lo), Le(lo, hi), Le(hi, StrLen(raw))))
			return CallExpr("mk_bytes", sir.TypeBytes, StrSubstr(raw, lo, Sub(hi, lo)))
		case "push":
			// P1-8 / P2-3: Uniform with List.push — single-element push NEVER emits
			// a MaxInt32 overflow VC (multi-call > MaxInt32 growth is checked at runtime,
			// while Bytes.len() / Bytes.append() / Bytes.concat() emit VCAORTEOverflow).
			// Byte range (0..255) is still statically checked via VCAORTEBounds.
			s.emitVC(VCAORTEBounds, VCPolarityUnsat, e.Span, "Bytes.push byte value out of range (0..255)", nil,
				And(Le(IntExpr(0), args[0]), Le(args[0], IntExpr(255))))
			updated := CallExpr("mk_bytes", sir.TypeBytes, StrConcat(raw, StrFromCode(args[0])))
			s.writePlace(recvPlace, updated, recvType, false, false, true)
			return SymExpr("mk_unit", sir.TypeUnit)
		case "append":
			otherRaw := CallExpr("bytes_raw", sir.TypeString, args[0])
			s.emitVC(VCAORTEOverflow, VCPolarityUnsat, e.Span, "Bytes.append length overflows Int32", nil,
				Le(Add(StrLen(raw), StrLen(otherRaw)), IntExpr(maxInt32Val)))
			updated := CallExpr("mk_bytes", sir.TypeBytes, StrConcat(raw, otherRaw))
			s.writePlace(recvPlace, updated, recvType, false, false, true)
			return SymExpr("mk_unit", sir.TypeUnit)
		case "concat":
			otherRaw := CallExpr("bytes_raw", sir.TypeString, args[0])
			s.emitVC(VCAORTEOverflow, VCPolarityUnsat, e.Span, "Bytes.concat length overflows Int32", nil,
				Le(Add(StrLen(raw), StrLen(otherRaw)), IntExpr(maxInt32Val)))
			return CallExpr("mk_bytes", sir.TypeBytes, StrConcat(raw, otherRaw))
		}

	case "List":
		switch res.Name {
		case "len":
			ln := SeqLen(recv)
			s.emitVC(VCAORTEOverflow, VCPolarityUnsat, e.Span, "List.len() overflows Int32", nil,
				Le(ln, IntExpr(maxInt32Val)))
			return ln
		case "isEmpty":
			return Eq(SeqLen(recv), IntExpr(0))
		case "compact":
			return recv
		case "get":
			optEn := s.ctx.env.reg.Register(retType, s.ctx.env.lookupType)
			elemT, _ := sir.IsListType(recvType)
			return Ite(
				And(Le(IntExpr(0), args[0]), Lt(args[0], SeqLen(recv))),
				CallExpr(optEn.SomeCtor, retType, SeqNth(recv, args[0], elemT)),
				SymExpr(optEn.NoneCtor, retType),
			)
		case "slice":
			rngT := s.exprType(e.Args[0].Value)
			rngEn := s.ctx.env.reg.Register(rngT, s.ctx.env.lookupType)
			lo := CallExpr(rngEn.RangeStart, rngEn.Elem.Type, args[0])
			hi := CallExpr(rngEn.RangeEnd, rngEn.Elem.Type, args[0])
			s.emitVC(VCAORTEBounds, VCPolarityUnsat, e.Span, "List.slice range out of bounds", nil,
				And(Le(IntExpr(0), lo), Le(lo, hi), Le(hi, SeqLen(recv))))
			return SeqExtract(recv, lo, Sub(hi, lo))
		case "push":
			// P1-8: List.push NEVER emits MaxInt32 overflow VC, and result does NOT carry ParamInv!
			updated := SeqConcat(recv, SeqUnit(args[0]))
			updated.Type = recvType
			s.writePlace(recvPlace, updated, recvType, false, false, true)
			return SymExpr("mk_unit", sir.TypeUnit)
		case "pop":
			optEn := s.ctx.env.reg.Register(retType, s.ctx.env.lookupType)
			elemT, _ := sir.IsListType(recvType)
			isEmpty := Eq(SeqLen(recv), IntExpr(0))
			lastIdx := Sub(SeqLen(recv), IntExpr(1))
			newList := Ite(isEmpty, recv, SeqExtract(recv, IntExpr(0), lastIdx))
			newList.Type = recvType
			s.writePlace(recvPlace, newList, recvType, false, false, true)
			return Ite(
				isEmpty,
				SymExpr(optEn.NoneCtor, retType),
				CallExpr(optEn.SomeCtor, retType, SeqNth(recv, lastIdx, elemT)),
			)
		case "append":
			s.emitVC(VCAORTEOverflow, VCPolarityUnsat, e.Span, "List.append length overflows Int32", nil,
				Le(Add(SeqLen(recv), SeqLen(args[0])), IntExpr(maxInt32Val)))
			updated := SeqConcat(recv, args[0])
			updated.Type = recvType
			s.writePlace(recvPlace, updated, recvType, false, false, true)
			return SymExpr("mk_unit", sir.TypeUnit)
		case "concat":
			s.emitVC(VCAORTEOverflow, VCPolarityUnsat, e.Span, "List.concat length overflows Int32", nil,
				Le(Add(SeqLen(recv), SeqLen(args[0])), IntExpr(maxInt32Val)))
			out := SeqConcat(recv, args[0])
			out.Type = retType
			return out
		case "clear":
			elemT, _ := sir.IsListType(recvType)
			elemEn := s.ctx.env.reg.Register(elemT, s.ctx.env.lookupType)
			s.writePlace(recvPlace, EmptySeqExpr(elemEn, recvType), recvType, true, false, true)
			return SymExpr("mk_unit", sir.TypeUnit)
		}

	case "Option":
		en := s.ctx.env.reg.Register(recvType, s.ctx.env.lookupType)
		switch res.Name {
		case "isSome":
			return CallExpr("(_ is "+en.SomeCtor+")", sir.TypeBool, recv)
		case "isNone":
			return CallExpr("(_ is "+en.NoneCtor+")", sir.TypeBool, recv)
		case "unwrapOr":
			return Ite(
				CallExpr("(_ is "+en.SomeCtor+")", sir.TypeBool, recv),
				CallExpr(en.SomeSel, retType, recv),
				args[0],
			)
		}

	case "Result":
		en := s.ctx.env.reg.Register(recvType, s.ctx.env.lookupType)
		switch res.Name {
		case "isOk":
			return CallExpr("(_ is "+en.OkCtor+")", sir.TypeBool, recv)
		case "isErr":
			return CallExpr("(_ is "+en.ErrCtor+")", sir.TypeBool, recv)
		case "ok":
			optEn := s.ctx.env.reg.Register(retType, s.ctx.env.lookupType)
			return Ite(
				CallExpr("(_ is "+en.OkCtor+")", sir.TypeBool, recv),
				CallExpr(optEn.SomeCtor, retType, CallExpr(en.OkSel, en.Key.Type, recv)),
				SymExpr(optEn.NoneCtor, retType),
			)
		case "err":
			optEn := s.ctx.env.reg.Register(retType, s.ctx.env.lookupType)
			return Ite(
				CallExpr("(_ is "+en.ErrCtor+")", sir.TypeBool, recv),
				CallExpr(optEn.SomeCtor, retType, CallExpr(en.ErrSel, en.Val.Type, recv)),
				SymExpr(optEn.NoneCtor, retType),
			)
		case "unwrapOr":
			return Ite(
				CallExpr("(_ is "+en.OkCtor+")", sir.TypeBool, recv),
				CallExpr(en.OkSel, retType, recv),
				args[0],
			)
		}

	case "Set":
		en := s.ctx.env.reg.Register(recvType, s.ctx.env.lookupType)
		q := CallExpr(en.SetSeqSel, nil, recv)
		switch res.Name {
		case "len":
			ln := SeqLen(q)
			s.emitVC(VCAORTEOverflow, VCPolarityUnsat, e.Span, "Set.len() overflows Int32", nil,
				Le(ln, IntExpr(maxInt32Val)))
			return ln
		case "isEmpty":
			return Eq(SeqLen(q), IntExpr(0))
		case "contains":
			return SeqContains(q, SeqUnit(args[0]))
		case "insert":
			// Trusted constructor uniqueness: insert only appends if not already present (P0-4).
			newSet := Ite(
				SeqContains(q, SeqUnit(args[0])),
				recv,
				CallExpr(en.Ctor, recvType, SeqConcat(q, SeqUnit(args[0]))),
			)
			sym := s.writePlace(recvPlace, newSet, recvType, false, false, true)
			op := recordedSetOp{
				kind:  "insert",
				entry: en,
				s1:    s.closeOverUnfoldLets(recv),
				s2:    s.closeOverUnfoldLets(sym),
				elem:  s.closeOverUnfoldLets(args[0]),
			}
			if len(s.unfoldConds) > 0 {
				op.guard = s.closeOverUnfoldLets(And(s.unfoldConds...))
			}
			s.setOps = append(s.setOps, op)
			// Track finite spine <= 8.
			if sp, ok := s.getSpine(recv); ok && !sp.isMap && len(sp.setElems) < 8 {
				nextElems := append([]Expr(nil), sp.setElems...)
				nextElems = append(nextElems, args[0])
				s.setSpine(sym.StrVal, false, nextElems, nil)
			}
			return SymExpr("mk_unit", sir.TypeUnit)
		case "remove":
			idx := SeqIndexOf(q, SeqUnit(args[0]), IntExpr(0))
			spliced := SeqConcat(
				SeqExtract(q, IntExpr(0), idx),
				SeqExtract(q, Add(idx, IntExpr(1)), Sub(Sub(SeqLen(q), idx), IntExpr(1))),
			)
			newSet := Ite(Lt(idx, IntExpr(0)), recv, CallExpr(en.Ctor, recvType, spliced))
			sym := s.writePlace(recvPlace, newSet, recvType, false, false, true)
			op := recordedSetOp{
				kind:  "remove",
				entry: en,
				s1:    s.closeOverUnfoldLets(recv),
				s2:    s.closeOverUnfoldLets(sym),
				elem:  s.closeOverUnfoldLets(args[0]),
			}
			if len(s.unfoldConds) > 0 {
				op.guard = s.closeOverUnfoldLets(And(s.unfoldConds...))
			}
			s.setOps = append(s.setOps, op)
			return Ge(idx, IntExpr(0))
		case "sameElements":
			return s.lowerSetSameElements(en, recv, args[0])
		}

	case "Map":
		en := s.ctx.env.reg.Register(recvType, s.ctx.env.lookupType)
		ks := CallExpr(en.MapKeysSel, nil, recv)
		vs := CallExpr(en.MapValsSel, nil, recv)
		switch res.Name {
		case "len":
			ln := SeqLen(ks)
			s.emitVC(VCAORTEOverflow, VCPolarityUnsat, e.Span, "Map.len() overflows Int32", nil,
				Le(ln, IntExpr(maxInt32Val)))
			return ln
		case "isEmpty":
			return Eq(SeqLen(ks), IntExpr(0))
		case "containsKey":
			return SeqContains(ks, SeqUnit(args[0]))
		case "get":
			optEn := s.ctx.env.reg.Register(retType, s.ctx.env.lookupType)
			return mapGetExpr(en, optEn, recv, args[0])
		case "insert":
			// Parallel-sequence in-place value overwrite or append (P0-4).
			k, v := args[0], args[1]
			idx := SeqIndexOf(ks, SeqUnit(k), IntExpr(0))
			newKsAppend := SeqConcat(ks, SeqUnit(k))
			newVsAppend := SeqConcat(vs, SeqUnit(v))
			newVsUpdate := SeqConcat(
				SeqExtract(vs, IntExpr(0), idx),
				SeqUnit(v),
				SeqExtract(vs, Add(idx, IntExpr(1)), Sub(Sub(SeqLen(vs), idx), IntExpr(1))),
			)
			newMap := Ite(
				Lt(idx, IntExpr(0)),
				CallExpr(en.Ctor, recvType, newKsAppend, newVsAppend),
				CallExpr(en.Ctor, recvType, ks, newVsUpdate),
			)
			sym := s.writePlace(recvPlace, newMap, recvType, false, false, true)
			// Record for Z3 Map.insert frame completeness lemma (closed over unfoldLets if inside pure helper).
			op := recordedMapOp{
				kind:  "insert",
				entry: en,
				m1:    s.closeOverUnfoldLets(recv),
				m2:    s.closeOverUnfoldLets(sym),
				key:   s.closeOverUnfoldLets(k),
				val:   s.closeOverUnfoldLets(v),
			}
			if len(s.unfoldConds) > 0 {
				op.guard = s.closeOverUnfoldLets(And(s.unfoldConds...))
			}
			s.mapOps = append(s.mapOps, op)
			if sp, ok := s.getSpine(recv); ok && sp.isMap && len(sp.mapPairs) < 8 {
				nextPairs := append([]mapSpineEntry(nil), sp.mapPairs...)
				nextPairs = append(nextPairs, mapSpineEntry{key: k, val: v})
				s.setSpine(sym.StrVal, true, nil, nextPairs)
			}
			return SymExpr("mk_unit", sir.TypeUnit)
		case "remove":
			k := args[0]
			optEn := s.ctx.env.reg.Register(retType, s.ctx.env.lookupType)
			idx := SeqIndexOf(ks, SeqUnit(k), IntExpr(0))
			ksRem := SeqConcat(
				SeqExtract(ks, IntExpr(0), idx),
				SeqExtract(ks, Add(idx, IntExpr(1)), Sub(Sub(SeqLen(ks), idx), IntExpr(1))),
			)
			vsRem := SeqConcat(
				SeqExtract(vs, IntExpr(0), idx),
				SeqExtract(vs, Add(idx, IntExpr(1)), Sub(Sub(SeqLen(vs), idx), IntExpr(1))),
			)
			newMap := Ite(Lt(idx, IntExpr(0)), recv, CallExpr(en.Ctor, recvType, ksRem, vsRem))
			sym := s.writePlace(recvPlace, newMap, recvType, false, false, true)
			op := recordedMapOp{
				kind:  "remove",
				entry: en,
				m1:    s.closeOverUnfoldLets(recv),
				m2:    s.closeOverUnfoldLets(sym),
				key:   s.closeOverUnfoldLets(k),
			}
			if len(s.unfoldConds) > 0 {
				op.guard = s.closeOverUnfoldLets(And(s.unfoldConds...))
			}
			s.mapOps = append(s.mapOps, op)
			return Ite(
				Lt(idx, IntExpr(0)),
				SymExpr(optEn.NoneCtor, retType),
				CallExpr(optEn.SomeCtor, retType, SeqNth(vs, idx, en.Val.Type)),
			)
		case "sameEntries":
			return s.lowerMapSameEntries(en, recv, args[0])
		case "keys":
			out := ks
			out.Type = retType
			return out
		case "values":
			out := vs
			out.Type = retType
			return out
		case "entries":
			entryType := &sir.NamedType{Module: "", Name: "MapEntry", Kind: sir.SymStruct, Args: []sir.Type{en.Key.Type, en.Val.Type}}
			entryEn := s.ctx.env.reg.Register(entryType, s.ctx.env.lookupType)
			if sp, ok := s.getSpine(recv); ok && sp.isMap && len(sp.mapPairs) <= 8 {
				n := len(sp.mapPairs)
				if n == 0 {
					return EmptySeqExpr(entryEn, retType)
				}
				mkLenSeq := func(k int) Expr {
					if k == 0 {
						return EmptySeqExpr(entryEn, retType)
					}
					units := make([]Expr, k)
					for i := 0; i < k; i++ {
						idx := IntExpr(int64(i))
						units[i] = SeqUnit(CallExpr(entryEn.Ctor, entryType, SeqNth(ks, idx, en.Key.Type), SeqNth(vs, idx, en.Val.Type)))
					}
					out := SeqConcat(units...)
					out.Type = retType
					return out
				}
				resExpr := mkLenSeq(n)
				for k := n - 1; k >= 0; k-- {
					resExpr = Ite(Eq(SeqLen(ks), IntExpr(int64(k))), mkLenSeq(k), resExpr)
				}
				return Fold(resExpr)
			}
			uf := s.ctx.env.reg.MapEntriesUFName(en, entryEn)
			return CallExpr(uf, retType, recv)
		}
	}
	if s.quantDepth > 0 {
		s.ctx.hadError = true
		s.ctx.env.addDiag(s.ctx.file, e.Span, "SHR-VERIFY-QUANT-CALL",
			fmt.Sprintf("unsupported builtin call `%s.%s` is not permitted inside a quantifier body", res.ReceiverType, res.Name))
	}
	return s.ctx.freshSym("builtin_res", retType)
}

func pow2BigInt(exp int) *big.Int {
	return new(big.Int).Lsh(big.NewInt(1), uint(exp))
}

func lowBitsMaskPower(e Expr, width int) (int, bool) {
	if e.Kind != ExprInt || e.IntVal == nil || e.IntVal.Sign() <= 0 {
		return 0, false
	}
	p := new(big.Int).Add(e.IntVal, big.NewInt(1))
	m := p.BitLen() - 1
	if m < 1 || m >= width {
		return 0, false
	}
	if p.Cmp(pow2BigInt(m)) == 0 {
		return m, true
	}
	return 0, false
}

func (s *lowerState) lowerBitAndExactOrUF(a, b Expr, width int, typ sir.Type, ufOp string) Expr {
	fa := Fold(a)
	fb := Fold(b)
	if fa.Kind == ExprInt && fa.IntVal != nil {
		if fa.IntVal.Sign() == 0 {
			out := IntExpr(0)
			out.Type = typ
			return out
		}
		if fa.IntVal.Cmp(big.NewInt(-1)) == 0 {
			return b
		}
	}
	if fb.Kind == ExprInt && fb.IntVal != nil {
		if fb.IntVal.Sign() == 0 {
			out := IntExpr(0)
			out.Type = typ
			return out
		}
		if fb.IntVal.Cmp(big.NewInt(-1)) == 0 {
			return a
		}
	}
	if m, ok := lowBitsMaskPower(fb, width); ok {
		return CallExpr("mod", typ, a, BigIntExpr(pow2BigInt(m)))
	}
	if m, ok := lowBitsMaskPower(fa, width); ok {
		return CallExpr("mod", typ, b, BigIntExpr(pow2BigInt(m)))
	}
	s.ctx.env.reg.MarkM1OpUsed(ufOp)
	return CallExpr(ufOp, typ, a, b)
}

func (s *lowerState) lowerShrUExactOrUF(a, bitsExpr Expr, width int, typ sir.Type, ufOp string, span cst.Span) Expr {
	label := fmt.Sprintf("Int%d.shrU shift count out of bounds (0..%d)", width, width-1)
	s.emitVC(VCAORTEBounds, VCPolarityUnsat, span, label, nil,
		And(Le(IntExpr(0), bitsExpr), Lt(bitsExpr, IntExpr(int64(width)))))
	fb := Fold(bitsExpr)
	if fb.Kind == ExprInt && fb.IntVal != nil && fb.IntVal.IsInt64() {
		c := fb.IntVal.Int64()
		if c == 0 {
			return a
		}
		if c >= 1 && c < int64(width) {
			d := BigIntExpr(pow2BigInt(int(c)))
			twoW := BigIntExpr(pow2BigInt(width))
			out := Ite(Ge(a, IntExpr(0)), CallExpr("div", typ, a, d), CallExpr("div", typ, Add(a, twoW), d))
			out.Type = typ
			return out
		}
	}
	s.ctx.env.reg.MarkM1OpUsed(ufOp)
	return CallExpr(ufOp, typ, a, bitsExpr)
}

func (s *lowerState) lowerShrSExactOrUF(a, bitsExpr Expr, width int, typ sir.Type, ufOp string, span cst.Span) Expr {
	label := fmt.Sprintf("Int%d.shrS shift count out of bounds (0..%d)", width, width-1)
	s.emitVC(VCAORTEBounds, VCPolarityUnsat, span, label, nil,
		And(Le(IntExpr(0), bitsExpr), Lt(bitsExpr, IntExpr(int64(width)))))
	fb := Fold(bitsExpr)
	if fb.Kind == ExprInt && fb.IntVal != nil && fb.IntVal.IsInt64() {
		c := fb.IntVal.Int64()
		if c == 0 {
			return a
		}
		if c >= 1 && c < int64(width) {
			d := BigIntExpr(pow2BigInt(int(c)))
			return CallExpr("div", typ, a, d)
		}
	}
	s.ctx.env.reg.MarkM1OpUsed(ufOp)
	return CallExpr(ufOp, typ, a, bitsExpr)
}

func extractConcreteIntSeq(e Expr) ([]*big.Int, bool) {
	if e.Kind == ExprRaw && strings.HasPrefix(e.StrVal, "(as seq.empty ") {
		return nil, true
	}
	if e.Kind == ExprCall {
		if e.Op == "seq.unit" && len(e.Args) == 1 {
			if e.Args[0].Kind == ExprInt && e.Args[0].IntVal != nil {
				return []*big.Int{e.Args[0].IntVal}, true
			}
			return nil, false
		}
		if e.Op == "seq.++" {
			var out []*big.Int
			for _, part := range e.Args {
				sub, ok := extractConcreteIntSeq(part)
				if !ok {
					return nil, false
				}
				out = append(out, sub...)
			}
			return out, true
		}
	}
	return nil, false
}

func (s *lowerState) lowerSetSameElements(en *TypeEntry, a, b Expr) Expr {
	qa := CallExpr(en.SetSeqSel, nil, a)
	qb := CallExpr(en.SetSeqSel, nil, b)
	// If either operand has a statically known finite spine (<= 8), unroll directly (P0-4)!
	if sp, ok := s.getSpine(a); ok && !sp.isMap && len(sp.setElems) <= 8 {
		conj := []Expr{Eq(SeqLen(qa), SeqLen(qb))}
		for _, el := range sp.setElems {
			conj = append(conj, Implies(SeqContains(qa, SeqUnit(el)), SeqContains(qb, SeqUnit(el))))
		}
		return And(conj...)
	}
	if sp, ok := s.getSpine(b); ok && !sp.isMap && len(sp.setElems) <= 8 {
		conj := []Expr{Eq(SeqLen(qa), SeqLen(qb))}
		for _, el := range sp.setElems {
			conj = append(conj, Implies(SeqContains(qb, SeqUnit(el)), SeqContains(qa, SeqUnit(el))))
		}
		return And(conj...)
	}
	uf := s.ctx.env.reg.SetSameUFName(en)
	call := CallExpr(uf, sir.TypeBool, a, b)
	s.sameOps = append(s.sameOps, recordedSameOp{
		isMap: false,
		entry: en,
		a:     s.closeOverUnfoldLets(a),
		b:     s.closeOverUnfoldLets(b),
		call:  s.closeOverUnfoldLets(call),
	})
	return call
}

func (s *lowerState) lowerMapSameEntries(en *TypeEntry, a, b Expr) Expr {
	ksa := CallExpr(en.MapKeysSel, nil, a)
	ksb := CallExpr(en.MapKeysSel, nil, b)
	optEn := s.ctx.env.reg.Register(&sir.NamedType{Name: "Option", Kind: sir.SymEnum, Args: []sir.Type{en.Val.Type}}, s.ctx.env.lookupType)
	// M2: Unrolled sameEntries MUST use EmitEquality (fp.eq for Float64), NEVER raw =!
	unrollFromSpine := func(pairs []mapSpineEntry, src, dst, ksSrc, ksDst Expr) Expr {
		conj := []Expr{Eq(SeqLen(ksSrc), SeqLen(ksDst))}
		for _, pair := range pairs {
			gSrc := mapGetExpr(en, optEn, src, pair.key)
			gDst := mapGetExpr(en, optEn, dst, pair.key)
			conj = append(conj, Implies(
				SeqContains(ksSrc, SeqUnit(pair.key)),
				And(
					SeqContains(ksDst, SeqUnit(pair.key)),
					s.ctx.env.reg.emitEqualityEntry(en.Val, CallExpr(optEn.SomeSel, en.Val.Type, gSrc), CallExpr(optEn.SomeSel, en.Val.Type, gDst)),
				),
			))
		}
		return And(conj...)
	}
	if sp, ok := s.getSpine(a); ok && sp.isMap && len(sp.mapPairs) <= 8 {
		return unrollFromSpine(sp.mapPairs, a, b, ksa, ksb)
	}
	if sp, ok := s.getSpine(b); ok && sp.isMap && len(sp.mapPairs) <= 8 {
		return unrollFromSpine(sp.mapPairs, b, a, ksb, ksa)
	}
	uf := s.ctx.env.reg.MapSameUFName(en)
	call := CallExpr(uf, sir.TypeBool, a, b)
	s.sameOps = append(s.sameOps, recordedSameOp{
		isMap: true,
		entry: en,
		a:     s.closeOverUnfoldLets(a),
		b:     s.closeOverUnfoldLets(b),
		call:  s.closeOverUnfoldLets(call),
	})
	return call
}

func (s *lowerState) lowerCallArgsWithPlaces(sig *sir.FnSig, rawArgs []*cst.CallArg, skipFirstSelf bool) ([]Expr, []resolvedPlace) {
	vals := make([]Expr, len(rawArgs))
	places := make([]resolvedPlace, len(rawArgs))
	isArgMut := func(idx int, a *cst.CallArg) bool {
		if a == nil {
			return false
		}
		if a.Mutable {
			return true
		}
		if sig == nil {
			return false
		}
		if skipFirstSelf && idx == 0 && sig.HasSelf {
			return sig.SelfMutable || (len(sig.Params) > 0 && sig.Params[0] != nil && sig.Params[0].IsSelf && sig.Params[0].Mutable)
		}
		paramPos := idx
		if skipFirstSelf && sig.HasSelf {
			paramPos--
		}
		var nonSelf []*sir.ParamInfo
		for _, p := range sig.Params {
			if p != nil && !p.IsSelf {
				nonSelf = append(nonSelf, p)
			}
		}
		if a.Label != "" {
			for _, p := range nonSelf {
				if p.Name == a.Label {
					return p.Mutable
				}
			}
		} else if paramPos >= 0 && paramPos < len(nonSelf) {
			return nonSelf[paramPos].Mutable
		}
		return false
	}

	// Pass 1: resolve `mut` places and evaluate non-`mut` arguments left-to-right (matching interp/eval.go!).
	for i, a := range rawArgs {
		if a == nil {
			continue
		}
		if isArgMut(i, a) {
			p := s.resolvePlace(a.Value)
			if s.returned {
				return nil, nil
			}
			places[i] = p
			if !p.ok {
				vals[i] = s.lowerExpr(a.Value)
				if s.returned {
					return nil, nil
				}
			}
		} else {
			vals[i] = s.lowerExpr(a.Value)
			if s.returned {
				return nil, nil
			}
		}
	}
	// Pass 2: read all resolved `mut` places AFTER non-`mut` argument expressions finish.
	for i, a := range rawArgs {
		if a == nil || !places[i].ok {
			continue
		}
		vals[i] = s.readPlace(places[i], s.exprType(a.Value), true)
	}
	return vals, places
}

func (s *lowerState) lowerActorCtorCall(e *cst.CallExpr, res *sir.CallResolution) Expr {
	args := make([]Expr, len(e.Args))
	for i, a := range e.Args {
		args[i] = s.lowerExpr(a.Value)
		if s.returned {
			return Expr{}
		}
	}
	retType := s.exprType(e)
	en := s.ctx.env.reg.Register(retType, s.ctx.env.lookupType)
	ad := s.ctx.env.lookupActorAST(res.Module, res.Name)
	td := s.ctx.env.lookupType(res.Module, res.Name)
	if ad != nil && len(ad.Requires) > 0 {
		reqS := s.fork()
		reqS.curMod = s.ctx.env.prog.CanonicalModule(res.Module)
		reqS.locals = nil
		reqS.oldLocals = nil
		reqS.ctorParams = nil
		reqS.ctorParamCount = 0
		reqS.paramCount = 0
		reqS.currentRetType = nil
		reqS.selfVal = Expr{}
		reqS.selfType = nil
		reqS.oldSelfVal = Expr{}
		reqS.actorState = nil
		reqS.oldActorState = nil
		reqS.resultVal = Expr{}
		reqS.hasResult = false
		reqS.returned = false
		reqS.inContract = true
		reqS.inOld = false
		reqS.inEnsures = false
		reqS.inUnfold = false
		reqS.unfoldReturns = nil
		reqS.typeSubstNames = nil
		reqS.typeSubstVals = nil
		if td != nil {
			var tpNames []string
			for _, tp := range td.TypeParams {
				if tp != nil && !tp.IsEffectRow {
					tpNames = append(tpNames, tp.Name)
				}
			}
			reqS.typeSubstNames = tpNames
			substInsts := make([]sir.Type, len(res.TypeInstantiations))
			for i, ti := range res.TypeInstantiations {
				substInsts[i] = s.substType(ti)
			}
			reqS.typeSubstVals = substInsts
			for i, cp := range td.CtorParams {
				if i < len(args) {
					reqS.bindLocal(cp.Name, args[i], reqS.substType(cp.Type), false, false)
				}
			}
		}
		savedEmit := reqS.ctx.emitVCs
		reqS.ctx.emitVCs = false
		for _, c := range ad.Requires {
			if c != nil && c.Kind == cst.ClauseRequires {
				re := reqS.lowerExpr(c.Expr)
				if re.IsValid() {
					reqS.ctx.emitVCs = savedEmit
					s.mergeSideEffects(reqS)
					s.emitVC(VCRequires, VCPolarityUnsat, e.Span,
						fmt.Sprintf("constructor precondition of actor `%s`", res.Name), c, re)
					reqS.ctx.emitVCs = false
				}
			}
		}
		reqS.ctx.emitVCs = savedEmit
		s.mergeSideEffects(reqS)
	}
	if len(args) == 0 {
		return SymExpr(en.Ctor, retType)
	}
	return CallExpr(en.Ctor, retType, args...)
}

func (s *lowerState) lowerClosureCall(e *cst.CallExpr, res *sir.CallResolution) Expr {
	calleeType := s.exprType(e.Callee)
	fnType, isFn := sir.Prune(calleeType).(*sir.FnType)

	hasMutArg := false
	for i, a := range e.Args {
		if a != nil && a.Mutable {
			hasMutArg = true
		}
		if isFn && fnType != nil && i < len(fnType.Params) && fnType.Params[i].Mutable {
			hasMutArg = true
		}
	}
	isEffectful := isFn && fnType != nil && fnType.Effects != nil && !fnType.Effects.IsEmpty()
	if s.inQuantBody && (hasMutArg || isEffectful) {
		s.ctx.hadError = true
		s.ctx.env.addDiag(s.ctx.file, e.Span, "SHR-VERIFY-QUANT-IMPURE",
			"mutating or effectful closure call is not permitted inside a quantifier body")
		return s.ctx.freshSym("quant_impure_err", s.exprType(e))
	}

	calleeExpr := s.lowerExpr(e.Callee)
	if s.returned {
		return Expr{}
	}
	args := make([]Expr, len(e.Args))
	for i, a := range e.Args {
		args[i] = s.lowerExpr(a.Value)
		if s.returned {
			return Expr{}
		}
	}
	retType := s.exprType(e)

	// Audit #4 P0-4: Pure, non-mutating closure / function-value calls ALWAYS lower to
	// per-FnType uninterpreted apply function `shr_fnapp_<id>(callee, args...)` so call
	// results properly depend on the callee and every argument (including quantifier bound vars)
	// and preserve congruence across quantifier and non-quantifier calls.
	if isFn && fnType != nil && !isEffectful && !hasMutArg && len(args) == len(fnType.Params) {
		fnEntry := s.ctx.env.reg.Register(fnType, s.ctx.env.lookupType)
		if fnEntry.Kind == TEFn {
			uf := s.ctx.env.reg.FnAppUFName(fnEntry)
			callArgs := make([]Expr, 0, 1+len(args))
			callArgs = append(callArgs, calleeExpr)
			callArgs = append(callArgs, args...)
			appExpr := CallExpr(uf, retType, callArgs...)
			if !s.inUnfold {
				s.trackTerm(appExpr, retType, true)
			}
			return appExpr
		}
	}

	if s.quantDepth > 0 {
		s.ctx.hadError = true
		s.ctx.env.addDiag(s.ctx.file, e.Span, "SHR-VERIFY-QUANT-CALL",
			"closure call inside quantifier body could not be lowered to a pure apply function")
		return s.ctx.freshSym("quant_call_err", retType)
	}

	retSym := s.ctx.freshSym("cl_ret", retType)
	s.trackTerm(retSym, retType, true)
	return retSym
}

func (s *lowerState) lowerEffectOpCall(e *cst.CallExpr, res *sir.CallResolution) Expr {
	if s.inQuantBody {
		s.ctx.hadError = true
		s.ctx.env.addDiag(s.ctx.file, e.Span, "SHR-VERIFY-QUANT-IMPURE",
			fmt.Sprintf("effect operation `%s` is not permitted inside a quantifier body", res.Name))
		return s.ctx.freshSym("quant_impure_err", s.exprType(e))
	}
	// Evaluate receiver (if Mode B / derived handle call) and arguments.
	if fe, ok := unwrapParens(e.Callee).(*cst.FieldExpr); ok {
		// Only evaluate fe.X if it's a local variable / expression, not the ambient effect type name.
		if id, isId := unwrapParens(fe.X).(*cst.IdentExpr); !isId || s.lookupLocalVarExists(id.Name) {
			s.lowerExpr(fe.X)
			if s.returned {
				return Expr{}
			}
		}
	}
	args, argPlaces := s.lowerCallArgsWithPlaces(res.Sig, e.Args, false)
	if s.returned {
		return Expr{}
	}
	return s.applyModularCallSpec(res.Module, res.Sig, res.TypeInstantiations, resolvedPlace{}, nil, e.Args, args, argPlaces, s.exprType(e), e.Span, false, nil)
}

func (s *lowerState) lookupLocalVarExists(name string) bool {
	lv, _ := s.lookupLocal(name)
	return lv != nil
}

func (s *lowerState) lowerInterfaceCall(e *cst.CallExpr, res *sir.CallResolution) Expr {
	var recv Expr
	var recvPlace resolvedPlace
	selfMut := res.Sig != nil && (res.Sig.SelfMutable || (res.Sig.HasSelf && len(res.Sig.Params) > 0 && res.Sig.Params[0] != nil && res.Sig.Params[0].IsSelf && res.Sig.Params[0].Mutable))
	if s.inQuantBody && callHasMutatingArgs(selfMut, res.Sig, e.Args) {
		s.ctx.hadError = true
		s.ctx.env.addDiag(s.ctx.file, e.Span, "SHR-VERIFY-QUANT-IMPURE",
			fmt.Sprintf("mutating interface call `%s` is not permitted inside a quantifier body", res.Name))
		return s.ctx.freshSym("quant_impure_err", s.exprType(e))
	}
	var recvType sir.Type
	if fe, ok := unwrapParens(e.Callee).(*cst.FieldExpr); ok {
		recvType = s.exprType(fe.X)
		if selfMut {
			recvPlace = s.resolvePlace(fe.X)
			if s.returned {
				return Expr{}
			}
			if !recvPlace.ok {
				recv = s.lowerExpr(fe.X)
				if s.returned {
					return Expr{}
				}
			}
		} else {
			recv = s.lowerExpr(fe.X)
			if s.returned {
				return Expr{}
			}
		}
	}
	args, argPlaces := s.lowerCallArgsWithPlaces(res.Sig, e.Args, false)
	if s.returned {
		return Expr{}
	}
	if selfMut && recvPlace.ok {
		recv = s.readPlace(recvPlace, recvType, true)
	}

	// P0-1 & Audit #4 P0-4: Inside contracts or quantifiers, uninstantiated abstract interface calls MUST fail closed!
	if (s.inContract || s.quantDepth > 0) && res.Impl == nil {
		s.ctx.hadError = true
		code := "SHR-VERIFY-CONTRACT-ABSTRACT-CALL"
		msg := fmt.Sprintf("uninstantiated abstract interface call `%s` is not permitted in contracts", res.Name)
		if !s.inContract {
			code = "SHR-VERIFY-QUANT-CALL"
			msg = fmt.Sprintf("uninstantiated abstract interface call `%s` is not permitted in quantifiers", res.Name)
		}
		s.ctx.env.addDiag(s.ctx.file, e.Span, code, msg)
		return s.ctx.freshSym("abs_iface_err", s.exprType(e))
	}

	// If concrete impl is known and we are inside a contract or quantifier, unfold pure impl method!
	if (s.inContract || s.quantDepth > 0) && res.Impl != nil {
		for _, m := range res.Impl.Methods {
			if m != nil && m.Name == res.Name {
				orderedRaw, orderedVals, orderedPlaces := alignCallArgsWithPlaces(m, e.Args, args, argPlaces)
				retVal, postSelf, postArgs, ok := s.unfoldPureHelper(res.Impl.Module, m, res.TypeInstantiations, &recv, orderedVals, e.Span)
				if ok {
					s.writeBackPureHelperMutations(m, res.TypeInstantiations, recvPlace, recvType, postSelf, orderedRaw, orderedPlaces, postArgs)
				}
				return retVal
			}
		}
	}

	// Modular call using interface operation spec.
	return s.applyModularCallSpec(res.Module, res.Sig, res.TypeInstantiations, recvPlace, &recv, e.Args, args, argPlaces, s.exprType(e), e.Span, false, nil)
}

func (s *lowerState) lowerFnOrMethodCall(e *cst.CallExpr, res *sir.CallResolution) Expr {
	var recv Expr
	var recvPlace resolvedPlace
	var recvType sir.Type
	var hasRecv bool
	var actorTD *sir.TypeDeclInfo

	selfMut := res.Sig != nil && (res.Sig.SelfMutable || (res.Sig.HasSelf && len(res.Sig.Params) > 0 && res.Sig.Params[0] != nil && res.Sig.Params[0].IsSelf && res.Sig.Params[0].Mutable))
	if s.inQuantBody && callHasMutatingArgs(selfMut, res.Sig, e.Args) {
		s.ctx.hadError = true
		s.ctx.env.addDiag(s.ctx.file, e.Span, "SHR-VERIFY-QUANT-IMPURE",
			fmt.Sprintf("mutating call `%s` is not permitted inside a quantifier body", res.Name))
		return s.ctx.freshSym("quant_impure_err", s.exprType(e))
	}

	if res.Kind == sir.CallMethod {
		if fe, ok := unwrapParens(e.Callee).(*cst.FieldExpr); ok {
			recvType = s.exprType(fe.X)
			hasRecv = true
			if nt, ok := sir.Prune(recvType).(*sir.NamedType); ok {
				td := s.ctx.env.lookupType(nt.Module, nt.Name)
				if td != nil && td.Kind == sir.SymActor {
					actorTD = td
				}
			}
			if selfMut {
				recvPlace = s.resolvePlace(fe.X)
				if s.returned {
					return Expr{}
				}
				if !recvPlace.ok {
					recv = s.lowerExpr(fe.X)
					if s.returned {
						return Expr{}
					}
				}
			} else {
				recv = s.lowerExpr(fe.X)
				if s.returned {
					return Expr{}
				}
			}
		}
	}

	assocHasSelf := !hasRecv && res.Sig != nil && res.Sig.HasSelf
	args, argPlaces := s.lowerCallArgsWithPlaces(res.Sig, e.Args, assocHasSelf)
	if s.returned {
		return Expr{}
	}
	if hasRecv && selfMut && recvPlace.ok {
		recv = s.readPlace(recvPlace, recvType, true)
	}

	var selfPtr *Expr
	callRawArgs := e.Args
	callArgVals := args
	callArgPlaces := argPlaces
	if hasRecv {
		selfPtr = &recv
	} else if assocHasSelf && len(callArgVals) > 0 {
		selfPtr = &callArgVals[0]
		if len(callArgPlaces) > 0 {
			recvPlace = callArgPlaces[0]
		}
		if len(callRawArgs) > 0 && callRawArgs[0] != nil {
			recvType = s.exprType(callRawArgs[0].Value)
		}
		callRawArgs = callRawArgs[1:]
		callArgVals = callArgVals[1:]
		callArgPlaces = callArgPlaces[1:]
	}

	// P0-1, Audit #2 P0-C, & Audit #4 P0-4: Inside contracts OR quantifiers, ALWAYS unfold pure
	// helpers by exact body definition AND write back `mut self` and `mut` argument updates!
	if (s.inContract || s.quantDepth > 0) && res.Sig != nil {
		orderedRaw, orderedVals, orderedPlaces := alignCallArgsWithPlaces(res.Sig, callRawArgs, callArgVals, callArgPlaces)
		retVal, postSelf, postArgs, ok := s.unfoldPureHelper(res.Module, res.Sig, res.TypeInstantiations, selfPtr, orderedVals, e.Span)
		if ok {
			s.writeBackPureHelperMutations(res.Sig, res.TypeInstantiations, recvPlace, recvType, postSelf, orderedRaw, orderedPlaces, postArgs)
		}
		return retVal
	}

	return s.applyModularCallSpec(res.Module, res.Sig, res.TypeInstantiations, recvPlace, selfPtr, callRawArgs, callArgVals, callArgPlaces, s.exprType(e), e.Span, actorTD != nil && res.Sig != nil && res.Sig.IsExclusive, actorTD)
}

func callHasMutatingArgs(selfMut bool, sig *sir.FnSig, rawArgs []*cst.CallArg) bool {
	if selfMut {
		return true
	}
	for _, a := range rawArgs {
		if a != nil && a.Mutable {
			return true
		}
	}
	if sig != nil {
		for _, p := range sig.Params {
			if p != nil && !p.IsSelf && p.Mutable {
				return true
			}
		}
	}
	return false
}

func alignCallArgsWithPlaces(sig *sir.FnSig, rawArgs []*cst.CallArg, argVals []Expr, argPlaces []resolvedPlace) ([]*cst.CallArg, []Expr, []resolvedPlace) {
	if sig == nil {
		return rawArgs, argVals, argPlaces
	}
	var nonSelf []*sir.ParamInfo
	for _, p := range sig.Params {
		if p != nil && !p.IsSelf {
			nonSelf = append(nonSelf, p)
		}
	}
	if len(nonSelf) == 0 {
		return rawArgs, argVals, argPlaces
	}
	hasLabel := false
	for _, a := range rawArgs {
		if a != nil && a.Label != "" {
			hasLabel = true
			break
		}
	}
	if !hasLabel {
		return rawArgs, argVals, argPlaces
	}
	outRaw := make([]*cst.CallArg, len(nonSelf))
	outVals := make([]Expr, len(nonSelf))
	outPlaces := make([]resolvedPlace, len(nonSelf))
	for i, a := range rawArgs {
		if a == nil {
			continue
		}
		if a.Label != "" {
			for pi, p := range nonSelf {
				if p.Name == a.Label {
					outRaw[pi] = a
					if i < len(argVals) {
						outVals[pi] = argVals[i]
					}
					if i < len(argPlaces) {
						outPlaces[pi] = argPlaces[i]
					}
					break
				}
			}
		} else if i < len(nonSelf) {
			outRaw[i] = a
			if i < len(argVals) {
				outVals[i] = argVals[i]
			}
			if i < len(argPlaces) {
				outPlaces[i] = argPlaces[i]
			}
		}
	}
	return outRaw, outVals, outPlaces
}

func (s *lowerState) writeBackPureHelperMutations(
	sig *sir.FnSig,
	typeInsts []sir.Type,
	recvPlace resolvedPlace,
	recvType sir.Type,
	postSelf Expr,
	orderedRawArgs []*cst.CallArg,
	orderedPlaces []resolvedPlace,
	postArgs []Expr,
) {
	if sig == nil {
		return
	}
	selfMut := sig.SelfMutable || (sig.HasSelf && len(sig.Params) > 0 && sig.Params[0] != nil && sig.Params[0].IsSelf && sig.Params[0].Mutable)
	if selfMut && recvPlace.ok && postSelf.IsValid() {
		if recvType == nil || sir.IsErrorType(recvType) {
			recvType = postSelf.Type
		}
		s.writePlace(recvPlace, postSelf, recvType, false, false, true)
	}
	argIdx := 0
	for _, p := range sig.Params {
		if p == nil || p.IsSelf {
			continue
		}
		if p.Mutable && argIdx < len(orderedRawArgs) && argIdx < len(postArgs) && orderedRawArgs[argIdx] != nil && postArgs[argIdx].IsValid() {
			pt := s.substCalleeType(p.Type, sig.TypeParams, typeInsts)
			var pl resolvedPlace
			if argIdx < len(orderedPlaces) {
				pl = orderedPlaces[argIdx]
			}
			s.writePlace(pl, postArgs[argIdx], pt, false, false, true)
		}
		argIdx++
	}
}

// applyModularCallSpec checks callee `requires` (VC-REQUIRES), havocs `mut` args / `mut self`
// and caller-side actor `(s_pre, s_post)` snapshots (M5 + Rev 1), and assumes callee `ensures`.
func (s *lowerState) applyModularCallSpec(
	calleeMod string,
	sig *sir.FnSig,
	typeInsts []sir.Type,
	recvPlace resolvedPlace,
	selfVal *Expr,
	rawArgs []*cst.CallArg,
	argVals []Expr,
	argPlaces []resolvedPlace,
	retType sir.Type,
	callSpan cst.Span,
	isActorExclusiveCall bool,
	actorTD *sir.TypeDeclInfo,
) Expr {
	if s.quantDepth > 0 {
		s.ctx.hadError = true
		s.ctx.env.addDiag(s.ctx.file, callSpan, "SHR-VERIFY-QUANT-CALL",
			fmt.Sprintf("non-unfoldable call `%s` is not permitted inside a quantifier body", sigNameOr(sig)))
		return s.ctx.freshSym("quant_call_err", retType)
	}
	retSym := s.ctx.freshSym("call_"+SanitizeIdent(sigNameOr(sig)), retType)
	s.trackTerm(retSym, retType, true)

	if sig == nil {
		return retSym
	}

	rawArgs, argVals, argPlaces = alignCallArgsWithPlaces(sig, rawArgs, argVals, argPlaces)

	var tpNames []string
	for _, tp := range sig.TypeParams {
		if tp != nil && !tp.IsEffectRow {
			tpNames = append(tpNames, tp.Name)
		}
	}

	// Build contract evaluation sub-state in callee's module (strictly isolated from caller locals!).
	specS := s.fork()
	specS.curMod = s.ctx.env.prog.CanonicalModule(calleeMod)
	specS.locals = nil
	specS.oldLocals = nil
	specS.ctorParams = nil
	specS.ctorParamCount = 0
	specS.paramCount = 0
	specS.currentRetType = retType
	specS.selfVal = Expr{}
	specS.selfType = nil
	specS.oldSelfVal = Expr{}
	specS.actorState = nil
	specS.oldActorState = nil
	specS.resultVal = Expr{}
	specS.hasResult = false
	specS.returned = false
	specS.inContract = true
	specS.inOld = false
	specS.inEnsures = false
	specS.inUnfold = false
	specS.unfoldReturns = nil
	specS.typeSubstNames = tpNames
	substInsts := make([]sir.Type, len(typeInsts))
	for i, ti := range typeInsts {
		substInsts[i] = s.substType(ti)
	}
	specS.typeSubstVals = substInsts

	// Bind actor immutable ctor params if calling a method on an actor handle!
	if actorTD != nil && selfVal != nil {
		actorEn := s.ctx.env.reg.Register(selfVal.Type, s.ctx.env.lookupType)
		for _, f := range actorEn.Fields {
			specS.ctorParams = append(specS.ctorParams, localVar{
				name: f.Name, expr: CallExpr(f.Selector, f.Type, *selfVal), typ: f.Type,
			})
		}
	}

	// Bind pre-call self and parameters.
	argIdx := 0
	for _, p := range sig.Params {
		pt := specS.substType(p.Type)
		if p.IsSelf {
			if selfVal != nil {
				specS.selfVal = *selfVal
				specS.selfType = pt
				specS.oldSelfVal = *selfVal
				specS.bindLocal("self", *selfVal, pt, p.Mutable, false)
			}
			continue
		}
		if argIdx < len(argVals) {
			specS.bindLocal(p.Name, argVals[argIdx], pt, p.Mutable, false)
			argIdx++
		}
	}
	specS.paramCount = len(specS.locals)
	specS.oldLocals = append([]localVar(nil), specS.locals...)

	// 1. Check callee `requires` clauses -> VC-REQUIRES!
	if sig.Decl != nil {
		for _, c := range sig.Decl.Contracts {
			if c != nil && c.Kind == cst.ClauseRequires {
				savedEmit := specS.ctx.emitVCs
				specS.ctx.emitVCs = false
				reqExpr := specS.lowerExpr(c.Expr)
				specS.ctx.emitVCs = savedEmit
				if reqExpr.IsValid() {
					s.emitVC(VCRequires, VCPolarityUnsat, callSpan,
						fmt.Sprintf("precondition of `%s`", sig.Name), c, reqExpr)
				}
			}
		}
	}

	// 2. Havoc `mut self` and `mut` arguments to fresh post-call symbols with ParamInv (M5!).
	// Audit #3 class-wide single-eval: write back through ALREADY-RESOLVED places (NEVER re-lowering AST!).
	if sig.HasSelf && sig.SelfMutable && recvPlace.ok && selfVal != nil {
		postSelf := s.ctx.freshSym("post_self", selfVal.Type)
		s.trackTerm(postSelf, selfVal.Type, true)
		s.writePlace(recvPlace, postSelf, selfVal.Type, true, false, true)
		specS.selfVal = postSelf
		specS.updateLocal("self", postSelf, true)
	}
	argIdx = 0
	for _, p := range sig.Params {
		if p.IsSelf {
			continue
		}
		if argIdx < len(rawArgs) {
			if p.Mutable && rawArgs[argIdx] != nil {
				pt := specS.substType(p.Type)
				postArg := s.ctx.freshSym("post_"+SanitizeIdent(p.Name), pt)
				s.trackTerm(postArg, pt, true)
				var pl resolvedPlace
				if argIdx < len(argPlaces) {
					pl = argPlaces[argIdx]
				}
				s.writePlace(pl, postArg, pt, true, false, true)
				specS.updateLocal(p.Name, postArg, true)
			}
			argIdx++
		}
	}

	// 3. Caller-side `@exclusive` actor fresh `(s_pre, s_post)` snapshots (M5 + Spec §6.3 + Audit #3 P0-1)!
	// Evaluate BOTH pre-state and post-state actor invariants in a clean isolated lowerState
	// containing ONLY `self` (actor handle), actor `ctorParams`, and `actorState` —
	// ZERO method parameters and ZERO caller locals!
	if isActorExclusiveCall && actorTD != nil && selfVal != nil {
		ad := s.ctx.env.lookupActorAST(actorTD.Module, actorTD.Name)
		if ad != nil {
			var actorTPNames []string
			var actorTPVals []sir.Type
			for _, tp := range actorTD.TypeParams {
				if tp != nil && !tp.IsEffectRow {
					actorTPNames = append(actorTPNames, tp.Name)
				}
			}
			if nt, ok := sir.Prune(selfVal.Type).(*sir.NamedType); ok {
				actorTPVals = make([]sir.Type, len(nt.Args))
				for i, a := range nt.Args {
					actorTPVals[i] = s.substType(a)
				}
			}
			actorEn := s.ctx.env.reg.Register(selfVal.Type, s.ctx.env.lookupType)
			var actorCtorLocals []localVar
			for _, f := range actorEn.Fields {
				actorCtorLocals = append(actorCtorLocals, localVar{
					name: f.Name, expr: CallExpr(f.Selector, f.Type, *selfVal), typ: f.Type,
				})
			}

			makeActorInvState := func(states []actorStateVar) *lowerState {
				invS := s.fork()
				invS.curMod = s.ctx.env.prog.CanonicalModule(actorTD.Module)
				invS.locals = nil
				invS.oldLocals = nil
				invS.ctorParams = append([]localVar(nil), actorCtorLocals...)
				invS.ctorParamCount = 0
				invS.paramCount = 0
				invS.currentRetType = nil
				invS.selfVal = *selfVal
				invS.selfType = selfVal.Type
				invS.oldSelfVal = *selfVal
				invS.actorState = append([]actorStateVar(nil), states...)
				invS.oldActorState = nil
				invS.resultVal = Expr{}
				invS.hasResult = false
				invS.returned = false
				invS.inContract = true
				invS.inOld = false
				invS.inEnsures = false
				invS.inUnfold = false
				invS.unfoldReturns = nil
				invS.typeSubstNames = actorTPNames
				invS.typeSubstVals = actorTPVals
				invS.bindLocal("self", *selfVal, selfVal.Type, false, false)
				invS.ctorParamCount = len(invS.locals)
				invS.paramCount = len(invS.locals)
				return invS
			}

			for _, sf := range actorTD.States {
				sft := s.substType(substTypeParamsByNames(sf.Type, actorTPNames, actorTPVals))
				sPre := s.ctx.freshSym("act_pre_"+SanitizeIdent(sf.Name), sft)
				sPost := s.ctx.freshSym("act_post_"+SanitizeIdent(sf.Name), sft)
				s.trackTerm(sPre, sft, true)  // M5: ParamInv on actor s_pre!
				s.trackTerm(sPost, sft, true) // ParamInv on s_post
				specS.oldActorState = append(specS.oldActorState, actorStateVar{name: sf.Name, expr: sPre, typ: sft})
				specS.actorState = append(specS.actorState, actorStateVar{name: sf.Name, expr: sPost, typ: sft})
			}
			// Assume ActorInv(ctor(a), s_pre) and ActorInv(ctor(a), s_post) in clean actor scope!
			savedEmit := s.ctx.emitVCs
			s.ctx.emitVCs = false
			for _, inv := range ad.Invariants {
				if inv == nil {
					continue
				}
				preInvS := makeActorInvState(specS.oldActorState)
				if preInv := preInvS.lowerExpr(inv.Expr); preInv.IsValid() {
					s.addHyp(preInv)
				}
				s.mergeSideEffects(preInvS)

				postInvS := makeActorInvState(specS.actorState)
				if postInv := postInvS.lowerExpr(inv.Expr); postInv.IsValid() {
					s.addHyp(postInv)
				}
				s.mergeSideEffects(postInvS)
			}
			s.ctx.emitVCs = savedEmit
		}
	}

	// 4. Assume callee `ensures` clauses on post-state + retSym!
	if sig.Decl != nil {
		specS.resultVal = retSym
		specS.hasResult = true
		specS.inEnsures = true
		savedEmit := specS.ctx.emitVCs
		specS.ctx.emitVCs = false
		for _, c := range sig.Decl.Contracts {
			if c != nil && c.Kind == cst.ClauseEnsures {
				ensExpr := specS.lowerExpr(c.Expr)
				if ensExpr.IsValid() {
					s.addHyp(ensExpr)
				}
			}
		}
		specS.ctx.emitVCs = savedEmit
		s.mergeSideEffects(specS)
	}

	return retSym
}

func sigNameOr(sig *sir.FnSig) string {
	if sig == nil {
		return "fn"
	}
	return sig.Name
}

// -----------------------------------------------------------------------------
// Try (`?`), If, Match, and Quantifier Lowering
// -----------------------------------------------------------------------------

func (s *lowerState) lowerTryExpr(e *cst.TryExpr) Expr {
	if s.inQuantBody {
		s.ctx.hadError = true
		s.ctx.env.addDiag(s.ctx.file, e.Span, "SHR-VERIFY-QUANT-IMPURE",
			"`?` is not permitted inside a quantifier body")
		return s.ctx.freshSym("quant_impure_err", s.exprType(e))
	}
	inner := s.lowerExpr(e.X)
	if s.returned {
		return Expr{}
	}
	xt := s.exprType(e.X)
	en := s.ctx.env.reg.Register(xt, s.ctx.env.lookupType)
	innerIsParam := isTrackedAsParam(inner, s.tracked)

	retType := s.currentRetType
	if retType == nil {
		retType = s.ctx.fnReturnType
	}

	switch en.Kind {
	case TEResult:
		// Early-return Err branch: check function `ensures` / actor `invariant` on Err exit!
		errCond := CallExpr("(_ is "+en.ErrCtor+")", sir.TypeBool, inner)
		errVal := CallExpr(en.ErrSel, en.Val.Type, inner)
		errBranch := s.fork()
		errBranch.addPathCond(errCond)
		fnRetEn := s.ctx.env.reg.Register(retType, s.ctx.env.lookupType)
		var retErr Expr
		if fnRetEn.Kind == TEResult {
			retErr = CallExpr(fnRetEn.ErrCtor, retType, errVal)
		} else {
			retErr = inner
		}
		errBranch.handleReturn(retErr, e.Span)

		// Continuation path: Ok(v).
		okCond := CallExpr("(_ is "+en.OkCtor+")", sir.TypeBool, inner)
		s.addPathCond(okCond)
		okVal := CallExpr(en.OkSel, en.Key.Type, inner)
		if !s.inUnfold {
			s.trackTerm(okVal, en.Key.Type, innerIsParam)
		}
		return okVal

	case TEOption:
		noneCond := CallExpr("(_ is "+en.NoneCtor+")", sir.TypeBool, inner)
		noneBranch := s.fork()
		noneBranch.addPathCond(noneCond)
		fnRetEn := s.ctx.env.reg.Register(retType, s.ctx.env.lookupType)
		var retNone Expr
		if fnRetEn.Kind == TEOption {
			retNone = SymExpr(fnRetEn.NoneCtor, retType)
		} else {
			retNone = inner
		}
		noneBranch.handleReturn(retNone, e.Span)

		someCond := CallExpr("(_ is "+en.SomeCtor+")", sir.TypeBool, inner)
		s.addPathCond(someCond)
		someVal := CallExpr(en.SomeSel, en.Elem.Type, inner)
		if !s.inUnfold {
			s.trackTerm(someVal, en.Elem.Type, innerIsParam)
		}
		return someVal

	default:
		return inner
	}
}

func (s *lowerState) lowerIfExpr(e *cst.IfExpr) Expr {
	cond := s.lowerExpr(e.Cond)
	if s.returned {
		return Expr{}
	}
	preIfLocalLen := len(s.locals)
	baseMap, baseSet, baseSame, baseUtf8, baseByteReads := len(s.mapOps), len(s.setOps), len(s.sameOps), len(s.utf8Terms), len(s.byteReads)

	thenS := s.fork()
	thenS.addPathCond(cond)
	thenHypStart := len(thenS.hyps)
	thenLetStart := len(thenS.unfoldLets)
	thenVal := thenS.lowerBlock(e.Then)
	if len(thenS.locals) > preIfLocalLen {
		thenS.locals = thenS.locals[:preIfLocalLen]
	}

	elseS := s.fork()
	elseS.addPathCond(Not(cond))
	elseHypStart := len(elseS.hyps)
	elseLetStart := len(elseS.unfoldLets)
	var elseVal Expr
	if e.Else != nil {
		elseVal = elseS.lowerExpr(e.Else)
	} else {
		elseVal = SymExpr("mk_unit", sir.TypeUnit)
	}
	if len(elseS.locals) > preIfLocalLen {
		elseS.locals = elseS.locals[:preIfLocalLen]
	}

	if thenS.returned && elseS.returned {
		if s.inUnfold {
			s.mergeSideEffectsFrom(thenS, baseMap, baseSet, baseSame, baseUtf8, baseByteReads, cond)
			s.mergeSideEffectsFrom(elseS, baseMap, baseSet, baseSame, baseUtf8, baseByteReads, Not(cond))
		}
		s.returned = true
		return SymExpr("mk_unit", s.exprType(e))
	}
	if thenS.returned {
		if s.inUnfold {
			elseS.mergeSideEffectsFrom(thenS, baseMap, baseSet, baseSame, baseUtf8, baseByteReads, cond)
		}
		*s = *elseS
		return elseVal
	}
	if elseS.returned {
		if s.inUnfold {
			thenS.mergeSideEffectsFrom(elseS, baseMap, baseSet, baseSame, baseUtf8, baseByteReads, Not(cond))
		}
		*s = *thenS
		return thenVal
	}

	// Both branches reachable: merge mutated locals and actor state via ite(cond, then, else).
	if s.inUnfold {
		thenVal = wrapUnfoldLets(thenS.unfoldLets[thenLetStart:], thenVal)
		elseVal = wrapUnfoldLets(elseS.unfoldLets[elseLetStart:], elseVal)
	}
	s.mergeBranches(cond, thenS, elseS, thenHypStart, elseHypStart, thenLetStart, elseLetStart)
	resType := s.exprType(e)
	if resType == nil || sir.Prune(resType).Equal(sir.TypeUnit) {
		return SymExpr("mk_unit", sir.TypeUnit)
	}
	return Fold(Ite(cond, thenVal, elseVal))
}

func (s *lowerState) mergeBranches(cond Expr, thenS, elseS *lowerState, thenHypStart, elseHypStart, thenLetStart, elseLetStart int) {
	baseMap, baseSet, baseSame, baseUtf8, baseByteReads := len(s.mapOps), len(s.setOps), len(s.sameOps), len(s.utf8Terms), len(s.byteReads)
	if !s.inUnfold {
		// Preserve path-guarded assignments/let-bindings/postconditions from both branches.
		for i := thenHypStart; i < len(thenS.hyps); i++ {
			s.addHyp(Implies(cond, thenS.hyps[i]))
		}
		for i := elseHypStart; i < len(elseS.hyps); i++ {
			s.addHyp(Implies(Not(cond), elseS.hyps[i]))
		}
	}
	// Merge locals that existed prior to the branch.
	for i := range s.locals {
		if i < len(thenS.locals) && i < len(elseS.locals) {
			tE := thenS.locals[i].expr
			eE := elseS.locals[i].expr
			if s.inUnfold {
				tE = wrapUnfoldLets(thenS.unfoldLets[thenLetStart:], tE)
				eE = wrapUnfoldLets(elseS.unfoldLets[elseLetStart:], eE)
			}
			if tE.SMT() != eE.SMT() {
				var sym Expr
				if s.inUnfold {
					sym = s.bindUnfoldLet("m_"+SanitizeIdent(s.locals[i].name), Ite(cond, tE, eE), s.locals[i].typ)
				} else {
					sym = s.ctx.freshSym("m_"+SanitizeIdent(s.locals[i].name), s.locals[i].typ)
					s.addHyp(Eq(sym, Ite(cond, tE, eE)))
				}
				s.locals[i].expr = sym
				s.locals[i].isParam = thenS.locals[i].isParam && elseS.locals[i].isParam
				s.clearSpine(sym.StrVal)
			} else {
				s.locals[i].expr = tE
			}
			// P0-1: keep s.selfVal synced with merged "self" local!
			if s.locals[i].name == "self" {
				s.selfVal = s.locals[i].expr
			}
		}
	}
	// Merge actor state fields.
	for i := range s.actorState {
		if i < len(thenS.actorState) && i < len(elseS.actorState) {
			tE := thenS.actorState[i].expr
			eE := elseS.actorState[i].expr
			if tE.SMT() != eE.SMT() {
				sym := s.ctx.freshSym("mst_"+SanitizeIdent(s.actorState[i].name), s.actorState[i].typ)
				s.addHyp(Eq(sym, Ite(cond, tE, eE)))
				s.actorState[i].expr = sym
			} else {
				s.actorState[i].expr = tE
			}
		}
	}
	s.mergeSideEffectsFrom(thenS, baseMap, baseSet, baseSame, baseUtf8, baseByteReads, cond)
	s.mergeSideEffectsFrom(elseS, baseMap, baseSet, baseSame, baseUtf8, baseByteReads, Not(cond))
}

func (s *lowerState) lowerMatchExpr(e *cst.MatchExpr) Expr {
	scrut := s.lowerExpr(e.Scrutinee)
	if s.returned {
		return Expr{}
	}
	preMatchLocalLen := len(s.locals)
	baseMap, baseSet, baseSame, baseUtf8, baseByteReads := len(s.mapOps), len(s.setOps), len(s.sameOps), len(s.utf8Terms), len(s.byteReads)
	scrutType := s.exprType(e.Scrutinee)
	scrutIsParam := isTrackedAsParam(scrut, s.tracked)
	resType := s.exprType(e)

	type armOutcome struct {
		cond     Expr
		state    *lowerState
		val      Expr
		hypStart int
		letStart int
	}
	var reachable []armOutcome
	var returnedArms []armOutcome
	var priorNegs []Expr

	for _, arm := range e.Arms {
		if arm == nil {
			continue
		}
		var patDisj []Expr
		var armBindings []localVar
		for pi, pat := range arm.Patterns {
			pCond, pBinds := s.matchPattern(pat, scrut, scrutType, scrutIsParam)
			patDisj = append(patDisj, pCond)
			if pi == 0 {
				armBindings = pBinds
			}
		}
		thisMatch := Or(patDisj...)
		armCond := And(append(append([]Expr(nil), priorNegs...), thisMatch)...)
		priorNegs = append(priorNegs, Not(thisMatch))

		armS := s.fork()
		armS.addPathCond(armCond)
		armHypStart := len(armS.hyps)
		armLetStart := len(armS.unfoldLets)
		for _, b := range armBindings {
			armS.bindLocal(b.name, b.expr, b.typ, false, b.isParam)
			if !s.inUnfold {
				armS.trackTerm(b.expr, b.typ, b.isParam)
			}
		}
		val := armS.lowerExpr(arm.Body)
		// Audit #2 P0-B: Always truncate arm pattern bindings back to preMatchLocalLen!
		if len(armS.locals) > preMatchLocalLen {
			armS.locals = armS.locals[:preMatchLocalLen]
		}
		if !armS.returned {
			reachable = append(reachable, armOutcome{cond: armCond, state: armS, val: val, hypStart: armHypStart, letStart: armLetStart})
		} else if s.inUnfold {
			returnedArms = append(returnedArms, armOutcome{cond: armCond, state: armS})
		}
	}

	if len(reachable) == 0 {
		for _, r := range returnedArms {
			s.mergeSideEffectsFrom(r.state, baseMap, baseSet, baseSame, baseUtf8, baseByteReads, r.cond)
		}
		s.returned = true
		return SymExpr("mk_unit", resType)
	}
	if len(reachable) == 1 {
		for _, r := range returnedArms {
			reachable[0].state.mergeSideEffectsFrom(r.state, baseMap, baseSet, baseSame, baseUtf8, baseByteReads, r.cond)
		}
		*s = *reachable[0].state
		return reachable[0].val
	}

	// Merge >= 2 reachable arms via nested ite.
	if !s.inUnfold {
		for _, r := range reachable {
			for i := r.hypStart; i < len(r.state.hyps); i++ {
				s.addHyp(Implies(r.cond, r.state.hyps[i]))
			}
		}
	}
	for i := range s.locals {
		armExpr := func(r armOutcome) Expr {
			ex := r.state.locals[i].expr
			if s.inUnfold {
				return wrapUnfoldLets(r.state.unfoldLets[r.letStart:], ex)
			}
			return ex
		}
		allSame := true
		first := armExpr(reachable[0])
		firstSMT := first.SMT()
		for k := 1; k < len(reachable); k++ {
			if armExpr(reachable[k]).SMT() != firstSMT {
				allSame = false
				break
			}
		}
		if allSame {
			s.locals[i].expr = first
		} else {
			merged := armExpr(reachable[len(reachable)-1])
			for k := len(reachable) - 2; k >= 0; k-- {
				merged = Ite(reachable[k].cond, armExpr(reachable[k]), merged)
			}
			var sym Expr
			if s.inUnfold {
				sym = s.bindUnfoldLet("mm_"+SanitizeIdent(s.locals[i].name), merged, s.locals[i].typ)
			} else {
				sym = s.ctx.freshSym("mm_"+SanitizeIdent(s.locals[i].name), s.locals[i].typ)
				s.addHyp(Eq(sym, merged))
			}
			s.locals[i].expr = sym
		}
		// P0-1: keep s.selfVal synced with merged "self" local!
		if s.locals[i].name == "self" {
			s.selfVal = s.locals[i].expr
		}
	}
	for i := range s.actorState {
		allSame := true
		first := reachable[0].state.actorState[i].expr
		firstSMT := first.SMT()
		for k := 1; k < len(reachable); k++ {
			if reachable[k].state.actorState[i].expr.SMT() != firstSMT {
				allSame = false
				break
			}
		}
		if allSame {
			s.actorState[i].expr = first
			continue
		}
		merged := reachable[len(reachable)-1].state.actorState[i].expr
		for k := len(reachable) - 2; k >= 0; k-- {
			merged = Ite(reachable[k].cond, reachable[k].state.actorState[i].expr, merged)
		}
		sym := s.ctx.freshSym("mmst_"+SanitizeIdent(s.actorState[i].name), s.actorState[i].typ)
		s.addHyp(Eq(sym, merged))
		s.actorState[i].expr = sym
	}
	for _, r := range reachable {
		s.mergeSideEffectsFrom(r.state, baseMap, baseSet, baseSame, baseUtf8, baseByteReads, r.cond)
	}
	for _, r := range returnedArms {
		s.mergeSideEffectsFrom(r.state, baseMap, baseSet, baseSame, baseUtf8, baseByteReads, r.cond)
	}

	armVal := func(r armOutcome) Expr {
		if s.inUnfold {
			return wrapUnfoldLets(r.state.unfoldLets[r.letStart:], r.val)
		}
		return r.val
	}
	res := armVal(reachable[len(reachable)-1])
	for k := len(reachable) - 2; k >= 0; k-- {
		res = Ite(reachable[k].cond, armVal(reachable[k]), res)
	}
	return Fold(res)
}

func (s *lowerState) matchPattern(pat cst.Pattern, scrut Expr, scrutType sir.Type, scrutIsParam bool) (Expr, []localVar) {
	switch p := pat.(type) {
	case *cst.WildcardPattern:
		return BoolExpr(true), nil
	case *cst.IdentPattern:
		return BoolExpr(true), []localVar{{name: p.Name, expr: scrut, typ: scrutType, isParam: scrutIsParam, inEnsures: s.inEnsures}}
	case *cst.LiteralPattern:
		if il, ok := p.Literal.(*cst.IntLit); ok && il != nil {
			if n, pok := cst.ParseIntLitValue(il.Raw, p.Negated); pok {
				lit := BigIntExpr(n)
				lit.Type = scrutType
				return s.ctx.env.reg.EmitEquality(scrutType, s.ctx.env.lookupType, scrut, lit), nil
			}
		}
		lit := s.lowerExpr(p.Literal)
		if p.Negated {
			if pt, ok := sir.Prune(scrutType).(*sir.PrimType); ok && pt.Kind == sir.PrimFloat64 {
				lit = CallExpr("fp.neg", sir.TypeFloat64, lit)
			} else {
				lit = Fold(Neg(lit))
			}
		}
		return s.ctx.env.reg.EmitEquality(scrutType, s.ctx.env.lookupType, scrut, lit), nil
	case *cst.VariantPattern:
		varName := ""
		if len(p.Path) > 0 {
			varName = p.Path[len(p.Path)-1]
		}
		en := s.ctx.env.reg.Register(scrutType, s.ctx.env.lookupType)
		switch en.Kind {
		case TEOption:
			if varName == "None" {
				return CallExpr("(_ is "+en.NoneCtor+")", sir.TypeBool, scrut), nil
			}
			if varName == "Some" {
				cond := CallExpr("(_ is "+en.SomeCtor+")", sir.TypeBool, scrut)
				var binds []localVar
				if len(p.Args) == 1 {
					subCond, subBinds := s.matchPattern(p.Args[0], CallExpr(en.SomeSel, en.Elem.Type, scrut), en.Elem.Type, scrutIsParam)
					cond = And(cond, subCond)
					binds = append(binds, subBinds...)
				}
				return cond, binds
			}
		case TEResult:
			if varName == "Ok" {
				cond := CallExpr("(_ is "+en.OkCtor+")", sir.TypeBool, scrut)
				var binds []localVar
				if len(p.Args) == 1 {
					subCond, subBinds := s.matchPattern(p.Args[0], CallExpr(en.OkSel, en.Key.Type, scrut), en.Key.Type, scrutIsParam)
					cond = And(cond, subCond)
					binds = append(binds, subBinds...)
				}
				return cond, binds
			}
			if varName == "Err" {
				cond := CallExpr("(_ is "+en.ErrCtor+")", sir.TypeBool, scrut)
				var binds []localVar
				if len(p.Args) == 1 {
					subCond, subBinds := s.matchPattern(p.Args[0], CallExpr(en.ErrSel, en.Val.Type, scrut), en.Val.Type, scrutIsParam)
					cond = And(cond, subCond)
					binds = append(binds, subBinds...)
				}
				return cond, binds
			}
		case TEEnum:
			for _, vr := range en.Variants {
				if vr.Name == varName {
					cond := CallExpr("(_ is "+vr.Ctor+")", sir.TypeBool, scrut)
					var binds []localVar
					for i, argPat := range p.Args {
						if i < len(vr.Selectors) {
							subCond, subBinds := s.matchPattern(argPat, CallExpr(vr.Selectors[i], vr.Types[i], scrut), vr.Types[i], scrutIsParam)
							cond = And(cond, subCond)
							binds = append(binds, subBinds...)
						}
					}
					return cond, binds
				}
			}
		}
	}
	return BoolExpr(true), nil
}

// P1-4: Reject domainless quantifiers (`SHR-VERIFY-UNBOUNDED-QUANTIFIER`)!
// Bounded quantifiers emit AoRTE for domain & body (under bound) and produce structured
// RangeForallExpr / CollForallExpr / RangeExistsExpr / CollExistsExpr for M5 Skolemization.
func (s *lowerState) lowerQuantifierExpr(e *cst.QuantifierExpr) Expr {
	if e.Domain == nil {
		s.ctx.hadError = true
		s.ctx.env.addDiag(s.ctx.file, e.Span, "SHR-VERIFY-UNBOUNDED-QUANTIFIER",
			fmt.Sprintf("domainless quantifier `%s %s` is rejected; use a bounded domain (`in lo..<hi` or `in coll`)", e.Kind, e.Var))
		return BoolExpr(false)
	}

	domType := s.exprType(e.Domain)
	qVarSym := "__q_" + SanitizeIdent(e.Var) + "_" + strconv.Itoa(s.ctx.nextSym)
	s.ctx.nextSym++

	// Audit #3 P1 + Audit #4 P0-2/P0-3/P0-4: Isolate quantifier AoRTE-checking state (copied
	// ctx decls/witnessSyms, nil unfoldReturns) and mark inQuantBody + quantDepth so calls
	// unfold/apply properly and impure constructs fail closed even on bypassed ASTs.
	makeQuantBodyState := func() (*lowerState, *fnLowerCtx) {
		bodyS := s.fork()
		bodyS.inQuantBody = true
		bodyS.quantDepth = s.quantDepth + 1
		bodyS.unfoldReturns = nil
		bodyCtx := *s.ctx
		bodyCtx.decls = append([]SymDecl(nil), s.ctx.decls...)
		bodyCtx.declSet = make(map[string]bool, len(bodyCtx.decls))
		for _, d := range bodyCtx.decls {
			bodyCtx.declSet[d.Name] = true
		}
		bodyCtx.witnessSyms = append([]WitnessSym(nil), s.ctx.witnessSyms...)
		bodyS.ctx = &bodyCtx
		return bodyS, &bodyCtx
	}

	// Audit #3 P1 + Audit #4 P0-2/P0-3/P0-4: Lower the pure quantifier body with inUnfold=true,
	// inQuantBody=true, quantDepth+1 so EVERY quantifier-local `let`-block is closed inside
	// the quantifier body, concrete pure calls unfold inline, pure closures use `shr_fnapp_*`,
	// and ZERO quantifier-local `__ul_*` or `__q_*` symbols propagate to outer tracked/ops!
	lowerPureQuantBody := func(varType sir.Type, isParam bool) Expr {
		pureS := s.fork()
		savedEmit := pureS.ctx.emitVCs
		pureS.ctx.emitVCs = false
		pureS.inUnfold = true
		pureS.inQuantBody = true
		pureS.quantDepth = s.quantDepth + 1
		pureS.unfoldReturns = nil
		letBase := len(pureS.unfoldLets)
		pureS.unfoldBaseLet = letBase
		pureS.unfoldBaseCond = len(pureS.unfoldConds)
		qVarExpr := SymExpr(qVarSym, varType)
		pureS.quantVars = append(pureS.quantVars, qVarExpr)
		pureS.bindLocal(e.Var, qVarExpr, varType, false, isParam)
		bodyExpr := pureS.lowerExpr(e.Body)
		bodyExpr = wrapUnfoldLets(pureS.unfoldLets[letBase:], bodyExpr)
		pureS.ctx.emitVCs = savedEmit
		if pureS.hasTruncatedRecursiveInv {
			s.hasTruncatedRecursiveInv = true
		}
		return bodyExpr
	}

	// Case 1: Range domain `lo..<hi`.
	if elemT, isRange := sir.IsRangeType(domType); isRange {
		var lo, hi Expr
		if re, ok := unwrapParens(e.Domain).(*cst.RangeExpr); ok && re != nil {
			lo = s.lowerExpr(re.Start)
			if s.returned {
				return Expr{}
			}
			hi = s.lowerExpr(re.End)
			if s.returned {
				return Expr{}
			}
		} else {
			rv := s.lowerExpr(e.Domain)
			if s.returned {
				return Expr{}
			}
			en := s.ctx.env.reg.Register(domType, s.ctx.env.lookupType)
			lo = CallExpr(en.RangeStart, elemT, rv)
			hi = CallExpr(en.RangeEnd, elemT, rv)
		}

		// Lower body with bound variable; emit body AoRTE under fresh bounded symbol if emitting VCs.
		if s.ctx.emitVCs {
			bodyS, bodyCtx := makeQuantBodyState()
			sk := bodyCtx.freshSym("qa_"+SanitizeIdent(e.Var), elemT)
			bodyS.quantVars = append(bodyS.quantVars, sk)
			bodyS.addPathCond(Le(lo, sk))
			bodyS.addPathCond(Lt(sk, hi))
			bodyS.trackTerm(sk, elemT, false)
			bodyS.bindLocal(e.Var, sk, elemT, false, false)
			bodyS.lowerExpr(e.Body)
			s.ctx.vcSeq = bodyCtx.vcSeq
			s.ctx.nextSym = bodyCtx.nextSym
			if bodyCtx.hadError {
				s.ctx.hadError = true
			}
		}

		bodyExpr := lowerPureQuantBody(elemT, false)
		if e.Kind == "exists" {
			return RangeExistsExpr(qVarSym, elemT, lo, hi, bodyExpr)
		}
		return RangeForallExpr(qVarSym, elemT, lo, hi, bodyExpr)
	}

	// Case 2: Collection domain `List<T>`, `Set<T>`, or `Map<K, V>`.
	collExpr := s.lowerExpr(e.Domain)
	if s.returned {
		return Expr{}
	}
	collIsParam := isTrackedAsParam(collExpr, s.tracked)
	var elemT sir.Type
	var lenSeqExpr Expr
	var elemAt func(idx Expr) Expr
	if et, ok := sir.IsListType(domType); ok {
		elemT = et
		lenSeqExpr = collExpr
		elemAt = func(idx Expr) Expr { return SeqNth(collExpr, idx, elemT) }
	} else if et, ok := sir.IsSetType(domType); ok {
		elemT = et
		se := s.ctx.env.reg.Register(domType, s.ctx.env.lookupType)
		seqExpr := CallExpr(se.SetSeqSel, nil, collExpr)
		lenSeqExpr = seqExpr
		elemAt = func(idx Expr) Expr { return SeqNth(seqExpr, idx, elemT) }
	} else if kT, vT, ok := sir.IsMapType(domType); ok {
		elemT = &sir.NamedType{Module: "", Name: "MapEntry", Kind: sir.SymStruct, Args: []sir.Type{kT, vT}}
		me := s.ctx.env.reg.Register(domType, s.ctx.env.lookupType)
		entryEn := s.ctx.env.reg.Register(elemT, s.ctx.env.lookupType)
		ks := CallExpr(me.MapKeysSel, nil, collExpr)
		vs := CallExpr(me.MapValsSel, nil, collExpr)
		lenSeqExpr = ks
		elemAt = func(idx Expr) Expr {
			return CallExpr(entryEn.Ctor, elemT, SeqNth(ks, idx, kT), SeqNth(vs, idx, vT))
		}
	} else {
		s.ctx.hadError = true
		s.ctx.env.addDiag(s.ctx.file, e.Span, "SHR-VERIFY-UNBOUNDED-QUANTIFIER",
			fmt.Sprintf("unsupported quantifier domain type `%s`", domType.String()))
		return BoolExpr(false)
	}

	elemEn := s.ctx.env.reg.Register(elemT, s.ctx.env.lookupType)

	// Emit body AoRTE under bounded Skolem index if emitting VCs.
	if s.ctx.emitVCs {
		bodyS, bodyCtx := makeQuantBodyState()
		skIdx := bodyCtx.freshSym("qa_idx", sir.TypeInt32)
		bodyS.addPathCond(Le(IntExpr(0), skIdx))
		bodyS.addPathCond(Lt(skIdx, SeqLen(lenSeqExpr)))
		el := elemAt(skIdx)
		bodyS.quantVars = append(bodyS.quantVars, el)
		bodyS.trackTerm(el, elemT, collIsParam)
		bodyS.bindLocal(e.Var, el, elemT, false, collIsParam)
		bodyS.lowerExpr(e.Body)
		s.ctx.vcSeq = bodyCtx.vcSeq
		s.ctx.nextSym = bodyCtx.nextSym
		if bodyCtx.hadError {
			s.ctx.hadError = true
		}
	}

	bodyExpr := lowerPureQuantBody(elemT, collIsParam)
	if e.Kind == "exists" {
		return CollExistsExpr(qVarSym, elemEn.Sort, elemT, collExpr, domType, bodyExpr)
	}
	return CollForallExpr(qVarSym, elemEn.Sort, elemT, collExpr, domType, bodyExpr)
}

// -----------------------------------------------------------------------------
// Static Helpers (Modified Variables & AST Utilities)
// -----------------------------------------------------------------------------

func unwrapParens(e cst.Expr) cst.Expr {
	for {
		p, ok := e.(*cst.ParenExpr)
		if !ok || p == nil {
			return e
		}
		e = p.Inner
	}
}

// collectModified computes the complete set of modified local variables (including `self`
// in value methods) and actor state fields across extraExprs (e.g. `while` condition) and blk (P0-2).
func (s *lowerState) collectModified(extraExprs []cst.Expr, blk *cst.BlockExpr) (localVars []string, actorFields []string) {
	localSeen := make(map[string]bool)
	actorSeen := make(map[string]bool)
	addLocal := func(name string) {
		if name != "" && !localSeen[name] {
			localSeen[name] = true
			localVars = append(localVars, name)
		}
	}
	addActor := func(name string) {
		if name != "" && !actorSeen[name] {
			actorSeen[name] = true
			actorFields = append(actorFields, name)
		}
	}
	var recordPlace func(target cst.Expr)
	recordPlace = func(target cst.Expr) {
		cur := unwrapParens(target)
		for {
			switch e := cur.(type) {
			case *cst.FieldExpr:
				if _, isSelf := unwrapParens(e.X).(*cst.SelfExpr); isSelf {
					// P0-2 item 4: Distinguish actor state field (`self.stateField`) from
					// value-method field mutation (`self.f = ...` -> havoc local `self`!).
					if _, _, isActorSt := s.lookupActorState(e.Field); isActorSt {
						addActor(e.Field)
					} else {
						addLocal("self")
					}
					return
				}
				cur = unwrapParens(e.X)
			case *cst.IndexExpr:
				cur = unwrapParens(e.X)
			case *cst.IdentExpr:
				addLocal(e.Name)
				return
			case *cst.SelfExpr:
				if s.ctx.actorInfo != nil && len(s.actorState) > 0 {
					for _, sf := range s.actorState {
						addActor(sf.name)
					}
				} else {
					addLocal("self")
				}
				return
			default:
				return
			}
		}
	}
	var walkStmt func(st cst.Stmt)
	var walkExpr func(ex cst.Expr)
	walkStmt = func(st cst.Stmt) {
		switch n := st.(type) {
		case *cst.AssignStmt:
			recordPlace(n.Target)
			walkExpr(n.Target)
			walkExpr(n.Value)
		case *cst.LetStmt:
			walkExpr(n.Value)
		case *cst.ReturnStmt:
			walkExpr(n.Value)
		case *cst.AssertStmt:
			walkExpr(n.Expr)
		case *cst.WhileStmt:
			walkExpr(n.Cond)
			if n.Body != nil {
				for _, st := range n.Body.Stmts {
					walkStmt(st)
				}
			}
		case *cst.ForStmt:
			walkExpr(n.Iter)
			if n.Body != nil {
				for _, st := range n.Body.Stmts {
					walkStmt(st)
				}
			}
		case *cst.ExprStmt:
			walkExpr(n.Expr)
		}
	}
	walkExpr = func(ex cst.Expr) {
		if ex == nil {
			return
		}
		switch n := ex.(type) {
		case *cst.BlockExpr:
			for _, st := range n.Stmts {
				walkStmt(st)
			}
		case *cst.IfExpr:
			walkExpr(n.Cond)
			walkExpr(n.Then)
			walkExpr(n.Else)
		case *cst.MatchExpr:
			walkExpr(n.Scrutinee)
			for _, arm := range n.Arms {
				if arm != nil {
					walkExpr(arm.Body)
				}
			}
		case *cst.WithExpr:
			for _, bd := range n.Bindings {
				if bd != nil {
					walkExpr(bd.Handler)
				}
			}
			walkExpr(n.Body)
		case *cst.TaskScopeExpr:
			walkExpr(n.Body)
		case *cst.SpawnExpr:
			walkExpr(n.Body)
		case *cst.ListLit:
			for _, el := range n.Elements {
				walkExpr(el)
			}
		case *cst.StructLit:
			for _, f := range n.Fields {
				if f != nil {
					walkExpr(f.Value)
				}
			}
		case *cst.RangeExpr:
			walkExpr(n.Start)
			walkExpr(n.End)
		case *cst.FieldExpr:
			walkExpr(n.X)
		case *cst.IndexExpr:
			walkExpr(n.X)
			walkExpr(n.Index)
		case *cst.CallExpr:
			// P0-2 item 2: Resolve callee *sir.FnSig from CallTargets to detect ALL
			// user-defined & builtin `mut self` methods and ALL `mut` arguments!
			var res *sir.CallResolution
			if s.ctx.env != nil && s.ctx.env.prog != nil {
				res = s.ctx.env.prog.CallTargets[n]
			}
			if fe, ok := unwrapParens(n.Callee).(*cst.FieldExpr); ok {
				mutSelf := false
				if res != nil && res.Sig != nil {
					mutSelf = res.Sig.SelfMutable || (res.Sig.HasSelf && len(res.Sig.Params) > 0 && res.Sig.Params[0].IsSelf && res.Sig.Params[0].Mutable)
				} else if fe.Field == "push" || fe.Field == "pop" || fe.Field == "append" || fe.Field == "clear" || fe.Field == "insert" || fe.Field == "remove" {
					mutSelf = true
				}
				if mutSelf {
					recordPlace(fe.X)
				}
			}
			walkExpr(n.Callee)
			var nonSelfParams []*sir.ParamInfo
			if res != nil && res.Sig != nil {
				for _, p := range res.Sig.Params {
					if p != nil && !p.IsSelf {
						nonSelfParams = append(nonSelfParams, p)
					}
				}
			}
			for i, a := range n.Args {
				if a == nil {
					continue
				}
				isMutArg := a.Mutable
				if !isMutArg && len(nonSelfParams) > 0 {
					if a.Label != "" {
						for _, p := range nonSelfParams {
							if p.Name == a.Label && p.Mutable {
								isMutArg = true
								break
							}
						}
					} else if i < len(nonSelfParams) && nonSelfParams[i].Mutable {
						isMutArg = true
					}
				}
				if isMutArg {
					recordPlace(a.Value)
				}
				walkExpr(a.Value)
			}
		case *cst.ParenExpr:
			walkExpr(n.Inner)
		case *cst.UnaryExpr:
			walkExpr(n.Operand)
		case *cst.BinaryExpr:
			walkExpr(n.Left)
			walkExpr(n.Right)
		case *cst.AwaitExpr:
			walkExpr(n.X)
		case *cst.TryExpr:
			walkExpr(n.X)
		case *cst.ReturnExpr:
			walkExpr(n.Value)
		case *cst.QuantifierExpr:
			walkExpr(n.Domain)
			walkExpr(n.Body)
		}
	}
	for _, ex := range extraExprs {
		walkExpr(ex)
	}
	walkExpr(blk)
	return localVars, actorFields
}

func exprMentionsIdent(e cst.Expr, name string) bool {
	if e == nil {
		return false
	}
	switch n := e.(type) {
	case *cst.IdentExpr:
		return n.Name == name
	case *cst.StringLit:
		if !n.Multiline && strings.Contains(n.Raw, "${") {
			if strings.Contains(n.Raw, "${"+name+"}") || strings.Contains(n.Raw, "${"+name+".") {
				return true
			}
		}
		return false
	case *cst.ParenExpr:
		return exprMentionsIdent(n.Inner, name)
	case *cst.UnaryExpr:
		return exprMentionsIdent(n.Operand, name)
	case *cst.BinaryExpr:
		return exprMentionsIdent(n.Left, name) || exprMentionsIdent(n.Right, name)
	case *cst.FieldExpr:
		return exprMentionsIdent(n.X, name)
	case *cst.IndexExpr:
		return exprMentionsIdent(n.X, name) || exprMentionsIdent(n.Index, name)
	case *cst.AwaitExpr:
		return exprMentionsIdent(n.X, name)
	case *cst.TryExpr:
		return exprMentionsIdent(n.X, name)
	case *cst.ListLit:
		for _, el := range n.Elements {
			if exprMentionsIdent(el, name) {
				return true
			}
		}
		return false
	case *cst.StructLit:
		for _, f := range n.Fields {
			if f != nil && exprMentionsIdent(f.Value, name) {
				return true
			}
		}
		return false
	case *cst.CallExpr:
		if exprMentionsIdent(n.Callee, name) {
			return true
		}
		for _, a := range n.Args {
			if a != nil && exprMentionsIdent(a.Value, name) {
				return true
			}
		}
		return false
	case *cst.RangeExpr:
		return exprMentionsIdent(n.Start, name) || exprMentionsIdent(n.End, name)
	case *cst.IfExpr:
		return exprMentionsIdent(n.Cond, name) || exprMentionsIdent(n.Then, name) || exprMentionsIdent(n.Else, name)
	case *cst.BlockExpr:
		for _, st := range n.Stmts {
			switch s := st.(type) {
			case *cst.ExprStmt:
				if exprMentionsIdent(s.Expr, name) {
					return true
				}
			case *cst.LetStmt:
				if exprMentionsIdent(s.Value, name) {
					return true
				}
			case *cst.ReturnStmt:
				if exprMentionsIdent(s.Value, name) {
					return true
				}
			}
		}
		return false
	case *cst.MatchExpr:
		if exprMentionsIdent(n.Scrutinee, name) {
			return true
		}
		for _, arm := range n.Arms {
			if arm != nil && exprMentionsIdent(arm.Body, name) {
				return true
			}
		}
		return false
	case *cst.QuantifierExpr:
		if exprMentionsIdent(n.Domain, name) {
			return true
		}
		if n.Var == name {
			return false
		}
		return exprMentionsIdent(n.Body, name)
	default:
		return false
	}
}

// Keep unused math import safe if needed.
var _ = math.MaxInt32
