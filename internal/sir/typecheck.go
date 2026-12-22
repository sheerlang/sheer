package sir

import (
	"fmt"
	"math"
	"strings"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/stdembed"
)

// -----------------------------------------------------------------------------
// Internal Sentinel Types
// -----------------------------------------------------------------------------

// neverType is an internal bottom type for diverging expressions (e.g. `return`).
type neverType struct{}

func (t *neverType) sirType()       {}
func (t *neverType) String() string { return "Never" }
func (t *neverType) Equal(other Type) bool {
	_, ok := Prune(other).(*neverType)
	return ok
}

var typeNever = &neverType{}

func isNeverType(t Type) bool {
	if t == nil {
		return false
	}
	_, ok := Prune(t).(*neverType)
	return ok
}

func isUnitOrError(t Type) bool {
	if t == nil {
		return true
	}
	p := Prune(t)
	if IsErrorType(p) || isNeverType(p) {
		return true
	}
	prim, ok := p.(*PrimType)
	return ok && prim.Kind == PrimUnit
}

func isEffectNamedType(t Type) bool {
	if t == nil {
		return false
	}
	nt, ok := Prune(t).(*NamedType)
	return ok && nt.Kind == SymEffect
}

func isNumericPrim(t Type) bool {
	p, ok := Prune(t).(*PrimType)
	if !ok {
		return false
	}
	return p.Kind == PrimInt32 || p.Kind == PrimInt64 || p.Kind == PrimFloat64
}

func isIntPrim(t Type) bool {
	p, ok := Prune(t).(*PrimType)
	if !ok {
		return false
	}
	return p.Kind == PrimInt32 || p.Kind == PrimInt64
}

// -----------------------------------------------------------------------------
// Type Checker Core State
// -----------------------------------------------------------------------------

type contractCtxKind int

const (
	contractNone contractCtxKind = iota
	contractRequires
	contractEnsures
	contractInvariant
	contractDecreases
	contractWhere
	contractActorCtorRequires
	contractActorStateInit
	contractActorInvariant
	contractAssert
)

type mutationSite struct {
	depth    int
	span     cst.Span
	reported bool
}

type deferredKind int

const (
	deferEqContainer deferredKind = iota
	deferTypeParamBounds
	deferBinaryOp
)

type deferredConstraint struct {
	kind       deferredKind
	span       cst.Span
	typ        Type
	typeParams []*TypeParamInfo
	substKeys  []string
	substVals  []Type
	op         cst.TokenKind
}

type intLitInfo struct {
	raw      string
	negative bool
	val      int64
	okInt64  bool
	okInt32  bool
	span     cst.Span
	reported bool
}

type localBinding struct {
	id                  int
	name                string
	typ                 Type
	mutable             bool
	isSelf              bool
	isCtorParam         bool
	isModeBEffect       bool
	isDerived           bool
	derivedEffMod       string
	derivedEffName      string
	provenance          *EffectRow
	closureDepth        int
	spawnDepth          int
	taskScopeDepth      int
	mutatedSites        []mutationSite
	capturedInClosure   bool
	capturedSpan        cst.Span
	taskDeclReported    bool
	taskCaptureReported bool
	deferredEqCheck     bool
	tpMap               map[string]*TypeParamInfo
	span                cst.Span
}

type lexScope struct {
	bindings      map[string]*localBinding
	derivedLocals []*localBinding
}

type fnContext struct {
	name                   string
	returnType             Type
	inferredReturnVar      *InferVar
	declaredEffects        *EffectRow
	isClosure              bool
	isTest                 bool
	isExclusive            bool
	isActorMethod          bool
	actorDecl              *TypeDeclInfo
	implRecord             *ImplRecord
	implTargetDecl         *TypeDeclInfo
	implOpSig              *FnSig
	selfType               Type
	selfMutable            bool
	inContract             contractCtxKind
	allowOld               bool
	initializedActorStates map[string]bool
	initStateName          string
	typeParams             map[string]*TypeParamInfo
	hasTypeParamScope      bool
	bindingIDs             map[int]bool
}

type activeWithEntry struct {
	effMod  string
	effName string
}

type callFinalizeInfo struct {
	tpMap      map[string]*TypeParamInfo
	typeParams []*TypeParamInfo
	substKeys  []string
	substVals  []Type
}

type fnRefFinalizeInfo struct {
	sig   *FnSig
	tpMap map[string]*TypeParamInfo
}

type typeChecker struct {
	prog               *Program
	mod                *Module
	scopes             []*lexScope
	fnStack            []*fnContext
	activeWith         []activeWithEntry
	closureDepth       int
	spawnDepth         int
	taskScopeDepth     int
	inContractDepth    int
	nextInferID        int
	nextRowVarID       int
	nextBindingID      int
	allBindings        []*localBinding
	bindingByID        map[int]*localBinding
	deferred           []deferredConstraint
	intLits            map[int]*intLitInfo
	intLitVars         map[int]*InferVar
	intLitOrder        []int
	recordedExprs      []cst.Expr
	recordedExprTPMaps map[cst.Expr]map[string]*TypeParamInfo
	recordedLets       []*cst.LetStmt
	recordedLetTPMaps  map[*cst.LetStmt]map[string]*TypeParamInfo
	recordedCalls      []*cst.CallExpr
	recordedCallCtx    map[*cst.CallExpr]*callFinalizeInfo
	recordedFnRefs     []cst.Expr
	recordedFnRefCtx   map[cst.Expr]*fnRefFinalizeInfo
	recordedRefs       []cst.Expr
	recordedRefTPMaps  map[cst.Expr]map[string]*TypeParamInfo
	recordedInterps    []*cst.StringLit
	recordedInterpTPs  map[*cst.StringLit]map[string]*TypeParamInfo
	awaitedCalls       map[*cst.CallExpr]bool
	suspendingCalls    map[*cst.CallExpr]bool
}

func checkProgram(prog *Program) {
	if prog == nil {
		return
	}
	for _, mod := range prog.allModules() {
		if mod == nil || mod.File == nil {
			continue
		}
		tc := &typeChecker{
			prog:               prog,
			mod:                mod,
			bindingByID:        make(map[int]*localBinding),
			intLits:            make(map[int]*intLitInfo),
			intLitVars:         make(map[int]*InferVar),
			recordedExprTPMaps: make(map[cst.Expr]map[string]*TypeParamInfo),
			recordedLetTPMaps:  make(map[*cst.LetStmt]map[string]*TypeParamInfo),
			recordedCallCtx:    make(map[*cst.CallExpr]*callFinalizeInfo),
			recordedFnRefCtx:   make(map[cst.Expr]*fnRefFinalizeInfo),
			recordedRefTPMaps:  make(map[cst.Expr]map[string]*TypeParamInfo),
			recordedInterpTPs:  make(map[*cst.StringLit]map[string]*TypeParamInfo),
			awaitedCalls:       make(map[*cst.CallExpr]bool),
			suspendingCalls:    make(map[*cst.CallExpr]bool),
		}
		tc.checkModule()
		tc.finalizeModuleExprTypes()
	}
}

func (tc *typeChecker) errorf(span cst.Span, code, format string, args ...any) {
	tc.prog.Diagnostics = append(tc.prog.Diagnostics, cst.Diagnostic{
		Code:     code,
		Severity: cst.SeverityError,
		File:     tc.mod.FilePath,
		Span:     span,
		Message:  fmt.Sprintf(format, args...),
	})
}

func (tc *typeChecker) recordExpr(expr cst.Expr, typ Type, eff *EffectRow) (Type, *EffectRow) {
	if eff == nil {
		eff = EmptyEffectRow()
	}
	if typ == nil {
		typ = TypeError
	}
	if expr != nil {
		if _, exists := tc.prog.ExprTypes[expr]; !exists {
			tc.recordedExprs = append(tc.recordedExprs, expr)
		}
		tc.prog.ExprTypes[expr] = typ
		tc.prog.ExprEffects[expr] = eff
		tc.recordedExprTPMaps[expr] = tc.currentTypeParamMap()
	}
	return typ, eff
}

func (tc *typeChecker) recordCallTarget(call *cst.CallExpr, res *CallResolution, tps []*TypeParamInfo, substKeys []string, substVals []Type) {
	if call == nil || res == nil {
		return
	}
	if _, exists := tc.prog.CallTargets[call]; !exists {
		tc.recordedCalls = append(tc.recordedCalls, call)
	}
	tc.prog.CallTargets[call] = res
	tc.recordedCallCtx[call] = &callFinalizeInfo{
		tpMap:      tc.currentTypeParamMap(),
		typeParams: tps,
		substKeys:  substKeys,
		substVals:  substVals,
	}
}

func (tc *typeChecker) recordRef(expr cst.Expr, ref *ResolvedRef) {
	if expr == nil || ref == nil {
		return
	}
	if tc.prog.ResolvedRefs == nil {
		tc.prog.ResolvedRefs = make(map[cst.Expr]*ResolvedRef)
	}
	if _, exists := tc.prog.ResolvedRefs[expr]; !exists {
		tc.recordedRefs = append(tc.recordedRefs, expr)
	}
	tc.prog.ResolvedRefs[expr] = ref
	tc.recordedRefTPMaps[expr] = tc.currentTypeParamMap()
}

func (tc *typeChecker) recordInterps(s *cst.StringLit, segs []InterpSegmentRef) {
	if s == nil || len(segs) == 0 {
		return
	}
	if tc.prog.ResolvedInterps == nil {
		tc.prog.ResolvedInterps = make(map[*cst.StringLit][]InterpSegmentRef)
	}
	if _, exists := tc.prog.ResolvedInterps[s]; !exists {
		tc.recordedInterps = append(tc.recordedInterps, s)
	}
	tc.prog.ResolvedInterps[s] = segs
	tc.recordedInterpTPs[s] = tc.currentTypeParamMap()
}

func (tc *typeChecker) enclosingActorDecl() *TypeDeclInfo {
	for i := len(tc.fnStack) - 1; i >= 0; i-- {
		if tc.fnStack[i] != nil && tc.fnStack[i].actorDecl != nil {
			return tc.fnStack[i].actorDecl
		}
	}
	return nil
}

func defaultUnresolvedInferVars(t Type) {
	if t == nil {
		return
	}
	visited := make(map[int]bool)
	defaultUnresolvedInferVarsRec(t, visited)
}

func defaultUnresolvedInferVarsRec(t Type, visited map[int]bool) {
	if t == nil {
		return
	}
	p := Prune(t)
	switch v := p.(type) {
	case *InferVar:
		if v.Resolved == nil && !visited[v.ID] {
			visited[v.ID] = true
			v.Resolved = TypeUnit
		}
	case *NamedType:
		for _, a := range v.Args {
			defaultUnresolvedInferVarsRec(a, visited)
		}
	case *FnType:
		for _, fp := range v.Params {
			defaultUnresolvedInferVarsRec(fp.Type, visited)
		}
		defaultUnresolvedInferVarsRec(v.Return, visited)
	}
}

func isAllowedRowVar(tpMap map[string]*TypeParamInfo, name string) bool {
	if len(tpMap) == 0 || name == "" || strings.HasPrefix(name, "$row#") {
		return false
	}
	tp, ok := tpMap[name]
	return ok && tp != nil && tp.IsEffectRow
}

func scrubRowVarsInRow(row *EffectRow, tpMap map[string]*TypeParamInfo) *EffectRow {
	if row == nil || len(row.Atoms) == 0 {
		return row
	}
	changed := false
	out := make([]EffectAtom, 0, len(row.Atoms))
	for _, a := range row.Atoms {
		if a.Kind == AtomRowVar && !isAllowedRowVar(tpMap, a.Name) {
			changed = true
			continue
		}
		out = append(out, a)
	}
	if !changed {
		return row
	}
	return NewEffectRow(out...)
}

func scrubRowVarsInType(t Type, tpMap map[string]*TypeParamInfo) Type {
	if t == nil {
		return nil
	}
	p := Prune(t)
	switch v := p.(type) {
	case *NamedType:
		if len(v.Args) == 0 {
			return v
		}
		args := make([]Type, len(v.Args))
		changed := false
		for i, a := range v.Args {
			na := scrubRowVarsInType(a, tpMap)
			args[i] = na
			if na != a {
				changed = true
			}
		}
		if !changed {
			return v
		}
		return &NamedType{Module: v.Module, Name: v.Name, Kind: v.Kind, Args: args}
	case *FnType:
		params := make([]FnParamType, len(v.Params))
		changed := false
		for i, fp := range v.Params {
			np := scrubRowVarsInType(fp.Type, tpMap)
			params[i] = FnParamType{Name: fp.Name, Type: np, Mutable: fp.Mutable}
			if np != fp.Type {
				changed = true
			}
		}
		ret := scrubRowVarsInType(v.Return, tpMap)
		if ret != v.Return {
			changed = true
		}
		eff := scrubRowVarsInRow(v.Effects, tpMap)
		if !eff.Equal(v.Effects) {
			changed = true
		}
		if !changed {
			return v
		}
		return &FnType{Params: params, Return: ret, Effects: eff}
	case *DerivedHandleType:
		if v.Provenance == nil {
			return v
		}
		prov := scrubRowVarsInRow(v.Provenance, tpMap)
		if prov.Equal(v.Provenance) {
			return v
		}
		cp := *v
		cp.Provenance = prov
		return &cp
	default:
		return p
	}
}

func isBuiltinEqOrOrd(b *NamedType) bool {
	return b != nil && b.Module == "" && (b.Name == "Eq" || b.Name == "Ord")
}

func (tc *typeChecker) resolveBoundWitnesses(
	tps []*TypeParamInfo,
	subst map[string]Type,
	callerTPMap map[string]*TypeParamInfo,
) []BoundWitness {
	var witnesses []BoundWitness
	for _, tp := range tps {
		if tp == nil || tp.IsEffectRow || len(tp.Bounds) == 0 {
			continue
		}
		actual, ok := subst[tp.Name]
		if !ok || actual == nil {
			continue
		}
		actual = Prune(actual)
		if IsErrorType(actual) {
			continue
		}
		boundIdx := 0
		for _, rawBound := range tp.Bounds {
			if rawBound == nil || isBuiltinEqOrOrd(rawBound) {
				continue
			}
			concreteBound := Prune(substTypeByMap(rawBound, subst))
			boundNT, ok := concreteBound.(*NamedType)
			if !ok {
				boundIdx++
				continue
			}
			w := BoundWitness{
				TypeParam:  tp.Name,
				BoundIndex: boundIdx,
				Bound:      boundNT,
			}
			if callerTP, isTP := actual.(*TypeParamType); isTP {
				var callerBounds []*NamedType
				if callerTPMap != nil {
					if info := callerTPMap[callerTP.Name]; info != nil && len(info.Bounds) > 0 {
						callerBounds = info.Bounds
					}
				}
				if len(callerBounds) == 0 {
					callerBounds = callerTP.Bounds
				}
				fromIdx := 0
				for _, cb := range callerBounds {
					if cb == nil || isBuiltinEqOrOrd(cb) {
						continue
					}
					if cb.Equal(boundNT) {
						w.FromParam = callerTP.Name
						w.FromIndex = fromIdx
						break
					}
					fromIdx++
				}
			} else {
				var forNT *NamedType
				switch v := actual.(type) {
				case *NamedType:
					forNT = v
				case *PrimType:
					forNT = &NamedType{Name: v.Kind.String(), Kind: SymBuiltin}
				}
				if forNT != nil {
					w.Impl = tc.prog.LookupImplForBound(tc.mod, boundNT, forNT)
				}
			}
			witnesses = append(witnesses, w)
			boundIdx++
		}
	}
	return witnesses
}

func (tc *typeChecker) finalizeModuleExprTypes() {
	// Step 1: Default unresolved integer-literal InferVars (Int32 if okInt32, else Int64).
	for _, id := range tc.intLitOrder {
		iv := tc.intLitVars[id]
		info := tc.intLits[id]
		if iv == nil || info == nil {
			continue
		}
		if iv.Resolved == nil {
			if info.okInt32 {
				iv.Resolved = TypeInt32
			} else if info.okInt64 {
				iv.Resolved = TypeInt64
			} else {
				iv.Resolved = TypeInt64
			}
		}
	}

	// Step 2: Default ALL remaining unresolved InferVars to TypeUnit and scrub
	// any leftover internal `$row#...` or undeclared free AtomRowVar to `{}`.
	for _, b := range tc.allBindings {
		if b == nil {
			continue
		}
		defaultUnresolvedInferVars(b.typ)
		b.typ = scrubRowVarsInType(b.typ, b.tpMap)
	}
	for _, expr := range tc.recordedExprs {
		defaultUnresolvedInferVars(tc.prog.ExprTypes[expr])
		tpMap := tc.recordedExprTPMaps[expr]
		tc.prog.ExprTypes[expr] = scrubRowVarsInType(tc.prog.ExprTypes[expr], tpMap)
		if eff := tc.prog.ExprEffects[expr]; eff != nil {
			tc.prog.ExprEffects[expr] = scrubRowVarsInRow(eff, tpMap)
		}
	}
	for _, ls := range tc.recordedLets {
		defaultUnresolvedInferVars(tc.prog.LetTypes[ls])
		tc.prog.LetTypes[ls] = scrubRowVarsInType(tc.prog.LetTypes[ls], tc.recordedLetTPMaps[ls])
	}
	for _, call := range tc.recordedCalls {
		res := tc.prog.CallTargets[call]
		if res == nil {
			continue
		}
		var tpMap map[string]*TypeParamInfo
		if ctx := tc.recordedCallCtx[call]; ctx != nil {
			tpMap = ctx.tpMap
			for i := range ctx.substVals {
				defaultUnresolvedInferVars(ctx.substVals[i])
				ctx.substVals[i] = scrubRowVarsInType(ctx.substVals[i], tpMap)
			}
		}
		defaultUnresolvedInferVars(res.TargetType)
		res.TargetType = scrubRowVarsInType(res.TargetType, tpMap)
		for i := range res.TypeInstantiations {
			defaultUnresolvedInferVars(res.TypeInstantiations[i])
			res.TypeInstantiations[i] = scrubRowVarsInType(res.TypeInstantiations[i], tpMap)
		}
		for i := range res.RowInstantiations {
			res.RowInstantiations[i].Row = scrubRowVarsInRow(res.RowInstantiations[i].Row, tpMap)
		}
	}
	for _, e := range tc.recordedFnRefs {
		var tpMap map[string]*TypeParamInfo
		if ctx := tc.recordedFnRefCtx[e]; ctx != nil {
			tpMap = ctx.tpMap
		}
		if insts := tc.prog.FnRefTypeInsts[e]; len(insts) > 0 {
			for i := range insts {
				defaultUnresolvedInferVars(insts[i])
				insts[i] = scrubRowVarsInType(insts[i], tpMap)
			}
		}
		if rinsts := tc.prog.FnRefRowInsts[e]; len(rinsts) > 0 {
			for i := range rinsts {
				rinsts[i].Row = scrubRowVarsInRow(rinsts[i].Row, tpMap)
			}
		}
	}
	for i := range tc.deferred {
		defaultUnresolvedInferVars(tc.deferred[i].typ)
		for j := range tc.deferred[i].substVals {
			defaultUnresolvedInferVars(tc.deferred[i].substVals[j])
		}
	}
	for _, e := range tc.recordedRefs {
		if ref := tc.prog.ResolvedRefs[e]; ref != nil && ref.Type != nil {
			defaultUnresolvedInferVars(ref.Type)
			ref.Type = scrubRowVarsInType(ref.Type, tc.recordedRefTPMaps[e])
		}
	}
	for _, sl := range tc.recordedInterps {
		tpMap := tc.recordedInterpTPs[sl]
		segs := tc.prog.ResolvedInterps[sl]
		for i := range segs {
			if segs[i].RootConst != nil && segs[i].RootConst.Type != nil {
				defaultUnresolvedInferVars(segs[i].RootConst.Type)
				segs[i].RootConst.Type = scrubRowVarsInType(segs[i].RootConst.Type, tpMap)
			}
			for _, fr := range segs[i].FieldRefs {
				if fr != nil && fr.Type != nil {
					defaultUnresolvedInferVars(fr.Type)
					fr.Type = scrubRowVarsInType(fr.Type, tpMap)
				}
			}
			if segs[i].FinalType != nil {
				defaultUnresolvedInferVars(segs[i].FinalType)
				segs[i].FinalType = scrubRowVarsInType(segs[i].FinalType, tpMap)
			}
		}
	}

	// Step 3: Post-unification Task<T> non-escape, deferred Map/Set Eq checks,
	// and deferred generic bound / binary op constraints.
	for _, b := range tc.allBindings {
		if b == nil {
			continue
		}
		finalT := tc.deepPrune(b.typ)
		if ContainsTask(finalT) {
			if b.taskScopeDepth == 0 && !b.taskDeclReported {
				tc.errorf(b.span, "SHR-TASK-ESCAPE",
					"binding %q containing `Task<T>` can only be declared inside a `task scope` block", b.name)
				b.taskDeclReported = true
			}
			for i := range b.mutatedSites {
				site := &b.mutatedSites[i]
				if site.depth != b.taskScopeDepth && !site.reported {
					tc.errorf(site.span, "SHR-TASK-ESCAPE",
						"binding %q containing `Task<T>` cannot be mutated across nested `task scope` boundaries", b.name)
					site.reported = true
				}
			}
			if b.capturedInClosure && !b.taskCaptureReported {
				tc.errorf(b.capturedSpan, "SHR-TASK-ESCAPE",
					"binding %q containing `Task<T>` cannot be captured by a closure", b.name)
				b.taskCaptureReported = true
			}
		}
		if b.deferredEqCheck {
			if badT, badCont, found := ContainsMapOrSetInvalidEq(finalT, tc.prog.LookupType); found {
				tc.errorf(b.span, "SHR-TYPE-EQ-001",
					"type `%s` does not satisfy `Eq` and cannot be used in `%s`",
					badT.String(), badCont)
			}
		}
	}
	tc.runDeferredConstraints()

	// Step 4: Record ExprDiverges before neverType -> TypeUnit rewrite,
	// deep-prune all SIR tables, and resolve BoundWitnesses / FnRefWitnesses.
	for _, expr := range tc.recordedExprs {
		tpMap := tc.recordedExprTPMaps[expr]
		t := scrubRowVarsInType(tc.deepPrune(tc.prog.ExprTypes[expr]), tpMap)
		if isNeverType(t) {
			tc.prog.ExprDiverges[expr] = true
			t = TypeUnit
		}
		tc.prog.ExprTypes[expr] = t
		if eff := tc.prog.ExprEffects[expr]; eff != nil {
			tc.prog.ExprEffects[expr] = scrubRowVarsInRow(eff, tpMap)
		}
	}
	for _, ls := range tc.recordedLets {
		t := scrubRowVarsInType(tc.deepPrune(tc.prog.LetTypes[ls]), tc.recordedLetTPMaps[ls])
		if isNeverType(t) {
			t = TypeUnit
		}
		tc.prog.LetTypes[ls] = t
	}
	for _, call := range tc.recordedCalls {
		res := tc.prog.CallTargets[call]
		if res == nil {
			continue
		}
		ctx := tc.recordedCallCtx[call]
		var tpMap map[string]*TypeParamInfo
		if ctx != nil {
			tpMap = ctx.tpMap
		}
		tt := scrubRowVarsInType(tc.deepPrune(res.TargetType), tpMap)
		if isNeverType(tt) {
			tt = TypeUnit
		}
		res.TargetType = tt
		for i := range res.TypeInstantiations {
			ti := scrubRowVarsInType(tc.deepPrune(res.TypeInstantiations[i]), tpMap)
			if isNeverType(ti) {
				ti = TypeUnit
			}
			res.TypeInstantiations[i] = ti
		}
		for i := range res.RowInstantiations {
			res.RowInstantiations[i].Row = scrubRowVarsInRow(res.RowInstantiations[i].Row, tpMap)
		}
		if ctx != nil && len(ctx.typeParams) > 0 {
			subst := make(map[string]Type, len(ctx.substKeys))
			for i, k := range ctx.substKeys {
				v := scrubRowVarsInType(tc.deepPrune(ctx.substVals[i]), tpMap)
				if isNeverType(v) {
					v = TypeUnit
				}
				subst[k] = v
			}
			res.BoundWitnesses = tc.resolveBoundWitnesses(ctx.typeParams, subst, tpMap)
		}
	}
	for _, e := range tc.recordedFnRefs {
		ctx := tc.recordedFnRefCtx[e]
		var tpMap map[string]*TypeParamInfo
		if ctx != nil {
			tpMap = ctx.tpMap
		}
		insts := tc.prog.FnRefTypeInsts[e]
		for i := range insts {
			ti := scrubRowVarsInType(tc.deepPrune(insts[i]), tpMap)
			if isNeverType(ti) {
				ti = TypeUnit
			}
			insts[i] = ti
		}
		if rinsts := tc.prog.FnRefRowInsts[e]; len(rinsts) > 0 {
			for i := range rinsts {
				rinsts[i].Row = scrubRowVarsInRow(rinsts[i].Row, tpMap)
			}
		}
		if ctx != nil && ctx.sig != nil && len(ctx.sig.TypeParams) > 0 {
			subst := bindTypeParamsMap(ctx.sig.TypeParams, insts)
			if witnesses := tc.resolveBoundWitnesses(ctx.sig.TypeParams, subst, tpMap); len(witnesses) > 0 {
				tc.prog.FnRefWitnesses[e] = witnesses
			}
		}
	}
	for _, e := range tc.recordedRefs {
		if ref := tc.prog.ResolvedRefs[e]; ref != nil && ref.Type != nil {
			rt := scrubRowVarsInType(tc.deepPrune(ref.Type), tc.recordedRefTPMaps[e])
			if isNeverType(rt) {
				rt = TypeUnit
			}
			ref.Type = rt
		}
	}
	for _, sl := range tc.recordedInterps {
		tpMap := tc.recordedInterpTPs[sl]
		segs := tc.prog.ResolvedInterps[sl]
		for i := range segs {
			if segs[i].RootConst != nil && segs[i].RootConst.Type != nil {
				rt := scrubRowVarsInType(tc.deepPrune(segs[i].RootConst.Type), tpMap)
				if isNeverType(rt) {
					rt = TypeUnit
				}
				segs[i].RootConst.Type = rt
			}
			for _, fr := range segs[i].FieldRefs {
				if fr != nil && fr.Type != nil {
					ft := scrubRowVarsInType(tc.deepPrune(fr.Type), tpMap)
					if isNeverType(ft) {
						ft = TypeUnit
					}
					fr.Type = ft
				}
			}
			if segs[i].FinalType != nil {
				ft := scrubRowVarsInType(tc.deepPrune(segs[i].FinalType), tpMap)
				if isNeverType(ft) {
					ft = TypeUnit
				}
				segs[i].FinalType = ft
			}
		}
	}
}

func (tc *typeChecker) runDeferredConstraints() {
	for _, dc := range tc.deferred {
		switch dc.kind {
		case deferEqContainer:
			finalT := tc.deepPrune(dc.typ)
			if badT, badCont, found := ContainsMapOrSetInvalidEq(finalT, tc.prog.LookupType); found {
				tc.errorf(dc.span, "SHR-TYPE-EQ-001",
					"type `%s` does not satisfy `Eq` and cannot be used in `%s`",
					badT.String(), badCont)
			}
		case deferTypeParamBounds:
			subst := make(map[string]Type, len(dc.substKeys))
			for i, k := range dc.substKeys {
				subst[k] = tc.deepPrune(dc.substVals[i])
			}
			tc.checkTypeParamBoundsInternal(dc.typeParams, subst, dc.span, false)
		case deferBinaryOp:
			res := tc.deepPrune(dc.typ)
			if res == nil || IsErrorType(res) {
				continue
			}
			if _, isIV := res.(*InferVar); isIV {
				continue
			}
			switch dc.op {
			case cst.TokPlus, cst.TokMinus, cst.TokStar, cst.TokSlash, cst.TokPercent:
				if !isNumericPrim(res) {
					tc.errorf(dc.span, "SHR-TYPE-OP",
						"operator `%s` requires numeric operands (`Int32`, `Int64`, or `Float64`), got `%s`",
						dc.op.String(), tc.displayType(res))
				} else if dc.op == cst.TokPercent && res.(*PrimType).Kind == PrimFloat64 {
					tc.errorf(dc.span, "SHR-TYPE-OP", "operator `%%` is not supported for `Float64`")
				}
			case cst.TokLt, cst.TokLe, cst.TokGt, cst.TokGe:
				if !isOrderComparable(res) {
					tc.errorf(dc.span, "SHR-TYPE-OP",
						"operator `%s` requires numeric type or `String`, got `%s`",
						dc.op.String(), tc.displayType(res))
				}
			case cst.TokEq, cst.TokNeq:
				if !SupportsEquality(res, tc.prog.LookupType) {
					tc.errorf(dc.span, "SHR-TYPE-OP",
						"operator `%s` is not supported for type `%s`",
						dc.op.String(), tc.displayType(res))
				}
			}
		}
	}
}

func (tc *typeChecker) deepPrune(t Type) Type {
	if t == nil {
		return nil
	}
	p := Prune(t)
	switch v := p.(type) {
	case *NamedType:
		if len(v.Args) == 0 {
			return v
		}
		args := make([]Type, len(v.Args))
		changed := false
		for i, a := range v.Args {
			na := tc.deepPrune(a)
			args[i] = na
			if na != a {
				changed = true
			}
		}
		if !changed {
			return v
		}
		return &NamedType{Module: v.Module, Name: v.Name, Kind: v.Kind, Args: args}
	case *FnType:
		params := make([]FnParamType, len(v.Params))
		changed := false
		for i, fp := range v.Params {
			np := tc.deepPrune(fp.Type)
			params[i] = FnParamType{Name: fp.Name, Type: np, Mutable: fp.Mutable}
			if np != fp.Type {
				changed = true
			}
		}
		ret := tc.deepPrune(v.Return)
		if ret != v.Return {
			changed = true
		}
		if !changed {
			return v
		}
		return &FnType{Params: params, Return: ret, Effects: v.Effects}
	default:
		return p
	}
}

func (tc *typeChecker) displayType(t Type) string {
	if t == nil {
		return "<unknown>"
	}
	p := tc.deepPrune(t)
	if iv, ok := p.(*InferVar); ok {
		if info := tc.intLits[iv.ID]; info != nil {
			if info.okInt32 {
				return "Int32"
			}
			return "Int64"
		}
	}
	return p.String()
}

// -----------------------------------------------------------------------------
// Scope & Function Stack Helpers
// -----------------------------------------------------------------------------

func (tc *typeChecker) pushScope() *lexScope {
	s := &lexScope{bindings: make(map[string]*localBinding)}
	tc.scopes = append(tc.scopes, s)
	return s
}

func (tc *typeChecker) popScope() *lexScope {
	if len(tc.scopes) == 0 {
		return nil
	}
	top := tc.scopes[len(tc.scopes)-1]
	tc.scopes = tc.scopes[:len(tc.scopes)-1]
	return top
}

func (tc *typeChecker) currentScope() *lexScope {
	if len(tc.scopes) == 0 {
		return nil
	}
	return tc.scopes[len(tc.scopes)-1]
}

func (tc *typeChecker) bindLocal(b *localBinding) {
	if b == nil || b.name == "" || b.name == "_" {
		return
	}
	s := tc.currentScope()
	if s == nil {
		return
	}
	tc.nextBindingID++
	b.id = tc.nextBindingID
	b.closureDepth = tc.closureDepth
	b.spawnDepth = tc.spawnDepth
	b.taskScopeDepth = tc.taskScopeDepth
	b.tpMap = tc.currentTypeParamMap()
	s.bindings[b.name] = b
	tc.allBindings = append(tc.allBindings, b)
	tc.bindingByID[b.id] = b
	if fn := tc.currentFn(); fn != nil {
		if fn.bindingIDs == nil {
			fn.bindingIDs = make(map[int]bool)
		}
		fn.bindingIDs[b.id] = true
	}
	if b.isDerived {
		s.derivedLocals = append(s.derivedLocals, b)
		var effNT *NamedType
		if dh, ok := Prune(b.typ).(*DerivedHandleType); ok && dh.Effect != nil {
			effNT = dh.Effect
		} else if nt, ok := Prune(b.typ).(*NamedType); ok && nt.Kind == SymEffect {
			effNT = nt
		} else if b.derivedEffName != "" {
			effNT = &NamedType{Module: b.derivedEffMod, Name: b.derivedEffName, Kind: SymEffect}
		}
		if effNT != nil {
			if tc.mod.UsesTargets == nil {
				tc.mod.UsesTargets = make(map[int]*NamedType)
			}
			tc.mod.UsesTargets[b.id] = effNT
		}
	}
	if b.isModeBEffect {
		if nt, ok := Prune(b.typ).(*NamedType); ok && nt.Kind == SymEffect {
			if tc.mod.UsesTargets == nil {
				tc.mod.UsesTargets = make(map[int]*NamedType)
			}
			tc.mod.UsesTargets[b.id] = nt
		}
	}
}

func bindUsesIDsInRow(row *EffectRow, paramIDs map[string]int) *EffectRow {
	if row == nil || len(row.Atoms) == 0 || len(paramIDs) == 0 {
		return row
	}
	out := make([]EffectAtom, len(row.Atoms))
	changed := false
	for i, a := range row.Atoms {
		if a.Kind == AtomUses && a.BindingID == 0 {
			if id, ok := paramIDs[a.Name]; ok && id != 0 {
				a.BindingID = id
				changed = true
			}
		}
		out[i] = a
	}
	if !changed {
		return row
	}
	return NewEffectRow(out...)
}

func (tc *typeChecker) isProvenanceDerivedFrom(prov *EffectRow, effMod, effName string) bool {
	if prov == nil || prov.IsEmpty() {
		return false
	}
	visited := make(map[int]bool)
	return tc.isProvenanceDerivedFromRec(prov, effMod, effName, visited)
}

func (tc *typeChecker) isProvenanceDerivedFromRec(prov *EffectRow, effMod, effName string, visited map[int]bool) bool {
	if prov == nil || len(prov.Atoms) == 0 {
		return false
	}
	for _, a := range prov.Atoms {
		switch a.Kind {
		case AtomNamed:
			if a.Module != effMod || a.Name != effName {
				return false
			}
		case AtomUses:
			if a.BindingID == 0 || visited[a.BindingID] {
				return false
			}
			b, ok := tc.bindingByID[a.BindingID]
			if !ok || b == nil || !b.isDerived || b.isModeBEffect {
				return false
			}
			visited[a.BindingID] = true
			okRec := tc.isProvenanceDerivedFromRec(b.provenance, effMod, effName, visited)
			delete(visited, a.BindingID)
			if !okRec {
				return false
			}
		default:
			return false
		}
	}
	return true
}

func (tc *typeChecker) lookupLocal(name string) *localBinding {
	for i := len(tc.scopes) - 1; i >= 0; i-- {
		if b, ok := tc.scopes[i].bindings[name]; ok {
			return b
		}
	}
	return nil
}

func (tc *typeChecker) pushFn(ctx *fnContext) {
	tc.fnStack = append(tc.fnStack, ctx)
}

func (tc *typeChecker) popFn() {
	if len(tc.fnStack) > 0 {
		tc.fnStack = tc.fnStack[:len(tc.fnStack)-1]
	}
}

func (tc *typeChecker) currentFn() *fnContext {
	if len(tc.fnStack) == 0 {
		return nil
	}
	return tc.fnStack[len(tc.fnStack)-1]
}

func (tc *typeChecker) currentEnclosingFnName() string {
	for i := len(tc.fnStack) - 1; i >= 0; i-- {
		if tc.fnStack[i].name != "" {
			return tc.fnStack[i].name
		}
	}
	return "<top-level>"
}

func (tc *typeChecker) currentTypeParamMap() map[string]*TypeParamInfo {
	for i := len(tc.fnStack) - 1; i >= 0; i-- {
		if tc.fnStack[i].hasTypeParamScope {
			return tc.fnStack[i].typeParams
		}
	}
	return nil
}

func (tc *typeChecker) isEffectActive(effMod, effName string) bool {
	for i := len(tc.activeWith) - 1; i >= 0; i-- {
		if tc.activeWith[i].effMod == effMod && tc.activeWith[i].effName == effName {
			return true
		}
	}
	for i := len(tc.fnStack) - 1; i >= 0; i-- {
		fn := tc.fnStack[i]
		if fn.declaredEffects != nil && fn.declaredEffects.ContainsNamed(effMod, effName) {
			return true
		}
		if !fn.isClosure {
			break
		}
	}
	return false
}

// -----------------------------------------------------------------------------
// Inference Variables & Unification
// -----------------------------------------------------------------------------

func (tc *typeChecker) freshInferVar() *InferVar {
	tc.nextInferID++
	return &InferVar{ID: tc.nextInferID}
}

func (tc *typeChecker) freshIntLitVar(info *intLitInfo) *InferVar {
	iv := tc.freshInferVar()
	tc.intLits[iv.ID] = info
	tc.intLitVars[iv.ID] = iv
	tc.intLitOrder = append(tc.intLitOrder, iv.ID)
	return iv
}

func (tc *typeChecker) parseIntLitInfo(raw string, negative bool, span cst.Span) *intLitInfo {
	disp := raw
	if negative {
		disp = "-" + raw
	}
	bigVal, parsed := cst.ParseIntLitValue(raw, negative)
	var val int64
	okInt64 := false
	okInt32 := false
	if parsed && bigVal != nil && bigVal.IsInt64() {
		val = bigVal.Int64()
		okInt64 = true
		okInt32 = val >= math.MinInt32 && val <= math.MaxInt32
	}
	info := &intLitInfo{
		raw:      disp,
		negative: negative,
		val:      val,
		okInt64:  okInt64,
		okInt32:  okInt32,
		span:     span,
	}
	if !parsed {
		// Malformed numeric literal already diagnosed by lexer.
		info.reported = true
	} else if !info.okInt64 {
		tc.errorf(span, "SHR-TYPE-INT-OVERFLOW", "integer literal %s overflows 64-bit signed integer range", disp)
		info.reported = true
	}
	return info
}

func (tc *typeChecker) resolveIntLitTo(iv *InferVar, info *intLitInfo, target *PrimType) bool {
	if target.Kind != PrimInt32 && target.Kind != PrimInt64 {
		return false
	}
	if target.Kind == PrimInt32 && info.okInt64 && !info.okInt32 && !info.reported {
		tc.errorf(info.span, "SHR-TYPE-INT-OVERFLOW",
			"integer literal %s overflows `Int32` (range %d..%d)", info.raw, math.MinInt32, math.MaxInt32)
		info.reported = true
	}
	iv.Resolved = target
	return true
}

func (tc *typeChecker) defaultIntLitIfNeeded(t Type) Type {
	p := Prune(t)
	iv, ok := p.(*InferVar)
	if !ok {
		return p
	}
	info := tc.intLits[iv.ID]
	if info == nil {
		return p
	}
	if info.okInt32 {
		iv.Resolved = TypeInt32
		return TypeInt32
	}
	iv.Resolved = TypeInt64
	return TypeInt64
}

func (tc *typeChecker) occursIn(iv *InferVar, t Type) bool {
	p := Prune(t)
	switch v := p.(type) {
	case *InferVar:
		return v.ID == iv.ID
	case *NamedType:
		for _, a := range v.Args {
			if tc.occursIn(iv, a) {
				return true
			}
		}
	case *FnType:
		for _, fp := range v.Params {
			if tc.occursIn(iv, fp.Type) {
				return true
			}
		}
		return tc.occursIn(iv, v.Return)
	}
	return false
}

func (tc *typeChecker) unify(a, b Type) bool {
	a = Prune(a)
	b = Prune(b)
	if a == nil || b == nil {
		return true
	}
	if IsErrorType(a) || IsErrorType(b) {
		return true
	}
	if isNeverType(a) || isNeverType(b) {
		return true
	}
	if a == b {
		return true
	}

	// InferVar handling (including polymorphic integer literals).
	if aiv, ok := a.(*InferVar); ok {
		if biv, bok := b.(*InferVar); bok {
			if aiv.ID == biv.ID {
				return true
			}
			aInfo := tc.intLits[aiv.ID]
			bInfo := tc.intLits[biv.ID]
			if aInfo != nil && bInfo != nil {
				// Merge integer literal constraints: require intersection of Int32 fitness.
				merged := &intLitInfo{
					raw:     aInfo.raw,
					okInt64: aInfo.okInt64 && bInfo.okInt64,
					okInt32: aInfo.okInt32 && bInfo.okInt32,
					span:    aInfo.span,
				}
				tc.intLits[biv.ID] = merged
				aiv.Resolved = biv
				return true
			}
			if aInfo != nil {
				biv.Resolved = aiv
				return true
			}
			aiv.Resolved = biv
			return true
		}
		if aInfo := tc.intLits[aiv.ID]; aInfo != nil {
			if bp, ok := b.(*PrimType); ok {
				return tc.resolveIntLitTo(aiv, aInfo, bp)
			}
			return false
		}
		if tc.occursIn(aiv, b) {
			return false
		}
		aiv.Resolved = b
		return true
	}

	if _, ok := b.(*InferVar); ok {
		return tc.unify(b, a)
	}

	switch av := a.(type) {
	case *PrimType:
		bv, ok := b.(*PrimType)
		return ok && av.Kind == bv.Kind

	case *TypeParamType:
		bv, ok := b.(*TypeParamType)
		return ok && av.Name == bv.Name

	case *NamedType:
		bv, ok := b.(*NamedType)
		if !ok {
			// Allow DerivedHandleType to unify with its Effect NamedType when passed to Mode B param.
			if bd, ok := b.(*DerivedHandleType); ok && av.Kind == SymEffect && bd.Effect != nil {
				return av.Module == bd.Effect.Module && av.Name == bd.Effect.Name
			}
			return false
		}
		if av.Module != bv.Module || av.Name != bv.Name || len(av.Args) != len(bv.Args) {
			return false
		}
		for i := range av.Args {
			if !tc.unify(av.Args[i], bv.Args[i]) {
				return false
			}
		}
		return true

	case *DerivedHandleType:
		switch bv := b.(type) {
		case *DerivedHandleType:
			return av.Equal(bv)
		case *NamedType:
			if bv.Kind == SymEffect && av.Effect != nil {
				return bv.Module == av.Effect.Module && bv.Name == av.Effect.Name
			}
		}
		return false

	case *FnType:
		bv, ok := b.(*FnType)
		if !ok || len(av.Params) != len(bv.Params) {
			return false
		}
		for i := range av.Params {
			if av.Params[i].Mutable != bv.Params[i].Mutable {
				return false
			}
			if !tc.unify(av.Params[i].Type, bv.Params[i].Type) {
				return false
			}
		}
		if !tc.unify(av.Return, bv.Return) {
			return false
		}
		return av.Effects.Equal(bv.Effects)
	}

	return false
}

// -----------------------------------------------------------------------------
// Directional Subtyping (Function Effects, Row Vars) & Branch Type Joins
// -----------------------------------------------------------------------------

// deferredEffRowCheck records an effect-row subtyping check that referenced
// callee fresh row variables in a contravariant (or non-binding) position and
// must be verified once all call arguments have bound rowCtx.bindings.
type deferredEffRowCheck struct {
	actualEff   *EffectRow
	expectedEff *EffectRow
	invariant   bool
	span        cst.Span
}

// rowBindCtx carries call-site fresh effect row variable binding state.
// Only row variables in freshVars may be captured into bindings; any foreign row
// variables from the caller are treated as opaque fixed effect atoms.
type rowBindCtx struct {
	bindings          map[string]*EffectRow
	freshVars         map[string]bool
	freshVarOrder     []string
	lockedVars        map[string]bool
	boundIVs          []*InferVar
	deferredEffChecks []deferredEffRowCheck
}

func rowContainsAnyFreshVar(row *EffectRow, freshVars map[string]bool) bool {
	if row == nil || len(row.Atoms) == 0 || len(freshVars) == 0 {
		return false
	}
	for _, a := range row.Atoms {
		if a.Kind == AtomRowVar && freshVars[a.Name] {
			return true
		}
	}
	return false
}

func isCovariantNamedType(nt *NamedType) bool {
	if nt == nil || nt.Module != "" {
		return false
	}
	switch nt.Name {
	case "List", "MapEntry", "Option", "Result", "Range", "Task":
		return true
	default:
		return false
	}
}

func displayRowVarName(name string) string {
	if strings.HasPrefix(name, "$row#") {
		if idx := strings.IndexByte(name, ':'); idx >= 0 {
			return name[idx+1:]
		}
	}
	return name
}

func displayEffectRow(row *EffectRow) string {
	if row == nil || len(row.Atoms) == 0 {
		return "{}"
	}
	var b strings.Builder
	b.WriteString("{ ")
	for i, atom := range row.Atoms {
		if i > 0 {
			b.WriteString(", ")
		}
		if atom.Kind == AtomRowVar {
			b.WriteString(displayRowVarName(atom.Name))
		} else {
			b.WriteString(atom.String())
		}
	}
	b.WriteString(" }")
	return b.String()
}

func renameRowVarsInEffectRow(row *EffectRow, rowRename map[string]string) *EffectRow {
	if row == nil || len(row.Atoms) == 0 || len(rowRename) == 0 {
		return row
	}
	atoms := make([]EffectAtom, len(row.Atoms))
	changed := false
	for i, a := range row.Atoms {
		if a.Kind == AtomRowVar {
			if next, ok := rowRename[a.Name]; ok && next != a.Name {
				atoms[i] = RowVarAtom(next)
				changed = true
				continue
			}
		}
		atoms[i] = a
	}
	if !changed {
		return row
	}
	return NewEffectRow(atoms...)
}

func typeContainsAnyRowVar(t Type, rowVars map[string]bool) bool {
	if t == nil || len(rowVars) == 0 {
		return false
	}
	switch v := Prune(t).(type) {
	case *NamedType:
		for _, a := range v.Args {
			if typeContainsAnyRowVar(a, rowVars) {
				return true
			}
		}
	case *FnType:
		if v.Effects != nil {
			for _, a := range v.Effects.Atoms {
				if a.Kind == AtomRowVar && rowVars[a.Name] {
					return true
				}
			}
		}
		for _, p := range v.Params {
			if typeContainsAnyRowVar(p.Type, rowVars) {
				return true
			}
		}
		return typeContainsAnyRowVar(v.Return, rowVars)
	}
	return false
}

// checkSubtype checks whether `actual <: expected` with contravariant function
// parameters, covariant function return types, and covariant function effect rows.
// When invariant is true, both directions are enforced (required for `mut` arguments,
// `mut self` receivers, actors, Map/Set, and user-defined generic types).
// When rowCtx != nil, only fresh callee row variables in rowCtx.freshVars are bound.
// Returns (ok, effectDiagReported). When ok is false and effectDiagReported is true,
// an effect diagnostic (SHR-EFFECT-UNDECLARED / SHR-EFFECT-ROW-SUSPENDS) was already
// emitted so callers should not emit a redundant SHR-TYPE-MISMATCH.
func (tc *typeChecker) checkSubtype(actual, expected Type, rowCtx *rowBindCtx, invariant bool, span cst.Span) (bool, bool) {
	return tc.checkSubtypeInternal(actual, expected, rowCtx, invariant, true, span)
}

func (tc *typeChecker) checkSubtypeInternal(actual, expected Type, rowCtx *rowBindCtx, invariant bool, allowRowBind bool, span cst.Span) (bool, bool) {
	actual = Prune(actual)
	expected = Prune(expected)
	if actual == nil || expected == nil {
		return true, false
	}
	if IsErrorType(actual) || IsErrorType(expected) {
		return true, false
	}
	if isNeverType(actual) || isNeverType(expected) {
		return true, false
	}
	if actual == expected {
		return true, false
	}

	// InferVar handling (including polymorphic integer literals & occurs check).
	if aiv, ok := actual.(*InferVar); ok {
		if biv, bok := expected.(*InferVar); bok {
			return tc.unify(aiv, biv), false
		}
		if aInfo := tc.intLits[aiv.ID]; aInfo != nil {
			if bp, ok := expected.(*PrimType); ok {
				return tc.resolveIntLitTo(aiv, aInfo, bp), false
			}
			return false, false
		}
		if tc.occursIn(aiv, expected) {
			return false, false
		}
		aiv.Resolved = expected
		if rowCtx != nil && len(rowCtx.freshVars) > 0 && typeContainsAnyRowVar(expected, rowCtx.freshVars) {
			rowCtx.boundIVs = append(rowCtx.boundIVs, aiv)
		}
		return true, false
	}
	if biv, ok := expected.(*InferVar); ok {
		if bInfo := tc.intLits[biv.ID]; bInfo != nil {
			if ap, ok := actual.(*PrimType); ok {
				return tc.resolveIntLitTo(biv, bInfo, ap), false
			}
			return false, false
		}
		if tc.occursIn(biv, actual) {
			return false, false
		}
		biv.Resolved = actual
		if rowCtx != nil && len(rowCtx.freshVars) > 0 && typeContainsAnyRowVar(actual, rowCtx.freshVars) {
			rowCtx.boundIVs = append(rowCtx.boundIVs, biv)
		}
		return true, false
	}

	switch av := actual.(type) {
	case *PrimType:
		bv, ok := expected.(*PrimType)
		return ok && av.Kind == bv.Kind, false

	case *TypeParamType:
		bv, ok := expected.(*TypeParamType)
		return ok && av.Name == bv.Name, false

	case *NamedType:
		bv, ok := expected.(*NamedType)
		if !ok {
			if bd, ok := expected.(*DerivedHandleType); ok && av.Kind == SymEffect && bd.Effect != nil {
				return av.Module == bd.Effect.Module && av.Name == bd.Effect.Name, false
			}
			return false, false
		}
		if av.Module != bv.Module || av.Name != bv.Name || len(av.Args) != len(bv.Args) {
			return false, false
		}
		argInvariant := invariant || !isCovariantNamedType(av)
		for i := range av.Args {
			if ok, rep := tc.checkSubtypeInternal(av.Args[i], bv.Args[i], rowCtx, argInvariant, allowRowBind, span); !ok {
				return false, rep
			}
		}
		return true, false

	case *DerivedHandleType:
		switch bv := expected.(type) {
		case *DerivedHandleType:
			return av.Equal(bv), false
		case *NamedType:
			if bv.Kind == SymEffect && av.Effect != nil {
				return bv.Module == av.Effect.Module && bv.Name == av.Effect.Name, false
			}
		}
		return false, false

	case *FnType:
		bv, ok := expected.(*FnType)
		if !ok || len(av.Params) != len(bv.Params) {
			return false, false
		}
		for i := range av.Params {
			if av.Params[i].Mutable != bv.Params[i].Mutable {
				return false, false
			}
			if invariant || av.Params[i].Mutable {
				if ok, rep := tc.checkSubtypeInternal(av.Params[i].Type, bv.Params[i].Type, rowCtx, true, allowRowBind, span); !ok {
					return false, rep
				}
			} else {
				// Function parameters are contravariant: expected.Param <: actual.Param.
				// Pass rowCtx with allowRowBind=false so type params unify immediately while
				// any callee fresh row variables in contravariant effect rows are deferred
				// until all call arguments have finished binding rowCtx.
				if ok, rep := tc.checkSubtypeInternal(bv.Params[i].Type, av.Params[i].Type, rowCtx, false, false, span); !ok {
					return false, rep
				}
			}
		}
		// Return type is covariant (or invariant when invariant == true).
		if ok, rep := tc.checkSubtypeInternal(av.Return, bv.Return, rowCtx, invariant, allowRowBind, span); !ok {
			return false, rep
		}
		// Effect row is covariant (or exact when invariant == true).
		if okEff, repEff := tc.checkEffectRowSubtype(av.Effects, bv.Effects, rowCtx, invariant, allowRowBind, span); !okEff {
			return false, repEff
		}
		return true, false
	}

	return false, false
}

func (tc *typeChecker) checkEffectRowSubtype(
	actualEff *EffectRow,
	expectedEff *EffectRow,
	rowCtx *rowBindCtx,
	invariant bool,
	allowRowBind bool,
	span cst.Span,
) (bool, bool) {
	if actualEff == nil {
		actualEff = EmptyEffectRow()
	}
	if expectedEff == nil {
		expectedEff = EmptyEffectRow()
	}

	// Reflexive equality (including identical callee fresh row vars `$row#N:E == $row#N:E`)
	// always holds without introducing self-bindings.
	if actualEff.Equal(expectedEff) {
		return true, false
	}

	// In contravariant / read-only position, defer any check referencing callee fresh
	// row variables until all call arguments have finished binding rowCtx.
	if rowCtx != nil && !allowRowBind &&
		(rowContainsAnyFreshVar(actualEff, rowCtx.freshVars) || rowContainsAnyFreshVar(expectedEff, rowCtx.freshVars)) {
		rowCtx.deferredEffChecks = append(rowCtx.deferredEffChecks, deferredEffRowCheck{
			actualEff:   actualEff.Clone(),
			expectedEff: expectedEff.Clone(),
			invariant:   invariant,
			span:        span,
		})
		return true, false
	}

	var bindableRowVars []string
	var fixedAtoms []EffectAtom
	for _, a := range expectedEff.Atoms {
		if a.Kind == AtomRowVar && rowCtx != nil && allowRowBind && rowCtx.freshVars[a.Name] {
			bindableRowVars = append(bindableRowVars, a.Name)
		} else {
			fixedAtoms = append(fixedAtoms, a)
		}
	}
	fixedRow := NewEffectRow(fixedAtoms...)

	if len(bindableRowVars) == 0 {
		// If actualEff mentions a callee fresh row var (e.g. CPS callback calling a
		// row-polymorphic parameter inside a pure-annotated callback), defer until
		// rowCtx.bindings resolves the callee fresh row var.
		if rowCtx != nil && rowContainsAnyFreshVar(actualEff, rowCtx.freshVars) {
			rowCtx.deferredEffChecks = append(rowCtx.deferredEffChecks, deferredEffRowCheck{
				actualEff:   actualEff.Clone(),
				expectedEff: expectedEff.Clone(),
				invariant:   invariant,
				span:        span,
			})
			return true, false
		}
		if !actualEff.IsSubsetOf(fixedRow) {
			extra := actualEff.Subtract(fixedRow)
			tc.errorf(span, "SHR-EFFECT-UNDECLARED",
				"function value has effect(s) %s not permitted by expected effect row %s",
				displayEffectRow(extra), displayEffectRow(expectedEff))
			return false, true
		}
		if invariant && !fixedRow.IsSubsetOf(actualEff) {
			return false, false
		}
		return true, false
	}

	// Row-polymorphic expected effect row (`effects { F..., E }`):
	// Row variable NEVER binds `suspends` (00_language_spec.md section 4.3).
	if actualEff.ContainsSuspends() && !fixedRow.ContainsSuspends() {
		tc.errorf(span, "SHR-EFFECT-ROW-SUSPENDS",
			"effect row variable `%s` cannot bind `suspends`; asynchronous callback requires explicit `suspends` in parameter effect row",
			displayRowVarName(bindableRowVars[0]))
		return false, true
	}

	bindableSet := make(map[string]bool, len(bindableRowVars))
	for _, rv := range bindableRowVars {
		bindableSet[rv] = true
	}
	stripBindableSelf := func(row *EffectRow) *EffectRow {
		if row == nil || len(row.Atoms) == 0 {
			return EmptyEffectRow()
		}
		filtered := make([]EffectAtom, 0, len(row.Atoms))
		for _, a := range row.Atoms {
			if a.Kind == AtomRowVar && bindableSet[a.Name] {
				continue
			}
			filtered = append(filtered, a)
		}
		return NewEffectRow(filtered...)
	}

	if invariant {
		if !fixedRow.IsSubsetOf(actualEff) {
			return false, false
		}
		exactRemainder := stripBindableSelf(actualEff.Subtract(fixedRow))
		for _, rv := range bindableRowVars {
			if rowCtx.lockedVars[rv] {
				if existing := rowCtx.bindings[rv]; !existing.Equal(exactRemainder) {
					return false, false
				}
			} else if existing, ok := rowCtx.bindings[rv]; ok && existing != nil {
				if !existing.IsSubsetOf(exactRemainder) {
					return false, false
				}
				rowCtx.bindings[rv] = exactRemainder.Clone()
				rowCtx.lockedVars[rv] = true
			} else {
				rowCtx.bindings[rv] = exactRemainder.Clone()
				rowCtx.lockedVars[rv] = true
			}
		}
		return true, false
	}

	// Foreign row variables in actualEff remain intact in remainder; only the
	// bindable callee fresh row variables themselves are excluded so `$row#N:E`
	// never binds to itself in CPS callbacks.
	remainder := stripBindableSelf(actualEff.Subtract(fixedRow).Subtract(NewEffectRow(SuspendsAtom())))
	for _, rv := range bindableRowVars {
		if rowCtx.lockedVars[rv] {
			if existing := rowCtx.bindings[rv]; !remainder.IsSubsetOf(existing) {
				extra := remainder.Subtract(existing)
				tc.errorf(span, "SHR-EFFECT-UNDECLARED",
					"function value has effect(s) %s not permitted by expected effect row %s",
					displayEffectRow(extra), displayEffectRow(existing))
				return false, true
			}
			continue
		}
		if existing, ok := rowCtx.bindings[rv]; ok && existing != nil {
			rowCtx.bindings[rv] = existing.Union(remainder)
		} else {
			rowCtx.bindings[rv] = remainder.Clone()
		}
	}
	return true, false
}

// joinTypes computes the least upper bound of two branch types, taking the union
// of effect rows on FnType (and recursively joining NamedType args).
func (tc *typeChecker) joinTypes(a, b Type) (Type, bool) {
	a = Prune(a)
	b = Prune(b)
	if a == nil || IsErrorType(a) || isNeverType(a) {
		return b, true
	}
	if b == nil || IsErrorType(b) || isNeverType(b) {
		return a, true
	}
	if a == b {
		return a, true
	}
	if _, aiv := a.(*InferVar); aiv {
		if tc.unify(a, b) {
			return Prune(a), true
		}
		return nil, false
	}
	if _, biv := b.(*InferVar); biv {
		if tc.unify(a, b) {
			return Prune(b), true
		}
		return nil, false
	}

	switch av := a.(type) {
	case *FnType:
		bv, ok := b.(*FnType)
		if !ok || len(av.Params) != len(bv.Params) {
			return nil, false
		}
		params := make([]FnParamType, len(av.Params))
		for i := range av.Params {
			if av.Params[i].Mutable != bv.Params[i].Mutable {
				return nil, false
			}
			var pt Type
			if av.Params[i].Mutable {
				if !tc.unify(av.Params[i].Type, bv.Params[i].Type) {
					return nil, false
				}
				pt = Prune(av.Params[i].Type)
			} else {
				var ok bool
				pt, ok = tc.meetTypes(av.Params[i].Type, bv.Params[i].Type)
				if !ok {
					return nil, false
				}
			}
			params[i] = FnParamType{Name: av.Params[i].Name, Type: pt, Mutable: av.Params[i].Mutable}
		}
		ret, ok := tc.joinTypes(av.Return, bv.Return)
		if !ok {
			return nil, false
		}
		return &FnType{
			Params:  params,
			Return:  ret,
			Effects: av.Effects.Union(bv.Effects),
		}, true

	case *NamedType:
		bv, ok := b.(*NamedType)
		if !ok || av.Module != bv.Module || av.Name != bv.Name || len(av.Args) != len(bv.Args) {
			return nil, false
		}
		if len(av.Args) == 0 {
			return av, true
		}
		if !isCovariantNamedType(av) {
			if tc.unify(av, bv) {
				return Prune(av), true
			}
			return nil, false
		}
		args := make([]Type, len(av.Args))
		for i := range av.Args {
			ja, ok := tc.joinTypes(av.Args[i], bv.Args[i])
			if !ok {
				return nil, false
			}
			args[i] = ja
		}
		return &NamedType{Module: av.Module, Name: av.Name, Kind: av.Kind, Args: args}, true

	case *DerivedHandleType:
		bv, ok := b.(*DerivedHandleType)
		if !ok || av.Effect == nil || bv.Effect == nil ||
			av.Effect.Module != bv.Effect.Module || av.Effect.Name != bv.Effect.Name {
			return nil, false
		}
		pa := derivedHandleEffRow(av)
		pb := derivedHandleEffRow(bv)
		return &DerivedHandleType{
			Effect:     av.Effect,
			Provenance: pa.Union(pb),
		}, true

	default:
		if tc.unify(a, b) {
			return Prune(a), true
		}
		return nil, false
	}
}

func (tc *typeChecker) meetTypes(a, b Type) (Type, bool) {
	a = Prune(a)
	b = Prune(b)
	if a == nil || IsErrorType(a) || isNeverType(a) {
		return b, true
	}
	if b == nil || IsErrorType(b) || isNeverType(b) {
		return a, true
	}
	if a == b {
		return a, true
	}
	if _, aiv := a.(*InferVar); aiv {
		if tc.unify(a, b) {
			return Prune(a), true
		}
		return nil, false
	}
	if _, biv := b.(*InferVar); biv {
		if tc.unify(a, b) {
			return Prune(b), true
		}
		return nil, false
	}
	if av, ok := a.(*FnType); ok {
		bv, bok := b.(*FnType)
		if !bok || len(av.Params) != len(bv.Params) {
			return nil, false
		}
		params := make([]FnParamType, len(av.Params))
		for i := range av.Params {
			if av.Params[i].Mutable != bv.Params[i].Mutable {
				return nil, false
			}
			var pt Type
			if av.Params[i].Mutable {
				if !tc.unify(av.Params[i].Type, bv.Params[i].Type) {
					return nil, false
				}
				pt = Prune(av.Params[i].Type)
			} else {
				var ok bool
				pt, ok = tc.joinTypes(av.Params[i].Type, bv.Params[i].Type)
				if !ok {
					return nil, false
				}
			}
			params[i] = FnParamType{Name: av.Params[i].Name, Type: pt, Mutable: av.Params[i].Mutable}
		}
		ret, ok := tc.meetTypes(av.Return, bv.Return)
		if !ok {
			return nil, false
		}
		// Intersection of effect rows for contravariant meet.
		var inter []EffectAtom
		if av.Effects != nil && bv.Effects != nil {
			for _, atom := range av.Effects.Atoms {
				if bv.Effects.Contains(atom) {
					inter = append(inter, atom)
				}
			}
		}
		return &FnType{Params: params, Return: ret, Effects: NewEffectRow(inter...)}, true
	}
	if tc.unify(a, b) {
		return Prune(a), true
	}
	return nil, false
}

func derivedHandleEffRow(dh *DerivedHandleType) *EffectRow {
	if dh == nil {
		return EmptyEffectRow()
	}
	if dh.BindingID != 0 {
		return NewEffectRow(UsesAtomWithID(dh.LocalName, dh.BindingID))
	}
	if dh.Provenance != nil {
		return dh.Provenance.Clone()
	}
	return EmptyEffectRow()
}

func unwrapSingleExprBlock(expr cst.Expr) cst.Expr {
	for {
		expr = unwrapParenExpr(expr)
		b, ok := expr.(*cst.BlockExpr)
		if !ok || b == nil || len(b.Stmts) != 1 {
			return expr
		}
		es, ok := b.Stmts[0].(*cst.ExprStmt)
		if !ok || es == nil {
			return expr
		}
		expr = es.Expr
	}
}

func (tc *typeChecker) effectHandleProvenance(expr cst.Expr, typ Type) (*NamedType, *EffectRow, bool) {
	tp := Prune(typ)
	if dh, ok := tp.(*DerivedHandleType); ok {
		if dh.Effect == nil {
			return nil, nil, false
		}
		if dh.BindingID != 0 {
			return dh.Effect, NewEffectRow(UsesAtomWithID(dh.LocalName, dh.BindingID)), true
		}
		if dh.Provenance != nil && !dh.Provenance.IsEmpty() {
			return dh.Effect, dh.Provenance.Clone(), true
		}
		return nil, nil, false
	}
	if nt, ok := tp.(*NamedType); ok && nt.Kind == SymEffect {
		if id, ok := unwrapSingleExprBlock(expr).(*cst.IdentExpr); ok && id != nil {
			if b := tc.lookupLocal(id.Name); b != nil && b.id != 0 {
				return nt, NewEffectRow(UsesAtomWithID(b.name, b.id)), true
			}
		}
		return nil, nil, false
	}
	return nil, nil, false
}

func (tc *typeChecker) tryJoinEffectHandles(e1 cst.Expr, t1 Type, e2 cst.Expr, t2 Type) (Type, bool) {
	if !isEffectHandleType(t1) || !isEffectHandleType(t2) {
		return nil, false
	}
	eff1, prov1, ok1 := tc.effectHandleProvenance(e1, t1)
	eff2, prov2, ok2 := tc.effectHandleProvenance(e2, t2)
	if !ok1 || !ok2 || eff1 == nil || eff2 == nil {
		return nil, false
	}
	if eff1.Module != eff2.Module || eff1.Name != eff2.Name {
		return nil, false
	}
	return &DerivedHandleType{
		Effect:     eff1,
		Provenance: prov1.Union(prov2),
	}, true
}

func isEffectHandleType(t Type) bool {
	if t == nil {
		return false
	}
	switch v := Prune(t).(type) {
	case *DerivedHandleType:
		return true
	case *NamedType:
		return v.Kind == SymEffect
	default:
		return false
	}
}

func extractDerivedProvenance(t Type) *EffectRow {
	if t == nil {
		return EmptyEffectRow()
	}
	switch v := Prune(t).(type) {
	case *DerivedHandleType:
		return derivedHandleEffRow(v)
	case *NamedType:
		out := EmptyEffectRow()
		for _, a := range v.Args {
			out = out.Union(extractDerivedProvenance(a))
		}
		return out
	case *FnType:
		out := EmptyEffectRow()
		for _, p := range v.Params {
			out = out.Union(extractDerivedProvenance(p.Type))
		}
		return out.Union(extractDerivedProvenance(v.Return))
	default:
		return EmptyEffectRow()
	}
}

func typeContainsRowVar(t Type) bool {
	if t == nil {
		return false
	}
	switch v := Prune(t).(type) {
	case *NamedType:
		for _, a := range v.Args {
			if typeContainsRowVar(a) {
				return true
			}
		}
	case *FnType:
		if v.Effects != nil {
			for _, a := range v.Effects.Atoms {
				if a.Kind == AtomRowVar {
					return true
				}
			}
		}
		for _, p := range v.Params {
			if typeContainsRowVar(p.Type) {
				return true
			}
		}
		return typeContainsRowVar(v.Return)
	}
	return false
}

func typeContainsRowVarNamed(t Type, rvName string) bool {
	if t == nil {
		return false
	}
	switch v := Prune(t).(type) {
	case *NamedType:
		for _, a := range v.Args {
			if typeContainsRowVarNamed(a, rvName) {
				return true
			}
		}
	case *FnType:
		if v.Effects != nil && v.Effects.Contains(RowVarAtom(rvName)) {
			return true
		}
		for _, p := range v.Params {
			if typeContainsRowVarNamed(p.Type, rvName) {
				return true
			}
		}
		return typeContainsRowVarNamed(v.Return, rvName)
	}
	return false
}

func paramsContainRowVarNamed(params []*ParamInfo, rvName string) bool {
	for _, p := range params {
		if p != nil && typeContainsRowVarNamed(p.Type, rvName) {
			return true
		}
	}
	return false
}

func substEffectRowsInType(t Type, rowBindings map[string]*EffectRow, calleeFreshRowVars map[string]bool, usesBindings map[string]*EffectRow) Type {
	if t == nil || (len(calleeFreshRowVars) == 0 && len(usesBindings) == 0) {
		return t
	}
	p := Prune(t)
	switch v := p.(type) {
	case *NamedType:
		if len(v.Args) == 0 {
			return v
		}
		args := make([]Type, len(v.Args))
		changed := false
		for i, a := range v.Args {
			na := substEffectRowsInType(a, rowBindings, calleeFreshRowVars, usesBindings)
			args[i] = na
			if na != a {
				changed = true
			}
		}
		if !changed {
			return v
		}
		return &NamedType{Module: v.Module, Name: v.Name, Kind: v.Kind, Args: args}
	case *FnType:
		params := make([]FnParamType, len(v.Params))
		changed := false
		for i, fp := range v.Params {
			np := substEffectRowsInType(fp.Type, rowBindings, calleeFreshRowVars, usesBindings)
			params[i] = FnParamType{Name: fp.Name, Type: np, Mutable: fp.Mutable}
			if np != fp.Type {
				changed = true
			}
		}
		ret := substEffectRowsInType(v.Return, rowBindings, calleeFreshRowVars, usesBindings)
		if ret != v.Return {
			changed = true
		}
		eff := substituteEffectRow(v.Effects, rowBindings, calleeFreshRowVars, usesBindings)
		if !eff.Equal(v.Effects) {
			changed = true
		}
		if !changed {
			return v
		}
		return &FnType{Params: params, Return: ret, Effects: eff}
	default:
		return p
	}
}

func fnTypeHasUsesFromFn(t Type, fn *fnContext) bool {
	if t == nil || fn == nil || len(fn.bindingIDs) == 0 {
		return false
	}
	switch v := Prune(t).(type) {
	case *NamedType:
		for _, a := range v.Args {
			if fnTypeHasUsesFromFn(a, fn) {
				return true
			}
		}
	case *FnType:
		if v.Effects != nil {
			for _, a := range v.Effects.Atoms {
				if a.Kind == AtomUses && a.BindingID != 0 && fn.bindingIDs[a.BindingID] {
					return true
				}
			}
		}
		for _, p := range v.Params {
			if fnTypeHasUsesFromFn(p.Type, fn) {
				return true
			}
		}
		return fnTypeHasUsesFromFn(v.Return, fn)
	}
	return false
}

// -----------------------------------------------------------------------------
// Module & Top-Level Declaration Checking
// -----------------------------------------------------------------------------

func (tc *typeChecker) checkModule() {
	file := tc.mod.File
	if file == nil {
		return
	}

	for _, decl := range file.Decls {
		if decl == nil {
			continue
		}
		switch d := decl.(type) {
		case *cst.TypeDecl:
			tc.checkTypeDecl(d)
		case *cst.ConstDecl:
			tc.checkConstDecl(d)
		case *cst.EffectDecl:
			tc.checkEffectDecl(d)
		case *cst.InterfaceDecl:
			tc.checkInterfaceDecl(d)
		case *cst.ActorDecl:
			td := tc.mod.Types[d.Name]
			if td != nil && td.Span == d.Span {
				tc.checkActorDecl(d, td)
			}
		case *cst.ImplDecl:
			tc.checkImplDecl(d)
		case *cst.FnDecl:
			tc.checkTopOrMemberFnDecl(d)
		}
	}
}

func (tc *typeChecker) checkTypeDecl(d *cst.TypeDecl) {
	if d == nil || d.Where == nil {
		return
	}
	td := tc.mod.Types[d.Name]
	if td == nil || td.Span != d.Span {
		return
	}
	tpMap := buildTypeParamMap(td.TypeParams)
	tc.pushFn(&fnContext{
		name:              d.Name,
		returnType:        TypeBool,
		declaredEffects:   EmptyEffectRow(),
		inContract:        contractWhere,
		typeParams:        tpMap,
		hasTypeParamScope: true,
	})
	tc.pushScope()
	tc.bindLocal(&localBinding{
		name:    "value",
		typ:     td.InnerType,
		mutable: false,
		span:    d.Span,
	})
	tc.inContractDepth++
	wt, we := tc.checkExpr(d.Where, TypeBool)
	tc.inContractDepth--
	if !IsErrorType(wt) && !tc.unify(wt, TypeBool) {
		tc.errorf(d.Where.NodeSpan(), "SHR-CONTRACT-TYPE",
			"`where` refinement on type %q must have type `Bool`, got `%s`", d.Name, tc.displayType(wt))
	}
	if !we.IsEmpty() {
		tc.errorf(d.Where.NodeSpan(), "SHR-CONTRACT-IMPURE",
			"`where` refinement on type %q must be pure (`effects {}`), got %s", d.Name, we.String())
	}
	tc.popScope()
	tc.popFn()
}

func (tc *typeChecker) checkConstDecl(d *cst.ConstDecl) {
	if d == nil || d.Value == nil {
		return
	}
	expected, exists := tc.mod.Consts[d.Name]
	if !exists || expected == nil {
		expected = TypeError
	}
	tc.pushFn(&fnContext{
		name:            d.Name,
		returnType:      expected,
		declaredEffects: EmptyEffectRow(),
	})
	tc.pushScope()
	tc.inContractDepth++
	vt, ve := tc.checkExpr(d.Value, expected)
	tc.inContractDepth--
	if !IsErrorType(expected) && !IsErrorType(vt) {
		if ok, reported := tc.checkSubtype(vt, expected, nil, false, d.Value.NodeSpan()); !ok && !reported {
			tc.errorf(d.Value.NodeSpan(), "SHR-TYPE-MISMATCH",
				"`const %s` value has type `%s`, expected `%s`", d.Name, tc.displayType(vt), tc.displayType(expected))
		}
	}
	if !ve.IsEmpty() {
		tc.errorf(d.Value.NodeSpan(), "SHR-CONTRACT-IMPURE",
			"`const %s` initializer must be pure (`effects {}`), got %s", d.Name, ve.String())
	}
	if ContainsTask(vt) {
		tc.errorf(d.Value.NodeSpan(), "SHR-TASK-ESCAPE",
			"`const %s` cannot hold a `Task<T>`", d.Name)
	}
	if ContainsAnyEffectHandle(vt) {
		tc.errorf(d.Value.NodeSpan(), "SHR-EFFECT-TYPE-POS",
			"`const %s` cannot hold an effect handle", d.Name)
	}
	tc.popScope()
	tc.popFn()
}

func (tc *typeChecker) checkEffectDecl(d *cst.EffectDecl) {
	td := tc.mod.Types[d.Name]
	if td == nil || td.Span != d.Span {
		return
	}
	for i, op := range d.Ops {
		if op == nil || len(op.Contracts) == 0 {
			continue
		}
		var sig *FnSig
		if i < len(td.Ops) {
			sig = td.Ops[i]
		}
		if sig == nil {
			continue
		}
		tpMap := buildTypeParamMap(sig.TypeParams)
		tc.pushFn(&fnContext{
			name:              d.Name + "." + op.Name,
			returnType:        sig.Return,
			declaredEffects:   EmptyEffectRow(),
			typeParams:        tpMap,
			hasTypeParamScope: true,
		})
		tc.pushScope()
		for _, p := range sig.Params {
			if p != nil && !p.IsSelf {
				tc.bindLocal(&localBinding{name: p.Name, typ: p.Type, mutable: p.Mutable})
			}
		}
		tc.checkFnContracts(op.Contracts, sig.Return)
		if sig.HostOp != stdembed.HostOpNone {
			validateHostABIContracts(tc.prog, tc.mod, sig, op.Contracts)
		}
		tc.popScope()
		tc.popFn()
	}
}

func (tc *typeChecker) checkInterfaceDecl(d *cst.InterfaceDecl) {
	td := tc.mod.Types[d.Name]
	if td == nil || td.Span != d.Span {
		return
	}
	selfTP := &TypeParamType{Name: "Self"}
	for i, m := range d.Methods {
		if m == nil || len(m.Contracts) == 0 {
			continue
		}
		var sig *FnSig
		if i < len(td.Methods) {
			sig = td.Methods[i]
		}
		if sig == nil {
			continue
		}
		tpMap := buildTypeParamMap(td.TypeParams, sig.TypeParams)
		tc.pushFn(&fnContext{
			name:              d.Name + "." + m.Name,
			returnType:        sig.Return,
			declaredEffects:   EmptyEffectRow(),
			selfType:          selfTP,
			typeParams:        tpMap,
			hasTypeParamScope: true,
		})
		tc.pushScope()
		for _, p := range sig.Params {
			if p != nil && !p.IsSelf {
				tc.bindLocal(&localBinding{name: p.Name, typ: p.Type, mutable: p.Mutable})
			}
		}
		tc.checkFnContracts(m.Contracts, sig.Return)
		tc.popScope()
		tc.popFn()
	}
}

func (tc *typeChecker) checkImplDecl(d *cst.ImplDecl) {
	var rec *ImplRecord
	for _, r := range tc.mod.Impls {
		if r != nil && r.Decl == d {
			rec = r
			break
		}
	}
	if rec == nil || rec.Target == nil || rec.ForType == nil {
		return
	}
	targetDecl := tc.prog.LookupType(rec.Target.Module, rec.Target.Name)
	forDecl := tc.prog.LookupType(rec.ForType.Module, rec.ForType.Name)

	var actorDecl *TypeDeclInfo
	if forDecl != nil && forDecl.Kind == SymActor {
		actorDecl = forDecl
	}

	var selfType Type = rec.ForType
	if rec.ForType.Module == "" {
		if prim := lookupPrimType(rec.ForType.Name); prim != nil {
			selfType = prim
		}
	}

	for i, m := range d.Methods {
		if m == nil {
			continue
		}
		var mSig *FnSig
		if i < len(rec.Methods) {
			mSig = rec.Methods[i]
		} else {
			for _, cand := range rec.Methods {
				if cand != nil && cand.Decl == m {
					mSig = cand
					break
				}
			}
		}
		if mSig == nil {
			continue
		}

		var opSig *FnSig
		if targetDecl != nil {
			var list []*FnSig
			if targetDecl.Kind == SymEffect {
				list = targetDecl.Ops
			} else {
				list = targetDecl.Methods
			}
			for _, op := range list {
				if op != nil && op.Name == m.Name {
					opSig = op
					break
				}
			}
		}

		// For self-returning effect operations on impl E for T effects { B },
		// verify declared concrete return payload U implements E with bgImpl(E, U) ⊆ B.
		if targetDecl != nil && targetDecl.Kind == SymEffect && opSig != nil &&
			isSelfReturningEffectType(opSig.Return, targetDecl.Module, targetDecl.Name) {
			if subImpl := tc.verifySelfReturnDeclaredType(rec, targetDecl, mSig.Return, m.Span); subImpl != nil {
				tc.prog.SelfReturnImpls[mSig] = subImpl
			}
		}

		tpMap := buildTypeParamMap(mSig.TypeParams)
		if forDecl != nil {
			tpMap = buildTypeParamMap(forDecl.TypeParams, mSig.TypeParams)
		}
		declaredEff := mSig.Effects
		if declaredEff == nil {
			declaredEff = EmptyEffectRow()
		}

		ctx := &fnContext{
			name:              rec.ForType.Name + "." + mSig.Name,
			returnType:        mSig.Return,
			declaredEffects:   declaredEff,
			isExclusive:       mSig.IsExclusive,
			isActorMethod:     actorDecl != nil,
			actorDecl:         actorDecl,
			implRecord:        rec,
			implTargetDecl:    targetDecl,
			implOpSig:         opSig,
			selfType:          selfType,
			selfMutable:       false,
			typeParams:        tpMap,
			hasTypeParamScope: true,
		}
		tc.pushFn(ctx)
		tc.pushScope()
		if actorDecl != nil && actorDecl.Module == tc.mod.Path {
			for _, cp := range actorDecl.CtorParams {
				tc.bindLocal(&localBinding{
					name:        cp.Name,
					typ:         cp.Type,
					mutable:     false,
					isCtorParam: true,
				})
			}
		}
		paramBindingIDs := make(map[string]int)
		for _, p := range mSig.Params {
			if p != nil && !p.IsSelf {
				b := &localBinding{
					name:          p.Name,
					typ:           p.Type,
					mutable:       p.Mutable,
					isModeBEffect: isEffectNamedType(p.Type),
				}
				tc.bindLocal(b)
				if b.id != 0 {
					paramBindingIDs[p.Name] = b.id
				}
			}
		}
		declaredEff = bindUsesIDsInRow(declaredEff, paramBindingIDs)
		ctx.declaredEffects = declaredEff

		tc.checkFnContracts(m.Contracts, mSig.Return)
		if mSig.HostOp != stdembed.HostOpNone {
			validateHostABIContracts(tc.prog, tc.mod, mSig, m.Contracts)
		}

		if m.Body != nil {
			ctx.inContract = contractNone
			ctx.allowOld = false
			_, bodyEff := tc.checkBlockExpr(m.Body, TypeUnit, true)

			if mSig.IsExclusive {
				if !bodyEff.IsEmpty() {
					tc.errorf(m.Span, "SHR-ACTOR-EXCL-EFFECT",
						"`@exclusive` impl method `%s.%s` body must be strictly pure (`effects {}`), got %s",
						rec.ForType.Name, mSig.Name, bodyEff.String())
				}
			} else {
				tc.checkEffectSubsumption(m.Span, bodyEff, declaredEff, ctx.name)
			}

			if !isUnitOrError(mSig.Return) && !blockDefinitelyReturns(m.Body) {
				tc.errorf(m.Span, "SHR-TYPE-RETURN",
					"`impl` method `%s.%s` must return a value of type `%s` on all paths",
					rec.ForType.Name, mSig.Name, tc.displayType(mSig.Return))
			}
		}

		tc.popScope()
		tc.popFn()
	}
}

func (tc *typeChecker) verifySelfReturnDeclaredType(rec *ImplRecord, effDecl *TypeDeclInfo, ret Type, span cst.Span) *ImplRecord {
	payload := extractSelfReturnPayload(ret)
	if payload == nil || IsErrorType(payload) {
		return nil
	}
	return tc.verifyDerivedPayloadBg(rec, effDecl, payload, span)
}

func extractSelfReturnPayload(t Type) Type {
	t = Prune(t)
	if okT, _, isRes := IsResultType(t); isRes {
		return Prune(okT)
	}
	if inner, isOpt := IsOptionType(t); isOpt {
		return Prune(inner)
	}
	return t
}

func (tc *typeChecker) verifyDerivedPayloadBg(rec *ImplRecord, effDecl *TypeDeclInfo, payload Type, span cst.Span) *ImplRecord {
	payload = Prune(payload)
	if payload == nil || IsErrorType(payload) {
		return nil
	}
	if _, isIV := payload.(*InferVar); isIV {
		return nil
	}
	if dh, ok := payload.(*DerivedHandleType); ok {
		if dh.Effect != nil && dh.Effect.Module == effDecl.Module && dh.Effect.Name == effDecl.Name {
			return nil
		}
	}
	nt, ok := payload.(*NamedType)
	if !ok {
		if prim, ok := payload.(*PrimType); ok {
			nt = &NamedType{Name: prim.Kind.String(), Kind: SymBuiltin}
		} else {
			return nil
		}
	}
	if nt.Kind == SymEffect && nt.Module == effDecl.Module && nt.Name == effDecl.Name {
		return nil
	}
	subImpl := tc.prog.LookupImplForType(tc.mod, effDecl.Module, effDecl.Name, nt)
	if subImpl == nil {
		tc.errorf(span, "SHR-EFFECT-DERIVED-BG",
			"derived return type `%s` does not implement effect `%s`",
			nt.String(), effDecl.Name)
		return nil
	}
	if !subImpl.BackgroundEffects.IsSubsetOf(rec.BackgroundEffects) {
		tc.errorf(span, "SHR-EFFECT-DERIVED-BG",
			"derived handle type `%s` has background effects %s, which exceed enclosing `impl %s for %s` background effects %s",
			nt.String(), subImpl.BackgroundEffects.String(), effDecl.Name, rec.ForType.Name, rec.BackgroundEffects.String())
	}
	return subImpl
}

func (tc *typeChecker) checkTopOrMemberFnDecl(d *cst.FnDecl) {
	if d == nil {
		return
	}
	var sig *FnSig
	var selfType Type
	var selfMutable bool
	var ownerDecl *TypeDeclInfo

	if isPlainFnDecl(d) {
		sig = tc.mod.Fns[d.Name]
		if sig == nil || sig.Decl != d {
			return
		}
	} else {
		// Value method or associated function.
		for _, typeName := range tc.mod.TypeOrder {
			td := tc.mod.Types[typeName]
			if td == nil {
				continue
			}
			for _, m := range td.Methods {
				if m != nil && m.Decl == d {
					sig = m
					ownerDecl = td
					break
				}
			}
			if sig != nil {
				break
			}
		}
		if sig == nil {
			return
		}
		if sig.HasSelf && len(sig.Params) > 0 && sig.Params[0] != nil {
			selfType = sig.Params[0].Type
			selfMutable = sig.Params[0].Mutable
		}
	}

	declaredEff := sig.Effects
	if declaredEff == nil {
		declaredEff = EmptyEffectRow()
	}

	// @test rules: default effects are { suspends, stateful }; external/OS effects forbidden.
	if sig.IsTest {
		if d.Effects == nil {
			declaredEff = NewEffectRow(SuspendsAtom(), StatefulAtom())
			sig.Effects = declaredEff
		} else {
			for _, atom := range declaredEff.Atoms {
				if atom.Kind != AtomSuspends && atom.Kind != AtomStateful {
					tc.errorf(d.Effects.Span, "SHR-TEST-EFFECT",
						"`@test` function %q cannot declare external/OS effect `%s`; mock it with `with { ... }`",
						sig.Name, atom.String())
				}
			}
		}
	}

	// `pub fn main()` root effect, parameter, and type-parameter checks (00_language_spec.md section 4.4).
	if isPlainFnDecl(d) && d.Pub && d.Name == "main" {
		if len(sig.TypeParams) > 0 {
			tc.errorf(d.Span, "SHR-CHK-MAIN-UNHANDLED",
				"`pub fn main()` cannot declare type or effect-row parameters")
		}
		if len(sig.Params) > 0 {
			tc.errorf(d.Span, "SHR-CHK-MAIN-UNHANDLED",
				"`pub fn main()` cannot take parameters")
		}
		for _, atom := range declaredEff.Atoms {
			span := d.Span
			if d.Effects != nil {
				span = d.Effects.Span
			}
			switch atom.Kind {
			case AtomNamed:
				if !IsMainRootEffect(atom.Module, atom.Name) {
					tc.errorf(span, "SHR-CHK-MAIN-UNHANDLED",
						"`pub fn main()` cannot leave non-root effect `%s` unhandled; bind it with `with { %s: ... }`",
						atom.String(), atom.Name)
				}
			case AtomUses, AtomRowVar:
				tc.errorf(span, "SHR-CHK-MAIN-UNHANDLED",
					"`pub fn main()` cannot declare effect `%s`", atom.String())
			}
		}
	}

	tpMap := buildTypeParamMap(sig.TypeParams)
	fnName := sig.Name
	if ownerDecl != nil {
		fnName = ownerDecl.Name + "." + sig.Name
	}

	ctx := &fnContext{
		name:              fnName,
		returnType:        sig.Return,
		declaredEffects:   declaredEff,
		isTest:            sig.IsTest,
		selfType:          selfType,
		selfMutable:       selfMutable,
		typeParams:        tpMap,
		hasTypeParamScope: true,
	}
	tc.pushFn(ctx)
	tc.pushScope()

	paramBindingIDs := make(map[string]int)
	for _, p := range sig.Params {
		if p == nil || p.IsSelf {
			continue
		}
		b := &localBinding{
			name:          p.Name,
			typ:           p.Type,
			mutable:       p.Mutable,
			isModeBEffect: isEffectNamedType(p.Type),
		}
		tc.bindLocal(b)
		if b.id != 0 {
			paramBindingIDs[p.Name] = b.id
		}
	}
	declaredEff = bindUsesIDsInRow(declaredEff, paramBindingIDs)
	ctx.declaredEffects = declaredEff

	tc.checkFnContracts(d.Contracts, sig.Return)
	if sig.HostOp != stdembed.HostOpNone {
		validateHostABIContracts(tc.prog, tc.mod, sig, d.Contracts)
	}

	if d.Body != nil {
		ctx.inContract = contractNone
		ctx.allowOld = false
		_, bodyEff := tc.checkBlockExpr(d.Body, TypeUnit, true)
		tc.checkEffectSubsumption(d.Span, bodyEff, declaredEff, fnName)

		if !isUnitOrError(sig.Return) && !blockDefinitelyReturns(d.Body) {
			tc.errorf(d.Span, "SHR-TYPE-RETURN",
				"function %q must return a value of type `%s` on all paths",
				fnName, tc.displayType(sig.Return))
		}
	}

	tc.popScope()
	tc.popFn()
}

// -----------------------------------------------------------------------------
// Contracts (`requires`, `ensures`, `invariant`, `decreases`)
// -----------------------------------------------------------------------------

func (tc *typeChecker) checkFnContracts(contracts []*cst.ContractClause, returnType Type) {
	fn := tc.currentFn()
	if fn == nil || len(contracts) == 0 {
		return
	}
	for _, c := range contracts {
		if c == nil || c.Expr == nil {
			continue
		}
		switch c.Kind {
		case cst.ClauseRequires:
			tc.checkContractClause(c, contractRequires)
		case cst.ClauseEnsures:
			tc.pushScope()
			tc.bindLocal(&localBinding{
				name:    "result",
				typ:     returnType,
				mutable: false,
				span:    c.Span,
			})
			prevOld := fn.allowOld
			fn.allowOld = true
			tc.checkContractClause(c, contractEnsures)
			fn.allowOld = prevOld
			tc.popScope()
		case cst.ClauseInvariant:
			tc.checkContractClause(c, contractInvariant)
		case cst.ClauseDecreases:
			tc.checkContractClause(c, contractDecreases)
		}
	}
}

func (tc *typeChecker) checkContractClause(c *cst.ContractClause, kind contractCtxKind) {
	fn := tc.currentFn()
	if c == nil || c.Expr == nil || fn == nil {
		return
	}
	prevKind := fn.inContract
	fn.inContract = kind
	tc.inContractDepth++
	defer func() {
		tc.inContractDepth--
		fn.inContract = prevKind
	}()

	if kind == contractDecreases {
		t, eff := tc.checkExpr(c.Expr, nil)
		t = tc.defaultIntLitIfNeeded(t)
		if !IsErrorType(t) && !isIntPrim(t) {
			tc.errorf(c.Expr.NodeSpan(), "SHR-CONTRACT-TYPE",
				"`decreases` expression must have type `Int32` or `Int64`, got `%s`", tc.displayType(t))
		}
		if !eff.IsEmpty() {
			tc.errorf(c.Expr.NodeSpan(), "SHR-CONTRACT-IMPURE",
				"`decreases` expression must be pure (`effects {}`), got %s", eff.String())
		}
		return
	}

	t, eff := tc.checkExpr(c.Expr, TypeBool)
	if !IsErrorType(t) && !tc.unify(t, TypeBool) {
		tc.errorf(c.Expr.NodeSpan(), "SHR-CONTRACT-TYPE",
			"`%s` clause must have type `Bool`, got `%s`", c.Kind.String(), tc.displayType(t))
	}
	if !eff.IsEmpty() {
		tc.errorf(c.Expr.NodeSpan(), "SHR-CONTRACT-IMPURE",
			"`%s` clause must be pure (`effects {}`), got %s", c.Kind.String(), eff.String())
	}
}

func (tc *typeChecker) checkEffectSubsumption(span cst.Span, actual, declared *EffectRow, fnName string) {
	if actual == nil || actual.IsEmpty() {
		return
	}
	if declared == nil {
		declared = EmptyEffectRow()
	}
	if actual.IsSubsetOf(declared) {
		return
	}
	missing := actual.Subtract(declared)
	fn := tc.currentFn()
	if fn != nil && fn.isTest {
		for _, atom := range missing.Atoms {
			if atom.Kind != AtomSuspends && atom.Kind != AtomStateful {
				tc.errorf(span, "SHR-TEST-EFFECT",
					"`@test` function %q uses unhandled external/OS effect `%s`; mock it with `with { ... }`",
					fnName, atom.String())
				return
			}
		}
	}
	tc.errorf(span, "SHR-EFFECT-UNDECLARED",
		"function %q uses undeclared effect(s) %s (declared %s)",
		fnName, missing.String(), declared.String())
}

// -----------------------------------------------------------------------------
// Definite Return Analysis
// -----------------------------------------------------------------------------

func blockDefinitelyReturns(b *cst.BlockExpr) bool {
	if b == nil {
		return false
	}
	for _, stmt := range b.Stmts {
		if stmtDefinitelyReturns(stmt) {
			return true
		}
	}
	return false
}

func stmtDefinitelyReturns(stmt cst.Stmt) bool {
	switch s := stmt.(type) {
	case *cst.ReturnStmt:
		return true
	case *cst.ExprStmt:
		return exprDefinitelyReturns(s.Expr)
	default:
		return false
	}
}

func exprDefinitelyReturns(expr cst.Expr) bool {
	if expr == nil {
		return false
	}
	switch e := expr.(type) {
	case *cst.ReturnExpr:
		return true
	case *cst.ParenExpr:
		return exprDefinitelyReturns(e.Inner)
	case *cst.BlockExpr:
		return blockDefinitelyReturns(e)
	case *cst.WithExpr:
		return blockDefinitelyReturns(e.Body)
	case *cst.TaskScopeExpr:
		return blockDefinitelyReturns(e.Body)
	case *cst.IfExpr:
		return e.Else != nil && blockDefinitelyReturns(e.Then) && exprDefinitelyReturns(e.Else)
	case *cst.MatchExpr:
		if len(e.Arms) == 0 {
			return false
		}
		for _, arm := range e.Arms {
			if arm == nil || !exprDefinitelyReturns(arm.Body) {
				return false
			}
		}
		return true
	default:
		return false
	}
}

// -----------------------------------------------------------------------------
// Blocks & Statements
// -----------------------------------------------------------------------------

func (tc *typeChecker) checkBlockExpr(b *cst.BlockExpr, expected Type, isFnBody bool) (Type, *EffectRow) {
	if b == nil {
		return TypeUnit, EmptyEffectRow()
	}
	scope := tc.pushScope()
	totalEff := EmptyEffectRow()
	var resultType Type = TypeUnit

	for i, stmt := range b.Stmts {
		isLast := i == len(b.Stmts)-1
		if isLast && !isFnBody {
			if es, ok := stmt.(*cst.ExprStmt); ok && es != nil {
				t, eff := tc.checkExpr(es.Expr, expected)
				totalEff = totalEff.Union(eff)
				resultType = t
				continue
			}
		}
		stmtType, eff := tc.checkStmt(stmt)
		totalEff = totalEff.Union(eff)
		if isLast && !isFnBody {
			if isNeverType(stmtType) {
				resultType = typeNever
			} else {
				resultType = TypeUnit
			}
		}
	}

	tc.popScope()

	// Exit lexical block: resolve derived handle uses#id(local) back to provenance,
	// and forbid derived handles bound in this block from escaping as block result.
	totalEff = tc.exitScopeForDerived(scope, resultType, totalEff, !isFnBody, b.Span)

	return tc.recordExpr(b, resultType, totalEff)
}

func (tc *typeChecker) exitScopeForDerived(scope *lexScope, resultType Type, eff *EffectRow, checkEscape bool, span cst.Span) *EffectRow {
	if scope == nil {
		return eff
	}
	// Resolve in reverse declaration order so chained derived handles (tx2 from tx1)
	// unwind cleanly to their outer provenance.
	for i := len(scope.derivedLocals) - 1; i >= 0; i-- {
		dl := scope.derivedLocals[i]
		if dl == nil {
			continue
		}
		eff = replaceUsesWithProvenance(eff, dl.id, dl.provenance)
		if checkEscape && containsDerivedHandleID(resultType, dl.id) {
			tc.errorf(span, "SHR-EFFECT-DERIVED-ESCAPE",
				"derived effect handle %q cannot escape its lexical scope", dl.name)
		}
	}
	return eff
}

func replaceUsesWithProvenance(row *EffectRow, bindingID int, provenance *EffectRow) *EffectRow {
	if row == nil || bindingID == 0 {
		return row
	}
	found := false
	for _, a := range row.Atoms {
		if a.Kind == AtomUses && a.BindingID == bindingID {
			found = true
			break
		}
	}
	if !found {
		return row
	}
	out := make([]EffectAtom, 0, len(row.Atoms)+2)
	for _, a := range row.Atoms {
		if a.Kind == AtomUses && a.BindingID == bindingID {
			if provenance != nil {
				out = append(out, provenance.Atoms...)
			}
			continue
		}
		out = append(out, a)
	}
	return NewEffectRow(out...)
}

func containsDerivedHandle(t Type) bool {
	if t == nil {
		return false
	}
	switch v := Prune(t).(type) {
	case *DerivedHandleType:
		return true
	case *NamedType:
		for _, a := range v.Args {
			if containsDerivedHandle(a) {
				return true
			}
		}
	case *FnType:
		for _, p := range v.Params {
			if containsDerivedHandle(p.Type) {
				return true
			}
		}
		return containsDerivedHandle(v.Return)
	}
	return false
}

func containsDerivedHandleID(t Type, bindingID int) bool {
	if t == nil || bindingID == 0 {
		return false
	}
	switch v := Prune(t).(type) {
	case *DerivedHandleType:
		return v.BindingID == bindingID
	case *NamedType:
		for _, a := range v.Args {
			if containsDerivedHandleID(a, bindingID) {
				return true
			}
		}
	case *FnType:
		for _, p := range v.Params {
			if containsDerivedHandleID(p.Type, bindingID) {
				return true
			}
		}
		return containsDerivedHandleID(v.Return, bindingID)
	}
	return false
}

func (tc *typeChecker) checkStmt(stmt cst.Stmt) (Type, *EffectRow) {
	if stmt == nil {
		return TypeUnit, EmptyEffectRow()
	}
	switch s := stmt.(type) {
	case *cst.LetStmt:
		return TypeUnit, tc.checkLetStmt(s)
	case *cst.AssignStmt:
		return TypeUnit, tc.checkAssignStmt(s)
	case *cst.ReturnStmt:
		return typeNever, tc.checkReturn(s.Value, s.Span)
	case *cst.WhileStmt:
		return TypeUnit, tc.checkWhileStmt(s)
	case *cst.ForStmt:
		return TypeUnit, tc.checkForStmt(s)
	case *cst.AssertStmt:
		return TypeUnit, tc.checkAssertStmt(s)
	case *cst.ExprStmt:
		t, eff := tc.checkExpr(s.Expr, nil)
		if isNeverType(t) {
			return typeNever, eff
		}
		return TypeUnit, eff
	default:
		return TypeUnit, EmptyEffectRow()
	}
}

func (tc *typeChecker) checkLetStmt(s *cst.LetStmt) *EffectRow {
	var annotated Type
	if s.Type != nil {
		annotated = tc.prog.ResolveTypeInModule(tc.mod, tc.currentTypeParamMap(), s.Type)
	}

	valType, eff := tc.checkExpr(s.Value, annotated)
	finalType := valType

	if annotated != nil && !IsErrorType(annotated) {
		if !IsErrorType(valType) {
			if ok, reported := tc.checkSubtype(valType, annotated, nil, false, s.Value.NodeSpan()); !ok && !reported {
				tc.errorf(s.Value.NodeSpan(), "SHR-TYPE-MISMATCH",
					"`let` initializer has type `%s`, expected `%s`",
					tc.displayType(valType), tc.displayType(annotated))
			}
		}
		finalType = annotated
	} else {
		finalType = tc.defaultIntLitIfNeeded(valType)
	}

	finalType = tc.deepPrune(finalType)
	if s != nil {
		if _, exists := tc.prog.LetTypes[s]; !exists {
			tc.recordedLets = append(tc.recordedLets, s)
		}
		tc.prog.LetTypes[s] = finalType
		tc.recordedLetTPMaps[s] = tc.currentTypeParamMap()
	}

	// Enforce Map<K, V> / Set<T> Eq constraint on inferred local variable types
	// (deferring if type still contains unresolved InferVars).
	needDeferredEq := false
	if badT, badCont, found := ContainsMapOrSetInvalidEq(finalType, tc.prog.LookupType); found {
		tc.errorf(s.Span, "SHR-TYPE-EQ-001",
			"type `%s` does not satisfy `Eq` and cannot be used in `%s`",
			badT.String(), badCont)
	} else if containsUnresolvedTypeParamOrInfer(finalType) {
		needDeferredEq = true
	}

	// Enforce Task<T> non-escape: cannot declare Task-containing binding outside task scope.
	taskDeclReported := false
	if ContainsTask(finalType) && tc.taskScopeDepth == 0 {
		tc.errorf(s.Span, "SHR-TASK-ESCAPE",
			"binding containing `Task<T>` can only be declared inside a `task scope` block")
		taskDeclReported = true
	}

	// Handle derived / Mode B / wrapped effect handle bindings (`let tx = Db.beginTx().await?`,
	// `let r = Db.beginTx().await`, `let a = b`).
	if ContainsAnyEffectHandle(finalType) {
		if s.Mutable {
			tc.errorf(s.Span, "SHR-EFFECT-DERIVED-MUT",
				"derived effect handle cannot be bound with `let mut`")
		}
		if dh, isDerived := Prune(finalType).(*DerivedHandleType); isDerived {
			if idPat, ok := s.Pattern.(*cst.IdentPattern); ok && idPat != nil && idPat.Name != "" && idPat.Name != "_" {
				clonedDH := &DerivedHandleType{
					Effect:     dh.Effect,
					LocalName:  idPat.Name,
					Provenance: derivedHandleEffRow(dh),
				}
				b := &localBinding{
					name:           idPat.Name,
					typ:            clonedDH,
					mutable:        false,
					isDerived:      true,
					derivedEffMod:  dh.Effect.Module,
					derivedEffName: dh.Effect.Name,
					provenance:     clonedDH.Provenance.Clone(),
					span:           idPat.Span,
				}
				tc.bindLocal(b)
				clonedDH.BindingID = b.id
				return eff
			}
		} else if nt, isEff := Prune(finalType).(*NamedType); isEff && nt.Kind == SymEffect {
			if idPat, ok := s.Pattern.(*cst.IdentPattern); ok && idPat != nil && idPat.Name != "" && idPat.Name != "_" {
				_, prov, okProv := tc.effectHandleProvenance(s.Value, valType)
				if !okProv {
					tc.errorf(s.Value.NodeSpan(), "SHR-EFFECT-PROVENANCE",
						"cannot determine provenance of effect handle `%s`", nt.Name)
					prov = EmptyEffectRow()
				}
				clonedDH := &DerivedHandleType{
					Effect:     nt,
					LocalName:  idPat.Name,
					Provenance: prov.Clone(),
				}
				b := &localBinding{
					name:           idPat.Name,
					typ:            clonedDH,
					mutable:        false,
					isDerived:      true,
					derivedEffMod:  nt.Module,
					derivedEffName: nt.Name,
					provenance:     prov.Clone(),
					span:           idPat.Span,
				}
				tc.bindLocal(b)
				clonedDH.BindingID = b.id
				return eff
			}
		}
	}

	// Bind pattern variables.
	tc.bindLetPattern(s.Pattern, finalType, s.Mutable, taskDeclReported, needDeferredEq)
	return eff
}

func (tc *typeChecker) bindLetPattern(pat cst.Pattern, typ Type, mutable bool, taskDeclReported, deferredEq bool) {
	if pat == nil {
		return
	}
	switch p := pat.(type) {
	case *cst.WildcardPattern:
		// Ignore `_`.
	case *cst.IdentPattern:
		if p.Name == "" || p.Name == "_" {
			return
		}
		isDer := ContainsAnyEffectHandle(typ)
		var prov *EffectRow
		if isDer {
			prov = extractDerivedProvenance(typ)
		}
		tc.bindLocal(&localBinding{
			name:             p.Name,
			typ:              typ,
			mutable:          mutable && !isDer,
			isDerived:        isDer,
			provenance:       prov,
			taskDeclReported: taskDeclReported,
			deferredEqCheck:  deferredEq,
			span:             p.Span,
		})
	default:
		tc.bindPattern(pat, typ, mutable, nil)
	}
}

func (tc *typeChecker) checkAssignStmt(s *cst.AssignStmt) *EffectRow {
	if tc.inContractDepth > 0 {
		tc.errorf(s.Span, "SHR-CONTRACT-IMPURE",
			"contracts, assertions, and quantifiers cannot perform assignments")
	}
	targetType, targetEff := tc.checkExpr(s.Target, nil)
	valType, valEff := tc.checkExpr(s.Value, targetType)
	eff := targetEff.Union(valEff)

	if s.Op == cst.TokPlusAssign || s.Op == cst.TokMinusAssign {
		tt := tc.defaultIntLitIfNeeded(targetType)
		if !IsErrorType(tt) && !isNumericPrim(tt) {
			tc.errorf(s.Span, "SHR-TYPE-OP",
				"compound assignment `%s` requires numeric target (`Int32`, `Int64`, or `Float64`), got `%s`",
				s.Op.String(), tc.displayType(tt))
		} else if !IsErrorType(tt) && !IsErrorType(valType) && !tc.unify(valType, tt) {
			tc.errorf(s.Value.NodeSpan(), "SHR-TYPE-MISMATCH",
				"compound assignment value has type `%s`, expected `%s`",
				tc.displayType(valType), tc.displayType(tt))
		}
		tc.checkAssignTargetMutability(s.Target, s.Span)
		return eff
	}

	if !IsErrorType(targetType) && !IsErrorType(valType) {
		if ok, reported := tc.checkSubtype(valType, targetType, nil, false, s.Value.NodeSpan()); !ok && !reported {
			tc.errorf(s.Value.NodeSpan(), "SHR-TYPE-MISMATCH",
				"cannot assign value of type `%s` to target of type `%s`",
				tc.displayType(valType), tc.displayType(targetType))
		}
	}
	// Check mutability & Task<T> scope depth AFTER value unification so inferred
	// container bindings (e.g. `let mut x = None; x = Some(t)`) see their unified Task type.
	tc.checkAssignTargetMutability(s.Target, s.Span)
	return eff
}

func (tc *typeChecker) checkReturn(valExpr cst.Expr, span cst.Span) *EffectRow {
	if tc.inContractDepth > 0 {
		tc.errorf(span, "SHR-CONTRACT-IMPURE",
			"contracts, assertions, and quantifiers cannot contain `return`")
	}
	fn := tc.currentFn()
	if fn == nil {
		tc.errorf(span, "SHR-TYPE-RETURN", "`return` is only valid inside a function or closure")
		return EmptyEffectRow()
	}

	expected := fn.returnType
	if valExpr == nil {
		if !isUnitOrError(expected) {
			tc.errorf(span, "SHR-TYPE-MISMATCH",
				"`return` without value in function returning `%s`", tc.displayType(expected))
		}
		return EmptyEffectRow()
	}

	// Self-returning effect impl method: allow returning concrete U (or Ok(u)/Some(u))
	// when declared return type mentions the effect E.
	isSelfReturnImpl := fn.implRecord != nil && fn.implTargetDecl != nil &&
		fn.implTargetDecl.Kind == SymEffect && fn.implOpSig != nil &&
		isSelfReturningEffectType(fn.implOpSig.Return, fn.implTargetDecl.Module, fn.implTargetDecl.Name)

	valType, eff := tc.checkExpr(valExpr, expected)
	if ContainsTask(valType) {
		tc.errorf(valExpr.NodeSpan(), "SHR-TASK-ESCAPE",
			"`Task<T>` cannot be returned from a function or closure")
	}
	if !isSelfReturnImpl && ContainsAnyEffectHandle(valType) {
		tc.errorf(valExpr.NodeSpan(), "SHR-EFFECT-DERIVED-ESCAPE",
			"effect handle cannot be returned from a function or closure")
	}
	if fnTypeHasUsesFromFn(valType, fn) {
		tc.errorf(valExpr.NodeSpan(), "SHR-EFFECT-DERIVED-ESCAPE",
			"returned closure cannot reference local or Mode B parameter effect provenance")
	}

	if !IsErrorType(expected) && !IsErrorType(valType) {
		if isSelfReturnImpl {
			if tc.checkSelfReturnValueMatches(fn.implRecord, fn.implTargetDecl, expected, valType, valExpr, valExpr.NodeSpan()) {
				return eff
			}
		}
		if fn.inferredReturnVar != nil {
			if joined, ok := tc.joinTypes(fn.returnType, valType); ok {
				if joined != fn.inferredReturnVar {
					fn.inferredReturnVar.Resolved = joined
				}
			} else {
				tc.errorf(valExpr.NodeSpan(), "SHR-TYPE-MISMATCH",
					"`return` expression has type `%s`, expected `%s`",
					tc.displayType(valType), tc.displayType(expected))
			}
			return eff
		}
		if ok, reported := tc.checkSubtype(valType, expected, nil, false, valExpr.NodeSpan()); !ok && !reported {
			tc.errorf(valExpr.NodeSpan(), "SHR-TYPE-MISMATCH",
				"`return` expression has type `%s`, expected `%s`",
				tc.displayType(valType), tc.displayType(expected))
		}
	}
	return eff
}

func (tc *typeChecker) checkSelfReturnValueMatches(rec *ImplRecord, effDecl *TypeDeclInfo, expected, actual Type, valExpr cst.Expr, span cst.Span) bool {
	expected = Prune(expected)
	actual = Prune(actual)
	recordWrappedImpl := func(subImpl *ImplRecord) {
		if subImpl == nil || valExpr == nil {
			return
		}
		inner := unwrapParenExpr(valExpr)
		if call, isCall := inner.(*cst.CallExpr); isCall && len(call.Args) == 1 && call.Args[0] != nil {
			if res := tc.prog.CallTargets[call]; res != nil && res.Kind == CallVariant {
				tc.prog.ExprImpls[call.Args[0].Value] = subImpl
				return
			}
		}
		tc.prog.ExprImpls[valExpr] = subImpl
	}
	if expOk, expErr, isRes := IsResultType(expected); isRes {
		actOk, actErr, actRes := IsResultType(actual)
		if !actRes {
			return false
		}
		if !tc.unify(actErr, expErr) {
			return false
		}
		if isEffectNamedType(expOk) {
			recordWrappedImpl(tc.verifyDerivedPayloadBg(rec, effDecl, actOk, span))
			return true
		}
		return tc.unify(actOk, expOk)
	}
	if expInner, isOpt := IsOptionType(expected); isOpt {
		actInner, actOpt := IsOptionType(actual)
		if !actOpt {
			return false
		}
		if isEffectNamedType(expInner) {
			recordWrappedImpl(tc.verifyDerivedPayloadBg(rec, effDecl, actInner, span))
			return true
		}
		return tc.unify(actInner, expInner)
	}
	if isEffectNamedType(expected) {
		if subImpl := tc.verifyDerivedPayloadBg(rec, effDecl, actual, span); subImpl != nil && valExpr != nil {
			tc.prog.ExprImpls[valExpr] = subImpl
		}
		return true
	}
	return false
}

func (tc *typeChecker) checkWhileStmt(s *cst.WhileStmt) *EffectRow {
	condType, condEff := tc.checkExpr(s.Cond, TypeBool)
	if !IsErrorType(condType) && !tc.unify(condType, TypeBool) {
		tc.errorf(s.Cond.NodeSpan(), "SHR-TYPE-MISMATCH",
			"`while` condition must have type `Bool`, got `%s`", tc.displayType(condType))
	}
	for _, c := range s.Contracts {
		if c == nil {
			continue
		}
		if c.Kind == cst.ClauseDecreases {
			tc.checkContractClause(c, contractDecreases)
		} else {
			tc.checkContractClause(c, contractInvariant)
		}
	}
	_, bodyEff := tc.checkBlockExpr(s.Body, TypeUnit, true)
	return condEff.Union(bodyEff)
}

func (tc *typeChecker) checkForStmt(s *cst.ForStmt) *EffectRow {
	iterType, iterEff := tc.checkExpr(s.Iter, nil)
	iterPruned := Prune(iterType)
	var elemType Type = TypeError
	if elem, ok := IsRangeType(iterPruned); ok {
		elemType = tc.defaultIntLitIfNeeded(elem)
	} else if elem, ok := IsListType(iterPruned); ok {
		elemType = elem
	} else if elem, ok := IsSetType(iterPruned); ok {
		elemType = elem
	} else if k, v, ok := IsMapType(iterPruned); ok {
		elemType = namedMapEntry(k, v)
	} else if !IsErrorType(iterPruned) {
		tc.errorf(s.Iter.NodeSpan(), "SHR-TYPE-MISMATCH",
			"`for` loop iterable must have type `Range<T>`, `List<T>`, `Set<T>`, or `Map<K, V>`, got `%s`",
			tc.displayType(iterPruned))
	}

	tc.pushScope()
	tc.bindLocal(&localBinding{
		name:    s.Var,
		typ:     elemType,
		mutable: false,
		span:    s.Span,
	})
	for _, c := range s.Contracts {
		if c == nil {
			continue
		}
		if c.Kind == cst.ClauseDecreases {
			tc.checkContractClause(c, contractDecreases)
		} else {
			tc.checkContractClause(c, contractInvariant)
		}
	}
	_, bodyEff := tc.checkBlockExpr(s.Body, TypeUnit, true)
	tc.popScope()

	return iterEff.Union(bodyEff)
}

func (tc *typeChecker) checkAssertStmt(s *cst.AssertStmt) *EffectRow {
	tc.inContractDepth++
	t, eff := tc.checkExpr(s.Expr, TypeBool)
	tc.inContractDepth--
	if !IsErrorType(t) && !tc.unify(t, TypeBool) {
		tc.errorf(s.Expr.NodeSpan(), "SHR-CONTRACT-TYPE",
			"`assert` condition must have type `Bool`, got `%s`", tc.displayType(t))
	}
	fn := tc.currentFn()
	if fn != nil && fn.isTest {
		// In @test functions, asserting on synchronous actor observers (stateful) is allowed,
		// while external/suspending effects remain impure.
		for _, atom := range eff.Atoms {
			if atom.Kind != AtomStateful {
				tc.errorf(s.Expr.NodeSpan(), "SHR-CONTRACT-IMPURE",
					"`assert` expression cannot perform external or suspending effect `%s`", atom.String())
				break
			}
		}
		return eff
	}
	if !eff.IsEmpty() {
		tc.errorf(s.Expr.NodeSpan(), "SHR-CONTRACT-IMPURE",
			"`assert` expression must be pure (`effects {}`), got %s", eff.String())
	}
	return eff
}

// -----------------------------------------------------------------------------
// Expression Type & Effect Checking
// -----------------------------------------------------------------------------

func (tc *typeChecker) checkExpr(expr cst.Expr, expected Type) (Type, *EffectRow) {
	if expr == nil {
		return TypeError, EmptyEffectRow()
	}

	switch e := expr.(type) {
	case *cst.ParenExpr:
		t, eff := tc.checkExpr(e.Inner, expected)
		return tc.recordExpr(e, t, eff)

	case *cst.UnitLit:
		return tc.recordExpr(e, TypeUnit, EmptyEffectRow())

	case *cst.BoolLit:
		return tc.recordExpr(e, TypeBool, EmptyEffectRow())

	case *cst.FloatLit:
		return tc.recordExpr(e, TypeFloat64, EmptyEffectRow())

	case *cst.IntLit:
		return tc.checkIntLit(e, false, expected)

	case *cst.StringLit:
		return tc.checkStringLit(e)

	case *cst.IdentExpr:
		return tc.checkIdentExpr(e, expected)

	case *cst.SelfExpr:
		return tc.checkSelfExpr(e)

	case *cst.ListLit:
		return tc.checkListLit(e, expected)

	case *cst.StructLit:
		return tc.checkStructLit(e, expected)

	case *cst.UnaryExpr:
		return tc.checkUnaryExpr(e, expected)

	case *cst.BinaryExpr:
		return tc.checkBinaryExpr(e, expected)

	case *cst.RangeExpr:
		return tc.checkRangeExpr(e, expected)

	case *cst.IndexExpr:
		return tc.checkIndexExpr(e)

	case *cst.FieldExpr:
		return tc.checkFieldExpr(e, expected)

	case *cst.CallExpr:
		return tc.checkCallExpr(e, expected)

	case *cst.AwaitExpr:
		return tc.checkAwaitExpr(e, expected)

	case *cst.TryExpr:
		return tc.checkTryExpr(e, expected)

	case *cst.BlockExpr:
		return tc.checkBlockExpr(e, expected, false)

	case *cst.IfExpr:
		return tc.checkIfExpr(e, expected)

	case *cst.MatchExpr:
		return tc.checkMatchExpr(e, expected)

	case *cst.WithExpr:
		return tc.checkWithExpr(e, expected)

	case *cst.TaskScopeExpr:
		return tc.checkTaskScopeExpr(e, expected)

	case *cst.SpawnExpr:
		return tc.checkSpawnExpr(e, expected)

	case *cst.ClosureExpr:
		return tc.checkClosureExpr(e, expected)

	case *cst.ReturnExpr:
		eff := tc.checkReturn(e.Value, e.Span)
		return tc.recordExpr(e, typeNever, eff)

	case *cst.QuantifierExpr:
		return tc.checkQuantifierExpr(e)

	default:
		return tc.recordExpr(expr, TypeError, EmptyEffectRow())
	}
}

func (tc *typeChecker) checkIntLit(e *cst.IntLit, negative bool, expected Type) (Type, *EffectRow) {
	info := tc.parseIntLitInfo(e.Raw, negative, e.Span)
	exp := Prune(expected)
	if prim, ok := exp.(*PrimType); ok {
		if prim.Kind == PrimInt32 {
			if info.okInt64 && !info.okInt32 && !info.reported {
				tc.errorf(e.Span, "SHR-TYPE-INT-OVERFLOW",
					"integer literal %s overflows `Int32` (range %d..%d)", info.raw, math.MinInt32, math.MaxInt32)
				info.reported = true
			}
			return tc.recordExpr(e, TypeInt32, EmptyEffectRow())
		}
		if prim.Kind == PrimInt64 {
			return tc.recordExpr(e, TypeInt64, EmptyEffectRow())
		}
	}
	iv := tc.freshIntLitVar(info)
	return tc.recordExpr(e, iv, EmptyEffectRow())
}

// -----------------------------------------------------------------------------
// String Interpolation Checking
// -----------------------------------------------------------------------------

func (tc *typeChecker) checkStringLit(e *cst.StringLit) (Type, *EffectRow) {
	if !e.Multiline {
		tc.checkStringInterpolations(e)
	}
	return tc.recordExpr(e, TypeString, EmptyEffectRow())
}

func (tc *typeChecker) checkStringInterpolations(s *cst.StringLit) {
	raw := s.Raw
	if strings.HasPrefix(raw, `"`) {
		raw = raw[1:]
	}
	if strings.HasSuffix(raw, `"`) {
		raw = raw[:len(raw)-1]
	}

	var interpRefs []InterpSegmentRef
	for i := 0; i < len(raw); {
		if raw[i] == '\\' {
			if _, nextIdx, ok := cst.DecodeStringEscape(raw, i); ok {
				i = nextIdx
				continue
			}
			i += 2
			continue
		}
		if raw[i] == '$' && i+1 < len(raw) && raw[i+1] == '{' {
			i += 2
			start := i
			depth := 1
			for i < len(raw) && depth > 0 {
				if raw[i] == '\\' {
					if _, nextIdx, ok := cst.DecodeStringEscape(raw, i); ok {
						i = nextIdx
						continue
					}
					i += 2
					continue
				}
				if raw[i] == '{' {
					depth++
				} else if raw[i] == '}' {
					depth--
					if depth == 0 {
						pathExpr := strings.TrimSpace(raw[start:i])
						segRef := tc.checkInterpPath(pathExpr, s.Span)
						interpRefs = append(interpRefs, segRef)
					}
				}
				i++
			}
			continue
		}
		i++
	}
	if len(interpRefs) > 0 {
		tc.recordInterps(s, interpRefs)
	}
}

func (tc *typeChecker) checkInterpPath(pathText string, span cst.Span) InterpSegmentRef {
	segRef := InterpSegmentRef{RawPath: pathText, FinalType: TypeError}
	if pathText == "" {
		tc.errorf(span, "SHR-TYPE-INTERP", "empty string interpolation `${}`")
		return segRef
	}
	segs := strings.Split(pathText, ".")
	for _, seg := range segs {
		if !isValidIdentName(seg) {
			tc.errorf(span, "SHR-TYPE-INTERP",
				"invalid string interpolation path `${%s}` (only identifier and field paths are permitted)", pathText)
			return segRef
		}
	}

	var curType Type
	fieldStartIdx := 1
	root := segs[0]
	if root == "self" {
		fn := tc.currentFn()
		if fn == nil || fn.selfType == nil {
			tc.errorf(span, "SHR-TYPE-UNDEF", "undefined `self` in string interpolation `${%s}`", pathText)
			return segRef
		}
		tc.checkSelfCapture(span)
		segRef.RootLocal = "self"
		curType = fn.selfType
	} else if b := tc.lookupLocal(root); b != nil {
		tc.checkBindingCapture(b, span)
		segRef.RootLocal = root
		curType = b.typ
	} else if ct, ok := tc.mod.Consts[root]; ok {
		segRef.RootConst = &ResolvedRef{
			Kind:   RefConst,
			Module: tc.mod.Path,
			Name:   root,
			Type:   ct,
		}
		curType = ct
	} else if imp := tc.lookupImport(root); imp != nil {
		srcMod := tc.prog.moduleByPath[imp.SourceModule]
		if srcMod != nil {
			if ct, ok := srcMod.Consts[imp.SourceName]; ok {
				segRef.RootConst = &ResolvedRef{
					Kind:   RefConst,
					Module: srcMod.Path,
					Name:   imp.SourceName,
					Type:   ct,
				}
				curType = ct
			}
		}
	} else if len(segs) >= 2 && !tc.isRootShadowedByValue(root) && !tc.isRootShadowedByType(root) {
		for k := len(segs) - 1; k >= 1; k-- {
			modStr := strings.Join(segs[:k], ".")
			canonMod, visible, _, _ := tc.prog.ResolveVisibleModulePath(tc.mod, modStr)
			if !visible || tc.prog.moduleByPath[canonMod] != nil {
				targetMod, diags := tc.prog.CheckModuleAccess(tc.mod, modStr, span)
				tc.prog.Diagnostics = append(tc.prog.Diagnostics, diags...)
				if !visible {
					return segRef
				}
				if targetMod != nil {
					if ct, isConst := targetMod.Consts[segs[k]]; isConst {
						if targetMod != tc.mod && !tc.isConstPub(targetMod, segs[k]) {
							tc.errorf(span, "SHR-RES-VIS-001", "cannot access private constant %q in module %q", segs[k], targetMod.Path)
						}
						segRef.RootConst = &ResolvedRef{
							Kind:   RefConst,
							Module: targetMod.Path,
							Name:   segs[k],
							Type:   ct,
						}
						curType = ct
						fieldStartIdx = k + 1
						break
					}
				}
			}
		}
	}

	if curType == nil {
		tc.errorf(span, "SHR-TYPE-UNDEF", "undefined identifier %q in string interpolation `${%s}`", root, pathText)
		return segRef
	}

	for i := fieldStartIdx; i < len(segs); i++ {
		fieldName := segs[i]
		isSelfRoot := root == "self" && i == 1
		ft, fref := tc.resolveFieldOnTypeWithRef(curType, fieldName, isSelfRoot, span)
		if ft == nil {
			segRef.FinalType = TypeError
			return segRef
		}
		if fref != nil {
			segRef.FieldRefs = append(segRef.FieldRefs, fref)
		}
		curType = ft
	}

	curType = tc.deepPrune(curType)
	segRef.FinalType = curType
	if IsErrorType(curType) {
		return segRef
	}
	if !isPrintableInterpType(curType) {
		tc.errorf(span, "SHR-TYPE-INTERP",
			"cannot interpolate value of type `%s` in `${%s}`", curType.String(), pathText)
	}
	return segRef
}

func isPrintableInterpType(t Type) bool {
	p := Prune(t)
	if p == nil || IsErrorType(p) {
		return true
	}
	if ContainsTask(p) {
		return false
	}
	switch v := p.(type) {
	case *PrimType:
		return v.Kind != PrimUnit
	case *FnType, *DerivedHandleType:
		return false
	case *NamedType:
		if v.Kind == SymEffect || v.Kind == SymInterface {
			return false
		}
		return true
	case *TypeParamType, *InferVar:
		return true
	default:
		return false
	}
}

func isValidIdentName(s string) bool {
	if s == "" {
		return false
	}
	for i := 0; i < len(s); i++ {
		c := s[i]
		isAlpha := (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_'
		isDigit := c >= '0' && c <= '9'
		if i == 0 && !isAlpha {
			return false
		}
		if !isAlpha && !isDigit {
			return false
		}
	}
	return true
}

// -----------------------------------------------------------------------------
// Identifiers, `self`, Literals, Structs
// -----------------------------------------------------------------------------

func (tc *typeChecker) lookupImport(localName string) *ImportBinding {
	for _, imp := range tc.mod.Imports {
		if imp != nil && imp.LocalName == localName {
			return imp
		}
	}
	return nil
}

func (tc *typeChecker) checkIdentExpr(e *cst.IdentExpr, expected Type) (Type, *EffectRow) {
	// 1. Local lexical binding.
	if b := tc.lookupLocal(e.Name); b != nil {
		tc.checkBindingCapture(b, e.Span)
		if b.isCtorParam {
			if actorDecl := tc.enclosingActorDecl(); actorDecl != nil {
				tc.recordRef(e, &ResolvedRef{
					Kind:     RefActorCtorParam,
					Module:   actorDecl.Module,
					TypeName: actorDecl.Name,
					Name:     b.name,
					Type:     b.typ,
				})
			}
		}
		return tc.recordExpr(e, b.typ, EmptyEffectRow())
	}

	// 2. Module constant.
	if ct, ok := tc.mod.Consts[e.Name]; ok {
		tc.recordRef(e, &ResolvedRef{
			Kind:   RefConst,
			Module: tc.mod.Path,
			Name:   e.Name,
			Type:   ct,
		})
		return tc.recordExpr(e, ct, EmptyEffectRow())
	}

	// 3. Module top-level function as a first-class value.
	if fnSig, ok := tc.mod.Fns[e.Name]; ok {
		fnType := tc.recordFnRef(e, fnSig, e.Span)
		tc.recordRef(e, &ResolvedRef{
			Kind:   RefFnValue,
			Module: tc.mod.Path,
			Name:   fnSig.Name,
			Sig:    fnSig,
			Type:   fnType,
		})
		return tc.recordExpr(e, fnType, EmptyEffectRow())
	}

	// 4. Imported symbol (const or fn).
	if imp := tc.lookupImport(e.Name); imp != nil {
		srcMod := tc.prog.moduleByPath[imp.SourceModule]
		if srcMod != nil {
			if ct, ok := srcMod.Consts[imp.SourceName]; ok {
				tc.recordRef(e, &ResolvedRef{
					Kind:   RefConst,
					Module: srcMod.Path,
					Name:   imp.SourceName,
					Type:   ct,
				})
				return tc.recordExpr(e, ct, EmptyEffectRow())
			}
			if fnSig, ok := srcMod.Fns[imp.SourceName]; ok {
				fnType := tc.recordFnRef(e, fnSig, e.Span)
				tc.recordRef(e, &ResolvedRef{
					Kind:   RefFnValue,
					Module: srcMod.Path,
					Name:   fnSig.Name,
					Sig:    fnSig,
					Type:   fnType,
				})
				return tc.recordExpr(e, fnType, EmptyEffectRow())
			}
		}
	}

	// 5. Prelude 0-argument variant (`None`).
	if enumTD, variant, ok := LookupPreludeVariant(e.Name); ok {
		if len(variant.Payload) == 0 {
			resType := tc.instantiateEnumType(enumTD)
			if expected != nil {
				tc.unify(resType, expected)
			}
			tc.recordRef(e, &ResolvedRef{
				Kind:     RefEnumUnit,
				Module:   enumTD.Module,
				TypeName: enumTD.Name,
				Name:     variant.Name,
				Type:     resType,
			})
			return tc.recordExpr(e, resType, EmptyEffectRow())
		}
		tc.errorf(e.Span, "SHR-CALL-ARITY",
			"variant `%s` requires %d argument(s)", variant.Name, len(variant.Payload))
		return tc.recordExpr(e, TypeError, EmptyEffectRow())
	}

	tc.errorf(e.Span, "SHR-TYPE-UNDEF", "undefined identifier %q", e.Name)
	return tc.recordExpr(e, TypeError, EmptyEffectRow())
}

func (tc *typeChecker) recordFnRef(e cst.Expr, sig *FnSig, span cst.Span) *FnType {
	if sig != nil && sig.IsTest {
		tc.errorf(span, "SHR-TEST-CALL",
			"`@test` function %q cannot be referenced as a function value (`@test` functions are test-runner entrypoints only)", sig.Name)
	}
	subst := tc.freshSubstForTypeParams(sig.TypeParams)
	tc.checkTypeParamBounds(sig.TypeParams, subst, span)
	typeInsts := tc.typeArgsFromSubst(sig.TypeParams, subst)

	if e != nil && sig != nil {
		if _, exists := tc.prog.FnRefSigs[e]; !exists {
			tc.recordedFnRefs = append(tc.recordedFnRefs, e)
		}
		tc.prog.FnRefSigs[e] = sig
		if len(typeInsts) > 0 {
			tc.prog.FnRefTypeInsts[e] = typeInsts
		}
		tc.recordFnRefRowInsts(e, sig)
		tc.recordedFnRefCtx[e] = &fnRefFinalizeInfo{
			sig:   sig,
			tpMap: tc.currentTypeParamMap(),
		}
	}

	params := make([]FnParamType, 0, len(sig.Params))
	for _, p := range sig.Params {
		if p != nil && !p.IsSelf {
			params = append(params, FnParamType{
				Name:    p.Name,
				Type:    substTypeByMap(p.Type, subst),
				Mutable: p.Mutable,
			})
		}
	}
	ret := substTypeByMap(sig.Return, subst)
	eff := sig.Effects
	if eff == nil {
		eff = EmptyEffectRow()
	}
	return &FnType{Params: params, Return: ret, Effects: eff.Clone()}
}

func (tc *typeChecker) recordFnRefRowInsts(e cst.Expr, sig *FnSig) {
	if e == nil || sig == nil || len(sig.TypeParams) == 0 {
		return
	}
	var insts []RowInstantiation
	for _, tp := range sig.TypeParams {
		if tp == nil || !tp.IsEffectRow {
			continue
		}
		insts = append(insts, RowInstantiation{
			Param: tp.Name,
			Row:   NewEffectRow(RowVarAtom(tp.Name)),
		})
	}
	if len(insts) > 0 {
		if tc.prog.FnRefRowInsts == nil {
			tc.prog.FnRefRowInsts = make(map[cst.Expr][]RowInstantiation)
		}
		tc.prog.FnRefRowInsts[e] = insts
	}
}

func (tc *typeChecker) checkSelfExpr(e *cst.SelfExpr) (Type, *EffectRow) {
	fn := tc.currentFn()
	if fn == nil || fn.selfType == nil {
		tc.errorf(e.Span, "SHR-TYPE-UNDEF", "`self` is not in scope")
		return tc.recordExpr(e, TypeError, EmptyEffectRow())
	}
	tc.checkSelfCapture(e.Span)
	return tc.recordExpr(e, fn.selfType, EmptyEffectRow())
}

func (tc *typeChecker) checkListLit(e *cst.ListLit, expected Type) (Type, *EffectRow) {
	var elemHint Type
	if expected != nil {
		if et, ok := IsListType(Prune(expected)); ok {
			elemHint = et
		}
	}

	var joined Type
	totalEff := EmptyEffectRow()
	for _, item := range e.Elements {
		it, ie := tc.checkExpr(item, elemHint)
		totalEff = totalEff.Union(ie)
		if containsDerivedHandle(it) {
			tc.errorf(item.NodeSpan(), "SHR-EFFECT-DERIVED-ESCAPE",
				"derived effect handle cannot be stored in a `List`")
		} else if ContainsAnyEffectHandle(it) {
			tc.errorf(item.NodeSpan(), "SHR-EFFECT-TYPE-POS",
				"effect handle cannot be stored in a `List`")
		}
		if IsErrorType(it) {
			continue
		}
		if joined == nil {
			joined = it
		} else {
			if j, ok := tc.joinTypes(joined, it); ok {
				joined = j
			} else {
				tc.errorf(item.NodeSpan(), "SHR-TYPE-MISMATCH",
					"list element has type `%s`, expected `%s`",
					tc.displayType(it), tc.displayType(joined))
			}
		}
	}

	if joined == nil {
		if elemHint != nil && !typeContainsRowVar(elemHint) {
			joined = elemHint
		} else {
			joined = tc.freshInferVar()
		}
	}

	listType := namedList(Prune(joined))
	return tc.recordExpr(e, listType, totalEff)
}

func (tc *typeChecker) resolveTypePathDecl(path []string, span cst.Span) (*TypeDeclInfo, bool) {
	if len(path) == 0 {
		return nil, false
	}
	if len(path) == 1 {
		name := path[0]
		if td, ok := tc.mod.Types[name]; ok {
			return td, true
		}
		if imp := tc.lookupImport(name); imp != nil {
			srcMod := tc.prog.moduleByPath[imp.SourceModule]
			if srcMod != nil {
				if td, ok := srcMod.Types[imp.SourceName]; ok {
					return td, true
				}
			}
		}
		if td, ok := LookupBuiltinType(name); ok {
			return td, true
		}
		return nil, false
	}
	modPath := strings.Join(path[:len(path)-1], ".")
	symName := path[len(path)-1]
	targetMod, diags := tc.prog.CheckModuleAccess(tc.mod, modPath, span)
	tc.prog.Diagnostics = append(tc.prog.Diagnostics, diags...)
	if targetMod == nil {
		return nil, false
	}
	td, exists := targetMod.Types[symName]
	if !exists {
		return nil, false
	}
	if targetMod != tc.mod && !td.Pub {
		tc.errorf(span, "SHR-RES-VIS-001", "cannot access private type %q from module %q", symName, modPath)
	}
	return td, true
}

func (tc *typeChecker) checkStructLit(e *cst.StructLit, expected Type) (Type, *EffectRow) {
	td, ok := tc.resolveTypePathDecl(e.TypePath, e.Span)
	if !ok || td == nil {
		tc.errorf(e.Span, "SHR-TYPE-UNDEF", "unknown struct `%s`", strings.Join(e.TypePath, "."))
		return tc.recordExpr(e, TypeError, EmptyEffectRow())
	}
	if td.Kind != SymStruct {
		tc.errorf(e.Span, "SHR-TYPE-MISMATCH", "`%s` is a `%s`, not a `struct`", td.Name, td.Kind)
		return tc.recordExpr(e, TypeError, EmptyEffectRow())
	}

	// B5: Reject struct literals constructing host-opaque embedded std structs
	// (e.g. std.net.http.HttpServer) outside their defining std module.
	if td.Module != tc.mod.Path {
		if targetMod := tc.prog.CanonicalModule(td.Module); targetMod != nil && targetMod.IsEmbeddedStd() {
			if ctorName, isOpaque := embeddedStdHostOpaqueStructCtor(td.Module, td.Name); isOpaque {
				tc.errorf(e.Span, "SHR-TYPE-HOST-STRUCT",
					"cannot construct host-opaque type %s via struct literal; use %s.%s()",
					td.Name, td.Name, ctorName)
				return tc.recordExpr(e, TypeError, EmptyEffectRow())
			}
		}
	}

	subst := tc.freshSubstForTypeParams(td.TypeParams)
	args := tc.typeArgsFromSubst(td.TypeParams, subst)
	structType := &NamedType{
		Module: td.Module,
		Name:   td.Name,
		Kind:   SymStruct,
		Args:   args,
	}

	// Build expected hint substitution; avoid eagerly unifying expected args that
	// contain row variables or function types so actual closure effects flow out.
	var hintSubst map[string]Type
	if expected != nil {
		if expNT, ok := Prune(expected).(*NamedType); ok && expNT.Module == td.Module && expNT.Name == td.Name && len(expNT.Args) == len(args) {
			if typeContainsRowVar(expNT) {
				hintSubst = bindTypeParamsMap(td.TypeParams, expNT.Args)
			} else {
				tc.unify(structType, expNT)
			}
		}
	}

	isForeign := td.Module != tc.mod.Path
	fieldByName := make(map[string]*FieldInfo, len(td.Fields))
	for _, f := range td.Fields {
		if f != nil {
			fieldByName[f.Name] = f
		}
	}

	if isForeign {
		for _, f := range td.Fields {
			if f != nil && !f.Pub {
				tc.errorf(e.Span, "SHR-VIS-FIELD",
					"cannot construct struct `%s` from module %q because field %q is private",
					td.Name, td.Module, f.Name)
			}
		}
	}

	provided := make(map[string]bool, len(e.Fields))
	totalEff := EmptyEffectRow()

	for _, lf := range e.Fields {
		if lf == nil {
			continue
		}
		if provided[lf.Name] {
			continue
		}
		provided[lf.Name] = true

		fInfo, exists := fieldByName[lf.Name]
		if !exists {
			tc.errorf(lf.Span, "SHR-TYPE-STRUCT-FIELD",
				"struct `%s` has no field %q", td.Name, lf.Name)
			_, fe := tc.checkExpr(lf.Value, nil)
			totalEff = totalEff.Union(fe)
			continue
		}

		expectedFieldType := substTypeByMap(fInfo.Type, subst)
		fieldHint := expectedFieldType
		if hintSubst != nil {
			fieldHint = substTypeByMap(fInfo.Type, hintSubst)
		}
		vt, ve := tc.checkExpr(lf.Value, fieldHint)
		totalEff = totalEff.Union(ve)

		if containsDerivedHandle(vt) {
			tc.errorf(lf.Value.NodeSpan(), "SHR-EFFECT-DERIVED-ESCAPE",
				"derived effect handle cannot be stored in struct field %q", lf.Name)
		} else if ContainsAnyEffectHandle(vt) {
			tc.errorf(lf.Value.NodeSpan(), "SHR-EFFECT-TYPE-POS",
				"effect handle cannot be stored in struct field %q", lf.Name)
		}
		if ContainsTask(vt) {
			tc.errorf(lf.Value.NodeSpan(), "SHR-TASK-ESCAPE",
				"`Task<T>` cannot be stored in struct field %q", lf.Name)
		}
		if !IsErrorType(vt) && !IsErrorType(expectedFieldType) {
			if ok, reported := tc.checkSubtype(vt, expectedFieldType, nil, false, lf.Value.NodeSpan()); !ok && !reported {
				tc.errorf(lf.Value.NodeSpan(), "SHR-TYPE-MISMATCH",
					"field %q of `%s` has type `%s`, expected `%s`",
					lf.Name, td.Name, tc.displayType(vt), tc.displayType(expectedFieldType))
			}
		}
	}

	for _, f := range td.Fields {
		if f != nil && !provided[f.Name] {
			tc.errorf(e.Span, "SHR-TYPE-STRUCT-FIELD",
				"missing field %q in struct literal `%s`", f.Name, td.Name)
		}
	}

	for _, tp := range td.TypeParams {
		if tp == nil || tp.IsEffectRow {
			continue
		}
		if argT, ok := subst[tp.Name]; ok && ContainsAnyEffectHandle(argT) {
			tc.errorf(e.Span, "SHR-EFFECT-TYPE-POS",
				"effect handle cannot instantiate generic type parameter `%s` of `%s`", tp.Name, td.Name)
		}
	}

	tc.checkTypeParamBounds(td.TypeParams, subst, e.Span)
	finalStruct := tc.deepPrune(structType)
	if badT, badCont, found := ContainsMapOrSetInvalidEq(finalStruct, tc.prog.LookupType); found {
		tc.errorf(e.Span, "SHR-TYPE-EQ-001",
			"type `%s` does not satisfy `Eq` and cannot be used in `%s`",
			badT.String(), badCont)
	} else if containsUnresolvedTypeParamOrInfer(finalStruct) {
		tc.deferred = append(tc.deferred, deferredConstraint{
			kind: deferEqContainer,
			span: e.Span,
			typ:  finalStruct,
		})
	}
	return tc.recordExpr(e, finalStruct, totalEff)
}

// -----------------------------------------------------------------------------
// Operators, Ranges, Indexing, Field Access
// -----------------------------------------------------------------------------

func (tc *typeChecker) checkUnaryExpr(e *cst.UnaryExpr, expected Type) (Type, *EffectRow) {
	if e.Op == cst.TokMinus {
		// Opus L5: unary `-` folds into the integer literal ONLY for a bare *cst.IntLit
		// (not parenthesized `-(0x8000_0000)` or method call `-0x8000_0000.bitAnd(x)`).
		if intLit, ok := e.Operand.(*cst.IntLit); ok {
			t, eff := tc.checkIntLit(intLit, true, expected)
			return tc.recordExpr(e, t, eff)
		}
	}

	opType, eff := tc.checkExpr(e.Operand, expected)
	switch e.Op {
	case cst.TokBang:
		if !IsErrorType(opType) && !tc.unify(opType, TypeBool) {
			tc.errorf(e.Span, "SHR-TYPE-OP",
				"unary `!` requires `Bool`, got `%s`", tc.displayType(opType))
			return tc.recordExpr(e, TypeError, eff)
		}
		return tc.recordExpr(e, TypeBool, eff)

	case cst.TokMinus:
		opPruned := tc.defaultIntLitIfNeeded(opType)
		if !IsErrorType(opPruned) && !isNumericPrim(opPruned) {
			tc.errorf(e.Span, "SHR-TYPE-OP",
				"unary `-` requires numeric type (`Int32`, `Int64`, or `Float64`), got `%s`", tc.displayType(opPruned))
			return tc.recordExpr(e, TypeError, eff)
		}
		return tc.recordExpr(e, opPruned, eff)

	default:
		tc.errorf(e.Span, "SHR-TYPE-OP", "unsupported unary operator `%s`", e.Op.String())
		return tc.recordExpr(e, TypeError, eff)
	}
}

func (tc *typeChecker) checkBinaryExpr(e *cst.BinaryExpr, expected Type) (Type, *EffectRow) {
	// Contextual `implies`
	if e.Op == cst.TokIdent && e.OpText == "implies" {
		lt, le := tc.checkExpr(e.Left, TypeBool)
		rt, re := tc.checkExpr(e.Right, TypeBool)
		eff := le.Union(re)
		if !IsErrorType(lt) && !tc.unify(lt, TypeBool) {
			tc.errorf(e.Left.NodeSpan(), "SHR-TYPE-OP", "`implies` requires `Bool`, got `%s`", tc.displayType(lt))
		}
		if !IsErrorType(rt) && !tc.unify(rt, TypeBool) {
			tc.errorf(e.Right.NodeSpan(), "SHR-TYPE-OP", "`implies` requires `Bool`, got `%s`", tc.displayType(rt))
		}
		return tc.recordExpr(e, TypeBool, eff)
	}

	switch e.Op {
	case cst.TokAnd, cst.TokOr:
		lt, le := tc.checkExpr(e.Left, TypeBool)
		rt, re := tc.checkExpr(e.Right, TypeBool)
		eff := le.Union(re)
		if !IsErrorType(lt) && !tc.unify(lt, TypeBool) {
			tc.errorf(e.Left.NodeSpan(), "SHR-TYPE-OP", "operator `%s` requires `Bool`, got `%s`", e.Op.String(), tc.displayType(lt))
		}
		if !IsErrorType(rt) && !tc.unify(rt, TypeBool) {
			tc.errorf(e.Right.NodeSpan(), "SHR-TYPE-OP", "operator `%s` requires `Bool`, got `%s`", e.Op.String(), tc.displayType(rt))
		}
		return tc.recordExpr(e, TypeBool, eff)

	case cst.TokPlus, cst.TokMinus, cst.TokStar, cst.TokSlash, cst.TokPercent:
		var numExp Type
		if isNumericPrim(expected) {
			numExp = Prune(expected)
		}
		lt, le := tc.checkExpr(e.Left, numExp)
		rExp := numExp
		if rExp == nil && isNumericPrim(lt) {
			rExp = Prune(lt)
		}
		rt, re := tc.checkExpr(e.Right, rExp)
		eff := le.Union(re)

		if IsErrorType(lt) || IsErrorType(rt) {
			return tc.recordExpr(e, TypeError, eff)
		}
		if !tc.unify(lt, rt) {
			tc.errorf(e.Span, "SHR-TYPE-OP",
				"operator `%s` operand type mismatch: `%s` vs `%s`",
				e.Op.String(), tc.displayType(lt), tc.displayType(rt))
			return tc.recordExpr(e, TypeError, eff)
		}
		res := Prune(lt)
		if _, isIV := res.(*InferVar); isIV {
			if tc.intLits[res.(*InferVar).ID] != nil && numExp != nil {
				tc.unify(res, numExp)
				res = Prune(res)
			}
		}
		if iv, isIV := res.(*InferVar); isIV {
			if tc.intLits[iv.ID] == nil {
				tc.deferred = append(tc.deferred, deferredConstraint{
					kind: deferBinaryOp,
					op:   e.Op,
					typ:  res,
					span: e.Span,
				})
			}
		} else {
			if !isNumericPrim(res) {
				tc.errorf(e.Span, "SHR-TYPE-OP",
					"operator `%s` requires numeric operands (`Int32`, `Int64`, or `Float64`), got `%s`",
					e.Op.String(), tc.displayType(res))
				return tc.recordExpr(e, TypeError, eff)
			}
			if e.Op == cst.TokPercent && res.(*PrimType).Kind == PrimFloat64 {
				tc.errorf(e.Span, "SHR-TYPE-OP", "operator `%%` is not supported for `Float64`")
				return tc.recordExpr(e, TypeError, eff)
			}
		}
		return tc.recordExpr(e, res, eff)

	case cst.TokEq, cst.TokNeq:
		lt, le := tc.checkExpr(e.Left, nil)
		rt, re := tc.checkExpr(e.Right, lt)
		eff := le.Union(re)
		if IsErrorType(lt) || IsErrorType(rt) {
			return tc.recordExpr(e, TypeBool, eff)
		}
		if !tc.unify(lt, rt) {
			tc.errorf(e.Span, "SHR-TYPE-OP",
				"operator `%s` cannot compare incompatible types `%s` and `%s`",
				e.Op.String(), tc.displayType(lt), tc.displayType(rt))
			return tc.recordExpr(e, TypeBool, eff)
		}
		cmpType := tc.defaultIntLitIfNeeded(lt)
		if _, isIV := Prune(cmpType).(*InferVar); isIV {
			tc.deferred = append(tc.deferred, deferredConstraint{
				kind: deferBinaryOp,
				op:   e.Op,
				typ:  cmpType,
				span: e.Span,
			})
		} else if !IsErrorType(cmpType) && !SupportsEquality(cmpType, tc.prog.LookupType) {
			tc.errorf(e.Span, "SHR-TYPE-OP",
				"operator `%s` is not supported for type `%s`",
				e.Op.String(), tc.displayType(cmpType))
		}
		return tc.recordExpr(e, TypeBool, eff)

	case cst.TokLt, cst.TokLe, cst.TokGt, cst.TokGe:
		lt, le := tc.checkExpr(e.Left, nil)
		rt, re := tc.checkExpr(e.Right, lt)
		eff := le.Union(re)
		if IsErrorType(lt) || IsErrorType(rt) {
			return tc.recordExpr(e, TypeBool, eff)
		}
		if !tc.unify(lt, rt) {
			tc.errorf(e.Span, "SHR-TYPE-OP",
				"operator `%s` cannot compare incompatible types `%s` and `%s`",
				e.Op.String(), tc.displayType(lt), tc.displayType(rt))
			return tc.recordExpr(e, TypeBool, eff)
		}
		cmpType := tc.defaultIntLitIfNeeded(lt)
		if _, isIV := Prune(cmpType).(*InferVar); isIV {
			tc.deferred = append(tc.deferred, deferredConstraint{
				kind: deferBinaryOp,
				op:   e.Op,
				typ:  cmpType,
				span: e.Span,
			})
		} else if !isOrderComparable(cmpType) {
			tc.errorf(e.Span, "SHR-TYPE-OP",
				"operator `%s` requires numeric type or `String`, got `%s`",
				e.Op.String(), tc.displayType(cmpType))
		}
		return tc.recordExpr(e, TypeBool, eff)

	default:
		tc.errorf(e.Span, "SHR-TYPE-OP", "unsupported binary operator `%s`", e.Op.String())
		return tc.recordExpr(e, TypeError, EmptyEffectRow())
	}
}

func (tc *typeChecker) isConstPub(mod *Module, name string) bool {
	if mod == nil || mod.File == nil {
		return true
	}
	for _, d := range mod.File.Decls {
		if cd, ok := d.(*cst.ConstDecl); ok && cd != nil && cd.Name == name {
			return cd.Pub
		}
	}
	return false
}

func isOrderComparable(t Type) bool {
	p := Prune(t)
	if p == nil || IsErrorType(p) {
		return true
	}
	if prim, ok := p.(*PrimType); ok {
		return prim.Kind == PrimInt32 || prim.Kind == PrimInt64 || prim.Kind == PrimFloat64 || prim.Kind == PrimString
	}
	if tp, ok := p.(*TypeParamType); ok {
		for _, b := range tp.Bounds {
			if b != nil && b.Module == "" && b.Name == "Ord" {
				return true
			}
		}
	}
	return false
}

func (tc *typeChecker) checkRangeExpr(e *cst.RangeExpr, expected Type) (Type, *EffectRow) {
	var elemExp Type
	if expected != nil {
		if inner, ok := IsRangeType(Prune(expected)); ok {
			elemExp = inner
		}
	}
	st, se := tc.checkExpr(e.Start, elemExp)
	et, ee := tc.checkExpr(e.End, st)
	eff := se.Union(ee)

	if IsErrorType(st) || IsErrorType(et) {
		return tc.recordExpr(e, TypeError, eff)
	}
	if !tc.unify(st, et) {
		tc.errorf(e.Span, "SHR-TYPE-OP",
			"range `..<` endpoints must have the same integer type, got `%s` and `%s`",
			tc.displayType(st), tc.displayType(et))
		return tc.recordExpr(e, TypeError, eff)
	}
	elem := tc.defaultIntLitIfNeeded(st)
	if !isIntPrim(elem) {
		tc.errorf(e.Span, "SHR-TYPE-OP",
			"range `..<` requires `Int32` or `Int64` endpoints, got `%s`", tc.displayType(elem))
		return tc.recordExpr(e, TypeError, eff)
	}
	return tc.recordExpr(e, namedRange(elem), eff)
}

func (tc *typeChecker) checkIndexExpr(e *cst.IndexExpr) (Type, *EffectRow) {
	xt, xe := tc.checkExpr(e.X, nil)
	it, ie := tc.checkExpr(e.Index, TypeInt32)
	eff := xe.Union(ie)

	if !IsErrorType(it) && !tc.unify(it, TypeInt32) {
		tc.errorf(e.Index.NodeSpan(), "SHR-TYPE-MISMATCH",
			"index expression must have type `Int32`, got `%s`", tc.displayType(it))
	}

	xp := Prune(xt)
	if IsErrorType(xp) {
		return tc.recordExpr(e, TypeError, eff)
	}
	if elem, ok := IsListType(xp); ok {
		return tc.recordExpr(e, elem, eff)
	}
	if prim, ok := xp.(*PrimType); ok && prim.Kind == PrimBytes {
		return tc.recordExpr(e, TypeInt32, eff)
	}
	tc.errorf(e.Span, "SHR-TYPE-OP",
		"cannot index into value of type `%s` (only `List<T>` and `Bytes` support indexing)", tc.displayType(xp))
	return tc.recordExpr(e, TypeError, eff)
}

func (tc *typeChecker) checkFieldExpr(e *cst.FieldExpr, expected Type) (Type, *EffectRow) {
	// Check if X is a static type path (e.g. `Tier.Standard` or `MyType.assocFn`).
	if td, ok := tc.tryResolveStaticTypeExpr(e.X); ok && td != nil {
		if td.Kind == SymEnum {
			for _, v := range td.Variants {
				if v != nil && v.Name == e.Field {
					if len(v.Payload) > 0 {
						tc.errorf(e.Span, "SHR-CALL-ARITY",
							"enum variant `%s.%s` requires %d argument(s)", td.Name, v.Name, len(v.Payload))
						return tc.recordExpr(e, TypeError, EmptyEffectRow())
					}
					enumType := tc.instantiateEnumType(td)
					if expected != nil {
						tc.unify(enumType, expected)
					}
					tc.recordRef(e, &ResolvedRef{
						Kind:     RefEnumUnit,
						Module:   td.Module,
						TypeName: td.Name,
						Name:     v.Name,
						Type:     enumType,
					})
					return tc.recordExpr(e, enumType, EmptyEffectRow())
				}
			}
		}
		if td.Kind == SymBuiltin {
			if sig, ok := LookupPreludeAssocFn(td.Name, e.Field); ok {
				fnType := tc.recordFnRef(e, sig, e.Span)
				tc.recordRef(e, &ResolvedRef{
					Kind:     RefFnValue,
					Module:   "",
					TypeName: td.Name,
					Name:     sig.Name,
					Sig:      sig,
					Type:     fnType,
				})
				return tc.recordExpr(e, fnType, EmptyEffectRow())
			}
		}
		if td.Kind == SymStruct || td.Kind == SymEnum || td.Kind == SymTypeWrapper {
			for _, m := range td.Methods {
				if m != nil && !m.HasSelf && m.Name == e.Field {
					if td.Module != tc.mod.Path && !m.Pub {
						tc.errorf(e.Span, "SHR-RES-VIS-001", "cannot access private associated function `%s.%s`", td.Name, m.Name)
					}
					fnType := tc.recordFnRef(e, m, e.Span)
					tc.recordRef(e, &ResolvedRef{
						Kind:     RefFnValue,
						Module:   td.Module,
						TypeName: td.Name,
						Name:     m.Name,
						Sig:      m,
						Type:     fnType,
					})
					return tc.recordExpr(e, fnType, EmptyEffectRow())
				}
			}
		}
		tc.errorf(e.Span, "SHR-TYPE-FIELD", "type `%s` has no member %q", td.Name, e.Field)
		return tc.recordExpr(e, TypeError, EmptyEffectRow())
	}

	// Check if X is a qualified module path accessing a const or fn value (e.g., `a.b.CONST`).
	// Any-length 5-tier shadowing (P0-1): if root identifier p_0 is bound as a local/module/imported
	// value OR a nominal type, module-prefix lookup on p_0.* is unconditionally shadowed for all k >= 1.
	if modPath, ok := extractIdentPath(e.X); ok && len(modPath) >= 1 {
		skipModLookup := tc.isRootShadowedByValue(modPath[0]) || tc.isRootShadowedByType(modPath[0])
		if !skipModLookup {
			modStr := strings.Join(modPath, ".")
			canonMod, visible, _, _ := tc.prog.ResolveVisibleModulePath(tc.mod, modStr)
			if !visible || tc.prog.moduleByPath[canonMod] != nil {
				targetMod, diags := tc.prog.CheckModuleAccess(tc.mod, modStr, e.Span)
				tc.prog.Diagnostics = append(tc.prog.Diagnostics, diags...)
				if !visible {
					return tc.recordExpr(e, TypeError, EmptyEffectRow())
				}
				if targetMod != nil {
					if ct, ok := targetMod.Consts[e.Field]; ok {
						if targetMod != tc.mod && !tc.isConstPub(targetMod, e.Field) {
							tc.errorf(e.Span, "SHR-RES-VIS-001", "cannot access private constant %q in module %q", e.Field, targetMod.Path)
						}
						tc.recordRef(e, &ResolvedRef{
							Kind:   RefConst,
							Module: targetMod.Path,
							Name:   e.Field,
							Type:   ct,
						})
						return tc.recordExpr(e, ct, EmptyEffectRow())
					}
					if fnSig, ok := targetMod.Fns[e.Field]; ok {
						if targetMod != tc.mod && !fnSig.Pub {
							tc.errorf(e.Span, "SHR-RES-VIS-001", "cannot access private function %q in module %q", e.Field, targetMod.Path)
						}
						fnType := tc.recordFnRef(e, fnSig, e.Span)
						tc.recordRef(e, &ResolvedRef{
							Kind:   RefFnValue,
							Module: targetMod.Path,
							Name:   fnSig.Name,
							Sig:    fnSig,
							Type:   fnType,
						})
						return tc.recordExpr(e, fnType, EmptyEffectRow())
					}
				}
			}
		}
	}

	xt, xe := tc.checkExpr(e.X, nil)
	_, isSelf := unwrapParenExpr(e.X).(*cst.SelfExpr)
	ft, fref := tc.resolveFieldOnTypeWithRef(xt, e.Field, isSelf, e.Span)
	if ft == nil {
		return tc.recordExpr(e, TypeError, xe)
	}
	if fref != nil {
		tc.recordRef(e, fref)
	}
	return tc.recordExpr(e, ft, xe)
}

func (tc *typeChecker) resolveFieldOnType(recvType Type, fieldName string, isSelf bool, span cst.Span) Type {
	ft, _ := tc.resolveFieldOnTypeWithRef(recvType, fieldName, isSelf, span)
	return ft
}

func (tc *typeChecker) resolveFieldOnTypeWithRef(recvType Type, fieldName string, isSelf bool, span cst.Span) (Type, *ResolvedRef) {
	rp := Prune(recvType)
	if rp == nil || IsErrorType(rp) {
		return TypeError, nil
	}
	nt, ok := rp.(*NamedType)
	if !ok {
		tc.errorf(span, "SHR-TYPE-FIELD", "type `%s` has no field %q", tc.displayType(rp), fieldName)
		return nil, nil
	}
	td := tc.prog.LookupType(nt.Module, nt.Name)
	if td == nil {
		tc.errorf(span, "SHR-TYPE-FIELD", "type `%s` has no field %q", tc.displayType(rp), fieldName)
		return nil, nil
	}

	if td.Kind == SymActor {
		if isSelf {
			if stType, handled := tc.checkActorSelfFieldAccess(td, fieldName, span); handled {
				subType := substituteTypeParams(stType, td.TypeParams, nt.Args)
				return subType, &ResolvedRef{
					Kind:     RefActorState,
					Module:   td.Module,
					TypeName: td.Name,
					Name:     fieldName,
					Type:     subType,
				}
			}
		}
		// Actor state fields are always private to the actor; external access forbidden.
		if tc.hasActorState(td, fieldName) {
			tc.errorf(span, "SHR-ACTOR-STATE-DIRECT",
				"actor `state` field %q on `%s` is private and only accessible via `self.%s` inside `@exclusive` methods",
				fieldName, td.Name, fieldName)
			return TypeError, nil
		}
		tc.errorf(span, "SHR-TYPE-FIELD", "actor `%s` has no field %q", td.Name, fieldName)
		return nil, nil
	}

	if td.Kind == SymStruct {
		for _, f := range td.Fields {
			if f != nil && f.Name == fieldName {
				if td.Module != tc.mod.Path && !f.Pub {
					tc.errorf(span, "SHR-VIS-FIELD",
						"cannot access private field %q on struct `%s` from module %q",
						fieldName, td.Name, td.Module)
				}
				subType := substituteTypeParams(f.Type, td.TypeParams, nt.Args)
				return subType, &ResolvedRef{
					Kind:     RefStructField,
					Module:   td.Module,
					TypeName: td.Name,
					Name:     f.Name,
					Type:     subType,
				}
			}
		}
	}

	tc.errorf(span, "SHR-TYPE-FIELD", "type `%s` has no field %q", td.Name, fieldName)
	return nil, nil
}

// -----------------------------------------------------------------------------
// Static Path Helpers
// -----------------------------------------------------------------------------

func (tc *typeChecker) isRootShadowedByValue(name string) bool {
	if name == "" {
		return false
	}
	if name == "self" {
		return true
	}
	if tc.lookupLocal(name) != nil {
		return true
	}
	if _, isConst := tc.mod.Consts[name]; isConst {
		return true
	}
	if _, isFn := tc.mod.Fns[name]; isFn {
		return true
	}
	if imp := tc.lookupImport(name); imp != nil {
		if srcMod := tc.prog.moduleByPath[imp.SourceModule]; srcMod != nil {
			if _, isConst := srcMod.Consts[imp.SourceName]; isConst {
				return true
			}
			if _, isFn := srcMod.Fns[imp.SourceName]; isFn {
				return true
			}
		}
	}
	return false
}

func (tc *typeChecker) isRootShadowedByType(name string) bool {
	if name == "" {
		return false
	}
	if _, isType := tc.mod.Types[name]; isType {
		return true
	}
	if imp := tc.lookupImport(name); imp != nil {
		if srcMod := tc.prog.moduleByPath[imp.SourceModule]; srcMod != nil {
			if _, isType := srcMod.Types[imp.SourceName]; isType {
				return true
			}
		}
	}
	if _, isBuiltin := LookupBuiltinType(name); isBuiltin {
		return true
	}
	return false
}

func extractIdentPath(expr cst.Expr) ([]string, bool) {
	expr = unwrapParenExpr(expr)
	switch e := expr.(type) {
	case *cst.IdentExpr:
		return []string{e.Name}, true
	case *cst.FieldExpr:
		base, ok := extractIdentPath(e.X)
		if !ok {
			return nil, false
		}
		out := make([]string, len(base)+1)
		copy(out, base)
		out[len(base)] = e.Field
		return out, true
	default:
		return nil, false
	}
}

func (tc *typeChecker) tryResolveStaticTypeExpr(expr cst.Expr) (*TypeDeclInfo, bool) {
	path, ok := extractIdentPath(expr)
	if !ok || len(path) == 0 {
		return nil, false
	}
	// Any-length 5-tier shadowing (P0-1): if root identifier p_0 is bound as a value
	// (local, current-module const/fn, or imported const/fn), p_0.p_1...p_k is ALWAYS
	// a value expression for ALL path lengths k >= 0.
	if tc.isRootShadowedByValue(path[0]) {
		return nil, false
	}
	// If p_0 matches a current-module, imported, or Prelude nominal type, module-prefix
	// lookup on p_0.* is shadowed for all k >= 1.
	if len(path) > 1 && tc.isRootShadowedByType(path[0]) {
		return nil, false
	}
	return tc.resolveTypePathDecl(path, expr.NodeSpan())
}

func (tc *typeChecker) instantiateEnumType(td *TypeDeclInfo) *NamedType {
	subst := tc.freshSubstForTypeParams(td.TypeParams)
	return &NamedType{
		Module: td.Module,
		Name:   td.Name,
		Kind:   SymEnum,
		Args:   tc.typeArgsFromSubst(td.TypeParams, subst),
	}
}

// -----------------------------------------------------------------------------
// Call Checking, Generics, Labels, Mode B, Effect Row Polymorphism, `.await`
// -----------------------------------------------------------------------------

func (tc *typeChecker) checkAwaitExpr(e *cst.AwaitExpr, expected Type) (Type, *EffectRow) {
	inner := unwrapParenExpr(e.X)
	if call, isCall := inner.(*cst.CallExpr); isCall {
		tc.awaitedCalls[call] = true
		t, eff := tc.checkExpr(e.X, expected)
		if tc.suspendingCalls[call] {
			return tc.recordExpr(e, t, eff)
		}
		if taskInner, isTask := IsTaskType(Prune(t)); isTask {
			return tc.recordExpr(e, taskInner, eff.Union(NewEffectRow(SuspendsAtom())))
		}
		if !IsErrorType(t) {
			tc.errorf(e.Span, "SHR-EFFECT-AWAIT-EXTRA",
				"`.await` applied to non-suspending call returning `%s`", tc.displayType(t))
		}
		return tc.recordExpr(e, t, eff)
	}

	var taskExp Type
	if expected != nil {
		taskExp = &NamedType{Name: "Task", Kind: SymBuiltin, Args: []Type{expected}}
	}
	t, eff := tc.checkExpr(e.X, taskExp)
	if taskInner, isTask := IsTaskType(Prune(t)); isTask {
		return tc.recordExpr(e, taskInner, eff.Union(NewEffectRow(SuspendsAtom())))
	}
	if !IsErrorType(t) {
		tc.errorf(e.Span, "SHR-EFFECT-AWAIT-EXTRA",
			"`.await` requires a suspending call or `Task<T>`, got `%s`", tc.displayType(t))
	}
	return tc.recordExpr(e, TypeError, eff)
}

func (tc *typeChecker) checkCallExpr(call *cst.CallExpr, expected Type) (Type, *EffectRow) {
	retType, eff := tc.checkCallDispatch(call, expected)
	if tc.suspendingCalls[call] && !tc.awaitedCalls[call] {
		tc.errorf(call.Span, "SHR-EFFECT-AWAIT-MISSING",
			"suspending call must be immediately followed by `.await`")
	}
	return tc.recordExpr(call, retType, eff)
}

func (tc *typeChecker) checkCallDispatch(call *cst.CallExpr, expected Type) (Type, *EffectRow) {
	callee := unwrapParenExpr(call.Callee)

	switch c := callee.(type) {
	case *cst.IdentExpr:
		return tc.checkIdentCall(call, c, expected)

	case *cst.FieldExpr:
		return tc.checkFieldCall(call, c, expected)

	default:
		ct, ce := tc.checkExpr(callee, nil)
		return tc.checkClosureValueCall(call, ct, ce, expected)
	}
}

func (tc *typeChecker) checkIdentCall(call *cst.CallExpr, id *cst.IdentExpr, expected Type) (Type, *EffectRow) {
	// 1. Local variable / closure / function value.
	if b := tc.lookupLocal(id.Name); b != nil {
		tc.checkBindingCapture(b, id.Span)
		tc.recordExpr(id, b.typ, EmptyEffectRow())
		if b.isCtorParam {
			if actorDecl := tc.enclosingActorDecl(); actorDecl != nil {
				tc.recordRef(id, &ResolvedRef{
					Kind:     RefActorCtorParam,
					Module:   actorDecl.Module,
					TypeName: actorDecl.Name,
					Name:     b.name,
					Type:     b.typ,
				})
			}
		}
		return tc.checkClosureValueCall(call, b.typ, EmptyEffectRow(), expected)
	}

	// 2. Built-in `old(expr)` inside `ensures` (or error outside `ensures`).
	if id.Name == "old" {
		if _, isLocalFn := tc.mod.Fns["old"]; !isLocalFn && tc.lookupImport("old") == nil {
			fn := tc.currentFn()
			if fn == nil || !fn.allowOld {
				tc.errorf(call.Span, "SHR-CONTRACT-OLD-POS",
					"`old(...)` is only allowed inside `ensures` clauses")
			}
			if len(call.Args) != 1 {
				tc.errorf(call.Span, "SHR-CALL-ARITY", "`old` expects 1 argument, got %d", len(call.Args))
				return TypeError, EmptyEffectRow()
			}
			if call.Args[0].Label != "" {
				tc.errorf(call.Args[0].Span, "SHR-CALL-LABEL", "`old` argument must not be labeled")
			}
			t, eff := tc.checkExpr(call.Args[0].Value, expected)
			tc.recordCallTarget(call, &CallResolution{Kind: CallBuiltin, Name: "old", TargetType: t}, nil, nil, nil)
			return t, eff
		}
	}

	// 3. Module top-level `fn`.
	if sig, ok := tc.mod.Fns[id.Name]; ok {
		return tc.checkSigCall(call, sig, CallFn, tc.mod.Path, "", nil, nil, false, nil, expected)
	}

	// 4. Local `actor` constructor.
	if td, ok := tc.mod.Types[id.Name]; ok && td.Kind == SymActor {
		return tc.checkActorCtorCall(call, td, expected)
	}

	// 5. Imported `fn` or `actor`.
	if imp := tc.lookupImport(id.Name); imp != nil {
		srcMod := tc.prog.moduleByPath[imp.SourceModule]
		if srcMod != nil {
			if sig, ok := srcMod.Fns[imp.SourceName]; ok {
				return tc.checkSigCall(call, sig, CallFn, srcMod.Path, "", nil, nil, false, nil, expected)
			}
			if td, ok := srcMod.Types[imp.SourceName]; ok && td.Kind == SymActor {
				return tc.checkActorCtorCall(call, td, expected)
			}
		}
	}

	// 6. Prelude enum variant (`Some`, `Ok`, `Err`).
	if enumTD, variant, ok := LookupPreludeVariant(id.Name); ok {
		return tc.checkVariantCall(call, enumTD, variant, expected)
	}

	tc.errorf(id.Span, "SHR-TYPE-UNDEF", "undefined function or constructor %q", id.Name)
	return TypeError, EmptyEffectRow()
}

func (tc *typeChecker) checkFieldCall(call *cst.CallExpr, fe *cst.FieldExpr, expected Type) (Type, *EffectRow) {
	// Case A: Static receiver (Effect.op, Type.assocFn, Enum.Variant, List.new, etc.).
	if td, ok := tc.tryResolveStaticTypeExpr(fe.X); ok && td != nil {
		switch td.Kind {
		case SymEffect:
			for _, op := range td.Ops {
				if op != nil && op.Name == fe.Field {
					atom := NamedEffectAtom(td.Module, td.Name)
					ret, eff := tc.checkSigCall(call, op, CallEffectOp, td.Module, td.Name, nil, nil, false, nil, expected)
					eff = eff.Union(NewEffectRow(atom))
					if tc.prog.CallTargets[call] != nil {
						tc.prog.CallTargets[call].EffectAtom = &atom
					}
					if isSelfReturningEffectType(op.Return, td.Module, td.Name) {
						effNT := &NamedType{Module: td.Module, Name: td.Name, Kind: SymEffect}
						ret = wrapDerivedHandleReturn(ret, effNT, NewEffectRow(atom))
					}
					return ret, eff
				}
			}
			tc.errorf(fe.Span, "SHR-TYPE-FIELD", "effect `%s` has no operation %q", td.Name, fe.Field)
			return TypeError, EmptyEffectRow()

		case SymEnum:
			for _, v := range td.Variants {
				if v != nil && v.Name == fe.Field {
					return tc.checkVariantCall(call, td, v, expected)
				}
			}
			// Fall through to associated functions on the enum.
			for _, m := range td.Methods {
				if m != nil && !m.HasSelf && m.Name == fe.Field {
					if td.Module != tc.mod.Path && !m.Pub {
						tc.errorf(fe.Span, "SHR-RES-VIS-001", "cannot call private associated function `%s.%s`", td.Name, m.Name)
					}
					return tc.checkSigCall(call, m, CallAssocFn, td.Module, td.Name, nil, nil, false, nil, expected)
				}
			}
			tc.errorf(fe.Span, "SHR-TYPE-FIELD", "enum `%s` has no variant or associated function %q", td.Name, fe.Field)
			return TypeError, EmptyEffectRow()

		case SymBuiltin:
			if sig, ok := LookupPreludeAssocFn(td.Name, fe.Field); ok {
				return tc.checkSigCall(call, sig, CallAssocFn, "", td.Name, nil, nil, false, nil, expected)
			}
			tc.errorf(fe.Span, "SHR-TYPE-FIELD", "type `%s` has no associated function %q", td.Name, fe.Field)
			return TypeError, EmptyEffectRow()

		case SymStruct, SymTypeWrapper:
			for _, m := range td.Methods {
				if m != nil && !m.HasSelf && m.Name == fe.Field {
					if td.Module != tc.mod.Path && !m.Pub {
						tc.errorf(fe.Span, "SHR-RES-VIS-001", "cannot call private associated function `%s.%s`", td.Name, m.Name)
					}
					return tc.checkSigCall(call, m, CallAssocFn, td.Module, td.Name, nil, nil, false, nil, expected)
				}
			}
			tc.errorf(fe.Span, "SHR-TYPE-FIELD", "type `%s` has no associated function %q", td.Name, fe.Field)
			return TypeError, EmptyEffectRow()
		}
	}

	// Case A2: Module-qualified function or actor constructor (`a.b.fn(...)`).
	// Any-length 5-tier shadowing (P0-1): if root identifier p_0 is bound as a local/module/imported
	// value OR a nominal type, module-prefix lookup on p_0.* is unconditionally shadowed for all k >= 1.
	if modPath, ok := extractIdentPath(fe.X); ok && len(modPath) >= 1 {
		skipModLookup := tc.isRootShadowedByValue(modPath[0]) || tc.isRootShadowedByType(modPath[0])
		if !skipModLookup {
			modStr := strings.Join(modPath, ".")
			canonMod, visible, _, _ := tc.prog.ResolveVisibleModulePath(tc.mod, modStr)
			if !visible || tc.prog.moduleByPath[canonMod] != nil {
				targetMod, diags := tc.prog.CheckModuleAccess(tc.mod, modStr, fe.Span)
				tc.prog.Diagnostics = append(tc.prog.Diagnostics, diags...)
				if !visible {
					return TypeError, EmptyEffectRow()
				}
				if targetMod != nil {
					if sig, ok := targetMod.Fns[fe.Field]; ok {
						if targetMod != tc.mod && !sig.Pub {
							tc.errorf(fe.Span, "SHR-RES-VIS-001", "cannot call private function %q in module %q", fe.Field, targetMod.Path)
						}
						return tc.checkSigCall(call, sig, CallFn, targetMod.Path, "", nil, nil, false, nil, expected)
					}
					if td, ok := targetMod.Types[fe.Field]; ok && td.Kind == SymActor {
						if targetMod != tc.mod && !td.Pub {
							tc.errorf(fe.Span, "SHR-RES-VIS-001", "cannot construct private actor %q in module %q", fe.Field, targetMod.Path)
						}
						return tc.checkActorCtorCall(call, td, expected)
					}
				}
			}
		}
	}

	// Case B: Value receiver (`x.method(...)`, `tx.commit()`, `src.loadEntries(...)`, `ledger.reserve(1)`, `item.encode()`).
	recvType, recvEff := tc.checkExpr(fe.X, nil)
	rp := Prune(recvType)
	if IsErrorType(rp) {
		for _, a := range call.Args {
			if a != nil {
				_, ae := tc.checkExpr(a.Value, nil)
				recvEff = recvEff.Union(ae)
			}
		}
		return TypeError, recvEff
	}

	// B1. Derived effect handle (`tx.commit()`, `tx.rollback()`).
	if dh, ok := rp.(*DerivedHandleType); ok {
		effDecl := tc.prog.LookupType(dh.Effect.Module, dh.Effect.Name)
		if effDecl != nil {
			for _, op := range effDecl.Ops {
				if op != nil && op.Name == fe.Field {
					var provAtom EffectAtom
					var hasProvAtom bool
					var provRow *EffectRow
					if dh.BindingID != 0 {
						provAtom = UsesAtomWithID(dh.LocalName, dh.BindingID)
						hasProvAtom = true
						provRow = NewEffectRow(provAtom)
					} else if dh.Provenance != nil && !dh.Provenance.IsEmpty() {
						provRow = dh.Provenance.Clone()
					} else {
						tc.errorf(fe.X.NodeSpan(), "SHR-EFFECT-PROVENANCE",
							"cannot determine provenance of derived effect handle `%s`", dh.Effect.Name)
						provRow = EmptyEffectRow()
					}
					ret, eff := tc.checkSigCall(call, op, CallEffectOp, effDecl.Module, effDecl.Name, nil, nil, false, nil, expected)
					eff = recvEff.Union(eff).Union(provRow)
					if tc.prog.CallTargets[call] != nil && hasProvAtom {
						tc.prog.CallTargets[call].EffectAtom = &provAtom
					}
					if isSelfReturningEffectType(op.Return, effDecl.Module, effDecl.Name) {
						ret = wrapDerivedHandleReturn(ret, dh.Effect, provRow)
					}
					return ret, eff
				}
			}
		}
		tc.errorf(fe.Span, "SHR-TYPE-FIELD", "effect `%s` has no operation %q", dh.Effect.Name, fe.Field)
		return TypeError, recvEff
	}

	// B2. Mode B effect parameter (`src.loadEntries(...)`).
	if nt, ok := rp.(*NamedType); ok && nt.Kind == SymEffect {
		effDecl := tc.prog.LookupType(nt.Module, nt.Name)
		if effDecl != nil {
			for _, op := range effDecl.Ops {
				if op != nil && op.Name == fe.Field {
					var provAtom EffectAtom
					var hasProvAtom bool
					var provRow *EffectRow
					if idExpr, ok := unwrapParenExpr(fe.X).(*cst.IdentExpr); ok && idExpr != nil {
						if b := tc.lookupLocal(idExpr.Name); b != nil && b.id != 0 {
							provAtom = UsesAtomWithID(b.name, b.id)
							hasProvAtom = true
							provRow = NewEffectRow(provAtom)
						}
					}
					if provRow == nil {
						tc.errorf(fe.X.NodeSpan(), "SHR-EFFECT-PROVENANCE",
							"cannot determine provenance of effect handle `%s`", nt.Name)
						provRow = EmptyEffectRow()
					}
					ret, eff := tc.checkSigCall(call, op, CallEffectOp, effDecl.Module, effDecl.Name, nil, nil, false, nil, expected)
					eff = recvEff.Union(eff).Union(provRow)
					if tc.prog.CallTargets[call] != nil && hasProvAtom {
						tc.prog.CallTargets[call].EffectAtom = &provAtom
					}
					if isSelfReturningEffectType(op.Return, effDecl.Module, effDecl.Name) {
						ret = wrapDerivedHandleReturn(ret, nt, provRow)
					}
					return ret, eff
				}
			}
		}
		tc.errorf(fe.Span, "SHR-TYPE-FIELD", "effect `%s` has no operation %q", nt.Name, fe.Field)
		return TypeError, recvEff
	}

	// B3. Type parameter with interface bounds (`item.schemaName()`, `item.encode()`).
	if tp, ok := rp.(*TypeParamType); ok {
		userBoundIdx := 0
		for _, bound := range tp.Bounds {
			if bound == nil || isBuiltinEqOrOrd(bound) {
				continue
			}
			ifaceDecl := tc.prog.LookupType(bound.Module, bound.Name)
			if ifaceDecl == nil || ifaceDecl.Kind != SymInterface {
				userBoundIdx++
				continue
			}
			for _, m := range ifaceDecl.Methods {
				if m != nil && m.Name == fe.Field {
					preSubst := bindTypeParamsMap(ifaceDecl.TypeParams, bound.Args)
					ret, eff := tc.checkSigCall(call, m, CallInterfaceMethod, ifaceDecl.Module, ifaceDecl.Name, preSubst, fe.X, false, recvEff, expected)
					if res := tc.prog.CallTargets[call]; res != nil {
						res.Impl = nil
						res.BoundParamName = tp.Name
						res.BoundIndex = userBoundIdx
					}
					return ret, eff
				}
			}
			userBoundIdx++
		}
		tc.errorf(fe.Span, "SHR-TYPE-FIELD", "type parameter `%s` has no method %q in its interface bounds", tp.Name, fe.Field)
		return TypeError, recvEff
	}

	// B4. Primitive Prelude method (`String.len`, `String.startsWith`, `Bytes.slice`, etc.),
	// or pure interface impl method on primitive type.
	if iv, isIV := rp.(*InferVar); isIV && tc.intLits[iv.ID] != nil {
		rp = tc.defaultIntLitIfNeeded(rp)
	}
	if prim, ok := rp.(*PrimType); ok {
		if sig, ok := LookupPreludeMethod(prim.Kind.String(), fe.Field); ok {
			return tc.checkSigCall(call, sig, CallMethod, "", prim.Kind.String(), nil, fe.X, true, recvEff, expected)
		}
		for _, rec := range tc.prog.Impls {
			if rec == nil || rec.Target == nil || rec.ForType == nil || rec.Target.Kind != SymInterface {
				continue
			}
			if rec.IsTestFile && !tc.mod.IsTestFile {
				continue
			}
			if rec.ForType.Module != "" || rec.ForType.Name != prim.Kind.String() {
				continue
			}
			for _, m := range rec.Methods {
				if m != nil && m.Name == fe.Field {
					ret, eff := tc.checkSigCall(call, m, CallInterfaceMethod, rec.Target.Module, rec.Target.Name, nil, fe.X, true, recvEff, expected)
					if res := tc.prog.CallTargets[call]; res != nil {
						res.Impl = rec
					}
					return ret, eff
				}
			}
		}
		tc.errorf(fe.Span, "SHR-TYPE-FIELD", "type `%s` has no method %q", prim.Kind.String(), fe.Field)
		return TypeError, recvEff
	}

	// B5. Nominal types (Prelude generics, struct, enum, type wrapper, actor).
	if nt, ok := rp.(*NamedType); ok {
		// Prelude generic types: List, Map, Set.
		if nt.Module == "" {
			if sig, ok := LookupPreludeMethod(nt.Name, fe.Field); ok {
				td, _ := LookupBuiltinType(nt.Name)
				var preSubst map[string]Type
				if td != nil {
					preSubst = bindTypeParamsMap(td.TypeParams, nt.Args)
				}
				return tc.checkSigCall(call, sig, CallMethod, "", nt.Name, preSubst, fe.X, true, recvEff, expected)
			}
		}

		ownerDecl := tc.prog.LookupType(nt.Module, nt.Name)
		if ownerDecl != nil {
			// Actor methods.
			if ownerDecl.Kind == SymActor {
				for _, m := range ownerDecl.Methods {
					if m != nil && m.Name == fe.Field {
						if ownerDecl.Module != tc.mod.Path && !m.Pub {
							tc.errorf(fe.Span, "SHR-RES-VIS-001", "cannot call private actor method `%s.%s`", ownerDecl.Name, m.Name)
						}
						preSubst := bindTypeParamsMap(ownerDecl.TypeParams, nt.Args)
						ret, eff := tc.checkSigCall(call, m, CallMethod, ownerDecl.Module, ownerDecl.Name, preSubst, fe.X, true, recvEff, expected)
						if m.IsExclusive {
							// Calling an @exclusive actor method is synchronous and produces `{ stateful }`.
							eff = eff.Union(NewEffectRow(StatefulAtom()))
						}
						return ret, eff
					}
				}
				tc.errorf(fe.Span, "SHR-TYPE-FIELD", "actor `%s` has no method %q", ownerDecl.Name, fe.Field)
				return TypeError, recvEff
			}

			// Value methods on struct / enum / type wrapper (including synthetic `.value()`).
			// Unify receiver directly against substituted `self` parameter type so generic
			// method params (e.g. `fn get<U>(self: Box<U>)`, `fn first<B, A>(self: Pair<B, A>)`)
			// and specialized receivers (e.g. `fn dbl(self: Box<Int32>)`) resolve soundly.
			for _, m := range ownerDecl.Methods {
				if m != nil && m.HasSelf && m.Name == fe.Field {
					if ownerDecl.Module != tc.mod.Path && !m.Pub {
						tc.errorf(fe.Span, "SHR-RES-VIS-001", "cannot call private method `%s.%s`", ownerDecl.Name, m.Name)
					}
					return tc.checkSigCallWithRecv(call, m, CallMethod, ownerDecl.Module, ownerDecl.Name, nil, fe.X, true, rp, recvEff, expected)
				}
			}

			// Pure interface impl methods on concrete type (enforcing test-file isolation,
			// specialized generic argument matching, and polymorphic integer literal args).
			if rec, m, bindings := tc.findInterfaceMethodImplForType(nt, fe.Field); rec != nil && m != nil {
				ret, eff := tc.checkSigCall(call, m, CallInterfaceMethod, rec.Target.Module, rec.Target.Name, bindings, fe.X, true, recvEff, expected)
				if res := tc.prog.CallTargets[call]; res != nil {
					res.Impl = rec
				}
				return ret, eff
			}

			// Struct field holding a closure/function value (`s.cb(arg)`).
			if ownerDecl.Kind == SymStruct {
				for _, f := range ownerDecl.Fields {
					if f != nil && f.Name == fe.Field {
						if ownerDecl.Module != tc.mod.Path && !f.Pub {
							tc.errorf(fe.Span, "SHR-VIS-FIELD", "cannot access private field %q on struct `%s`", fe.Field, ownerDecl.Name)
						}
						ft := substituteTypeParams(f.Type, ownerDecl.TypeParams, nt.Args)
						tc.recordExpr(fe, ft, recvEff)
						tc.recordRef(fe, &ResolvedRef{
							Kind:     RefStructField,
							Module:   ownerDecl.Module,
							TypeName: ownerDecl.Name,
							Name:     f.Name,
							Type:     ft,
						})
						return tc.checkClosureValueCall(call, ft, recvEff, expected)
					}
				}
			}
		}

		tc.errorf(fe.Span, "SHR-TYPE-FIELD", "type `%s` has no method %q", nt.Name, fe.Field)
		return TypeError, recvEff
	}

	tc.errorf(fe.Span, "SHR-TYPE-FIELD", "type `%s` has no method %q", tc.displayType(rp), fe.Field)
	return TypeError, recvEff
}

func wrapDerivedHandleReturn(ret Type, effNT *NamedType, provenance *EffectRow) Type {
	ret = Prune(ret)
	dh := &DerivedHandleType{
		Effect:     effNT,
		Provenance: provenance.Clone(),
	}
	if okT, errT, isRes := IsResultType(ret); isRes {
		if nt, ok := Prune(okT).(*NamedType); ok && nt.Kind == SymEffect && nt.Module == effNT.Module && nt.Name == effNT.Name {
			return namedResult(dh, errT)
		}
	}
	if inner, isOpt := IsOptionType(ret); isOpt {
		if nt, ok := Prune(inner).(*NamedType); ok && nt.Kind == SymEffect && nt.Module == effNT.Module && nt.Name == effNT.Name {
			return namedOption(dh)
		}
	}
	if nt, ok := ret.(*NamedType); ok && nt.Kind == SymEffect && nt.Module == effNT.Module && nt.Name == effNT.Name {
		return dh
	}
	return ret
}

func (tc *typeChecker) checkVariantCall(call *cst.CallExpr, enumTD *TypeDeclInfo, variant *VariantInfo, expected Type) (Type, *EffectRow) {
	subst := tc.freshSubstForTypeParams(enumTD.TypeParams)
	enumType := &NamedType{
		Module: enumTD.Module,
		Name:   enumTD.Name,
		Kind:   SymEnum,
		Args:   tc.typeArgsFromSubst(enumTD.TypeParams, subst),
	}

	// Use expected type as top-down hint; avoid overwriting payload InferVars with
	// row-polymorphic or FnType expected args so actual closure effects flow out.
	var expHintSubst map[string]Type
	var expMatchingNT *NamedType
	if expected != nil {
		if expNT, ok := Prune(expected).(*NamedType); ok && expNT.Module == enumTD.Module && expNT.Name == enumTD.Name && len(expNT.Args) == len(enumType.Args) {
			expMatchingNT = expNT
			if typeContainsRowVar(expNT) || typeContainsFnType(expNT) {
				expHintSubst = bindTypeParamsMap(enumTD.TypeParams, expNT.Args)
			} else {
				tc.unify(enumType, expNT)
			}
		}
	}

	totalEff := EmptyEffectRow()
	for _, arg := range call.Args {
		if arg != nil && arg.Label != "" {
			tc.errorf(arg.Span, "SHR-CALL-LABEL", "enum variant `%s` arguments must not be labeled", variant.Name)
		}
		if arg != nil && arg.Mutable {
			tc.errorf(arg.Span, "SHR-MVS-MUT-ARG", "enum variant `%s` does not accept `mut` arguments", variant.Name)
		}
	}

	if len(call.Args) != len(variant.Payload) {
		tc.errorf(call.Span, "SHR-CALL-ARITY",
			"variant `%s` expects %d argument(s), got %d", variant.Name, len(variant.Payload), len(call.Args))
	}

	for i, arg := range call.Args {
		if arg == nil {
			continue
		}
		var paramType Type
		var paramHint Type
		if i < len(variant.Payload) {
			paramType = substTypeByMap(variant.Payload[i], subst)
			paramHint = paramType
			if expHintSubst != nil {
				paramHint = substTypeByMap(variant.Payload[i], expHintSubst)
			}
		}
		at, ae := tc.checkExpr(arg.Value, paramHint)
		totalEff = totalEff.Union(ae)
		if ContainsTask(at) {
			tc.errorf(arg.Value.NodeSpan(), "SHR-TASK-ESCAPE",
				"`Task<T>` cannot be wrapped inside enum variant `%s`", variant.Name)
		}
		fn := tc.currentFn()
		inSelfReturn := fn != nil && fn.implRecord != nil && fn.implTargetDecl != nil &&
			fn.implTargetDecl.Kind == SymEffect &&
			(isEffectNamedType(paramType) || isEffectNamedType(paramHint))
		if containsDerivedHandle(at) {
			if !inSelfReturn {
				tc.errorf(arg.Value.NodeSpan(), "SHR-EFFECT-DERIVED-ESCAPE",
					"derived effect handle cannot be wrapped inside enum variant `%s`", variant.Name)
			}
		} else if ContainsAnyEffectHandle(at) {
			if !inSelfReturn {
				tc.errorf(arg.Value.NodeSpan(), "SHR-EFFECT-TYPE-POS",
					"effect handle cannot be wrapped inside enum variant `%s`", variant.Name)
			}
		}
		if paramType != nil && !IsErrorType(at) && !IsErrorType(paramType) {
			if ok, reported := tc.checkSubtype(at, paramType, nil, false, arg.Value.NodeSpan()); !ok {
				if reported {
					continue
				}
				// Allow returning concrete U in Ok(u) / Some(u) inside self-returning effect impl.
				if inSelfReturn {
					if subImpl := tc.verifyDerivedPayloadBg(fn.implRecord, fn.implTargetDecl, at, arg.Value.NodeSpan()); subImpl != nil {
						tc.prog.ExprImpls[arg.Value] = subImpl
					}
					continue
				}
				tc.errorf(arg.Value.NodeSpan(), "SHR-CALL-TYPE",
					"argument %d of variant `%s` has type `%s`, expected `%s`",
					i+1, variant.Name, tc.displayType(at), tc.displayType(paramType))
			}
		}
	}

	// Bind any remaining unconstrained type parameters (e.g. `E` in `Ok(val)`) from expected type.
	if expMatchingNT != nil && expHintSubst != nil {
		for i, a := range enumType.Args {
			if iv, isIV := Prune(a).(*InferVar); isIV && i < len(expMatchingNT.Args) {
				tc.unify(iv, expMatchingNT.Args[i])
			}
		}
	}

	resType := tc.deepPrune(enumType)
	var typeInsts []Type
	for _, tp := range enumTD.TypeParams {
		if tp != nil && !tp.IsEffectRow {
			typeInsts = append(typeInsts, subst[tp.Name])
		}
	}
	tc.recordCallTarget(call, &CallResolution{
		Kind:               CallVariant,
		Module:             enumTD.Module,
		ReceiverType:       enumTD.Name,
		Name:               variant.Name,
		TargetType:         resType,
		TypeInstantiations: typeInsts,
	}, nil, nil, nil)
	return resType, totalEff
}

func typeContainsFnType(t Type) bool {
	if t == nil {
		return false
	}
	switch v := Prune(t).(type) {
	case *FnType:
		return true
	case *NamedType:
		for _, a := range v.Args {
			if typeContainsFnType(a) {
				return true
			}
		}
	}
	return false
}

func (tc *typeChecker) checkActorCtorCall(call *cst.CallExpr, td *TypeDeclInfo, expected Type) (Type, *EffectRow) {
	subst := tc.freshSubstForTypeParams(td.TypeParams)
	actorType := &NamedType{
		Module: td.Module,
		Name:   td.Name,
		Kind:   SymActor,
		Args:   tc.typeArgsFromSubst(td.TypeParams, subst),
	}
	if expected != nil {
		if expNT, ok := Prune(expected).(*NamedType); ok && expNT.Module == td.Module && expNT.Name == td.Name {
			tc.unify(actorType, expNT)
		}
	}

	totalEff := tc.checkDeclaredCallArgs(call, td.Name, td.CtorParams, subst, nil, nil, nil, false)
	for _, arg := range call.Args {
		if arg == nil {
			continue
		}
		if at, ok := tc.prog.ExprTypes[arg.Value]; ok {
			if ContainsTask(at) {
				tc.errorf(arg.Value.NodeSpan(), "SHR-TASK-ESCAPE",
					"`Task<T>` cannot be passed to actor constructor `%s`", td.Name)
			}
		}
	}
	for _, tp := range td.TypeParams {
		if tp == nil || tp.IsEffectRow {
			continue
		}
		if argT, ok := subst[tp.Name]; ok && ContainsAnyEffectHandle(argT) {
			tc.errorf(call.Span, "SHR-EFFECT-TYPE-POS",
				"effect handle cannot instantiate generic type parameter `%s` of actor `%s`", tp.Name, td.Name)
		}
	}
	tc.checkTypeParamBounds(td.TypeParams, subst, call.Span)

	resType := tc.deepPrune(actorType)
	var typeInsts []Type
	var substKeys []string
	var substVals []Type
	for _, tp := range td.TypeParams {
		if tp != nil && !tp.IsEffectRow {
			v := subst[tp.Name]
			typeInsts = append(typeInsts, v)
			substKeys = append(substKeys, tp.Name)
			substVals = append(substVals, v)
		}
	}
	tc.recordCallTarget(call, &CallResolution{
		Kind:               CallActorCtor,
		Module:             td.Module,
		Name:               td.Name,
		TargetType:         resType,
		TypeInstantiations: typeInsts,
	}, td.TypeParams, substKeys, substVals)
	return resType, totalEff
}

func (tc *typeChecker) checkClosureValueCall(call *cst.CallExpr, calleeType Type, calleeEff *EffectRow, expected Type) (Type, *EffectRow) {
	for cur := call.Callee; ; {
		pe, ok := cur.(*cst.ParenExpr)
		if !ok || pe == nil {
			break
		}
		tc.recordExpr(pe, calleeType, calleeEff)
		cur = pe.Inner
	}
	totalEff := calleeEff.Clone()
	cp := Prune(calleeType)
	if IsErrorType(cp) {
		for _, a := range call.Args {
			if a != nil {
				_, ae := tc.checkExpr(a.Value, nil)
				totalEff = totalEff.Union(ae)
			}
		}
		return TypeError, totalEff
	}

	fnType, ok := cp.(*FnType)
	if !ok {
		tc.errorf(call.Callee.NodeSpan(), "SHR-TYPE-NOT-CALLABLE",
			"cannot call non-function value of type `%s`", tc.displayType(cp))
		for _, a := range call.Args {
			if a != nil {
				_, ae := tc.checkExpr(a.Value, nil)
				totalEff = totalEff.Union(ae)
			}
		}
		return TypeError, totalEff
	}

	if len(call.Args) != len(fnType.Params) {
		tc.errorf(call.Span, "SHR-CALL-ARITY",
			"function value expects %d argument(s), got %d", len(fnType.Params), len(call.Args))
	}

	paramMut := make([]bool, len(fnType.Params))
	for i, arg := range call.Args {
		if arg == nil {
			continue
		}
		if arg.Label != "" {
			tc.errorf(arg.Span, "SHR-CALL-LABEL", "function value / closure calls must not use argument labels")
		}
		var pt Type
		wantMut := false
		if i < len(fnType.Params) {
			pt = fnType.Params[i].Type
			wantMut = fnType.Params[i].Mutable
			paramMut[i] = wantMut
		}
		if wantMut && !arg.Mutable {
			tc.errorf(arg.Span, "SHR-MVS-MUT-ARG", "argument %d requires `mut`", i+1)
		} else if !wantMut && arg.Mutable {
			tc.errorf(arg.Span, "SHR-MVS-MUT-ARG", "argument %d must not be `mut`", i+1)
		}
		at, ae := tc.checkExpr(arg.Value, pt)
		totalEff = totalEff.Union(ae)
		if ContainsTask(at) {
			tc.errorf(arg.Value.NodeSpan(), "SHR-TASK-ESCAPE",
				"`Task<T>` cannot be passed to a function value or closure")
		}
		if containsDerivedHandle(at) {
			tc.errorf(arg.Value.NodeSpan(), "SHR-EFFECT-DERIVED-ESCAPE",
				"derived effect handle cannot be passed to a function value or closure")
		} else if ContainsAnyEffectHandle(at) {
			tc.errorf(arg.Value.NodeSpan(), "SHR-EFFECT-TYPE-POS",
				"effect handle cannot be passed to a function value or closure")
		}
		if pt != nil && !IsErrorType(at) && !IsErrorType(pt) {
			if ok, reported := tc.checkSubtype(at, pt, nil, wantMut, arg.Value.NodeSpan()); !ok && !reported {
				tc.errorf(arg.Value.NodeSpan(), "SHR-CALL-TYPE",
					"argument %d has type `%s`, expected `%s`",
					i+1, tc.displayType(at), tc.displayType(pt))
			}
		}
	}

	tc.checkCallDisjointMut(false, nil, false, call.Args, paramMut)

	if ContainsTask(fnType.Return) {
		tc.errorf(call.Span, "SHR-TASK-ESCAPE",
			"function value or closure cannot return `Task<T>`")
	}

	if fnType.Effects != nil {
		if fnType.Effects.ContainsSuspends() {
			tc.suspendingCalls[call] = true
		}
		totalEff = totalEff.Union(fnType.Effects)
	}
	tc.recordCallTarget(call, &CallResolution{
		Kind:       CallClosure,
		TargetType: fnType.Return,
	}, nil, nil, nil)
	return fnType.Return, totalEff
}

func (tc *typeChecker) checkSigCall(
	call *cst.CallExpr,
	sig *FnSig,
	kind CallKind,
	modPath string,
	recvTypeName string,
	preSubst map[string]Type,
	recvExpr cst.Expr,
	hasRecv bool,
	recvEff *EffectRow,
	expected Type,
) (Type, *EffectRow) {
	return tc.checkSigCallWithRecv(call, sig, kind, modPath, recvTypeName, preSubst, recvExpr, hasRecv, nil, recvEff, expected)
}

func (tc *typeChecker) checkSigCallWithRecv(
	call *cst.CallExpr,
	sig *FnSig,
	kind CallKind,
	modPath string,
	recvTypeName string,
	preSubst map[string]Type,
	recvExpr cst.Expr,
	hasRecv bool,
	recvType Type,
	recvEff *EffectRow,
	expected Type,
) (Type, *EffectRow) {
	if sig != nil && sig.IsTest {
		tc.errorf(call.Span, "SHR-TEST-CALL",
			"`@test` function %q cannot be called directly (`@test` functions are test-runner entrypoints only)", sig.Name)
	}
	subst := make(map[string]Type)
	for _, tp := range sig.TypeParams {
		if tp != nil && !tp.IsEffectRow {
			if preSubst != nil {
				if existing, ok := preSubst[tp.Name]; ok {
					subst[tp.Name] = existing
					continue
				}
			}
			subst[tp.Name] = tc.freshInferVar()
		}
	}
	// Preserve any owner type params from preSubst not shadowed by sig.TypeParams.
	if len(preSubst) > 0 && recvTypeName != "" {
		ownerTD := tc.prog.LookupType(modPath, recvTypeName)
		if ownerTD != nil {
			for _, tp := range ownerTD.TypeParams {
				if tp != nil && !tp.IsEffectRow {
					if _, exists := subst[tp.Name]; !exists {
						if val, ok := preSubst[tp.Name]; ok {
							subst[tp.Name] = val
						}
					}
				}
			}
		}
	}

	// Allocate fresh unique internal row variable names for every effect-row
	// type parameter on sig so callee row variables can never collide with or
	// capture caller row variables of the same or different names.
	calleeRowRename := make(map[string]string)
	calleeFreshRowVars := make(map[string]bool)
	var calleeFreshRowOrder []string
	for _, tp := range sig.TypeParams {
		if tp != nil && tp.IsEffectRow {
			tc.nextRowVarID++
			freshName := fmt.Sprintf("$row#%d:%s", tc.nextRowVarID, tp.Name)
			calleeRowRename[tp.Name] = freshName
			calleeFreshRowVars[freshName] = true
			calleeFreshRowOrder = append(calleeFreshRowOrder, freshName)
		}
	}
	rowCtx := &rowBindCtx{
		bindings:      make(map[string]*EffectRow),
		freshVars:     calleeFreshRowVars,
		freshVarOrder: calleeFreshRowOrder,
		lockedVars:    make(map[string]bool),
	}

	// Unify explicit `self` parameter type with actual receiver type (P0-9),
	// enforcing invariance when the receiver is `mut self`.
	if recvType != nil && len(sig.Params) > 0 && sig.Params[0] != nil && sig.Params[0].IsSelf && sig.Params[0].Type != nil {
		selfParamType := sig.Params[0].Type
		if len(calleeRowRename) > 0 {
			selfParamType = renameTypeAndRowVars(selfParamType, nil, calleeRowRename)
		}
		substSelfType := substTypeByMap(selfParamType, subst)
		if !IsErrorType(recvType) && !IsErrorType(substSelfType) {
			recvSpan := call.Span
			if recvExpr != nil {
				recvSpan = recvExpr.NodeSpan()
			}
			if ok, reported := tc.checkSubtype(recvType, substSelfType, rowCtx, sig.SelfMutable, recvSpan); !ok && !reported {
				tc.errorf(recvSpan, "SHR-TYPE-MISMATCH",
					"method `%s.%s` expects receiver of type `%s`, got `%s`",
					recvTypeName, sig.Name, tc.displayType(substSelfType), tc.displayType(recvType))
			}
		}
	}

	renamedRet := sig.Return
	if len(calleeRowRename) > 0 {
		renamedRet = renameTypeAndRowVars(sig.Return, nil, calleeRowRename)
	}
	retType := substTypeByMap(renamedRet, subst)

	// Top-down unification with expected type helps infer return-only type params
	// like `List.new()`, `Map.new()`, `Set.new()`.
	if expected != nil && !IsErrorType(expected) && !IsErrorType(retType) {
		if expPruned := Prune(expected); !isNeverType(expPruned) {
			if _, isRetIV := Prune(retType).(*InferVar); !isRetIV {
				// Only unify if outer constructors match and neither contains row vars/fn types
				// that need directional subtyping.
				if sameOuterConstructor(retType, expPruned) && !typeContainsRowVar(retType) && !typeContainsRowVar(expPruned) {
					tc.unify(retType, expPruned)
				}
			}
		}
	}

	origParams := nonSelfParams(sig.Params)
	params := origParams
	if len(calleeRowRename) > 0 && len(origParams) > 0 {
		params = make([]*ParamInfo, len(origParams))
		for i, p := range origParams {
			if p == nil {
				continue
			}
			cp := *p
			cp.Type = renameTypeAndRowVars(p.Type, nil, calleeRowRename)
			params[i] = &cp
		}
	}
	usesBindings := make(map[string]*EffectRow)

	// Reject unbound effect row variables referenced in sig.Effects or sig.Return
	// that do not appear in any parameter of sig.
	for _, tp := range sig.TypeParams {
		if tp == nil || !tp.IsEffectRow {
			continue
		}
		inEffects := sig.Effects != nil && sig.Effects.Contains(RowVarAtom(tp.Name))
		inReturn := typeContainsRowVarNamed(sig.Return, tp.Name)
		inSelf := sig.HasSelf && len(sig.Params) > 0 && sig.Params[0] != nil && typeContainsRowVarNamed(sig.Params[0].Type, tp.Name)
		if (inEffects || inReturn) && !inSelf && !paramsContainRowVarNamed(origParams, tp.Name) {
			tc.errorf(call.Span, "SHR-EFFECT-UNBOUND-ROW",
				"effect row variable `%s` on `%s` is not bound by any parameter", tp.Name, sig.Name)
		}
	}

	argsEff := tc.checkDeclaredCallArgs(call, sig.Name, params, subst, rowCtx, usesBindings, recvExpr, hasRecv && sig.SelfMutable)

	// Resolve transitive references between callee fresh row variables (e.g. $row#1:E1 -> $row#2:E2)
	// via deterministic monotone fixpoint closure, then strip fresh row atoms.
	if len(rowCtx.freshVarOrder) > 0 {
		for changed := true; changed; {
			changed = false
			for _, rv := range rowCtx.freshVarOrder {
				row := rowCtx.bindings[rv]
				if row == nil || row.IsEmpty() {
					continue
				}
				merged := row
				for _, a := range row.Atoms {
					if a.Kind == AtomRowVar && rowCtx.freshVars[a.Name] {
						if target := rowCtx.bindings[a.Name]; target != nil {
							merged = merged.Union(target)
						}
					}
				}
				if !merged.Equal(row) {
					rowCtx.bindings[rv] = merged
					changed = true
				}
			}
		}
		for _, rv := range rowCtx.freshVarOrder {
			row := rowCtx.bindings[rv]
			if row == nil || row.IsEmpty() {
				continue
			}
			cleaned := make([]EffectAtom, 0, len(row.Atoms))
			for _, a := range row.Atoms {
				if a.Kind == AtomRowVar && rowCtx.freshVars[a.Name] {
					continue
				}
				cleaned = append(cleaned, a)
			}
			rowCtx.bindings[rv] = NewEffectRow(cleaned...)
		}
	}

	// Verify deferred contravariant / non-binding effect-row checks now that all
	// arguments have bound rowCtx.bindings.
	for _, dc := range rowCtx.deferredEffChecks {
		subAct := substituteEffectRow(dc.actualEff, rowCtx.bindings, calleeFreshRowVars, usesBindings)
		subExp := substituteEffectRow(dc.expectedEff, rowCtx.bindings, calleeFreshRowVars, usesBindings)
		if ok, rep := tc.checkEffectRowSubtype(subAct, subExp, nil, dc.invariant, false, dc.span); !ok && !rep {
			tc.errorf(dc.span, "SHR-CALL-TYPE",
				"function value effect row %s does not match expected effect row %s",
				displayEffectRow(subAct), displayEffectRow(subExp))
		}
	}

	// Substitute any callee fresh row vars that were captured into caller InferVars
	// (e.g. an empty list `[]` passed to a row-polymorphic parameter) so internal
	// `$row#...` names never escape this call site.
	for _, iv := range rowCtx.boundIVs {
		if iv != nil && iv.Resolved != nil {
			iv.Resolved = substEffectRowsInType(iv.Resolved, rowCtx.bindings, calleeFreshRowVars, usesBindings)
		}
	}

	// Verify generic interface bounds (including Prelude Eq bounds on Map/Set; defers unresolved InferVars).
	tc.checkTypeParamBounds(sig.TypeParams, subst, call.Span)

	// Reject instantiating generic functions/methods with Task<T> (non-builtin) or effect handles.
	for _, tp := range sig.TypeParams {
		if tp == nil || tp.IsEffectRow {
			continue
		}
		argT, ok := subst[tp.Name]
		if !ok {
			continue
		}
		if !sig.IsBuiltin && ContainsTask(argT) {
			tc.errorf(call.Span, "SHR-TASK-ESCAPE",
				"`Task<T>` cannot instantiate generic type parameter `%s` of `%s`", tp.Name, sig.Name)
		}
		if ContainsAnyEffectHandle(argT) {
			tc.errorf(call.Span, "SHR-EFFECT-TYPE-POS",
				"effect handle cannot instantiate generic type parameter `%s` of `%s`", tp.Name, sig.Name)
		}
	}

	// Build final call effects: recvEff ∪ argsEff ∪ substituted(sig.Effects).
	totalEff := EmptyEffectRow()
	if recvEff != nil {
		totalEff = totalEff.Union(recvEff)
	}
	totalEff = totalEff.Union(argsEff)
	if sig.Effects != nil && !sig.Effects.IsEmpty() {
		renamedSigEff := renameRowVarsInEffectRow(sig.Effects, calleeRowRename)
		subEff := substituteEffectRow(renamedSigEff, rowCtx.bindings, calleeFreshRowVars, usesBindings)
		if subEff.ContainsSuspends() {
			tc.suspendingCalls[call] = true
		}
		totalEff = totalEff.Union(subEff)
	}

	var rowInsts []RowInstantiation
	for _, tp := range sig.TypeParams {
		if tp == nil || !tp.IsEffectRow {
			continue
		}
		freshName := calleeRowRename[tp.Name]
		bound := rowCtx.bindings[freshName]
		if bound == nil {
			bound = EmptyEffectRow()
		} else {
			bound = bound.Clone()
		}
		rowInsts = append(rowInsts, RowInstantiation{
			Param: tp.Name,
			Row:   bound,
		})
	}

	var typeInsts []Type
	var substKeys []string
	var substVals []Type
	seenSubstKey := make(map[string]bool)
	for _, tp := range sig.TypeParams {
		if tp == nil || tp.IsEffectRow {
			continue
		}
		v := subst[tp.Name]
		typeInsts = append(typeInsts, v)
		if !seenSubstKey[tp.Name] {
			seenSubstKey[tp.Name] = true
			substKeys = append(substKeys, tp.Name)
			substVals = append(substVals, v)
		}
	}
	if len(preSubst) > 0 && recvTypeName != "" {
		if ownerTD := tc.prog.LookupType(modPath, recvTypeName); ownerTD != nil {
			for _, tp := range ownerTD.TypeParams {
				if tp == nil || tp.IsEffectRow || seenSubstKey[tp.Name] {
					continue
				}
				if v, ok := subst[tp.Name]; ok {
					seenSubstKey[tp.Name] = true
					substKeys = append(substKeys, tp.Name)
					substVals = append(substVals, v)
				}
			}
		}
	}

	finalRet := tc.deepPrune(substEffectRowsInType(retType, rowCtx.bindings, calleeFreshRowVars, usesBindings))
	tc.recordCallTarget(call, &CallResolution{
		Kind:               kind,
		Module:             modPath,
		ReceiverType:       recvTypeName,
		Name:               sig.Name,
		Sig:                sig,
		TargetType:         finalRet,
		TypeInstantiations: typeInsts,
		RowInstantiations:  rowInsts,
	}, sig.TypeParams, substKeys, substVals)
	return finalRet, totalEff
}

func sameOuterConstructor(a, b Type) bool {
	a = Prune(a)
	b = Prune(b)
	an, aok := a.(*NamedType)
	bn, bok := b.(*NamedType)
	return aok && bok && an.Module == bn.Module && an.Name == bn.Name && len(an.Args) == len(bn.Args)
}

func (tc *typeChecker) checkDeclaredCallArgs(
	call *cst.CallExpr,
	calleeName string,
	params []*ParamInfo,
	subst map[string]Type,
	rowCtx *rowBindCtx,
	usesBindings map[string]*EffectRow,
	recvExpr cst.Expr,
	recvMut bool,
) *EffectRow {
	totalEff := EmptyEffectRow()

	if len(call.Args) != len(params) {
		tc.errorf(call.Span, "SHR-CALL-ARITY",
			"`%s` expects %d argument(s), got %d", calleeName, len(params), len(call.Args))
	}

	// Enforce 1-meaning-1-syntax argument label rule (00_language_spec.md section 3.4):
	//   0..1 explicit params -> unlabeled
	//   2+ explicit params   -> all labeled in exact declaration order
	requireLabels := len(params) >= 2
	paramMutFlags := make([]bool, len(params))

	for i, arg := range call.Args {
		if arg == nil {
			continue
		}
		if i >= len(params) {
			_, ae := tc.checkExpr(arg.Value, nil)
			totalEff = totalEff.Union(ae)
			continue
		}

		p := params[i]
		paramMutFlags[i] = p.Mutable

		if requireLabels {
			if arg.Label == "" {
				tc.errorf(arg.Span, "SHR-CALL-LABEL",
					"argument %d of `%s` must be labeled `%s:`", i+1, calleeName, p.Name)
			} else if arg.Label != p.Name {
				tc.errorf(arg.Span, "SHR-CALL-LABEL",
					"argument %d of `%s` has label `%s:`, expected `%s:` (arguments must appear in declaration order)",
					i+1, calleeName, arg.Label, p.Name)
			}
		} else if len(params) == 1 && arg.Label != "" {
			tc.errorf(arg.Span, "SHR-CALL-LABEL",
				"single-argument call to `%s` must not use label `%s:`", calleeName, arg.Label)
		}

		if p.Mutable && !arg.Mutable {
			tc.errorf(arg.Span, "SHR-MVS-MUT-ARG",
				"argument %q of `%s` requires `mut`", p.Name, calleeName)
		} else if !p.Mutable && arg.Mutable {
			tc.errorf(arg.Span, "SHR-MVS-MUT-ARG",
				"argument %q of `%s` must not be `mut`", p.Name, calleeName)
		}

		expectedParamType := substTypeByMap(p.Type, subst)

		// Mode B effect parameter handling (`src: Db`).
		if effNT, ok := Prune(expectedParamType).(*NamedType); ok && effNT.Kind == SymEffect {
			at, ae := tc.checkExpr(arg.Value, nil)
			totalEff = totalEff.Union(ae)
			bg, _, _, implRec, okImpl := tc.resolveHandlerForEffect(effNT.Module, effNT.Name, arg.Value, at, arg.Value.NodeSpan())
			if okImpl {
				if implRec != nil {
					tc.prog.ExprImpls[arg.Value] = implRec
				}
				if usesBindings != nil {
					usesBindings[p.Name] = bg
				}
			}
			continue
		}

		// Check all other arguments with directional subtyping (supporting FnType effects,
		// contravariant parameters, and nested effect row variables like List<fn() -> Unit effects { E }>).
		at, ae := tc.checkExpr(arg.Value, expectedParamType)
		totalEff = totalEff.Union(ae)
		if containsDerivedHandle(at) {
			tc.errorf(arg.Value.NodeSpan(), "SHR-EFFECT-DERIVED-ESCAPE",
				"derived effect handle cannot be passed to non-effect parameter %q of `%s`", p.Name, calleeName)
		} else if ContainsAnyEffectHandle(at) {
			tc.errorf(arg.Value.NodeSpan(), "SHR-EFFECT-TYPE-POS",
				"effect handle cannot be passed to non-effect parameter %q of `%s`", p.Name, calleeName)
		}
		if !IsErrorType(at) && !IsErrorType(expectedParamType) {
			if ok, reported := tc.checkSubtype(at, expectedParamType, rowCtx, p.Mutable, arg.Value.NodeSpan()); !ok && !reported {
				tc.errorf(arg.Value.NodeSpan(), "SHR-CALL-TYPE",
					"argument %q of `%s` has type `%s`, expected `%s`",
					p.Name, calleeName, tc.displayType(at), tc.displayType(expectedParamType))
			}
		}
	}

	tc.checkCallDisjointMut(recvExpr != nil, recvExpr, recvMut, call.Args, paramMutFlags)
	return totalEff
}

func substituteEffectRow(row *EffectRow, rowBindings map[string]*EffectRow, calleeFreshRowVars map[string]bool, usesBindings map[string]*EffectRow) *EffectRow {
	if row == nil || row.IsEmpty() {
		return EmptyEffectRow()
	}
	out := make([]EffectAtom, 0, len(row.Atoms))
	for _, atom := range row.Atoms {
		switch atom.Kind {
		case AtomRowVar:
			if calleeFreshRowVars != nil && calleeFreshRowVars[atom.Name] {
				if rowBindings != nil {
					if bound, ok := rowBindings[atom.Name]; ok && bound != nil {
						out = append(out, bound.Atoms...)
					}
				}
				// Unbound callee fresh row variable defaults to empty row `{}` at call site.
				continue
			}
			// Foreign row variable from caller: preserve untouched!
			out = append(out, atom)
		case AtomUses:
			if usesBindings != nil {
				if bound, ok := usesBindings[atom.Name]; ok && bound != nil {
					out = append(out, bound.Atoms...)
					continue
				}
			}
			out = append(out, atom)
		default:
			out = append(out, atom)
		}
	}
	return NewEffectRow(out...)
}

func (tc *typeChecker) checkTypeParamBounds(tps []*TypeParamInfo, subst map[string]Type, span cst.Span) {
	tc.checkTypeParamBoundsInternal(tps, subst, span, true)
}

func (tc *typeChecker) checkTypeParamBoundsInternal(tps []*TypeParamInfo, subst map[string]Type, span cst.Span, deferUnresolved bool) {
	for _, tp := range tps {
		if tp == nil || tp.IsEffectRow || len(tp.Bounds) == 0 {
			continue
		}
		actual, ok := subst[tp.Name]
		if !ok || actual == nil {
			continue
		}
		actual = Prune(actual)
		if IsErrorType(actual) {
			continue
		}
		if !deferUnresolved {
			actual = tc.defaultIntLitIfNeeded(actual)
		}
		if _, isIV := actual.(*InferVar); isIV {
			if deferUnresolved {
				keys := make([]string, 0, len(tps))
				vals := make([]Type, 0, len(tps))
				for _, p := range tps {
					if p != nil && !p.IsEffectRow {
						if v, exists := subst[p.Name]; exists {
							keys = append(keys, p.Name)
							vals = append(vals, v)
						}
					}
				}
				tc.deferred = append(tc.deferred, deferredConstraint{
					kind:       deferTypeParamBounds,
					span:       span,
					typeParams: []*TypeParamInfo{tp},
					substKeys:  keys,
					substVals:  vals,
				})
			}
			continue
		}

		for _, bound := range tp.Bounds {
			if bound == nil {
				continue
			}
			concreteBound := substTypeByMap(bound, subst)
			boundNT, ok := Prune(concreteBound).(*NamedType)
			if !ok {
				continue
			}
			if !tc.typeSatisfiesInterfaceBound(actual, boundNT) {
				if boundNT.Module == "" && boundNT.Name == "Eq" {
					tc.errorf(span, "SHR-TYPE-EQ-001",
						"type `%s` does not satisfy `Eq`", actual.String())
				} else {
					tc.errorf(span, "SHR-TYPE-BOUND",
						"type `%s` does not satisfy interface bound `%s`", actual.String(), boundNT.String())
				}
			}
		}
	}
}

func (tc *typeChecker) typeSatisfiesInterfaceBound(actual Type, bound *NamedType) bool {
	actual = Prune(actual)
	if bound.Module == "" && bound.Name == "Eq" {
		return SatisfiesEq(actual, tc.prog.LookupType)
	}
	if bound.Module == "" && bound.Name == "Ord" {
		return SatisfiesOrd(actual, tc.prog.LookupType)
	}
	if tp, ok := actual.(*TypeParamType); ok {
		for _, b := range tp.Bounds {
			if b != nil && b.Equal(bound) {
				return true
			}
		}
		return false
	}

	var forNT *NamedType
	switch v := actual.(type) {
	case *NamedType:
		forNT = v
	case *PrimType:
		forNT = &NamedType{Name: v.Kind.String(), Kind: SymBuiltin}
	default:
		return false
	}

	rec := tc.lookupImplForBoundWithIntLits(bound, forNT)
	if rec == nil || rec.Target == nil {
		return false
	}
	return rec.Target.Equal(bound)
}

func (tc *typeChecker) matchImplTypeWithIntLits(pattern, actual Type, bindings map[string]Type, preferInt32Only bool) bool {
	type intLitResolution struct {
		iv     *InferVar
		info   *intLitInfo
		target *PrimType
	}
	var resolutions []intLitResolution
	var match func(p, a Type) bool
	match = func(p, a Type) bool {
		p = Prune(p)
		a = Prune(a)
		if p == nil || a == nil {
			return p == a
		}
		if IsErrorType(p) || IsErrorType(a) {
			return true
		}
		if aiv, isIV := a.(*InferVar); isIV {
			if info := tc.intLits[aiv.ID]; info != nil {
				if pp, isPrim := p.(*PrimType); isPrim && (pp.Kind == PrimInt32 || pp.Kind == PrimInt64) {
					if pp.Kind == PrimInt32 && info.okInt64 && !info.okInt32 {
						return false
					}
					if preferInt32Only && info.okInt32 && pp.Kind != PrimInt32 {
						return false
					}
					resolutions = append(resolutions, intLitResolution{iv: aiv, info: info, target: pp})
					return true
				}
				if ptp, isTP := p.(*TypeParamType); isTP {
					if bound, exists := bindings[ptp.Name]; exists {
						return match(bound, a)
					}
					bindings[ptp.Name] = a
					return true
				}
				return false
			}
		}
		switch pv := p.(type) {
		case *TypeParamType:
			if bound, exists := bindings[pv.Name]; exists {
				return typesEqual(bound, a)
			}
			bindings[pv.Name] = a
			return true
		case *PrimType:
			av, ok := a.(*PrimType)
			return ok && pv.Kind == av.Kind
		case *NamedType:
			av, ok := a.(*NamedType)
			if !ok || pv.Module != av.Module || pv.Name != av.Name || len(pv.Args) != len(av.Args) {
				return false
			}
			for i := range pv.Args {
				if !match(pv.Args[i], av.Args[i]) {
					return false
				}
			}
			return true
		case *FnType:
			av, ok := a.(*FnType)
			if !ok || len(pv.Params) != len(av.Params) {
				return false
			}
			for i := range pv.Params {
				if pv.Params[i].Mutable != av.Params[i].Mutable {
					return false
				}
				if !match(pv.Params[i].Type, av.Params[i].Type) {
					return false
				}
			}
			if !match(pv.Return, av.Return) {
				return false
			}
			return pv.Effects.Equal(av.Effects)
		default:
			return typesEqual(p, a)
		}
	}

	if !match(pattern, actual) {
		return false
	}
	for _, res := range resolutions {
		tc.resolveIntLitTo(res.iv, res.info, res.target)
	}
	return true
}

func (tc *typeChecker) lookupImplForBoundWithIntLits(bound *NamedType, forNT *NamedType) *ImplRecord {
	if bound == nil || forNT == nil {
		return nil
	}
	if rec := tc.prog.LookupImplForBound(tc.mod, bound, forNT); rec != nil {
		return rec
	}
	for _, preferInt32 := range []bool{true, false} {
		for _, rec := range tc.prog.Impls {
			if rec == nil || rec.Target == nil || rec.ForType == nil {
				continue
			}
			if rec.IsTestFile && !tc.mod.IsTestFile {
				continue
			}
			if !rec.Target.Equal(bound) {
				continue
			}
			bindings := make(map[string]Type)
			if tc.matchImplTypeWithIntLits(rec.ForType, forNT, bindings, preferInt32) {
				return rec
			}
		}
	}
	return nil
}

func (tc *typeChecker) lookupImplForTypeWithIntLits(targetMod, targetName string, forNT *NamedType) *ImplRecord {
	if rec := tc.prog.LookupImplForType(tc.mod, targetMod, targetName, forNT); rec != nil {
		return rec
	}
	for _, preferInt32 := range []bool{true, false} {
		for _, rec := range tc.prog.Impls {
			if rec == nil || rec.Target == nil || rec.ForType == nil {
				continue
			}
			if rec.IsTestFile && !tc.mod.IsTestFile {
				continue
			}
			if rec.Target.Module != targetMod || rec.Target.Name != targetName {
				continue
			}
			bindings := make(map[string]Type)
			if tc.matchImplTypeWithIntLits(rec.ForType, forNT, bindings, preferInt32) {
				return rec
			}
		}
	}
	return nil
}

func (tc *typeChecker) findInterfaceMethodImplForType(nt *NamedType, methodName string) (*ImplRecord, *FnSig, map[string]Type) {
	// Pass 1: exact match without mutating polymorphic integer literal InferVars.
	for _, rec := range tc.prog.Impls {
		if rec == nil || rec.Target == nil || rec.ForType == nil || rec.Target.Kind != SymInterface {
			continue
		}
		if rec.IsTestFile && !tc.mod.IsTestFile {
			continue
		}
		bindings := make(map[string]Type)
		if !matchImplTypePattern(rec.ForType, nt, bindings) {
			continue
		}
		for _, m := range rec.Methods {
			if m != nil && m.Name == methodName {
				return rec, m, bindings
			}
		}
	}
	// Pass 2: resolve polymorphic integer literal InferVars (preferring Int32 when in range, then Int64).
	for _, preferInt32 := range []bool{true, false} {
		for _, rec := range tc.prog.Impls {
			if rec == nil || rec.Target == nil || rec.ForType == nil || rec.Target.Kind != SymInterface {
				continue
			}
			if rec.IsTestFile && !tc.mod.IsTestFile {
				continue
			}
			var matchedMethod *FnSig
			for _, m := range rec.Methods {
				if m != nil && m.Name == methodName {
					matchedMethod = m
					break
				}
			}
			if matchedMethod == nil {
				continue
			}
			bindings := make(map[string]Type)
			if tc.matchImplTypeWithIntLits(rec.ForType, nt, bindings, preferInt32) {
				return rec, matchedMethod, bindings
			}
		}
	}
	return nil, nil, nil
}

func (tc *typeChecker) freshSubstForTypeParams(tps []*TypeParamInfo) map[string]Type {
	if len(tps) == 0 {
		return nil
	}
	m := make(map[string]Type, len(tps))
	for _, tp := range tps {
		if tp != nil && !tp.IsEffectRow {
			m[tp.Name] = tc.freshInferVar()
		}
	}
	return m
}

func (tc *typeChecker) typeArgsFromSubst(tps []*TypeParamInfo, subst map[string]Type) []Type {
	var args []Type
	for _, tp := range tps {
		if tp != nil && !tp.IsEffectRow {
			args = append(args, subst[tp.Name])
		}
	}
	return args
}

func bindTypeParamsMap(tps []*TypeParamInfo, args []Type) map[string]Type {
	if len(tps) == 0 || len(args) == 0 {
		return nil
	}
	m := make(map[string]Type, len(tps))
	argIdx := 0
	for _, tp := range tps {
		if tp == nil || tp.IsEffectRow {
			continue
		}
		if argIdx < len(args) {
			m[tp.Name] = args[argIdx]
		}
		argIdx++
	}
	return m
}

func substTypeByMap(t Type, subst map[string]Type) Type {
	if t == nil || len(subst) == 0 {
		return t
	}
	p := Prune(t)
	switch v := p.(type) {
	case *TypeParamType:
		if rep, ok := subst[v.Name]; ok && rep != nil {
			return rep
		}
		return v
	case *NamedType:
		if len(v.Args) == 0 {
			return v
		}
		args := make([]Type, len(v.Args))
		changed := false
		for i, a := range v.Args {
			na := substTypeByMap(a, subst)
			args[i] = na
			if na != a {
				changed = true
			}
		}
		if !changed {
			return v
		}
		return &NamedType{Module: v.Module, Name: v.Name, Kind: v.Kind, Args: args}
	case *FnType:
		params := make([]FnParamType, len(v.Params))
		changed := false
		for i, fp := range v.Params {
			np := substTypeByMap(fp.Type, subst)
			params[i] = FnParamType{Name: fp.Name, Type: np, Mutable: fp.Mutable}
			if np != fp.Type {
				changed = true
			}
		}
		ret := substTypeByMap(v.Return, subst)
		if ret != v.Return {
			changed = true
		}
		if !changed {
			return v
		}
		return &FnType{Params: params, Return: ret, Effects: v.Effects}
	default:
		return p
	}
}

// -----------------------------------------------------------------------------
// `?` (TryExpr), `if`, `match`, `with`, `task scope`, `spawn`, Closures, Quantifiers
// -----------------------------------------------------------------------------

func (tc *typeChecker) checkTryExpr(e *cst.TryExpr, expected Type) (Type, *EffectRow) {
	if tc.inContractDepth > 0 {
		tc.errorf(e.Span, "SHR-CONTRACT-IMPURE",
			"contracts, assertions, and quantifiers cannot use `?`")
	}
	fn := tc.currentFn()
	if fn == nil {
		tc.errorf(e.Span, "SHR-TYPE-TRY", "`?` operator can only be used inside a function or closure")
		return tc.recordExpr(e, TypeError, EmptyEffectRow())
	}

	var operandExp Type
	if fn.inferredReturnVar == nil {
		if _, fnErr, fnIsRes := IsResultType(Prune(fn.returnType)); fnIsRes {
			okT := expected
			if okT == nil {
				okT = tc.freshInferVar()
			}
			operandExp = namedResult(okT, fnErr)
		} else if _, fnIsOpt := IsOptionType(Prune(fn.returnType)); fnIsOpt {
			innerT := expected
			if innerT == nil {
				innerT = tc.freshInferVar()
			}
			operandExp = namedOption(innerT)
		}
	}

	opType, eff := tc.checkExpr(e.X, operandExp)
	opPruned := Prune(opType)
	if IsErrorType(opPruned) {
		return tc.recordExpr(e, TypeError, eff)
	}

	if okT, errT, isRes := IsResultType(opPruned); isRes {
		fnRet := Prune(fn.returnType)
		if iv, isIV := fnRet.(*InferVar); isIV && tc.intLits[iv.ID] == nil {
			resRet := namedResult(tc.freshInferVar(), errT)
			tc.unify(iv, resRet)
			return tc.recordExpr(e, okT, eff)
		}
		_, fnErr, fnIsRes := IsResultType(fnRet)
		if !fnIsRes {
			tc.errorf(e.Span, "SHR-TYPE-TRY",
				"`?` on `Result<_, %s>` requires enclosing function to return `Result<_, %s>`, got `%s`",
				tc.displayType(errT), tc.displayType(errT), tc.displayType(fn.returnType))
			return tc.recordExpr(e, okT, eff)
		}
		if fn.inferredReturnVar != nil {
			if joinedErr, ok := tc.joinTypes(fnErr, errT); ok {
				if resNT, isNT := fnRet.(*NamedType); isNT && len(resNT.Args) == 2 {
					fn.inferredReturnVar.Resolved = namedResult(resNT.Args[0], joinedErr)
				}
			} else {
				tc.errorf(e.Span, "SHR-TYPE-TRY",
					"`?` error type `%s` does not match enclosing closure error type `%s`",
					tc.displayType(errT), tc.displayType(fnErr))
			}
		} else {
			if ok, reported := tc.checkSubtype(errT, fnErr, nil, false, e.Span); !ok && !reported {
				tc.errorf(e.Span, "SHR-TYPE-TRY",
					"`?` error type `%s` does not match enclosing function error type `%s`",
					tc.displayType(errT), tc.displayType(fnErr))
			}
		}
		return tc.recordExpr(e, okT, eff)
	}

	if innerT, isOpt := IsOptionType(opPruned); isOpt {
		fnRet := Prune(fn.returnType)
		if iv, isIV := fnRet.(*InferVar); isIV && tc.intLits[iv.ID] == nil {
			optRet := namedOption(tc.freshInferVar())
			tc.unify(iv, optRet)
			return tc.recordExpr(e, innerT, eff)
		}
		_, fnIsOpt := IsOptionType(fnRet)
		if !fnIsOpt {
			tc.errorf(e.Span, "SHR-TYPE-TRY",
				"`?` on `Option<_>` requires enclosing function to return `Option<_>`, got `%s`",
				tc.displayType(fn.returnType))
		}
		return tc.recordExpr(e, innerT, eff)
	}

	tc.errorf(e.Span, "SHR-TYPE-TRY",
		"`?` requires `Result<T, E>` or `Option<T>`, got `%s`", tc.displayType(opPruned))
	return tc.recordExpr(e, TypeError, eff)
}

func (tc *typeChecker) checkIfExpr(e *cst.IfExpr, expected Type) (Type, *EffectRow) {
	condType, condEff := tc.checkExpr(e.Cond, TypeBool)
	if !IsErrorType(condType) && !tc.unify(condType, TypeBool) {
		tc.errorf(e.Cond.NodeSpan(), "SHR-TYPE-MISMATCH",
			"`if` condition must have type `Bool`, got `%s`", tc.displayType(condType))
	}

	if e.Else == nil {
		_, thenEff := tc.checkBlockExpr(e.Then, TypeUnit, false)
		return tc.recordExpr(e, TypeUnit, condEff.Union(thenEff))
	}

	thenType, thenEff := tc.checkBlockExpr(e.Then, expected, false)
	elseExp := expected
	if elseExp == nil && !isNeverType(thenType) {
		elseExp = thenType
	}
	elseType, elseEff := tc.checkExpr(e.Else, elseExp)
	totalEff := condEff.Union(thenEff).Union(elseEff)

	if isNeverType(thenType) {
		return tc.recordExpr(e, elseType, totalEff)
	}
	if isNeverType(elseType) {
		return tc.recordExpr(e, thenType, totalEff)
	}
	if IsErrorType(thenType) || IsErrorType(elseType) {
		return tc.recordExpr(e, TypeError, totalEff)
	}
	if effJoined, ok := tc.tryJoinEffectHandles(e.Then, thenType, e.Else, elseType); ok {
		return tc.recordExpr(e, effJoined, totalEff)
	}
	if joined, ok := tc.joinTypes(thenType, elseType); ok {
		return tc.recordExpr(e, Prune(joined), totalEff)
	}
	tc.errorf(e.Span, "SHR-TYPE-MISMATCH",
		"`if` branches have incompatible types: `%s` vs `%s`",
		tc.displayType(thenType), tc.displayType(elseType))
	return tc.recordExpr(e, TypeError, totalEff)
}

func (tc *typeChecker) checkMatchExpr(e *cst.MatchExpr, expected Type) (Type, *EffectRow) {
	scrutType, scrutEff := tc.checkExpr(e.Scrutinee, nil)
	scrutType = tc.defaultIntLitIfNeeded(scrutType)
	totalEff := scrutEff

	var joinedType Type
	var firstExpr cst.Expr

	for _, arm := range e.Arms {
		if arm == nil {
			continue
		}
		armScope := tc.pushScope()
		tc.checkMatchArmPatterns(arm, scrutType)
		armHint := expected
		if armHint == nil && joinedType != nil && !isNeverType(joinedType) {
			armHint = joinedType
		}
		armType, armEff := tc.checkExpr(arm.Body, armHint)
		tc.popScope()
		armEff = tc.exitScopeForDerived(armScope, armType, armEff, true, arm.Span)
		totalEff = totalEff.Union(armEff)

		if isNeverType(armType) {
			if joinedType == nil {
				joinedType = typeNever
			}
			continue
		}
		if joinedType == nil || isNeverType(joinedType) {
			joinedType = armType
			firstExpr = arm.Body
			continue
		}
		if IsErrorType(joinedType) || IsErrorType(armType) {
			joinedType = TypeError
			continue
		}
		if effJoined, ok := tc.tryJoinEffectHandles(firstExpr, joinedType, arm.Body, armType); ok {
			joinedType = effJoined
			firstExpr = nil
		} else if j, ok := tc.joinTypes(joinedType, armType); ok {
			joinedType = j
		} else {
			tc.errorf(arm.Body.NodeSpan(), "SHR-TYPE-MISMATCH",
				"`match` arm has type `%s`, expected `%s`",
				tc.displayType(armType), tc.displayType(joinedType))
		}
	}

	tc.checkMatchExhaustive(e, scrutType)

	if joinedType == nil {
		joinedType = TypeUnit
	}
	return tc.recordExpr(e, Prune(joinedType), totalEff)
}

func (tc *typeChecker) checkMatchArmPatterns(arm *cst.MatchArm, scrutType Type) {
	if len(arm.Patterns) == 0 {
		return
	}
	if len(arm.Patterns) == 1 {
		tc.bindPattern(arm.Patterns[0], scrutType, false, nil)
		return
	}

	// OR pattern (`A | B`): verify every alternative binds the same variable names with compatible types.
	var firstOrder []string
	firstBindings := make(map[string]Type)

	for idx, pat := range arm.Patterns {
		var curOrder []string
		curBindings := make(map[string]Type)
		tc.collectPatternBindings(pat, scrutType, &curOrder, curBindings)

		if idx == 0 {
			firstOrder = curOrder
			firstBindings = curBindings
			continue
		}

		if len(curOrder) != len(firstOrder) {
			tc.errorf(pat.NodeSpan(), "SHR-MATCH-PATTERN",
				"OR-pattern alternatives must bind the same set of variables")
			continue
		}
		for _, name := range firstOrder {
			ct, exists := curBindings[name]
			if !exists {
				tc.errorf(pat.NodeSpan(), "SHR-MATCH-PATTERN",
					"OR-pattern alternative is missing variable binding %q", name)
				continue
			}
			if joined, ok := tc.joinTypes(firstBindings[name], ct); ok {
				firstBindings[name] = joined
			} else {
				tc.errorf(pat.NodeSpan(), "SHR-MATCH-PATTERN",
					"OR-pattern binding %q has incompatible types `%s` vs `%s`",
					name, tc.displayType(firstBindings[name]), tc.displayType(ct))
			}
		}
	}

	for _, name := range firstOrder {
		tc.bindPatternLocal(name, firstBindings[name], false, arm.Span)
	}
}

func (tc *typeChecker) bindPatternLocal(name string, t Type, mutable bool, span cst.Span) {
	if name == "" || name == "_" {
		return
	}
	if dh, ok := Prune(t).(*DerivedHandleType); ok {
		clonedDH := &DerivedHandleType{
			Effect:     dh.Effect,
			LocalName:  name,
			Provenance: derivedHandleEffRow(dh),
		}
		b := &localBinding{
			name:           name,
			typ:            clonedDH,
			mutable:        false,
			isDerived:      true,
			derivedEffMod:  dh.Effect.Module,
			derivedEffName: dh.Effect.Name,
			provenance:     clonedDH.Provenance.Clone(),
			span:           span,
		}
		tc.bindLocal(b)
		clonedDH.BindingID = b.id
		return
	}
	isDer := ContainsAnyEffectHandle(t)
	var prov *EffectRow
	if isDer {
		prov = extractDerivedProvenance(t)
	}
	tc.bindLocal(&localBinding{
		name:       name,
		typ:        t,
		mutable:    mutable && !isDer,
		isDerived:  isDer,
		provenance: prov,
		span:       span,
	})
}

func (tc *typeChecker) collectPatternBindings(pat cst.Pattern, scrutType Type, order *[]string, out map[string]Type) {
	tc.bindPattern(pat, scrutType, false, func(name string, t Type, span cst.Span) {
		if _, exists := out[name]; !exists {
			*order = append(*order, name)
		}
		out[name] = t
	})
}

func (tc *typeChecker) bindPattern(
	pat cst.Pattern,
	scrutType Type,
	mutable bool,
	collector func(name string, t Type, span cst.Span),
) {
	if pat == nil {
		return
	}
	emitBind := func(name string, t Type, span cst.Span) {
		if name == "" || name == "_" {
			return
		}
		if collector != nil {
			collector(name, t, span)
		} else {
			tc.bindPatternLocal(name, t, mutable, span)
		}
	}

	scrut := Prune(scrutType)
	switch p := pat.(type) {
	case *cst.WildcardPattern:
		return

	case *cst.IdentPattern:
		// Recognize Prelude `None` (no parens) when matching Option<T>.
		if p.Name == "None" {
			if _, isOpt := IsOptionType(scrut); isOpt {
				return
			}
		}
		if p.Name == "Some" || p.Name == "Ok" || p.Name == "Err" {
			if _, isOpt := IsOptionType(scrut); isOpt && p.Name == "Some" {
				tc.errorf(p.Span, "SHR-MATCH-PATTERN", "variant pattern `Some` requires a payload pattern `Some(...)`")
				return
			}
			if _, _, isRes := IsResultType(scrut); isRes && (p.Name == "Ok" || p.Name == "Err") {
				tc.errorf(p.Span, "SHR-MATCH-PATTERN", "variant pattern `%s` requires a payload pattern `%s(...)`", p.Name, p.Name)
				return
			}
		}
		// Uppercase identifier pattern is NEVER a wildcard catch-all (P1-7):
		// treat it as a unit enum variant pattern.
		if isASCIIUpperStart(p.Name) {
			if nt, ok := scrut.(*NamedType); ok {
				td := tc.prog.LookupType(nt.Module, nt.Name)
				if td != nil && td.Kind == SymEnum {
					for _, v := range td.Variants {
						if v != nil && v.Name == p.Name {
							if len(v.Payload) > 0 {
								tc.errorf(p.Span, "SHR-MATCH-PATTERN",
									"variant pattern `%s` requires %d payload pattern(s)", p.Name, len(v.Payload))
							}
							return
						}
					}
					tc.errorf(p.Span, "SHR-MATCH-PATTERN",
						"enum `%s` has no variant %q", td.Name, p.Name)
					return
				}
			}
			if !IsErrorType(scrut) {
				tc.errorf(p.Span, "SHR-MATCH-PATTERN",
					"uppercase identifier %q is not a valid pattern for `%s`; use a lowercase variable name or `_`",
					p.Name, tc.displayType(scrut))
			}
			return
		}
		emitBind(p.Name, scrut, p.Span)

	case *cst.LiteralPattern:
		var litType Type
		if intLit, ok := p.Literal.(*cst.IntLit); ok {
			litType, _ = tc.checkIntLit(intLit, p.Negated, scrut)
		} else {
			litType, _ = tc.checkExpr(p.Literal, scrut)
		}
		if !IsErrorType(scrut) && !IsErrorType(litType) && !tc.unify(litType, scrut) {
			tc.errorf(p.Span, "SHR-MATCH-PATTERN",
				"literal pattern of type `%s` does not match scrutinee type `%s`",
				tc.displayType(litType), tc.displayType(scrut))
		}

	case *cst.VariantPattern:
		enumTD, variant := tc.resolvePatternVariant(p, scrut)
		if enumTD == nil || variant == nil {
			return
		}

		// Extract scrutinee type args for payload substitution.
		var typeArgs []Type
		if nt, ok := scrut.(*NamedType); ok {
			if nt.Module != enumTD.Module || nt.Name != enumTD.Name {
				tc.errorf(p.Span, "SHR-MATCH-PATTERN",
					"variant `%s.%s` does not match scrutinee type `%s`",
					enumTD.Name, variant.Name, tc.displayType(scrut))
				return
			}
			typeArgs = nt.Args
		} else if !IsErrorType(scrut) {
			tc.errorf(p.Span, "SHR-MATCH-PATTERN",
				"variant pattern `%s` cannot match non-enum type `%s`",
				strings.Join(p.Path, "."), tc.displayType(scrut))
			return
		}

		if len(p.Args) != len(variant.Payload) {
			tc.errorf(p.Span, "SHR-MATCH-PATTERN",
				"variant `%s` has %d payload field(s), pattern provides %d",
				variant.Name, len(variant.Payload), len(p.Args))
		}

		for i, subPat := range p.Args {
			var subType Type = TypeError
			if i < len(variant.Payload) {
				subType = substituteTypeParams(variant.Payload[i], enumTD.TypeParams, typeArgs)
			}
			tc.bindPattern(subPat, subType, mutable, collector)
		}
	}
}

func (tc *typeChecker) resolvePatternVariant(p *cst.VariantPattern, scrut Type) (*TypeDeclInfo, *VariantInfo) {
	if len(p.Path) == 0 {
		return nil, nil
	}
	if len(p.Path) == 1 {
		if enumTD, v, ok := LookupPreludeVariant(p.Path[0]); ok {
			return enumTD, v
		}
		// Also check if scrutinee enum has a variant with this name.
		if nt, ok := Prune(scrut).(*NamedType); ok {
			td := tc.prog.LookupType(nt.Module, nt.Name)
			if td != nil && td.Kind == SymEnum {
				for _, v := range td.Variants {
					if v != nil && v.Name == p.Path[0] {
						return td, v
					}
				}
			}
		}
		tc.errorf(p.Span, "SHR-MATCH-PATTERN", "unknown variant pattern %q", p.Path[0])
		return nil, nil
	}

	enumPath := p.Path[:len(p.Path)-1]
	varName := p.Path[len(p.Path)-1]
	td, ok := tc.resolveTypePathDecl(enumPath, p.Span)
	if !ok || td == nil || td.Kind != SymEnum {
		tc.errorf(p.Span, "SHR-MATCH-PATTERN", "unknown enum `%s` in pattern", strings.Join(enumPath, "."))
		return nil, nil
	}
	for _, v := range td.Variants {
		if v != nil && v.Name == varName {
			return td, v
		}
	}
	tc.errorf(p.Span, "SHR-MATCH-PATTERN", "enum `%s` has no variant %q", td.Name, varName)
	return nil, nil
}

func isASCIIUpperStart(s string) bool {
	return len(s) > 0 && s[0] >= 'A' && s[0] <= 'Z'
}

func isWildcardPattern(pat cst.Pattern) bool {
	switch p := pat.(type) {
	case *cst.WildcardPattern:
		return true
	case *cst.IdentPattern:
		return p != nil && !isASCIIUpperStart(p.Name)
	default:
		return false
	}
}

func (tc *typeChecker) checkMatchExhaustive(e *cst.MatchExpr, scrutType Type) {
	scrut := Prune(scrutType)
	if scrut == nil || IsErrorType(scrut) {
		return
	}

	var rows [][]cst.Pattern
	for _, arm := range e.Arms {
		if arm == nil {
			continue
		}
		for _, pat := range arm.Patterns {
			if pat != nil {
				rows = append(rows, []cst.Pattern{pat})
			}
		}
	}

	if tc.isPatternMatrixExhaustive([]Type{scrut}, rows, 0) {
		return
	}

	// Produce helpful diagnostic tailored to scrutinee kind.
	if prim, ok := scrut.(*PrimType); ok && prim.Kind == PrimBool {
		tc.errorf(e.Span, "SHR-MATCH-NONEXHAUSTIVE",
			"non-exhaustive `match` on `Bool` (must cover both `true` and `false` or include `_`)")
		return
	}

	if nt, ok := scrut.(*NamedType); ok {
		td := tc.prog.LookupType(nt.Module, nt.Name)
		if td != nil && td.Kind == SymEnum {
			var missing []string
			for _, v := range td.Variants {
				if v == nil {
					continue
				}
				payloadTypes := make([]Type, len(v.Payload))
				for i, pt := range v.Payload {
					payloadTypes[i] = substituteTypeParams(pt, td.TypeParams, nt.Args)
				}
				specRows := specializeVariantRows(rows, v.Name, len(payloadTypes))
				if !tc.isPatternMatrixExhaustive(payloadTypes, specRows, 0) {
					missing = append(missing, v.Name)
				}
			}
			if len(missing) > 0 {
				tc.errorf(e.Span, "SHR-MATCH-NONEXHAUSTIVE",
					"non-exhaustive `match` on `%s`: missing or incomplete variant(s) %s",
					td.Name, strings.Join(missing, ", "))
				return
			}
		}
	}

	tc.errorf(e.Span, "SHR-MATCH-NONEXHAUSTIVE",
		"non-exhaustive `match` on `%s`: wildcard `_` or binding pattern is required", tc.displayType(scrut))
}

func specializeVariantRows(rows [][]cst.Pattern, varName string, arity int) [][]cst.Pattern {
	var out [][]cst.Pattern
	for _, row := range rows {
		if len(row) == 0 {
			continue
		}
		first := row[0]
		rest := row[1:]
		if isWildcardPattern(first) {
			expanded := make([]cst.Pattern, 0, arity+len(rest))
			for i := 0; i < arity; i++ {
				expanded = append(expanded, &cst.WildcardPattern{})
			}
			expanded = append(expanded, rest...)
			out = append(out, expanded)
			continue
		}
		switch p := first.(type) {
		case *cst.IdentPattern:
			if p != nil && p.Name == varName && arity == 0 {
				expanded := make([]cst.Pattern, len(rest))
				copy(expanded, rest)
				out = append(out, expanded)
			}
		case *cst.VariantPattern:
			if p != nil && len(p.Path) > 0 && p.Path[len(p.Path)-1] == varName && len(p.Args) == arity {
				expanded := make([]cst.Pattern, 0, arity+len(rest))
				expanded = append(expanded, p.Args...)
				expanded = append(expanded, rest...)
				out = append(out, expanded)
			}
		}
	}
	return out
}

const maxPatternMatrixDepth = 64

func allWildcardRow(row []cst.Pattern) bool {
	for _, p := range row {
		if p != nil && !isWildcardPattern(p) {
			return false
		}
	}
	return true
}

func (tc *typeChecker) isPatternMatrixExhaustive(types []Type, rows [][]cst.Pattern, depth int) bool {
	if len(rows) == 0 {
		return false
	}
	if len(types) == 0 {
		return true
	}
	for _, row := range rows {
		if allWildcardRow(row) {
			return true
		}
	}
	if depth > maxPatternMatrixDepth {
		return false
	}

	restTypes := types[1:]

	// Maranget default-matrix rule: if every row has a wildcard (or nil) in
	// column 0, drop column 0 without expanding constructors. This avoids
	// infinite recursion on recursive enums (e.g. Tree) and exponential blowup
	// on wide tuples/variants with wildcard sub-patterns.
	allWildcard := true
	for _, row := range rows {
		if len(row) > 0 && row[0] != nil && !isWildcardPattern(row[0]) {
			allWildcard = false
			break
		}
	}
	if allWildcard {
		defaultRows := make([][]cst.Pattern, 0, len(rows))
		for _, row := range rows {
			if len(row) > 0 {
				defaultRows = append(defaultRows, row[1:])
			}
		}
		return tc.isPatternMatrixExhaustive(restTypes, defaultRows, depth)
	}

	t0 := Prune(types[0])
	if t0 == nil || IsErrorType(t0) {
		return true
	}

	// Bool: finite 2-element domain {false, true}.
	if prim, ok := t0.(*PrimType); ok {
		switch prim.Kind {
		case PrimBool:
			var trueRows, falseRows [][]cst.Pattern
			for _, row := range rows {
				if len(row) == 0 {
					continue
				}
				if isWildcardPattern(row[0]) {
					trueRows = append(trueRows, row[1:])
					falseRows = append(falseRows, row[1:])
				} else if lp, ok := row[0].(*cst.LiteralPattern); ok && lp != nil {
					if bl, ok := lp.Literal.(*cst.BoolLit); ok && bl != nil {
						if bl.Value {
							trueRows = append(trueRows, row[1:])
						} else {
							falseRows = append(falseRows, row[1:])
						}
					}
				}
			}
			return tc.isPatternMatrixExhaustive(restTypes, trueRows, depth+1) &&
				tc.isPatternMatrixExhaustive(restTypes, falseRows, depth+1)

		case PrimUnit:
			var unitRows [][]cst.Pattern
			for _, row := range rows {
				if len(row) == 0 {
					continue
				}
				if isWildcardPattern(row[0]) {
					unitRows = append(unitRows, row[1:])
				} else if lp, ok := row[0].(*cst.LiteralPattern); ok && lp != nil {
					if _, ok := lp.Literal.(*cst.UnitLit); ok {
						unitRows = append(unitRows, row[1:])
					}
				}
			}
			return tc.isPatternMatrixExhaustive(restTypes, unitRows, depth+1)
		}
	}

	// Enum: finite tagged sum domain (recursing into all payload fields).
	if nt, ok := t0.(*NamedType); ok {
		td := tc.prog.LookupType(nt.Module, nt.Name)
		if td != nil && td.Kind == SymEnum {
			for _, v := range td.Variants {
				if v == nil {
					continue
				}
				specTypes := make([]Type, 0, len(v.Payload)+len(restTypes))
				for _, pt := range v.Payload {
					specTypes = append(specTypes, substituteTypeParams(pt, td.TypeParams, nt.Args))
				}
				specTypes = append(specTypes, restTypes...)
				specRows := specializeVariantRows(rows, v.Name, len(v.Payload))
				if !tc.isPatternMatrixExhaustive(specTypes, specRows, depth+1) {
					return false
				}
			}
			return true
		}
	}

	// Open / infinite domain (Int32, Int64, Float64, String, Bytes, Struct, etc.):
	// requires a wildcard / lowercase variable pattern in column 0.
	var defaultRows [][]cst.Pattern
	for _, row := range rows {
		if len(row) > 0 && isWildcardPattern(row[0]) {
			defaultRows = append(defaultRows, row[1:])
		}
	}
	return tc.isPatternMatrixExhaustive(restTypes, defaultRows, depth)
}

// -----------------------------------------------------------------------------
// `with` Expression, Handler Resolution, Shadowing & `@sealed`
// -----------------------------------------------------------------------------

func (tc *typeChecker) resolveEffectByName(name string, span cst.Span) (*TypeDeclInfo, bool) {
	if td, ok := tc.mod.Types[name]; ok {
		if td.Kind != SymEffect {
			tc.errorf(span, "SHR-EFFECT-NOT-EFFECT", "%q is a `%s`, not an `effect`", name, td.Kind)
			return nil, false
		}
		return td, true
	}
	if imp := tc.lookupImport(name); imp != nil {
		srcMod := tc.prog.moduleByPath[imp.SourceModule]
		if srcMod != nil {
			if td, ok := srcMod.Types[imp.SourceName]; ok {
				if td.Kind != SymEffect {
					tc.errorf(span, "SHR-EFFECT-NOT-EFFECT", "%q is a `%s`, not an `effect`", name, td.Kind)
					return nil, false
				}
				return td, true
			}
		}
	}
	tc.errorf(span, "SHR-RES-EFFECT-001", "unknown effect %q in `with` binding", name)
	return nil, false
}

// resolveHandlerForEffect verifies that handlerExpr (of type handlerType) satisfies
// effect (effMod, effName). Returns:
//   - bg: background/provenance effect row
//   - exemptFromShadow: true ONLY when handler is a derived handle whose provenance
//     traces to the active ambient effect (effMod, effName); NEVER true for a Mode B param!
//   - isHandleEdge: true when wiring a derived or Mode B handle (for HandlerWiringEdge.IsDerived)
//   - ok: whether handler is valid for effect
func (tc *typeChecker) resolveHandlerForEffect(
	effMod, effName string,
	handlerExpr cst.Expr,
	handlerType Type,
	span cst.Span,
) (bg *EffectRow, exemptFromShadow bool, isHandleEdge bool, implRec *ImplRecord, ok bool) {
	hp := Prune(handlerType)
	if hp == nil || IsErrorType(hp) {
		return EmptyEffectRow(), false, false, nil, false
	}

	// 1. Derived handle (`let tx = Db.beginTx().await?`, or joined Mode B handle `if c { a } else { b }`).
	if dh, isDH := hp.(*DerivedHandleType); isDH {
		if dh.Effect != nil && dh.Effect.Module == effMod && dh.Effect.Name == effName {
			var prov *EffectRow
			if dh.BindingID != 0 {
				prov = NewEffectRow(UsesAtomWithID(dh.LocalName, dh.BindingID))
			} else if dh.Provenance != nil && !dh.Provenance.IsEmpty() {
				prov = dh.Provenance.Clone()
			} else {
				tc.errorf(span, "SHR-EFFECT-PROVENANCE",
					"cannot determine provenance of derived handle for effect `%s`", effName)
				return EmptyEffectRow(), false, false, nil, false
			}
			derivedFromAmbient := tc.isProvenanceDerivedFrom(dh.Provenance, effMod, effName)
			return prov, derivedFromAmbient, true, nil, true
		}
		tc.errorf(span, "SHR-EFFECT-NO-IMPL",
			"derived handle for `%s` cannot satisfy effect `%s`", dh.Effect.Name, effName)
		return EmptyEffectRow(), false, false, nil, false
	}

	// 2. Mode B effect parameter (`dst: Db`).
	// Fail-closed provenance: only a bare local identifier has statically trackable Mode B provenance.
	// A Mode B parameter is NEVER exempt from `@sealed` or blind shadowing when ambient `E` is active (P0-6).
	if nt, isNT := hp.(*NamedType); isNT && nt.Kind == SymEffect {
		if nt.Module == effMod && nt.Name == effName {
			if idExpr, isID := unwrapParenExpr(handlerExpr).(*cst.IdentExpr); isID && idExpr != nil {
				if b := tc.lookupLocal(idExpr.Name); b != nil && b.id != 0 {
					return NewEffectRow(UsesAtomWithID(b.name, b.id)), false, true, nil, true
				}
			}
			tc.errorf(span, "SHR-EFFECT-PROVENANCE",
				"cannot determine provenance of effect handle expression for `%s`", effName)
			return EmptyEffectRow(), false, false, nil, false
		}
		tc.errorf(span, "SHR-EFFECT-NO-IMPL",
			"effect handle `%s` does not match expected effect `%s`", nt.Name, effName)
		return EmptyEffectRow(), false, false, nil, false
	}

	// 3. Concrete type implementing `impl E for T effects { B }` (respecting test isolation, generic args & int lits).
	if iv, isIV := hp.(*InferVar); isIV && tc.intLits[iv.ID] != nil {
		hp = tc.defaultIntLitIfNeeded(hp)
	}
	var forNT *NamedType
	switch v := hp.(type) {
	case *NamedType:
		forNT = v
	case *PrimType:
		forNT = &NamedType{Name: v.Kind.String(), Kind: SymBuiltin}
	default:
		tc.errorf(span, "SHR-EFFECT-NO-IMPL",
			"type `%s` does not implement effect `%s`", tc.displayType(hp), effName)
		return EmptyEffectRow(), false, false, nil, false
	}

	rec := tc.lookupImplForTypeWithIntLits(effMod, effName, forNT)
	if rec == nil {
		tc.errorf(span, "SHR-EFFECT-NO-IMPL",
			"type `%s` does not implement effect `%s`", tc.displayType(hp), effName)
		return EmptyEffectRow(), false, false, nil, false
	}
	return rec.BackgroundEffects.Clone(), false, false, rec, true
}

func (tc *typeChecker) checkWithExpr(w *cst.WithExpr, expected Type) (Type, *EffectRow) {
	hasWhy := hasAttr(w.Attrs, "why")
	handlerEvalEff := EmptyEffectRow()
	addedBgEff := EmptyEffectRow()
	erasedAtoms := make([]EffectAtom, 0, len(w.Bindings))
	pushedCount := 0

	// Evaluate all handler expressions in the OUTER environment before binding any.
	type resolvedBinding struct {
		binding          *cst.WithBinding
		effDecl          *TypeDeclInfo
		bg               *EffectRow
		exemptFromShadow bool
		isHandleEdge     bool
		implRec          *ImplRecord
		hType            Type
		span             cst.Span
	}
	resolved := make([]resolvedBinding, 0, len(w.Bindings))

	for _, b := range w.Bindings {
		if b == nil {
			continue
		}
		effDecl, okEff := tc.resolveEffectByName(b.Effect, b.Span)
		ht, he := tc.checkExpr(b.Handler, nil)
		handlerEvalEff = handlerEvalEff.Union(he)
		if !okEff || effDecl == nil {
			continue
		}
		bg, exemptFromShadow, isHandleEdge, implRec, okImpl := tc.resolveHandlerForEffect(effDecl.Module, effDecl.Name, b.Handler, ht, b.Handler.NodeSpan())
		if !okImpl {
			continue
		}
		if implRec != nil {
			tc.prog.WithBindingImpls[b] = implRec
		}
		resolved = append(resolved, resolvedBinding{
			binding:          b,
			effDecl:          effDecl,
			bg:               bg,
			exemptFromShadow: exemptFromShadow,
			isHandleEdge:     isHandleEdge,
			implRec:          implRec,
			hType:            ht,
			span:             b.Span,
		})
	}

	for _, rb := range resolved {
		effDecl := rb.effDecl
		isDecorator := !rb.isHandleEdge && rb.bg != nil && rb.bg.ContainsNamed(effDecl.Module, effDecl.Name)

		// Shadowing & @sealed checks (00_language_spec.md section 4.5).
		if tc.isEffectActive(effDecl.Module, effDecl.Name) && !rb.exemptFromShadow && !isDecorator {
			if effDecl.Sealed && !tc.mod.IsTestFile {
				tc.errorf(rb.span, "SHR-EFFECT-SEALED-SHADOW",
					"blind shadowing of `@sealed` effect `%s` is forbidden in production code", effDecl.Name)
			} else if !hasWhy {
				tc.errorf(rb.span, "SHR-EFFECT-SHADOW",
					"blind shadowing of active effect `%s` requires a `@why(\"...\")` rationale", effDecl.Name)
			}
		}

		// Record HandlerWiringEdge for PR diff auditing.
		tc.prog.WiringEdges = append(tc.prog.WiringEdges, HandlerWiringEdge{
			Module:       tc.mod.Path,
			CallerFn:     tc.currentEnclosingFnName(),
			EffectModule: effDecl.Module,
			EffectName:   effDecl.Name,
			HandlerType:  tc.displayType(rb.hType),
			IsTestFile:   tc.mod.IsTestFile,
			IsDerived:    rb.isHandleEdge,
			HasWhy:       hasWhy,
			Span:         rb.span,
		})

		erasedAtoms = append(erasedAtoms, NamedEffectAtom(effDecl.Module, effDecl.Name))
		addedBgEff = addedBgEff.Union(rb.bg)
		tc.activeWith = append(tc.activeWith, activeWithEntry{effMod: effDecl.Module, effName: effDecl.Name})
		pushedCount++
	}

	bodyType, bodyEff := tc.checkBlockExpr(w.Body, expected, false)
	tc.activeWith = tc.activeWith[:len(tc.activeWith)-pushedCount]

	if ContainsAnyEffectHandle(bodyType) {
		tc.errorf(w.Span, "SHR-EFFECT-DERIVED-ESCAPE",
			"derived effect handle cannot escape the `with` block")
	}

	erasedRow := NewEffectRow(erasedAtoms...)
	finalEff := handlerEvalEff.Union(bodyEff.Subtract(erasedRow)).Union(addedBgEff)
	return tc.recordExpr(w, bodyType, finalEff)
}

// -----------------------------------------------------------------------------
// Structured Concurrency (`task scope` / `spawn`)
// -----------------------------------------------------------------------------

func (tc *typeChecker) checkTaskScopeExpr(e *cst.TaskScopeExpr, expected Type) (Type, *EffectRow) {
	tc.taskScopeDepth++
	bodyType, bodyEff := tc.checkBlockExpr(e.Body, expected, false)
	tc.taskScopeDepth--

	if ContainsTask(bodyType) {
		tc.errorf(e.Span, "SHR-TASK-ESCAPE",
			"`Task<T>` cannot escape as the result of `task scope`")
	}
	if ContainsAnyEffectHandle(bodyType) {
		tc.errorf(e.Span, "SHR-EFFECT-DERIVED-ESCAPE",
			"effect handle cannot escape as the result of `task scope`")
	}

	finalEff := bodyEff.Union(NewEffectRow(SuspendsAtom()))
	return tc.recordExpr(e, bodyType, finalEff)
}

func (tc *typeChecker) checkSpawnExpr(e *cst.SpawnExpr, expected Type) (Type, *EffectRow) {
	var bodyExp Type
	if expected != nil {
		if inner, isTask := IsTaskType(Prune(expected)); isTask {
			bodyExp = inner
		}
	}

	tc.spawnDepth++
	bodyType, bodyEff := tc.checkBlockExpr(e.Body, bodyExp, false)
	tc.spawnDepth--

	if ContainsTask(bodyType) {
		tc.errorf(e.Span, "SHR-TASK-ESCAPE",
			"`spawn` block cannot return a `Task<T>`")
	}
	if ContainsAnyEffectHandle(bodyType) {
		tc.errorf(e.Span, "SHR-EFFECT-DERIVED-ESCAPE",
			"effect handle cannot escape a `spawn` block")
	}

	taskType := &NamedType{
		Name: "Task",
		Kind: SymBuiltin,
		Args: []Type{bodyType},
	}
	// All effects inside spawn (plus suspends) propagate into the enclosing task scope.
	spawnEff := bodyEff.Union(NewEffectRow(SuspendsAtom()))
	return tc.recordExpr(e, taskType, spawnEff)
}

// -----------------------------------------------------------------------------
// Closures & Quantifiers
// -----------------------------------------------------------------------------

func (tc *typeChecker) checkClosureExpr(e *cst.ClosureExpr, expected Type) (Type, *EffectRow) {
	var expFn *FnType
	if expected != nil {
		if fn, ok := Prune(expected).(*FnType); ok {
			expFn = fn
		}
	}

	paramTypes := make([]FnParamType, 0, len(e.Params))
	for i, p := range e.Params {
		if p == nil {
			continue
		}
		var pt Type
		if p.Type != nil {
			pt = tc.prog.ResolveTypeInModule(tc.mod, tc.currentTypeParamMap(), p.Type)
			if ContainsTask(pt) {
				tc.errorf(p.Span, "SHR-TASK-ESCAPE", "`Task<T>` cannot appear in closure parameter type")
			}
		} else if expFn != nil && i < len(expFn.Params) {
			pt = expFn.Params[i].Type
		} else {
			pt = tc.freshInferVar()
		}
		paramTypes = append(paramTypes, FnParamType{Name: p.Name, Type: pt})
	}

	var retExp Type
	var inferredRetIV *InferVar
	if expFn != nil {
		retExp = expFn.Return
	} else {
		inferredRetIV = tc.freshInferVar()
		retExp = inferredRetIV
	}

	// Inherit enclosing `self` / `actorDecl` so closures inside immutable value methods
	// can read `self.field`, while `mut self` and actor `self.<state>` remain forbidden (P1-10).
	enclosingFn := tc.currentFn()
	var inheritedSelfType Type
	var inheritedSelfMut bool
	var inheritedActor *TypeDeclInfo
	if enclosingFn != nil {
		inheritedSelfType = enclosingFn.selfType
		inheritedSelfMut = enclosingFn.selfMutable
		inheritedActor = enclosingFn.actorDecl
	}

	prevTaskDepth := tc.taskScopeDepth
	prevInContract := tc.inContractDepth
	tc.taskScopeDepth = 0
	tc.inContractDepth = 0
	tc.closureDepth++

	var declaredClosureEff *EffectRow
	if expFn != nil && expFn.Effects != nil {
		declaredClosureEff = expFn.Effects
	}

	tc.pushFn(&fnContext{
		name:              "",
		returnType:        retExp,
		inferredReturnVar: inferredRetIV,
		declaredEffects:   declaredClosureEff,
		isClosure:         true,
		selfType:          inheritedSelfType,
		selfMutable:       inheritedSelfMut,
		actorDecl:         inheritedActor,
		isExclusive:       false,
		isActorMethod:     inheritedActor != nil,
	})
	tc.pushScope()
	for i, p := range e.Params {
		if p == nil || p.Name == "" || p.Name == "_" {
			continue
		}
		tc.bindLocal(&localBinding{
			name:    p.Name,
			typ:     paramTypes[i].Type,
			mutable: false,
			span:    p.Span,
		})
	}

	bodyType, bodyEff := tc.checkExpr(e.Body, retExp)
	tc.popScope()
	tc.popFn()

	tc.closureDepth--
	tc.taskScopeDepth = prevTaskDepth
	tc.inContractDepth = prevInContract

	finalRet := bodyType
	if isNeverType(bodyType) {
		finalRet = Prune(retExp)
	} else if !IsErrorType(bodyType) && !IsErrorType(retExp) {
		if inferredRetIV != nil {
			if joined, ok := tc.joinTypes(retExp, bodyType); ok {
				finalRet = Prune(joined)
			} else {
				tc.errorf(e.Body.NodeSpan(), "SHR-TYPE-MISMATCH",
					"closure body has type `%s`, expected `%s`",
					tc.displayType(bodyType), tc.displayType(retExp))
				finalRet = Prune(retExp)
			}
		} else if typeContainsRowVar(retExp) {
			// Preserve actual body return type so outer row-polymorphic calls bind row vars.
			finalRet = Prune(bodyType)
		} else {
			if ok, reported := tc.checkSubtype(bodyType, retExp, nil, false, e.Body.NodeSpan()); !ok && !reported {
				tc.errorf(e.Body.NodeSpan(), "SHR-TYPE-MISMATCH",
					"closure body has type `%s`, expected `%s`",
					tc.displayType(bodyType), tc.displayType(retExp))
			}
			finalRet = Prune(retExp)
		}
	}

	if ContainsTask(finalRet) {
		tc.errorf(e.Span, "SHR-TASK-ESCAPE", "closure cannot return `Task<T>`")
	}
	if ContainsAnyEffectHandle(finalRet) {
		tc.errorf(e.Span, "SHR-EFFECT-DERIVED-ESCAPE", "closure cannot return an effect handle")
	}

	closureType := &FnType{
		Params:  paramTypes,
		Return:  finalRet,
		Effects: bodyEff.Clone(),
	}
	// Creating a closure value itself has no immediate effects; its effects live in its FnType.
	return tc.recordExpr(e, closureType, EmptyEffectRow())
}

func (tc *typeChecker) checkQuantifierExpr(e *cst.QuantifierExpr) (Type, *EffectRow) {
	var varType Type = TypeError
	domEff := EmptyEffectRow()

	if e.Domain != nil {
		dt, de := tc.checkExpr(e.Domain, nil)
		domEff = de
		dp := Prune(dt)
		if elem, ok := IsRangeType(dp); ok {
			varType = tc.defaultIntLitIfNeeded(elem)
		} else if elem, ok := IsListType(dp); ok {
			varType = elem
		} else if elem, ok := IsSetType(dp); ok {
			varType = elem
		} else if k, v, ok := IsMapType(dp); ok {
			varType = namedMapEntry(k, v)
		} else if !IsErrorType(dp) {
			tc.errorf(e.Domain.NodeSpan(), "SHR-TYPE-MISMATCH",
				"`%s` domain must be `Range<T>`, `List<T>`, `Set<T>`, or `Map<K, V>`, got `%s`",
				e.Kind, tc.displayType(dp))
		}
	}

	if e.Type != nil {
		ann := tc.prog.ResolveTypeInModule(tc.mod, tc.currentTypeParamMap(), e.Type)
		if e.Domain != nil && !IsErrorType(varType) && !IsErrorType(ann) {
			if ok, reported := tc.checkSubtype(varType, ann, nil, false, e.Type.NodeSpan()); !ok && !reported {
				tc.errorf(e.Type.NodeSpan(), "SHR-TYPE-MISMATCH",
					"`%s` bound variable %q annotated as `%s`, but domain yields `%s`",
					e.Kind, e.Var, tc.displayType(ann), tc.displayType(varType))
			}
		}
		varType = ann
	}

	tc.pushScope()
	tc.bindLocal(&localBinding{
		name:    e.Var,
		typ:     varType,
		mutable: false,
		span:    e.Span,
	})
	tc.inContractDepth++
	bt, be := tc.checkExpr(e.Body, TypeBool)
	tc.inContractDepth--
	tc.popScope()

	eff := domEff.Union(be)
	if !IsErrorType(bt) && !tc.unify(bt, TypeBool) {
		tc.errorf(e.Body.NodeSpan(), "SHR-CONTRACT-TYPE",
			"`%s` body must have type `Bool`, got `%s`", e.Kind, tc.displayType(bt))
	}
	if !eff.IsEmpty() {
		tc.errorf(e.Span, "SHR-CONTRACT-IMPURE",
			"`%s` quantifier must be pure (`effects {}`), got %s", e.Kind, eff.String())
	}
	return tc.recordExpr(e, TypeBool, eff)
}
