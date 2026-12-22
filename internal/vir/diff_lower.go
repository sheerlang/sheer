package vir

import (
	"fmt"
	"strings"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/sir"
)

// -----------------------------------------------------------------------------
// M4: Relational Diff Lowering with ONE Shared Type Table
// -----------------------------------------------------------------------------
//
// Design invariants (per phase5_mandatory_patches.md M4 & phase5_blueprint_rev2.md P0-1/P0-5):
//   1. ONE shared TypeRegistry across BaseProg and HeadProg: types with identical
//      recursive structural shape share a SINGLE SMT sort!
//   2. TypeInv_base and TypeInv_head, unfolded pure helpers, and unfolded consts
//      evaluate independently against BaseProg ("base__") and HeadProg ("head__").
//   3. If a nominal struct/actor changed shape (e.g. private fields or actor state),
//      bridge x_base and x_head by equating fields with identical name AND ShapeKey.
//      If unbridgeable (e.g. changed-shape type nested inside a collection), mark
//      Unbridgeable = true so Wave 2A emits SHR-DIFF-P0-VERIFY-INCOMPLETE.

// DiffContext holds a shared TypeRegistry and dual progEnvs for relational `sheer diff` VCs.
type DiffContext struct {
	BaseProg    *sir.Program
	HeadProg    *sir.Program
	Registry    *TypeRegistry
	baseEnv     *progEnv
	headEnv     *progEnv
	Diagnostics []cst.Diagnostic
	vcSeq       int
}

// DiffVCResult is the outcome of constructing a single relational diff VC.
type DiffVCResult struct {
	VC           *VC
	Unbridgeable bool
	Reason       string
	Diagnostics  []cst.Diagnostic
}

// BuildDiffContext creates a DiffContext with ONE shared TypeRegistry pre-populated
// with all types from both baseProg and headProg.
func BuildDiffContext(baseProg, headProg *sir.Program) *DiffContext {
	reg := NewTypeRegistry()
	ctx := &DiffContext{
		BaseProg: baseProg,
		HeadProg: headProg,
		Registry: reg,
	}
	ctx.baseEnv = newProgEnv(baseProg, reg, "base__", &ctx.Diagnostics)
	ctx.headEnv = newProgEnv(headProg, reg, "head__", &ctx.Diagnostics)

	preRegisterProgramTypes(baseProg, ctx.baseEnv)
	preRegisterProgramTypes(headProg, ctx.headEnv)
	reg.FinalizeInhabitation()
	return ctx
}

// Preamble emits the single shared SMT-LIB2 session preamble covering all types,
// datatypes, equality predicates, and helper UFs registered across base and head.
// Call this AFTER building all diff VCs so any lazily registered UFs are included.
func (d *DiffContext) Preamble() []string {
	return d.Registry.EmitPreamble()
}

// pairBridge binds a shared symbol (when baseType and headType have the exact same
// structural ShapeKey) or a bridged (x_base, x_head) pair equated on matching fields.
type bridgedPair struct {
	baseExpr     Expr
	headExpr     Expr
	shared       bool
	unbridgeable bool
	reason       string
}

func (d *DiffContext) bridgeSymbol(
	fnCtx *fnLowerCtx,
	baseName string,
	baseType sir.Type,
	headType sir.Type,
	role string,
	sheerVar string,
	paramIdx int,
	hyps *[]Expr,
) bridgedPair {
	baseShape := ShapeKey(baseType, d.baseEnv.lookupType)
	headShape := ShapeKey(headType, d.headEnv.lookupType)
	baseEn := d.Registry.Register(baseType, d.baseEnv.lookupType)
	headEn := d.Registry.Register(headType, d.headEnv.lookupType)

	// Fast path (M4): identical recursive structural shape -> SINGLE shared SMT sort & symbol!
	if baseShape == headShape && baseEn.ID == headEn.ID {
		sym := declareSymWithSort(fnCtx, baseName, baseEn.Sort, baseType)
		fnCtx.addWitness(sym.StrVal, role, sheerVar, baseType, paramIdx)
		return bridgedPair{baseExpr: sym, headExpr: sym, shared: true}
	}

	// Private-field or actor-ctor shape change bridge: distinct symbols equated on matching (name, shape) fields.
	if (baseEn.Kind == TEStruct && headEn.Kind == TEStruct) || (baseEn.Kind == TEActor && headEn.Kind == TEActor) {
		bSym := declareSymWithSort(fnCtx, baseName+"_base", baseEn.Sort, baseType)
		hSym := declareSymWithSort(fnCtx, baseName+"_head", headEn.Sort, headType)
		fnCtx.addWitness(bSym.StrVal, role, sheerVar, baseType, paramIdx)

		for _, bf := range baseEn.Fields {
			for _, hf := range headEn.Fields {
				if bf.Name != hf.Name {
					continue
				}
				if bf.Entry.ID == hf.Entry.ID {
					*hyps = append(*hyps, d.Registry.emitEqualityEntry(bf.Entry,
						CallExpr(bf.Selector, bf.Type, bSym),
						CallExpr(hf.Selector, hf.Type, hSym),
					))
				} else if bf.Entry.Kind == TEStruct && hf.Entry.Kind == TEStruct {
					// Recursively bridge nested structs if possible.
					sub := d.bridgeNestedStruct(CallExpr(bf.Selector, bf.Type, bSym), bf.Entry, CallExpr(hf.Selector, hf.Type, hSym), hf.Entry, hyps, 0)
					if !sub {
						return bridgedPair{
							unbridgeable: true,
							reason:       fmt.Sprintf("field `%s` changed structural shape in an unbridgeable way", bf.Name),
						}
					}
				} else {
					return bridgedPair{
						unbridgeable: true,
						reason:       fmt.Sprintf("field `%s` changed type shape (`%s` -> `%s`)", bf.Name, bf.Type.String(), hf.Type.String()),
					}
				}
			}
		}
		return bridgedPair{baseExpr: bSym, headExpr: hSym, shared: false}
	}

	// Unbridgeable shape change (e.g., changed-shape struct inside List/Set/Map/Option/Result/Enum).
	return bridgedPair{
		unbridgeable: true,
		reason:       fmt.Sprintf("type shape changed across diff in unbridgeable position (`%s` -> `%s`)", baseType.String(), headType.String()),
	}
}

func (d *DiffContext) splitBridgedHeadInv(
	baseType, headType sir.Type,
	headExpr Expr,
	headSt *lowerState,
	hyps *[]Expr,
	goals *[]Expr,
) {
	baseEn := d.Registry.Register(baseType, d.baseEnv.lookupType)
	headEn := d.Registry.Register(headType, d.headEnv.lookupType)
	if headEn.NeedsBottom && headEn.BottomCtor != "" {
		*hyps = append(*hyps, Not(CallExpr("(_ is "+headEn.BottomCtor+")", sir.TypeBool, headExpr)))
	}
	for _, hf := range headEn.Fields {
		matched := false
		for _, bf := range baseEn.Fields {
			if bf.Name == hf.Name {
				matched = true
				break
			}
		}
		fldExpr := CallExpr(hf.Selector, hf.Type, headExpr)
		invs := headSt.buildTypeInv(fldExpr, hf.Type, true, nil)
		if matched {
			*goals = append(*goals, invs...)
		} else {
			*hyps = append(*hyps, invs...)
		}
	}
}

func (d *DiffContext) bridgeNestedStruct(bExpr Expr, bEn *TypeEntry, hExpr Expr, hEn *TypeEntry, hyps *[]Expr, depth int) bool {
	if depth > 4 {
		return false
	}
	for _, bf := range bEn.Fields {
		for _, hf := range hEn.Fields {
			if bf.Name != hf.Name {
				continue
			}
			if bf.Entry.ID == hf.Entry.ID {
				*hyps = append(*hyps, d.Registry.emitEqualityEntry(bf.Entry,
					CallExpr(bf.Selector, bf.Type, bExpr),
					CallExpr(hf.Selector, hf.Type, hExpr),
				))
			} else if bf.Entry.Kind == TEStruct && hf.Entry.Kind == TEStruct {
				if !d.bridgeNestedStruct(CallExpr(bf.Selector, bf.Type, bExpr), bf.Entry, CallExpr(hf.Selector, hf.Type, hExpr), hf.Entry, hyps, depth+1) {
					return false
				}
			} else {
				return false
			}
		}
	}
	return true
}

func (d *DiffContext) newDiffState(env *progEnv, fnCtx *fnLowerCtx, modPath string) *lowerState {
	var mod *sir.Module
	if env.prog != nil {
		mod = env.prog.CanonicalModule(modPath)
	}
	subCtx := *fnCtx
	subCtx.env = env
	subCtx.mod = mod
	subCtx.emitVCs = false
	return &lowerState{
		ctx:        &subCtx,
		curMod:     mod,
		inContract: true,
	}
}

func (d *DiffContext) finishDiffVC(
	kind VCKind,
	modPath, declName, file string,
	span cst.Span,
	msg string,
	fnCtx *fnLowerCtx,
	hyps []Expr,
	goal Expr,
	tracked []trackedTerm,
	baseSt, headSt *lowerState,
	diagsBefore int,
) *DiffVCResult {
	var mapOps []recordedMapOp
	var setOps []recordedSetOp
	var sameOps []recordedSameOp
	var utf8Terms []recordedUtf8Term
	if baseSt != nil {
		mapOps = append(mapOps, baseSt.mapOps...)
		setOps = append(setOps, baseSt.setOps...)
		sameOps = append(sameOps, baseSt.sameOps...)
		utf8Terms = append(utf8Terms, baseSt.utf8Terms...)
	}
	if headSt != nil {
		mapOps = append(mapOps, headSt.mapOps...)
		setOps = append(setOps, headSt.setOps...)
		sameOps = append(sameOps, headSt.sameOps...)
		utf8Terms = append(utf8Terms, headSt.utf8Terms...)
	}

	var newDiags []cst.Diagnostic
	if len(d.Diagnostics) > diagsBefore {
		newDiags = append(newDiags, d.Diagnostics[diagsBefore:]...)
	}

	d.vcSeq++
	id := fmt.Sprintf("diff:%s.%s#%d:%s", modPath, declName, d.vcSeq, string(kind))

	// Combine both base and head TypeInv builders for ground instantiation.
	invBuilder := func(term Expr, t sir.Type, isParam bool, truncated *bool) []Expr {
		if baseSt != nil {
			return baseSt.buildTypeInv(term, t, isParam, truncated)
		}
		if headSt != nil {
			return headSt.buildTypeInv(term, t, isParam, truncated)
		}
		return nil
	}

	vc := finalizeVC(vcBuildInput{
		id:          id,
		kind:        kind,
		polarity:    VCPolarityUnsat,
		module:      modPath,
		declName:    declName,
		file:        file,
		span:        span,
		message:     msg,
		decls:       fnCtx.decls,
		hyps:        hyps,
		goal:        goal,
		witnessSyms: fnCtx.witnessSyms,
		tracked:     tracked,
		mapOps:      mapOps,
		setOps:      setOps,
		sameOps:     sameOps,
		utf8Terms:   utf8Terms,
		invBuilder:  invBuilder,
		env:         d.headEnv,
	})

	return &DiffVCResult{
		VC:          vc,
		Diagnostics: newDiags,
	}
}

// DiffFnRequiresVC builds the relational precondition strengthening VC:
//   TypeInv_base(x_old) /\ R_base(x_old) => TypeInv_head(x_old) /\ R_head(x_old)
// Binds all parameters (including `mut` and `self`) strictly to pre-call symbols `x_old` (P0-5).
func (d *DiffContext) DiffFnRequiresVC(
	baseMod, baseDecl string, baseSig *sir.FnSig,
	headMod, headDecl string, headSig *sir.FnSig,
) *DiffVCResult {
	diagsBefore := len(d.Diagnostics)
	file := ""
	var span cst.Span
	if headModObj := d.HeadProg.CanonicalModule(headMod); headModObj != nil {
		file = headModObj.FilePath
	}
	if headSig != nil && headSig.Decl != nil {
		span = headSig.Decl.Span
	}

	fnCtx := &fnLowerCtx{
		env:     d.headEnv,
		declSet: make(map[string]bool),
	}
	baseSt := d.newDiffState(d.baseEnv, fnCtx, baseMod)
	headSt := d.newDiffState(d.headEnv, fnCtx, headMod)
	baseSt.typeSubstNames, baseSt.typeSubstVals = buildAlphaTypeSubst(d.baseEnv, baseMod, baseDecl, baseSig)
	headSt.typeSubstNames, headSt.typeSubstVals = buildAlphaTypeSubst(d.headEnv, headMod, headDecl, headSig)

	var hyps []Expr
	var headGoals []Expr
	var tracked []trackedTerm

	// Positionally match parameters (including self) onto shared or bridged pre-call symbols!
	bParams := nonEmptyParams(baseSig)
	hParams := nonEmptyParams(headSig)
	if len(bParams) != len(hParams) {
		return &DiffVCResult{Unbridgeable: true, Reason: "parameter count mismatch"}
	}

	pIdx := 0
	for i := range bParams {
		bp, hp := bParams[i], hParams[i]
		bpType := baseSt.substType(bp.Type)
		hpType := headSt.substType(hp.Type)
		role := "param"
		symPrefix := fmt.Sprintf("diff_p%d_old", pIdx)
		idx := pIdx
		if bp.IsSelf {
			role = "self"
			symPrefix = "diff_self_old"
			idx = -1
		} else {
			pIdx++
		}
		br := d.bridgeSymbol(fnCtx, symPrefix, bpType, hpType, role, hp.Name, idx, &hyps)
		if br.unbridgeable {
			return &DiffVCResult{Unbridgeable: true, Reason: br.reason}
		}

		if bp.IsSelf {
			baseSt.selfVal = br.baseExpr
			baseSt.selfType = bpType
			baseSt.oldSelfVal = br.baseExpr
			headSt.selfVal = br.headExpr
			headSt.selfType = hpType
			headSt.oldSelfVal = br.headExpr
		}
		baseSt.bindLocal(bp.Name, br.baseExpr, bpType, bp.Mutable, true)
		headSt.bindLocal(hp.Name, br.headExpr, hpType, hp.Mutable, true)

		tracked = append(tracked, trackedTerm{expr: br.baseExpr, typ: bpType, isParam: true})
		if !br.shared {
			tracked = append(tracked, trackedTerm{expr: br.headExpr, typ: hpType, isParam: true})
		}

		// Base TypeInv is assumed; Head TypeInv is part of what head requires!
		// When a struct/actor was bridged across a private-field change (!br.shared),
		// assume TypeInv_head on unmatched head-only private fields (so valid head
		// representations aren't spuriously rejected) while keeping shared fields in headGoals.
		hyps = append(hyps, baseSt.buildTypeInv(br.baseExpr, bpType, true, nil)...)
		if br.shared {
			headGoals = append(headGoals, headSt.buildTypeInv(br.headExpr, hpType, true, nil)...)
		} else {
			d.splitBridgedHeadInv(bpType, hpType, br.headExpr, headSt, &hyps, &headGoals)
		}
	}
	baseSt.oldLocals = append([]localVar(nil), baseSt.locals...)
	headSt.oldLocals = append([]localVar(nil), headSt.locals...)

	// Bind actor immutable constructor params if this is an actor method.
	if errRes := d.bindActorCtorForMethod(fnCtx, baseMod, baseSig, baseSt, headMod, headSig, headSt, &hyps, &tracked); errRes != nil {
		return errRes
	}

	// Base requires (assumed).
	for _, rc := range filterContractClauses(baseSig, cst.ClauseRequires) {
		hyps = append(hyps, baseSt.lowerExpr(rc.Expr))
	}
	// Head requires (goal).
	for _, rc := range filterContractClauses(headSig, cst.ClauseRequires) {
		headGoals = append(headGoals, headSt.lowerExpr(rc.Expr))
	}

	fnCtx.decls = mergeDecls(fnCtx.decls, baseSt.ctx.decls, headSt.ctx.decls)
	return d.finishDiffVC(
		VCRequires, headMod, headDecl, file, span,
		fmt.Sprintf("precondition compatibility for `%s` (base => head)", headDecl),
		fnCtx, hyps, And(headGoals...), tracked, baseSt, headSt, diagsBefore,
	)
}

// DiffFnEnsuresVC builds the relational postcondition weakening VC:
//   TypeInv_base(x_old) /\ TypeInv_head(x_old) /\ R_base(x_old) /\ R_head(x_old)
//   /\ TypeInv_head(x_new, res) /\ E_head(x_old, x_new, res)
//   => TypeInv_base(x_new, res) /\ E_base(x_old, x_new, res)
func (d *DiffContext) DiffFnEnsuresVC(
	baseMod, baseDecl string, baseSig *sir.FnSig,
	headMod, headDecl string, headSig *sir.FnSig,
) *DiffVCResult {
	diagsBefore := len(d.Diagnostics)
	file := ""
	var span cst.Span
	if headModObj := d.HeadProg.CanonicalModule(headMod); headModObj != nil {
		file = headModObj.FilePath
	}
	if headSig != nil && headSig.Decl != nil {
		span = headSig.Decl.Span
	}

	fnCtx := &fnLowerCtx{
		env:     d.headEnv,
		declSet: make(map[string]bool),
	}
	baseSt := d.newDiffState(d.baseEnv, fnCtx, baseMod)
	headSt := d.newDiffState(d.headEnv, fnCtx, headMod)
	baseSt.typeSubstNames, baseSt.typeSubstVals = buildAlphaTypeSubst(d.baseEnv, baseMod, baseDecl, baseSig)
	headSt.typeSubstNames, headSt.typeSubstVals = buildAlphaTypeSubst(d.headEnv, headMod, headDecl, headSig)

	var hyps []Expr
	var baseGoals []Expr
	var tracked []trackedTerm

	bParams := nonEmptyParams(baseSig)
	hParams := nonEmptyParams(headSig)
	if len(bParams) != len(hParams) {
		return &DiffVCResult{Unbridgeable: true, Reason: "parameter count mismatch"}
	}

	// 1. Pre-state parameter symbols (x_old) — strictly bound for requires & old(...).
	pIdx := 0
	for i := range bParams {
		bp, hp := bParams[i], hParams[i]
		bpType := baseSt.substType(bp.Type)
		hpType := headSt.substType(hp.Type)
		role := "param"
		symPrefix := fmt.Sprintf("diff_p%d_old", pIdx)
		idx := pIdx
		if bp.IsSelf {
			role = "self"
			symPrefix = "diff_self_old"
			idx = -1
		} else {
			pIdx++
		}
		br := d.bridgeSymbol(fnCtx, symPrefix, bpType, hpType, role, hp.Name, idx, &hyps)
		if br.unbridgeable {
			return &DiffVCResult{Unbridgeable: true, Reason: br.reason}
		}

		if bp.IsSelf {
			baseSt.selfVal = br.baseExpr
			baseSt.selfType = bpType
			baseSt.oldSelfVal = br.baseExpr
			headSt.selfVal = br.headExpr
			headSt.selfType = hpType
			headSt.oldSelfVal = br.headExpr
		}
		baseSt.bindLocal(bp.Name, br.baseExpr, bpType, bp.Mutable, true)
		headSt.bindLocal(hp.Name, br.headExpr, hpType, hp.Mutable, true)
		tracked = append(tracked, trackedTerm{expr: br.baseExpr, typ: bpType, isParam: true})
		if !br.shared {
			tracked = append(tracked, trackedTerm{expr: br.headExpr, typ: hpType, isParam: true})
		}

		hyps = append(hyps, baseSt.buildTypeInv(br.baseExpr, bpType, true, nil)...)
		hyps = append(hyps, headSt.buildTypeInv(br.headExpr, hpType, true, nil)...)
	}
	baseSt.oldLocals = append([]localVar(nil), baseSt.locals...)
	headSt.oldLocals = append([]localVar(nil), headSt.locals...)

	if errRes := d.bindActorCtorForMethod(fnCtx, baseMod, baseSig, baseSt, headMod, headSig, headSt, &hyps, &tracked); errRes != nil {
		return errRes
	}

	// Assume R_base(x_old) /\ R_head(x_old) strictly on pre-state symbols (P0-5)!
	for _, rc := range filterContractClauses(baseSig, cst.ClauseRequires) {
		hyps = append(hyps, baseSt.lowerExpr(rc.Expr))
	}
	for _, rc := range filterContractClauses(headSig, cst.ClauseRequires) {
		hyps = append(hyps, headSt.lowerExpr(rc.Expr))
	}

	// 2. Post-state symbols for `mut` params / `mut self` and actor `@exclusive` state fields.
	pIdx = 0
	for i := range bParams {
		bp, hp := bParams[i], hParams[i]
		if !bp.IsSelf {
			pIdx++
		}
		if !bp.Mutable && !hp.Mutable {
			continue
		}
		bpType := baseSt.substType(bp.Type)
		hpType := headSt.substType(hp.Type)
		postName := fmt.Sprintf("diff_p%d_post", i)
		if bp.IsSelf {
			postName = "diff_self_post"
		}
		br := d.bridgeSymbol(fnCtx, postName, bpType, hpType, "post_param", hp.Name, -1, &hyps)
		if br.unbridgeable {
			return &DiffVCResult{Unbridgeable: true, Reason: br.reason}
		}
		if bp.IsSelf {
			baseSt.selfVal = br.baseExpr
			headSt.selfVal = br.headExpr
		}
		baseSt.updateLocal(bp.Name, br.baseExpr, true)
		headSt.updateLocal(hp.Name, br.headExpr, true)
		hyps = append(hyps, headSt.buildTypeInv(br.headExpr, hpType, true, nil)...)
		baseGoals = append(baseGoals, baseSt.buildTypeInv(br.baseExpr, bpType, true, nil)...)
	}

	// Actor `@exclusive` pre/post state bridging (if applicable).
	if baseSig != nil && baseSig.IsExclusive && headSig != nil && headSig.IsExclusive {
		if errRes := d.bindActorStateForMethod(fnCtx, baseMod, baseSig, baseSt, headMod, headSig, headSt, &hyps, &tracked); errRes != nil {
			return errRes
		}
	}

	// 3. Return value symbol (`result`).
	baseRetType := baseSt.substType(baseSig.Return)
	headRetType := headSt.substType(headSig.Return)
	resBridge := d.bridgeSymbol(fnCtx, "diff_result", baseRetType, headRetType, "result", "result", -1, &hyps)
	if resBridge.unbridgeable {
		return &DiffVCResult{Unbridgeable: true, Reason: resBridge.reason}
	}
	baseSt.resultVal = resBridge.baseExpr
	baseSt.hasResult = true
	baseSt.inEnsures = true
	headSt.resultVal = resBridge.headExpr
	headSt.hasResult = true
	headSt.inEnsures = true
	tracked = append(tracked, trackedTerm{expr: resBridge.headExpr, typ: headRetType, isParam: false})

	hyps = append(hyps, headSt.buildTypeInv(resBridge.headExpr, headRetType, false, nil)...)
	baseGoals = append(baseGoals, baseSt.buildTypeInv(resBridge.baseExpr, baseRetType, false, nil)...)

	// Head ensures (assumed).
	for _, ec := range filterContractClauses(headSig, cst.ClauseEnsures) {
		hyps = append(hyps, headSt.lowerExpr(ec.Expr))
	}
	// Base ensures (goal).
	for _, ec := range filterContractClauses(baseSig, cst.ClauseEnsures) {
		baseGoals = append(baseGoals, baseSt.lowerExpr(ec.Expr))
	}

	fnCtx.decls = mergeDecls(fnCtx.decls, baseSt.ctx.decls, headSt.ctx.decls)
	return d.finishDiffVC(
		VCEnsures, headMod, headDecl, file, span,
		fmt.Sprintf("postcondition compatibility for `%s` (head => base)", headDecl),
		fnCtx, hyps, And(baseGoals...), tracked, baseSt, headSt, diagsBefore,
	)
}

// DiffTypeWhereVCs builds BOTH directions (`base => head` and `head => base`) for
// `type Name(Inner) where P(value)` equivalence (`<=>`, P0-5)!
func (d *DiffContext) DiffTypeWhereVCs(modPath, typeName string) (baseToHead, headToBase *DiffVCResult) {
	baseTD := d.baseEnv.lookupType(modPath, typeName)
	headTD := d.headEnv.lookupType(modPath, typeName)
	if baseTD == nil || headTD == nil {
		return nil, nil
	}
	baseAST := d.baseEnv.lookupTypeAST(modPath, typeName)
	headAST := d.headEnv.lookupTypeAST(modPath, typeName)

	buildDir := func(dirLabel string, assumeHead bool) *DiffVCResult {
		diagsBefore := len(d.Diagnostics)
		file := ""
		var span cst.Span
		if m := d.HeadProg.CanonicalModule(modPath); m != nil {
			file = m.FilePath
		}
		if headAST != nil {
			span = headAST.Span
		}

		fnCtx := &fnLowerCtx{env: d.headEnv, declSet: make(map[string]bool)}
		baseSt := d.newDiffState(d.baseEnv, fnCtx, modPath)
		headSt := d.newDiffState(d.headEnv, fnCtx, modPath)
		baseSt.typeSubstNames, baseSt.typeSubstVals = buildTypeDeclAlphaSubst(baseTD)
		headSt.typeSubstNames, headSt.typeSubstVals = buildTypeDeclAlphaSubst(headTD)

		baseInner := baseSt.substType(baseTD.InnerType)
		headInner := headSt.substType(headTD.InnerType)

		var hyps []Expr
		var tracked []trackedTerm
		br := d.bridgeSymbol(fnCtx, "diff_value", baseInner, headInner, "value", "value", 0, &hyps)
		if br.unbridgeable {
			return &DiffVCResult{Unbridgeable: true, Reason: br.reason}
		}

		baseSt.bindLocal("value", br.baseExpr, baseInner, false, true)
		headSt.bindLocal("value", br.headExpr, headInner, false, true)
		tracked = append(tracked, trackedTerm{expr: br.baseExpr, typ: baseInner, isParam: true})

		baseInv := And(baseSt.buildTypeInv(br.baseExpr, baseInner, true, nil)...)
		headInv := And(headSt.buildTypeInv(br.headExpr, headInner, true, nil)...)
		basePred := BoolExpr(true)
		if baseAST != nil && baseAST.Where != nil {
			basePred = baseSt.lowerExpr(baseAST.Where)
		}
		headPred := BoolExpr(true)
		if headAST != nil && headAST.Where != nil {
			headPred = headSt.lowerExpr(headAST.Where)
		}

		var goal Expr
		if !assumeHead {
			hyps = append(hyps, baseInv, basePred)
			goal = And(headInv, headPred)
		} else {
			hyps = append(hyps, headInv, headPred)
			goal = And(baseInv, basePred)
		}
		fnCtx.decls = mergeDecls(fnCtx.decls, baseSt.ctx.decls, headSt.ctx.decls)
		return d.finishDiffVC(
			VCWhere, modPath, typeName, file, span,
			fmt.Sprintf("type `%s` where-predicate equivalence (%s)", typeName, dirLabel),
			fnCtx, hyps, goal, tracked, baseSt, headSt, diagsBefore,
		)
	}

	return buildDir("base => head", false), buildDir("head => base", true)
}

// DiffActorCtorRequiresVCs builds BOTH directions (`base => head` and `head => base`)
// for `actor Name(params...) requires ...` constructor equivalence (`<=>`, P0-5)!
func (d *DiffContext) DiffActorCtorRequiresVCs(modPath, actorName string) (baseToHead, headToBase *DiffVCResult) {
	baseTD := d.baseEnv.lookupType(modPath, actorName)
	headTD := d.headEnv.lookupType(modPath, actorName)
	baseAD := d.baseEnv.lookupActorAST(modPath, actorName)
	headAD := d.headEnv.lookupActorAST(modPath, actorName)
	if baseTD == nil || headTD == nil {
		return nil, nil
	}

	buildDir := func(dirLabel string, assumeHead bool) *DiffVCResult {
		diagsBefore := len(d.Diagnostics)
		file := ""
		var span cst.Span
		if m := d.HeadProg.CanonicalModule(modPath); m != nil {
			file = m.FilePath
		}
		if headAD != nil {
			span = headAD.Span
		}

		if len(baseTD.CtorParams) != len(headTD.CtorParams) {
			return &DiffVCResult{Unbridgeable: true, Reason: "actor constructor parameter count mismatch"}
		}

		fnCtx := &fnLowerCtx{env: d.headEnv, declSet: make(map[string]bool)}
		baseSt := d.newDiffState(d.baseEnv, fnCtx, modPath)
		headSt := d.newDiffState(d.headEnv, fnCtx, modPath)
		baseSt.typeSubstNames, baseSt.typeSubstVals = buildTypeDeclAlphaSubst(baseTD)
		headSt.typeSubstNames, headSt.typeSubstVals = buildTypeDeclAlphaSubst(headTD)

		var hyps []Expr
		var baseConj, headConj []Expr
		var tracked []trackedTerm

		for i := range baseTD.CtorParams {
			bp, hp := baseTD.CtorParams[i], headTD.CtorParams[i]
			bpType := baseSt.substType(bp.Type)
			hpType := headSt.substType(hp.Type)
			br := d.bridgeSymbol(fnCtx, fmt.Sprintf("diff_c%d", i), bpType, hpType, "ctor_param", hp.Name, i, &hyps)
			if br.unbridgeable {
				return &DiffVCResult{Unbridgeable: true, Reason: br.reason}
			}
			baseSt.bindLocal(bp.Name, br.baseExpr, bpType, false, true)
			headSt.bindLocal(hp.Name, br.headExpr, hpType, false, true)
			tracked = append(tracked, trackedTerm{expr: br.baseExpr, typ: bpType, isParam: true})
			baseConj = append(baseConj, baseSt.buildTypeInv(br.baseExpr, bpType, true, nil)...)
			headConj = append(headConj, headSt.buildTypeInv(br.headExpr, hpType, true, nil)...)
		}
		if baseAD != nil {
			for _, rc := range baseAD.Requires {
				if rc != nil && rc.Kind == cst.ClauseRequires {
					baseConj = append(baseConj, baseSt.lowerExpr(rc.Expr))
				}
			}
		}
		if headAD != nil {
			for _, rc := range headAD.Requires {
				if rc != nil && rc.Kind == cst.ClauseRequires {
					headConj = append(headConj, headSt.lowerExpr(rc.Expr))
				}
			}
		}

		var goal Expr
		if !assumeHead {
			hyps = append(hyps, baseConj...)
			goal = And(headConj...)
		} else {
			hyps = append(hyps, headConj...)
			goal = And(baseConj...)
		}
		fnCtx.decls = mergeDecls(fnCtx.decls, baseSt.ctx.decls, headSt.ctx.decls)
		return d.finishDiffVC(
			VCRequires, modPath, actorName+".ctor", file, span,
			fmt.Sprintf("actor `%s` constructor precondition equivalence (%s)", actorName, dirLabel),
			fnCtx, hyps, goal, tracked, baseSt, headSt, diagsBefore,
		)
	}

	return buildDir("base => head", false), buildDir("head => base", true)
}

// DiffActorInvariantVC checks actor `invariant` weakening (`Inv_head => Inv_base`, M6)!
// Handles actor state shape changes by bridging fields with identical name and ShapeKey (M4).
func (d *DiffContext) DiffActorInvariantVC(modPath, actorName string) *DiffVCResult {
	baseTD := d.baseEnv.lookupType(modPath, actorName)
	headTD := d.headEnv.lookupType(modPath, actorName)
	baseAD := d.baseEnv.lookupActorAST(modPath, actorName)
	headAD := d.headEnv.lookupActorAST(modPath, actorName)
	if baseTD == nil || headTD == nil || baseAD == nil || len(baseAD.Invariants) == 0 {
		return nil
	}

	diagsBefore := len(d.Diagnostics)
	file := ""
	var span cst.Span
	if m := d.HeadProg.CanonicalModule(modPath); m != nil {
		file = m.FilePath
	}
	if headAD != nil {
		span = headAD.Span
	}

	if len(baseTD.CtorParams) != len(headTD.CtorParams) {
		return &DiffVCResult{Unbridgeable: true, Reason: "actor constructor parameter count mismatch"}
	}

	fnCtx := &fnLowerCtx{env: d.headEnv, declSet: make(map[string]bool)}
	baseSt := d.newDiffState(d.baseEnv, fnCtx, modPath)
	headSt := d.newDiffState(d.headEnv, fnCtx, modPath)
	baseSt.typeSubstNames, baseSt.typeSubstVals = buildTypeDeclAlphaSubst(baseTD)
	headSt.typeSubstNames, headSt.typeSubstVals = buildTypeDeclAlphaSubst(headTD)

	var hyps []Expr
	var tracked []trackedTerm

	// Bridge ctor params.
	for i := range baseTD.CtorParams {
		bp, hp := baseTD.CtorParams[i], headTD.CtorParams[i]
		bpType := baseSt.substType(bp.Type)
		hpType := headSt.substType(hp.Type)
		br := d.bridgeSymbol(fnCtx, fmt.Sprintf("diff_c%d", i), bpType, hpType, "ctor_param", hp.Name, i, &hyps)
		if br.unbridgeable {
			return &DiffVCResult{Unbridgeable: true, Reason: br.reason}
		}
		baseSt.ctorParams = append(baseSt.ctorParams, localVar{name: bp.Name, expr: br.baseExpr, typ: bpType, isParam: true})
		headSt.ctorParams = append(headSt.ctorParams, localVar{name: hp.Name, expr: br.headExpr, typ: hpType, isParam: true})
		hyps = append(hyps, baseSt.buildTypeInv(br.baseExpr, bpType, true, nil)...)
		hyps = append(hyps, headSt.buildTypeInv(br.headExpr, hpType, true, nil)...)
		tracked = append(tracked, trackedTerm{expr: br.baseExpr, typ: bpType, isParam: true})
	}
	if baseAD != nil {
		for _, rc := range baseAD.Requires {
			if rc != nil && rc.Kind == cst.ClauseRequires {
				hyps = append(hyps, baseSt.lowerExpr(rc.Expr))
			}
		}
	}
	if headAD != nil {
		for _, rc := range headAD.Requires {
			if rc != nil && rc.Kind == cst.ClauseRequires {
				hyps = append(hyps, headSt.lowerExpr(rc.Expr))
			}
		}
	}

	// Bridge state fields by name (M4: matching name + shape share one symbol; extra private state fields get separate symbols).
	matchedHead := make(map[string]bool)
	for _, bf := range baseTD.States {
		var hf *sir.FieldInfo
		for _, cand := range headTD.States {
			if cand.Name == bf.Name {
				hf = cand
				break
			}
		}
		bfType := baseSt.substType(bf.Type)
		if hf == nil {
			// A state field referenced by base invariant was removed in head.
			sym := fnCtx.declareFixedSym("diff_stbase_"+SanitizeIdent(bf.Name), bfType)
			baseSt.actorState = append(baseSt.actorState, actorStateVar{name: bf.Name, expr: sym, typ: bfType})
			hyps = append(hyps, baseSt.buildTypeInv(sym, bfType, true, nil)...)
			continue
		}
		hfType := headSt.substType(hf.Type)
		matchedHead[hf.Name] = true
		br := d.bridgeSymbol(fnCtx, "diff_st_"+SanitizeIdent(bf.Name), bfType, hfType, "actor_state", hf.Name, -1, &hyps)
		if br.unbridgeable {
			return &DiffVCResult{Unbridgeable: true, Reason: br.reason}
		}
		baseSt.actorState = append(baseSt.actorState, actorStateVar{name: bf.Name, expr: br.baseExpr, typ: bfType})
		headSt.actorState = append(headSt.actorState, actorStateVar{name: hf.Name, expr: br.headExpr, typ: hfType})
		hyps = append(hyps, headSt.buildTypeInv(br.headExpr, hfType, true, nil)...)
		tracked = append(tracked, trackedTerm{expr: br.headExpr, typ: hfType, isParam: true})
	}
	for _, hf := range headTD.States {
		if matchedHead[hf.Name] {
			continue
		}
		hfType := headSt.substType(hf.Type)
		sym := fnCtx.declareFixedSym("diff_sthead_"+SanitizeIdent(hf.Name), hfType)
		headSt.actorState = append(headSt.actorState, actorStateVar{name: hf.Name, expr: sym, typ: hfType})
		hyps = append(hyps, headSt.buildTypeInv(sym, hfType, true, nil)...)
		tracked = append(tracked, trackedTerm{expr: sym, typ: hfType, isParam: true})
	}

	if headAD != nil {
		for _, inv := range headAD.Invariants {
			if inv != nil {
				hyps = append(hyps, headSt.lowerExpr(inv.Expr))
			}
		}
	}
	var baseInvs []Expr
	for _, inv := range baseAD.Invariants {
		if inv != nil {
			baseInvs = append(baseInvs, baseSt.lowerExpr(inv.Expr))
		}
	}

	fnCtx.decls = mergeDecls(fnCtx.decls, baseSt.ctx.decls, headSt.ctx.decls)
	return d.finishDiffVC(
		VCActorInv, modPath, actorName+".invariant", file, span,
		fmt.Sprintf("actor `%s` invariant compatibility (head => base)", actorName),
		fnCtx, hyps, And(baseInvs...), tracked, baseSt, headSt, diagsBefore,
	)
}

// DiffEffectOpVCs builds the relational VCs for an `effect` or `interface` operation:
//   - `requires`: BOTH `base => head` and `head => base` (bidirectional equivalence `<=>`, P0-5)
//   - `ensures`: `head => base` (weakening = P0)
func (d *DiffContext) DiffEffectOpVCs(
	modPath, declName, opName string,
	baseOp, headOp *sir.FnSig,
) (reqBaseToHead, reqHeadToBase, ensHeadToBase *DiffVCResult) {
	fullName := declName + "." + opName
	reqBaseToHead = d.DiffFnRequiresVC(modPath, fullName, baseOp, modPath, fullName, headOp)
	// Reverse direction for `<=>` equivalence on effect/interface `requires`!
	reqHeadToBase = d.diffFnRequiresReverse(modPath, fullName, baseOp, modPath, fullName, headOp)
	ensHeadToBase = d.DiffFnEnsuresVC(modPath, fullName, baseOp, modPath, fullName, headOp)
	return reqBaseToHead, reqHeadToBase, ensHeadToBase
}

func (d *DiffContext) diffFnRequiresReverse(
	baseMod, baseDecl string, baseSig *sir.FnSig,
	headMod, headDecl string, headSig *sir.FnSig,
) *DiffVCResult {
	diagsBefore := len(d.Diagnostics)
	file := ""
	var span cst.Span
	if headModObj := d.HeadProg.CanonicalModule(headMod); headModObj != nil {
		file = headModObj.FilePath
	}
	if headSig != nil && headSig.Decl != nil {
		span = headSig.Decl.Span
	}

	fnCtx := &fnLowerCtx{env: d.headEnv, declSet: make(map[string]bool)}
	baseSt := d.newDiffState(d.baseEnv, fnCtx, baseMod)
	headSt := d.newDiffState(d.headEnv, fnCtx, headMod)
	baseSt.typeSubstNames, baseSt.typeSubstVals = buildAlphaTypeSubst(d.baseEnv, baseMod, baseDecl, baseSig)
	headSt.typeSubstNames, headSt.typeSubstVals = buildAlphaTypeSubst(d.headEnv, headMod, headDecl, headSig)

	var hyps []Expr
	var baseGoals []Expr
	var tracked []trackedTerm

	bParams := nonEmptyParams(baseSig)
	hParams := nonEmptyParams(headSig)
	if len(bParams) != len(hParams) {
		return &DiffVCResult{Unbridgeable: true, Reason: "parameter count mismatch"}
	}

	pIdx := 0
	for i := range bParams {
		bp, hp := bParams[i], hParams[i]
		bpType := baseSt.substType(bp.Type)
		hpType := headSt.substType(hp.Type)
		role := "param"
		symPrefix := fmt.Sprintf("diff_p%d_old", pIdx)
		idx := pIdx
		if bp.IsSelf {
			role = "self"
			symPrefix = "diff_self_old"
			idx = -1
		} else {
			pIdx++
		}
		br := d.bridgeSymbol(fnCtx, symPrefix, bpType, hpType, role, hp.Name, idx, &hyps)
		if br.unbridgeable {
			return &DiffVCResult{Unbridgeable: true, Reason: br.reason}
		}
		if bp.IsSelf {
			baseSt.selfVal = br.baseExpr
			baseSt.selfType = bpType
			baseSt.oldSelfVal = br.baseExpr
			headSt.selfVal = br.headExpr
			headSt.selfType = hpType
			headSt.oldSelfVal = br.headExpr
		}
		baseSt.bindLocal(bp.Name, br.baseExpr, bpType, bp.Mutable, true)
		headSt.bindLocal(hp.Name, br.headExpr, hpType, hp.Mutable, true)
		tracked = append(tracked, trackedTerm{expr: br.headExpr, typ: hpType, isParam: true})
		hyps = append(hyps, headSt.buildTypeInv(br.headExpr, hpType, true, nil)...)
		baseGoals = append(baseGoals, baseSt.buildTypeInv(br.baseExpr, bpType, true, nil)...)
	}
	baseSt.oldLocals = append([]localVar(nil), baseSt.locals...)
	headSt.oldLocals = append([]localVar(nil), headSt.locals...)

	for _, rc := range filterContractClauses(headSig, cst.ClauseRequires) {
		hyps = append(hyps, headSt.lowerExpr(rc.Expr))
	}
	for _, rc := range filterContractClauses(baseSig, cst.ClauseRequires) {
		baseGoals = append(baseGoals, baseSt.lowerExpr(rc.Expr))
	}

	fnCtx.decls = mergeDecls(fnCtx.decls, baseSt.ctx.decls, headSt.ctx.decls)
	return d.finishDiffVC(
		VCRequires, headMod, headDecl, file, span,
		fmt.Sprintf("precondition equivalence for `%s` (head => base)", headDecl),
		fnCtx, hyps, And(baseGoals...), tracked, baseSt, headSt, diagsBefore,
	)
}

func (d *DiffContext) bindActorCtorForMethod(
	fnCtx *fnLowerCtx,
	baseMod string, baseSig *sir.FnSig, baseSt *lowerState,
	headMod string, headSig *sir.FnSig, headSt *lowerState,
	hyps *[]Expr, tracked *[]trackedTerm,
) *DiffVCResult {
	if baseSig == nil || headSig == nil || baseSig.ReceiverType == "" {
		return nil
	}
	baseTD := d.baseEnv.lookupType(baseMod, baseSig.ReceiverType)
	headTD := d.headEnv.lookupType(headMod, headSig.ReceiverType)
	if baseTD == nil || headTD == nil || baseTD.Kind != sir.SymActor || headTD.Kind != sir.SymActor {
		return nil
	}
	if len(baseTD.CtorParams) != len(headTD.CtorParams) {
		return &DiffVCResult{Unbridgeable: true, Reason: "actor constructor parameter count mismatch"}
	}
	for i := range baseTD.CtorParams {
		bp, hp := baseTD.CtorParams[i], headTD.CtorParams[i]
		bpType := baseSt.substType(bp.Type)
		hpType := headSt.substType(hp.Type)
		br := d.bridgeSymbol(fnCtx, fmt.Sprintf("diff_c%d", i), bpType, hpType, "ctor_param", hp.Name, i, hyps)
		if br.unbridgeable {
			return &DiffVCResult{Unbridgeable: true, Reason: br.reason}
		}
		baseSt.ctorParams = append(baseSt.ctorParams, localVar{name: bp.Name, expr: br.baseExpr, typ: bpType, isParam: true})
		headSt.ctorParams = append(headSt.ctorParams, localVar{name: hp.Name, expr: br.headExpr, typ: hpType, isParam: true})
		*hyps = append(*hyps, baseSt.buildTypeInv(br.baseExpr, bpType, true, nil)...)
		*hyps = append(*hyps, headSt.buildTypeInv(br.headExpr, hpType, true, nil)...)
		*tracked = append(*tracked, trackedTerm{expr: br.baseExpr, typ: bpType, isParam: true})
	}
	return nil
}

func (d *DiffContext) bindActorStateForMethod(
	fnCtx *fnLowerCtx,
	baseMod string, baseSig *sir.FnSig, baseSt *lowerState,
	headMod string, headSig *sir.FnSig, headSt *lowerState,
	hyps *[]Expr, tracked *[]trackedTerm,
) *DiffVCResult {
	baseTD := d.baseEnv.lookupType(baseMod, baseSig.ReceiverType)
	headTD := d.headEnv.lookupType(headMod, headSig.ReceiverType)
	if baseTD == nil || headTD == nil || baseTD.Kind != sir.SymActor || headTD.Kind != sir.SymActor {
		return nil
	}
	for _, bf := range baseTD.States {
		var hf *sir.FieldInfo
		for _, cand := range headTD.States {
			if cand.Name == bf.Name {
				hf = cand
				break
			}
		}
		if hf == nil {
			continue
		}
		bfType := baseSt.substType(bf.Type)
		hfType := headSt.substType(hf.Type)
		brPre := d.bridgeSymbol(fnCtx, "diff_st_old_"+SanitizeIdent(bf.Name), bfType, hfType, "actor_state", hf.Name, -1, hyps)
		if brPre.unbridgeable {
			return &DiffVCResult{Unbridgeable: true, Reason: brPre.reason}
		}
		brPost := d.bridgeSymbol(fnCtx, "diff_st_post_"+SanitizeIdent(bf.Name), bfType, hfType, "actor_state_post", hf.Name, -1, hyps)
		if brPost.unbridgeable {
			return &DiffVCResult{Unbridgeable: true, Reason: brPost.reason}
		}
		baseSt.oldActorState = append(baseSt.oldActorState, actorStateVar{name: bf.Name, expr: brPre.baseExpr, typ: bfType})
		headSt.oldActorState = append(headSt.oldActorState, actorStateVar{name: hf.Name, expr: brPre.headExpr, typ: hfType})
		baseSt.actorState = append(baseSt.actorState, actorStateVar{name: bf.Name, expr: brPost.baseExpr, typ: bfType})
		headSt.actorState = append(headSt.actorState, actorStateVar{name: hf.Name, expr: brPost.headExpr, typ: hfType})
		*hyps = append(*hyps, headSt.buildTypeInv(brPre.headExpr, hfType, true, nil)...)
		*hyps = append(*hyps, headSt.buildTypeInv(brPost.headExpr, hfType, true, nil)...)
		*tracked = append(*tracked, trackedTerm{expr: brPre.headExpr, typ: hfType, isParam: true})
	}
	return nil
}

// buildAlphaTypeSubst builds a canonical index-based type parameter substitution
// (`T -> __TP_0`, `U -> __TP_1`, ...) for a function, method, or interface/effect op (P1-2).
func buildAlphaTypeSubst(env *progEnv, modPath, declName string, sig *sir.FnSig) (names []string, vals []sir.Type) {
	seen := make(map[string]bool)
	add := func(name string) {
		if name == "" || seen[name] {
			return
		}
		seen[name] = true
		idx := len(names)
		names = append(names, name)
		vals = append(vals, &sir.TypeParamType{Name: fmt.Sprintf("__TP_%d", idx)})
	}
	recvType := ""
	if sig != nil && sig.ReceiverType != "" {
		recvType = sig.ReceiverType
	} else if dot := strings.IndexByte(declName, '.'); dot > 0 {
		recvType = declName[:dot]
	}
	if recvType != "" && env != nil {
		if td := env.lookupType(modPath, recvType); td != nil {
			for _, tp := range td.TypeParams {
				if tp != nil && !tp.IsEffectRow {
					add(tp.Name)
				}
			}
		}
	}
	if sig != nil {
		for _, tp := range sig.TypeParams {
			if tp != nil && !tp.IsEffectRow {
				add(tp.Name)
			}
		}
	}
	return names, vals
}

func buildTypeDeclAlphaSubst(td *sir.TypeDeclInfo) (names []string, vals []sir.Type) {
	if td == nil {
		return nil, nil
	}
	seen := make(map[string]bool)
	for _, tp := range td.TypeParams {
		if tp == nil || tp.IsEffectRow || tp.Name == "" || seen[tp.Name] {
			continue
		}
		seen[tp.Name] = true
		idx := len(names)
		names = append(names, tp.Name)
		vals = append(vals, &sir.TypeParamType{Name: fmt.Sprintf("__TP_%d", idx)})
	}
	return names, vals
}

func nonEmptyParams(sig *sir.FnSig) []*sir.ParamInfo {
	if sig == nil {
		return nil
	}
	var out []*sir.ParamInfo
	for _, p := range sig.Params {
		if p != nil {
			out = append(out, p)
		}
	}
	return out
}

func filterContractClauses(sig *sir.FnSig, kind cst.ContractKind) []*cst.ContractClause {
	if sig == nil || sig.Decl == nil {
		return nil
	}
	var out []*cst.ContractClause
	for _, c := range sig.Decl.Contracts {
		if c != nil && c.Kind == kind {
			out = append(out, c)
		}
	}
	return out
}

func declareSymWithSort(fnCtx *fnLowerCtx, name, sort string, typ sir.Type) Expr {
	if !fnCtx.declSet[name] {
		fnCtx.declSet[name] = true
		fnCtx.decls = append(fnCtx.decls, SymDecl{Name: name, Sort: sort, Type: typ})
	}
	return SymExpr(name, typ)
}

func mergeDecls(lists ...[]SymDecl) []SymDecl {
	var out []SymDecl
	seen := make(map[string]bool)
	for _, list := range lists {
		for _, d := range list {
			if !seen[d.Name] {
				seen[d.Name] = true
				out = append(out, d)
			}
		}
	}
	return out
}
