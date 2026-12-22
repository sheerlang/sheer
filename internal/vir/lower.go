package vir

import (
	"fmt"
	"slices"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/sir"
	"github.com/sheerlang/sheer/internal/stdembed"
)

// SupportsHostOp reports whether internal/vir supports lowering/verifying the
// closed Host ABI v1 operation id (HostOpID 1..18).
func SupportsHostOp(id stdembed.HostOpID) bool {
	switch id {
	case stdembed.HostOpEnvGet,
		stdembed.HostOpStdioPrintln,
		stdembed.HostOpStdioPrint,
		stdembed.HostOpStdioEprintln,
		stdembed.HostOpStdioReadLine,
		stdembed.HostOpFsReadText,
		stdembed.HostOpFsWriteText,
		stdembed.HostOpFsReadBytes,
		stdembed.HostOpFsWriteBytes,
		stdembed.HostOpFsExists,
		stdembed.HostOpNetConnect,
		stdembed.HostOpNetSend,
		stdembed.HostOpClockNowMillis,
		stdembed.HostOpRandomNextInt32,
		stdembed.HostOpRandomNextInt64,
		stdembed.HostOpRandomNextBytes,
		stdembed.HostOpHttpServerListen,
		stdembed.HostOpHttpServerDefault:
		return true
	default:
		return false
	}
}

// LowerStdModule lowers a single compiler-embedded `std.*` module from
// prog.StdModules into a deterministic *vir.Program.
//   - Pure Sheer functions/methods with bodies (`HostOp == HostOpNone && Body != nil`)
//     receive full body + contract + AoRTE + VC-VACUITY lowering unless
//     `opts.ContractsOnly == true`, in which case they are routed through
//     `lowerContractOnlySig` (contract AoRTE + VC-VACUITY + `P implies Q`
//     anti-vacuity without unfolding loop bodies).
//   - Bodyless closed Host ABI v1 functions/methods/effect ops (`HostOp != HostOpNone`)
//     receive contract AoRTE + VC-VACUITY lowering (skipping body lowering).
func LowerStdModule(prog *sir.Program, mod *sir.Module, opts LowerOptions) *Program {
	reg := NewTypeRegistry()
	var diags []cst.Diagnostic
	var vcs []*VC
	var actors []*ActorMachine

	if prog == nil || mod == nil {
		return &Program{Preamble: reg.EmitPreamble(), Registry: reg}
	}
	if !mod.IsEmbeddedStd() {
		diags = append(diags, cst.Diagnostic{
			Code:     "SHR-VERIFY-STD-ORIGIN",
			Severity: cst.SeverityError,
			File:     mod.FilePath,
			Span:     cst.Span{Start: cst.Pos{Line: 1, Column: 1}, End: cst.Pos{Line: 1, Column: 1}},
			Message:  fmt.Sprintf("LowerStdModule requires an embedded std.* module, got %q", mod.Path),
		})
		return &Program{
			Preamble:    reg.EmitPreamble(),
			Diagnostics: diags,
			Registry:    reg,
		}
	}

	env := newProgEnv(prog, reg, "", &diags)
	preRegisterStdModuleClosure(prog, mod, env)
	reg.FinalizeInhabitation()

	if mod.File != nil {
		lowerModule(env, mod, opts, &vcs, &actors)
	}

	cst.SortDiagnostics(diags)

	return &Program{
		Preamble:    reg.EmitPreamble(),
		VCs:         vcs,
		Actors:      actors,
		Diagnostics: diags,
		Registry:    reg,
	}
}

// Lower translates a type-checked *sir.Program into a deterministic *vir.Program
// containing the SMT-LIB2 Preamble, all Verification Conditions (VCs), ActorMachines
// for L3 / TLA+ export, and any fail-closed static VIR Diagnostics (SHR-VERIFY-*).
func Lower(prog *sir.Program, opts LowerOptions) *Program {
	reg := NewTypeRegistry()
	var diags []cst.Diagnostic
	var vcs []*VC
	var actors []*ActorMachine

	if prog == nil {
		return &Program{Preamble: reg.EmitPreamble(), Registry: reg}
	}

	env := newProgEnv(prog, reg, "", &diags)

	// Pre-register all nominal types, signatures, and expression types in deterministic order
	// so SCC inhabitation (P0-3 mk_bottom_<TypeID>) is finalized before the very first VC.
	preRegisterProgramTypes(prog, env)
	reg.FinalizeInhabitation()

	// Select modules to lower:
	//   - VerifyAll: all non-std production modules in prog.Modules (including unlinked external modules).
	//   - Default / VerifyDeps: deterministic linked reachability closure (P0-2: Verified Set == Linked Set).
	var modulesToLower []*sir.Module
	if opts.VerifyAll {
		for _, mod := range prog.Modules {
			if mod == nil || mod.File == nil || mod.IsEmbeddedStd() {
				continue
			}
			if mod.IsTestFile && !opts.IncludeTests {
				continue
			}
			modulesToLower = append(modulesToLower, mod)
		}
	} else {
		modulesToLower = sir.LinkedModules(prog, sir.LinkOptions{
			IncludeTests: opts.IncludeTests,
			TargetRoots:  opts.TargetModules,
		})
	}
	for _, mod := range modulesToLower {
		if mod == nil || mod.File == nil || mod.IsEmbeddedStd() {
			continue
		}
		lowerModule(env, mod, opts, &vcs, &actors)
	}

	cst.SortDiagnostics(diags)

	return &Program{
		Preamble:    reg.EmitPreamble(),
		VCs:         vcs,
		Actors:      actors,
		Diagnostics: diags,
		Registry:    reg,
	}
}

// preRegisterProgramTypes walks all SIR declarations in deterministic order to seed TypeRegistry.
func preRegisterProgramTypes(prog *sir.Program, env *progEnv) {
	if prog == nil {
		return
	}
	for _, mod := range prog.Modules {
		preRegisterModuleTypes(mod, env)
	}
}

// preRegisterStdModuleClosure pre-registers only `mod` and its transitive imported
// modules in deterministic DFS order so each embedded std.* module's SMT-LIB2 preamble
// stays isolated from unrelated std.* datatypes (e.g. JsonValue vs TomlValue vs CliSpec).
func preRegisterStdModuleClosure(prog *sir.Program, root *sir.Module, env *progEnv) {
	if prog == nil || root == nil {
		return
	}
	visited := make(map[string]bool)
	var visit func(m *sir.Module)
	visit = func(m *sir.Module) {
		if m == nil || visited[m.Path] {
			return
		}
		visited[m.Path] = true
		for _, imp := range m.Imports {
			if imp == nil || imp.SourceModule == "" {
				continue
			}
			if dep := prog.CanonicalModule(imp.SourceModule); dep != nil {
				visit(dep)
			}
		}
		preRegisterModuleTypes(m, env)
	}
	visit(root)
}

func preRegisterModuleTypes(mod *sir.Module, env *progEnv) {
	if mod == nil {
		return
	}
	reg := env.reg
	for _, tname := range mod.TypeOrder {
		td := mod.Types[tname]
		if td == nil {
			continue
		}
		// Register non-generic concrete types immediately so recursive SCCs are discovered up front.
		hasTypeParams := false
		for _, tp := range td.TypeParams {
			if tp != nil && !tp.IsEffectRow {
				hasTypeParams = true
				break
			}
		}
		if !hasTypeParams {
			reg.Register(&sir.NamedType{Module: mod.Path, Name: td.Name, Kind: td.Kind}, env.lookupType)
		}
		for _, f := range td.Fields {
			if f != nil && f.Type != nil {
				reg.Register(f.Type, env.lookupType)
			}
		}
		for _, vr := range td.Variants {
			if vr != nil {
				for _, pt := range vr.Payload {
					reg.Register(pt, env.lookupType)
				}
			}
		}
		if td.InnerType != nil {
			reg.Register(td.InnerType, env.lookupType)
		}
		for _, cp := range td.CtorParams {
			if cp != nil && cp.Type != nil {
				reg.Register(cp.Type, env.lookupType)
			}
		}
		for _, sf := range td.States {
			if sf != nil && sf.Type != nil {
				reg.Register(sf.Type, env.lookupType)
			}
		}
		for _, op := range td.Ops {
			preRegisterFnSig(op, env)
		}
		for _, m := range td.Methods {
			preRegisterFnSig(m, env)
		}
	}
	for _, cname := range mod.ConstOrder {
		if ct := mod.Consts[cname]; ct != nil {
			reg.Register(ct, env.lookupType)
		}
	}
	for _, fname := range mod.FnOrder {
		preRegisterFnSig(mod.Fns[fname], env)
	}
	for _, implRec := range mod.Impls {
		if implRec == nil {
			continue
		}
		if implRec.ForType != nil {
			reg.Register(implRec.ForType, env.lookupType)
		}
		for _, m := range implRec.Methods {
			preRegisterFnSig(m, env)
		}
	}
}

func preRegisterFnSig(sig *sir.FnSig, env *progEnv) {
	if sig == nil {
		return
	}
	for _, p := range sig.Params {
		if p != nil && p.Type != nil {
			env.reg.Register(p.Type, env.lookupType)
		}
	}
	if sig.Return != nil {
		env.reg.Register(sig.Return, env.lookupType)
	}
}

func lowerModule(env *progEnv, mod *sir.Module, opts LowerOptions, vcs *[]*VC, actors *[]*ActorMachine) {
	// 1. Top-level module constants (P0-1, P1-7: emit AoRTE / VC-REQUIRES / VC-ASSERT on initializers).
	for _, cname := range mod.ConstOrder {
		cd := env.lookupConstAST(mod.Path, cname)
		if cd == nil || cd.Value == nil {
			continue
		}
		lowerConstDecl(env, mod, cd, vcs)
	}

	// 2. Nominal type declarations (`type ... where`, `actor`, `effect`, `interface`, value methods).
	for _, tname := range mod.TypeOrder {
		td := mod.Types[tname]
		if td == nil {
			continue
		}
		switch td.Kind {
		case sir.SymTypeWrapper:
			if astDecl := env.lookupTypeAST(mod.Path, tname); astDecl != nil {
				lowerTypeWrapperDecl(env, mod, td, astDecl, vcs)
			}
		case sir.SymActor:
			if astDecl := env.lookupActorAST(mod.Path, tname); astDecl != nil {
				am := lowerActorDecl(env, mod, td, astDecl, vcs)
				if am != nil {
					if !mod.IsExternal || opts.VerifyDeps || opts.VerifyAll {
						*actors = append(*actors, am)
					} else {
						// P1-10: Emit an honest SkippedDependency stub in default L3 mode while
						// L2 has already inductively verified VC-ACTOR-INIT and VC-ACTOR-INV above.
						*actors = append(*actors, &ActorMachine{
							Module:            mod.Path,
							Name:              td.Name,
							Package:           mod.Package,
							IsDependency:      true,
							SkippedDependency: true,
							File:              mod.FilePath,
							Span:              astDecl.Span,
						})
					}
				}
			}
		case sir.SymEffect, sir.SymInterface:
			lowerEffectOrInterfaceDecl(env, mod, td, vcs)
		}

		// Value methods and associated functions attached to this type (skip actor methods; lowered in lowerActorDecl).
		if td.Kind != sir.SymActor {
			for _, m := range td.Methods {
				if m == nil || m.Decl == nil || m.IsBuiltin {
					continue
				}
				ownerName := td.Name + "." + m.Name
				if m.Decl.Body == nil {
					if m.HostOp != stdembed.HostOpNone {
						lowerContractOnlySig(env, mod, ownerName, m, vcs)
					}
					continue
				}
				if opts.ContractsOnly {
					lowerContractOnlySig(env, mod, ownerName, m, vcs)
					continue
				}
				lowerFunctionDecl(env, mod, ownerName, m, nil, nil, false, nil, "", nil, nil, nil, vcs)
			}
		}
	}

	// 3. Top-level functions (`mod.FnOrder`).
	for _, fname := range mod.FnOrder {
		sig := mod.Fns[fname]
		if sig == nil || sig.Decl == nil || sig.IsBuiltin {
			continue
		}
		if sig.Decl.Body == nil {
			if sig.HostOp != stdembed.HostOpNone {
				lowerContractOnlySig(env, mod, sig.Name, sig, vcs)
			}
			continue
		}
		if opts.ContractsOnly {
			lowerContractOnlySig(env, mod, sig.Name, sig, vcs)
			continue
		}
		lowerFunctionDecl(env, mod, sig.Name, sig, nil, nil, false, nil, "", nil, nil, nil, vcs)
	}

	// 4. `impl` blocks (`mod.Impls`) with positional `VC-LSP` alpha-renaming (P1-5).
	for _, implRec := range mod.Impls {
		if implRec == nil || implRec.Decl == nil {
			continue
		}
		lowerImplRecord(env, mod, implRec, opts.ContractsOnly, vcs)
	}
}

// -----------------------------------------------------------------------------
// Top-Level Const AoRTE (P0-1, P1-7)
// -----------------------------------------------------------------------------

func lowerConstDecl(env *progEnv, mod *sir.Module, cd *cst.ConstDecl, vcs *[]*VC) {
	ctx := &fnLowerCtx{
		env:      env,
		mod:      mod,
		declName: "const." + cd.Name,
		file:     mod.FilePath,
		emitVCs:  true,
		declSet:  make(map[string]bool),
		vcs:      vcs,
	}
	st := &lowerState{
		ctx:        ctx,
		curMod:     mod,
		constStack: []string{mod.Path + "." + cd.Name},
	}
	st.lowerExpr(cd.Value)
}

// -----------------------------------------------------------------------------
// Type Wrapper (`type Name(Inner) where P(value)`) — P1-6 Vacuity + P1-7 AoRTE
// -----------------------------------------------------------------------------

func lowerTypeWrapperDecl(env *progEnv, mod *sir.Module, td *sir.TypeDeclInfo, astDecl *cst.TypeDecl, vcs *[]*VC) {
	if astDecl.Where == nil {
		return
	}
	ctx := &fnLowerCtx{
		env:      env,
		mod:      mod,
		declName: td.Name,
		file:     mod.FilePath,
		emitVCs:  true,
		declSet:  make(map[string]bool),
		vcs:      vcs,
	}
	st := &lowerState{
		ctx:        ctx,
		curMod:     mod,
		inContract: true,
	}
	valSym := ctx.freshSym("value", td.InnerType)
	ctx.addWitness(valSym.StrVal, "value", "value", td.InnerType, 0)
	st.bindLocal("value", valSym, td.InnerType, false, true)
	st.paramCount = len(st.locals)
	st.trackTerm(valSym, td.InnerType, true)

	// P1-7: Evaluate `P(value)` unconditionally over all `value` satisfying `ParamInv_Inner(value)`
	// so AoRTE (`100 / value`) and nested helper preconditions are checked with path sensitivity!
	pred := st.lowerExpr(astDecl.Where)

	// P1-6: Emit `VC-VACUITY` (`SAT(ParamInv_Inner(value) /\ P(value))`).
	if pred.IsValid() {
		vacS := st.fork()
		vacS.addHyp(pred)
		vacS.emitVC(VCVacuity, VCPolaritySat, astDecl.Where.NodeSpan(),
			fmt.Sprintf("refinement predicate of type `%s` is satisfiable", td.Name), nil, Expr{})
	}
}

// -----------------------------------------------------------------------------
// Effect / Interface Operation Specs — P1-6 Vacuity + Contract AoRTE
// -----------------------------------------------------------------------------

func lowerEffectOrInterfaceDecl(env *progEnv, mod *sir.Module, td *sir.TypeDeclInfo, vcs *[]*VC) {
	ops := td.Ops
	if td.Kind == sir.SymInterface {
		ops = td.Methods
	}
	for _, op := range ops {
		if op == nil || op.Decl == nil || op.IsBuiltin {
			continue
		}
		lowerContractOnlySig(env, mod, td.Name+"."+op.Name, op, vcs)
	}
}

// lowerContractOnlySig lowers `requires` / `ensures` contract AoRTE and `VC-VACUITY`
// for a bodyless declaration (effect op, interface method, or closed Host ABI v1 op).
func lowerContractOnlySig(env *progEnv, mod *sir.Module, ownerName string, op *sir.FnSig, vcs *[]*VC) {
	if op == nil || op.Decl == nil || op.IsBuiltin {
		return
	}
	var reqClauses, ensClauses []*cst.ContractClause
	for _, c := range op.Decl.Contracts {
		if c == nil {
			continue
		}
		if c.Kind == cst.ClauseRequires {
			reqClauses = append(reqClauses, c)
		} else if c.Kind == cst.ClauseEnsures {
			ensClauses = append(ensClauses, c)
		}
	}
	if len(reqClauses) == 0 && len(ensClauses) == 0 {
		return
	}

	ctx := &fnLowerCtx{
		env:      env,
		mod:      mod,
		declName: ownerName,
		file:     mod.FilePath,
		fnSig:    op,
		emitVCs:  true,
		declSet:  make(map[string]bool),
		vcs:      vcs,
	}
	st := &lowerState{
		ctx:            ctx,
		curMod:         mod,
		inContract:     true,
		currentRetType: op.Return,
	}

	// Pre-call parameter symbols with ParamInv.
	pIdx := 0
	for _, p := range op.Params {
		if p.IsSelf {
			selfSym := ctx.freshSym("self", p.Type)
			ctx.addWitness(selfSym.StrVal, "self", "self", p.Type, -1)
			st.selfVal = selfSym
			st.selfType = p.Type
			st.oldSelfVal = selfSym
			st.bindLocal("self", selfSym, p.Type, p.Mutable, true)
			st.trackTerm(selfSym, p.Type, true)
			continue
		}
		sym := ctx.freshSym("p_"+SanitizeIdent(p.Name), p.Type)
		ctx.addWitness(sym.StrVal, "param", p.Name, p.Type, pIdx)
		st.bindLocal(p.Name, sym, p.Type, p.Mutable, true)
		st.trackTerm(sym, p.Type, true)
		pIdx++
	}
	st.paramCount = len(st.locals)
	st.oldLocals = append([]localVar(nil), st.locals...)

	// Lower requires (emits contract AoRTE) and accumulate.
	for _, rc := range reqClauses {
		re := st.lowerExpr(rc.Expr)
		st.addHyp(re)
	}
	// P1-6: VC-VACUITY for effect/interface/Host ABI operation `requires`.
	if len(reqClauses) > 0 {
		st.emitVC(VCVacuity, VCPolaritySat, op.Decl.Span,
			fmt.Sprintf("precondition of `%s` is satisfiable", ownerName), reqClauses[0], Expr{})
	}

	// P1-6: VC-VACUITY & AoRTE for effect/interface/Host ABI operation `ensures` (prevents `ensures false`).
	if len(ensClauses) > 0 {
		ensS := st.fork()
		// Post-call mut parameters (including mut self) get fresh symbols with StructuralInv.
		for _, p := range op.Params {
			if p.Mutable {
				if p.IsSelf {
					postSelf := ctx.freshSym("post_self", p.Type)
					ensS.updateLocal("self", postSelf, false)
					ensS.trackTerm(postSelf, p.Type, false)
				} else {
					postSym := ctx.freshSym("post_"+SanitizeIdent(p.Name), p.Type)
					ensS.updateLocal(p.Name, postSym, false)
					ensS.trackTerm(postSym, p.Type, false)
				}
			}
		}
		resSym := ctx.freshSym("result", op.Return)
		ctx.addWitness(resSym.StrVal, "result", "result", op.Return, -1)
		ensS.resultVal = resSym
		ensS.hasResult = true
		ensS.inEnsures = true
		// B3: Track return value with ParamInv (true) matching call-site applyModularCallSpec,
		// so `result.len()` inside `ensures` (e.g. Random.nextBytes) knows len <= MaxInt32.
		ensS.trackTerm(resSym, op.Return, true)

		for _, ec := range ensClauses {
			ee := ensS.lowerExpr(ec.Expr)
			ensS.addHyp(ee)
		}
		ensS.emitVC(VCVacuity, VCPolaritySat, op.Decl.Span,
			fmt.Sprintf("postcondition of `%s` is satisfiable", ownerName), ensClauses[0], Expr{})

		// P1-1: Anti-vacuity for `P implies Q` conjuncts inside `ensures`.
		// Checking SAT(requires /\ all_ensures /\ P /\ Q) prevents vacuously
		// satisfied implications such as `(0 <= length <= 67108864) implies false`
		// from passing vacuity merely by picking an input outside the antecedent.
		for _, ec := range ensClauses {
			emitEnsuresImplicationVacuity(ensS, ec, ownerName, ec.Expr)
		}
	}
}

// emitEnsuresImplicationVacuity recursively unwraps parentheses and splits
// top-level `&&` conjunctions; for every `P implies Q` conjunct it emits a
// dedicated `VC-VACUITY` checking SAT(base /\ P /\ Q) (with `requires` and
// `all_ensures` already assumed in `base`), and recurses into `Q` under
// `base /\ P` so nested implications are also checked against vacuity.
func emitEnsuresImplicationVacuity(base *lowerState, ec *cst.ContractClause, ownerName string, expr cst.Expr) {
	if expr == nil {
		return
	}
	switch n := expr.(type) {
	case *cst.ParenExpr:
		emitEnsuresImplicationVacuity(base, ec, ownerName, n.Inner)
	case *cst.BinaryExpr:
		if n.Op == cst.TokAnd {
			emitEnsuresImplicationVacuity(base, ec, ownerName, n.Left)
			emitEnsuresImplicationVacuity(base, ec, ownerName, n.Right)
		} else if n.Op == cst.TokIdent && n.OpText == "implies" {
			impS := base.fork()
			savedEmit := impS.ctx.emitVCs
			impS.ctx.emitVCs = false
			pExpr := impS.lowerExpr(n.Left)
			impS.addHyp(pExpr)
			qS := impS.fork()
			qExpr := qS.lowerExpr(n.Right)
			qS.addHyp(qExpr)
			qS.ctx.emitVCs = savedEmit
			span := n.Span
			if span.Start.Line == 0 && ec != nil {
				span = ec.Span
			}
			qS.emitVC(VCVacuity, VCPolaritySat, span,
				fmt.Sprintf("ensures implication antecedent and consequent of `%s` must be jointly satisfiable", ownerName),
				ec, Expr{})
			emitEnsuresImplicationVacuity(impS, ec, ownerName, n.Right)
		}
	}
}

// -----------------------------------------------------------------------------
// Actor Lowering & ActorMachine Extraction (P0-6, P1-1, P1-6, P1-11)
// -----------------------------------------------------------------------------

func lowerActorDecl(env *progEnv, mod *sir.Module, td *sir.TypeDeclInfo, ad *cst.ActorDecl, vcs *[]*VC) *ActorMachine {
	am := &ActorMachine{
		Module:           mod.Path,
		Name:             td.Name,
		Package:          mod.Package,
		IsDependency:     mod.IsExternal,
		File:             mod.FilePath,
		Span:             ad.Span,
		Decl:             ad,
		TypeInfo:         td,
		UnsupportedShape: checkActorUnsupportedShape(env, td),
		CtorParams:       append([]*sir.ParamInfo(nil), td.CtorParams...),
	}

	// 1. Verify constructor `requires`, `state` initializers, `VC-ACTOR-INIT`, and `VC-VACUITY`.
	initCtx := &fnLowerCtx{
		env:       env,
		mod:       mod,
		declName:  td.Name + ".init",
		file:      mod.FilePath,
		actorInfo: td,
		actorDecl: ad,
		emitVCs:   true,
		declSet:   make(map[string]bool),
		vcs:       vcs,
	}
	initS := &lowerState{
		ctx:    initCtx,
		curMod: mod,
	}

	hasRefinedCtor := false
	for i, cp := range td.CtorParams {
		sym := initCtx.freshSym("c_"+SanitizeIdent(cp.Name), cp.Type)
		initCtx.addWitness(sym.StrVal, "ctor_param", cp.Name, cp.Type, i)
		initS.bindLocal(cp.Name, sym, cp.Type, false, true)
		initS.ctorParams = append(initS.ctorParams, localVar{name: cp.Name, expr: sym, typ: cp.Type, isParam: true})
		initS.trackTerm(sym, cp.Type, true)
		if isRefinedOrActorType(env, cp.Type) {
			hasRefinedCtor = true
		}
	}
	initS.ctorParamCount = len(initS.locals)
	initS.paramCount = len(initS.locals)

	// Lower constructor `requires` (emitting contract AoRTE).
	for _, rc := range ad.Requires {
		if rc == nil || rc.Kind != cst.ClauseRequires {
			continue
		}
		reqS := initS.fork()
		reqS.inContract = true
		re := reqS.lowerExpr(rc.Expr)
		initS.mergeSideEffects(reqS)
		am.CtorRequires = append(am.CtorRequires, re)
		initS.addHyp(re)
	}

	// Lower `state` initializers (emitting AoRTE & VC-REQUIRES).
	for i, sd := range ad.States {
		if sd == nil {
			continue
		}
		var sfType sir.Type = sir.TypeUnit
		if i < len(td.States) && td.States[i] != nil {
			sfType = td.States[i].Type
		}
		initExpr := initS.lowerExpr(sd.Init)
		sym := initCtx.freshSym("init_st_"+SanitizeIdent(sd.Name), sfType)
		initS.addHyp(Eq(sym, initExpr))
		initS.actorState = append(initS.actorState, actorStateVar{name: sd.Name, expr: sym, typ: sfType})
		initS.tracked = append(initS.tracked, trackedTerm{expr: sym, typ: sfType, isParam: isTrackedAsParam(initExpr, initS.tracked)})
		am.States = append(am.States, ActorStateField{
			Name:    sd.Name,
			Type:    sfType,
			Init:    initExpr,
			InitAST: sd.Init,
			Span:    sd.Span,
		})
	}

	// Emit `VC-ACTOR-INIT` for each invariant clause!
	for _, inv := range ad.Invariants {
		if inv == nil {
			continue
		}
		invS := initS.fork()
		if len(invS.locals) > initS.ctorParamCount {
			invS.locals = invS.locals[:initS.ctorParamCount]
		}
		invS.oldLocals = nil
		invS.inContract = true
		invS.inOld = false
		invS.inEnsures = false
		invS.hasResult = false
		invS.resultVal = Expr{}
		ie := invS.lowerExpr(inv.Expr)
		am.Invariants = append(am.Invariants, ie)
		invS.emitVC(VCActorInit, VCPolarityUnsat, inv.Span,
			fmt.Sprintf("actor `%s` initial invariant holds after construction", td.Name), inv, ie)
	}

	// P1-6: Emit `VC-VACUITY` for actor ctor + initial invariant when requires/invariants/refined ctor exist.
	if len(ad.Requires) > 0 || len(ad.Invariants) > 0 || hasRefinedCtor {
		vacS := initS.fork()
		for _, ie := range am.Invariants {
			vacS.addHyp(ie)
		}
		vacS.emitVC(VCVacuity, VCPolaritySat, ad.Span,
			fmt.Sprintf("actor `%s` constructor preconditions and initial invariant are satisfiable", td.Name), nil, Expr{})
	}

	// 2. Lower direct actor methods (both `@exclusive` and non-`@exclusive`) & populate ActorMachine.
	for _, m := range td.Methods {
		if m == nil || m.Decl == nil || m.Decl.Body == nil {
			continue
		}
		ownerName := td.Name + "." + m.Name
		lowerFunctionDecl(env, mod, ownerName, m, td, ad, m.IsExclusive, nil, "", nil, nil, nil, vcs)

		if m.IsExclusive {
			am.ExclusiveActions = append(am.ExclusiveActions, buildActorAction(env, mod, "", m, td, ad))
		} else {
			reason := "degraded_to_l2_non_exclusive_orchestration"
			if m.Effects != nil {
				for _, atom := range m.Effects.Atoms {
					if atom.Kind == sir.AtomNamed {
						reason = "degraded_to_l2_unbounded_effect_domain"
						break
					}
				}
			}
			am.SkippedMethods = append(am.SkippedMethods, NonExclusiveNote{
				MethodName: m.Name,
				Span:       m.Decl.Span,
				Reason:     reason,
			})
		}
	}

	// 3. Collect same-module `@exclusive` `impl Effect for Actor` methods into ActorMachine.ExclusiveActions (P0-6).
	for _, implRec := range mod.Impls {
		if implRec == nil || implRec.ForType == nil || implRec.Target == nil {
			continue
		}
		if implRec.ForType.Module == mod.Path && implRec.ForType.Name == td.Name {
			effName := implRec.Target.Name
			if implRec.Target.Module != "" {
				effName = implRec.Target.Module + "." + implRec.Target.Name
			}
			for _, m := range implRec.Methods {
				if m != nil && m.IsExclusive && m.Decl != nil && m.Decl.Body != nil {
					am.ExclusiveActions = append(am.ExclusiveActions, buildActorAction(env, mod, effName, m, td, ad))
				}
			}
		}
	}

	return am
}

func buildActorAction(env *progEnv, mod *sir.Module, implEffect string, sig *sir.FnSig, td *sir.TypeDeclInfo, ad *cst.ActorDecl) ActorAction {
	var nonSelf []*sir.ParamInfo
	for _, p := range sig.Params {
		if p != nil && !p.IsSelf {
			nonSelf = append(nonSelf, p)
		}
	}
	var reqClauses, ensClauses []*cst.ContractClause
	if sig.Decl != nil {
		for _, c := range sig.Decl.Contracts {
			if c == nil {
				continue
			}
			if c.Kind == cst.ClauseRequires {
				reqClauses = append(reqClauses, c)
			} else if c.Kind == cst.ClauseEnsures {
				ensClauses = append(ensClauses, c)
			}
		}
	}

	// Lower simplified VIR requires/ensures expressions for TLA+/L3 inspection.
	var reqExprs, ensExprs []Expr
	if len(reqClauses) > 0 || len(ensClauses) > 0 {
		dummyCtx := &fnLowerCtx{
			env:       env,
			mod:       mod,
			declName:  td.Name + "." + sig.Name,
			file:      mod.FilePath,
			actorInfo: td,
			actorDecl: ad,
			emitVCs:   false,
			declSet:   make(map[string]bool),
		}
		st := &lowerState{ctx: dummyCtx, curMod: mod, inContract: true}
		for _, cp := range td.CtorParams {
			st.ctorParams = append(st.ctorParams, localVar{name: cp.Name, expr: SymExpr(cp.Name, cp.Type), typ: cp.Type})
		}
		for _, sf := range td.States {
			st.actorState = append(st.actorState, actorStateVar{name: sf.Name, expr: SymExpr(sf.Name, sf.Type), typ: sf.Type})
			st.oldActorState = append(st.oldActorState, actorStateVar{name: sf.Name, expr: SymExpr("old_"+sf.Name, sf.Type), typ: sf.Type})
		}
		for _, p := range nonSelf {
			st.bindLocal(p.Name, SymExpr(p.Name, p.Type), p.Type, p.Mutable, false)
		}
		st.paramCount = len(st.locals)
		st.oldLocals = append([]localVar(nil), st.locals...)
		for _, rc := range reqClauses {
			reqExprs = append(reqExprs, st.lowerExpr(rc.Expr))
		}
		st.inEnsures = true
		st.hasResult = true
		st.resultVal = SymExpr("result", sig.Return)
		for _, ec := range ensClauses {
			ensExprs = append(ensExprs, st.lowerExpr(ec.Expr))
		}
	}

	tlaAction := &TLAAction{
		Name:      sig.Name,
		Params:    nonSelf,
		Requires:  reqClauses,
		Ensures:   ensClauses,
		Body:      sig.Decl.Body,
		Supported: true,
	}
	if reason := checkTLAActionSupport(env, sig, td); reason != "" {
		tlaAction.Supported = false
		tlaAction.UnsupportedReason = reason
	}

	return ActorAction{
		ActionMod:     mod.Path,
		ImplEffect:    implEffect,
		Sig:           sig,
		NonSelfParams: nonSelf,
		Requires:      reqExprs,
		Ensures:       ensExprs,
		BodyTLA:       tlaAction,
	}
}

func checkTLAActionSupport(env *progEnv, sig *sir.FnSig, td *sir.TypeDeclInfo) string {
	for _, p := range sig.Params {
		if p != nil && !p.IsSelf && sir.ContainsFloat64(p.Type, env.lookupType) {
			return "Float64 parameter is unsupported in TLA+ export"
		}
	}
	for _, sf := range td.States {
		if sf != nil && sir.ContainsFloat64(sf.Type, env.lookupType) {
			return "Float64 actor state is unsupported in TLA+ export"
		}
	}
	return ""
}

// checkActorUnsupportedShape checks P1-11: generic actor or ctor/state containing
// FnType, SymActor, SymEffect, SymInterface, or DerivedHandleType.
func checkActorUnsupportedShape(env *progEnv, td *sir.TypeDeclInfo) string {
	for _, tp := range td.TypeParams {
		if tp != nil && !tp.IsEffectRow {
			return "degraded_to_l2_unsupported_actor_shape"
		}
	}
	for _, cp := range td.CtorParams {
		if cp != nil && containsUnsupportedL3Type(env, cp.Type, 0) {
			return "degraded_to_l2_unsupported_actor_shape"
		}
	}
	for _, sf := range td.States {
		if sf != nil && containsUnsupportedL3Type(env, sf.Type, 0) {
			return "degraded_to_l2_unsupported_actor_shape"
		}
	}
	return ""
}

func containsUnsupportedL3Type(env *progEnv, t sir.Type, depth int) bool {
	if t == nil || depth > 8 {
		return false
	}
	t = sir.Prune(t)
	switch v := t.(type) {
	case *sir.FnType, *sir.DerivedHandleType:
		return true
	case *sir.NamedType:
		if v.Kind == sir.SymActor || v.Kind == sir.SymEffect || v.Kind == sir.SymInterface {
			return true
		}
		for _, a := range v.Args {
			if containsUnsupportedL3Type(env, a, depth+1) {
				return true
			}
		}
		td := env.lookupType(v.Module, v.Name)
		if td == nil {
			return false
		}
		if td.Kind == sir.SymActor || td.Kind == sir.SymEffect || td.Kind == sir.SymInterface {
			return true
		}
		switch td.Kind {
		case sir.SymTypeWrapper:
			return containsUnsupportedL3Type(env, substTypeParams(td.InnerType, td.TypeParams, v.Args), depth+1)
		case sir.SymStruct:
			for _, f := range td.Fields {
				if containsUnsupportedL3Type(env, substTypeParams(f.Type, td.TypeParams, v.Args), depth+1) {
					return true
				}
			}
		case sir.SymEnum:
			for _, vr := range td.Variants {
				for _, pt := range vr.Payload {
					if containsUnsupportedL3Type(env, substTypeParams(pt, td.TypeParams, v.Args), depth+1) {
						return true
					}
				}
			}
		}
	}
	return false
}

// -----------------------------------------------------------------------------
// Function / Method / Actor Method / Impl Method Lowering
// -----------------------------------------------------------------------------

func lowerFunctionDecl(
	env *progEnv,
	mod *sir.Module,
	ownerName string,
	sig *sir.FnSig,
	actorTD *sir.TypeDeclInfo,
	actorAD *cst.ActorDecl,
	isActorExcl bool,
	lspTargetOp *sir.FnSig,
	lspTargetMod string,
	lspEnsures []*cst.ContractClause,
	lspTypeNames []string,
	lspTypeArgs []sir.Type,
	vcs *[]*VC,
) {
	if sig == nil || sig.Decl == nil {
		return
	}
	var reqClauses, ensClauses []*cst.ContractClause
	for _, c := range sig.Decl.Contracts {
		if c == nil {
			continue
		}
		if c.Kind == cst.ClauseRequires {
			reqClauses = append(reqClauses, c)
		} else if c.Kind == cst.ClauseEnsures {
			ensClauses = append(ensClauses, c)
		}
	}

	var lspParamNames []string
	for _, p := range sig.Params {
		if p != nil && !p.IsSelf {
			lspParamNames = append(lspParamNames, p.Name)
		}
	}

	ctx := &fnLowerCtx{
		env:          env,
		mod:          mod,
		declName:     ownerName,
		file:         mod.FilePath,
		fnSig:        sig,
		fnReturnType: sig.Return,
		ensures:      ensClauses,
		lspTargetMod: lspTargetMod,
		lspTargetOps: lspTargetOp,
		lspEnsures:   lspEnsures,
		lspParamSyms: lspParamNames,
		lspTypeNames: lspTypeNames,
		lspTypeArgs:  lspTypeArgs,
		actorInfo:    actorTD,
		actorDecl:    actorAD,
		inActorExcl:  isActorExcl,
		emitVCs:      true,
		declSet:      make(map[string]bool),
		vcs:          vcs,
	}

	st := &lowerState{
		ctx:            ctx,
		curMod:         mod,
		currentRetType: sig.Return,
	}

	// Bind actor immutable ctor params & (if @exclusive) pre-state `s_pre` with ParamInv (M5!).
	hasRefinedParam := false
	if actorTD != nil && actorAD != nil {
		actorNamed := &sir.NamedType{Module: actorTD.Module, Name: actorTD.Name, Kind: sir.SymActor}
		selfSym := ctx.freshSym("self", actorNamed)
		ctx.addWitness(selfSym.StrVal, "self", "self", actorNamed, -1)
		st.selfVal = selfSym
		st.selfType = actorNamed
		st.oldSelfVal = selfSym
		st.bindLocal("self", selfSym, actorNamed, false, true)
		st.ctorParamCount = len(st.locals)

		actorEn := env.reg.Register(actorNamed, env.lookupType)
		for i, f := range actorEn.Fields {
			cs := ctx.freshSym("c_"+SanitizeIdent(f.Name), f.Type)
			ctx.addWitness(cs.StrVal, "ctor_param", f.Name, f.Type, i)
			st.addHyp(Eq(CallExpr(f.Selector, f.Type, selfSym), cs))
			st.ctorParams = append(st.ctorParams, localVar{name: f.Name, expr: cs, typ: f.Type, isParam: true})
			st.trackTerm(cs, f.Type, true)
			if isRefinedOrActorType(env, f.Type) {
				hasRefinedParam = true
			}
		}
		// Assume actor constructor `requires`.
		for _, rc := range actorAD.Requires {
			if rc == nil || rc.Kind != cst.ClauseRequires {
				continue
			}
			reqS := st.fork()
			reqS.inContract = true
			savedEmit := reqS.ctx.emitVCs
			reqS.ctx.emitVCs = false
			re := reqS.lowerExpr(rc.Expr)
			reqS.ctx.emitVCs = savedEmit
			st.mergeSideEffects(reqS)
			st.addHyp(re)
		}

		// For @exclusive actor methods, bind pre-state `s_pre` with ParamInv (M5!) + ActorInv!
		if isActorExcl {
			for _, sf := range actorTD.States {
				sSym := ctx.freshSym("st0_"+SanitizeIdent(sf.Name), sf.Type)
				ctx.addWitness(sSym.StrVal, "actor_state", sf.Name, sf.Type, -1)
				st.actorState = append(st.actorState, actorStateVar{name: sf.Name, expr: sSym, typ: sf.Type})
				st.oldActorState = append(st.oldActorState, actorStateVar{name: sf.Name, expr: sSym, typ: sf.Type})
				st.trackTerm(sSym, sf.Type, true) // M5: recursive ParamInv on actor s_pre!
			}
			for _, inv := range actorAD.Invariants {
				if inv == nil {
					continue
				}
				invS := st.fork()
				invS.inContract = true
				savedEmit := invS.ctx.emitVCs
				invS.ctx.emitVCs = false
				ie := invS.lowerExpr(inv.Expr)
				invS.ctx.emitVCs = savedEmit
				st.mergeSideEffects(invS)
				st.addHyp(ie)
			}
		}
	}

	// Bind function/method parameters with recursive ParamInv (M5!).
	pIdx := 0
	for _, p := range sig.Params {
		if p == nil {
			continue
		}
		if p.IsSelf {
			if actorTD != nil {
				continue // Already bound above.
			}
			sym := ctx.freshSym("self", p.Type)
			ctx.addWitness(sym.StrVal, "self", "self", p.Type, -1)
			st.selfVal = sym
			st.selfType = p.Type
			st.oldSelfVal = sym
			st.bindLocal("self", sym, p.Type, p.Mutable, true)
			st.trackTerm(sym, p.Type, true)
			if isRefinedOrActorType(env, p.Type) {
				hasRefinedParam = true
			}
			continue
		}
		sym := ctx.freshSym("p_"+SanitizeIdent(p.Name), p.Type)
		ctx.addWitness(sym.StrVal, "param", p.Name, p.Type, pIdx)
		st.bindLocal(p.Name, sym, p.Type, p.Mutable, true)
		st.trackTerm(sym, p.Type, true)
		if isRefinedOrActorType(env, p.Type) {
			hasRefinedParam = true
		}
		pIdx++
	}
	st.paramCount = len(st.locals)
	st.oldLocals = append([]localVar(nil), st.locals...)

	// Lower `requires` clauses (emitting contract AoRTE) and assume them.
	for _, rc := range reqClauses {
		reqS := st.fork()
		reqS.inContract = true
		re := reqS.lowerExpr(rc.Expr)
		st.mergeSideEffects(reqS)
		st.addHyp(re)
	}

	// P1-6: Emit `VC-VACUITY` when >= 1 requires clause or refined parameter exists.
	if len(reqClauses) > 0 || hasRefinedParam {
		var firstClause *cst.ContractClause
		if len(reqClauses) > 0 {
			firstClause = reqClauses[0]
		}
		st.emitVC(VCVacuity, VCPolaritySat, sig.Decl.Span,
			fmt.Sprintf("preconditions of `%s` are satisfiable", ownerName), firstClause, Expr{})
	}

	// If verifying an `impl` method against a target op's `ensures` (LSP), assume target's `requires`
	// on an additional LSP check pass (note: since VC-LSP-REQUIRES proves R_target => R_impl,
	// R_impl already holds under R_target, and under R_impl the body is checked against E_impl and E_target!).
	if lspTargetOp != nil && lspTargetOp.Decl != nil {
		// Also verify body under R_target if impl has weaker/empty requires.
		_ = lspTargetOp
	}

	// Lower body statements!
	tailVal := st.lowerBlock(sig.Decl.Body)
	if !st.returned {
		// Implicit return at end of void (`Unit`) function/method.
		st.handleReturn(tailVal, sig.Decl.Span)
	}
}

// -----------------------------------------------------------------------------
// Impl Behavioral Subtyping (`VC-LSP-REQUIRES`, `VC-LSP-ENSURES`) — P1-5
// -----------------------------------------------------------------------------

func lowerImplRecord(env *progEnv, mod *sir.Module, implRec *sir.ImplRecord, contractsOnly bool, vcs *[]*VC) {
	if implRec.Target == nil || implRec.ForType == nil {
		return
	}
	targetTD := env.lookupType(implRec.Target.Module, implRec.Target.Name)
	forTD := env.lookupType(implRec.ForType.Module, implRec.ForType.Name)
	var actorTD *sir.TypeDeclInfo
	var actorAD *cst.ActorDecl
	if forTD != nil && forTD.Kind == sir.SymActor {
		actorTD = forTD
		actorAD = env.lookupActorAST(forTD.Module, forTD.Name)
	}

	// Build target interface/effect type-param substitution (`impl Codec<Money> for Money`).
	var targetTPNames []string
	var targetTPArgs []sir.Type
	if targetTD != nil {
		for _, tp := range targetTD.TypeParams {
			if tp != nil && !tp.IsEffectRow {
				targetTPNames = append(targetTPNames, tp.Name)
			}
		}
		targetTPArgs = implRec.Target.Args
	}

	var targetOps []*sir.FnSig
	if targetTD != nil {
		if targetTD.Kind == sir.SymEffect {
			targetOps = targetTD.Ops
		} else if targetTD.Kind == sir.SymInterface {
			targetOps = targetTD.Methods
		}
	}

	for _, m := range implRec.Methods {
		if m == nil || m.Decl == nil || m.IsBuiltin {
			continue
		}
		var targetOp *sir.FnSig
		for _, op := range targetOps {
			if op != nil && op.Name == m.Name {
				targetOp = op
				break
			}
		}

		ownerName := fmt.Sprintf("impl(%s for %s).%s", implRec.Target.Name, implRec.ForType.Name, m.Name)

		var targetReqClauses, targetEnsClauses []*cst.ContractClause
		if targetOp != nil && targetOp.Decl != nil {
			for _, c := range targetOp.Decl.Contracts {
				if c == nil {
					continue
				}
				if c.Kind == cst.ClauseRequires {
					targetReqClauses = append(targetReqClauses, c)
				} else if c.Kind == cst.ClauseEnsures {
					targetEnsClauses = append(targetEnsClauses, c)
				}
			}
		}

		// P1-5: Emit `VC-LSP-REQUIRES` with positional parameter alpha-renaming!
		// ParamInv(self, canonical_args) /\ R_target(canonical_args) => R_impl(self, canonical_args).
		var implReqClauses []*cst.ContractClause
		for _, c := range m.Decl.Contracts {
			if c != nil && c.Kind == cst.ClauseRequires {
				implReqClauses = append(implReqClauses, c)
			}
		}
		if len(implReqClauses) > 0 && targetOp != nil {
			emitLSPRequiresVC(env, mod, ownerName, implRec, m, targetOp, targetReqClauses, implReqClauses, targetTPNames, targetTPArgs, vcs)
		}

		if m.Decl.Body == nil {
			if m.HostOp != stdembed.HostOpNone {
				lowerContractOnlySig(env, mod, ownerName, m, vcs)
			}
			continue
		}
		if contractsOnly {
			lowerContractOnlySig(env, mod, ownerName, m, vcs)
			continue
		}

		// Lower impl method body (checking impl `ensures`, actor `invariant` if `@exclusive`,
		// AND `VC-LSP-ENSURES` against target op `ensures` with positional alpha-renaming!).
		lowerFunctionDecl(
			env, mod, ownerName, m,
			actorTD, actorAD, actorTD != nil && m.IsExclusive,
			targetOp, implRec.Target.Module, targetEnsClauses, targetTPNames, targetTPArgs,
			vcs,
		)
	}
}

func emitLSPRequiresVC(
	env *progEnv,
	mod *sir.Module,
	ownerName string,
	implRec *sir.ImplRecord,
	implSig *sir.FnSig,
	targetOp *sir.FnSig,
	targetReqs []*cst.ContractClause,
	implReqs []*cst.ContractClause,
	targetTPNames []string,
	targetTPArgs []sir.Type,
	vcs *[]*VC,
) {
	ctx := &fnLowerCtx{
		env:      env,
		mod:      mod,
		declName: ownerName,
		file:     mod.FilePath,
		emitVCs:  true,
		declSet:  make(map[string]bool),
		vcs:      vcs,
	}
	st := &lowerState{
		ctx:        ctx,
		curMod:     mod,
		inContract: true,
	}

	// Bind `self` for impl.
	for _, p := range implSig.Params {
		if p != nil && p.IsSelf {
			selfSym := ctx.freshSym("__lsp_self", p.Type)
			ctx.addWitness(selfSym.StrVal, "self", "self", p.Type, -1)
			st.selfVal = selfSym
			st.selfType = p.Type
			st.oldSelfVal = selfSym
			st.bindLocal("self", selfSym, p.Type, p.Mutable, true)
			st.trackTerm(selfSym, p.Type, true)
			break
		}
	}

	// Positionally match non-self params 0..n-1 onto canonical `__lsp_p<i>_old` symbols (P1-5)!
	var implParams []*sir.ParamInfo
	for _, p := range implSig.Params {
		if p != nil && !p.IsSelf {
			implParams = append(implParams, p)
		}
	}
	var targetParams []*sir.ParamInfo
	for _, p := range targetOp.Params {
		if p != nil && !p.IsSelf {
			targetParams = append(targetParams, p)
		}
	}

	canonSyms := make([]Expr, len(implParams))
	for i, ip := range implParams {
		sym := ctx.declareFixedSym(fmt.Sprintf("__lsp_p%d_old", i), ip.Type)
		ctx.addWitness(sym.StrVal, "param", ip.Name, ip.Type, i)
		canonSyms[i] = sym
		st.trackTerm(sym, ip.Type, true)
	}

	// Evaluate target op's `requires` in target module using target param names -> canonSyms.
	if len(targetReqs) > 0 {
		tS := st.fork()
		tS.curMod = env.prog.CanonicalModule(implRec.Target.Module)
		tS.locals = nil
		tS.oldLocals = nil
		tS.ctorParams = nil
		tS.actorState = nil
		tS.oldActorState = nil
		tS.typeSubstNames = targetTPNames
		tS.typeSubstVals = targetTPArgs
		for i, tp := range targetParams {
			if i < len(canonSyms) {
				tS.bindLocal(tp.Name, canonSyms[i], substTypeParamsByNames(tp.Type, targetTPNames, targetTPArgs), tp.Mutable, true)
			}
		}
		tS.oldLocals = append([]localVar(nil), tS.locals...)
		savedEmit := tS.ctx.emitVCs
		tS.ctx.emitVCs = false
		for _, rc := range targetReqs {
			re := tS.lowerExpr(rc.Expr)
			st.addHyp(re)
		}
		tS.ctx.emitVCs = savedEmit
		st.mergeSideEffects(tS)
	}

	// Evaluate impl method's `requires` using impl param names -> canonSyms.
	for i, ip := range implParams {
		st.bindLocal(ip.Name, canonSyms[i], ip.Type, ip.Mutable, true)
	}
	st.oldLocals = append([]localVar(nil), st.locals...)
	for _, rc := range implReqs {
		reqS := st.fork()
		savedEmit := reqS.ctx.emitVCs
		reqS.ctx.emitVCs = false
		re := reqS.lowerExpr(rc.Expr)
		reqS.ctx.emitVCs = savedEmit
		st.mergeSideEffects(reqS)
		st.emitVC(VCLSPRequires, VCPolarityUnsat, rc.Span,
			fmt.Sprintf("LSP precondition weakening check for `%s`", ownerName), rc, re)
	}
}

func isRefinedOrActorType(env *progEnv, t sir.Type) bool {
	return isRefinedOrActorTypeRec(env, t, nil)
}

func isRefinedOrActorTypeRec(env *progEnv, t sir.Type, visited []string) bool {
	if t == nil {
		return false
	}
	t = sir.Prune(t)
	nt, ok := t.(*sir.NamedType)
	if !ok {
		return false
	}
	en := env.reg.Register(t, env.lookupType)
	if slices.Contains(visited, en.ShapeKey) {
		return false
	}
	nextVisited := append(visited, en.ShapeKey)
	if nt.Module == "" {
		for _, a := range nt.Args {
			if isRefinedOrActorTypeRec(env, a, nextVisited) {
				return true
			}
		}
		return false
	}
	td := env.lookupType(nt.Module, nt.Name)
	if td == nil {
		return false
	}
	switch td.Kind {
	case sir.SymTypeWrapper:
		if astDecl := env.lookupTypeAST(nt.Module, nt.Name); astDecl != nil && astDecl.Where != nil {
			return true
		}
		return isRefinedOrActorTypeRec(env, substTypeParams(td.InnerType, td.TypeParams, nt.Args), nextVisited)
	case sir.SymActor:
		if astDecl := env.lookupActorAST(nt.Module, nt.Name); astDecl != nil && len(astDecl.Requires) > 0 {
			return true
		}
		for _, cp := range td.CtorParams {
			if isRefinedOrActorTypeRec(env, substTypeParams(cp.Type, td.TypeParams, nt.Args), nextVisited) {
				return true
			}
		}
	case sir.SymStruct:
		for _, f := range td.Fields {
			if isRefinedOrActorTypeRec(env, substTypeParams(f.Type, td.TypeParams, nt.Args), nextVisited) {
				return true
			}
		}
	case sir.SymEnum:
		for _, vr := range td.Variants {
			for _, pt := range vr.Payload {
				if isRefinedOrActorTypeRec(env, substTypeParams(pt, td.TypeParams, nt.Args), nextVisited) {
					return true
				}
			}
		}
	}
	return false
}
