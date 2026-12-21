package codegen

import (
	"fmt"
	"strconv"
	"strings"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/sir"
)

func (pe *programEmitter) emitModuleDecls(fb *fileBuilder, mod *sir.Module) error {
	// 1. Nominal types in deterministic TypeOrder.
	for _, typeName := range mod.TypeOrder {
		td := mod.Types[typeName]
		if td == nil {
			continue
		}
		switch td.Kind {
		case sir.SymStruct:
			if err := pe.emitStructDecl(fb, mod, td); err != nil {
				return err
			}
		case sir.SymEnum:
			if err := pe.emitEnumDecl(fb, mod, td); err != nil {
				return err
			}
		case sir.SymTypeWrapper:
			if err := pe.emitTypeWrapperDecl(fb, mod, td); err != nil {
				return err
			}
		case sir.SymInterface:
			if err := pe.emitInterfaceDecl(fb, td); err != nil {
				return err
			}
		case sir.SymEffect:
			if err := pe.emitEffectDecl(fb, mod, td); err != nil {
				return err
			}
		case sir.SymActor:
			if err := pe.emitActorDecl(fb, mod, td); err != nil {
				return err
			}
		}
	}

	// 2. Module constants (on-demand memoized getters; eagerly driven by shrInitConsts).
	for _, constName := range mod.ConstOrder {
		ct := mod.Consts[constName]
		goType := LowerGoType(pe.prog, ct, TypeEnv{})
		fb.writef("var %s %s\n", MangleConst(mod.Path, constName), goType)
		fb.writef("var %s bool\n", mangleConstDone(mod.Path, constName))
		fb.writef("var %s bool\n", mangleConstInit(mod.Path, constName))
		if err := pe.emitConstGetter(fb, mod, constName, ct, goType); err != nil {
			return err
		}
	}

	// 3. Top-level functions in deterministic FnOrder.
	for _, fnName := range mod.FnOrder {
		sig := mod.Fns[fnName]
		if sig == nil || sig.Decl == nil || sig.Decl.Body == nil {
			continue
		}
		if err := pe.emitFnDecl(fb, mod, MangleFn(mod.Path, sig.Name), sig, TypeEnv{}, nil, nil); err != nil {
			return err
		}
	}

	// 4. Concrete `impl` declarations in deterministic mod.Impls order.
	for _, rec := range mod.Impls {
		if rec == nil || rec.Target == nil || rec.ForType == nil {
			continue
		}
		if err := pe.emitImplDecl(fb, mod, rec); err != nil {
			return err
		}
	}

	return nil
}

func (pe *programEmitter) emitConstGetter(fb *fileBuilder, mod *sir.Module, constName string, ct sir.Type, goType string) error {
	key := declKey(mod.Path, constName)
	cd := pe.constDeclAST[key]
	cVar := MangleConst(mod.Path, constName)
	doneVar := mangleConstDone(mod.Path, constName)
	initVar := mangleConstInit(mod.Path, constName)
	getName := mangleGetConst(mod.Path, constName)

	fb.writef("func %s(_c shrCtx) %s {\n", getName, goType)
	fb.writef("\tif %s {\n\t\treturn %s\n\t}\n", doneVar, cVar)
	fb.writef("\tif %s {\n\t\tshrThrow(shrTrapRuntime, shrSpan{}, %s)\n\t}\n",
		initVar, strconv.Quote(fmt.Sprintf("cyclic constant initialization involving `%s`", key)))
	fb.writef("\t%s = true\n", initVar)
	fb.writef("\tdefer func() { %s = false }()\n", initVar)
	if cd == nil || cd.Value == nil {
		fb.writef("\t_ = _c\n\t%s = true\n\treturn %s\n}\n\n", doneVar, cVar)
		return nil
	}
	fb.writef("\tvar _val %s\n", goType)
	fb.writeString("\tif _trap := shrCatchTrap(func() {\n")
	fb.writeString("\t\t_c = shrCtx{ctx: _c.ctx, depth: 0, steps: _c.steps, stepLimit: _c.stepLimit}\n")
	fb.writeString("\t\t_ = _c\n")
	fe := newFnEmitter(pe, fb, mod, TypeEnv{}, ct, false, "struct{}{}", sir.EmptyEffectRow())
	valExpr, err := fe.emitExpr(cd.Value, ct)
	if err != nil {
		return err
	}
	fe.flushTo(fb, "\t\t")
	fb.writef("\t\t_val = %s\n", valExpr)
	fb.writeString("\t}); _trap != nil {\n")
	fb.writef("\t\tshrThrowErr(_trap.withLocation(%s))\n", formatSpanLiteral(mod.FilePath, cd.Span))
	fb.writeString("\t}\n")
	fb.writef("\t%s = _val\n", cVar)
	fb.writef("\t%s = true\n", doneVar)
	fb.writeString("\treturn _val\n}\n\n")
	return nil
}

// -----------------------------------------------------------------------------
// Struct, Enum & Refined Type Wrapper Declarations
// -----------------------------------------------------------------------------

func (pe *programEmitter) emitStructDecl(fb *fileBuilder, mod *sir.Module, td *sir.TypeDeclInfo) error {
	tpStr := LowerTypeParams(td.TypeParams, TypeEnv{})
	fb.writef("type %s%s struct {\n", MangleStruct(td.Module, td.Name), tpStr)
	for _, f := range td.Fields {
		if f == nil {
			continue
		}
		fb.writef("\t%s %s\n", mangleStructField(td.Module, td.Name, f.Name), LowerGoType(pe.prog, f.Type, TypeEnv{}))
	}
	fb.writeString("}\n\n")

	fb.writeString(EmitNominalTypeRepDecl(pe.prog, td))
	fb.writeString("\n")

	return pe.emitNominalMethods(fb, mod, td)
}

func (pe *programEmitter) emitEnumDecl(fb *fileBuilder, mod *sir.Module, td *sir.TypeDeclInfo) error {
	tpStr := LowerTypeParams(td.TypeParams, TypeEnv{})
	tpUse := formatDataTypeParamUse(td.TypeParams)

	fb.writef("type %s%s struct {\n", MangleEnum(td.Module, td.Name), tpStr)
	fb.writeString("\ttag int\n")
	for k, vr := range td.Variants {
		if vr == nil || len(vr.Payload) == 0 {
			continue
		}
		fb.writef("\t%s *%s%s\n", EnumVariantFieldName(k), MangleEnumPayloadType(td.Module, td.Name, vr.Name), tpUse)
	}
	fb.writeString("}\n\n")

	for _, vr := range td.Variants {
		if vr == nil || len(vr.Payload) == 0 {
			continue
		}
		fb.writef("type %s%s struct {\n", MangleEnumPayloadType(td.Module, td.Name, vr.Name), tpStr)
		for pi, pt := range vr.Payload {
			fb.writef("\t%s %s\n", EnumPayloadFieldName(pi), LowerGoType(pe.prog, pt, TypeEnv{}))
		}
		fb.writeString("}\n\n")
	}

	fb.writeString(EmitNominalTypeRepDecl(pe.prog, td))
	fb.writeString("\n")

	return pe.emitNominalMethods(fb, mod, td)
}

func (pe *programEmitter) emitTypeWrapperDecl(fb *fileBuilder, mod *sir.Module, td *sir.TypeDeclInfo) error {
	tpStr := LowerTypeParams(td.TypeParams, TypeEnv{})
	innerGo := LowerGoType(pe.prog, td.InnerType, TypeEnv{})
	wrapType := nominalDeclGoType(td)

	fb.writef("type %s%s struct {\n", MangleTypeWrapper(td.Module, td.Name), tpStr)
	fb.writef("\tinner %s\n", innerGo)
	fb.writeString("}\n\n")

	fb.writeString(EmitNominalTypeRepDecl(pe.prog, td))
	fb.writeString("\n")

	astDecl := pe.typeDeclAST[declKey(td.Module, td.Name)]
	var fromSig, valueSig *sir.FnSig
	for _, m := range td.Methods {
		if m == nil {
			continue
		}
		if m.Name == "from" && !m.HasSelf {
			fromSig = m
		} else if m.Name == "value" && m.HasSelf {
			valueSig = m
		}
	}

	// Synthetic `<Type>.from(value)` constructor.
	if fromSig != nil {
		tpSig, params, retGo := LowerSigParams(pe.prog, fromSig, TypeEnv{})
		fb.writef("func %s%s(%s) %s {\n",
			MangleAssocFn(td.Module, td.Name, "from"), tpSig, FormatGoParams(params), retGo)
		fb.writeString("\t_ = _ev\n")
		valParamGo := MangleLocal("value", 0)
		if astDecl != nil && astDecl.Where != nil {
			fb.writef("\t_c = _c.enter(%s)\n", formatSpanLiteral(mod.FilePath, td.Span))
			fb.writeString("\t_ = _c\n")
			fe := newFnEmitter(pe, fb, mod, TypeEnv{}, sir.TypeBool, false, "struct{}{}", sir.EmptyEffectRow())
			fe.bindLocal("value", valParamGo, td.InnerType, false, false, "")
			condExpr, err := fe.emitExpr(astDecl.Where, sir.TypeBool)
			if err != nil {
				return err
			}
			fe.flushTo(fb, "\t")
			fb.writef("\tif !(%s) {\n", condExpr)
			fb.writef("\t\treturn shrErr[%s, string](%s)\n", wrapType, strconv.Quote("refinement constraint failed for "+td.Name))
			fb.writeString("\t}\n")
		} else {
			fb.writeString("\t_ = _c\n")
		}
		fb.writef("\treturn shrOk[%s, string](%s{inner: %s})\n", wrapType, wrapType, valParamGo)
		fb.writeString("}\n\n")
	}

	// Synthetic `<Type>.value(self)` accessor.
	if valueSig != nil {
		tpSig, params, retGo := LowerSigParams(pe.prog, valueSig, TypeEnv{})
		fb.writef("func %s%s(%s) %s {\n",
			MangleMethod(td.Module, td.Name, "value"), tpSig, FormatGoParams(params), retGo)
		fb.writeString("\t_ = _c\n\t_ = _ev\n")
		selfParamGo := MangleLocal("self", 0)
		fb.writef("\treturn %s.inner\n", selfParamGo)
		fb.writeString("}\n\n")
	}

	// Any additional user-declared methods / associated functions on the refined type.
	return pe.emitNominalMethods(fb, mod, td)
}

func (pe *programEmitter) emitNominalMethods(fb *fileBuilder, mod *sir.Module, td *sir.TypeDeclInfo) error {
	for _, m := range td.Methods {
		if m == nil || m.Decl == nil || m.Decl.Body == nil {
			continue
		}
		var goName string
		if m.HasSelf {
			goName = MangleMethod(td.Module, td.Name, m.Name)
		} else {
			goName = MangleAssocFn(td.Module, td.Name, m.Name)
		}
		if err := pe.emitFnDecl(fb, mod, goName, m, TypeEnv{}, nil, nil); err != nil {
			return err
		}
	}
	return nil
}

func formatDataTypeParamUse(typeParams []*sir.TypeParamInfo) string {
	var parts []string
	for _, tp := range typeParams {
		if tp != nil && !tp.IsEffectRow {
			parts = append(parts, MangleTypeParam(tp.Name))
		}
	}
	if len(parts) == 0 {
		return ""
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

// -----------------------------------------------------------------------------
// Pure Interface & Effect Interface Declarations
// -----------------------------------------------------------------------------

func (pe *programEmitter) emitInterfaceDecl(fb *fileBuilder, td *sir.TypeDeclInfo) error {
	tpStr := LowerTypeParams(td.TypeParams, TypeEnv{})
	fb.writef("type %s%s struct {\n", MangleIface(td.Module, td.Name), tpStr)
	for _, m := range td.Methods {
		if m == nil {
			continue
		}
		var paramTypes []string
		paramTypes = append(paramTypes, "shrCtx", "struct{}", "any")
		for _, p := range m.Params {
			if p == nil || p.IsSelf {
				continue
			}
			pt := LowerGoType(pe.prog, p.Type, TypeEnv{})
			if p.Mutable {
				pt = "*" + pt
			}
			paramTypes = append(paramTypes, pt)
		}
		retGo := LowerGoType(pe.prog, m.Return, TypeEnv{})
		if m.SelfMutable {
			fb.writef("\t%s func(%s) (%s, any)\n", MangleOp(m.Name), strings.Join(paramTypes, ", "), retGo)
		} else {
			fb.writef("\t%s func(%s) %s\n", MangleOp(m.Name), strings.Join(paramTypes, ", "), retGo)
		}
	}
	fb.writeString("}\n\n")
	return nil
}

func (pe *programEmitter) emitEffectDecl(fb *fileBuilder, mod *sir.Module, td *sir.TypeDeclInfo) error {
	ifaceName := MangleEffect(td.Module, td.Name)
	fb.writef("type %s interface {\n", ifaceName)
	for _, op := range td.Ops {
		if op == nil {
			continue
		}
		fb.writef("\t%s\n", FormatEffectOpMethodSig(pe.prog, op, TypeEnv{}))
	}
	fb.writeString("}\n\n")

	// Emit boundary wrapper `shrInvoke_<mod>_<Eff>_<op>` for each op.
	for _, op := range td.Ops {
		if op == nil {
			continue
		}
		if err := pe.emitEffectOpInvoker(fb, mod, td, op); err != nil {
			return err
		}
	}
	return nil
}

func (pe *programEmitter) emitEffectOpInvoker(fb *fileBuilder, mod *sir.Module, td *sir.TypeDeclInfo, op *sir.FnSig) error {
	ifaceName := MangleEffect(td.Module, td.Name)
	invokeName := mangleInvokeEffectOp(td.Module, td.Name, op.Name)
	methodName, opParams, retGo := LowerEffectOpMethodSig(pe.prog, op, TypeEnv{})

	// Invoker parameters: _c shrCtx, _sp shrSpan, _h shrX_..., followed by opParams[1:]
	fullParams := make([]GoParam, 0, len(opParams)+2)
	fullParams = append(fullParams,
		GoParam{Name: "_c", Type: "shrCtx"},
		GoParam{Name: "_sp", Type: "shrSpan"},
		GoParam{Name: "_h", Type: ifaceName},
	)
	fullParams = append(fullParams, opParams[1:]...)

	var forwardArgs []string
	forwardArgs = append(forwardArgs, "_c.at(_sp)")
	for _, p := range opParams[1:] {
		forwardArgs = append(forwardArgs, p.Name)
	}

	fb.writef("func %s(%s) %s {\n", invokeName, FormatGoParams(fullParams), retGo)
	fb.writef("\tif _h == nil {\n\t\tshrThrow(shrTrapUnhandledEffect, _sp, %s)\n\t}\n",
		strconv.Quote(fmt.Sprintf("unhandled effect `%s.%s`", declKey(td.Module, td.Name), op.Name)))

	hasContracts := op.Decl != nil && len(op.Decl.Contracts) > 0
	if !hasContracts {
		fb.writeString("\tif _c.depth+1 > shrMaxCallDepth {\n")
		fb.writeString("\t\tshrThrow(shrTrapStackOverflow, _sp, \"maximum call depth 1024 exceeded\")\n")
		fb.writeString("\t}\n")
		fb.writef("\treturn _h.%s(%s)\n}\n\n", methodName, strings.Join(forwardArgs, ", "))
		return nil
	}

	// Effect op with requires/ensures boundary contracts (strictly pure contract frame).
	fb.writeString("\t_cContract := _c.at(_sp).enter(_sp)\n")
	fb.writeString("\t_ = _cContract\n")

	opEnv := TypeEnv{}.WithBoxedEffectOpRows(op)
	fe := newFnEmitter(pe, fb, mod, opEnv, op.Return, false, "struct{}{}", sir.EmptyEffectRow())
	fe.ctxVar = "_cContract"

	// Bind op parameters into fe's lexical scope and snapshot for old(...) if ensures exists.
	hasEnsures := hasContractKind(op.Decl.Contracts, cst.ClauseEnsures)
	valIdx := 0
	for _, p := range op.Params {
		if p == nil || p.IsSelf {
			continue
		}
		pGo := MangleLocal(p.Name, valIdx)
		oldGo := ""
		if hasEnsures {
			oldGo = fmt.Sprintf("_old_p_%d", valIdx)
			if p.Mutable {
				fb.writef("\t%s := *%s\n\t_ = %s\n", oldGo, pGo, oldGo)
			} else {
				fb.writef("\t%s := %s\n\t_ = %s\n", oldGo, pGo, oldGo)
			}
		}
		fe.bindLocal(p.Name, pGo, p.Type, p.Mutable, p.Mutable, oldGo)
		valIdx++
	}

	// Check requires before dispatch.
	if err := fe.emitRequires(op.Decl.Contracts); err != nil {
		return err
	}
	fe.flushTo(fb, "\t")

	// Dispatch to handler (pass original `_c` so handler impl increments depth once).
	fb.writef("\t_result := _h.%s(%s)\n", methodName, strings.Join(forwardArgs, ", "))

	// Check ensures on `_result`.
	if hasEnsures {
		if err := fe.emitEnsures(op.Decl.Contracts, "_result", op.Return); err != nil {
			return err
		}
		fe.flushTo(fb, "\t")
	}

	fb.writeString("\treturn _result\n}\n\n")
	return nil
}

// -----------------------------------------------------------------------------
// Actor Declarations (Leaf-Only @exclusive CoW + Zero Poison)
// -----------------------------------------------------------------------------

func (pe *programEmitter) emitActorDecl(fb *fileBuilder, mod *sir.Module, td *sir.TypeDeclInfo) error {
	fb.useImport("sync")

	tpStr := LowerTypeParams(td.TypeParams, TypeEnv{})
	tpUse := formatDataTypeParamUse(td.TypeParams)
	ctorStruct := mangleActorCtorStruct(td.Module, td.Name)
	stateStruct := mangleActorStateStruct(td.Module, td.Name)
	actorStruct := MangleActor(td.Module, td.Name)
	astDecl := pe.actorDeclAST[declKey(td.Module, td.Name)]

	// Ctor params struct.
	fb.writef("type %s%s struct {\n", ctorStruct, tpStr)
	for _, cp := range td.CtorParams {
		if cp == nil {
			continue
		}
		fb.writef("\t%s %s\n", MangleField(cp.Name), LowerGoType(pe.prog, cp.Type, TypeEnv{}))
	}
	fb.writeString("}\n\n")

	// Mutable state struct (value type -> O(1) CoW snapshot via `_working := self.state`).
	fb.writef("type %s%s struct {\n", stateStruct, tpStr)
	for _, st := range td.States {
		if st == nil {
			continue
		}
		fb.writef("\t%s %s\n", MangleField(st.Name), LowerGoType(pe.prog, st.Type, TypeEnv{}))
	}
	fb.writeString("}\n\n")

	// Actor handle struct storing mutex, ctor, state, AND generic TypeReps + interface witnesses.
	fb.writef("type %s%s struct {\n", actorStruct, tpStr)
	fb.writeString("\tmu sync.Mutex\n")
	fb.writef("\tctor %s%s\n", ctorStruct, tpUse)
	fb.writef("\tstate %s%s\n", stateStruct, tpUse)
	for _, tp := range td.TypeParams {
		if tp == nil || tp.IsEffectRow {
			continue
		}
		fb.writef("\t%s *shrTypeRep[%s]\n", MangleTypeRepParam(tp.Name), MangleTypeParam(tp.Name))
	}
	for _, tp := range td.TypeParams {
		if tp == nil || tp.IsEffectRow {
			continue
		}
		boundIdx := 0
		for _, b := range tp.Bounds {
			if IsBuiltinEqOrOrd(b) {
				continue
			}
			fb.writef("\t%s %s\n", MangleWitnessParam(tp.Name, boundIdx), LowerGoType(pe.prog, b, TypeEnv{}))
			boundIdx++
		}
	}
	fb.writeString("}\n\n")

	// Actor constructor `shrNewA_<mod>_<Name>`.
	if err := pe.emitActorCtor(fb, mod, td, astDecl); err != nil {
		return err
	}

	// Actor methods (`@exclusive` and non-`@exclusive`).
	for _, m := range td.Methods {
		if m == nil || m.Decl == nil || m.Decl.Body == nil {
			continue
		}
		goName := MangleMethod(td.Module, td.Name, m.Name)
		if err := pe.emitActorMethodDecl(fb, mod, td, astDecl, goName, m, TypeEnv{}); err != nil {
			return err
		}
	}
	return nil
}

func (pe *programEmitter) emitActorCtor(fb *fileBuilder, mod *sir.Module, td *sir.TypeDeclInfo, astDecl *cst.ActorDecl) error {
	tpStr := LowerTypeParams(td.TypeParams, TypeEnv{})
	tpUse := formatDataTypeParamUse(td.TypeParams)
	ctorStruct := mangleActorCtorStruct(td.Module, td.Name)
	stateStruct := mangleActorStateStruct(td.Module, td.Name)
	actorStruct := MangleActor(td.Module, td.Name)

	var params []GoParam
	params = append(params, GoParam{Name: "_c", Type: "shrCtx"})
	for _, tp := range td.TypeParams {
		if tp == nil || tp.IsEffectRow {
			continue
		}
		params = append(params, GoParam{
			Name: MangleTypeRepParam(tp.Name),
			Type: "*shrTypeRep[" + MangleTypeParam(tp.Name) + "]",
		})
	}
	for _, tp := range td.TypeParams {
		if tp == nil || tp.IsEffectRow {
			continue
		}
		boundIdx := 0
		for _, b := range tp.Bounds {
			if IsBuiltinEqOrOrd(b) {
				continue
			}
			params = append(params, GoParam{
				Name: MangleWitnessParam(tp.Name, boundIdx),
				Type: LowerGoType(pe.prog, b, TypeEnv{}),
			})
			boundIdx++
		}
	}
	for i, cp := range td.CtorParams {
		if cp == nil {
			continue
		}
		params = append(params, GoParam{
			Name: MangleLocal(cp.Name, i),
			Type: LowerGoType(pe.prog, cp.Type, TypeEnv{}),
		})
	}

	fb.writef("func %s%s(%s) *%s%s {\n",
		mangleActorCtor(td.Module, td.Name), tpStr, FormatGoParams(params), actorStruct, tpUse)
	fb.writef("\t_c = _c.enter(%s)\n", formatSpanLiteral(mod.FilePath, td.Span))
	fb.writeString("\t_ = _c\n")

	// Assemble ctor struct fields.
	var ctorInits []string
	for i, cp := range td.CtorParams {
		if cp == nil {
			continue
		}
		ctorInits = append(ctorInits, MangleField(cp.Name)+": "+MangleLocal(cp.Name, i))
	}
	fb.writef("\t_ctor := %s%s{%s}\n", ctorStruct, tpUse, strings.Join(ctorInits, ", "))
	fb.writef("\tvar _working %s%s\n", stateStruct, tpUse)
	fb.writeString("\t_ = _working\n")
	fb.writef("\t_self := &%s%s{ctor: _ctor", actorStruct, tpUse)
	for _, tp := range td.TypeParams {
		if tp == nil || tp.IsEffectRow {
			continue
		}
		tr := MangleTypeRepParam(tp.Name)
		fb.writef(", %s: %s", tr, tr)
	}
	for _, tp := range td.TypeParams {
		if tp == nil || tp.IsEffectRow {
			continue
		}
		boundIdx := 0
		for _, b := range tp.Bounds {
			if IsBuiltinEqOrOrd(b) {
				continue
			}
			w := MangleWitnessParam(tp.Name, boundIdx)
			fb.writef(", %s: %s", w, w)
			boundIdx++
		}
	}
	fb.writeString("}\n")

	// Build pure emitter with ctorParams and _working state visible.
	fe := newFnEmitter(pe, fb, mod, TypeEnv{}, sir.TypeUnit, true, "struct{}{}", sir.EmptyEffectRow())
	fe.fnTypeParams = td.TypeParams
	fe.actorDecl = td
	fe.actorAST = astDecl
	fe.actorWorkingVar = "_working"
	fe.inActorExclusive = true
	actorSelfType := &sir.NamedType{Module: td.Module, Name: td.Name, Kind: sir.SymActor}
	for _, tp := range td.TypeParams {
		if tp != nil && !tp.IsEffectRow {
			actorSelfType.Args = append(actorSelfType.Args, &sir.TypeParamType{Name: tp.Name, Bounds: tp.Bounds})
		}
	}
	fe.selfBinding = &localBinding{goExpr: "_self", typ: actorSelfType}
	for i, cp := range td.CtorParams {
		if cp == nil {
			continue
		}
		fe.bindLocal(cp.Name, MangleLocal(cp.Name, i), cp.Type, false, false, MangleLocal(cp.Name, i))
	}

	// Check constructor `requires`.
	if astDecl != nil && len(astDecl.Requires) > 0 {
		if err := fe.emitRequires(astDecl.Requires); err != nil {
			return err
		}
		fe.flushTo(fb, "\t")
	}

	// Evaluate each `state` initializer sequentially (earlier states visible via self.<state>).
	if astDecl != nil {
		for i, st := range astDecl.States {
			if st == nil || st.Init == nil {
				continue
			}
			var stType sir.Type
			if i < len(td.States) && td.States[i] != nil {
				stType = td.States[i].Type
			}
			valExpr, err := fe.emitExpr(st.Init, stType)
			if err != nil {
				return err
			}
			fe.flushTo(fb, "\t")
			fb.writef("\t_working.%s = %s\n", MangleField(st.Name), valExpr)
		}
	}

	// Check actor `invariant` clauses against initial `_working` state.
	if astDecl != nil && len(astDecl.Invariants) > 0 {
		if err := fe.emitActorInvariants(mod, td, astDecl.Invariants, "_self", "_working"); err != nil {
			return err
		}
		fe.flushTo(fb, "\t")
	}

	fb.writeString("\t_self.state = _working\n")
	fb.writeString("\treturn _self\n}\n\n")
	return nil
}

func (pe *programEmitter) emitActorMethodDecl(
	fb *fileBuilder,
	mod *sir.Module,
	actorTD *sir.TypeDeclInfo,
	actorAST *cst.ActorDecl,
	goName string,
	sig *sir.FnSig,
	env TypeEnv,
) error {
	// Combine actor's data type params + method's own type params (avoiding duplicates).
	combinedTPs := make([]*sir.TypeParamInfo, 0, len(actorTD.TypeParams)+len(sig.TypeParams))
	actorTPNames := make(map[string]bool)
	for _, tp := range actorTD.TypeParams {
		if tp != nil && !tp.IsEffectRow {
			combinedTPs = append(combinedTPs, tp)
			actorTPNames[tp.Name] = true
		}
	}
	for _, tp := range sig.TypeParams {
		if tp != nil && !actorTPNames[tp.Name] {
			combinedTPs = append(combinedTPs, tp)
		}
	}

	tpStr := LowerTypeParams(combinedTPs, env)
	_, params, retGo := LowerSigParams(pe.prog, sig, env)

	fb.writef("func %s%s(%s) %s {\n", goName, tpStr, FormatGoParams(params), retGo)
	var fnSpan cst.Span
	if sig.Decl != nil {
		fnSpan = sig.Decl.Span
	}
	fb.writef("\t_c = _c.enter(%s)\n", formatSpanLiteral(mod.FilePath, fnSpan))
	fb.writeString("\t_ = _c\n\t_ = _ev\n")

	// Find `self` param name.
	selfParamGo := MangleLocal("self", 0)
	var selfType sir.Type
	for i, p := range sig.Params {
		if p != nil && p.IsSelf {
			selfParamGo = MangleLocal(p.Name, i)
			selfType = p.Type
			break
		}
	}

	// Load actor-level TypeReps & interface witnesses from `self` struct fields!
	for _, tp := range actorTD.TypeParams {
		if tp == nil || tp.IsEffectRow {
			continue
		}
		tr := MangleTypeRepParam(tp.Name)
		fb.writef("\t%s := %s.%s\n\t_ = %s\n", tr, selfParamGo, tr, tr)
		boundIdx := 0
		for _, b := range tp.Bounds {
			if IsBuiltinEqOrOrd(b) {
				continue
			}
			w := MangleWitnessParam(tp.Name, boundIdx)
			fb.writef("\t%s := %s.%s\n\t_ = %s\n", w, selfParamGo, w, w)
			boundIdx++
		}
	}

	return pe.emitFnBodyCommon(fb, mod, sig, env, actorTD, actorAST, selfParamGo, selfType)
}

// -----------------------------------------------------------------------------
// Regular Functions, Value Methods & Impl Methods
// -----------------------------------------------------------------------------

func (pe *programEmitter) emitFnDecl(
	fb *fileBuilder,
	mod *sir.Module,
	goName string,
	sig *sir.FnSig,
	env TypeEnv,
	actorTD *sir.TypeDeclInfo,
	actorAST *cst.ActorDecl,
) error {
	tpStr, params, retGo := LowerSigParams(pe.prog, sig, env)
	fb.writef("func %s%s(%s) %s {\n", goName, tpStr, FormatGoParams(params), retGo)

	var fnSpan cst.Span
	if sig.Decl != nil {
		fnSpan = sig.Decl.Span
	}
	fb.writef("\t_c = _c.enter(%s)\n", formatSpanLiteral(mod.FilePath, fnSpan))
	fb.writeString("\t_ = _c\n\t_ = _ev\n")

	selfParamGo := ""
	var selfType sir.Type
	for i, p := range sig.Params {
		if p != nil && p.IsSelf {
			selfParamGo = MangleLocal(p.Name, i)
			selfType = p.Type
			break
		}
	}

	return pe.emitFnBodyCommon(fb, mod, sig, env, actorTD, actorAST, selfParamGo, selfType)
}

func (pe *programEmitter) emitFnBodyCommon(
	fb *fileBuilder,
	mod *sir.Module,
	sig *sir.FnSig,
	env TypeEnv,
	actorTD *sir.TypeDeclInfo,
	actorAST *cst.ActorDecl,
	selfParamGo string,
	selfType sir.Type,
) error {
	retGo := LowerGoType(pe.prog, sig.Return, env)
	isUnit := isDeclaredUnitReturn(sig)
	isExclusive := sig.IsExclusive && actorTD != nil
	hasEnsures := sig.Decl != nil && hasContractKind(sig.Decl.Contracts, cst.ClauseEnsures)
	hasRequires := sig.Decl != nil && hasContractKind(sig.Decl.Contracts, cst.ClauseRequires)
	hasActorInv := isExclusive && actorAST != nil && len(actorAST.Invariants) > 0

	if isExclusive {
		fb.writef("\t%s.mu.Lock()\n\tdefer %s.mu.Unlock()\n", selfParamGo, selfParamGo)
	}

	evExpr := "_ev"
	evRow := sig.Effects
	if isExclusive {
		evExpr = "struct{}{}"
		evRow = sir.EmptyEffectRow()
	}

	fe := newFnEmitter(pe, fb, mod, env, sig.Return, isUnit, evExpr, evRow)
	if actorTD != nil {
		fe.actorDecl = actorTD
		fe.actorAST = actorAST
		fe.fnTypeParams = make([]*sir.TypeParamInfo, 0, len(actorTD.TypeParams)+len(sig.TypeParams))
		seenTP := make(map[string]bool)
		for _, tp := range sig.TypeParams {
			if tp != nil {
				fe.fnTypeParams = append(fe.fnTypeParams, tp)
				seenTP[tp.Name] = true
			}
		}
		for _, tp := range actorTD.TypeParams {
			if tp != nil && !tp.IsEffectRow && !seenTP[tp.Name] {
				fe.fnTypeParams = append(fe.fnTypeParams, tp)
			}
		}
	} else {
		fe.fnTypeParams = sig.TypeParams
	}

	// Bind actor ctor params in outer scope (shadowed by method params if same name).
	if actorTD != nil && len(actorTD.CtorParams) > 0 {
		for _, cp := range actorTD.CtorParams {
			if cp == nil {
				continue
			}
			ctorExpr := selfParamGo + ".ctor." + MangleField(cp.Name)
			fe.bindLocal(cp.Name, ctorExpr, cp.Type, false, false, ctorExpr)
		}
		fe.pushScope()
	}

	// Bind `self` and value parameters; snapshot for `old(...)` if ensures exists.
	if sig.HasSelf && selfParamGo != "" {
		oldSelf := ""
		if hasEnsures {
			oldSelf = "_old_self"
			if sig.SelfMutable {
				fb.writef("\t%s := *%s\n\t_ = %s\n", oldSelf, selfParamGo, oldSelf)
			} else {
				fb.writef("\t%s := %s\n\t_ = %s\n", oldSelf, selfParamGo, oldSelf)
			}
		}
		fe.selfBinding = &localBinding{
			goExpr:  selfParamGo,
			typ:     selfType,
			mutable: sig.SelfMutable,
			isPtr:   sig.SelfMutable,
			oldExpr: oldSelf,
		}
	}

	for i, p := range sig.Params {
		if p == nil || p.IsSelf {
			continue
		}
		pGo := MangleLocal(p.Name, i)
		oldGo := ""
		if hasEnsures {
			oldGo = fmt.Sprintf("_old_p_%d", i)
			if p.Mutable {
				fb.writef("\t%s := *%s\n\t_ = %s\n", oldGo, pGo, oldGo)
			} else {
				fb.writef("\t%s := %s\n\t_ = %s\n", oldGo, pGo, oldGo)
			}
		}
		fe.bindLocal(p.Name, pGo, p.Type, p.Mutable, p.Mutable, oldGo)
	}

	// Check `requires` BEFORE locking state / copying working state (and before body).
	if hasRequires {
		if err := fe.emitRequires(sig.Decl.Contracts); err != nil {
			return err
		}
		fe.flushTo(fb, "\t")
	}

	// For `@exclusive`, create CoW working copy `_working := self.state` and `_oldState`.
	if isExclusive {
		fb.writef("\t_working := %s.state\n\t_ = _working\n", selfParamGo)
		fe.actorWorkingVar = "_working"
		fe.inActorExclusive = true
		if hasEnsures {
			fb.writeString("\t_oldState := _working\n\t_ = _oldState\n")
			fe.actorOldStateVar = "_oldState"
		}
	}

	needWrapClosure := isExclusive || hasEnsures
	if needWrapClosure {
		fb.writef("\t_result := func() %s {\n", retGo)
		endedWithRet, err := fe.emitFunctionBodyBlock(sig.Decl.Body)
		if err != nil {
			return err
		}
		fe.flushTo(fb, "\t\t")
		if !endedWithRet {
			fb.writeString("\t\tpanic(\"unreachable\")\n")
		}
		fb.writeString("\t}()\n")

		// For `@exclusive`, verify actor invariants in actor's defining module BEFORE ensures & commit.
		if hasActorInv {
			actorMod := pe.prog.CanonicalModule(actorTD.Module)
			if actorMod == nil {
				actorMod = mod
			}
			if err := fe.emitActorInvariants(actorMod, actorTD, actorAST.Invariants, selfParamGo, "_working"); err != nil {
				return err
			}
			fe.flushTo(fb, "\t")
		}

		// Verify method `ensures`.
		if hasEnsures {
			if err := fe.emitEnsures(sig.Decl.Contracts, "_result", sig.Return); err != nil {
				return err
			}
			fe.flushTo(fb, "\t")
		}

		// Atomic CoW commit for `@exclusive` (only reached if body, invariants, AND ensures all passed!).
		if isExclusive {
			fb.writef("\t%s.state = _working\n", selfParamGo)
		}

		fb.writeString("\treturn _result\n}\n\n")
		return nil
	}

	// Fast path: no `@exclusive` and no `ensures` — emit body directly with zero closure overhead.
	endedWithRet, err := fe.emitFunctionBodyBlock(sig.Decl.Body)
	if err != nil {
		return err
	}
	fe.flushTo(fb, "\t")
	if !endedWithRet {
		fb.writeString("\tpanic(\"unreachable\")\n")
	}
	fb.writeString("}\n\n")
	return nil
}

// -----------------------------------------------------------------------------
// Impl Declarations (Pure Interface Dictionaries & Effect Handler Adapters)
// -----------------------------------------------------------------------------

func (pe *programEmitter) emitImplDecl(fb *fileBuilder, mod *sir.Module, rec *sir.ImplRecord) error {
	implIdx, ok := pe.implIdxByRec[rec]
	if !ok {
		return fmt.Errorf("codegen: impl record %s for %s not indexed in prog.Impls", rec.Target.String(), rec.ForType.String())
	}
	targetTD := LookupTypeDecl(pe.prog, rec.Target.Module, rec.Target.Name)
	if targetTD == nil {
		return fmt.Errorf("codegen: impl target %s.%s not found", rec.Target.Module, rec.Target.Name)
	}

	if targetTD.Kind == sir.SymInterface {
		return pe.emitInterfaceImpl(fb, mod, rec, implIdx, targetTD)
	}
	if targetTD.Kind == sir.SymEffect {
		return pe.emitEffectImpl(fb, mod, rec, implIdx, targetTD)
	}
	return nil
}

func (pe *programEmitter) emitInterfaceImpl(
	fb *fileBuilder,
	mod *sir.Module,
	rec *sir.ImplRecord,
	implIdx int,
	ifaceTD *sir.TypeDeclInfo,
) error {
	forTD := LookupTypeDecl(pe.prog, rec.ForType.Module, rec.ForType.Name)
	var actorTD *sir.TypeDeclInfo
	var actorAST *cst.ActorDecl
	if forTD != nil && forTD.Kind == sir.SymActor {
		actorTD = forTD
		actorAST = pe.actorDeclAST[declKey(forTD.Module, forTD.Name)]
	}

	// Emit each concrete method `shrQI_<implIdx>_<m>`.
	methodByName := make(map[string]*sir.FnSig, len(rec.Methods))
	for _, m := range rec.Methods {
		if m == nil || m.Decl == nil || m.Decl.Body == nil {
			continue
		}
		methodByName[m.Name] = m
		goName := MangleImplFnIdx(implIdx, m.Name)
		if err := pe.emitFnDecl(fb, mod, goName, m, TypeEnv{}, actorTD, actorAST); err != nil {
			return err
		}
	}

	// Emit package-level dictionary witness `shrDI_<implIdx>`.
	dictType := LowerGoType(pe.prog, rec.Target, TypeEnv{})
	forGo := LowerGoType(pe.prog, rec.ForType, TypeEnv{})

	fb.writef("var %s = %s{\n", MangleImplDictIdx(implIdx), dictType)
	for _, ifaceM := range ifaceTD.Methods {
		if ifaceM == nil {
			continue
		}
		implM := methodByName[ifaceM.Name]
		if implM == nil {
			continue
		}
		fnName := MangleImplFnIdx(implIdx, ifaceM.Name)

		// Build wrapper closure unboxing `_self any` to `forGo`.
		var wParams []string
		var callArgs []string
		wParams = append(wParams, "_c shrCtx", "_ev struct{}", "_self any")
		callArgs = append(callArgs, "_c", "_ev")
		if ifaceM.SelfMutable {
			callArgs = append(callArgs, "&_s")
		} else {
			callArgs = append(callArgs, "_self.("+forGo+")")
		}

		// Instantiate interface method params with rec.Target.Args.
		ifaceEnv := instantiateDeclEnv(ifaceTD, rec.Target.Args, TypeEnv{})
		pIdx := 0
		for _, p := range ifaceM.Params {
			if p == nil || p.IsSelf {
				continue
			}
			pName := fmt.Sprintf("_p%d", pIdx)
			pt := LowerGoType(pe.prog, p.Type, ifaceEnv)
			if p.Mutable {
				pt = "*" + pt
			}
			wParams = append(wParams, pName+" "+pt)
			callArgs = append(callArgs, pName)
			pIdx++
		}
		retGo := LowerGoType(pe.prog, ifaceM.Return, ifaceEnv)
		if ifaceM.SelfMutable {
			fb.writef("\t%s: func(%s) (%s, any) {\n\t\t_s := _self.(%s)\n\t\t_r := %s(%s)\n\t\treturn _r, _s\n\t},\n",
				MangleOp(ifaceM.Name), strings.Join(wParams, ", "), retGo, forGo, fnName, strings.Join(callArgs, ", "))
		} else {
			fb.writef("\t%s: func(%s) %s {\n\t\treturn %s(%s)\n\t},\n",
				MangleOp(ifaceM.Name), strings.Join(wParams, ", "), retGo, fnName, strings.Join(callArgs, ", "))
		}
	}
	fb.writeString("}\n\n")
	return nil
}

func buildImplRowRename(opSig, implSig *sir.FnSig) map[string]string {
	if opSig == nil || implSig == nil {
		return nil
	}
	var opRows, implRows []string
	for _, tp := range opSig.TypeParams {
		if tp != nil && tp.IsEffectRow {
			opRows = append(opRows, tp.Name)
		}
	}
	for _, tp := range implSig.TypeParams {
		if tp != nil && tp.IsEffectRow {
			implRows = append(implRows, tp.Name)
		}
	}
	if len(opRows) == 0 || len(opRows) != len(implRows) {
		return nil
	}
	var rename map[string]string
	for i := range implRows {
		if implRows[i] != opRows[i] {
			if rename == nil {
				rename = make(map[string]string)
			}
			rename[implRows[i]] = opRows[i]
		}
	}
	return rename
}

func (pe *programEmitter) emitEffectImpl(
	fb *fileBuilder,
	mod *sir.Module,
	rec *sir.ImplRecord,
	implIdx int,
	effTD *sir.TypeDeclInfo,
) error {
	forTD := LookupTypeDecl(pe.prog, rec.ForType.Module, rec.ForType.Name)
	var actorTD *sir.TypeDeclInfo
	var actorAST *cst.ActorDecl
	if forTD != nil && forTD.Kind == sir.SymActor {
		actorTD = forTD
		actorAST = pe.actorDeclAST[declKey(forTD.Module, forTD.Name)]
	}

	opByName := make(map[string]*sir.FnSig, len(effTD.Ops))
	for _, op := range effTD.Ops {
		if op != nil {
			opByName[op.Name] = op
		}
	}

	implByName := make(map[string]*sir.FnSig, len(rec.Methods))
	renameByName := make(map[string]map[string]string, len(rec.Methods))
	for _, m := range rec.Methods {
		if m == nil || m.Decl == nil || m.Decl.Body == nil {
			continue
		}
		implByName[m.Name] = m
		opSig := opByName[m.Name]
		rowRename := buildImplRowRename(opSig, m)
		renameByName[m.Name] = rowRename
		goName := MangleImplFnIdx(implIdx, m.Name)
		if err := pe.emitFnDecl(fb, mod, goName, m, TypeEnv{RowRename: rowRename}, actorTD, actorAST); err != nil {
			return err
		}
	}

	// Emit handler adapter struct `shrHI_<implIdx>`.
	handlerType := MangleHandlerIdx(implIdx)
	forGo := LowerGoType(pe.prog, rec.ForType, TypeEnv{})
	bgGo := LowerEvType(rec.BackgroundEffects, TypeEnv{})
	fb.writef("type %s struct {\n\tself %s\n\tbg %s\n}\n\n", handlerType, forGo, bgGo)

	// Emit interface dispatch methods `func (_h shrHI_<implIdx>) shrO_<op>(...)`
	// (NEVER increments _c.depth; forwards _h.bg + _ev_R0.. to shrQI_<implIdx>_<op>[any, ...]).
	for _, opSig := range effTD.Ops {
		if opSig == nil {
			continue
		}
		implSig := implByName[opSig.Name]
		if implSig == nil {
			continue
		}
		if err := pe.emitEffectHandlerMethod(fb, rec, implIdx, handlerType, effTD, opSig, implSig, renameByName[opSig.Name]); err != nil {
			return err
		}
	}
	return nil
}

func (pe *programEmitter) emitEffectHandlerMethod(
	fb *fileBuilder,
	rec *sir.ImplRecord,
	implIdx int,
	handlerType string,
	effTD *sir.TypeDeclInfo,
	opSig *sir.FnSig,
	implSig *sir.FnSig,
	rowRename map[string]string,
) error {
	methodName, opParams, retGo := LowerEffectOpMethodSig(pe.prog, opSig, TypeEnv{})
	fb.writef("func (_h %s) %s(%s) %s {\n", handlerType, methodName, FormatGoParams(opParams), retGo)

	// Build TypeEnv for calling `shrQI_<implIdx>_<op>[any, ...]`.
	boxedRows := make(map[string]bool)
	var rowTypeArgs []string
	for _, tp := range implSig.TypeParams {
		if tp != nil && tp.IsEffectRow {
			boxedRows[tp.Name] = true
			if renamed, ok := rowRename[tp.Name]; ok && renamed != "" {
				boxedRows[renamed] = true
			}
			rowTypeArgs = append(rowTypeArgs, "any")
		}
	}
	callEnv := TypeEnv{
		RowRename: rowRename,
		BoxedRows: boxedRows,
	}

	// Pack `_implEv` from `_h.bg` and `_ev_<R_j>` without ever dropping op-level rows!
	implEvStmts, implEvExpr, err := pe.packEffectImplEv(rec.BackgroundEffects, implSig.Effects, callEnv)
	if err != nil {
		return err
	}
	for _, st := range implEvStmts {
		fb.writeString("\t" + strings.ReplaceAll(st, "\n", "\n\t") + "\n")
	}

	// Collect non-self value params from opParams (skipping `_c` and `_ev_<R_j>`).
	opRowCount := 0
	for _, tp := range opSig.TypeParams {
		if tp != nil && tp.IsEffectRow {
			opRowCount++
		}
	}
	valOpParams := opParams[1+opRowCount:]

	// Adapt any param whose Go type differs between opSig and implSig (typically zero-op).
	opEnv := TypeEnv{}.WithBoxedEffectOpRows(opSig)
	opNonSelf := nonSelfParams(opSig.Params)
	implNonSelf := nonSelfParams(implSig.Params)

	callArgs := make([]string, 0, 3+len(valOpParams))
	callArgs = append(callArgs, "_c", implEvExpr, "_h.self")
	for i, vp := range valOpParams {
		argExpr := vp.Name
		if i < len(opNonSelf) && i < len(implNonSelf) {
			aStmts, aExpr, aErr := pe.adapterGen.AdaptExpr(argExpr, opNonSelf[i].Type, opEnv, implNonSelf[i].Type, callEnv)
			if aErr != nil {
				return aErr
			}
			for _, st := range aStmts {
				fb.writeString("\t" + strings.ReplaceAll(st, "\n", "\n\t") + "\n")
			}
			argExpr = aExpr
		}
		callArgs = append(callArgs, argExpr)
	}

	fnCall := MangleImplFnIdx(implIdx, opSig.Name)
	if len(rowTypeArgs) > 0 {
		fnCall += "[" + strings.Join(rowTypeArgs, ", ") + "]"
	}
	fnCall += "(" + strings.Join(callArgs, ", ") + ")"

	// Handle Form-B concrete self-return wrapping (`SelfReturnImpls[implSig] != nil`).
	if subImpl := pe.prog.SelfReturnImpls[implSig]; subImpl != nil {
		subIdx, ok := pe.implIdxByRec[subImpl]
		if !ok {
			return fmt.Errorf("codegen: self-return impl %s not indexed", subImpl.ForType.String())
		}
		subHandlerType := MangleHandlerIdx(subIdx)
		subBgStmts, subBgExpr, bgErr := pe.adapterGen.RepackEv("_h.bg", rec.BackgroundEffects, TypeEnv{}, subImpl.BackgroundEffects, TypeEnv{})
		if bgErr != nil {
			return bgErr
		}
		for _, st := range subBgStmts {
			fb.writeString("\t" + strings.ReplaceAll(st, "\n", "\n\t") + "\n")
		}
		fb.writef("\t_rawRet := %s\n", fnCall)
		effGo := MangleEffect(effTD.Module, effTD.Name)

		opRet := sir.Prune(opSig.Return)
		if _, errT, isRes := sir.IsResultType(opRet); isRes {
			errGo := LowerGoType(pe.prog, errT, opEnv)
			fb.writeString("\tif _rawRet.isOk {\n")
			fb.writef("\t\treturn shrOk[%s, %s](%s{self: _rawRet.okVal(), bg: %s})\n", effGo, errGo, subHandlerType, subBgExpr)
			fb.writeString("\t}\n")
			fb.writef("\treturn shrErr[%s, %s](_rawRet.errVal())\n", effGo, errGo)
		} else if _, isOpt := sir.IsOptionType(opRet); isOpt {
			fb.writeString("\tif _rawRet.val != nil {\n")
			fb.writef("\t\treturn shrSome[%s](%s{self: *_rawRet.val, bg: %s})\n", effGo, subHandlerType, subBgExpr)
			fb.writeString("\t}\n")
			fb.writef("\treturn shrNone[%s]()\n", effGo)
		} else {
			fb.writef("\treturn %s{self: _rawRet, bg: %s}\n", subHandlerType, subBgExpr)
		}
		fb.writeString("}\n\n")
		return nil
	}

	// Normal return (adapt if Go representation differs, e.g. returning widened closure).
	fb.writef("\t_rawRet := %s\n", fnCall)
	rStmts, rExpr, rErr := pe.adapterGen.AdaptExpr("_rawRet", implSig.Return, callEnv, opSig.Return, opEnv)
	if rErr != nil {
		return rErr
	}
	for _, st := range rStmts {
		fb.writeString("\t" + strings.ReplaceAll(st, "\n", "\n\t") + "\n")
	}
	fb.writef("\treturn %s\n}\n\n", rExpr)
	return nil
}

// packEffectImplEv constructs `_implEv` of type `LowerEvType(implRow, callEnv)`
// from `_h.bg` (of type `LowerEvType(bgRow, {})`) and erased `_ev_<R>` params.
func (pe *programEmitter) packEffectImplEv(bgRow, implRow *sir.EffectRow, callEnv TypeEnv) ([]string, string, error) {
	slots := runtimeEvSlots(implRow, callEnv)
	if len(slots) == 0 {
		return nil, "struct{}{}", nil
	}

	var stmts []string
	vals := make([]string, len(slots))
	for i, slot := range slots {
		switch slot.orig.Kind {
		case sir.AtomNamed:
			s, expr, err := pe.adapterGen.RepackEv("_h.bg", bgRow, TypeEnv{}, sir.NewEffectRow(slot.orig), TypeEnv{})
			if err != nil {
				return nil, "", err
			}
			stmts = append(stmts, s...)
			vals[i] = expr
		case sir.AtomRowVar:
			vals[i] = MangleOpRowParam(slot.effective.Name)
		default:
			vals[i] = "struct{}{}"
		}
	}

	if len(slots) == 1 {
		return stmts, vals[0], nil
	}

	evGo := LowerEvType(implRow, callEnv)
	var fields []string
	for i, slot := range slots {
		fields = append(fields, EvFieldName(slot.orig, callEnv)+": "+vals[i])
	}
	return stmts, evGo + "{" + strings.Join(fields, ", ") + "}", nil
}

func nonSelfParams(params []*sir.ParamInfo) []*sir.ParamInfo {
	var out []*sir.ParamInfo
	for _, p := range params {
		if p != nil && !p.IsSelf {
			out = append(out, p)
		}
	}
	return out
}

func isDeclaredUnitReturn(sig *sir.FnSig) bool {
	if sig == nil || sig.Return == nil {
		return true
	}
	pt, ok := sir.Prune(sig.Return).(*sir.PrimType)
	return ok && pt.Kind == sir.PrimUnit
}

func hasContractKind(contracts []*cst.ContractClause, kind cst.ContractKind) bool {
	for _, c := range contracts {
		if c != nil && c.Kind == kind {
			return true
		}
	}
	return false
}
