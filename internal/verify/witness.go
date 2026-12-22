package verify

import (
	"context"
	"fmt"
	"strings"
	"unicode/utf8"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/interp"
	"github.com/sheerlang/sheer/internal/sir"
	"github.com/sheerlang/sheer/internal/stdembed"
	"github.com/sheerlang/sheer/internal/vir"
)

// decodeWitnessBindings decodes SMT model S-expressions into ordered WitnessBindings.
func decodeWitnessBindings(syms []vir.WitnessSym, vals map[string]*SExpr, prog *sir.Program) []WitnessBinding {
	if len(syms) == 0 {
		return nil
	}
	out := make([]WitnessBinding, 0, len(syms))
	for _, ws := range syms {
		rawExpr := vals[ws.SMTSym]
		wb := WitnessBinding{
			Name:   ws.SheerVar,
			SMTSym: ws.SMTSym,
		}
		if rawExpr == nil {
			wb.Display = "<unavailable>"
			out = append(out, wb)
			continue
		}
		wb.RawSMT = rawExpr.String()
		if val, ok := DecodeSMTValue(rawExpr, ws.Type, prog); ok && val != nil {
			wb.Value = val
			wb.Display = val.String()
		} else if disp, ok := FormatSMTValueDisplay(rawExpr, ws.Type, prog); ok {
			wb.Display = disp
		} else {
			wb.Display = wb.RawSMT
		}
		out = append(out, wb)
	}
	return out
}

// decodeActorHandleFromSMT decodes an SMT actor datatype expression `(mk_actor_<id> ctorArg0 ...)`
// into a concrete *interp.ActorHandle by validating constructor arguments and instantiating via rt.
func decodeActorHandleFromSMT(
	ctx context.Context,
	rawExpr *SExpr,
	nt *sir.NamedType,
	prog *sir.Program,
	rt *interp.Runtime,
	depth int,
) (*interp.ActorHandle, bool) {
	if rawExpr == nil || nt == nil || prog == nil || rt == nil || depth > 32 {
		return nil, false
	}
	td := prog.LookupType(nt.Module, nt.Name)
	if td == nil || td.Kind != sir.SymActor {
		return nil, false
	}
	ctor, args, ok := splitCtorApp(rawExpr)
	if !ok || isBottomCtor(ctor) || len(args) != len(td.CtorParams) {
		return nil, false
	}
	ctorVals := make([]interp.Value, len(td.CtorParams))
	for i, cp := range td.CtorParams {
		ct := substTypeParams(cp.Type, td.TypeParams, nt.Args)
		v, decOk := decodeValueWithActors(ctx, args[i], ct, prog, rt, depth+1)
		if !decOk || v == nil {
			return nil, false
		}
		if !validateValueTypeInv(ctx, prog, rt, v, ct, depth+1) {
			return nil, false
		}
		ctorVals[i] = v
	}
	okReq, trap := rt.CheckActorCtorRequires(ctx, td.Module, td.Name, nt.Args, ctorVals)
	if trap != nil || !okReq {
		return nil, false
	}
	ah, instTrap := rt.InstantiateActor(ctx, td.Module, td.Name, nt.Args, ctorVals)
	if instTrap != nil || ah == nil {
		return nil, false
	}
	return ah, true
}

func decodeValueWithActors(
	ctx context.Context,
	expr *SExpr,
	typ sir.Type,
	prog *sir.Program,
	rt *interp.Runtime,
	depth int,
) (interp.Value, bool) {
	if expr == nil || typ == nil || depth > 32 {
		return nil, false
	}
	t := sir.Prune(typ)
	if nt, ok := t.(*sir.NamedType); ok && prog != nil {
		if td := prog.LookupType(nt.Module, nt.Name); td != nil && td.Kind == sir.SymActor {
			ah, aok := decodeActorHandleFromSMT(ctx, expr, nt, prog, rt, depth+1)
			if !aok {
				return nil, false
			}
			return ah, true
		}
	}
	return DecodeSMTValue(expr, t, prog)
}

// validateValueTypeInv recursively checks that val satisfies every Sheer TypeInv
// required by typ in rt:
//   - SetVal elements are pairwise distinct under interp.EqualValues and satisfy element TypeInv
//   - MapVal keys are pairwise distinct under interp.EqualValues and keys/values satisfy TypeInv
//   - ListVal elements satisfy element TypeInv
//   - WrappedVal inner satisfies InnerType's TypeInv AND `Type.from(inner)` returns `Ok`
//   - StructVal fields, EnumVal payloads, Option/Result payloads recursively satisfy TypeInv
//   - ActorHandle ctor params satisfy TypeInv and actor constructor requires
func validateValueTypeInv(
	ctx context.Context,
	prog *sir.Program,
	rt *interp.Runtime,
	val interp.Value,
	typ sir.Type,
	depth int,
) bool {
	if val == nil || typ == nil || depth > 64 {
		return false
	}
	t := sir.Prune(typ)
	if t == nil {
		return false
	}

	switch v := t.(type) {
	case *sir.PrimType:
		switch v.Kind {
		case sir.PrimUnit:
			_, ok := val.(interp.UnitVal)
			return ok
		case sir.PrimBool:
			_, ok := val.(interp.BoolVal)
			return ok
		case sir.PrimInt32:
			_, ok := val.(interp.Int32Val)
			return ok
		case sir.PrimInt64:
			_, ok := val.(interp.Int64Val)
			return ok
		case sir.PrimFloat64:
			_, ok := val.(interp.Float64Val)
			return ok
		case sir.PrimString:
			sv, ok := val.(interp.StringVal)
			return ok && utf8.ValidString(string(sv))
		case sir.PrimBytes:
			_, ok := val.(*interp.BytesVal)
			return ok
		default:
			return false
		}

	case *sir.NamedType:
		if v.Module == "" {
			switch v.Name {
			case "Unit":
				_, ok := val.(interp.UnitVal)
				return ok
			case "Bool":
				_, ok := val.(interp.BoolVal)
				return ok
			case "Int32":
				_, ok := val.(interp.Int32Val)
				return ok
			case "Int64":
				_, ok := val.(interp.Int64Val)
				return ok
			case "Float64":
				_, ok := val.(interp.Float64Val)
				return ok
			case "String":
				sv, ok := val.(interp.StringVal)
				return ok && utf8.ValidString(string(sv))
			case "Bytes":
				_, ok := val.(*interp.BytesVal)
				return ok
			case "List":
				lv, ok := val.(*interp.ListVal)
				if !ok || lv == nil || len(v.Args) != 1 {
					return false
				}
				for _, elem := range lv.Elems {
					if !validateValueTypeInv(ctx, prog, rt, elem, v.Args[0], depth+1) {
						return false
					}
				}
				return true
			case "Set":
				sv, ok := val.(*interp.SetVal)
				if !ok || sv == nil || len(v.Args) != 1 {
					return false
				}
				// Enforce strict Set uniqueness + recursive element TypeInv!
				for i := 0; i < len(sv.Elems); i++ {
					if !validateValueTypeInv(ctx, prog, rt, sv.Elems[i], v.Args[0], depth+1) {
						return false
					}
					for j := i + 1; j < len(sv.Elems); j++ {
						if interp.EqualValues(sv.Elems[i], sv.Elems[j]) {
							return false
						}
					}
				}
				return true
			case "Map":
				mv, ok := val.(*interp.MapVal)
				if !ok || mv == nil || len(v.Args) != 2 {
					return false
				}
				// Enforce strict Map key uniqueness + recursive key & value TypeInv!
				for i := 0; i < len(mv.Entries); i++ {
					if !validateValueTypeInv(ctx, prog, rt, mv.Entries[i].Key, v.Args[0], depth+1) {
						return false
					}
					if !validateValueTypeInv(ctx, prog, rt, mv.Entries[i].Val, v.Args[1], depth+1) {
						return false
					}
					for j := i + 1; j < len(mv.Entries); j++ {
						if interp.EqualValues(mv.Entries[i].Key, mv.Entries[j].Key) {
							return false
						}
					}
				}
				return true
			case "Option":
				ev, ok := val.(*interp.EnumVal)
				if !ok || ev == nil || ev.EnumName != "Option" || len(v.Args) != 1 {
					return false
				}
				if ev.Variant == "None" {
					return len(ev.Payload) == 0
				}
				if ev.Variant == "Some" && len(ev.Payload) == 1 {
					return validateValueTypeInv(ctx, prog, rt, ev.Payload[0], v.Args[0], depth+1)
				}
				return false
			case "Result":
				ev, ok := val.(*interp.EnumVal)
				if !ok || ev == nil || ev.EnumName != "Result" || len(v.Args) != 2 || len(ev.Payload) != 1 {
					return false
				}
				if ev.Variant == "Ok" {
					return validateValueTypeInv(ctx, prog, rt, ev.Payload[0], v.Args[0], depth+1)
				}
				if ev.Variant == "Err" {
					return validateValueTypeInv(ctx, prog, rt, ev.Payload[0], v.Args[1], depth+1)
				}
				return false
			case "Range":
				_, ok := val.(*interp.RangeVal)
				return ok
			case "MapEntry":
				sv, ok := val.(*interp.StructVal)
				if !ok || sv == nil || sv.Module != "" || sv.Name != "MapEntry" || len(v.Args) != 2 || len(sv.Fields) != 2 {
					return false
				}
				return validateValueTypeInv(ctx, prog, rt, sv.Fields[0].Val, v.Args[0], depth+1) &&
					validateValueTypeInv(ctx, prog, rt, sv.Fields[1].Val, v.Args[1], depth+1)
			default:
				return false
			}
		}

		if prog == nil || rt == nil {
			return false
		}
		td := prog.LookupType(v.Module, v.Name)
		if td == nil {
			return false
		}
		switch td.Kind {
		case sir.SymTypeWrapper:
			wv, ok := val.(*interp.WrappedVal)
			if !ok || wv == nil {
				return false
			}
			innerType := substTypeParams(td.InnerType, td.TypeParams, v.Args)
			if !validateValueTypeInv(ctx, prog, rt, wv.Inner, innerType, depth+1) {
				return false
			}
			res, trap := rt.EvalTypeFrom(ctx, td.Module, td.Name, v.Args, wv.Inner)
			if trap != nil {
				return false
			}
			return isResultOk(res)

		case sir.SymStruct:
			sv, ok := val.(*interp.StructVal)
			if !ok || sv == nil || len(sv.Fields) != len(td.Fields) {
				return false
			}
			for i, f := range td.Fields {
				ft := substTypeParams(f.Type, td.TypeParams, v.Args)
				if !validateValueTypeInv(ctx, prog, rt, sv.Fields[i].Val, ft, depth+1) {
					return false
				}
			}
			return true

		case sir.SymEnum:
			ev, ok := val.(*interp.EnumVal)
			if !ok || ev == nil {
				return false
			}
			var matched *sir.VariantInfo
			for _, vr := range td.Variants {
				if vr != nil && vr.Name == ev.Variant {
					matched = vr
					break
				}
			}
			if matched == nil || len(ev.Payload) != len(matched.Payload) {
				return false
			}
			for i, pt := range matched.Payload {
				sub := substTypeParams(pt, td.TypeParams, v.Args)
				if !validateValueTypeInv(ctx, prog, rt, ev.Payload[i], sub, depth+1) {
					return false
				}
			}
			return true

		case sir.SymActor:
			ah, ok := val.(*interp.ActorHandle)
			if !ok || ah == nil || len(ah.CtorParams) != len(td.CtorParams) {
				return false
			}
			ctorArgs := make([]interp.Value, len(td.CtorParams))
			for i, cp := range td.CtorParams {
				ct := substTypeParams(cp.Type, td.TypeParams, v.Args)
				if !validateValueTypeInv(ctx, prog, rt, ah.CtorParams[i].Val, ct, depth+1) {
					return false
				}
				ctorArgs[i] = ah.CtorParams[i].Val
			}
			okReq, trap := rt.CheckActorCtorRequires(ctx, td.Module, td.Name, v.Args, ctorArgs)
			return trap == nil && okReq

		default:
			return false
		}

	default:
		// FnType, TypeParamType, DerivedHandleType cannot be concretely confirmed.
		return false
	}
}

func isResultOk(v interp.Value) bool {
	ev, ok := v.(*interp.EnumVal)
	return ok && ev != nil && ev.EnumName == "Result" && ev.Variant == "Ok"
}

// ConfirmVacuityModel implements M3 Rule #2: verifies that a concrete SMT model
// for a `VC-VACUITY` condition satisfies every recursive `TypeInv` (including
// `Type.from` returning `Ok` and `Set`/`Map` uniqueness) AND every originating
// contract clause when evaluated in `internal/interp`.
// Fails closed (returns false) whenever any witness cannot be concretely decoded
// or any clause evaluates to false or traps.
func ConfirmVacuityModel(
	ctx context.Context,
	prog *sir.Program,
	rt *interp.Runtime,
	vc *vir.VC,
	bindings []WitnessBinding,
) bool {
	if prog == nil || rt == nil || vc == nil {
		return false
	}
	mod := prog.CanonicalModule(vc.Module)
	if mod == nil {
		return false
	}

	// Build a lookup from SMTSym -> (WitnessSym, WitnessBinding).
	bySym := make(map[string]WitnessBinding, len(bindings))
	for _, b := range bindings {
		bySym[b.SMTSym] = b
	}

	// Helper to obtain the concrete interp.Value for a WitnessSym (including ActorHandle decoding).
	resolveBindingVal := func(ws vir.WitnessSym) (interp.Value, bool) {
		b, ok := bySym[ws.SMTSym]
		if !ok {
			return nil, false
		}
		if b.Value != nil {
			return b.Value, true
		}
		if b.RawSMT == "" {
			return nil, false
		}
		rawExpr, err := ParseSExpr(b.RawSMT)
		if err != nil {
			return nil, false
		}
		return decodeValueWithActors(ctx, rawExpr, ws.Type, prog, rt, 0)
	}

	// 1. Type wrapper vacuity: `type Name(Inner) where P(value)`
	if td, exists := mod.Types[vc.DeclName]; exists && td != nil && td.Kind == sir.SymTypeWrapper {
		if hasNonRowTypeParams(td.TypeParams) {
			return false
		}
		for _, ws := range vc.WitnessSyms {
			if ws.Role == "value" {
				val, ok := resolveBindingVal(ws)
				if !ok || val == nil {
					return false
				}
				if !validateValueTypeInv(ctx, prog, rt, val, td.InnerType, 0) {
					return false
				}
				res, trap := rt.EvalTypeFrom(ctx, mod.Path, td.Name, nil, val)
				return trap == nil && isResultOk(res)
			}
		}
		return false
	}

	// 2. Actor init vacuity: `actor Name(...)` (`DeclName == Name + ".init"`)
	if strings.HasSuffix(vc.DeclName, ".init") {
		actorName := strings.TrimSuffix(vc.DeclName, ".init")
		if td, exists := mod.Types[actorName]; exists && td != nil && td.Kind == sir.SymActor {
			if hasNonRowTypeParams(td.TypeParams) {
				return false
			}
			ctorArgs := make([]interp.Value, len(td.CtorParams))
			seen := make([]bool, len(td.CtorParams))
			for _, ws := range vc.WitnessSyms {
				if ws.Role != "ctor_param" || ws.ParamIndex < 0 || ws.ParamIndex >= len(td.CtorParams) {
					continue
				}
				val, ok := resolveBindingVal(ws)
				if !ok || val == nil {
					return false
				}
				if !validateValueTypeInv(ctx, prog, rt, val, td.CtorParams[ws.ParamIndex].Type, 0) {
					return false
				}
				ctorArgs[ws.ParamIndex] = val
				seen[ws.ParamIndex] = true
			}
			for _, ok := range seen {
				if !ok {
					return false
				}
			}
			okReq, trap := rt.CheckActorCtorRequires(ctx, mod.Path, actorName, nil, ctorArgs)
			if trap != nil || !okReq {
				return false
			}
			ah, instTrap := rt.InstantiateActor(ctx, mod.Path, actorName, nil, ctorArgs)
			return instTrap == nil && ah != nil
		}
	}

	// 3. Callable vacuity (`fn`, value method, actor method, effect op, interface op, impl method).
	sig, actorTD, actorAD, ok := lookupCallableDecl(mod, vc.DeclName)
	if !ok || sig == nil || sig.Decl == nil {
		return false
	}
	if hasNonRowTypeParams(sig.TypeParams) {
		return false
	}
	if actorTD != nil && hasNonRowTypeParams(actorTD.TypeParams) {
		return false
	}

	isEnsuresVacuity := vc.Clause != nil && vc.Clause.Kind == cst.ClauseEnsures
	// If ensures vacuity involves `mut` parameters, fail closed to CappedRetryScript because
	// post-call mut witness values are not bound separately in WitnessSyms.
	if isEnsuresVacuity {
		for _, p := range sig.Params {
			if p != nil && p.Mutable && !p.IsSelf {
				return false
			}
		}
	}

	var preBindings []interp.EnvSlot
	var postBindings []interp.EnvSlot
	var selfVal interp.Value
	var actorCtorArgs []interp.Value
	var actorCtorSeen []bool
	var actorState []interp.NamedField
	if actorTD != nil {
		actorCtorArgs = make([]interp.Value, len(actorTD.CtorParams))
		actorCtorSeen = make([]bool, len(actorTD.CtorParams))
	}

	for _, ws := range vc.WitnessSyms {
		// Actor self handle is reconstructed from ctor_param + actor_state below.
		if ws.Role == "self" && actorTD != nil {
			continue
		}
		val, ok := resolveBindingVal(ws)
		if !ok || val == nil {
			return false
		}
		if !validateValueTypeInv(ctx, prog, rt, val, ws.Type, 0) {
			return false
		}
		switch ws.Role {
		case "param":
			slot := interp.EnvSlot{Name: ws.SheerVar, Val: val}
			preBindings = append(preBindings, slot)
			postBindings = append(postBindings, slot)
		case "self":
			selfVal = val
		case "result":
			postBindings = append(postBindings, interp.EnvSlot{Name: "result", Val: val})
		case "ctor_param":
			if actorTD != nil && ws.ParamIndex >= 0 && ws.ParamIndex < len(actorTD.CtorParams) {
				actorCtorArgs[ws.ParamIndex] = val
				actorCtorSeen[ws.ParamIndex] = true
			}
			slot := interp.EnvSlot{Name: ws.SheerVar, Val: val}
			preBindings = append(preBindings, slot)
			postBindings = append(postBindings, slot)
		case "actor_state":
			actorState = append(actorState, interp.NamedField{Name: ws.SheerVar, Val: val})
		}
	}

	// Reconstruct ActorHandle and verify ctor requires + actor invariants if actor method.
	if actorTD != nil && actorAD != nil {
		for _, s := range actorCtorSeen {
			if !s {
				return false
			}
		}
		okReq, trap := rt.CheckActorCtorRequires(ctx, mod.Path, actorTD.Name, nil, actorCtorArgs)
		if trap != nil || !okReq {
			return false
		}
		ah, instTrap := rt.InstantiateActor(ctx, mod.Path, actorTD.Name, nil, actorCtorArgs)
		if instTrap != nil || ah == nil {
			return false
		}
		if sig.IsExclusive {
			if len(actorState) != len(actorTD.States) {
				return false
			}
			ah = rt.CloneActorAtState(ah, actorState)
			for _, inv := range actorAD.Invariants {
				if inv == nil {
					continue
				}
				passed, invTrap := rt.EvalContractClause(ctx, mod.Path, inv, preBindings, preBindings, ah, ah, actorState, actorState)
				if invTrap != nil || !passed {
					return false
				}
			}
		}
		selfVal = ah
	}

	// Evaluate all `requires` clauses on preBindings.
	for _, c := range sig.Decl.Contracts {
		if c == nil || c.Kind != cst.ClauseRequires {
			continue
		}
		passed, trap := rt.EvalContractClause(ctx, mod.Path, c, preBindings, preBindings, selfVal, selfVal, actorState, actorState)
		if trap != nil || !passed {
			return false
		}
	}

	// If `ensures` vacuity (effect/interface op), also evaluate all `ensures` clauses on postBindings.
	if isEnsuresVacuity {
		for _, c := range sig.Decl.Contracts {
			if c == nil || c.Kind != cst.ClauseEnsures {
				continue
			}
			passed, trap := rt.EvalContractClause(ctx, mod.Path, c, postBindings, preBindings, selfVal, selfVal, actorState, actorState)
			if trap != nil || !passed {
				return false
			}
		}
	}

	return true
}

func hasNonRowTypeParams(tps []*sir.TypeParamInfo) bool {
	for _, tp := range tps {
		if tp != nil && !tp.IsEffectRow {
			return true
		}
	}
	return false
}

func lookupCallableDecl(mod *sir.Module, declName string) (*sir.FnSig, *sir.TypeDeclInfo, *cst.ActorDecl, bool) {
	if mod == nil {
		return nil, nil, nil, false
	}
	// 1. Top-level function.
	if sig, ok := mod.Fns[declName]; ok && sig != nil {
		return sig, nil, nil, true
	}
	// 2. Impl method: `impl(Target for ForType).method`
	if strings.HasPrefix(declName, "impl(") {
		if closeIdx := strings.Index(declName, ")."); closeIdx > 5 {
			inner := declName[5:closeIdx]
			methodName := declName[closeIdx+2:]
			if parts := strings.SplitN(inner, " for ", 2); len(parts) == 2 {
				targetName, forName := parts[0], parts[1]
				for _, implRec := range mod.Impls {
					if implRec == nil || implRec.Target == nil || implRec.ForType == nil {
						continue
					}
					if implRec.Target.Name == targetName && implRec.ForType.Name == forName {
						for _, m := range implRec.Methods {
							if m != nil && m.Name == methodName {
								var actorTD *sir.TypeDeclInfo
								var actorAD *cst.ActorDecl
								if td, ok := mod.Types[forName]; ok && td != nil && td.Kind == sir.SymActor {
									actorTD = td
									actorAD = findActorAST(mod, forName)
								}
								return m, actorTD, actorAD, true
							}
						}
					}
				}
			}
		}
	}
	// 3. `TypeName.memberName` (method, actor method, effect op, interface op).
	if dot := strings.IndexByte(declName, '.'); dot > 0 && dot+1 < len(declName) {
		typeName := declName[:dot]
		memberName := declName[dot+1:]
		td, ok := mod.Types[typeName]
		if !ok || td == nil {
			return nil, nil, nil, false
		}
		var actorTD *sir.TypeDeclInfo
		var actorAD *cst.ActorDecl
		if td.Kind == sir.SymActor {
			actorTD = td
			actorAD = findActorAST(mod, typeName)
		}
		for _, m := range td.Methods {
			if m != nil && m.Name == memberName {
				return m, actorTD, actorAD, true
			}
		}
		for _, op := range td.Ops {
			if op != nil && op.Name == memberName {
				return op, nil, nil, true
			}
		}
	}
	return nil, nil, nil, false
}

func findActorAST(mod *sir.Module, actorName string) *cst.ActorDecl {
	if mod == nil || mod.File == nil {
		return nil
	}
	for _, d := range mod.File.Decls {
		if ad, ok := d.(*cst.ActorDecl); ok && ad != nil && ad.Name == actorName {
			return ad
		}
	}
	return nil
}

// -----------------------------------------------------------------------------
// 2-Stage Interpreter Witness Confirmation for `sheer diff` (P0-5)
// -----------------------------------------------------------------------------

// DiffWitnessKind classifies which relational diff VC produced a counterexample.
type DiffWitnessKind uint8

const (
	DiffWitnessFnRequires DiffWitnessKind = iota
	DiffWitnessFnRequiresReverse
	DiffWitnessFnEnsures
	DiffWitnessTypeWhere
	DiffWitnessActorCtorRequires
	DiffWitnessActorInvariant
)

// DiffWitnessContext carries the AST/SIR metadata and SMT witness bindings needed
// by ConfirmDiffWitness for 2-stage interpreter confirmation.
type DiffWitnessContext struct {
	Kind     DiffWitnessKind
	Module   string
	DeclName string
	BaseSig  *sir.FnSig
	HeadSig  *sir.FnSig
	Reverse  bool // For bidirectional `<=>` checks: true means `head => base`, false means `base => head`
	VC       *vir.VC
	Bindings []WitnessBinding
}

// ConfirmDiffWitness executes 2-stage interpreter confirmation on an SMT diff
// counterexample:
//   - Stage 1 (`confirmed`): contract clauses or type/actor constructors confirm
//     the witness satisfies the weaker side and violates the stronger side.
//   - Stage 2 (`confirmed_runtime_regression`): executing `head`'s implementation
//     on the pre-state witness directly observes a return/mut-arg/trap violating
//     `base`'s contract.
//   - Fallback (`unconfirmed`): ALWAYS kept at P0 by caller, never suppressed!
func ConfirmDiffWitness(
	ctx context.Context,
	baseProg, headProg *sir.Program,
	baseRT, headRT *interp.Runtime,
	wctx DiffWitnessContext,
) (status WitnessStatus, baseOutcome string, headOutcome string, detail string) {
	if baseProg == nil || headProg == nil || baseRT == nil || headRT == nil || wctx.VC == nil {
		return WitnessUnconfirmed, "", "", "interpreter runtime unavailable for witness confirmation"
	}

	bySym := make(map[string]WitnessBinding, len(wctx.Bindings))
	for _, b := range wctx.Bindings {
		bySym[b.SMTSym] = b
	}

	decodeForSide := func(ws vir.WitnessSym, prog *sir.Program, rt *interp.Runtime, typ sir.Type) (interp.Value, bool) {
		b, ok := bySym[ws.SMTSym]
		if !ok || b.RawSMT == "" {
			return nil, false
		}
		rawExpr, err := ParseSExpr(b.RawSMT)
		if err != nil {
			return nil, false
		}
		return decodeValueWithActors(ctx, rawExpr, typ, prog, rt, 0)
	}

	switch wctx.Kind {
	case DiffWitnessTypeWhere:
		return confirmTypeWhereWitness(ctx, baseProg, headProg, baseRT, headRT, wctx, decodeForSide)
	case DiffWitnessActorCtorRequires:
		return confirmActorCtorWitness(ctx, baseProg, headProg, baseRT, headRT, wctx, decodeForSide)
	case DiffWitnessActorInvariant:
		return confirmActorInvariantWitness(ctx, baseProg, headProg, baseRT, headRT, wctx, decodeForSide)
	case DiffWitnessFnRequires, DiffWitnessFnRequiresReverse:
		return confirmFnRequiresWitness(ctx, baseProg, headProg, baseRT, headRT, wctx, decodeForSide)
	case DiffWitnessFnEnsures:
		return confirmFnEnsuresWitness(ctx, baseProg, headProg, baseRT, headRT, wctx, decodeForSide)
	default:
		return WitnessUnconfirmed, "", "", ""
	}
}

type sideDecoder func(ws vir.WitnessSym, prog *sir.Program, rt *interp.Runtime, typ sir.Type) (interp.Value, bool)

func confirmTypeWhereWitness(
	ctx context.Context,
	baseProg, headProg *sir.Program,
	baseRT, headRT *interp.Runtime,
	wctx DiffWitnessContext,
	decode sideDecoder,
) (WitnessStatus, string, string, string) {
	baseTD := baseProg.LookupType(wctx.Module, wctx.DeclName)
	headTD := headProg.LookupType(wctx.Module, wctx.DeclName)
	if baseTD == nil || headTD == nil || hasNonRowTypeParams(baseTD.TypeParams) || hasNonRowTypeParams(headTD.TypeParams) {
		return WitnessUnconfirmed, "", "", ""
	}
	var valWS vir.WitnessSym
	found := false
	for _, ws := range wctx.VC.WitnessSyms {
		if ws.Role == "value" {
			valWS = ws
			found = true
			break
		}
	}
	if !found {
		return WitnessUnconfirmed, "", "", ""
	}
	baseVal, ok1 := decode(valWS, baseProg, baseRT, baseTD.InnerType)
	headVal, ok2 := decode(valWS, headProg, headRT, headTD.InnerType)
	if !ok1 || !ok2 {
		return WitnessUnconfirmed, "", "", ""
	}
	baseRes, baseTrap := baseRT.EvalTypeFrom(ctx, wctx.Module, wctx.DeclName, nil, baseVal)
	headRes, headTrap := headRT.EvalTypeFrom(ctx, wctx.Module, wctx.DeclName, nil, headVal)

	baseOk := baseTrap == nil && isResultOk(baseRes) && validateValueTypeInv(ctx, baseProg, baseRT, baseVal, baseTD.InnerType, 0)
	headOk := headTrap == nil && isResultOk(headRes) && validateValueTypeInv(ctx, headProg, headRT, headVal, headTD.InnerType, 0)

	baseOut := formatEvalOutcome(baseRes, baseTrap)
	headOut := formatEvalOutcome(headRes, headTrap)
	if !wctx.Reverse && baseOk && !headOk {
		return WitnessConfirmed, baseOut, headOut, fmt.Sprintf("`%s.from(%s)` accepted in base but rejected in head", wctx.DeclName, baseVal.String())
	}
	if wctx.Reverse && headOk && !baseOk {
		return WitnessConfirmed, baseOut, headOut, fmt.Sprintf("`%s.from(%s)` accepted in head but rejected in base", wctx.DeclName, headVal.String())
	}
	return WitnessUnconfirmed, baseOut, headOut, ""
}

func confirmActorCtorWitness(
	ctx context.Context,
	baseProg, headProg *sir.Program,
	baseRT, headRT *interp.Runtime,
	wctx DiffWitnessContext,
	decode sideDecoder,
) (WitnessStatus, string, string, string) {
	actorName := strings.TrimSuffix(wctx.DeclName, ".ctor")
	baseTD := baseProg.LookupType(wctx.Module, actorName)
	headTD := headProg.LookupType(wctx.Module, actorName)
	if baseTD == nil || headTD == nil || len(baseTD.CtorParams) != len(headTD.CtorParams) {
		return WitnessUnconfirmed, "", "", ""
	}
	if hasNonRowTypeParams(baseTD.TypeParams) || hasNonRowTypeParams(headTD.TypeParams) {
		return WitnessUnconfirmed, "", "", ""
	}
	n := len(baseTD.CtorParams)
	baseArgs := make([]interp.Value, n)
	headArgs := make([]interp.Value, n)
	seen := make([]bool, n)
	for _, ws := range wctx.VC.WitnessSyms {
		if ws.Role != "ctor_param" || ws.ParamIndex < 0 || ws.ParamIndex >= n {
			continue
		}
		bv, ok1 := decode(ws, baseProg, baseRT, baseTD.CtorParams[ws.ParamIndex].Type)
		hv, ok2 := decode(ws, headProg, headRT, headTD.CtorParams[ws.ParamIndex].Type)
		if !ok1 || !ok2 {
			return WitnessUnconfirmed, "", "", ""
		}
		baseArgs[ws.ParamIndex] = bv
		headArgs[ws.ParamIndex] = hv
		seen[ws.ParamIndex] = true
	}
	for _, ok := range seen {
		if !ok {
			return WitnessUnconfirmed, "", "", ""
		}
	}

	baseInvOk := true
	headInvOk := true
	for i := 0; i < n; i++ {
		if !validateValueTypeInv(ctx, baseProg, baseRT, baseArgs[i], baseTD.CtorParams[i].Type, 0) {
			baseInvOk = false
		}
		if !validateValueTypeInv(ctx, headProg, headRT, headArgs[i], headTD.CtorParams[i].Type, 0) {
			headInvOk = false
		}
	}

	baseReqOk, baseReqTrap := baseRT.CheckActorCtorRequires(ctx, wctx.Module, actorName, nil, baseArgs)
	headReqOk, headReqTrap := headRT.CheckActorCtorRequires(ctx, wctx.Module, actorName, nil, headArgs)
	basePass := baseInvOk && baseReqTrap == nil && baseReqOk
	headPass := headInvOk && headReqTrap == nil && headReqOk

	// Also verify constructibility via InstantiateActor when accepted.
	baseOut := formatBoolTrap("accepted", "rejected", basePass, baseReqTrap)
	headOut := formatBoolTrap("accepted", "rejected", headPass, headReqTrap)
	if basePass {
		if _, instTrap := baseRT.InstantiateActor(ctx, wctx.Module, actorName, nil, baseArgs); instTrap != nil {
			baseOut = instTrap.Error()
		}
	}
	if headPass {
		if _, instTrap := headRT.InstantiateActor(ctx, wctx.Module, actorName, nil, headArgs); instTrap != nil {
			headOut = instTrap.Error()
		}
	}

	if !wctx.Reverse && basePass && !headPass {
		return WitnessConfirmed, baseOut, headOut, fmt.Sprintf("actor `%s` constructor accepts witness in base but rejects in head", actorName)
	}
	if wctx.Reverse && headPass && !basePass {
		return WitnessConfirmed, baseOut, headOut, fmt.Sprintf("actor `%s` constructor accepts witness in head but rejects in base", actorName)
	}
	return WitnessUnconfirmed, baseOut, headOut, ""
}

func confirmActorInvariantWitness(
	ctx context.Context,
	baseProg, headProg *sir.Program,
	baseRT, headRT *interp.Runtime,
	wctx DiffWitnessContext,
	decode sideDecoder,
) (WitnessStatus, string, string, string) {
	actorName := strings.TrimSuffix(wctx.DeclName, ".invariant")
	baseMod := baseProg.CanonicalModule(wctx.Module)
	headMod := headProg.CanonicalModule(wctx.Module)
	baseTD := baseProg.LookupType(wctx.Module, actorName)
	headTD := headProg.LookupType(wctx.Module, actorName)
	baseAD := findActorAST(baseMod, actorName)
	headAD := findActorAST(headMod, actorName)
	if baseTD == nil || headTD == nil || baseAD == nil || headAD == nil || len(baseTD.CtorParams) != len(headTD.CtorParams) {
		return WitnessUnconfirmed, "", "", ""
	}
	if hasNonRowTypeParams(baseTD.TypeParams) || hasNonRowTypeParams(headTD.TypeParams) {
		return WitnessUnconfirmed, "", "", ""
	}

	var baseBindings, headBindings []interp.EnvSlot
	var baseState, headState []interp.NamedField
	baseCtorFields := make([]interp.NamedField, len(baseTD.CtorParams))
	headCtorFields := make([]interp.NamedField, len(headTD.CtorParams))
	seenCtor := make([]bool, len(baseTD.CtorParams))

	for _, ws := range wctx.VC.WitnessSyms {
		switch ws.Role {
		case "ctor_param":
			if ws.ParamIndex < 0 || ws.ParamIndex >= len(baseTD.CtorParams) {
				continue
			}
			bv, ok1 := decode(ws, baseProg, baseRT, baseTD.CtorParams[ws.ParamIndex].Type)
			hv, ok2 := decode(ws, headProg, headRT, headTD.CtorParams[ws.ParamIndex].Type)
			if !ok1 || !ok2 {
				return WitnessUnconfirmed, "", "", ""
			}
			baseCtorFields[ws.ParamIndex] = interp.NamedField{Name: baseTD.CtorParams[ws.ParamIndex].Name, Val: bv}
			headCtorFields[ws.ParamIndex] = interp.NamedField{Name: headTD.CtorParams[ws.ParamIndex].Name, Val: hv}
			seenCtor[ws.ParamIndex] = true
			baseBindings = append(baseBindings, interp.EnvSlot{Name: baseTD.CtorParams[ws.ParamIndex].Name, Val: bv})
			headBindings = append(headBindings, interp.EnvSlot{Name: headTD.CtorParams[ws.ParamIndex].Name, Val: hv})
		case "actor_state":
			var bf, hf *sir.FieldInfo
			for _, f := range baseTD.States {
				if f != nil && f.Name == ws.SheerVar {
					bf = f
					break
				}
			}
			for _, f := range headTD.States {
				if f != nil && f.Name == ws.SheerVar {
					hf = f
					break
				}
			}
			if bf != nil {
				if bv, ok := decode(ws, baseProg, baseRT, bf.Type); ok {
					baseState = append(baseState, interp.NamedField{Name: bf.Name, Val: bv})
				} else {
					return WitnessUnconfirmed, "", "", ""
				}
			}
			if hf != nil {
				if hv, ok := decode(ws, headProg, headRT, hf.Type); ok {
					headState = append(headState, interp.NamedField{Name: hf.Name, Val: hv})
				} else {
					return WitnessUnconfirmed, "", "", ""
				}
			}
		}
	}
	for _, ok := range seenCtor {
		if !ok {
			return WitnessUnconfirmed, "", "", ""
		}
	}

	baseSelf := &interp.ActorHandle{
		Module:     wctx.Module,
		Name:       actorName,
		CtorParams: baseCtorFields,
		State:      baseState,
		Decl:       baseAD,
		SirInfo:    baseTD,
		Mod:        baseMod,
	}
	headSelf := &interp.ActorHandle{
		Module:     wctx.Module,
		Name:       actorName,
		CtorParams: headCtorFields,
		State:      headState,
		Decl:       headAD,
		SirInfo:    headTD,
		Mod:        headMod,
	}

	headInvOk, headTrap := evalAllClauses(ctx, headRT, wctx.Module, headAD.Invariants, headBindings, headBindings, headSelf, headSelf, headState, headState)
	baseInvOk, baseTrap := evalAllClauses(ctx, baseRT, wctx.Module, baseAD.Invariants, baseBindings, baseBindings, baseSelf, baseSelf, baseState, baseState)

	baseOut := formatBoolTrap("invariant holds", "invariant violated", baseInvOk, baseTrap)
	headOut := formatBoolTrap("invariant holds", "invariant violated", headInvOk, headTrap)
	if headTrap == nil && headInvOk && (baseTrap != nil || !baseInvOk) {
		return WitnessConfirmed, baseOut, headOut, fmt.Sprintf("witness state satisfies head invariant of `%s` but violates base invariant", actorName)
	}
	return WitnessUnconfirmed, baseOut, headOut, ""
}

func confirmFnRequiresWitness(
	ctx context.Context,
	baseProg, headProg *sir.Program,
	baseRT, headRT *interp.Runtime,
	wctx DiffWitnessContext,
	decode sideDecoder,
) (WitnessStatus, string, string, string) {
	if wctx.BaseSig == nil || wctx.HeadSig == nil || wctx.BaseSig.Decl == nil || wctx.HeadSig.Decl == nil {
		return WitnessUnconfirmed, "", "", ""
	}
	if hasNonRowTypeParams(wctx.BaseSig.TypeParams) || hasNonRowTypeParams(wctx.HeadSig.TypeParams) {
		return WitnessUnconfirmed, "", "", ""
	}

	bNonSelf := nonSelfParamsOf(wctx.BaseSig)
	hNonSelf := nonSelfParamsOf(wctx.HeadSig)
	if len(bNonSelf) != len(hNonSelf) {
		return WitnessUnconfirmed, "", "", ""
	}

	bSelfParam := selfParamOf(wctx.BaseSig)
	hSelfParam := selfParamOf(wctx.HeadSig)

	var baseSelf, headSelf interp.Value
	baseArgs := make([]interp.Value, len(bNonSelf))
	headArgs := make([]interp.Value, len(hNonSelf))
	seenArgs := make([]bool, len(bNonSelf))

	var baseBindings, headBindings []interp.EnvSlot
	baseInvOk := true
	headInvOk := true

	for _, ws := range wctx.VC.WitnessSyms {
		switch ws.Role {
		case "self":
			if bSelfParam == nil || hSelfParam == nil {
				continue
			}
			bv, ok1 := decode(ws, baseProg, baseRT, bSelfParam.Type)
			hv, ok2 := decode(ws, headProg, headRT, hSelfParam.Type)
			if !ok1 || !ok2 {
				return WitnessUnconfirmed, "", "", ""
			}
			baseSelf = bv
			headSelf = hv
			if !validateValueTypeInv(ctx, baseProg, baseRT, bv, bSelfParam.Type, 0) {
				baseInvOk = false
			}
			if !validateValueTypeInv(ctx, headProg, headRT, hv, hSelfParam.Type, 0) {
				headInvOk = false
			}
		case "param":
			if ws.ParamIndex < 0 || ws.ParamIndex >= len(bNonSelf) {
				continue
			}
			bp := bNonSelf[ws.ParamIndex]
			hp := hNonSelf[ws.ParamIndex]
			bv, ok1 := decode(ws, baseProg, baseRT, bp.Type)
			hv, ok2 := decode(ws, headProg, headRT, hp.Type)
			if !ok1 || !ok2 {
				return WitnessUnconfirmed, "", "", ""
			}
			baseArgs[ws.ParamIndex] = bv
			headArgs[ws.ParamIndex] = hv
			seenArgs[ws.ParamIndex] = true
			baseBindings = append(baseBindings, interp.EnvSlot{Name: bp.Name, Val: bv})
			headBindings = append(headBindings, interp.EnvSlot{Name: hp.Name, Val: hv})
			if !validateValueTypeInv(ctx, baseProg, baseRT, bv, bp.Type, 0) {
				baseInvOk = false
			}
			if !validateValueTypeInv(ctx, headProg, headRT, hv, hp.Type, 0) {
				headInvOk = false
			}
		case "ctor_param":
			// Actor constructor parameters bound in method scope.
			baseTD := baseProg.LookupType(wctx.Module, wctx.BaseSig.ReceiverType)
			headTD := headProg.LookupType(wctx.Module, wctx.HeadSig.ReceiverType)
			if baseTD != nil && headTD != nil && ws.ParamIndex >= 0 && ws.ParamIndex < len(baseTD.CtorParams) && ws.ParamIndex < len(headTD.CtorParams) {
				bv, ok1 := decode(ws, baseProg, baseRT, baseTD.CtorParams[ws.ParamIndex].Type)
				hv, ok2 := decode(ws, headProg, headRT, headTD.CtorParams[ws.ParamIndex].Type)
				if !ok1 || !ok2 {
					return WitnessUnconfirmed, "", "", ""
				}
				baseBindings = append(baseBindings, interp.EnvSlot{Name: baseTD.CtorParams[ws.ParamIndex].Name, Val: bv})
				headBindings = append(headBindings, interp.EnvSlot{Name: headTD.CtorParams[ws.ParamIndex].Name, Val: hv})
			}
		}
	}
	for _, s := range seenArgs {
		if !s {
			return WitnessUnconfirmed, "", "", ""
		}
	}

	baseReqOk, baseReqTrap := evalClausesByKind(ctx, baseRT, wctx.Module, wctx.BaseSig.Decl.Contracts, cst.ClauseRequires, baseBindings, baseBindings, baseSelf, baseSelf, nil, nil)
	headReqOk, headReqTrap := evalClausesByKind(ctx, headRT, wctx.Module, wctx.HeadSig.Decl.Contracts, cst.ClauseRequires, headBindings, headBindings, headSelf, headSelf, nil, nil)

	basePass := baseInvOk && baseReqTrap == nil && baseReqOk
	headPass := headInvOk && headReqTrap == nil && headReqOk

	baseOut := formatBoolTrap("requires holds", "requires violated", basePass, baseReqTrap)
	headOut := formatBoolTrap("requires holds", "requires violated", headPass, headReqTrap)

	isReverse := wctx.Reverse || wctx.Kind == DiffWitnessFnRequiresReverse
	if !isReverse && basePass && !headPass {
		// Stage 2: if head has a concrete pure/stateful body, observe runtime contract rejection.
		if canExecuteBodyInInterp(wctx.HeadSig) && headInvOk {
			_, _, _, trap := headRT.EvalFunctionWithMut(ctx, wctx.Module, wctx.DeclName, headSelf, headArgs, nil)
			if trap != nil && trap.Code == interp.TrapContract {
				return WitnessConfirmedRuntimeRegression, baseOut, trap.Error(),
					fmt.Sprintf("base accepts witness input, but head traps at runtime: %s", trap.Message)
			}
		}
		return WitnessConfirmed, baseOut, headOut,
			fmt.Sprintf("witness satisfies base preconditions of `%s` but violates head preconditions", wctx.DeclName)
	}
	if isReverse && headPass && !basePass {
		return WitnessConfirmed, baseOut, headOut,
			fmt.Sprintf("witness satisfies head preconditions of `%s` but violates base preconditions", wctx.DeclName)
	}
	return WitnessUnconfirmed, baseOut, headOut, ""
}

func confirmFnEnsuresWitness(
	ctx context.Context,
	baseProg, headProg *sir.Program,
	baseRT, headRT *interp.Runtime,
	wctx DiffWitnessContext,
	decode sideDecoder,
) (WitnessStatus, string, string, string) {
	if wctx.BaseSig == nil || wctx.HeadSig == nil || wctx.BaseSig.Decl == nil || wctx.HeadSig.Decl == nil {
		return WitnessUnconfirmed, "", "", ""
	}
	if hasNonRowTypeParams(wctx.BaseSig.TypeParams) || hasNonRowTypeParams(wctx.HeadSig.TypeParams) {
		return WitnessUnconfirmed, "", "", ""
	}

	bNonSelf := nonSelfParamsOf(wctx.BaseSig)
	hNonSelf := nonSelfParamsOf(wctx.HeadSig)
	if len(bNonSelf) != len(hNonSelf) {
		return WitnessUnconfirmed, "", "", ""
	}
	bSelfParam := selfParamOf(wctx.BaseSig)
	hSelfParam := selfParamOf(wctx.HeadSig)

	var basePreSelf, headPreSelf interp.Value
	var basePostSelf, headPostSelf interp.Value
	basePreArgs := make([]interp.Value, len(bNonSelf))
	headPreArgs := make([]interp.Value, len(hNonSelf))
	seenArgs := make([]bool, len(bNonSelf))

	var basePreBinds, headPreBinds []interp.EnvSlot
	var basePostBinds, headPostBinds []interp.EnvSlot
	var basePreState, headPreState []interp.NamedField
	var basePostState, headPostState []interp.NamedField
	var baseRes, headRes interp.Value
	hasRes := false

	// Track post_param overrides by param name.
	basePostOverride := make(map[string]interp.Value)
	headPostOverride := make(map[string]interp.Value)

	for _, ws := range wctx.VC.WitnessSyms {
		switch ws.Role {
		case "self":
			if bSelfParam == nil || hSelfParam == nil {
				continue
			}
			bv, ok1 := decode(ws, baseProg, baseRT, bSelfParam.Type)
			hv, ok2 := decode(ws, headProg, headRT, hSelfParam.Type)
			if !ok1 || !ok2 {
				return WitnessUnconfirmed, "", "", ""
			}
			basePreSelf, headPreSelf = bv, hv
			basePostSelf, headPostSelf = bv, hv
		case "param":
			if ws.ParamIndex < 0 || ws.ParamIndex >= len(bNonSelf) {
				continue
			}
			bp, hp := bNonSelf[ws.ParamIndex], hNonSelf[ws.ParamIndex]
			bv, ok1 := decode(ws, baseProg, baseRT, bp.Type)
			hv, ok2 := decode(ws, headProg, headRT, hp.Type)
			if !ok1 || !ok2 {
				return WitnessUnconfirmed, "", "", ""
			}
			basePreArgs[ws.ParamIndex] = bv
			headPreArgs[ws.ParamIndex] = hv
			seenArgs[ws.ParamIndex] = true
			basePreBinds = append(basePreBinds, interp.EnvSlot{Name: bp.Name, Val: bv})
			headPreBinds = append(headPreBinds, interp.EnvSlot{Name: hp.Name, Val: hv})
		case "post_param":
			if ws.SMTSym == "diff_self_post" && bSelfParam != nil && hSelfParam != nil {
				bv, ok1 := decode(ws, baseProg, baseRT, bSelfParam.Type)
				hv, ok2 := decode(ws, headProg, headRT, hSelfParam.Type)
				if !ok1 || !ok2 {
					return WitnessUnconfirmed, "", "", ""
				}
				basePostSelf, headPostSelf = bv, hv
				continue
			}
			for idx, hp := range hNonSelf {
				if hp.Name == ws.SheerVar {
					bp := bNonSelf[idx]
					bv, ok1 := decode(ws, baseProg, baseRT, bp.Type)
					hv, ok2 := decode(ws, headProg, headRT, hp.Type)
					if !ok1 || !ok2 {
						return WitnessUnconfirmed, "", "", ""
					}
					basePostOverride[bp.Name] = bv
					headPostOverride[hp.Name] = hv
					break
				}
			}
		case "result":
			bv, ok1 := decode(ws, baseProg, baseRT, wctx.BaseSig.Return)
			hv, ok2 := decode(ws, headProg, headRT, wctx.HeadSig.Return)
			if !ok1 || !ok2 {
				return WitnessUnconfirmed, "", "", ""
			}
			baseRes, headRes = bv, hv
			hasRes = true
		case "ctor_param":
			baseTD := baseProg.LookupType(wctx.Module, wctx.BaseSig.ReceiverType)
			headTD := headProg.LookupType(wctx.Module, wctx.HeadSig.ReceiverType)
			if baseTD != nil && headTD != nil && ws.ParamIndex >= 0 && ws.ParamIndex < len(baseTD.CtorParams) && ws.ParamIndex < len(headTD.CtorParams) {
				bv, ok1 := decode(ws, baseProg, baseRT, baseTD.CtorParams[ws.ParamIndex].Type)
				hv, ok2 := decode(ws, headProg, headRT, headTD.CtorParams[ws.ParamIndex].Type)
				if !ok1 || !ok2 {
					return WitnessUnconfirmed, "", "", ""
				}
				basePreBinds = append(basePreBinds, interp.EnvSlot{Name: baseTD.CtorParams[ws.ParamIndex].Name, Val: bv})
				headPreBinds = append(headPreBinds, interp.EnvSlot{Name: headTD.CtorParams[ws.ParamIndex].Name, Val: hv})
			}
		case "actor_state", "actor_state_post":
			baseTD := baseProg.LookupType(wctx.Module, wctx.BaseSig.ReceiverType)
			headTD := headProg.LookupType(wctx.Module, wctx.HeadSig.ReceiverType)
			if baseTD == nil || headTD == nil {
				continue
			}
			var bf, hf *sir.FieldInfo
			for _, f := range baseTD.States {
				if f != nil && f.Name == ws.SheerVar {
					bf = f
					break
				}
			}
			for _, f := range headTD.States {
				if f != nil && f.Name == ws.SheerVar {
					hf = f
					break
				}
			}
			if bf == nil || hf == nil {
				continue
			}
			bv, ok1 := decode(ws, baseProg, baseRT, bf.Type)
			hv, ok2 := decode(ws, headProg, headRT, hf.Type)
			if !ok1 || !ok2 {
				return WitnessUnconfirmed, "", "", ""
			}
			if ws.Role == "actor_state" {
				basePreState = append(basePreState, interp.NamedField{Name: bf.Name, Val: bv})
				headPreState = append(headPreState, interp.NamedField{Name: hf.Name, Val: hv})
			} else {
				basePostState = append(basePostState, interp.NamedField{Name: bf.Name, Val: bv})
				headPostState = append(headPostState, interp.NamedField{Name: hf.Name, Val: hv})
			}
		}
	}

	for _, s := range seenArgs {
		if !s {
			return WitnessUnconfirmed, "", "", ""
		}
	}
	if !hasRes {
		return WitnessUnconfirmed, "", "", ""
	}

	// Build post bindings from pre bindings + mut overrides + result.
	for _, sl := range basePreBinds {
		if ov, exists := basePostOverride[sl.Name]; exists {
			basePostBinds = append(basePostBinds, interp.EnvSlot{Name: sl.Name, Val: ov})
		} else {
			basePostBinds = append(basePostBinds, sl)
		}
	}
	basePostBinds = append(basePostBinds, interp.EnvSlot{Name: "result", Val: baseRes})

	for _, sl := range headPreBinds {
		if ov, exists := headPostOverride[sl.Name]; exists {
			headPostBinds = append(headPostBinds, interp.EnvSlot{Name: sl.Name, Val: ov})
		} else {
			headPostBinds = append(headPostBinds, sl)
		}
	}
	headPostBinds = append(headPostBinds, interp.EnvSlot{Name: "result", Val: headRes})

	// Stage 1: Confirm via EvalContractClause that (old, post, res) satisfies
	// R_base /\ R_head /\ E_head (and head TypeInv) while violating E_base (or base TypeInv)!
	baseReqOk, baseReqTrap := evalClausesByKind(ctx, baseRT, wctx.Module, wctx.BaseSig.Decl.Contracts, cst.ClauseRequires, basePreBinds, basePreBinds, basePreSelf, basePreSelf, basePreState, basePreState)
	headReqOk, headReqTrap := evalClausesByKind(ctx, headRT, wctx.Module, wctx.HeadSig.Decl.Contracts, cst.ClauseRequires, headPreBinds, headPreBinds, headPreSelf, headPreSelf, headPreState, headPreState)
	if baseReqTrap != nil || !baseReqOk || headReqTrap != nil || !headReqOk {
		return WitnessUnconfirmed, "", "", ""
	}

	headEnsOk, headEnsTrap := evalClausesByKind(ctx, headRT, wctx.Module, wctx.HeadSig.Decl.Contracts, cst.ClauseEnsures, headPostBinds, headPreBinds, headPostSelf, headPreSelf, headPostState, headPreState)
	headResInvOk := validateValueTypeInv(ctx, headProg, headRT, headRes, wctx.HeadSig.Return, 0)

	baseEnsOk, baseEnsTrap := evalClausesByKind(ctx, baseRT, wctx.Module, wctx.BaseSig.Decl.Contracts, cst.ClauseEnsures, basePostBinds, basePreBinds, basePostSelf, basePreSelf, basePostState, basePreState)
	baseResInvOk := validateValueTypeInv(ctx, baseProg, baseRT, baseRes, wctx.BaseSig.Return, 0)

	stage1Confirmed := headEnsTrap == nil && headEnsOk && headResInvOk && (baseEnsTrap != nil || !baseEnsOk || !baseResInvOk)
	baseOut := formatBoolTrap("ensures holds", "ensures violated", baseEnsOk && baseResInvOk, baseEnsTrap)
	headOut := formatBoolTrap("ensures holds", "ensures violated", headEnsOk && headResInvOk, headEnsTrap)

	// Stage 2: Execute head's implementation on pre-state witness if executable without external effects!
	if canExecuteBodyInInterp(wctx.HeadSig) {
		execSelf := headPreSelf
		if ah, isAct := execSelf.(*interp.ActorHandle); isAct && ah != nil && len(headPreState) > 0 {
			execSelf = headRT.CloneActorAtState(ah, headPreState)
		}
		retVal, finalSelf, finalArgs, runTrap := headRT.EvalFunctionWithMut(ctx, wctx.Module, wctx.DeclName, execSelf, headPreArgs, nil)
		if runTrap != nil {
			return WitnessConfirmedRuntimeRegression, baseOut, runTrap.Error(),
				fmt.Sprintf("head implementation trapped on base-valid witness input: %s", runTrap.Message)
		}
		// Check head's actual runtime output against base's ensures clauses!
		var actualPostBinds []interp.EnvSlot
		for i, bp := range bNonSelf {
			if i < len(finalArgs) {
				actualPostBinds = append(actualPostBinds, interp.EnvSlot{Name: bp.Name, Val: finalArgs[i]})
			}
		}
		actualPostBinds = append(actualPostBinds, interp.EnvSlot{Name: "result", Val: retVal})
		var actualPostState []interp.NamedField
		if ah, isAct := finalSelf.(*interp.ActorHandle); isAct && ah != nil {
			actualPostState = ah.CloneState()
		}
		actualBaseOk, actualBaseTrap := evalClausesByKind(ctx, baseRT, wctx.Module, wctx.BaseSig.Decl.Contracts, cst.ClauseEnsures, actualPostBinds, basePreBinds, finalSelf, basePreSelf, actualPostState, basePreState)
		actualBaseInvOk := validateValueTypeInv(ctx, baseProg, baseRT, retVal, wctx.BaseSig.Return, 0)
		if actualBaseTrap != nil || !actualBaseOk || !actualBaseInvOk {
			return WitnessConfirmedRuntimeRegression,
				formatBoolTrap("ensures holds", "base ensures violated", actualBaseOk && actualBaseInvOk, actualBaseTrap),
				fmt.Sprintf("returned %s", retVal.String()),
				fmt.Sprintf("head implementation returned `%s` which violates base postcondition", retVal.String())
		}
	}

	if stage1Confirmed {
		return WitnessConfirmed, baseOut, headOut,
			fmt.Sprintf("witness post-state satisfies head postcondition of `%s` but violates base postcondition", wctx.DeclName)
	}
	return WitnessUnconfirmed, baseOut, headOut, ""
}

func canExecuteBodyInInterp(sig *sir.FnSig) bool {
	if sig == nil || sig.Decl == nil || sig.Decl.Body == nil || sig.IsBuiltin || sig.HostOp != stdembed.HostOpNone {
		return false
	}
	if sig.Effects != nil {
		for _, a := range sig.Effects.Atoms {
			if a.Kind == sir.AtomNamed || a.Kind == sir.AtomRowVar || a.Kind == sir.AtomUses {
				return false
			}
		}
	}
	return true
}

func nonSelfParamsOf(sig *sir.FnSig) []*sir.ParamInfo {
	if sig == nil {
		return nil
	}
	var out []*sir.ParamInfo
	for _, p := range sig.Params {
		if p != nil && !p.IsSelf {
			out = append(out, p)
		}
	}
	return out
}

func selfParamOf(sig *sir.FnSig) *sir.ParamInfo {
	if sig == nil {
		return nil
	}
	for _, p := range sig.Params {
		if p != nil && p.IsSelf {
			return p
		}
	}
	return nil
}

func evalAllClauses(
	ctx context.Context,
	rt *interp.Runtime,
	modPath string,
	clauses []*cst.ContractClause,
	postBinds, oldBinds []interp.EnvSlot,
	postSelf, oldSelf interp.Value,
	postState, oldState []interp.NamedField,
) (bool, *interp.TrapError) {
	for _, c := range clauses {
		if c == nil || c.Expr == nil {
			continue
		}
		ok, trap := rt.EvalContractClause(ctx, modPath, c, postBinds, oldBinds, postSelf, oldSelf, postState, oldState)
		if trap != nil {
			return false, trap
		}
		if !ok {
			return false, nil
		}
	}
	return true, nil
}

func evalClausesByKind(
	ctx context.Context,
	rt *interp.Runtime,
	modPath string,
	clauses []*cst.ContractClause,
	kind cst.ContractKind,
	postBinds, oldBinds []interp.EnvSlot,
	postSelf, oldSelf interp.Value,
	postState, oldState []interp.NamedField,
) (bool, *interp.TrapError) {
	for _, c := range clauses {
		if c == nil || c.Kind != kind || c.Expr == nil {
			continue
		}
		ok, trap := rt.EvalContractClause(ctx, modPath, c, postBinds, oldBinds, postSelf, oldSelf, postState, oldState)
		if trap != nil {
			return false, trap
		}
		if !ok {
			return false, nil
		}
	}
	return true, nil
}

func formatEvalOutcome(val interp.Value, trap *interp.TrapError) string {
	if trap != nil {
		return trap.Error()
	}
	if val == nil {
		return "<nil>"
	}
	return val.String()
}

func formatBoolTrap(passText, failText string, ok bool, trap *interp.TrapError) string {
	if trap != nil {
		return trap.Error()
	}
	if ok {
		return passText
	}
	return failText
}
