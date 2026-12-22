package codegen

import (
	"cmp"
	"maps"
	"slices"
	"strings"

	"github.com/sheerlang/sheer/internal/sir"
)

// RowSubst describes a caller-scope substitution for a callee effect row variable.
type RowSubst struct {
	Row   *sir.EffectRow
	Boxed bool
}

// TypeEnv carries optional type-parameter and effect-row substitutions/renames
// during Go type lowering, TypeRep construction, and value/evidence adaptation.
//
// Core codegen passes MUST NOT iterate directly over any map inside TypeEnv.
type TypeEnv struct {
	TypeSubst map[string]sir.Type // optional type param substitution (never iterate directly!)
	RowSubst  map[string]RowSubst // optional row param substitution (never iterate directly!)
	RowRename map[string]string   // optional alpha-renaming for impl effect methods (impl param -> op param)
	BoxedRows map[string]bool     // row vars erased to `any` (e.g. effect op-level <effects R>)
}

// renameRow applies env.RowRename to a row variable name when present.
func (e TypeEnv) renameRow(name string) string {
	if e.RowRename != nil {
		if renamed, ok := e.RowRename[name]; ok && renamed != "" {
			return renamed
		}
	}
	return name
}

// isRowBoxed reports whether row variable `name` (or its alpha-renamed form)
// is erased to `any` in this environment.
func (e TypeEnv) isRowBoxed(name string) bool {
	if e.BoxedRows != nil {
		if e.BoxedRows[name] {
			return true
		}
		if renamed := e.renameRow(name); renamed != name && e.BoxedRows[renamed] {
			return true
		}
	}
	return false
}

// lookupRowSubst looks up row variable `name` (or its alpha-renamed form) in
// env.RowSubst without iterating any map.
func (e TypeEnv) lookupRowSubst(name string) (RowSubst, bool) {
	if e.RowSubst != nil {
		if sub, ok := e.RowSubst[name]; ok {
			return sub, true
		}
		if renamed := e.renameRow(name); renamed != name {
			if sub, ok := e.RowSubst[renamed]; ok {
				return sub, true
			}
		}
	}
	return RowSubst{}, false
}

// WithBoxedEffectOpRows returns a shallow copy of e with every effect-row
// parameter declared on op marked in BoxedRows (erased to `any` per P0-4).
func (e TypeEnv) WithBoxedEffectOpRows(op *sir.FnSig) TypeEnv {
	out := e
	var boxed map[string]bool
	if e.BoxedRows != nil {
		boxed = maps.Clone(e.BoxedRows)
	} else {
		boxed = make(map[string]bool)
	}
	if op != nil {
		for _, tp := range op.TypeParams {
			if tp != nil && tp.IsEffectRow {
				boxed[tp.Name] = true
				if renamed := e.renameRow(tp.Name); renamed != tp.Name {
					boxed[renamed] = true
				}
			}
		}
	}
	out.BoxedRows = boxed
	return out
}

// withoutBoxedRow returns a copy of e with `name` (and its alpha-renamed form)
// removed from BoxedRows.
func (e TypeEnv) withoutBoxedRow(name string) TypeEnv {
	out := e
	if e.BoxedRows == nil {
		return out
	}
	boxed := maps.Clone(e.BoxedRows)
	delete(boxed, name)
	if renamed := e.renameRow(name); renamed != name {
		delete(boxed, renamed)
	}
	out.BoxedRows = boxed
	return out
}

// evSlotAtom pairs an original SIR runtime atom with its alpha-renamed
// effective atom used for canonical Go struct field ordering.
type evSlotAtom struct {
	orig      sir.EffectAtom
	effective sir.EffectAtom
}

// runtimeEvSlots extracts runtime evidence atoms (AtomNamed and AtomRowVar),
// applies env.RowRename to row variable names, and sorts canonically by
// effective EffectAtom.Key().
func runtimeEvSlots(row *sir.EffectRow, env TypeEnv) []evSlotAtom {
	atoms := sir.RuntimeAtoms(row)
	if len(atoms) == 0 {
		return nil
	}
	slots := make([]evSlotAtom, 0, len(atoms))
	for _, a := range atoms {
		eff := a
		if a.Kind == sir.AtomRowVar {
			eff.Name = env.renameRow(a.Name)
		}
		slots = append(slots, evSlotAtom{orig: a, effective: eff})
	}
	if len(slots) > 1 {
		slices.SortFunc(slots, func(a, b evSlotAtom) int {
			return cmp.Compare(a.effective.Key(), b.effective.Key())
		})
		// Deduplicate by effective key if alpha-renaming merged identical atoms.
		dedup := slots[:0]
		for _, s := range slots {
			if len(dedup) > 0 && dedup[len(dedup)-1].effective.Key() == s.effective.Key() {
				continue
			}
			dedup = append(dedup, s)
		}
		slots = dedup
	}
	return slots
}

// EvFieldName returns the exported, prefix-disjoint Go struct field name for a
// runtime effect atom inside a multi-atom evidence tuple struct:
//   - AtomNamed(mod, name) -> "N_" + MangleJoin(ManglePath(mod), MangleIdent(name))
//   - AtomRowVar(r)        -> "R_" + MangleIdent(rename(r))
func EvFieldName(atom sir.EffectAtom, env TypeEnv) string {
	switch atom.Kind {
	case sir.AtomNamed:
		return "N_" + MangleJoin(ManglePath(atom.Module), MangleIdent(atom.Name))
	case sir.AtomRowVar:
		return "R_" + MangleIdent(env.renameRow(atom.Name))
	default:
		return "U_" + MangleIdent(atom.Name)
	}
}

func lowerEvSlotType(slot evSlotAtom, env TypeEnv, ignoreBoxing bool) string {
	switch slot.orig.Kind {
	case sir.AtomNamed:
		return MangleEffect(slot.orig.Module, slot.orig.Name)
	case sir.AtomRowVar:
		if !ignoreBoxing && env.isRowBoxed(slot.orig.Name) {
			return "any"
		}
		if sub, ok := env.lookupRowSubst(slot.orig.Name); ok {
			if !ignoreBoxing && sub.Boxed {
				return "any"
			}
			return lowerEvTypeInternal(sub.Row, TypeEnv{}, ignoreBoxing)
		}
		return MangleRowVar(slot.effective.Name)
	default:
		return "struct{}"
	}
}

func lowerEvTypeInternal(row *sir.EffectRow, env TypeEnv, ignoreBoxing bool) string {
	slots := runtimeEvSlots(row, env)
	switch len(slots) {
	case 0:
		return "struct{}"
	case 1:
		return lowerEvSlotType(slots[0], env, ignoreBoxing)
	default:
		var b strings.Builder
		b.WriteString("struct { ")
		for i, slot := range slots {
			if i > 0 {
				b.WriteString("; ")
			}
			b.WriteString(EvFieldName(slot.orig, env))
			b.WriteByte(' ')
			b.WriteString(lowerEvSlotType(slot, env, ignoreBoxing))
		}
		b.WriteString(" }")
		return b.String()
	}
}

// LowerEvType lowers a Sheer effect row into its canonical Go evidence type
// `Ev(R)` following P0-1 exact arity rules:
//   - 0 runtime atoms -> "struct{}"
//   - 1 runtime atom  -> bare Go interface (AtomNamed), bare type param (AtomRowVar),
//     "any" (boxed), or recursively LowerEvType(sub.Row, TypeEnv{}) (substituted)
//   - >=2 atoms       -> unnamed Go struct with exported prefix-disjoint fields
//     in canonical EffectAtom.Key() order.
func LowerEvType(row *sir.EffectRow, env TypeEnv) string {
	return lowerEvTypeInternal(row, env, false)
}

// lowerUnboxedEvType returns the underlying unboxed Go evidence type for row
// (ignoring BoxedRows and RowSubst.Boxed). Used by RepackEv to distinguish two
// `any`-typed evidence values that carry different underlying concrete types.
func lowerUnboxedEvType(row *sir.EffectRow, env TypeEnv) string {
	return lowerEvTypeInternal(row, env, true)
}

// LookupTypeDecl resolves a nominal TypeDeclInfo from prog by (mod, name).
func LookupTypeDecl(prog *sir.Program, mod, name string) *sir.TypeDeclInfo {
	if prog == nil {
		return nil
	}
	m := prog.CanonicalModule(mod)
	if m == nil {
		return nil
	}
	return m.Types[name]
}

// resolveTypeParam unwraps any TypeParamType bound in env.TypeSubst while
// preserving enclosing effect-row scope (RowSubst, RowRename, BoxedRows).
func resolveTypeParam(t sir.Type, env TypeEnv) (sir.Type, TypeEnv) {
	cur := sir.Prune(t)
	curEnv := env
	for steps := 0; steps < 64; steps++ {
		tp, ok := cur.(*sir.TypeParamType)
		if !ok || curEnv.TypeSubst == nil {
			break
		}
		sub, exists := curEnv.TypeSubst[tp.Name]
		if !exists || sub == nil {
			break
		}
		cur = sir.Prune(sub)
		curEnv = TypeEnv{
			RowSubst:  curEnv.RowSubst,
			RowRename: curEnv.RowRename,
			BoxedRows: curEnv.BoxedRows,
		}
	}
	return cur, curEnv
}

// LowerGoType lowers any semantic SIR type into its canonical Go 1.24+ type syntax.
func LowerGoType(prog *sir.Program, t sir.Type, env TypeEnv) string {
	t, env = resolveTypeParam(t, env)
	if t == nil {
		return "shrUnit"
	}

	switch v := t.(type) {
	case *sir.ErrorType:
		return "shrUnit"

	case *sir.PrimType:
		switch v.Kind {
		case sir.PrimUnit:
			return "shrUnit"
		case sir.PrimBool:
			return "bool"
		case sir.PrimInt32:
			return "int32"
		case sir.PrimInt64:
			return "int64"
		case sir.PrimFloat64:
			return "float64"
		case sir.PrimString:
			return "string"
		case sir.PrimBytes:
			return "shrBytes"
		default:
			return "shrUnit"
		}

	case *sir.TypeParamType:
		return MangleTypeParam(v.Name)

	case *sir.DerivedHandleType:
		if v.Effect != nil {
			return MangleEffect(v.Effect.Module, v.Effect.Name)
		}
		return "any"

	case *sir.NamedType:
		return lowerNamedGoType(prog, v, env)

	case *sir.FnType:
		var b strings.Builder
		b.WriteString("func(shrCtx, ")
		b.WriteString(LowerEvType(v.Effects, env))
		for _, p := range v.Params {
			b.WriteString(", ")
			if p.Mutable {
				b.WriteByte('*')
			}
			b.WriteString(LowerGoType(prog, p.Type, env))
		}
		b.WriteString(") ")
		b.WriteString(LowerGoType(prog, v.Return, env))
		return b.String()

	default:
		return "shrUnit"
	}
}

func lowerNamedGoType(prog *sir.Program, v *sir.NamedType, env TypeEnv) string {
	// Prelude built-in primitive and generic types (Module == "").
	if v.Module == "" {
		switch v.Name {
		case "Unit":
			return "shrUnit"
		case "Bool":
			return "bool"
		case "Int32":
			return "int32"
		case "Int64":
			return "int64"
		case "Float64":
			return "float64"
		case "String":
			return "string"
		case "Bytes":
			return "shrBytes"
		case "List":
			if len(v.Args) == 1 {
				return "shrList[" + LowerGoType(prog, v.Args[0], env) + "]"
			}
		case "Map":
			if len(v.Args) == 2 {
				return "shrMap[" + LowerGoType(prog, v.Args[0], env) + ", " + LowerGoType(prog, v.Args[1], env) + "]"
			}
		case "MapEntry":
			if len(v.Args) == 2 {
				return "shrMapEntry[" + LowerGoType(prog, v.Args[0], env) + ", " + LowerGoType(prog, v.Args[1], env) + "]"
			}
		case "Set":
			if len(v.Args) == 1 {
				return "shrSet[" + LowerGoType(prog, v.Args[0], env) + "]"
			}
		case "Option":
			if len(v.Args) == 1 {
				return "shrOption[" + LowerGoType(prog, v.Args[0], env) + "]"
			}
		case "Result":
			if len(v.Args) == 2 {
				return "shrResult[" + LowerGoType(prog, v.Args[0], env) + ", " + LowerGoType(prog, v.Args[1], env) + "]"
			}
		case "Range":
			if len(v.Args) == 1 {
				elem, _ := resolveTypeParam(v.Args[0], env)
				if pt, ok := elem.(*sir.PrimType); ok && pt.Kind == sir.PrimInt64 {
					return "shrRangeI64"
				}
				return "shrRangeI32"
			}
		case "Task":
			if len(v.Args) == 1 {
				return "*shrTask[" + LowerGoType(prog, v.Args[0], env) + "]"
			}
		}
	}

	// Standard HTTP runtime types.
	if v.Module == "std.net.http" {
		switch v.Name {
		case "HttpRequest":
			return "shrHttpRequest"
		case "HttpResponse":
			return "shrHttpResponse"
		case "HttpServer":
			return "*shrHostHttpServer"
		}
	}

	kind := v.Kind
	if td := LookupTypeDecl(prog, v.Module, v.Name); td != nil {
		kind = td.Kind
	}

	var argsSuffix string
	if len(v.Args) > 0 && kind != sir.SymEffect {
		var b strings.Builder
		b.WriteByte('[')
		for i, arg := range v.Args {
			if i > 0 {
				b.WriteString(", ")
			}
			b.WriteString(LowerGoType(prog, arg, env))
		}
		b.WriteByte(']')
		argsSuffix = b.String()
	}

	switch kind {
	case sir.SymEffect:
		return MangleEffect(v.Module, v.Name)
	case sir.SymStruct:
		return MangleStruct(v.Module, v.Name) + argsSuffix
	case sir.SymEnum:
		return MangleEnum(v.Module, v.Name) + argsSuffix
	case sir.SymTypeWrapper:
		return MangleTypeWrapper(v.Module, v.Name) + argsSuffix
	case sir.SymActor:
		return "*" + MangleActor(v.Module, v.Name) + argsSuffix
	case sir.SymInterface:
		return MangleIface(v.Module, v.Name) + argsSuffix
	default:
		return MangleStruct(v.Module, v.Name) + argsSuffix
	}
}

// GoTypeKey returns the canonical normalized Go representation string for (t, env).
// Two types with equal GoTypeKey have identical Go memory layouts and require
// zero value adaptation.
func GoTypeKey(prog *sir.Program, t sir.Type, env TypeEnv) string {
	return LowerGoType(prog, t, env)
}

// GoParam represents a single named Go function/method parameter.
type GoParam struct {
	Name string
	Type string
}

// IsBuiltinEqOrOrd reports whether bound is Sheer's compiler-derived Eq or Ord
// pseudo-interface (satisfied via `*shrTypeRep[T]`, not a user witness dict).
func IsBuiltinEqOrOrd(b *sir.NamedType) bool {
	return b != nil && b.Module == "" && (b.Name == "Eq" || b.Name == "Ord")
}

// LowerTypeParams renders a Go generic type-parameter list (e.g. `[shrT_T any, shrR_E any]`)
// for a list of SIR TypeParamInfo declarations, omitting any type params already
// substituted in env or row params erased to `any` via env.BoxedRows / env.RowSubst.
func LowerTypeParams(typeParams []*sir.TypeParamInfo, env TypeEnv) string {
	if len(typeParams) == 0 {
		return ""
	}
	var parts []string
	for _, tp := range typeParams {
		if tp == nil {
			continue
		}
		if tp.IsEffectRow {
			if env.isRowBoxed(tp.Name) {
				continue
			}
			if _, ok := env.lookupRowSubst(tp.Name); ok {
				continue
			}
			parts = append(parts, MangleRowVar(env.renameRow(tp.Name))+" any")
		} else {
			if env.TypeSubst != nil && env.TypeSubst[tp.Name] != nil {
				continue
			}
			parts = append(parts, MangleTypeParam(tp.Name)+" any")
		}
	}
	if len(parts) == 0 {
		return ""
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

// LowerSigParams computes the Go generic type parameter list, ordered Go parameter
// list (`_c`, `_ev`, `_tr_*`, `_w_*`, value params), and Go return type for a
// top-level function, associated function, method, or impl function.
func LowerSigParams(prog *sir.Program, sig *sir.FnSig, env TypeEnv) (typeParams string, params []GoParam, retType string) {
	if sig == nil {
		return "", []GoParam{{Name: "_c", Type: "shrCtx"}, {Name: "_ev", Type: "struct{}"}}, "shrUnit"
	}

	typeParams = LowerTypeParams(sig.TypeParams, env)

	params = append(params,
		GoParam{Name: "_c", Type: "shrCtx"},
		GoParam{Name: "_ev", Type: LowerEvType(sig.Effects, env)},
	)

	// Universal *shrTypeRep[T] parameters for each non-effect-row type param.
	for _, tp := range sig.TypeParams {
		if tp == nil || tp.IsEffectRow {
			continue
		}
		if env.TypeSubst != nil && env.TypeSubst[tp.Name] != nil {
			continue
		}
		params = append(params, GoParam{
			Name: MangleTypeRepParam(tp.Name),
			Type: "*shrTypeRep[" + MangleTypeParam(tp.Name) + "]",
		})
	}

	// Static interface bound witness dictionaries for non-Eq/Ord user bounds.
	for _, tp := range sig.TypeParams {
		if tp == nil || tp.IsEffectRow {
			continue
		}
		if env.TypeSubst != nil && env.TypeSubst[tp.Name] != nil {
			continue
		}
		boundIdx := 0
		for _, b := range tp.Bounds {
			if IsBuiltinEqOrOrd(b) {
				continue
			}
			params = append(params, GoParam{
				Name: MangleWitnessParam(tp.Name, boundIdx),
				Type: LowerGoType(prog, b, env),
			})
			boundIdx++
		}
	}

	// Value parameters (including `self` when present).
	for i, p := range sig.Params {
		if p == nil {
			continue
		}
		pt := LowerGoType(prog, p.Type, env)
		if p.Mutable || (p.IsSelf && sig.SelfMutable) {
			pt = "*" + pt
		}
		params = append(params, GoParam{
			Name: MangleLocal(p.Name, i),
			Type: pt,
		})
	}

	retType = LowerGoType(prog, sig.Return, env)
	return typeParams, params, retType
}

// LowerEffectOpMethodSig computes the Go interface method signature for an
// `effect` operation (P0-4: Go interfaces cannot have generic methods, so op-level
// `<effects R>` parameters are erased to `any` and prepended as `_ev_<R_j> any`
// right after `_c shrCtx`).
func LowerEffectOpMethodSig(prog *sir.Program, op *sir.FnSig, env TypeEnv) (methodName string, params []GoParam, retType string) {
	if op == nil {
		return "", []GoParam{{Name: "_c", Type: "shrCtx"}}, "shrUnit"
	}

	opEnv := env.WithBoxedEffectOpRows(op)
	methodName = MangleOp(op.Name)
	params = append(params, GoParam{Name: "_c", Type: "shrCtx"})

	for _, tp := range op.TypeParams {
		if tp == nil || !tp.IsEffectRow {
			continue
		}
		params = append(params, GoParam{
			Name: MangleOpRowParam(opEnv.renameRow(tp.Name)),
			Type: "any",
		})
	}

	valIdx := 0
	for _, p := range op.Params {
		if p == nil || p.IsSelf {
			continue
		}
		pt := LowerGoType(prog, p.Type, opEnv)
		if p.Mutable {
			pt = "*" + pt
		}
		params = append(params, GoParam{
			Name: MangleLocal(p.Name, valIdx),
			Type: pt,
		})
		valIdx++
	}

	retType = LowerGoType(prog, op.Return, opEnv)
	return methodName, params, retType
}

// FormatGoParams formats a slice of GoParam as a comma-separated parameter list.
func FormatGoParams(params []GoParam) string {
	var b strings.Builder
	for i, p := range params {
		if i > 0 {
			b.WriteString(", ")
		}
		if p.Name != "" {
			b.WriteString(p.Name)
			b.WriteByte(' ')
		}
		b.WriteString(p.Type)
	}
	return b.String()
}

// FormatEffectOpMethodSig renders a complete Go interface method signature line
// for an effect operation (e.g. `shrO_listen(_c shrCtx, _ev_E any, ...) shrResult[shrUnit, string]`).
func FormatEffectOpMethodSig(prog *sir.Program, op *sir.FnSig, env TypeEnv) string {
	name, params, ret := LowerEffectOpMethodSig(prog, op, env)
	return name + "(" + FormatGoParams(params) + ") " + ret
}
