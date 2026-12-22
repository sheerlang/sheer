package codegen

import (
	"fmt"
	"strconv"
	"strings"

	"github.com/sheerlang/sheer/internal/sir"
)

// EmitTypeRepExpr returns a Go expression of type `*shrTypeRep[LowerGoType(prog, t, env)]`.
func EmitTypeRepExpr(prog *sir.Program, t sir.Type, env TypeEnv) string {
	return emitTypeRepExprWithSelf(prog, t, env, nil)
}

// emitTypeRepExprWithSelf builds a `*shrTypeRep[...]` expression, replacing any
// exact self-recursive reference to `selfDecl` (with identical uninstantiated
// declaration type parameters) by the local knot-tied pointer `rep`.
func emitTypeRepExprWithSelf(prog *sir.Program, t sir.Type, env TypeEnv, selfDecl *sir.TypeDeclInfo) string {
	t, env = resolveTypeParam(t, env)
	if t == nil {
		return "shrRepUnit"
	}

	switch v := t.(type) {
	case *sir.ErrorType:
		return "shrRepUnit"

	case *sir.PrimType:
		switch v.Kind {
		case sir.PrimUnit:
			return "shrRepUnit"
		case sir.PrimBool:
			return "shrRepBool"
		case sir.PrimInt32:
			return "shrRepI32"
		case sir.PrimInt64:
			return "shrRepI64"
		case sir.PrimFloat64:
			return "shrRepF64"
		case sir.PrimString:
			return "shrRepString"
		case sir.PrimBytes:
			return "shrRepBytes"
		default:
			return "shrRepUnit"
		}

	case *sir.TypeParamType:
		return MangleTypeRepParam(v.Name)

	case *sir.FnType:
		return "shrRepFn[" + LowerGoType(prog, v, env) + "]()"

	case *sir.DerivedHandleType:
		return "shrRepOpaque[" + LowerGoType(prog, v, env) + "](\"<handler>\")"

	case *sir.NamedType:
		return emitNamedTypeRepExpr(prog, v, env, selfDecl)

	default:
		return "shrRepUnit"
	}
}

func isDirectSelfRef(v *sir.NamedType, selfDecl *sir.TypeDeclInfo) bool {
	if selfDecl == nil || v == nil {
		return false
	}
	if v.Module != selfDecl.Module || v.Name != selfDecl.Name {
		return false
	}
	dataParams := declDataTypeParams(selfDecl)
	if len(v.Args) != len(dataParams) {
		return false
	}
	for i, p := range dataParams {
		tp, ok := sir.Prune(v.Args[i]).(*sir.TypeParamType)
		if !ok || tp.Name != p.Name {
			return false
		}
	}
	return true
}

func declDataTypeParams(td *sir.TypeDeclInfo) []*sir.TypeParamInfo {
	if td == nil || len(td.TypeParams) == 0 {
		return nil
	}
	var out []*sir.TypeParamInfo
	for _, tp := range td.TypeParams {
		if tp != nil && !tp.IsEffectRow {
			out = append(out, tp)
		}
	}
	return out
}

func emitNamedTypeRepExpr(prog *sir.Program, v *sir.NamedType, env TypeEnv, selfDecl *sir.TypeDeclInfo) string {
	// Prelude built-ins (Module == "").
	if v.Module == "" {
		switch v.Name {
		case "Unit":
			return "shrRepUnit"
		case "Bool":
			return "shrRepBool"
		case "Int32":
			return "shrRepI32"
		case "Int64":
			return "shrRepI64"
		case "Float64":
			return "shrRepF64"
		case "String":
			return "shrRepString"
		case "Bytes":
			return "shrRepBytes"
		case "List":
			if len(v.Args) == 1 {
				return "shrRepList(" + emitTypeRepExprWithSelf(prog, v.Args[0], env, selfDecl) + ")"
			}
		case "Map":
			if len(v.Args) == 2 {
				return "shrRepMap(" +
					emitTypeRepExprWithSelf(prog, v.Args[0], env, selfDecl) + ", " +
					emitTypeRepExprWithSelf(prog, v.Args[1], env, selfDecl) + ")"
			}
		case "MapEntry":
			if len(v.Args) == 2 {
				return "shrRepMapEntry(" +
					emitTypeRepExprWithSelf(prog, v.Args[0], env, selfDecl) + ", " +
					emitTypeRepExprWithSelf(prog, v.Args[1], env, selfDecl) + ")"
			}
		case "Set":
			if len(v.Args) == 1 {
				return "shrRepSet(" + emitTypeRepExprWithSelf(prog, v.Args[0], env, selfDecl) + ")"
			}
		case "Option":
			if len(v.Args) == 1 {
				return "shrRepOption(" + emitTypeRepExprWithSelf(prog, v.Args[0], env, selfDecl) + ")"
			}
		case "Result":
			if len(v.Args) == 2 {
				return "shrRepResult(" +
					emitTypeRepExprWithSelf(prog, v.Args[0], env, selfDecl) + ", " +
					emitTypeRepExprWithSelf(prog, v.Args[1], env, selfDecl) + ")"
			}
		case "Range":
			if len(v.Args) == 1 {
				elem, _ := resolveTypeParam(v.Args[0], env)
				if pt, ok := elem.(*sir.PrimType); ok && pt.Kind == sir.PrimInt64 {
					return "shrRepRangeI64"
				}
				return "shrRepRangeI32"
			}
		case "Task":
			if len(v.Args) == 1 {
				return "shrRepOpaque[" + LowerGoType(prog, v, env) + "](\"<task>\")"
			}
		}
	}

	// Standard HTTP runtime types.
	if v.Module == "std.net.http" {
		switch v.Name {
		case "HttpRequest":
			return "shrRepHttpRequest"
		case "HttpResponse":
			return "shrRepHttpResponse"
		case "HttpServer":
			return "shrRepHttpServer"
		}
	}

	kind := v.Kind
	if td := LookupTypeDecl(prog, v.Module, v.Name); td != nil {
		kind = td.Kind
	}

	switch kind {
	case sir.SymActor:
		return "shrRepOpaque[" + LowerGoType(prog, v, env) + "](" + strconv.Quote("<actor "+v.Name+">") + ")"
	case sir.SymEffect:
		return "shrRepOpaque[" + LowerGoType(prog, v, env) + "](" + strconv.Quote("<effect "+v.Name+">") + ")"
	case sir.SymInterface:
		return "shrRepOpaque[" + LowerGoType(prog, v, env) + "](" + strconv.Quote("<interface "+v.Name+">") + ")"
	}

	// Direct self-reference inside EmitNominalTypeRepDecl ties the pointer knot!
	if isDirectSelfRef(v, selfDecl) {
		return "rep"
	}

	fnName := MangleTypeRepFn(v.Module, v.Name)
	if len(v.Args) == 0 {
		return fnName + "()"
	}

	var goArgs, repArgs strings.Builder
	for i, arg := range v.Args {
		if i > 0 {
			goArgs.WriteString(", ")
			repArgs.WriteString(", ")
		}
		goArgs.WriteString(LowerGoType(prog, arg, env))
		repArgs.WriteString(emitTypeRepExprWithSelf(prog, arg, env, selfDecl))
	}
	return fnName + "[" + goArgs.String() + "](" + repArgs.String() + ")"
}

// canEverSatisfyOrd reports whether td can satisfy Ord for at least one
// instantiation of its generic type parameters (treating unbound type params
// optimistically as potentially Ord, while rejecting concrete Float64, Map,
// Set, Task, Fn, Actor, Effect, Interface).
func canEverSatisfyOrd(prog *sir.Program, td *sir.TypeDeclInfo) bool {
	if td == nil {
		return false
	}
	visited := make(map[string]bool)
	return typeDeclCanOrd(prog, td, visited)
}

func typeDeclCanOrd(prog *sir.Program, td *sir.TypeDeclInfo, visited map[string]bool) bool {
	if td == nil {
		return false
	}
	key := td.Module + "." + td.Name
	if visited[key] {
		return true
	}
	visited[key] = true

	switch td.Kind {
	case sir.SymStruct:
		for _, f := range td.Fields {
			if !typeCanOrd(prog, f.Type, visited) {
				return false
			}
		}
		return true
	case sir.SymEnum:
		for _, vr := range td.Variants {
			for _, pt := range vr.Payload {
				if !typeCanOrd(prog, pt, visited) {
					return false
				}
			}
		}
		return true
	case sir.SymTypeWrapper:
		return typeCanOrd(prog, td.InnerType, visited)
	default:
		return false
	}
}

func typeCanOrd(prog *sir.Program, t sir.Type, visited map[string]bool) bool {
	if t == nil {
		return true
	}
	switch v := sir.Prune(t).(type) {
	case *sir.PrimType:
		return v.Kind != sir.PrimFloat64
	case *sir.TypeParamType:
		return true
	case *sir.FnType, *sir.DerivedHandleType, *sir.ErrorType, *sir.InferVar:
		return false
	case *sir.NamedType:
		if v.Module == "" && (v.Name == "Task" || v.Name == "Map" || v.Name == "Set") {
			return false
		}
		if v.Kind == sir.SymActor || v.Kind == sir.SymEffect || v.Kind == sir.SymInterface {
			return false
		}
		for _, arg := range v.Args {
			if !typeCanOrd(prog, arg, visited) {
				return false
			}
		}
		if td := LookupTypeDecl(prog, v.Module, v.Name); td != nil {
			if td.Kind == sir.SymActor || td.Kind == sir.SymEffect || td.Kind == sir.SymInterface {
				return false
			}
			return typeDeclCanOrd(prog, td, visited)
		}
		return true
	default:
		return false
	}
}

// nominalDeclGoType constructs the Go type name (with generic type params if any)
// for a nominal struct, enum, or refined type wrapper declaration.
func nominalDeclGoType(td *sir.TypeDeclInfo) string {
	var base string
	switch td.Kind {
	case sir.SymStruct:
		base = MangleStruct(td.Module, td.Name)
	case sir.SymEnum:
		base = MangleEnum(td.Module, td.Name)
	case sir.SymTypeWrapper:
		base = MangleTypeWrapper(td.Module, td.Name)
	default:
		base = MangleStruct(td.Module, td.Name)
	}
	dataParams := declDataTypeParams(td)
	if len(dataParams) == 0 {
		return base
	}
	var b strings.Builder
	b.WriteString(base)
	b.WriteByte('[')
	for i, tp := range dataParams {
		if i > 0 {
			b.WriteString(", ")
		}
		b.WriteString(MangleTypeParam(tp.Name))
	}
	b.WriteByte(']')
	return b.String()
}

// EmitNominalTypeRepDecl emits the Go `*shrTypeRep[T]` constructor function
// for a nominal `struct`, `enum`, or refined `type` wrapper declaration using
// pointer knot-tying (`rep := &shrTypeRep[NominalType]{}`).
//
// Child field/payload reps are evaluated lazily inside `rep.eq`, `rep.cmp`, and
// `rep.str` with exact self-references bound directly to `rep`, guaranteeing
// O(1) constructor termination for direct, mutual, and polymorphic recursion.
func EmitNominalTypeRepDecl(prog *sir.Program, td *sir.TypeDeclInfo) string {
	if td == nil {
		return ""
	}
	if td.Kind != sir.SymStruct && td.Kind != sir.SymEnum && td.Kind != sir.SymTypeWrapper {
		return ""
	}

	fnName := MangleTypeRepFn(td.Module, td.Name)
	dataParams := declDataTypeParams(td)
	nomGoType := nominalDeclGoType(td)

	var header strings.Builder
	header.WriteString("func ")
	header.WriteString(fnName)
	if len(dataParams) > 0 {
		header.WriteByte('[')
		for i, tp := range dataParams {
			if i > 0 {
				header.WriteString(", ")
			}
			header.WriteString(MangleTypeParam(tp.Name))
			header.WriteString(" any")
		}
		header.WriteByte(']')
	}
	header.WriteByte('(')
	for i, tp := range dataParams {
		if i > 0 {
			header.WriteString(", ")
		}
		header.WriteString(MangleTypeRepParam(tp.Name))
		header.WriteString(" *shrTypeRep[")
		header.WriteString(MangleTypeParam(tp.Name))
		header.WriteByte(']')
	}
	header.WriteString(") *shrTypeRep[")
	header.WriteString(nomGoType)
	header.WriteString("] {\n")

	var b strings.Builder
	b.WriteString(header.String())
	b.WriteString("\trep := &shrTypeRep[")
	b.WriteString(nomGoType)
	b.WriteString("]{}\n")

	ordEnabled := canEverSatisfyOrd(prog, td)

	switch td.Kind {
	case sir.SymStruct:
		emitStructTypeRepBody(&b, prog, td, nomGoType, ordEnabled)
	case sir.SymEnum:
		emitEnumTypeRepBody(&b, prog, td, nomGoType, ordEnabled)
	case sir.SymTypeWrapper:
		emitTypeWrapperTypeRepBody(&b, prog, td, nomGoType, ordEnabled)
	}

	b.WriteString("\treturn rep\n}\n")
	return b.String()
}

func emitStructTypeRepBody(b *strings.Builder, prog *sir.Program, td *sir.TypeDeclInfo, nomGoType string, ordEnabled bool) {
	// eq
	if len(td.Fields) == 0 {
		b.WriteString("\trep.eq = func(" + nomGoType + ", " + nomGoType + ") bool { return true }\n")
	} else {
		b.WriteString("\trep.eq = func(a, b " + nomGoType + ") bool {\n")
		for _, f := range td.Fields {
			fGo := MangleField(f.Name)
			fRep := emitTypeRepExprWithSelf(prog, f.Type, TypeEnv{}, td)
			b.WriteString("\t\tif !" + fRep + ".eq(a." + fGo + ", b." + fGo + ") {\n\t\t\treturn false\n\t\t}\n")
		}
		b.WriteString("\t\treturn true\n\t}\n")
	}

	// cmp
	if !ordEnabled || len(td.Fields) == 0 {
		b.WriteString("\trep.cmp = func(" + nomGoType + ", " + nomGoType + ") int { return 0 }\n")
	} else {
		b.WriteString("\trep.cmp = func(a, b " + nomGoType + ") int {\n")
		for _, f := range td.Fields {
			fGo := MangleField(f.Name)
			fRep := emitTypeRepExprWithSelf(prog, f.Type, TypeEnv{}, td)
			b.WriteString("\t\tif _c := " + fRep + ".cmp(a." + fGo + ", b." + fGo + "); _c != 0 {\n\t\t\treturn _c\n\t\t}\n")
		}
		b.WriteString("\t\treturn 0\n\t}\n")
	}

	// str (exact interp format: `Name { f0: v0, f1: v1 }`, or `Name {  }` for 0 fields)
	if len(td.Fields) == 0 {
		b.WriteString("\trep.str = func(" + nomGoType + ") string { return " + strconv.Quote(td.Name+" {  }") + " }\n")
	} else {
		b.WriteString("\trep.str = func(a " + nomGoType + ") string {\n\t\treturn ")
		b.WriteString(strconv.Quote(td.Name + " { "))
		for i, f := range td.Fields {
			fGo := MangleField(f.Name)
			fRep := emitTypeRepExprWithSelf(prog, f.Type, TypeEnv{}, td)
			prefix := f.Name + ": "
			if i > 0 {
				prefix = ", " + prefix
			}
			b.WriteString(" + " + strconv.Quote(prefix) + " + " + fRep + ".str(a." + fGo + ")")
		}
		b.WriteString(" + " + strconv.Quote(" }") + "\n\t}\n")
	}

	// hash
	if len(td.Fields) == 0 {
		b.WriteString("\trep.hash = func(_h *shrHasher, _ " + nomGoType + ") { _h.writeByte(0) }\n")
	} else {
		b.WriteString("\trep.hash = func(_h *shrHasher, a " + nomGoType + ") {\n")
		for _, f := range td.Fields {
			fGo := MangleField(f.Name)
			fRep := emitTypeRepExprWithSelf(prog, f.Type, TypeEnv{}, td)
			b.WriteString("\t\t" + fRep + ".hash(_h, a." + fGo + ")\n")
		}
		b.WriteString("\t}\n")
	}
}

func emitEnumTypeRepBody(b *strings.Builder, prog *sir.Program, td *sir.TypeDeclInfo, nomGoType string, ordEnabled bool) {
	// eq
	if len(td.Variants) == 0 {
		b.WriteString("\trep.eq = func(a, b " + nomGoType + ") bool { return a.tag == b.tag }\n")
	} else {
		b.WriteString("\trep.eq = func(a, b " + nomGoType + ") bool {\n")
		b.WriteString("\t\tif a.tag != b.tag {\n\t\t\treturn false\n\t\t}\n")
		b.WriteString("\t\tswitch a.tag {\n")
		for k, vr := range td.Variants {
			fmt.Fprintf(b, "\t\tcase %d:\n", k)
			if len(vr.Payload) == 0 {
				b.WriteString("\t\t\treturn true\n")
				continue
			}
			vf := EnumVariantFieldName(k)
			b.WriteString("\t\t\tif a." + vf + " == nil || b." + vf + " == nil {\n\t\t\t\treturn a." + vf + " == b." + vf + "\n\t\t\t}\n")
			for pi, pt := range vr.Payload {
				pf := EnumPayloadFieldName(pi)
				pRep := emitTypeRepExprWithSelf(prog, pt, TypeEnv{}, td)
				b.WriteString("\t\t\tif !" + pRep + ".eq(a." + vf + "." + pf + ", b." + vf + "." + pf + ") {\n\t\t\t\treturn false\n\t\t\t}\n")
			}
			b.WriteString("\t\t\treturn true\n")
		}
		b.WriteString("\t\tdefault:\n\t\t\treturn false\n\t\t}\n\t}\n")
	}

	// cmp
	if !ordEnabled || len(td.Variants) == 0 {
		b.WriteString("\trep.cmp = func(" + nomGoType + ", " + nomGoType + ") int { return 0 }\n")
	} else {
		b.WriteString("\trep.cmp = func(a, b " + nomGoType + ") int {\n")
		b.WriteString("\t\tif a.tag < b.tag {\n\t\t\treturn -1\n\t\t}\n")
		b.WriteString("\t\tif a.tag > b.tag {\n\t\t\treturn 1\n\t\t}\n")
		b.WriteString("\t\tswitch a.tag {\n")
		for k, vr := range td.Variants {
			fmt.Fprintf(b, "\t\tcase %d:\n", k)
			if len(vr.Payload) == 0 {
				b.WriteString("\t\t\treturn 0\n")
				continue
			}
			vf := EnumVariantFieldName(k)
			b.WriteString("\t\t\tif a." + vf + " == nil || b." + vf + " == nil {\n")
			b.WriteString("\t\t\t\tif a." + vf + " == b." + vf + " {\n\t\t\t\t\treturn 0\n\t\t\t\t}\n")
			b.WriteString("\t\t\t\tif a." + vf + " == nil {\n\t\t\t\t\treturn -1\n\t\t\t\t}\n")
			b.WriteString("\t\t\t\treturn 1\n\t\t\t}\n")
			for pi, pt := range vr.Payload {
				pf := EnumPayloadFieldName(pi)
				pRep := emitTypeRepExprWithSelf(prog, pt, TypeEnv{}, td)
				b.WriteString("\t\t\tif _c := " + pRep + ".cmp(a." + vf + "." + pf + ", b." + vf + "." + pf + "); _c != 0 {\n\t\t\t\treturn _c\n\t\t\t}\n")
			}
			b.WriteString("\t\t\treturn 0\n")
		}
		b.WriteString("\t\tdefault:\n\t\t\treturn 0\n\t\t}\n\t}\n")
	}

	// str (exact interp format: `Variant` or `Variant(p0, p1)`)
	if len(td.Variants) == 0 {
		b.WriteString("\trep.str = func(" + nomGoType + ") string { return \"<invalid enum>\" }\n")
	} else {
		b.WriteString("\trep.str = func(a " + nomGoType + ") string {\n")
		b.WriteString("\t\tswitch a.tag {\n")
		for k, vr := range td.Variants {
			fmt.Fprintf(b, "\t\tcase %d:\n", k)
			if len(vr.Payload) == 0 {
				b.WriteString("\t\t\treturn " + strconv.Quote(vr.Name) + "\n")
				continue
			}
			vf := EnumVariantFieldName(k)
			b.WriteString("\t\t\tif a." + vf + " == nil {\n\t\t\t\treturn " + strconv.Quote(vr.Name+"(<nil>)") + "\n\t\t\t}\n")
			b.WriteString("\t\t\treturn " + strconv.Quote(vr.Name+"("))
			for pi, pt := range vr.Payload {
				pf := EnumPayloadFieldName(pi)
				pRep := emitTypeRepExprWithSelf(prog, pt, TypeEnv{}, td)
				if pi > 0 {
					b.WriteString(" + \", \"")
				}
				b.WriteString(" + " + pRep + ".str(a." + vf + "." + pf + ")")
			}
			b.WriteString(" + \")\"\n")
		}
		b.WriteString("\t\tdefault:\n\t\t\treturn \"<invalid enum>\"\n\t\t}\n\t}\n")
	}

	// hash
	if len(td.Variants) == 0 {
		b.WriteString("\trep.hash = func(_h *shrHasher, a " + nomGoType + ") { _h.writeUint32(uint32(a.tag)) }\n")
	} else {
		b.WriteString("\trep.hash = func(_h *shrHasher, a " + nomGoType + ") {\n")
		b.WriteString("\t\t_h.writeUint32(uint32(a.tag))\n")
		b.WriteString("\t\tswitch a.tag {\n")
		for k, vr := range td.Variants {
			if len(vr.Payload) == 0 {
				continue
			}
			fmt.Fprintf(b, "\t\tcase %d:\n", k)
			vf := EnumVariantFieldName(k)
			b.WriteString("\t\t\tif a." + vf + " != nil {\n")
			for pi, pt := range vr.Payload {
				pf := EnumPayloadFieldName(pi)
				pRep := emitTypeRepExprWithSelf(prog, pt, TypeEnv{}, td)
				b.WriteString("\t\t\t\t" + pRep + ".hash(_h, a." + vf + "." + pf + ")\n")
			}
			b.WriteString("\t\t\t}\n")
		}
		b.WriteString("\t\t}\n\t}\n")
	}
}

func emitTypeWrapperTypeRepBody(b *strings.Builder, prog *sir.Program, td *sir.TypeDeclInfo, nomGoType string, ordEnabled bool) {
	innerRep := emitTypeRepExprWithSelf(prog, td.InnerType, TypeEnv{}, td)
	b.WriteString("\trep.eq = func(a, b " + nomGoType + ") bool {\n")
	b.WriteString("\t\treturn " + innerRep + ".eq(a.inner, b.inner)\n")
	b.WriteString("\t}\n")
	if !ordEnabled {
		b.WriteString("\trep.cmp = func(" + nomGoType + ", " + nomGoType + ") int { return 0 }\n")
	} else {
		b.WriteString("\trep.cmp = func(a, b " + nomGoType + ") int {\n")
		b.WriteString("\t\treturn " + innerRep + ".cmp(a.inner, b.inner)\n")
		b.WriteString("\t}\n")
	}
	b.WriteString("\trep.str = func(a " + nomGoType + ") string {\n")
	b.WriteString("\t\treturn " + strconv.Quote(td.Name+"(") + " + " + innerRep + ".str(a.inner) + \")\"\n")
	b.WriteString("\t}\n")
	b.WriteString("\trep.hash = func(_h *shrHasher, a " + nomGoType + ") {\n")
	b.WriteString("\t\t" + innerRep + ".hash(_h, a.inner)\n")
	b.WriteString("\t}\n")
}
