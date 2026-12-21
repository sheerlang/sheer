package codegen

import (
	"fmt"
	"strconv"
	"strings"
)

const hexDigits = "0123456789abcdef"

// MangleIdent encodes a single Sheer identifier segment using a bijective
// 3-symbol prefix code over ASCII identifier characters (`[A-Za-z0-9_]`):
//
//   - ASCII alphanumeric `[A-Za-z0-9]` is preserved verbatim.
//   - Literal `_` is escaped as `_1`.
//   - Any unexpected non-alphanumeric byte `b` is hex-escaped as `_xHH_`.
//
// Because `_0` and `_2` can never appear in the output of MangleIdent,
// ManglePath (`_0` separator) and MangleJoin (`_2` separator) form a strictly
// injective prefix-free encoding across all module paths and symbol tuples.
func MangleIdent(seg string) string {
	var b strings.Builder
	b.Grow(len(seg))
	for i := 0; i < len(seg); i++ {
		c := seg[i]
		switch {
		case (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9'):
			b.WriteByte(c)
		case c == '_':
			b.WriteString("_1")
		default:
			b.WriteString("_x")
			b.WriteByte(hexDigits[c>>4])
			b.WriteByte(hexDigits[c&0x0f])
			b.WriteByte('_')
		}
	}
	return b.String()
}

// ManglePath encodes a dot-separated Sheer module path (e.g. `app.order_service`)
// by mangling each segment with MangleIdent and joining segments with `_0`.
// For example, `A._b` -> `A_0_1b` and `A_.b` -> `A_1_0b`.
func ManglePath(modPath string) string {
	if modPath == "" {
		return ""
	}
	segs := strings.Split(modPath, ".")
	var b strings.Builder
	for i, seg := range segs {
		if i > 0 {
			b.WriteString("_0")
		}
		b.WriteString(MangleIdent(seg))
	}
	return b.String()
}

// MangleJoin joins already-mangled components with the composite tuple separator `_2`.
func MangleJoin(parts ...string) string {
	return strings.Join(parts, "_2")
}

// Disjoint namespace manglers. Every generated symbol uses a distinct `shr<Tag>_`
// prefix so emitted Go declarations never collide across namespaces, with Go
// keywords/predeclared identifiers, or with `shrRuntime*` helpers.

// MangleStruct mangles a nominal `struct` declaration `(modPath, name)`.
func MangleStruct(modPath, name string) string {
	return "shrS_" + MangleJoin(ManglePath(modPath), MangleIdent(name))
}

// MangleEnum mangles a nominal `enum` declaration `(modPath, name)`.
func MangleEnum(modPath, name string) string {
	return "shrE_" + MangleJoin(ManglePath(modPath), MangleIdent(name))
}

// MangleTypeWrapper mangles a refined `type` wrapper declaration `(modPath, name)`.
func MangleTypeWrapper(modPath, name string) string {
	return "shrW_" + MangleJoin(ManglePath(modPath), MangleIdent(name))
}

// MangleActor mangles an `actor` declaration `(modPath, name)`.
func MangleActor(modPath, name string) string {
	return "shrA_" + MangleJoin(ManglePath(modPath), MangleIdent(name))
}

// MangleEffect mangles an `effect` interface declaration `(modPath, name)`.
func MangleEffect(modPath, name string) string {
	return "shrX_" + MangleJoin(ManglePath(modPath), MangleIdent(name))
}

// MangleIface mangles a pure `interface` declaration `(modPath, name)`.
func MangleIface(modPath, name string) string {
	return "shrI_" + MangleJoin(ManglePath(modPath), MangleIdent(name))
}

// MangleHandler mangles an effect/interface handler adapter struct for
// `impl Target for ForType`.
func MangleHandler(targetMod, targetName, forTypeMod, forTypeName string) string {
	return "shrH_" + MangleJoin(
		ManglePath(targetMod),
		MangleIdent(targetName),
		ManglePath(forTypeMod),
		MangleIdent(forTypeName),
	)
}

// MangleFn mangles a top-level function declaration `(modPath, name)`.
func MangleFn(modPath, name string) string {
	return "shrF_" + MangleJoin(ManglePath(modPath), MangleIdent(name))
}

// MangleAssocFn mangles a type-associated function `(modPath, typeName, fnName)`.
func MangleAssocFn(modPath, typeName, fnName string) string {
	return "shrZ_" + MangleJoin(ManglePath(modPath), MangleIdent(typeName), MangleIdent(fnName))
}

// MangleMethod mangles a value or actor method `(modPath, typeName, methodName)`.
func MangleMethod(modPath, typeName, methodName string) string {
	return "shrM_" + MangleJoin(ManglePath(modPath), MangleIdent(typeName), MangleIdent(methodName))
}

// MangleImplFn mangles a concrete `impl Target for ForType` method function.
func MangleImplFn(targetMod, targetName, forTypeMod, forTypeName, methodName string) string {
	return "shrQ_" + MangleJoin(
		ManglePath(targetMod),
		MangleIdent(targetName),
		ManglePath(forTypeMod),
		MangleIdent(forTypeName),
		MangleIdent(methodName),
	)
}

// MangleConst mangles a module-level `const` declaration `(modPath, name)`.
func MangleConst(modPath, name string) string {
	return "shrC_" + MangleJoin(ManglePath(modPath), MangleIdent(name))
}

// MangleField mangles a struct/actor field name.
func MangleField(name string) string {
	return "shrD_" + MangleIdent(name)
}

// MangleLocal mangles a local variable or parameter `(name, slotID)`.
func MangleLocal(name string, slotID int) string {
	return "shrL_" + MangleJoin(MangleIdent(name), MangleIdent(strconv.Itoa(slotID)))
}

// MangleRowVar mangles an effect row type parameter `<effects Name>`.
func MangleRowVar(name string) string {
	return "shrR_" + MangleIdent(name)
}

// MangleTypeParam mangles a generic data type parameter `<T>`.
func MangleTypeParam(name string) string {
	return "shrT_" + MangleIdent(name)
}

// MangleOp mangles an effect or interface operation method name on a Go interface.
func MangleOp(name string) string {
	return "shrO_" + MangleIdent(name)
}

// MangleEnumVariant mangles an enum variant tag or constructor helper.
func MangleEnumVariant(modPath, enumName, variantName string) string {
	return "shrV_" + MangleJoin(ManglePath(modPath), MangleIdent(enumName), MangleIdent(variantName))
}

// MangleEnumPayloadType mangles the pointer-allocated payload struct type for
// a nominal enum variant with one or more payload fields.
func MangleEnumPayloadType(modPath, enumName, variantName string) string {
	return "shrVP_" + MangleJoin(ManglePath(modPath), MangleIdent(enumName), MangleIdent(variantName))
}

// EnumVariantFieldName returns the canonical Go pointer field name (`v<k>`) on
// an emitted enum struct for declaration-order variant index `variantIdx`.
func EnumVariantFieldName(variantIdx int) string {
	return "v" + strconv.Itoa(variantIdx)
}

// EnumPayloadFieldName returns the canonical Go field name (`p<k>`) on an
// emitted enum variant payload struct for 0-based payload index `payloadIdx`.
func EnumPayloadFieldName(payloadIdx int) string {
	return "p" + strconv.Itoa(payloadIdx)
}

// MangleHandlerIdx mangles an indexed effect/interface handler adapter struct
// for `prog.Impls[idx]` so specialized concrete impls (e.g. `Box<Int32>` vs
// `Box<String>`) never collide.
func MangleHandlerIdx(idx int) string {
	return "shrHI_" + strconv.Itoa(idx)
}

// MangleImplFnIdx mangles an indexed concrete impl method function for
// `prog.Impls[idx]` and `methodName`.
func MangleImplFnIdx(idx int, methodName string) string {
	return "shrQI_" + MangleJoin(strconv.Itoa(idx), MangleIdent(methodName))
}

// MangleImplDictIdx mangles an indexed pure interface dictionary constructor or
// value for `prog.Impls[idx]`.
func MangleImplDictIdx(idx int) string {
	return "shrDI_" + strconv.Itoa(idx)
}

// MangleTypeRepFn mangles the `*shrTypeRep[T]` constructor function for a
// nominal struct, enum, or refined type wrapper `(modPath, name)`.
func MangleTypeRepFn(modPath, name string) string {
	return "shrRep_" + MangleJoin(ManglePath(modPath), MangleIdent(name))
}

// MangleTypeRepParam mangles the `*shrTypeRep[T]` parameter name passed for a
// generic type parameter `<T>`.
func MangleTypeRepParam(name string) string {
	return "_tr_" + MangleIdent(name)
}

// MangleWitnessParam mangles the interface dictionary parameter name passed for
// bound index `boundIdx` on generic type parameter `typeParam`.
func MangleWitnessParam(typeParam string, boundIdx int) string {
	return "_w_" + MangleJoin(MangleIdent(typeParam), strconv.Itoa(boundIdx))
}

// MangleOpRowParam mangles the erased `any` evidence parameter name for an
// effect operation's op-level `<effects R>` row parameter.
func MangleOpRowParam(rowVar string) string {
	return "_ev_" + MangleIdent(rowVar)
}

// MangleAdaptHelper mangles a memoized nominal value-adapter helper function.
func MangleAdaptHelper(id int) string {
	return "shrAdapt_" + strconv.Itoa(id)
}

const maxModuleFileSlugLen = 48

// ModuleFileName produces a deterministic, cross-platform-safe Go filename for
// module index `index` and Sheer module path `modPath`:
//
//	m%04d_<sanitized>_shr.go
//
// The `_shr.go` suffix ensures the Go toolchain NEVER interprets a generated
// file as a `_test.go` file or an OS/architecture build-constrained file
// (`_linux.go`, `_windows.go`, `_amd64.go`, etc.), while the `m%04d_` index
// prefix guarantees zero case-insensitive collisions on Windows/macOS.
func ModuleFileName(index int, modPath string) string {
	if index < 0 {
		index = 0
	}
	var b strings.Builder
	b.Grow(len(modPath))
	lastUnderscore := false
	for i := 0; i < len(modPath); i++ {
		c := modPath[i]
		switch {
		case c >= 'A' && c <= 'Z':
			b.WriteByte(c + ('a' - 'A'))
			lastUnderscore = false
		case (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9'):
			b.WriteByte(c)
			lastUnderscore = false
		default:
			if b.Len() > 0 && !lastUnderscore {
				b.WriteByte('_')
				lastUnderscore = true
			}
		}
		if b.Len() >= maxModuleFileSlugLen {
			break
		}
	}
	slug := strings.Trim(b.String(), "_")
	if slug == "" {
		slug = "mod"
	}
	return fmt.Sprintf("m%04d_%s_shr.go", index, slug)
}

// GoModContent emits a deterministic LF-only `go.mod` targeting Go 1.24.
func GoModContent(moduleName string) []byte {
	name := strings.TrimSpace(moduleName)
	name = strings.ReplaceAll(name, "\r", "")
	name = strings.ReplaceAll(name, "\n", "")
	if name == "" {
		name = DefaultModuleName
	}
	return []byte("module " + name + "\n\ngo 1.24\n")
}
