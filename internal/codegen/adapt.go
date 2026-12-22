package codegen

import (
	"fmt"
	"go/token"
	"slices"
	"strconv"
	"strings"

	"github.com/sheerlang/sheer/internal/sir"
)

// AdapterGen lowers Go-representation-keyed value adaptations (`AdaptExpr`)
// and evidence repacking (`RepackEv`), accumulating any memoized recursive
// nominal struct/enum adapter helpers in strictly deterministic order.
type AdapterGen struct {
	prog        *sir.Program
	nextTemp    int
	nextAdapt   int
	helperByKey map[string]string
	helperDecls []string
}

// NewAdapterGen constructs a new AdapterGen bound to prog.
func NewAdapterGen(prog *sir.Program) *AdapterGen {
	return &AdapterGen{
		prog:        prog,
		helperByKey: make(map[string]string),
	}
}

// HelperDecls returns all memoized nominal adapter helper function declarations
// generated so far in deterministic allocation order.
func (g *AdapterGen) HelperDecls() []string {
	out := make([]string, len(g.helperDecls))
	copy(out, g.helperDecls)
	return out
}

func (g *AdapterGen) freshTemp(prefix string) string {
	id := g.nextTemp
	g.nextTemp++
	return prefix + strconv.Itoa(id)
}

func isSimpleGoIdent(expr string) bool {
	return token.IsIdentifier(expr) && !token.IsKeyword(expr)
}

// AdaptExpr adapts a Go expression `expr` of type (srcType, srcEnv) to
// (dstType, dstEnv). When their lowered Go representation keys are identical,
// AdaptExpr returns (nil, expr, nil) with zero allocation.
func (g *AdapterGen) AdaptExpr(
	expr string,
	srcType sir.Type,
	srcEnv TypeEnv,
	dstType sir.Type,
	dstEnv TypeEnv,
) (stmts []string, resultExpr string, err error) {
	srcType, srcEnv = resolveTypeParam(srcType, srcEnv)
	dstType, dstEnv = resolveTypeParam(dstType, dstEnv)

	srcGo := LowerGoType(g.prog, srcType, srcEnv)
	dstGo := LowerGoType(g.prog, dstType, dstEnv)
	if srcGo == dstGo && typesHaveIdenticalRuntimeRep(g.prog, srcType, srcEnv, dstType, dstEnv) {
		return nil, expr, nil
	}

	// 1. FnType
	if srcFn, ok := srcType.(*sir.FnType); ok {
		dstFn, ok2 := dstType.(*sir.FnType)
		if !ok2 {
			return nil, "", fmt.Errorf("codegen: cannot adapt FnType %s to non-FnType %s", srcGo, dstGo)
		}
		return g.adaptFnExpr(expr, srcFn, srcEnv, dstFn, dstEnv)
	}

	// Named types (Prelude containers + user nominal structs, enums, refined type wrappers).
	srcNT, ok1 := srcType.(*sir.NamedType)
	dstNT, ok2 := dstType.(*sir.NamedType)
	if !ok1 || !ok2 {
		return nil, "", fmt.Errorf("codegen: cannot adapt %s (%T) to %s (%T)", srcGo, srcType, dstGo, dstType)
	}
	if srcNT.Module != dstNT.Module || srcNT.Name != dstNT.Name || len(srcNT.Args) != len(dstNT.Args) {
		return nil, "", fmt.Errorf("codegen: incompatible nominal types %s vs %s", srcNT.String(), dstNT.String())
	}

	// Built-in Prelude containers (Module == "").
	if srcNT.Module == "" {
		switch srcNT.Name {
		case "List":
			return g.adaptListExpr(expr, srcNT.Args[0], srcEnv, dstNT.Args[0], dstEnv)
		case "Option":
			return g.adaptOptionExpr(expr, srcNT.Args[0], srcEnv, dstNT.Args[0], dstEnv)
		case "Result":
			return g.adaptResultExpr(expr, srcNT.Args[0], srcNT.Args[1], srcEnv, dstNT.Args[0], dstNT.Args[1], dstEnv)
		case "Task":
			return g.adaptTaskExpr(expr, srcNT.Args[0], srcEnv, dstNT.Args[0], dstEnv)
		case "Map":
			return g.adaptMapExpr(expr, srcNT.Args[0], srcNT.Args[1], srcEnv, dstNT.Args[0], dstNT.Args[1], dstEnv)
		case "MapEntry":
			return g.adaptMapEntryExpr(expr, srcNT.Args[0], srcNT.Args[1], srcEnv, dstNT.Args[0], dstNT.Args[1], dstEnv)
		case "Set":
			return g.adaptSetExpr(expr, srcNT.Args[0], srcEnv, dstNT.Args[0], dstEnv)
		}
	}

	td := LookupTypeDecl(g.prog, srcNT.Module, srcNT.Name)
	if td == nil {
		return nil, "", fmt.Errorf("codegen: nominal type declaration %s.%s not found for adaptation", srcNT.Module, srcNT.Name)
	}

	switch td.Kind {
	case sir.SymStruct:
		return g.adaptNominalHelper(expr, td, srcNT, srcEnv, dstNT, dstEnv)
	case sir.SymEnum:
		return g.adaptNominalHelper(expr, td, srcNT, srcEnv, dstNT, dstEnv)
	case sir.SymTypeWrapper:
		return g.adaptTypeWrapperExpr(expr, td, srcNT, srcEnv, dstNT, dstEnv)
	default:
		return nil, "", fmt.Errorf("codegen: unsupported nominal kind %s for adaptation of %s", td.Kind, srcNT.String())
	}
}

func fnTypesHaveIdenticalRuntimeRep(prog *sir.Program, srcFn *sir.FnType, srcEnv TypeEnv, dstFn *sir.FnType, dstEnv TypeEnv) bool {
	if LowerEvType(srcFn.Effects, srcEnv) != LowerEvType(dstFn.Effects, dstEnv) {
		return false
	}
	if lowerUnboxedEvType(srcFn.Effects, srcEnv) != lowerUnboxedEvType(dstFn.Effects, dstEnv) {
		return false
	}
	if len(srcFn.Params) != len(dstFn.Params) {
		return false
	}
	for i := range srcFn.Params {
		if srcFn.Params[i].Mutable != dstFn.Params[i].Mutable {
			return false
		}
		if !typesHaveIdenticalRuntimeRep(prog, srcFn.Params[i].Type, srcEnv, dstFn.Params[i].Type, dstEnv) {
			return false
		}
	}
	return typesHaveIdenticalRuntimeRep(prog, srcFn.Return, srcEnv, dstFn.Return, dstEnv)
}

func typesHaveIdenticalRuntimeRep(prog *sir.Program, a sir.Type, aEnv TypeEnv, b sir.Type, bEnv TypeEnv) bool {
	a, aEnv = resolveTypeParam(a, aEnv)
	b, bEnv = resolveTypeParam(b, bEnv)
	if LowerGoType(prog, a, aEnv) != LowerGoType(prog, b, bEnv) {
		return false
	}
	switch va := a.(type) {
	case *sir.FnType:
		vb, ok := b.(*sir.FnType)
		if !ok {
			return false
		}
		return fnTypesHaveIdenticalRuntimeRep(prog, va, aEnv, vb, bEnv)
	case *sir.NamedType:
		if va.Kind == sir.SymEffect {
			if _, isDH := b.(*sir.DerivedHandleType); isDH {
				return true
			}
		}
		vb, ok := b.(*sir.NamedType)
		if !ok || len(va.Args) != len(vb.Args) {
			return false
		}
		for i := range va.Args {
			if !typesHaveIdenticalRuntimeRep(prog, va.Args[i], aEnv, vb.Args[i], bEnv) {
				return false
			}
		}
		return true
	case *sir.DerivedHandleType:
		if vb, ok := b.(*sir.NamedType); ok && vb.Kind == sir.SymEffect {
			return true
		}
		_, ok := b.(*sir.DerivedHandleType)
		return ok
	default:
		return true
	}
}

// 1. FnType adapter closure (NEVER increments _c.depth; copy-in/copy-out for mut params).
func (g *AdapterGen) adaptFnExpr(
	expr string,
	srcFn *sir.FnType,
	srcEnv TypeEnv,
	dstFn *sir.FnType,
	dstEnv TypeEnv,
) ([]string, string, error) {
	if len(srcFn.Params) != len(dstFn.Params) {
		return nil, "", fmt.Errorf("codegen: FnType arity mismatch (%d vs %d)", len(srcFn.Params), len(dstFn.Params))
	}

	var outerStmts []string
	fnVar := expr
	if !isSimpleGoIdent(fnVar) {
		fnVar = g.freshTemp("_fn")
		outerStmts = append(outerStmts, fnVar+" := "+expr)
	}

	dstEvGo := LowerEvType(dstFn.Effects, dstEnv)
	dstRetGo := LowerGoType(g.prog, dstFn.Return, dstEnv)

	ctxVar := g.freshTemp("_c")
	evVar := g.freshTemp("_ev")

	var sigParams strings.Builder
	sigParams.WriteString(ctxVar + " shrCtx, " + evVar + " ")
	sigParams.WriteString(dstEvGo)
	pVars := make([]string, len(dstFn.Params))
	for i, dp := range dstFn.Params {
		pv := g.freshTemp("_p")
		pVars[i] = pv
		sigParams.WriteString(", ")
		sigParams.WriteString(pv)
		sigParams.WriteByte(' ')
		if dp.Mutable {
			sigParams.WriteByte('*')
		}
		sigParams.WriteString(LowerGoType(g.prog, dp.Type, dstEnv))
	}

	var bodyStmts []string

	// Step 1: Evidence repacking (dstEv -> srcEv) via Opus B2 normative RepackEv.
	evStmts, srcEvExpr, err := g.RepackEv(evVar, dstFn.Effects, dstEnv, srcFn.Effects, srcEnv)
	if err != nil {
		return nil, "", err
	}
	bodyStmts = append(bodyStmts, evStmts...)

	// Step 2: Contravariant parameter adaptation (dstParam -> srcParam),
	// with copy-in/copy-out when Mutable && Go representations differ.
	type mutCopyOut struct {
		ptrVar  string
		local   string
		srcType sir.Type
		dstType sir.Type
	}
	var copyOuts []mutCopyOut
	callArgs := make([]string, 0, len(srcFn.Params)+2)
	callArgs = append(callArgs, ctxVar, srcEvExpr)

	for i := range srcFn.Params {
		sp := srcFn.Params[i]
		dp := dstFn.Params[i]
		pv := pVars[i]

		if sp.Mutable || dp.Mutable {
			if typesHaveIdenticalRuntimeRep(g.prog, dp.Type, dstEnv, sp.Type, srcEnv) {
				callArgs = append(callArgs, pv)
				continue
			}
			// Copy-in: adapt *pv from dst -> src into an addressable local variable.
			inStmts, inExpr, adaptErr := g.AdaptExpr("*"+pv, dp.Type, dstEnv, sp.Type, srcEnv)
			if adaptErr != nil {
				return nil, "", adaptErr
			}
			bodyStmts = append(bodyStmts, inStmts...)
			localVar := g.freshTemp("_mut")
			bodyStmts = append(bodyStmts, localVar+" := "+inExpr)
			callArgs = append(callArgs, "&"+localVar)
			copyOuts = append(copyOuts, mutCopyOut{
				ptrVar:  pv,
				local:   localVar,
				srcType: sp.Type,
				dstType: dp.Type,
			})
		} else {
			pStmts, argExpr, adaptErr := g.AdaptExpr(pv, dp.Type, dstEnv, sp.Type, srcEnv)
			if adaptErr != nil {
				return nil, "", adaptErr
			}
			bodyStmts = append(bodyStmts, pStmts...)
			callArgs = append(callArgs, argExpr)
		}
	}

	// Step 3: Invoke underlying function (no _c.enter — adapter is transparent to call depth).
	resVar := g.freshTemp("_res")
	bodyStmts = append(bodyStmts, resVar+" := "+fnVar+"("+strings.Join(callArgs, ", ")+")")

	// Step 4: Copy-out adapted mut parameters back to caller's pointer slots.
	for _, co := range copyOuts {
		outStmts, outExpr, adaptErr := g.AdaptExpr(co.local, co.srcType, srcEnv, co.dstType, dstEnv)
		if adaptErr != nil {
			return nil, "", adaptErr
		}
		bodyStmts = append(bodyStmts, outStmts...)
		bodyStmts = append(bodyStmts, "*"+co.ptrVar+" = "+outExpr)
	}

	// Step 5: Covariant return adaptation (srcRet -> dstRet).
	retStmts, retExpr, err := g.AdaptExpr(resVar, srcFn.Return, srcEnv, dstFn.Return, dstEnv)
	if err != nil {
		return nil, "", err
	}
	bodyStmts = append(bodyStmts, retStmts...)
	bodyStmts = append(bodyStmts, "return "+retExpr)

	var fnLit strings.Builder
	fnLit.WriteString("func(")
	fnLit.WriteString(sigParams.String())
	fnLit.WriteString(") ")
	fnLit.WriteString(dstRetGo)
	fnLit.WriteString(" {\n")
	for _, st := range bodyStmts {
		fnLit.WriteString("\t")
		fnLit.WriteString(strings.ReplaceAll(st, "\n", "\n\t"))
		fnLit.WriteByte('\n')
	}
	fnLit.WriteByte('}')

	return outerStmts, fnLit.String(), nil
}

// 2. List<T>
func (g *AdapterGen) adaptListExpr(expr string, srcElem sir.Type, srcEnv TypeEnv, dstElem sir.Type, dstEnv TypeEnv) ([]string, string, error) {
	dstElemGo := LowerGoType(g.prog, dstElem, dstEnv)
	srcVar := g.freshTemp("_lsrc")
	viewVar := g.freshTemp("_lview")
	outVar := g.freshTemp("_lout")
	idxVar := g.freshTemp("_li")
	elemVar := g.freshTemp("_le")

	eStmts, eExpr, err := g.AdaptExpr(elemVar, srcElem, srcEnv, dstElem, dstEnv)
	if err != nil {
		return nil, "", err
	}

	var loop strings.Builder
	loop.WriteString("for " + idxVar + ", " + elemVar + " := range " + viewVar + " {\n")
	for _, st := range eStmts {
		loop.WriteString("\t" + strings.ReplaceAll(st, "\n", "\n\t") + "\n")
	}
	loop.WriteString("\t" + outVar + "[" + idxVar + "] = " + eExpr + "\n}")

	stmts := []string{
		srcVar + " := " + expr,
		viewVar + " := " + srcVar + ".sliceView()",
		outVar + " := make([]" + dstElemGo + ", len(" + viewVar + "))",
		loop.String(),
	}
	return stmts, "shrListFromOwned[" + dstElemGo + "](" + outVar + ")", nil
}

// 3. Option<T> (pointer payload .val *T)
func (g *AdapterGen) adaptOptionExpr(expr string, srcElem sir.Type, srcEnv TypeEnv, dstElem sir.Type, dstEnv TypeEnv) ([]string, string, error) {
	dstElemGo := LowerGoType(g.prog, dstElem, dstEnv)
	srcVar := g.freshTemp("_osrc")
	outVar := g.freshTemp("_oout")

	eStmts, eExpr, err := g.AdaptExpr("*"+srcVar+".val", srcElem, srcEnv, dstElem, dstEnv)
	if err != nil {
		return nil, "", err
	}

	var branch strings.Builder
	branch.WriteString("if " + srcVar + ".val == nil {\n")
	branch.WriteString("\t" + outVar + " = shrNone[" + dstElemGo + "]()\n")
	branch.WriteString("} else {\n")
	for _, st := range eStmts {
		branch.WriteString("\t" + strings.ReplaceAll(st, "\n", "\n\t") + "\n")
	}
	branch.WriteString("\t" + outVar + " = shrSome[" + dstElemGo + "](" + eExpr + ")\n}")

	stmts := []string{
		srcVar + " := " + expr,
		"var " + outVar + " shrOption[" + dstElemGo + "]",
		branch.String(),
	}
	return stmts, outVar, nil
}

// 4. Result<T, E> (pointer payloads .ok *T, .err *E)
func (g *AdapterGen) adaptResultExpr(
	expr string,
	srcOk, srcErr sir.Type,
	srcEnv TypeEnv,
	dstOk, dstErr sir.Type,
	dstEnv TypeEnv,
) ([]string, string, error) {
	dstOkGo := LowerGoType(g.prog, dstOk, dstEnv)
	dstErrGo := LowerGoType(g.prog, dstErr, dstEnv)
	srcVar := g.freshTemp("_rsrc")
	outVar := g.freshTemp("_rout")

	okStmts, okExpr, err := g.AdaptExpr("*"+srcVar+".ok", srcOk, srcEnv, dstOk, dstEnv)
	if err != nil {
		return nil, "", err
	}
	errStmts, errExpr, err := g.AdaptExpr("*"+srcVar+".err", srcErr, srcEnv, dstErr, dstEnv)
	if err != nil {
		return nil, "", err
	}

	var branch strings.Builder
	branch.WriteString("if " + srcVar + ".isOk {\n")
	for _, st := range okStmts {
		branch.WriteString("\t" + strings.ReplaceAll(st, "\n", "\n\t") + "\n")
	}
	branch.WriteString("\t" + outVar + " = shrOk[" + dstOkGo + ", " + dstErrGo + "](" + okExpr + ")\n")
	branch.WriteString("} else {\n")
	for _, st := range errStmts {
		branch.WriteString("\t" + strings.ReplaceAll(st, "\n", "\n\t") + "\n")
	}
	branch.WriteString("\t" + outVar + " = shrErr[" + dstOkGo + ", " + dstErrGo + "](" + errExpr + ")\n}")

	stmts := []string{
		srcVar + " := " + expr,
		"var " + outVar + " shrResult[" + dstOkGo + ", " + dstErrGo + "]",
		branch.String(),
	}
	return stmts, outVar, nil
}

// 5. Task<T> (non-blocking shrAdaptTask)
func (g *AdapterGen) adaptTaskExpr(expr string, srcElem sir.Type, srcEnv TypeEnv, dstElem sir.Type, dstEnv TypeEnv) ([]string, string, error) {
	srcElemGo := LowerGoType(g.prog, srcElem, srcEnv)
	dstElemGo := LowerGoType(g.prog, dstElem, dstEnv)
	vVar := g.freshTemp("_tv")

	eStmts, eExpr, err := g.AdaptExpr(vVar, srcElem, srcEnv, dstElem, dstEnv)
	if err != nil {
		return nil, "", err
	}

	var cb strings.Builder
	cb.WriteString("func(" + vVar + " " + srcElemGo + ") " + dstElemGo + " {\n")
	for _, st := range eStmts {
		cb.WriteString("\t" + strings.ReplaceAll(st, "\n", "\n\t") + "\n")
	}
	cb.WriteString("\treturn " + eExpr + "\n}")

	return nil, "shrAdaptTask(" + expr + ", " + cb.String() + ")", nil
}

// 6. Map<K, V> (preserves exact insertion order and dense hash layout)
func (g *AdapterGen) adaptMapExpr(
	expr string,
	srcK, srcV sir.Type,
	srcEnv TypeEnv,
	dstK, dstV sir.Type,
	dstEnv TypeEnv,
) ([]string, string, error) {
	dstKGo := LowerGoType(g.prog, dstK, dstEnv)
	dstVGo := LowerGoType(g.prog, dstV, dstEnv)
	srcVar := g.freshTemp("_msrc")
	outVar := g.freshTemp("_mout")
	idxVar := g.freshTemp("_mi")
	entVar := g.freshTemp("_me")

	kStmts, kExpr, err := g.AdaptExpr(entVar+".key", srcK, srcEnv, dstK, dstEnv)
	if err != nil {
		return nil, "", err
	}
	vStmts, vExpr, err := g.AdaptExpr(entVar+".val", srcV, srcEnv, dstV, dstEnv)
	if err != nil {
		return nil, "", err
	}

	var loop strings.Builder
	loop.WriteString("for " + idxVar + ", " + entVar + " := range " + srcVar + ".slots {\n")
	for _, st := range kStmts {
		loop.WriteString("\t" + strings.ReplaceAll(st, "\n", "\n\t") + "\n")
	}
	for _, st := range vStmts {
		loop.WriteString("\t" + strings.ReplaceAll(st, "\n", "\n\t") + "\n")
	}
	loop.WriteString("\t" + outVar + "[" + idxVar + "] = shrMapSlot[" + dstKGo + ", " + dstVGo + "]{hash: " + entVar + ".hash, next: " + entVar + ".next, key: " + kExpr + ", val: " + vExpr + "}\n}")

	stmts := []string{
		srcVar + " := " + expr,
		outVar + " := make([]shrMapSlot[" + dstKGo + ", " + dstVGo + "], len(" + srcVar + ".slots))",
		loop.String(),
	}
	return stmts, "shrMap[" + dstKGo + ", " + dstVGo + "]{slots: " + outVar + ", buckets: shrCloneBuckets(" + srcVar + ".buckets)}", nil
}

// 6b. MapEntry<K, V>
func (g *AdapterGen) adaptMapEntryExpr(
	expr string,
	srcK, srcV sir.Type,
	srcEnv TypeEnv,
	dstK, dstV sir.Type,
	dstEnv TypeEnv,
) ([]string, string, error) {
	dstKGo := LowerGoType(g.prog, dstK, dstEnv)
	dstVGo := LowerGoType(g.prog, dstV, dstEnv)
	srcVar := g.freshTemp("_mesrc")

	kStmts, kExpr, err := g.AdaptExpr(srcVar+".shrD_key", srcK, srcEnv, dstK, dstEnv)
	if err != nil {
		return nil, "", err
	}
	vStmts, vExpr, err := g.AdaptExpr(srcVar+".shrD_value", srcV, srcEnv, dstV, dstEnv)
	if err != nil {
		return nil, "", err
	}

	stmts := make([]string, 0, 1+len(kStmts)+len(vStmts))
	stmts = append(stmts, srcVar+" := "+expr)
	stmts = append(stmts, kStmts...)
	stmts = append(stmts, vStmts...)
	return stmts, "shrMapEntry[" + dstKGo + ", " + dstVGo + "]{shrD_key: " + kExpr + ", shrD_value: " + vExpr + "}", nil
}

// Set<T> (preserves exact insertion order and dense hash layout)
func (g *AdapterGen) adaptSetExpr(expr string, srcElem sir.Type, srcEnv TypeEnv, dstElem sir.Type, dstEnv TypeEnv) ([]string, string, error) {
	dstElemGo := LowerGoType(g.prog, dstElem, dstEnv)
	srcVar := g.freshTemp("_ssrc")
	outVar := g.freshTemp("_sout")
	idxVar := g.freshTemp("_si")
	elemVar := g.freshTemp("_se")

	eStmts, eExpr, err := g.AdaptExpr(elemVar+".val", srcElem, srcEnv, dstElem, dstEnv)
	if err != nil {
		return nil, "", err
	}

	var loop strings.Builder
	loop.WriteString("for " + idxVar + ", " + elemVar + " := range " + srcVar + ".slots {\n")
	for _, st := range eStmts {
		loop.WriteString("\t" + strings.ReplaceAll(st, "\n", "\n\t") + "\n")
	}
	loop.WriteString("\t" + outVar + "[" + idxVar + "] = shrSetSlot[" + dstElemGo + "]{hash: " + elemVar + ".hash, next: " + elemVar + ".next, val: " + eExpr + "}\n}")

	stmts := []string{
		srcVar + " := " + expr,
		outVar + " := make([]shrSetSlot[" + dstElemGo + "], len(" + srcVar + ".slots))",
		loop.String(),
	}
	return stmts, "shrSet[" + dstElemGo + "]{slots: " + outVar + ", buckets: shrCloneBuckets(" + srcVar + ".buckets)}", nil
}

// 9. Refined `type` wrapper
func (g *AdapterGen) adaptTypeWrapperExpr(
	expr string,
	td *sir.TypeDeclInfo,
	srcNT *sir.NamedType,
	srcEnv TypeEnv,
	dstNT *sir.NamedType,
	dstEnv TypeEnv,
) ([]string, string, error) {
	dstGo := LowerGoType(g.prog, dstNT, dstEnv)
	srcInnerEnv := instantiateDeclEnv(td, srcNT.Args, srcEnv)
	dstInnerEnv := instantiateDeclEnv(td, dstNT.Args, dstEnv)

	srcVar := g.freshTemp("_wsrc")
	iStmts, iExpr, err := g.AdaptExpr(srcVar+".inner", td.InnerType, srcInnerEnv, td.InnerType, dstInnerEnv)
	if err != nil {
		return nil, "", err
	}
	stmts := make([]string, 0, len(iStmts)+1)
	stmts = append(stmts, srcVar+" := "+expr)
	stmts = append(stmts, iStmts...)
	return stmts, dstGo + "{inner: " + iExpr + "}", nil
}

// 7 & 8. Memoized nominal `struct` / `enum` adapter helper (`shrAdapt_<id>`).
func (g *AdapterGen) adaptNominalHelper(
	expr string,
	td *sir.TypeDeclInfo,
	srcNT *sir.NamedType,
	srcEnv TypeEnv,
	dstNT *sir.NamedType,
	dstEnv TypeEnv,
) ([]string, string, error) {
	srcGo := LowerGoType(g.prog, srcNT, srcEnv)
	dstGo := LowerGoType(g.prog, dstNT, dstEnv)
	memoKey := canonAdaptKey(g.prog, srcNT, srcEnv) + " => " + canonAdaptKey(g.prog, dstNT, dstEnv)

	freeParams := collectFreeGoParams(srcNT, srcEnv, dstNT, dstEnv)
	typeArgCall := ""
	if len(freeParams) > 0 {
		typeArgCall = "[" + strings.Join(freeParams, ", ") + "]"
	}

	if helperName, exists := g.helperByKey[memoKey]; exists {
		return nil, helperName + typeArgCall + "(" + expr + ")", nil
	}

	id := g.nextAdapt
	g.nextAdapt++
	helperName := MangleAdaptHelper(id)
	g.helperByKey[memoKey] = helperName
	// Reserve deterministic slot before recursing into fields/variants.
	declIdx := len(g.helperDecls)
	g.helperDecls = append(g.helperDecls, "")

	srcMemberEnv := instantiateDeclEnv(td, srcNT.Args, srcEnv)
	dstMemberEnv := instantiateDeclEnv(td, dstNT.Args, dstEnv)

	var body strings.Builder
	switch td.Kind {
	case sir.SymStruct:
		var fieldInits []string
		for _, f := range td.Fields {
			fGo := mangleStructField(td.Module, td.Name, f.Name)
			fStmts, fExpr, err := g.AdaptExpr("_src."+fGo, f.Type, srcMemberEnv, f.Type, dstMemberEnv)
			if err != nil {
				return nil, "", err
			}
			for _, st := range fStmts {
				body.WriteString("\t" + strings.ReplaceAll(st, "\n", "\n\t") + "\n")
			}
			fieldInits = append(fieldInits, fGo+": "+fExpr)
		}
		body.WriteString("\treturn " + dstGo + "{" + strings.Join(fieldInits, ", ") + "}\n")

	case sir.SymEnum:
		dstTypeArgSuffix := formatNamedGoTypeArgs(g.prog, dstNT, dstEnv)
		body.WriteString("\tswitch _src.tag {\n")
		for k, vr := range td.Variants {
			fmt.Fprintf(&body, "\tcase %d:\n", k)
			if len(vr.Payload) == 0 {
				fmt.Fprintf(&body, "\t\treturn %s{tag: %d}\n", dstGo, k)
				continue
			}
			vf := EnumVariantFieldName(k)
			payloadType := MangleEnumPayloadType(td.Module, td.Name, vr.Name) + dstTypeArgSuffix
			body.WriteString("\t\tif _src." + vf + " == nil {\n")
			fmt.Fprintf(&body, "\t\t\treturn %s{tag: %d}\n", dstGo, k)
			body.WriteString("\t\t}\n")
			var payloadInits []string
			for pi, pt := range vr.Payload {
				pf := EnumPayloadFieldName(pi)
				pStmts, pExpr, err := g.AdaptExpr("_src."+vf+"."+pf, pt, srcMemberEnv, pt, dstMemberEnv)
				if err != nil {
					return nil, "", err
				}
				for _, st := range pStmts {
					body.WriteString("\t\t" + strings.ReplaceAll(st, "\n", "\n\t\t") + "\n")
				}
				payloadInits = append(payloadInits, pf+": "+pExpr)
			}
			fmt.Fprintf(&body, "\t\treturn %s{tag: %d, %s: &%s{%s}}\n",
				dstGo, k, vf, payloadType, strings.Join(payloadInits, ", "))
		}
		body.WriteString("\tdefault:\n\t\treturn " + dstGo + "{tag: _src.tag}\n\t}\n")
	}

	var decl strings.Builder
	decl.WriteString("func " + helperName)
	if len(freeParams) > 0 {
		decl.WriteByte('[')
		for i, fp := range freeParams {
			if i > 0 {
				decl.WriteString(", ")
			}
			decl.WriteString(fp + " any")
		}
		decl.WriteByte(']')
	}
	decl.WriteString("(_src " + srcGo + ") " + dstGo + " {\n")
	decl.WriteString(body.String())
	decl.WriteString("}\n")

	g.helperDecls[declIdx] = decl.String()
	return nil, helperName + typeArgCall + "(" + expr + ")", nil
}

func formatNamedGoTypeArgs(prog *sir.Program, nt *sir.NamedType, env TypeEnv) string {
	if nt == nil || len(nt.Args) == 0 {
		return ""
	}
	var b strings.Builder
	b.WriteByte('[')
	for i, arg := range nt.Args {
		if i > 0 {
			b.WriteString(", ")
		}
		b.WriteString(LowerGoType(prog, arg, env))
	}
	b.WriteByte(']')
	return b.String()
}

// instantiateDeclEnv binds td's generic data type parameters to `args`
// (evaluated in callerEnv) while preserving callerEnv's row substitutions/renames/boxing.
func instantiateDeclEnv(td *sir.TypeDeclInfo, args []sir.Type, callerEnv TypeEnv) TypeEnv {
	dataParams := declDataTypeParams(td)
	subst := make(map[string]sir.Type, len(dataParams))
	for i, tp := range dataParams {
		if i < len(args) {
			subst[tp.Name] = applyTypeSubst(args[i], callerEnv)
		}
	}
	return TypeEnv{
		TypeSubst: subst,
		RowSubst:  callerEnv.RowSubst,
		RowRename: callerEnv.RowRename,
		BoxedRows: callerEnv.BoxedRows,
	}
}

func applyTypeSubst(t sir.Type, env TypeEnv) sir.Type {
	t = sir.Prune(t)
	if t == nil || env.TypeSubst == nil {
		return t
	}
	switch v := t.(type) {
	case *sir.TypeParamType:
		if sub, ok := env.TypeSubst[v.Name]; ok && sub != nil {
			return sir.Prune(sub)
		}
		return v
	case *sir.NamedType:
		if len(v.Args) == 0 {
			return v
		}
		newArgs := make([]sir.Type, len(v.Args))
		changed := false
		for i, a := range v.Args {
			sub := applyTypeSubst(a, env)
			newArgs[i] = sub
			if sub != a {
				changed = true
			}
		}
		if !changed {
			return v
		}
		return &sir.NamedType{
			Module: v.Module,
			Name:   v.Name,
			Kind:   v.Kind,
			Args:   newArgs,
		}
	case *sir.FnType:
		newParams := make([]sir.FnParamType, len(v.Params))
		changed := false
		for i, p := range v.Params {
			sub := applyTypeSubst(p.Type, env)
			newParams[i] = sir.FnParamType{Name: p.Name, Type: sub, Mutable: p.Mutable}
			if sub != p.Type {
				changed = true
			}
		}
		newRet := applyTypeSubst(v.Return, env)
		if newRet != v.Return {
			changed = true
		}
		if !changed {
			return v
		}
		return &sir.FnType{Params: newParams, Return: newRet, Effects: v.Effects}
	default:
		return t
	}
}

// canonAdaptKey produces a deterministic structural memoization key for (t, env)
// including both the lowered Go type and all underlying unboxed row details,
// without ever iterating any Go map.
func canonAdaptKey(prog *sir.Program, t sir.Type, env TypeEnv) string {
	var b strings.Builder
	writeCanonAdaptKey(&b, prog, t, env)
	return b.String()
}

func writeCanonAdaptKey(b *strings.Builder, prog *sir.Program, t sir.Type, env TypeEnv) {
	t, env = resolveTypeParam(t, env)
	if t == nil {
		b.WriteString("nil")
		return
	}
	switch v := t.(type) {
	case *sir.PrimType:
		b.WriteString(v.String())
	case *sir.TypeParamType:
		b.WriteString("TP:" + v.Name)
	case *sir.DerivedHandleType:
		b.WriteString("DH:" + LowerGoType(prog, v, env))
	case *sir.NamedType:
		b.WriteString("N:" + v.Module + "." + v.Name)
		if len(v.Args) > 0 {
			b.WriteByte('<')
			for i, arg := range v.Args {
				if i > 0 {
					b.WriteByte(',')
				}
				writeCanonAdaptKey(b, prog, arg, env)
			}
			b.WriteByte('>')
		}
	case *sir.FnType:
		b.WriteString("FN(")
		for i, p := range v.Params {
			if i > 0 {
				b.WriteByte(',')
			}
			if p.Mutable {
				b.WriteString("mut ")
			}
			writeCanonAdaptKey(b, prog, p.Type, env)
		}
		b.WriteString(")->")
		writeCanonAdaptKey(b, prog, v.Return, env)
		b.WriteString("[")
		b.WriteString(LowerEvType(v.Effects, env))
		b.WriteString("|")
		b.WriteString(lowerUnboxedEvType(v.Effects, env))
		b.WriteString("]")
	default:
		b.WriteString(LowerGoType(prog, t, env))
	}
}

// collectFreeGoParams deterministically collects all free Go type parameter
// names (`shrT_*`, `shrR_*`) referenced by (srcType, srcEnv) and (dstType, dstEnv).
func collectFreeGoParams(srcType sir.Type, srcEnv TypeEnv, dstType sir.Type, dstEnv TypeEnv) []string {
	seen := make(map[string]bool)
	var out []string
	add := func(name string) {
		if !seen[name] {
			seen[name] = true
			out = append(out, name)
		}
	}
	collectFreeGoParamsType(srcType, srcEnv, add)
	collectFreeGoParamsType(dstType, dstEnv, add)
	slices.Sort(out)
	return out
}

func collectFreeGoParamsType(t sir.Type, env TypeEnv, add func(string)) {
	t, env = resolveTypeParam(t, env)
	if t == nil {
		return
	}
	switch v := t.(type) {
	case *sir.TypeParamType:
		add(MangleTypeParam(v.Name))
	case *sir.NamedType:
		for _, arg := range v.Args {
			collectFreeGoParamsType(arg, env, add)
		}
	case *sir.FnType:
		collectFreeGoParamsRow(v.Effects, env, add)
		for _, p := range v.Params {
			collectFreeGoParamsType(p.Type, env, add)
		}
		collectFreeGoParamsType(v.Return, env, add)
	}
}

func collectFreeGoParamsRow(row *sir.EffectRow, env TypeEnv, add func(string)) {
	for _, slot := range runtimeEvSlots(row, env) {
		if slot.orig.Kind != sir.AtomRowVar {
			continue
		}
		if sub, ok := env.lookupRowSubst(slot.orig.Name); ok {
			collectFreeGoParamsRow(sub.Row, TypeEnv{}, add)
			continue
		}
		if env.isRowBoxed(slot.orig.Name) {
			continue
		}
		add(MangleRowVar(slot.effective.Name))
	}
}

// RepackEv implements the Opus B2 normative 3-step evidence repacking algorithm:
// given a Go expression `dstEvExpr` of type `Ev(dstRow, dstEnv)`, it constructs
// a Go expression of type `Ev(srcRow, srcEnv)` with zero allocation whenever the
// lowered and underlying unboxed Go evidence representations are identical.
//
// Guarantees:
//   - Direct-named priority: `{Who}` extracted from `{Who, R}[R:={Who}]` reads `.N_...Who`.
//   - Scope-based row variable matching: `{E}` extracted from `{Who, E}` reads `.R_E`.
//   - Deterministic canonical order when multiple substituted row vars contain an atom.
//   - Safe boxing/unboxing of `any`-erased evidence values and tuple slots.
func (g *AdapterGen) RepackEv(
	dstEvExpr string,
	dstRow *sir.EffectRow,
	dstEnv TypeEnv,
	srcRow *sir.EffectRow,
	srcEnv TypeEnv,
) (stmts []string, resultExpr string, err error) {
	dstEvGo := LowerEvType(dstRow, dstEnv)
	srcEvGo := LowerEvType(srcRow, srcEnv)
	unboxedDstGo := lowerUnboxedEvType(dstRow, dstEnv)
	unboxedSrcGo := lowerUnboxedEvType(srcRow, srcEnv)

	// Fast path: identical Go representation AND identical underlying unboxed representation.
	if dstEvGo == srcEvGo && unboxedDstGo == unboxedSrcGo {
		return nil, dstEvExpr, nil
	}

	// Empty unboxed target evidence is always `struct{}{}`.
	if srcEvGo == "struct{}" {
		return nil, "struct{}{}", nil
	}

	dstSlots := runtimeEvSlots(dstRow, dstEnv)
	srcSlots := runtimeEvSlots(srcRow, srcEnv)

	// Handle outer `any` unboxing on dstEvExpr.
	if dstEvGo == "any" && len(dstSlots) == 1 && dstSlots[0].orig.Kind == sir.AtomRowVar {
		rName := dstSlots[0].orig.Name
		uVar := g.freshTemp("_evu")
		if sub, ok := dstEnv.lookupRowSubst(rName); ok {
			unboxStmt := uVar + " := " + dstEvExpr + ".(" + unboxedDstGo + ")"
			subStmts, res, subErr := g.RepackEv(uVar, sub.Row, TypeEnv{}, srcRow, srcEnv)
			if subErr != nil {
				return nil, "", subErr
			}
			out := make([]string, 0, len(subStmts)+1)
			out = append(out, unboxStmt)
			out = append(out, subStmts...)
			return out, res, nil
		}
		unboxStmt := uVar + " := " + dstEvExpr + ".(" + unboxedDstGo + ")"
		subStmts, res, subErr := g.RepackEv(uVar, dstRow, dstEnv.withoutBoxedRow(rName), srcRow, srcEnv)
		if subErr != nil {
			return nil, "", subErr
		}
		out := make([]string, 0, len(subStmts)+1)
		out = append(out, unboxStmt)
		out = append(out, subStmts...)
		return out, res, nil
	}

	// Handle outer `any` boxing on srcRow.
	if srcEvGo == "any" && len(srcSlots) == 1 && srcSlots[0].orig.Kind == sir.AtomRowVar {
		rName := srcSlots[0].orig.Name
		if sub, ok := srcEnv.lookupRowSubst(rName); ok {
			subStmts, res, subErr := g.RepackEv(dstEvExpr, dstRow, dstEnv, sub.Row, TypeEnv{})
			if subErr != nil {
				return nil, "", subErr
			}
			return subStmts, "any(" + res + ")", nil
		}
		subStmts, res, subErr := g.RepackEv(dstEvExpr, dstRow, dstEnv, srcRow, srcEnv.withoutBoxedRow(rName))
		if subErr != nil {
			return nil, "", subErr
		}
		return subStmts, "any(" + res + ")", nil
	}

	// Simplify unboxed single substituted row variable on dst: Ev({R})[R:=Row] == Ev(Row).
	if len(dstSlots) == 1 && dstSlots[0].orig.Kind == sir.AtomRowVar {
		rName := dstSlots[0].orig.Name
		if sub, ok := dstEnv.lookupRowSubst(rName); ok && !sub.Boxed && !dstEnv.isRowBoxed(rName) {
			return g.RepackEv(dstEvExpr, sub.Row, TypeEnv{}, srcRow, srcEnv)
		}
	}

	// Simplify unboxed single substituted row variable on src: Ev({R})[R:=Row] == Ev(Row).
	if len(srcSlots) == 1 && srcSlots[0].orig.Kind == sir.AtomRowVar {
		rName := srcSlots[0].orig.Name
		if sub, ok := srcEnv.lookupRowSubst(rName); ok && !sub.Boxed && !srcEnv.isRowBoxed(rName) {
			return g.RepackEv(dstEvExpr, dstRow, dstEnv, sub.Row, TypeEnv{})
		}
	}

	if len(srcSlots) == 0 {
		return nil, "struct{}{}", nil
	}

	// Bind dstEvExpr to a temp if it will be read multiple times and is not a simple ident.
	dstVar := dstEvExpr
	if len(srcSlots) > 1 && !isSimpleGoIdent(dstVar) {
		dstVar = g.freshTemp("_evsrc")
		stmts = append(stmts, dstVar+" := "+dstEvExpr)
	}

	extractDstSlot := func(idx int) string {
		if len(dstSlots) == 1 {
			return dstVar
		}
		return dstVar + "." + EvFieldName(dstSlots[idx].orig, dstEnv)
	}

	slotVals := make([]string, len(srcSlots))

	for i, bSlot := range srcSlots {
		b := bSlot.orig
		bEff := bSlot.effective

		// Rule 1: b is AtomRowVar(r) with r in dom(srcEnv.RowSubst).
		if b.Kind == sir.AtomRowVar {
			if sub, ok := srcEnv.lookupRowSubst(b.Name); ok {
				subStmts, subVal, subErr := g.RepackEv(dstVar, dstRow, dstEnv, sub.Row, TypeEnv{})
				if subErr != nil {
					return nil, "", subErr
				}
				stmts = append(stmts, subStmts...)
				if sub.Boxed || srcEnv.isRowBoxed(b.Name) {
					subVal = "any(" + subVal + ")"
				}
				slotVals[i] = subVal
				continue
			}
		}

		// Rule 2: b is AtomNamed, or AtomRowVar(r) NOT in dom(srcEnv.RowSubst).
		targetBoxed := b.Kind == sir.AtomRowVar && srcEnv.isRowBoxed(b.Name)
		var targetUnboxedGo string
		var targetAtom sir.EffectAtom
		if b.Kind == sir.AtomNamed {
			targetUnboxedGo = MangleEffect(b.Module, b.Name)
			targetAtom = sir.NamedEffectAtom(b.Module, b.Name)
		} else {
			targetUnboxedGo = MangleRowVar(bEff.Name)
			targetAtom = sir.RowVarAtom(bEff.Name)
		}

		// Step 2a: Direct slot match in dstSlots (direct-named priority & scope-based row var match).
		foundDirect := -1
		for k, aSlot := range dstSlots {
			if b.Kind == sir.AtomNamed {
				if aSlot.orig.Kind == sir.AtomNamed && aSlot.orig.Module == b.Module && aSlot.orig.Name == b.Name {
					foundDirect = k
					break
				}
			} else if b.Kind == sir.AtomRowVar {
				if aSlot.orig.Kind == sir.AtomRowVar && aSlot.effective.Name == bEff.Name {
					if _, inDstSubst := dstEnv.lookupRowSubst(aSlot.orig.Name); !inDstSubst {
						foundDirect = k
						break
					}
				}
			}
		}
		if foundDirect >= 0 {
			raw := extractDstSlot(foundDirect)
			slotBoxed := dstSlots[foundDirect].orig.Kind == sir.AtomRowVar && dstEnv.isRowBoxed(dstSlots[foundDirect].orig.Name)
			if slotBoxed && !targetBoxed {
				raw = raw + ".(" + targetUnboxedGo + ")"
			} else if !slotBoxed && targetBoxed {
				raw = "any(" + raw + ")"
			}
			slotVals[i] = raw
			continue
		}

		// Step 2b: First substituted AtomRowVar in dstSlots (canonical EffectAtom.Key() order)
		// whose substituted caller-scope row contains targetAtom.
		foundSub := -1
		var foundSubVal RowSubst
		for k, aSlot := range dstSlots {
			if aSlot.orig.Kind != sir.AtomRowVar {
				continue
			}
			sub, ok := dstEnv.lookupRowSubst(aSlot.orig.Name)
			if !ok || sub.Row == nil {
				continue
			}
			if sub.Row.Contains(targetAtom) {
				foundSub = k
				foundSubVal = sub
				break
			}
		}
		if foundSub >= 0 {
			subExpr := extractDstSlot(foundSub)
			if foundSubVal.Boxed || dstEnv.isRowBoxed(dstSlots[foundSub].orig.Name) {
				uVar := g.freshTemp("_evu")
				unboxedSubGo := LowerEvType(foundSubVal.Row, TypeEnv{})
				stmts = append(stmts, uVar+" := "+subExpr+".("+unboxedSubGo+")")
				subExpr = uVar
			}
			targetRow := sir.NewEffectRow(targetAtom)
			var targetEnv TypeEnv
			if targetBoxed {
				targetEnv = TypeEnv{BoxedRows: map[string]bool{targetAtom.Name: true}}
			}
			subStmts, subVal, subErr := g.RepackEv(subExpr, foundSubVal.Row, TypeEnv{}, targetRow, targetEnv)
			if subErr != nil {
				return nil, "", subErr
			}
			stmts = append(stmts, subStmts...)
			slotVals[i] = subVal
			continue
		}

		return nil, "", fmt.Errorf("codegen: RepackEv cannot extract atom %s from %s (dstGo=%s, srcGo=%s)",
			bEff.String(), dstRow.String(), dstEvGo, srcEvGo)
	}

	// Step 3: Assemble Ev(srcRow, srcEnv).
	if len(srcSlots) == 1 {
		return stmts, slotVals[0], nil
	}

	var assembled strings.Builder
	assembled.WriteString(srcEvGo)
	assembled.WriteByte('{')
	for i, bSlot := range srcSlots {
		if i > 0 {
			assembled.WriteString(", ")
		}
		assembled.WriteString(EvFieldName(bSlot.orig, srcEnv))
		assembled.WriteString(": ")
		assembled.WriteString(slotVals[i])
	}
	assembled.WriteByte('}')
	return stmts, assembled.String(), nil
}
