package spec

import (
	"fmt"
	"maps"
	"strings"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/sir"
)

// ContainsSensitive reports whether t is or transitively contains any @sensitive
// type or field (including type wrapper InnerType, all NamedType type arguments,
// both public and private struct fields, enum variant payloads, actor constructor
// parameters, function types, and derived effect handles). Cycle-safe via visited.
func ContainsSensitive(prog *sir.Program, t sir.Type) bool {
	return containsSensitiveRec(prog, t, make(map[string]bool))
}

func containsSensitiveRec(prog *sir.Program, t sir.Type, visited map[string]bool) bool {
	if t == nil {
		return false
	}
	t = sir.Prune(t)
	if t == nil || sir.IsErrorType(t) {
		return false
	}

	switch v := t.(type) {
	case *sir.FnType:
		if containsSensitiveRec(prog, v.Return, visited) {
			return true
		}
		for _, p := range v.Params {
			if containsSensitiveRec(prog, p.Type, visited) {
				return true
			}
		}
		return false

	case *sir.DerivedHandleType:
		return containsSensitiveRec(prog, v.Effect, visited)

	case *sir.NamedType:
		// Check ALL type arguments first: catches Prelude containers (List<ApiToken>)
		// and arbitrary user generics (Env2<ApiToken>, Box<ApiToken>).
		for _, arg := range v.Args {
			if containsSensitiveRec(prog, arg, visited) {
				return true
			}
		}
		if prog == nil {
			return false
		}
		decl := prog.LookupType(v.Module, v.Name)
		if decl == nil {
			return false
		}
		if decl.Sensitive {
			return true
		}
		key := v.String()
		if visited[key] {
			return false
		}
		visited[key] = true

		switch decl.Kind {
		case sir.SymTypeWrapper:
			inner := substTypeParams(decl.InnerType, decl.TypeParams, v.Args)
			if containsSensitiveRec(prog, inner, visited) {
				return true
			}
		case sir.SymStruct:
			// Inspect BOTH public and private fields.
			for _, f := range decl.Fields {
				if f == nil {
					continue
				}
				if f.Sensitive {
					return true
				}
				ft := substTypeParams(f.Type, decl.TypeParams, v.Args)
				if containsSensitiveRec(prog, ft, visited) {
					return true
				}
			}
		case sir.SymEnum:
			for _, vr := range decl.Variants {
				if vr == nil {
					continue
				}
				for _, pt := range vr.Payload {
					sub := substTypeParams(pt, decl.TypeParams, v.Args)
					if containsSensitiveRec(prog, sub, visited) {
						return true
					}
				}
			}
		case sir.SymActor:
			for _, cp := range decl.CtorParams {
				if cp == nil {
					continue
				}
				sub := substTypeParams(cp.Type, decl.TypeParams, v.Args)
				if containsSensitiveRec(prog, sub, visited) {
					return true
				}
			}
		}
		return false

	default:
		return false
	}
}

// LeaksAtPolarity reports whether a value of type t can leak @sensitive data
// outward across a public boundary when placed in polarity pol (PolarityOutward
// for return values / mut out-params, PolarityInward for incoming parameters).
//
// At PolarityInward, non-FnType values do NOT trivially return false: recursion
// descends through type arguments, struct fields, enum payloads, type wrappers,
// and actor constructor parameters so callback containers such as
// Option<fn(ApiToken) -> Unit>, List<fn(ApiToken) -> Unit>, and structs/enums
// holding callbacks are caught.
func LeaksAtPolarity(prog *sir.Program, t sir.Type, pol Polarity) bool {
	return leaksAtPolarityRec(prog, t, pol, make(map[string]bool))
}

func leaksAtPolarityRec(prog *sir.Program, t sir.Type, pol Polarity, visited map[string]bool) bool {
	if t == nil {
		return false
	}
	t = sir.Prune(t)
	if t == nil || sir.IsErrorType(t) {
		return false
	}

	key := fmt.Sprintf("%d:%s", int(pol), t.String())
	if visited[key] {
		return false
	}
	visited[key] = true

	switch v := t.(type) {
	case *sir.FnType:
		if pol == PolarityOutward {
			// Returned closure or mut fn param: invoking it exposes Return outward
			// and accepts Params inward (or outward as well if mut).
			if leaksAtPolarityRec(prog, v.Return, PolarityOutward, visited) {
				return true
			}
			for _, p := range v.Params {
				if p.Mutable && leaksAtPolarityRec(prog, p.Type, PolarityOutward, visited) {
					return true
				}
				if leaksAtPolarityRec(prog, p.Type, PolarityInward, visited) {
					return true
				}
			}
			return false
		}
		// PolarityInward: callback passed into a pub callable.
		// Calling the callback passes each parameter outward to the caller, while
		// its return flows back inward.
		for _, p := range v.Params {
			if leaksAtPolarityRec(prog, p.Type, PolarityOutward, visited) {
				return true
			}
		}
		return leaksAtPolarityRec(prog, v.Return, PolarityInward, visited)

	case *sir.DerivedHandleType:
		return leaksAtPolarityRec(prog, v.Effect, pol, visited)

	case *sir.NamedType:
		// Always recurse through type arguments at the current polarity (catches
		// Option<fn(ApiToken) -> Unit>, List<fn(ApiToken) -> Unit>, Env2<ApiToken>, etc.).
		for _, arg := range v.Args {
			if leaksAtPolarityRec(prog, arg, pol, visited) {
				return true
			}
		}
		if prog == nil {
			return false
		}
		decl := prog.LookupType(v.Module, v.Name)
		if decl == nil {
			return false
		}
		if pol == PolarityOutward && decl.Sensitive {
			return true
		}
		switch decl.Kind {
		case sir.SymTypeWrapper:
			inner := substTypeParams(decl.InnerType, decl.TypeParams, v.Args)
			if leaksAtPolarityRec(prog, inner, pol, visited) {
				return true
			}
		case sir.SymStruct:
			for _, f := range decl.Fields {
				if f == nil {
					continue
				}
				if pol == PolarityOutward && f.Sensitive {
					return true
				}
				ft := substTypeParams(f.Type, decl.TypeParams, v.Args)
				if leaksAtPolarityRec(prog, ft, pol, visited) {
					return true
				}
			}
		case sir.SymEnum:
			for _, vr := range decl.Variants {
				if vr == nil {
					continue
				}
				for _, pt := range vr.Payload {
					sub := substTypeParams(pt, decl.TypeParams, v.Args)
					if leaksAtPolarityRec(prog, sub, pol, visited) {
						return true
					}
				}
			}
		case sir.SymActor:
			for _, cp := range decl.CtorParams {
				if cp == nil {
					continue
				}
				sub := substTypeParams(cp.Type, decl.TypeParams, v.Args)
				if leaksAtPolarityRec(prog, sub, pol, visited) {
					return true
				}
			}
		}
		return false

	default:
		return false
	}
}

// CheckSensitiveBoundaries inspects all production package modules in prog and
// returns deterministically sorted SHR-DOC-SENS-001 diagnostics for every
// @sensitive public-boundary violation.
func CheckSensitiveBoundaries(prog *sir.Program) []cst.Diagnostic {
	if prog == nil {
		return nil
	}
	var diags []cst.Diagnostic

	for _, mod := range prog.Modules {
		if mod == nil || mod.IsTestFile || mod.IsExternal {
			continue
		}
		diags = append(diags, checkModuleSensitiveBoundaries(prog, mod)...)
	}

	cst.SortDiagnostics(diags)
	return diags
}

func checkModuleSensitiveBoundaries(prog *sir.Program, mod *sir.Module) []cst.Diagnostic {
	var diags []cst.Diagnostic

	emit := func(span cst.Span, format string, args ...any) {
		diags = append(diags, cst.Diagnostic{
			Code:     DiagCodeSensitiveLeak,
			Severity: cst.SeverityError,
			File:     mod.FilePath,
			Span:     span,
			Message:  fmt.Sprintf(format, args...),
		})
	}

	// Build CST const declaration lookup for spans and Pub flags.
	constDecls := make(map[string]*cst.ConstDecl)
	if mod.File != nil {
		for _, decl := range mod.File.Decls {
			if cd, ok := decl.(*cst.ConstDecl); ok && cd != nil {
				constDecls[cd.Name] = cd
			}
		}
	}

	// 1. Check nominal type declarations and their public members.
	for _, typeName := range mod.TypeOrder {
		td := mod.Types[typeName]
		if td == nil {
			continue
		}

		switch td.Kind {
		case sir.SymStruct:
			if td.Pub && !td.Sensitive {
				for _, f := range td.Fields {
					if f == nil || !f.Pub {
						continue
					}
					if f.Sensitive || ContainsSensitive(prog, f.Type) {
						emit(f.Span,
							"public field `%s.%s` of non-@sensitive struct exposes @sensitive type `%s`",
							td.Name, f.Name, formatTypeName(f.Type))
					}
				}
			}
			for _, m := range td.Methods {
				if m == nil || m.IsBuiltin || !m.Pub {
					continue
				}
				diags = append(diags, checkCallableSensitive(prog, mod, m)...)
			}

		case sir.SymEnum:
			if td.Pub && !td.Sensitive {
				for _, vr := range td.Variants {
					if vr == nil {
						continue
					}
					for _, pt := range vr.Payload {
						if ContainsSensitive(prog, pt) {
							emit(vr.Span,
								"variant `%s.%s` of non-@sensitive pub enum exposes @sensitive payload type `%s`",
								td.Name, vr.Name, formatTypeName(pt))
							break
						}
					}
				}
			}
			for _, m := range td.Methods {
				if m == nil || m.IsBuiltin || !m.Pub {
					continue
				}
				diags = append(diags, checkCallableSensitive(prog, mod, m)...)
			}

		case sir.SymTypeWrapper:
			if td.Pub && !td.Sensitive && ContainsSensitive(prog, td.InnerType) {
				emit(td.Span,
					"non-@sensitive pub type wrapper `%s` exposes @sensitive inner type `%s`",
					td.Name, formatTypeName(td.InnerType))
			}
			for _, m := range td.Methods {
				if m == nil || m.IsBuiltin || !m.Pub {
					continue
				}
				diags = append(diags, checkCallableSensitive(prog, mod, m)...)
			}

		case sir.SymActor:
			if td.Pub {
				for _, cp := range td.CtorParams {
					if cp == nil || cp.Type == nil {
						continue
					}
					if mod.Layer == sir.LayerService {
						if ContainsSensitive(prog, cp.Type) {
							emit(td.Span,
								"service-layer pub actor `%s` constructor parameter `%s` exposes @sensitive type `%s`",
								td.Name, cp.Name, formatTypeName(cp.Type))
						}
					} else if LeaksAtPolarity(prog, cp.Type, PolarityInward) ||
						(cp.Mutable && LeaksAtPolarity(prog, cp.Type, PolarityOutward)) {
						emit(td.Span,
							"pub actor `%s` constructor parameter `%s` leaks @sensitive type `%s`",
							td.Name, cp.Name, formatTypeName(cp.Type))
					}
				}
			}
			for _, m := range td.Methods {
				if m == nil || m.IsBuiltin || !m.Pub {
					continue
				}
				diags = append(diags, checkCallableSensitive(prog, mod, m)...)
			}

		case sir.SymEffect:
			if td.Pub {
				for _, op := range td.Ops {
					if op == nil {
						continue
					}
					diags = append(diags, checkCallableSensitive(prog, mod, op)...)
				}
			}

		case sir.SymInterface:
			if td.Pub {
				for _, m := range td.Methods {
					if m == nil {
						continue
					}
					diags = append(diags, checkCallableSensitive(prog, mod, m)...)
				}
			}
		}
	}

	// 2. Check pub constants.
	for _, constName := range mod.ConstOrder {
		cd := constDecls[constName]
		if cd == nil || !cd.Pub {
			continue
		}
		ct := mod.Consts[constName]
		if ContainsSensitive(prog, ct) {
			emit(cd.Span,
				"pub const `%s` exposes @sensitive type `%s`",
				constName, formatTypeName(ct))
		}
	}

	// 3. Check top-level pub functions.
	for _, fnName := range mod.FnOrder {
		sig := mod.Fns[fnName]
		if sig == nil || sig.IsBuiltin || !sig.Pub || sig.IsTest {
			continue
		}
		diags = append(diags, checkCallableSensitive(prog, mod, sig)...)
	}

	// 4. Check all methods of every non-test impl block in deterministic order.
	// Any impl of an interface or effect on a type exposes its methods wherever
	// that interface/effect is used, and impl methods are never associated constructors.
	for _, imp := range mod.Impls {
		if imp == nil || imp.IsTestFile {
			continue
		}
		for _, m := range imp.Methods {
			if m == nil || m.IsBuiltin || m.IsTest {
				continue
			}
			diags = append(diags, checkCallableSensitiveWithOpts(prog, mod, m, true)...)
		}
	}

	return diags
}

func callableDisplayName(sig *sir.FnSig) string {
	if sig == nil {
		return "<unknown>"
	}
	if sig.ReceiverType != "" {
		return sig.ReceiverType + "." + sig.Name
	}
	return sig.Name
}

func callableSpan(sig *sir.FnSig) cst.Span {
	if sig != nil && sig.Decl != nil {
		return sig.Decl.Span
	}
	return cst.Span{}
}

func paramSpan(sig *sir.FnSig, idx int) cst.Span {
	if sig != nil && sig.Decl != nil && idx >= 0 && idx < len(sig.Decl.Params) && sig.Decl.Params[idx] != nil {
		return sig.Decl.Params[idx].Span
	}
	return callableSpan(sig)
}

func checkCallableSensitive(prog *sir.Program, mod *sir.Module, sig *sir.FnSig) []cst.Diagnostic {
	return checkCallableSensitiveWithOpts(prog, mod, sig, false)
}

func checkCallableSensitiveWithOpts(prog *sir.Program, mod *sir.Module, sig *sir.FnSig, isImplMethod bool) []cst.Diagnostic {
	var diags []cst.Diagnostic
	name := callableDisplayName(sig)

	emit := func(span cst.Span, format string, args ...any) {
		diags = append(diags, cst.Diagnostic{
			Code:     DiagCodeSensitiveLeak,
			Severity: cst.SeverityError,
			File:     mod.FilePath,
			Span:     span,
			Message:  fmt.Sprintf(format, args...),
		})
	}

	if mod.Layer == sir.LayerService {
		// Service layer: NO constructor exemption, and BOTH accepting and returning
		// sensitive data are blocked.
		for i, p := range sig.Params {
			if p == nil || p.Type == nil {
				continue
			}
			if ContainsSensitive(prog, p.Type) {
				emit(paramSpan(sig, i),
					"service-layer pub callable `%s` parameter `%s` cannot accept @sensitive type `%s`",
					name, p.Name, formatTypeName(p.Type))
			}
		}
		if sig.Return != nil && ContainsSensitive(prog, sig.Return) {
			emit(callableSpan(sig),
				"service-layer pub callable `%s` cannot return @sensitive type `%s`",
				name, formatTypeName(sig.Return))
		}
	} else {
		// Domain / Workflow layers: variance-aware polarity checks on parameters
		// and return type, with same-module associated constructor exemption
		// (never applicable to impl methods).
		for i, p := range sig.Params {
			if p == nil || p.Type == nil {
				continue
			}
			if LeaksAtPolarity(prog, p.Type, PolarityInward) {
				emit(paramSpan(sig, i),
					"pub callable `%s` parameter `%s` of type `%s` can leak @sensitive data via callback",
					name, p.Name, formatTypeName(p.Type))
			} else if p.Mutable && LeaksAtPolarity(prog, p.Type, PolarityOutward) {
				emit(paramSpan(sig, i),
					"pub callable `%s` mutable parameter `%s` exposes @sensitive type `%s`",
					name, p.Name, formatTypeName(p.Type))
			}
		}
		if sig.Return != nil && LeaksAtPolarity(prog, sig.Return, PolarityOutward) {
			if isImplMethod || !isAllowedSameModuleConstructor(prog, mod, sig) {
				emit(callableSpan(sig),
					"pub callable `%s` return type `%s` leaks @sensitive data across public boundary",
					name, formatTypeName(sig.Return))
			}
		}
	}

	// Intra-function flow-insensitive local taint check for function/method bodies.
	// Note: Inter-procedural leaks via private helper methods (e.g. `self.raw()`)
	// stay outside the agreed intra-function scope.
	if sig.Decl != nil && sig.Decl.Body != nil {
		diags = append(diags, checkIntraFnSensitiveTaint(prog, mod, sig)...)
	}

	return diags
}

// isAllowedSameModuleConstructor reports whether sig is an associated constructor
// (!HasSelf) in LayerDomain or LayerWorkflow declared in S's defining module
// returning S, Option<S>, or Result<S, E> (with !LeaksAtPolarity(E, Outward)),
// where S is @sensitive or owns private @sensitive fields.
func isAllowedSameModuleConstructor(prog *sir.Program, mod *sir.Module, sig *sir.FnSig) bool {
	if prog == nil || mod == nil || sig == nil {
		return false
	}
	if mod.Layer != sir.LayerDomain && mod.Layer != sir.LayerWorkflow {
		return false
	}
	if sig.HasSelf || sig.ReceiverType == "" {
		return false
	}
	owner := prog.LookupType(sig.Module, sig.ReceiverType)
	if owner == nil || owner.Module != sig.Module {
		return false
	}
	if owner.Kind != sir.SymStruct && owner.Kind != sir.SymEnum && owner.Kind != sir.SymTypeWrapper {
		return false
	}
	if !ownerIsSensitiveType(prog, owner) {
		return false
	}

	ret := sir.Prune(sig.Return)
	if ret == nil {
		return false
	}
	if isSameOwnerNamedType(prog, ret, owner) {
		return true
	}
	if inner, ok := sir.IsOptionType(ret); ok {
		return isSameOwnerNamedType(prog, inner, owner)
	}
	if okT, errT, ok := sir.IsResultType(ret); ok {
		return isSameOwnerNamedType(prog, okT, owner) && !LeaksAtPolarity(prog, errT, PolarityOutward)
	}
	return false
}

func ownerIsSensitiveType(prog *sir.Program, owner *sir.TypeDeclInfo) bool {
	if owner == nil {
		return false
	}
	if owner.Sensitive {
		return true
	}
	return ContainsSensitive(prog, &sir.NamedType{
		Module: owner.Module,
		Name:   owner.Name,
		Kind:   owner.Kind,
	})
}

func isSameOwnerNamedType(prog *sir.Program, t sir.Type, owner *sir.TypeDeclInfo) bool {
	nt, ok := sir.Prune(t).(*sir.NamedType)
	if !ok || nt == nil || owner == nil {
		return false
	}
	if nt.Module != owner.Module || nt.Name != owner.Name {
		return false
	}
	for _, arg := range nt.Args {
		if LeaksAtPolarity(prog, arg, PolarityOutward) {
			return false
		}
	}
	return true
}

// -----------------------------------------------------------------------------
// Flow-Insensitive Intra-Function Local Taint Fixpoint
// -----------------------------------------------------------------------------

// checkIntraFnSensitiveTaint runs a flow-insensitive local variable taint fixpoint
// over sig.Decl.Body for every pub callable returning a non-sensitive type or having
// non-sensitive mut parameters.
//
// Direct taint sources:
//   - `<sensitiveWrapper>.value()`
//   - field reads `x.f` where field `f` is @sensitive or ContainsSensitive
//   - string interpolations `"${...}"` referencing a tainted local, @sensitive field,
//     or sensitive-typed value
//
// Taint propagates through:
//   - `let` bindings, `let mut` reassignments (`s = self.value()`), `for` loop vars,
//     `match` scrutinee pattern bindings, `if`/`match` result expressions, struct/
//     list/enum/interpolation/Ok/Some/Err expressions, and mutating collection calls
//     (`xs.push(...)`, `s.insert(...)`, `m.insert(...)`).
//
// Scope boundary: Leaks via private helper methods (e.g. `self.raw()`) stay outside
// the agreed intra-function scope.
func checkIntraFnSensitiveTaint(prog *sir.Program, mod *sir.Module, sig *sir.FnSig) []cst.Diagnostic {
	checkReturns := sig.Return != nil && !ContainsSensitive(prog, sig.Return)

	var outMutParams []*sir.ParamInfo
	for _, p := range sig.Params {
		if p != nil && p.Mutable && p.Type != nil && !ContainsSensitive(prog, p.Type) {
			outMutParams = append(outMutParams, p)
		}
	}

	if !checkReturns && len(outMutParams) == 0 {
		return nil
	}

	// Build local type fallback table (params + self + actor ctor params + let bindings)
	// for string interpolation resolution and fallback type lookups.
	varTypes := make(map[string]sir.Type)
	var selfType sir.Type
	for _, p := range sig.Params {
		if p == nil || p.Type == nil {
			continue
		}
		if p.IsSelf {
			selfType = p.Type
			varTypes["self"] = p.Type
		} else {
			varTypes[p.Name] = p.Type
		}
	}
	if prog != nil {
		var owner *sir.TypeDeclInfo
		if nt, ok := sir.Prune(selfType).(*sir.NamedType); ok && nt != nil {
			owner = prog.LookupType(nt.Module, nt.Name)
		}
		if owner == nil && sig.ReceiverType != "" {
			owner = prog.LookupType(sig.Module, sig.ReceiverType)
		}
		if owner != nil && owner.Kind == sir.SymActor {
			for _, cp := range owner.CtorParams {
				if cp != nil && cp.Type != nil {
					if _, exists := varTypes[cp.Name]; !exists {
						varTypes[cp.Name] = cp.Type
					}
				}
			}
		}
	}
	collectLocalLetTypes(prog, sig.Decl.Body, varTypes)

	ctx := &taintAnalyzer{
		prog:            prog,
		mod:             mod,
		selfType:        selfType,
		varTypes:        varTypes,
		taintedVars:     make(map[string]bool),
		mutSinkSpan:     make(map[string]cst.Span),
		closureDefs:     make(map[string][]*cst.ClosureExpr),
		mutatedSet:      make(map[string]bool),
		visitedClosures: make(map[*cst.ClosureExpr]bool),
	}

	// Flow-insensitive fixpoint over body statements.
	const maxIters = 64
	for iter := 0; iter < maxIters; iter++ {
		changed := ctx.propagateBlock(sig.Decl.Body)
		if !changed {
			break
		}
	}

	var diags []cst.Diagnostic
	name := callableDisplayName(sig)

	if checkReturns {
		retSpans := ctx.findTaintedReturns(sig.Decl.Body, true)
		for _, sp := range retSpans {
			diags = append(diags, cst.Diagnostic{
				Code:     DiagCodeSensitiveLeak,
				Severity: cst.SeverityError,
				File:     mod.FilePath,
				Span:     sp,
				Message:  fmt.Sprintf("pub callable `%s` leaks @sensitive value into non-sensitive return", name),
			})
		}
	}

	for _, p := range outMutParams {
		varName := p.Name
		if p.IsSelf {
			varName = "self"
		}
		if ctx.taintedVars[varName] {
			sp := ctx.mutSinkSpan[varName]
			if sp == (cst.Span{}) {
				sp = callableSpan(sig)
			}
			diags = append(diags, cst.Diagnostic{
				Code:     DiagCodeSensitiveLeak,
				Severity: cst.SeverityError,
				File:     mod.FilePath,
				Span:     sp,
				Message:  fmt.Sprintf("pub callable `%s` leaks @sensitive value into mutable parameter `%s`", name, varName),
			})
		}
	}

	return diags
}

const maxClosureDepth = 16

type taintedMutation struct {
	name string
	span cst.Span
}

type taintAnalyzer struct {
	prog            *sir.Program
	mod             *sir.Module
	selfType        sir.Type
	varTypes        map[string]sir.Type
	taintedVars     map[string]bool
	mutSinkSpan     map[string]cst.Span
	closureDefs     map[string][]*cst.ClosureExpr
	mutatedVars     []taintedMutation
	mutatedSet      map[string]bool
	visitedClosures map[*cst.ClosureExpr]bool
	depth           int
}

func (a *taintAnalyzer) markTainted(name string, sp cst.Span) bool {
	if name == "" || name == "_" {
		return false
	}
	if _, hasSpan := a.mutSinkSpan[name]; !hasSpan && sp != (cst.Span{}) {
		a.mutSinkSpan[name] = sp
	}
	if a.taintedVars[name] {
		return false
	}
	a.taintedVars[name] = true
	return true
}

func (a *taintAnalyzer) recordMutationTaint(name string, sp cst.Span) bool {
	if name == "" || name == "_" {
		return false
	}
	changed := a.markTainted(name, sp)
	if !a.mutatedSet[name] {
		a.mutatedSet[name] = true
		a.mutatedVars = append(a.mutatedVars, taintedMutation{name: name, span: sp})
	}
	return changed
}

func (a *taintAnalyzer) addClosureDefs(name string, closures []*cst.ClosureExpr) bool {
	if name == "" || name == "_" || len(closures) == 0 {
		return false
	}
	existing := a.closureDefs[name]
	changed := false
	for _, ce := range closures {
		if ce == nil {
			continue
		}
		found := false
		for _, ex := range existing {
			if ex == ce {
				found = true
				break
			}
		}
		if !found {
			existing = append(existing, ce)
			changed = true
		}
	}
	if changed {
		a.closureDefs[name] = existing
	}
	return changed
}

func (a *taintAnalyzer) collectClosureExprs(expr cst.Expr) []*cst.ClosureExpr {
	if expr == nil {
		return nil
	}
	switch e := unwrapParenExpr(expr).(type) {
	case *cst.ClosureExpr:
		return []*cst.ClosureExpr{e}
	case *cst.IdentExpr:
		return a.closureDefs[e.Name]
	case *cst.IfExpr:
		var out []*cst.ClosureExpr
		if e.Then != nil && len(e.Then.Stmts) > 0 {
			if es, ok := e.Then.Stmts[len(e.Then.Stmts)-1].(*cst.ExprStmt); ok && es != nil {
				out = append(out, a.collectClosureExprs(es.Expr)...)
			}
		}
		out = append(out, a.collectClosureExprs(e.Else)...)
		return out
	case *cst.MatchExpr:
		var out []*cst.ClosureExpr
		for _, arm := range e.Arms {
			if arm != nil {
				out = append(out, a.collectClosureExprs(arm.Body)...)
			}
		}
		return out
	case *cst.BlockExpr:
		if len(e.Stmts) > 0 {
			if es, ok := e.Stmts[len(e.Stmts)-1].(*cst.ExprStmt); ok && es != nil {
				return a.collectClosureExprs(es.Expr)
			}
		}
	case *cst.WithExpr:
		if e.Body != nil && len(e.Body.Stmts) > 0 {
			if es, ok := e.Body.Stmts[len(e.Body.Stmts)-1].(*cst.ExprStmt); ok && es != nil {
				return a.collectClosureExprs(es.Expr)
			}
		}
	case *cst.TaskScopeExpr:
		if e.Body != nil && len(e.Body.Stmts) > 0 {
			if es, ok := e.Body.Stmts[len(e.Body.Stmts)-1].(*cst.ExprStmt); ok && es != nil {
				return a.collectClosureExprs(es.Expr)
			}
		}
	case *cst.SpawnExpr:
		if e.Body != nil && len(e.Body.Stmts) > 0 {
			if es, ok := e.Body.Stmts[len(e.Body.Stmts)-1].(*cst.ExprStmt); ok && es != nil {
				return a.collectClosureExprs(es.Expr)
			}
		}
	}
	return nil
}

func (a *taintAnalyzer) propagateBlock(block *cst.BlockExpr) bool {
	if block == nil {
		return false
	}
	changed := false
	for _, stmt := range block.Stmts {
		if a.propagateStmt(stmt) {
			changed = true
		}
	}
	return changed
}

func (a *taintAnalyzer) propagateStmt(stmt cst.Stmt) bool {
	if stmt == nil {
		return false
	}
	changed := false
	switch s := stmt.(type) {
	case *cst.LetStmt:
		if a.propagateExpr(s.Value) {
			changed = true
		}
		if ip, ok := s.Pattern.(*cst.IdentPattern); ok && ip != nil {
			if a.addClosureDefs(ip.Name, a.collectClosureExprs(s.Value)) {
				changed = true
			}
		}
		if a.isExprTainted(s.Value) {
			for _, id := range patternBoundNames(s.Pattern) {
				if a.markTainted(id, s.Span) {
					changed = true
				}
			}
		}

	case *cst.AssignStmt:
		if a.propagateExpr(s.Value) {
			changed = true
		}
		if a.propagateExpr(s.Target) {
			changed = true
		}
		if id, ok := unwrapParenExpr(s.Target).(*cst.IdentExpr); ok && id != nil {
			if a.addClosureDefs(id.Name, a.collectClosureExprs(s.Value)) {
				changed = true
			}
		}
		if a.isExprTainted(s.Value) {
			root := assignRootVar(s.Target)
			if root != "" {
				// Avoid marking a sensitive `self` as tainted when updating an
				// internal sensitive field; mut non-sensitive `self` is still tracked.
				if root != "self" || (a.selfType != nil && !ContainsSensitive(a.prog, a.selfType)) {
					if a.recordMutationTaint(root, s.Span) {
						changed = true
					}
				}
			}
		}

	case *cst.ReturnStmt:
		if a.propagateExpr(s.Value) {
			changed = true
		}

	case *cst.WhileStmt:
		if a.propagateExpr(s.Cond) {
			changed = true
		}
		if a.propagateBlock(s.Body) {
			changed = true
		}

	case *cst.ForStmt:
		if a.propagateExpr(s.Iter) {
			changed = true
		}
		if a.isExprTainted(s.Iter) {
			if a.markTainted(s.Var, s.Span) {
				changed = true
			}
		}
		if a.propagateBlock(s.Body) {
			changed = true
		}

	case *cst.AssertStmt:
		if a.propagateExpr(s.Expr) {
			changed = true
		}

	case *cst.ExprStmt:
		if a.propagateExpr(s.Expr) {
			changed = true
		}
	}
	return changed
}

func (a *taintAnalyzer) propagateExpr(expr cst.Expr) bool {
	if expr == nil {
		return false
	}
	changed := false
	switch e := expr.(type) {
	case *cst.ParenExpr:
		return a.propagateExpr(e.Inner)
	case *cst.UnaryExpr:
		return a.propagateExpr(e.Operand)
	case *cst.BinaryExpr:
		c1 := a.propagateExpr(e.Left)
		c2 := a.propagateExpr(e.Right)
		return c1 || c2
	case *cst.RangeExpr:
		c1 := a.propagateExpr(e.Start)
		c2 := a.propagateExpr(e.End)
		return c1 || c2
	case *cst.ListLit:
		for _, el := range e.Elements {
			if a.propagateExpr(el) {
				changed = true
			}
		}
	case *cst.StructLit:
		for _, f := range e.Fields {
			if f != nil && a.propagateExpr(f.Value) {
				changed = true
			}
		}
	case *cst.FieldExpr:
		return a.propagateExpr(e.X)
	case *cst.AwaitExpr:
		return a.propagateExpr(e.X)
	case *cst.TryExpr:
		return a.propagateExpr(e.X)
	case *cst.IndexExpr:
		c1 := a.propagateExpr(e.X)
		c2 := a.propagateExpr(e.Index)
		return c1 || c2
	case *cst.ReturnExpr:
		return a.propagateExpr(e.Value)
	case *cst.BlockExpr:
		return a.propagateBlock(e)
	case *cst.IfExpr:
		if a.propagateExpr(e.Cond) {
			changed = true
		}
		if a.propagateBlock(e.Then) {
			changed = true
		}
		if a.propagateExpr(e.Else) {
			changed = true
		}
	case *cst.MatchExpr:
		if a.propagateExpr(e.Scrutinee) {
			changed = true
		}
		scrutTainted := a.isExprTainted(e.Scrutinee)
		for _, arm := range e.Arms {
			if arm == nil {
				continue
			}
			if scrutTainted {
				for _, pat := range arm.Patterns {
					for _, id := range patternBoundNames(pat) {
						if a.markTainted(id, arm.Span) {
							changed = true
						}
					}
				}
			}
			if a.propagateExpr(arm.Body) {
				changed = true
			}
		}
	case *cst.WithExpr:
		for _, b := range e.Bindings {
			if b != nil && a.propagateExpr(b.Handler) {
				changed = true
			}
		}
		if a.propagateBlock(e.Body) {
			changed = true
		}
	case *cst.TaskScopeExpr:
		return a.propagateBlock(e.Body)
	case *cst.SpawnExpr:
		return a.propagateBlock(e.Body)
	case *cst.CallExpr:
		if a.propagateExpr(e.Callee) {
			changed = true
		}
		anyArgTainted := false
		for _, arg := range e.Args {
			if arg == nil {
				continue
			}
			if a.propagateExpr(arg.Value) {
				changed = true
			}
			if a.isExprTainted(arg.Value) {
				anyArgTainted = true
			}
		}
		// Mutating collection method calls (e.g. `xs.push(tainted)`, `s.insert(tainted)`,
		// `m.insert(key: k, value: tainted)`) taint the mutated receiver variable.
		if anyArgTainted {
			if fe, ok := unwrapParenExpr(e.Callee).(*cst.FieldExpr); ok && isMutatingMethodCall(a.prog, e, fe.Field) {
				root := assignRootVar(fe.X)
				if root != "" && (root != "self" || (a.selfType != nil && !ContainsSensitive(a.prog, a.selfType))) {
					if a.recordMutationTaint(root, e.Span) {
						changed = true
					}
				}
			}
			// Also propagate outer-variable mutations performed by an IIFE or local
			// closure invoked with tainted arguments.
			for _, ce := range a.calleeClosures(e.Callee) {
				paramTainted := a.matchClosureArgTaint(ce, e.Args)
				_, mutatedOuter := a.analyzeClosure(ce, paramTainted)
				if a.applyOuterMutations(mutatedOuter) {
					changed = true
				}
			}
		}
	case *cst.ClosureExpr:
		// Recursively analyze the closure body to propagate any tainted mutation of
		// captured outer variables/out-parameters without leaking closure-local lets.
		_, mutatedOuter := a.analyzeClosure(e, nil)
		if a.applyOuterMutations(mutatedOuter) {
			changed = true
		}
	}
	return changed
}

func (a *taintAnalyzer) applyOuterMutations(muts []taintedMutation) bool {
	changed := false
	for _, m := range muts {
		if m.name != "self" || (a.selfType != nil && !ContainsSensitive(a.prog, a.selfType)) {
			if a.recordMutationTaint(m.name, m.span) {
				changed = true
			}
		}
	}
	return changed
}

func (a *taintAnalyzer) calleeClosures(callee cst.Expr) []*cst.ClosureExpr {
	switch c := unwrapParenExpr(callee).(type) {
	case *cst.ClosureExpr:
		return []*cst.ClosureExpr{c}
	case *cst.IdentExpr:
		return a.closureDefs[c.Name]
	default:
		return nil
	}
}

func (a *taintAnalyzer) matchClosureArgTaint(ce *cst.ClosureExpr, args []*cst.CallArg) []bool {
	if ce == nil || len(ce.Params) == 0 || len(args) == 0 {
		return nil
	}
	out := make([]bool, len(ce.Params))
	any := false
	for i, arg := range args {
		if arg == nil || !a.isExprTainted(arg.Value) {
			continue
		}
		if arg.Label != "" {
			for j, p := range ce.Params {
				if p != nil && p.Name == arg.Label {
					out[j] = true
					any = true
					break
				}
			}
		} else if i < len(ce.Params) {
			out[i] = true
			any = true
		}
	}
	if !any {
		return nil
	}
	return out
}

func (a *taintAnalyzer) isClosureCallWithTaintedArgs(ce *cst.CallExpr) bool {
	if ce == nil || len(ce.Args) == 0 {
		return false
	}
	closures := a.calleeClosures(ce.Callee)
	if len(closures) == 0 {
		return false
	}
	for _, cl := range closures {
		paramTainted := a.matchClosureArgTaint(cl, ce.Args)
		if len(paramTainted) == 0 {
			continue
		}
		if retTainted, _ := a.analyzeClosure(cl, paramTainted); retTainted {
			return true
		}
	}
	return false
}

// analyzeClosure runs a recursive flow-insensitive taint fixpoint over ce.Body,
// inheriting outer tainted variables and outer parameter/local types while respecting
// closure-local shadowing. It reports whether invoking ce can return a tainted value
// and lists any outer captured variables mutated with a tainted value in deterministic order.
func (a *taintAnalyzer) analyzeClosure(ce *cst.ClosureExpr, paramTainted []bool) (bool, []taintedMutation) {
	if ce == nil || a.visitedClosures[ce] || a.depth >= maxClosureDepth {
		return false, nil
	}

	localOrder, localSet := collectClosureLocals(ce)

	childVarTypes := maps.Clone(a.varTypes)
	if childVarTypes == nil {
		childVarTypes = make(map[string]sir.Type)
	}
	childTainted := maps.Clone(a.taintedVars)
	if childTainted == nil {
		childTainted = make(map[string]bool)
	}
	childClosureDefs := maps.Clone(a.closureDefs)
	if childClosureDefs == nil {
		childClosureDefs = make(map[string][]*cst.ClosureExpr)
	}

	// Remove shadowed closure-local names so outer taint/types do not falsely
	// leak onto closure parameters or closure-local let bindings.
	for _, name := range localOrder {
		delete(childVarTypes, name)
		delete(childTainted, name)
		delete(childClosureDefs, name)
	}

	// Populate closure parameter types from SIR (if available) and argument taint.
	var fnT *sir.FnType
	if a.prog != nil {
		if ft, ok := sir.Prune(a.prog.ExprTypes[ce]).(*sir.FnType); ok {
			fnT = ft
		}
	}
	for i, p := range ce.Params {
		if p == nil || p.Name == "" || p.Name == "_" {
			continue
		}
		if fnT != nil && i < len(fnT.Params) && fnT.Params[i].Type != nil {
			childVarTypes[p.Name] = fnT.Params[i].Type
		}
		if i < len(paramTainted) && paramTainted[i] {
			childTainted[p.Name] = true
		}
	}

	// Populate closure-local let types from SIR.
	collectLocalLetTypesInExpr(a.prog, ce.Body, childVarTypes)

	childVisited := maps.Clone(a.visitedClosures)
	if childVisited == nil {
		childVisited = make(map[*cst.ClosureExpr]bool)
	}
	childVisited[ce] = true

	child := &taintAnalyzer{
		prog:            a.prog,
		mod:             a.mod,
		selfType:        a.selfType,
		varTypes:        childVarTypes,
		taintedVars:     childTainted,
		mutSinkSpan:     make(map[string]cst.Span),
		closureDefs:     childClosureDefs,
		mutatedSet:      make(map[string]bool),
		visitedClosures: childVisited,
		depth:           a.depth + 1,
	}

	const maxIters = 64
	for iter := 0; iter < maxIters; iter++ {
		if !child.propagateExpr(ce.Body) {
			break
		}
	}

	returnsTainted := child.isExprTainted(ce.Body)
	if !returnsTainted {
		if blk, ok := unwrapParenExpr(ce.Body).(*cst.BlockExpr); ok && blk != nil {
			returnsTainted = len(child.findTaintedReturns(blk, true)) > 0
		} else {
			returnsTainted = len(child.findTaintedReturnsInExpr(ce.Body)) > 0
		}
	}

	var mutatedOuter []taintedMutation
	for _, m := range child.mutatedVars {
		if !localSet[m.name] {
			mutatedOuter = append(mutatedOuter, m)
		}
	}

	return returnsTainted, mutatedOuter
}

func collectClosureLocals(ce *cst.ClosureExpr) ([]string, map[string]bool) {
	var order []string
	seen := make(map[string]bool)
	add := func(name string) {
		if name == "" || name == "_" || seen[name] {
			return
		}
		seen[name] = true
		order = append(order, name)
	}
	if ce == nil {
		return order, seen
	}
	for _, p := range ce.Params {
		if p != nil {
			add(p.Name)
		}
	}
	collectExprLocalBindings(ce.Body, add)
	return order, seen
}

func collectBlockLocalBindings(block *cst.BlockExpr, add func(string)) {
	if block == nil {
		return
	}
	for _, stmt := range block.Stmts {
		switch s := stmt.(type) {
		case *cst.LetStmt:
			for _, id := range patternBoundNames(s.Pattern) {
				add(id)
			}
			collectExprLocalBindings(s.Value, add)
		case *cst.AssignStmt:
			collectExprLocalBindings(s.Target, add)
			collectExprLocalBindings(s.Value, add)
		case *cst.ReturnStmt:
			collectExprLocalBindings(s.Value, add)
		case *cst.WhileStmt:
			collectExprLocalBindings(s.Cond, add)
			collectBlockLocalBindings(s.Body, add)
		case *cst.ForStmt:
			add(s.Var)
			collectExprLocalBindings(s.Iter, add)
			collectBlockLocalBindings(s.Body, add)
		case *cst.AssertStmt:
			collectExprLocalBindings(s.Expr, add)
		case *cst.ExprStmt:
			collectExprLocalBindings(s.Expr, add)
		}
	}
}

func collectExprLocalBindings(expr cst.Expr, add func(string)) {
	if expr == nil {
		return
	}
	switch e := expr.(type) {
	case *cst.ParenExpr:
		collectExprLocalBindings(e.Inner, add)
	case *cst.UnaryExpr:
		collectExprLocalBindings(e.Operand, add)
	case *cst.BinaryExpr:
		collectExprLocalBindings(e.Left, add)
		collectExprLocalBindings(e.Right, add)
	case *cst.RangeExpr:
		collectExprLocalBindings(e.Start, add)
		collectExprLocalBindings(e.End, add)
	case *cst.ListLit:
		for _, el := range e.Elements {
			collectExprLocalBindings(el, add)
		}
	case *cst.StructLit:
		for _, f := range e.Fields {
			if f != nil {
				collectExprLocalBindings(f.Value, add)
			}
		}
	case *cst.CallExpr:
		collectExprLocalBindings(e.Callee, add)
		for _, arg := range e.Args {
			if arg != nil {
				collectExprLocalBindings(arg.Value, add)
			}
		}
	case *cst.FieldExpr:
		collectExprLocalBindings(e.X, add)
	case *cst.AwaitExpr:
		collectExprLocalBindings(e.X, add)
	case *cst.TryExpr:
		collectExprLocalBindings(e.X, add)
	case *cst.IndexExpr:
		collectExprLocalBindings(e.X, add)
		collectExprLocalBindings(e.Index, add)
	case *cst.ReturnExpr:
		collectExprLocalBindings(e.Value, add)
	case *cst.BlockExpr:
		collectBlockLocalBindings(e, add)
	case *cst.IfExpr:
		collectExprLocalBindings(e.Cond, add)
		collectBlockLocalBindings(e.Then, add)
		collectExprLocalBindings(e.Else, add)
	case *cst.MatchExpr:
		collectExprLocalBindings(e.Scrutinee, add)
		for _, arm := range e.Arms {
			if arm == nil {
				continue
			}
			for _, pat := range arm.Patterns {
				for _, id := range patternBoundNames(pat) {
					add(id)
				}
			}
			collectExprLocalBindings(arm.Body, add)
		}
	case *cst.WithExpr:
		for _, b := range e.Bindings {
			if b != nil {
				collectExprLocalBindings(b.Handler, add)
			}
		}
		collectBlockLocalBindings(e.Body, add)
	case *cst.TaskScopeExpr:
		collectBlockLocalBindings(e.Body, add)
	case *cst.SpawnExpr:
		collectBlockLocalBindings(e.Body, add)
	case *cst.ClosureExpr:
		// Do not descend into nested closures; their bindings are scoped to the nested closure.
	}
}

func (a *taintAnalyzer) isExprTainted(expr cst.Expr) bool {
	if expr == nil {
		return false
	}
	switch e := expr.(type) {
	case *cst.ParenExpr:
		return a.isExprTainted(e.Inner)
	case *cst.IdentExpr:
		return a.taintedVars[e.Name]
	case *cst.SelfExpr:
		return a.taintedVars["self"]
	case *cst.StringLit:
		if e.Multiline {
			return false
		}
		return a.isStringInterpTainted(e.Raw)
	case *cst.FieldExpr:
		if isSensitiveFieldAccess(a.prog, e, a.selfType, a.varTypes) {
			return true
		}
		return a.isExprTainted(e.X)
	case *cst.CallExpr:
		// Direct `.value()` on a sensitive wrapper type.
		if isSensitiveValueCall(a.prog, e, a.selfType, a.varTypes) {
			return true
		}
		// Calling a tainted expression (e.g. local closure `g()` where `g` is tainted,
		// direct IIFE `(() => t.value())()`, nested closure `f()()`, or tainted receiver method).
		if a.isExprTainted(e.Callee) {
			return true
		}
		// Calling a local closure or IIFE with tainted arguments that flow into its return.
		if a.isClosureCallWithTaintedArgs(e) {
			return true
		}
		// Method call on an already-tainted receiver (e.g. `self.value().trim()`, `taintedList.get(0)`).
		if fe, ok := unwrapParenExpr(e.Callee).(*cst.FieldExpr); ok {
			if a.isExprTainted(fe.X) {
				return true
			}
		}
		// Variant/Prelude wrapper constructors (`Ok(...)`, `Some(...)`, `Err(...)`, user enum variants).
		if isVariantOrTupleCtorCall(a.prog, e) {
			for _, arg := range e.Args {
				if arg != nil && a.isExprTainted(arg.Value) {
					return true
				}
			}
		}
		return false
	case *cst.StructLit:
		for _, f := range e.Fields {
			if f != nil && a.isExprTainted(f.Value) {
				return true
			}
		}
		return false
	case *cst.ListLit:
		for _, el := range e.Elements {
			if a.isExprTainted(el) {
				return true
			}
		}
		return false
	case *cst.IfExpr:
		return a.isBlockResultTainted(e.Then) || a.isExprTainted(e.Else)
	case *cst.MatchExpr:
		for _, arm := range e.Arms {
			if arm != nil && a.isExprTainted(arm.Body) {
				return true
			}
		}
		return false
	case *cst.BlockExpr:
		return a.isBlockResultTainted(e)
	case *cst.WithExpr:
		return a.isBlockResultTainted(e.Body)
	case *cst.TaskScopeExpr:
		return a.isBlockResultTainted(e.Body)
	case *cst.SpawnExpr:
		return a.isBlockResultTainted(e.Body)
	case *cst.TryExpr:
		return a.isExprTainted(e.X)
	case *cst.AwaitExpr:
		return a.isExprTainted(e.X)
	case *cst.IndexExpr:
		return a.isExprTainted(e.X)
	case *cst.UnaryExpr:
		return a.isExprTainted(e.Operand)
	case *cst.BinaryExpr:
		// Propagate taint through arithmetic/value-combining operators; avoid
		// flagging boolean predicate comparisons like `self.value() == input`.
		switch e.Op {
		case cst.TokPlus, cst.TokMinus, cst.TokStar, cst.TokSlash, cst.TokPercent:
			return a.isExprTainted(e.Left) || a.isExprTainted(e.Right)
		default:
			return false
		}
	case *cst.ReturnExpr:
		return a.isExprTainted(e.Value)
	case *cst.ClosureExpr:
		returnsTainted, _ := a.analyzeClosure(e, nil)
		return returnsTainted
	default:
		return false
	}
}

func (a *taintAnalyzer) isBlockResultTainted(block *cst.BlockExpr) bool {
	if block == nil || len(block.Stmts) == 0 {
		return false
	}
	last := block.Stmts[len(block.Stmts)-1]
	if es, ok := last.(*cst.ExprStmt); ok && es != nil {
		return a.isExprTainted(es.Expr)
	}
	return false
}

func (a *taintAnalyzer) isStringInterpTainted(raw string) bool {
	for _, path := range extractInterpPaths(raw) {
		segs := strings.Split(path, ".")
		if len(segs) == 0 {
			continue
		}
		if a.taintedVars[segs[0]] {
			return true
		}
		if interpPathReferencesSensitive(a.prog, a.mod, segs, a.selfType, a.varTypes) {
			return true
		}
	}
	return false
}

func (a *taintAnalyzer) findTaintedReturns(block *cst.BlockExpr, isFnTopBlock bool) []cst.Span {
	if block == nil {
		return nil
	}
	var spans []cst.Span
	for i, stmt := range block.Stmts {
		switch s := stmt.(type) {
		case *cst.ReturnStmt:
			if s.Value != nil && a.isExprTainted(s.Value) {
				spans = append(spans, s.Span)
			} else if s.Value != nil {
				spans = append(spans, a.findTaintedReturnsInExpr(s.Value)...)
			}
		case *cst.LetStmt:
			spans = append(spans, a.findTaintedReturnsInExpr(s.Value)...)
		case *cst.AssignStmt:
			spans = append(spans, a.findTaintedReturnsInExpr(s.Value)...)
		case *cst.WhileStmt:
			spans = append(spans, a.findTaintedReturnsInExpr(s.Cond)...)
			spans = append(spans, a.findTaintedReturns(s.Body, false)...)
		case *cst.ForStmt:
			spans = append(spans, a.findTaintedReturnsInExpr(s.Iter)...)
			spans = append(spans, a.findTaintedReturns(s.Body, false)...)
		case *cst.AssertStmt:
			spans = append(spans, a.findTaintedReturnsInExpr(s.Expr)...)
		case *cst.ExprStmt:
			isTail := isFnTopBlock && i == len(block.Stmts)-1
			if isTail && a.isExprTainted(s.Expr) {
				spans = append(spans, s.Span)
			} else {
				spans = append(spans, a.findTaintedReturnsInExpr(s.Expr)...)
			}
		}
	}
	return spans
}

func (a *taintAnalyzer) findTaintedReturnsInExpr(expr cst.Expr) []cst.Span {
	if expr == nil {
		return nil
	}
	switch e := expr.(type) {
	case *cst.ReturnExpr:
		if e.Value != nil && a.isExprTainted(e.Value) {
			return []cst.Span{e.Span}
		}
		return a.findTaintedReturnsInExpr(e.Value)
	case *cst.ParenExpr:
		return a.findTaintedReturnsInExpr(e.Inner)
	case *cst.UnaryExpr:
		return a.findTaintedReturnsInExpr(e.Operand)
	case *cst.BinaryExpr:
		out := a.findTaintedReturnsInExpr(e.Left)
		return append(out, a.findTaintedReturnsInExpr(e.Right)...)
	case *cst.RangeExpr:
		out := a.findTaintedReturnsInExpr(e.Start)
		return append(out, a.findTaintedReturnsInExpr(e.End)...)
	case *cst.ListLit:
		var out []cst.Span
		for _, el := range e.Elements {
			out = append(out, a.findTaintedReturnsInExpr(el)...)
		}
		return out
	case *cst.StructLit:
		var out []cst.Span
		for _, f := range e.Fields {
			if f != nil {
				out = append(out, a.findTaintedReturnsInExpr(f.Value)...)
			}
		}
		return out
	case *cst.CallExpr:
		out := a.findTaintedReturnsInExpr(e.Callee)
		for _, arg := range e.Args {
			if arg != nil {
				out = append(out, a.findTaintedReturnsInExpr(arg.Value)...)
			}
		}
		return out
	case *cst.FieldExpr:
		return a.findTaintedReturnsInExpr(e.X)
	case *cst.AwaitExpr:
		return a.findTaintedReturnsInExpr(e.X)
	case *cst.TryExpr:
		return a.findTaintedReturnsInExpr(e.X)
	case *cst.IndexExpr:
		out := a.findTaintedReturnsInExpr(e.X)
		return append(out, a.findTaintedReturnsInExpr(e.Index)...)
	case *cst.BlockExpr:
		return a.findTaintedReturns(e, false)
	case *cst.IfExpr:
		out := a.findTaintedReturnsInExpr(e.Cond)
		out = append(out, a.findTaintedReturns(e.Then, false)...)
		out = append(out, a.findTaintedReturnsInExpr(e.Else)...)
		return out
	case *cst.MatchExpr:
		out := a.findTaintedReturnsInExpr(e.Scrutinee)
		for _, arm := range e.Arms {
			if arm != nil {
				out = append(out, a.findTaintedReturnsInExpr(arm.Body)...)
			}
		}
		return out
	case *cst.WithExpr:
		var out []cst.Span
		for _, b := range e.Bindings {
			if b != nil {
				out = append(out, a.findTaintedReturnsInExpr(b.Handler)...)
			}
		}
		return append(out, a.findTaintedReturns(e.Body, false)...)
	case *cst.TaskScopeExpr:
		return a.findTaintedReturns(e.Body, false)
	case *cst.SpawnExpr:
		return a.findTaintedReturns(e.Body, false)
	case *cst.ClosureExpr:
		// Return statements inside a closure exit the closure, not the enclosing fn.
		return nil
	default:
		return nil
	}
}

// -----------------------------------------------------------------------------
// Shared Sensitive-Access & Type Helpers (used by both sensitive.go & extract.go)
// -----------------------------------------------------------------------------

func isSensitiveValueCall(prog *sir.Program, ce *cst.CallExpr, selfType sir.Type, varTypes map[string]sir.Type) bool {
	if ce == nil || len(ce.Args) != 0 {
		return false
	}
	fe, ok := unwrapParenExpr(ce.Callee).(*cst.FieldExpr)
	if !ok || fe.Field != "value" {
		return false
	}
	recvT := resolveExprType(prog, fe.X, selfType, varTypes)
	if recvT != nil && isSensitiveWrapperType(prog, recvT) {
		return true
	}
	if prog != nil {
		if ct := prog.CallTargets[ce]; ct != nil && ct.Name == "value" && ct.ReceiverType != "" {
			if decl := prog.LookupType(ct.Module, ct.ReceiverType); decl != nil && decl.Kind == sir.SymTypeWrapper {
				if decl.Sensitive || ContainsSensitive(prog, decl.InnerType) {
					return true
				}
			}
		}
	}
	return false
}

func isSensitiveWrapperType(prog *sir.Program, t sir.Type) bool {
	nt, ok := sir.Prune(t).(*sir.NamedType)
	if !ok || nt == nil || prog == nil {
		return false
	}
	decl := prog.LookupType(nt.Module, nt.Name)
	if decl == nil || decl.Kind != sir.SymTypeWrapper {
		return false
	}
	return decl.Sensitive || ContainsSensitive(prog, nt)
}

func isSensitiveFieldAccess(prog *sir.Program, fe *cst.FieldExpr, selfType sir.Type, varTypes map[string]sir.Type) bool {
	if fe == nil || prog == nil {
		return false
	}
	recvT := resolveExprType(prog, fe.X, selfType, varTypes)
	return isFieldSensitiveOnType(prog, recvT, fe.Field)
}

func isFieldSensitiveOnType(prog *sir.Program, recvT sir.Type, fieldName string) bool {
	if prog == nil || recvT == nil {
		return false
	}
	nt, ok := sir.Prune(recvT).(*sir.NamedType)
	if !ok || nt == nil {
		return false
	}
	decl := prog.LookupType(nt.Module, nt.Name)
	if decl == nil {
		return false
	}
	switch decl.Kind {
	case sir.SymStruct:
		for _, f := range decl.Fields {
			if f != nil && f.Name == fieldName {
				if f.Sensitive {
					return true
				}
				ft := substTypeParams(f.Type, decl.TypeParams, nt.Args)
				return ContainsSensitive(prog, ft)
			}
		}
	case sir.SymActor:
		for _, st := range decl.States {
			if st != nil && st.Name == fieldName {
				if st.Sensitive {
					return true
				}
				stT := substTypeParams(st.Type, decl.TypeParams, nt.Args)
				return ContainsSensitive(prog, stT)
			}
		}
		for _, cp := range decl.CtorParams {
			if cp != nil && cp.Name == fieldName {
				cpT := substTypeParams(cp.Type, decl.TypeParams, nt.Args)
				return ContainsSensitive(prog, cpT)
			}
		}
	}
	return false
}

func fieldTypeOnType(prog *sir.Program, recvT sir.Type, fieldName string) (sir.Type, bool) {
	if prog == nil || recvT == nil {
		return nil, false
	}
	nt, ok := sir.Prune(recvT).(*sir.NamedType)
	if !ok || nt == nil {
		return nil, false
	}
	decl := prog.LookupType(nt.Module, nt.Name)
	if decl == nil {
		return nil, false
	}
	switch decl.Kind {
	case sir.SymStruct:
		for _, f := range decl.Fields {
			if f != nil && f.Name == fieldName {
				return substTypeParams(f.Type, decl.TypeParams, nt.Args), f.Sensitive
			}
		}
	case sir.SymActor:
		for _, st := range decl.States {
			if st != nil && st.Name == fieldName {
				return substTypeParams(st.Type, decl.TypeParams, nt.Args), st.Sensitive
			}
		}
		for _, cp := range decl.CtorParams {
			if cp != nil && cp.Name == fieldName {
				return substTypeParams(cp.Type, decl.TypeParams, nt.Args), false
			}
		}
	}
	return nil, false
}

func interpPathReferencesSensitive(prog *sir.Program, mod *sir.Module, segs []string, selfType sir.Type, varTypes map[string]sir.Type) bool {
	if len(segs) == 0 {
		return false
	}
	root := segs[0]
	var curType sir.Type
	if root == "self" {
		curType = selfType
	} else if t, ok := varTypes[root]; ok {
		curType = t
	} else if mod != nil {
		if ct, ok := mod.Consts[root]; ok {
			curType = ct
		}
	}
	if curType == nil {
		return false
	}
	for i := 1; i < len(segs); i++ {
		ft, sens := fieldTypeOnType(prog, curType, segs[i])
		if sens {
			return true
		}
		if ft == nil {
			return false
		}
		curType = ft
	}
	return ContainsSensitive(prog, curType)
}

func resolveExprType(prog *sir.Program, expr cst.Expr, selfType sir.Type, varTypes map[string]sir.Type) sir.Type {
	if expr == nil {
		return nil
	}
	if prog != nil {
		if t := prog.ExprTypes[expr]; t != nil {
			return sir.Prune(t)
		}
	}
	switch e := unwrapParenExpr(expr).(type) {
	case *cst.SelfExpr:
		return sir.Prune(selfType)
	case *cst.IdentExpr:
		if varTypes != nil {
			return sir.Prune(varTypes[e.Name])
		}
	case *cst.FieldExpr:
		recvT := resolveExprType(prog, e.X, selfType, varTypes)
		if recvT != nil {
			ft, _ := fieldTypeOnType(prog, recvT, e.Field)
			return sir.Prune(ft)
		}
	}
	return nil
}

func isMutatingMethodCall(prog *sir.Program, ce *cst.CallExpr, methodName string) bool {
	if prog != nil {
		if ct := prog.CallTargets[ce]; ct != nil && ct.Sig != nil && ct.Sig.SelfMutable {
			return true
		}
	}
	switch methodName {
	case "push", "insert", "set":
		return true
	default:
		return false
	}
}

func isVariantOrTupleCtorCall(prog *sir.Program, ce *cst.CallExpr) bool {
	if prog != nil {
		if ct := prog.CallTargets[ce]; ct != nil {
			return ct.Kind == sir.CallVariant
		}
	}
	if id, ok := unwrapParenExpr(ce.Callee).(*cst.IdentExpr); ok {
		switch id.Name {
		case "Ok", "Err", "Some":
			return true
		}
	}
	return false
}

func assignRootVar(expr cst.Expr) string {
	cur := unwrapParenExpr(expr)
	for cur != nil {
		switch e := cur.(type) {
		case *cst.IdentExpr:
			return e.Name
		case *cst.SelfExpr:
			return "self"
		case *cst.FieldExpr:
			cur = unwrapParenExpr(e.X)
		case *cst.IndexExpr:
			cur = unwrapParenExpr(e.X)
		default:
			return ""
		}
	}
	return ""
}

func patternBoundNames(pat cst.Pattern) []string {
	if pat == nil {
		return nil
	}
	switch p := pat.(type) {
	case *cst.IdentPattern:
		if p.Name != "" && p.Name != "_" {
			return []string{p.Name}
		}
	case *cst.VariantPattern:
		var out []string
		for _, arg := range p.Args {
			out = append(out, patternBoundNames(arg)...)
		}
		return out
	}
	return nil
}

func collectLocalLetTypes(prog *sir.Program, block *cst.BlockExpr, varTypes map[string]sir.Type) {
	if block == nil {
		return
	}
	for _, stmt := range block.Stmts {
		switch s := stmt.(type) {
		case *cst.LetStmt:
			var t sir.Type
			if prog != nil {
				if lt := prog.LetTypes[s]; lt != nil {
					t = lt
				} else if et := prog.ExprTypes[s.Value]; et != nil {
					t = et
				}
			}
			if ip, ok := s.Pattern.(*cst.IdentPattern); ok && ip != nil && t != nil {
				if _, exists := varTypes[ip.Name]; !exists {
					varTypes[ip.Name] = t
				}
			}
			collectLocalLetTypesInExpr(prog, s.Value, varTypes)
		case *cst.WhileStmt:
			collectLocalLetTypes(prog, s.Body, varTypes)
		case *cst.ForStmt:
			collectLocalLetTypes(prog, s.Body, varTypes)
		case *cst.ExprStmt:
			collectLocalLetTypesInExpr(prog, s.Expr, varTypes)
		case *cst.ReturnStmt:
			collectLocalLetTypesInExpr(prog, s.Value, varTypes)
		case *cst.AssignStmt:
			collectLocalLetTypesInExpr(prog, s.Value, varTypes)
		}
	}
}

func collectLocalLetTypesInExpr(prog *sir.Program, expr cst.Expr, varTypes map[string]sir.Type) {
	if expr == nil {
		return
	}
	switch e := expr.(type) {
	case *cst.BlockExpr:
		collectLocalLetTypes(prog, e, varTypes)
	case *cst.IfExpr:
		collectLocalLetTypes(prog, e.Then, varTypes)
		collectLocalLetTypesInExpr(prog, e.Else, varTypes)
	case *cst.MatchExpr:
		for _, arm := range e.Arms {
			if arm != nil {
				collectLocalLetTypesInExpr(prog, arm.Body, varTypes)
			}
		}
	case *cst.WithExpr:
		collectLocalLetTypes(prog, e.Body, varTypes)
	case *cst.TaskScopeExpr:
		collectLocalLetTypes(prog, e.Body, varTypes)
	case *cst.SpawnExpr:
		collectLocalLetTypes(prog, e.Body, varTypes)
	case *cst.ParenExpr:
		collectLocalLetTypesInExpr(prog, e.Inner, varTypes)
	}
}

func extractInterpPaths(raw string) []string {
	if strings.HasPrefix(raw, `"`) {
		raw = raw[1:]
	}
	if strings.HasSuffix(raw, `"`) {
		raw = raw[:len(raw)-1]
	}
	var paths []string
	for i := 0; i < len(raw); {
		if raw[i] == '\\' && i+1 < len(raw) {
			i += 2
			continue
		}
		if raw[i] == '$' && i+1 < len(raw) && raw[i+1] == '{' {
			i += 2
			start := i
			for i < len(raw) && raw[i] != '}' {
				i++
			}
			p := strings.TrimSpace(raw[start:i])
			if i < len(raw) && raw[i] == '}' {
				i++
			}
			if p != "" {
				paths = append(paths, p)
			}
			continue
		}
		i++
	}
	return paths
}

func unwrapParenExpr(expr cst.Expr) cst.Expr {
	for {
		pe, ok := expr.(*cst.ParenExpr)
		if !ok || pe == nil {
			return expr
		}
		expr = pe.Inner
	}
}

func substTypeParams(t sir.Type, params []*sir.TypeParamInfo, args []sir.Type) sir.Type {
	if t == nil || len(params) == 0 || len(args) == 0 {
		return t
	}
	t = sir.Prune(t)
	switch v := t.(type) {
	case *sir.TypeParamType:
		argIdx := 0
		for _, p := range params {
			if p == nil || p.IsEffectRow {
				continue
			}
			if p.Name == v.Name && argIdx < len(args) {
				return args[argIdx]
			}
			argIdx++
		}
		return v
	case *sir.NamedType:
		if len(v.Args) == 0 {
			return v
		}
		newArgs := make([]sir.Type, len(v.Args))
		changed := false
		for i, a := range v.Args {
			sub := substTypeParams(a, params, args)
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
			sub := substTypeParams(p.Type, params, args)
			newParams[i] = sir.FnParamType{Name: p.Name, Type: sub, Mutable: p.Mutable}
			if sub != p.Type {
				changed = true
			}
		}
		newRet := substTypeParams(v.Return, params, args)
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

func formatTypeName(t sir.Type) string {
	if t == nil {
		return "<unknown>"
	}
	p := sir.Prune(t)
	if p == nil {
		return "<unknown>"
	}
	return p.String()
}
