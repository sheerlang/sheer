package sir

import (
	"fmt"
	"maps"
	"strings"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/stdembed"
)

// DiagCodeSensitiveLeak is the diagnostic code emitted when @sensitive data
// leaks across a public API boundary.
const DiagCodeSensitiveLeak = "SHR-DOC-SENS-001"

// Polarity represents the direction of data flow across a public callable boundary.
type Polarity int

const (
	// PolarityOutward denotes values flowing out of a public boundary to callers
	// (return values, mut out-parameters, and arguments passed to caller callbacks).
	PolarityOutward Polarity = iota

	// PolarityInward denotes values flowing into a public boundary from callers
	// (non-mut parameters and callback return values).
	PolarityInward
)

// ContainsSensitive reports whether t is or transitively contains any @sensitive
// type or field (including type wrapper InnerType, all NamedType type arguments,
// both public and private struct fields, enum variant payloads, actor constructor
// parameters, function types, and derived effect handles). Cycle-safe via visited.
func ContainsSensitive(prog *Program, t Type) bool {
	return containsSensitiveRec(prog, t, make(map[string]bool), make(map[string]int))
}

func containsSensitiveRec(prog *Program, t Type, visited map[string]bool, inProgress map[string]int) bool {
	if t == nil {
		return false
	}
	t = Prune(t)
	if t == nil || IsErrorType(t) {
		return false
	}

	switch v := t.(type) {
	case *FnType:
		if containsSensitiveRec(prog, v.Return, visited, inProgress) {
			return true
		}
		for _, p := range v.Params {
			if containsSensitiveRec(prog, p.Type, visited, inProgress) {
				return true
			}
		}
		return false

	case *DerivedHandleType:
		return containsSensitiveRec(prog, v.Effect, visited, inProgress)

	case *NamedType:
		// Check ALL type arguments first: catches Prelude containers (List<ApiToken>)
		// and arbitrary user generics (Env2<ApiToken>, Box<ApiToken>).
		for _, arg := range v.Args {
			if containsSensitiveRec(prog, arg, visited, inProgress) {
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
		declKey := namedTypeKey(v.Module, v.Name)
		if inProgress[declKey] >= 2 {
			return false
		}
		var cacheKey string
		if inProgress[declKey] == 0 {
			cacheKey = v.String()
			if visited[cacheKey] {
				return false
			}
		}
		inProgress[declKey]++
		defer func() {
			inProgress[declKey]--
		}()

		switch decl.Kind {
		case SymTypeWrapper:
			inner := substSensitiveTypeParams(decl.InnerType, decl.TypeParams, v.Args)
			if containsSensitiveRec(prog, inner, visited, inProgress) {
				return true
			}
		case SymStruct:
			// Inspect BOTH public and private fields.
			for _, f := range decl.Fields {
				if f == nil {
					continue
				}
				if f.Sensitive {
					return true
				}
				ft := substSensitiveTypeParams(f.Type, decl.TypeParams, v.Args)
				if containsSensitiveRec(prog, ft, visited, inProgress) {
					return true
				}
			}
		case SymEnum:
			for _, vr := range decl.Variants {
				if vr == nil {
					continue
				}
				for _, pt := range vr.Payload {
					sub := substSensitiveTypeParams(pt, decl.TypeParams, v.Args)
					if containsSensitiveRec(prog, sub, visited, inProgress) {
						return true
					}
				}
			}
		case SymActor:
			for _, cp := range decl.CtorParams {
				if cp == nil {
					continue
				}
				sub := substSensitiveTypeParams(cp.Type, decl.TypeParams, v.Args)
				if containsSensitiveRec(prog, sub, visited, inProgress) {
					return true
				}
			}
		}
		if cacheKey != "" {
			visited[cacheKey] = true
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
func LeaksAtPolarity(prog *Program, t Type, pol Polarity) bool {
	return leaksAtPolarityRec(prog, t, pol, make(map[string]bool), make(map[string]int))
}

func leaksAtPolarityRec(prog *Program, t Type, pol Polarity, visited map[string]bool, inProgress map[string]int) bool {
	if t == nil {
		return false
	}
	t = Prune(t)
	if t == nil || IsErrorType(t) {
		return false
	}

	switch v := t.(type) {
	case *FnType:
		key := fmt.Sprintf("%d:%s", int(pol), v.String())
		if visited[key] {
			return false
		}
		visited[key] = true
		if pol == PolarityOutward {
			// Returned closure or mut fn param: invoking it exposes Return outward
			// and accepts Params inward (or outward as well if mut).
			if leaksAtPolarityRec(prog, v.Return, PolarityOutward, visited, inProgress) {
				return true
			}
			for _, p := range v.Params {
				if p.Mutable && leaksAtPolarityRec(prog, p.Type, PolarityOutward, visited, inProgress) {
					return true
				}
				if leaksAtPolarityRec(prog, p.Type, PolarityInward, visited, inProgress) {
					return true
				}
			}
			return false
		}
		// PolarityInward: callback passed into a pub callable.
		// Calling the callback passes each parameter outward to the caller, while
		// its return flows back inward.
		for _, p := range v.Params {
			if leaksAtPolarityRec(prog, p.Type, PolarityOutward, visited, inProgress) {
				return true
			}
		}
		return leaksAtPolarityRec(prog, v.Return, PolarityInward, visited, inProgress)

	case *DerivedHandleType:
		return leaksAtPolarityRec(prog, v.Effect, pol, visited, inProgress)

	case *NamedType:
		// Always recurse through type arguments at the current polarity (catches
		// Option<fn(ApiToken) -> Unit>, List<fn(ApiToken) -> Unit>, Env2<ApiToken>, etc.).
		for _, arg := range v.Args {
			if leaksAtPolarityRec(prog, arg, pol, visited, inProgress) {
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
		declKey := fmt.Sprintf("%d:%s", int(pol), namedTypeKey(v.Module, v.Name))
		if inProgress[declKey] >= 2 {
			return false
		}
		var cacheKey string
		if inProgress[declKey] == 0 {
			cacheKey = fmt.Sprintf("%d:%s", int(pol), v.String())
			if visited[cacheKey] {
				return false
			}
		}
		inProgress[declKey]++
		defer func() {
			inProgress[declKey]--
		}()

		switch decl.Kind {
		case SymTypeWrapper:
			inner := substSensitiveTypeParams(decl.InnerType, decl.TypeParams, v.Args)
			if leaksAtPolarityRec(prog, inner, pol, visited, inProgress) {
				return true
			}
		case SymStruct:
			for _, f := range decl.Fields {
				if f == nil {
					continue
				}
				if pol == PolarityOutward && f.Sensitive {
					return true
				}
				ft := substSensitiveTypeParams(f.Type, decl.TypeParams, v.Args)
				if leaksAtPolarityRec(prog, ft, pol, visited, inProgress) {
					return true
				}
			}
		case SymEnum:
			for _, vr := range decl.Variants {
				if vr == nil {
					continue
				}
				for _, pt := range vr.Payload {
					sub := substSensitiveTypeParams(pt, decl.TypeParams, v.Args)
					if leaksAtPolarityRec(prog, sub, pol, visited, inProgress) {
						return true
					}
				}
			}
		case SymActor:
			for _, cp := range decl.CtorParams {
				if cp == nil {
					continue
				}
				sub := substSensitiveTypeParams(cp.Type, decl.TypeParams, v.Args)
				if leaksAtPolarityRec(prog, sub, pol, visited, inProgress) {
					return true
				}
			}
		}
		if cacheKey != "" {
			visited[cacheKey] = true
		}
		return false

	default:
		return false
	}
}

// CheckSensitiveBoundaries inspects all production modules across all loaded
// packages (root and dependencies, per Opus M6) in prog and returns
// deterministically sorted SHR-DOC-SENS-001 diagnostics for every @sensitive
// public-boundary violation.
func CheckSensitiveBoundaries(prog *Program) []cst.Diagnostic {
	if prog == nil {
		return nil
	}
	var diags []cst.Diagnostic

	for _, mod := range prog.Modules {
		if mod == nil || mod.IsTestFile || mod.IsEmbeddedStd() {
			continue
		}
		diags = append(diags, checkModuleSensitiveBoundaries(prog, mod)...)
	}

	cst.SortDiagnostics(diags)
	return diags
}

func checkModuleSensitiveBoundaries(prog *Program, mod *Module) []cst.Diagnostic {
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
		case SymStruct:
			if td.Pub && !td.Sensitive {
				for _, f := range td.Fields {
					if f == nil || !f.Pub {
						continue
					}
					if f.Sensitive || ContainsSensitive(prog, f.Type) {
						emit(f.Span,
							"public field `%s.%s` of non-@sensitive struct exposes @sensitive type `%s`",
							td.Name, f.Name, formatSensitiveTypeName(f.Type))
					}
				}
			}
			for _, m := range td.Methods {
				if m == nil || m.IsBuiltin || m.HostOp != stdembed.HostOpNone || !m.Pub {
					continue
				}
				diags = append(diags, checkCallableSensitive(prog, mod, m)...)
			}

		case SymEnum:
			if td.Pub && !td.Sensitive {
				for _, vr := range td.Variants {
					if vr == nil {
						continue
					}
					for _, pt := range vr.Payload {
						if ContainsSensitive(prog, pt) {
							emit(vr.Span,
								"variant `%s.%s` of non-@sensitive pub enum exposes @sensitive payload type `%s`",
								td.Name, vr.Name, formatSensitiveTypeName(pt))
							break
						}
					}
				}
			}
			for _, m := range td.Methods {
				if m == nil || m.IsBuiltin || m.HostOp != stdembed.HostOpNone || !m.Pub {
					continue
				}
				diags = append(diags, checkCallableSensitive(prog, mod, m)...)
			}

		case SymTypeWrapper:
			if td.Pub && !td.Sensitive && ContainsSensitive(prog, td.InnerType) {
				emit(td.Span,
					"non-@sensitive pub type wrapper `%s` exposes @sensitive inner type `%s`",
					td.Name, formatSensitiveTypeName(td.InnerType))
			}
			for _, m := range td.Methods {
				if m == nil || m.IsBuiltin || m.HostOp != stdembed.HostOpNone || !m.Pub {
					continue
				}
				diags = append(diags, checkCallableSensitive(prog, mod, m)...)
			}

		case SymActor:
			if td.Pub {
				for _, cp := range td.CtorParams {
					if cp == nil || cp.Type == nil {
						continue
					}
					if mod.PublicBoundary {
						if ContainsSensitive(prog, cp.Type) {
							emit(td.Span,
								"public-boundary pub actor `%s` constructor parameter `%s` exposes @sensitive type `%s`",
								td.Name, cp.Name, formatSensitiveTypeName(cp.Type))
						}
					} else if LeaksAtPolarity(prog, cp.Type, PolarityInward) ||
						(cp.Mutable && LeaksAtPolarity(prog, cp.Type, PolarityOutward)) {
						emit(td.Span,
							"pub actor `%s` constructor parameter `%s` leaks @sensitive type `%s`",
							td.Name, cp.Name, formatSensitiveTypeName(cp.Type))
					}
				}
			}
			for _, m := range td.Methods {
				if m == nil || m.IsBuiltin || m.HostOp != stdembed.HostOpNone || !m.Pub {
					continue
				}
				diags = append(diags, checkCallableSensitive(prog, mod, m)...)
			}

		case SymEffect:
			if td.Pub {
				for _, op := range td.Ops {
					if op == nil {
						continue
					}
					diags = append(diags, checkCallableSensitive(prog, mod, op)...)
				}
			}

		case SymInterface:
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
				constName, formatSensitiveTypeName(ct))
		}
	}

	// 3. Check top-level pub functions.
	for _, fnName := range mod.FnOrder {
		sig := mod.Fns[fnName]
		if sig == nil || sig.IsBuiltin || sig.HostOp != stdembed.HostOpNone || !sig.Pub || sig.IsTest {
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
			if m == nil || m.IsBuiltin || m.HostOp != stdembed.HostOpNone || m.IsTest {
				continue
			}
			diags = append(diags, checkCallableSensitiveWithOpts(prog, mod, m, true)...)
		}
	}

	return diags
}

func sensitiveCallableDisplayName(sig *FnSig) string {
	if sig == nil {
		return "<unknown>"
	}
	if sig.ReceiverType != "" {
		return sig.ReceiverType + "." + sig.Name
	}
	return sig.Name
}

func sensitiveCallableSpan(sig *FnSig) cst.Span {
	if sig != nil && sig.Decl != nil {
		return sig.Decl.Span
	}
	return cst.Span{}
}

func sensitiveParamSpan(sig *FnSig, idx int) cst.Span {
	if sig != nil && sig.Decl != nil && idx >= 0 && idx < len(sig.Decl.Params) && sig.Decl.Params[idx] != nil {
		return sig.Decl.Params[idx].Span
	}
	return sensitiveCallableSpan(sig)
}

func checkCallableSensitive(prog *Program, mod *Module, sig *FnSig) []cst.Diagnostic {
	return checkCallableSensitiveWithOpts(prog, mod, sig, false)
}

func checkCallableSensitiveWithOpts(prog *Program, mod *Module, sig *FnSig, isImplMethod bool) []cst.Diagnostic {
	var diags []cst.Diagnostic
	name := sensitiveCallableDisplayName(sig)

	emit := func(span cst.Span, format string, args ...any) {
		diags = append(diags, cst.Diagnostic{
			Code:     DiagCodeSensitiveLeak,
			Severity: cst.SeverityError,
			File:     mod.FilePath,
			Span:     span,
			Message:  fmt.Sprintf(format, args...),
		})
	}

	if mod.PublicBoundary {
		// Public-boundary layer: NO constructor exemption, and BOTH accepting and
		// returning sensitive data are blocked.
		for i, p := range sig.Params {
			if p == nil || p.Type == nil {
				continue
			}
			if ContainsSensitive(prog, p.Type) {
				emit(sensitiveParamSpan(sig, i),
					"public-boundary pub callable `%s` parameter `%s` cannot accept @sensitive type `%s`",
					name, p.Name, formatSensitiveTypeName(p.Type))
			}
		}
		if sig.Return != nil && ContainsSensitive(prog, sig.Return) {
			emit(sensitiveCallableSpan(sig),
				"public-boundary pub callable `%s` cannot return @sensitive type `%s`",
				name, formatSensitiveTypeName(sig.Return))
		}
	} else {
		// Non-public-boundary layers: variance-aware polarity checks on parameters
		// and return type, with same-module associated constructor exemption
		// (never applicable to impl methods).
		for i, p := range sig.Params {
			if p == nil || p.Type == nil {
				continue
			}
			if LeaksAtPolarity(prog, p.Type, PolarityInward) {
				emit(sensitiveParamSpan(sig, i),
					"pub callable `%s` parameter `%s` of type `%s` can leak @sensitive data via callback",
					name, p.Name, formatSensitiveTypeName(p.Type))
			} else if p.Mutable && LeaksAtPolarity(prog, p.Type, PolarityOutward) {
				emit(sensitiveParamSpan(sig, i),
					"pub callable `%s` mutable parameter `%s` exposes @sensitive type `%s`",
					name, p.Name, formatSensitiveTypeName(p.Type))
			}
		}
		if sig.Return != nil && LeaksAtPolarity(prog, sig.Return, PolarityOutward) {
			if isImplMethod || !isAllowedSameModuleConstructor(prog, mod, sig) {
				emit(sensitiveCallableSpan(sig),
					"pub callable `%s` return type `%s` leaks @sensitive data across public boundary",
					name, formatSensitiveTypeName(sig.Return))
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
// (!HasSelf) in a non-public-boundary module declared in S's defining module
// returning S, Option<S>, or Result<S, E> (with !LeaksAtPolarity(E, Outward)),
// where S is @sensitive or owns private @sensitive fields.
func isAllowedSameModuleConstructor(prog *Program, mod *Module, sig *FnSig) bool {
	if prog == nil || mod == nil || sig == nil {
		return false
	}
	if mod.PublicBoundary {
		return false
	}
	if sig.HasSelf || sig.ReceiverType == "" {
		return false
	}
	owner := prog.LookupType(sig.Module, sig.ReceiverType)
	if owner == nil || owner.Module != sig.Module {
		return false
	}
	if owner.Kind != SymStruct && owner.Kind != SymEnum && owner.Kind != SymTypeWrapper {
		return false
	}
	if !ownerIsSensitiveType(prog, owner) {
		return false
	}

	ret := Prune(sig.Return)
	if ret == nil {
		return false
	}
	if isSameOwnerNamedType(prog, ret, owner) {
		return true
	}
	if inner, ok := IsOptionType(ret); ok {
		return isSameOwnerNamedType(prog, inner, owner)
	}
	if okT, errT, ok := IsResultType(ret); ok {
		return isSameOwnerNamedType(prog, okT, owner) && !LeaksAtPolarity(prog, errT, PolarityOutward)
	}
	return false
}

func ownerIsSensitiveType(prog *Program, owner *TypeDeclInfo) bool {
	if owner == nil {
		return false
	}
	if owner.Sensitive {
		return true
	}
	return ContainsSensitive(prog, &NamedType{
		Module: owner.Module,
		Name:   owner.Name,
		Kind:   owner.Kind,
	})
}

func isSameOwnerNamedType(prog *Program, t Type, owner *TypeDeclInfo) bool {
	nt, ok := Prune(t).(*NamedType)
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

func checkIntraFnSensitiveTaint(prog *Program, mod *Module, sig *FnSig) []cst.Diagnostic {
	checkReturns := sig.Return != nil && !ContainsSensitive(prog, sig.Return)

	var outMutParams []*ParamInfo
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
	varTypes := make(map[string]Type)
	var selfType Type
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
		var owner *TypeDeclInfo
		if nt, ok := Prune(selfType).(*NamedType); ok && nt != nil {
			owner = prog.LookupType(nt.Module, nt.Name)
		}
		if owner == nil && sig.ReceiverType != "" {
			owner = prog.LookupType(sig.Module, sig.ReceiverType)
		}
		if owner != nil && owner.Kind == SymActor {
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
	name := sensitiveCallableDisplayName(sig)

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
				sp = sensitiveCallableSpan(sig)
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

const maxSensitiveClosureDepth = 16

type taintedMutation struct {
	name string
	span cst.Span
}

type taintAnalyzer struct {
	prog            *Program
	mod             *Module
	selfType        Type
	varTypes        map[string]Type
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
	switch e := unwrapSensitiveParenExpr(expr).(type) {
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
			for _, id := range sensitivePatternBoundNames(s.Pattern) {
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
		if id, ok := unwrapSensitiveParenExpr(s.Target).(*cst.IdentExpr); ok && id != nil {
			if a.addClosureDefs(id.Name, a.collectClosureExprs(s.Value)) {
				changed = true
			}
		}
		if a.isExprTainted(s.Value) {
			root := sensitiveAssignRootVar(s.Target)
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
					for _, id := range sensitivePatternBoundNames(pat) {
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
			if fe, ok := unwrapSensitiveParenExpr(e.Callee).(*cst.FieldExpr); ok && isSensitiveMutatingMethodCall(a.prog, e, fe.Field) {
				root := sensitiveAssignRootVar(fe.X)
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
	switch c := unwrapSensitiveParenExpr(callee).(type) {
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
	if ce == nil || a.visitedClosures[ce] || a.depth >= maxSensitiveClosureDepth {
		return false, nil
	}

	localOrder, localSet := collectClosureLocals(ce)

	childVarTypes := maps.Clone(a.varTypes)
	if childVarTypes == nil {
		childVarTypes = make(map[string]Type)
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
	var fnT *FnType
	if a.prog != nil {
		if ft, ok := Prune(a.prog.ExprTypes[ce]).(*FnType); ok {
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
		if blk, ok := unwrapSensitiveParenExpr(ce.Body).(*cst.BlockExpr); ok && blk != nil {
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
			for _, id := range sensitivePatternBoundNames(s.Pattern) {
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
				for _, id := range sensitivePatternBoundNames(pat) {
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
		return a.isStringInterpTainted(e)
	case *cst.FieldExpr:
		if IsSensitiveFieldAccess(a.prog, e, a.selfType, a.varTypes) {
			return true
		}
		return a.isExprTainted(e.X)
	case *cst.CallExpr:
		// Direct `.value()` on a sensitive wrapper type.
		if IsSensitiveValueCall(a.prog, e, a.selfType, a.varTypes) {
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
		if fe, ok := unwrapSensitiveParenExpr(e.Callee).(*cst.FieldExpr); ok {
			if a.isExprTainted(fe.X) {
				return true
			}
		}
		// Variant/Prelude wrapper constructors (`Ok(...)`, `Some(...)`, `Err(...)`, user enum variants).
		if isSensitiveVariantOrTupleCtorCall(a.prog, e) {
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

func (a *taintAnalyzer) isStringInterpTainted(s *cst.StringLit) bool {
	if s == nil {
		return false
	}
	if a.prog != nil {
		if segs := a.prog.ResolvedInterps[s]; len(segs) > 0 {
			for _, seg := range segs {
				if seg.RootLocal != "" && a.taintedVars[seg.RootLocal] {
					return true
				}
				if seg.RootConst != nil && ContainsSensitive(a.prog, seg.RootConst.Type) {
					return true
				}
				for _, fr := range seg.FieldRefs {
					if fr == nil {
						continue
					}
					if ContainsSensitive(a.prog, fr.Type) {
						return true
					}
					if isFieldSensitiveOnType(a.prog, &NamedType{Module: fr.Module, Name: fr.TypeName}, fr.Name) {
						return true
					}
				}
				if ContainsSensitive(a.prog, seg.FinalType) {
					return true
				}
			}
			return false
		}
	}
	for _, path := range ExtractInterpPaths(s.Raw) {
		segs := strings.Split(path, ".")
		if len(segs) == 0 {
			continue
		}
		if a.taintedVars[segs[0]] {
			return true
		}
		if InterpPathReferencesSensitive(a.prog, a.mod, segs, a.selfType, a.varTypes) {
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
// Shared Sensitive-Access & Type Helpers (also reused by internal/spec)
// -----------------------------------------------------------------------------

// IsSensitiveValueCall reports whether ce invokes `.value()` on a @sensitive type wrapper.
func IsSensitiveValueCall(prog *Program, ce *cst.CallExpr, selfType Type, varTypes map[string]Type) bool {
	if ce == nil || len(ce.Args) != 0 {
		return false
	}
	fe, ok := unwrapSensitiveParenExpr(ce.Callee).(*cst.FieldExpr)
	if !ok || fe.Field != "value" {
		return false
	}
	recvT := resolveSensitiveExprType(prog, fe.X, selfType, varTypes)
	if recvT != nil && isSensitiveWrapperType(prog, recvT) {
		return true
	}
	if prog != nil {
		if ct := prog.CallTargets[ce]; ct != nil && ct.Name == "value" && ct.ReceiverType != "" {
			if decl := prog.LookupType(ct.Module, ct.ReceiverType); decl != nil && decl.Kind == SymTypeWrapper {
				if decl.Sensitive || ContainsSensitive(prog, decl.InnerType) {
					return true
				}
			}
		}
	}
	return false
}

func isSensitiveWrapperType(prog *Program, t Type) bool {
	nt, ok := Prune(t).(*NamedType)
	if !ok || nt == nil || prog == nil {
		return false
	}
	decl := prog.LookupType(nt.Module, nt.Name)
	if decl == nil || decl.Kind != SymTypeWrapper {
		return false
	}
	return decl.Sensitive || ContainsSensitive(prog, nt)
}

// IsSensitiveFieldAccess reports whether fe accesses a @sensitive struct field or actor state.
func IsSensitiveFieldAccess(prog *Program, fe *cst.FieldExpr, selfType Type, varTypes map[string]Type) bool {
	if fe == nil || prog == nil {
		return false
	}
	recvT := resolveSensitiveExprType(prog, fe.X, selfType, varTypes)
	return isFieldSensitiveOnType(prog, recvT, fe.Field)
}

func isFieldSensitiveOnType(prog *Program, recvT Type, fieldName string) bool {
	if prog == nil || recvT == nil {
		return false
	}
	nt, ok := Prune(recvT).(*NamedType)
	if !ok || nt == nil {
		return false
	}
	decl := prog.LookupType(nt.Module, nt.Name)
	if decl == nil {
		return false
	}
	switch decl.Kind {
	case SymStruct:
		for _, f := range decl.Fields {
			if f != nil && f.Name == fieldName {
				if f.Sensitive {
					return true
				}
				ft := substSensitiveTypeParams(f.Type, decl.TypeParams, nt.Args)
				return ContainsSensitive(prog, ft)
			}
		}
	case SymActor:
		for _, st := range decl.States {
			if st != nil && st.Name == fieldName {
				if st.Sensitive {
					return true
				}
				stT := substSensitiveTypeParams(st.Type, decl.TypeParams, nt.Args)
				return ContainsSensitive(prog, stT)
			}
		}
		for _, cp := range decl.CtorParams {
			if cp != nil && cp.Name == fieldName {
				cpT := substSensitiveTypeParams(cp.Type, decl.TypeParams, nt.Args)
				return ContainsSensitive(prog, cpT)
			}
		}
	}
	return false
}

func fieldTypeOnType(prog *Program, recvT Type, fieldName string) (Type, bool) {
	if prog == nil || recvT == nil {
		return nil, false
	}
	nt, ok := Prune(recvT).(*NamedType)
	if !ok || nt == nil {
		return nil, false
	}
	decl := prog.LookupType(nt.Module, nt.Name)
	if decl == nil {
		return nil, false
	}
	switch decl.Kind {
	case SymStruct:
		for _, f := range decl.Fields {
			if f != nil && f.Name == fieldName {
				return substSensitiveTypeParams(f.Type, decl.TypeParams, nt.Args), f.Sensitive
			}
		}
	case SymActor:
		for _, st := range decl.States {
			if st != nil && st.Name == fieldName {
				return substSensitiveTypeParams(st.Type, decl.TypeParams, nt.Args), st.Sensitive
			}
		}
		for _, cp := range decl.CtorParams {
			if cp != nil && cp.Name == fieldName {
				return substSensitiveTypeParams(cp.Type, decl.TypeParams, nt.Args), false
			}
		}
	}
	return nil, false
}

// InterpPathReferencesSensitive reports whether a string interpolation segment path
// references any @sensitive value or field.
func InterpPathReferencesSensitive(prog *Program, mod *Module, segs []string, selfType Type, varTypes map[string]Type) bool {
	if len(segs) == 0 {
		return false
	}
	root := segs[0]
	var curType Type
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

func resolveSensitiveExprType(prog *Program, expr cst.Expr, selfType Type, varTypes map[string]Type) Type {
	if expr == nil {
		return nil
	}
	if prog != nil {
		if t := prog.ExprTypes[expr]; t != nil {
			return Prune(t)
		}
	}
	switch e := unwrapSensitiveParenExpr(expr).(type) {
	case *cst.SelfExpr:
		return Prune(selfType)
	case *cst.IdentExpr:
		if varTypes != nil {
			return Prune(varTypes[e.Name])
		}
	case *cst.FieldExpr:
		recvT := resolveSensitiveExprType(prog, e.X, selfType, varTypes)
		if recvT != nil {
			ft, _ := fieldTypeOnType(prog, recvT, e.Field)
			return Prune(ft)
		}
	}
	return nil
}

func isSensitiveMutatingMethodCall(prog *Program, ce *cst.CallExpr, methodName string) bool {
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

func isSensitiveVariantOrTupleCtorCall(prog *Program, ce *cst.CallExpr) bool {
	if prog != nil {
		if ct := prog.CallTargets[ce]; ct != nil {
			return ct.Kind == CallVariant
		}
	}
	if id, ok := unwrapSensitiveParenExpr(ce.Callee).(*cst.IdentExpr); ok {
		switch id.Name {
		case "Ok", "Err", "Some":
			return true
		}
	}
	return false
}

func sensitiveAssignRootVar(expr cst.Expr) string {
	cur := unwrapSensitiveParenExpr(expr)
	for cur != nil {
		switch e := cur.(type) {
		case *cst.IdentExpr:
			return e.Name
		case *cst.SelfExpr:
			return "self"
		case *cst.FieldExpr:
			cur = unwrapSensitiveParenExpr(e.X)
		case *cst.IndexExpr:
			cur = unwrapSensitiveParenExpr(e.X)
		default:
			return ""
		}
	}
	return ""
}

func sensitivePatternBoundNames(pat cst.Pattern) []string {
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
			out = append(out, sensitivePatternBoundNames(arg)...)
		}
		return out
	}
	return nil
}

func collectLocalLetTypes(prog *Program, block *cst.BlockExpr, varTypes map[string]Type) {
	if block == nil {
		return
	}
	for _, stmt := range block.Stmts {
		switch s := stmt.(type) {
		case *cst.LetStmt:
			var t Type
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

func collectLocalLetTypesInExpr(prog *Program, expr cst.Expr, varTypes map[string]Type) {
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

// ExtractInterpPaths extracts trimmed `${...}` interpolation paths from a raw string literal.
func ExtractInterpPaths(raw string) []string {
	if strings.HasPrefix(raw, `"`) {
		raw = raw[1:]
	}
	if strings.HasSuffix(raw, `"`) {
		raw = raw[:len(raw)-1]
	}
	var paths []string
	for i := 0; i < len(raw); {
		if raw[i] == '\\' {
			if _, nextIdx, ok := cst.DecodeStringEscape(raw, i); ok {
				i = nextIdx
				continue
			}
			if i+1 < len(raw) {
				i += 2
			} else {
				i++
			}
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

func unwrapSensitiveParenExpr(expr cst.Expr) cst.Expr {
	for {
		pe, ok := expr.(*cst.ParenExpr)
		if !ok || pe == nil {
			return expr
		}
		expr = pe.Inner
	}
}

func substSensitiveTypeParams(t Type, params []*TypeParamInfo, args []Type) Type {
	if t == nil || len(params) == 0 || len(args) == 0 {
		return t
	}
	t = Prune(t)
	switch v := t.(type) {
	case *TypeParamType:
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
	case *NamedType:
		if len(v.Args) == 0 {
			return v
		}
		newArgs := make([]Type, len(v.Args))
		changed := false
		for i, a := range v.Args {
			sub := substSensitiveTypeParams(a, params, args)
			newArgs[i] = sub
			if sub != a {
				changed = true
			}
		}
		if !changed {
			return v
		}
		return &NamedType{
			Module: v.Module,
			Name:   v.Name,
			Kind:   v.Kind,
			Args:   newArgs,
		}
	case *FnType:
		newParams := make([]FnParamType, len(v.Params))
		changed := false
		for i, p := range v.Params {
			sub := substSensitiveTypeParams(p.Type, params, args)
			newParams[i] = FnParamType{Name: p.Name, Type: sub, Mutable: p.Mutable}
			if sub != p.Type {
				changed = true
			}
		}
		newRet := substSensitiveTypeParams(v.Return, params, args)
		if newRet != v.Return {
			changed = true
		}
		if !changed {
			return v
		}
		return &FnType{Params: newParams, Return: newRet, Effects: v.Effects}
	default:
		return t
	}
}

func formatSensitiveTypeName(t Type) string {
	if t == nil {
		return "<unknown>"
	}
	p := Prune(t)
	if p == nil {
		return "<unknown>"
	}
	return p.String()
}
