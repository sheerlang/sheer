package sir

import (
	"fmt"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/stdembed"
)

// embeddedStdHostOpaqueStructCtor reports whether (modPath, typeName) is a
// host-opaque embedded std struct that has a registered HostBindingAssocFn
// constructor in Host ABI v1 (e.g. std.net.http.HttpServer -> "default").
func embeddedStdHostOpaqueStructCtor(modPath, typeName string) (string, bool) {
	for _, entry := range stdembed.AllHostABIOps() {
		if entry.Kind == stdembed.HostBindingAssocFn &&
			entry.Module == modPath &&
			entry.Owner == typeName {
			return entry.OpName, true
		}
	}
	return "", false
}

// isHostContractConstType reports whether t is a primitive, String, or Bytes
// type permitted for module `const` references inside Host ABI contracts.
func isHostContractConstType(t Type) bool {
	if t == nil {
		return false
	}
	prim, ok := Prune(t).(*PrimType)
	if !ok {
		return false
	}
	switch prim.Kind {
	case PrimBool, PrimInt32, PrimInt64, PrimFloat64, PrimString, PrimBytes:
		return true
	default:
		return false
	}
}

// isFiniteQuantifierDomainType reports whether t is a finite collection or
// range domain type permitted in Host ABI contract quantifiers.
func isFiniteQuantifierDomainType(t Type) bool {
	if t == nil {
		return false
	}
	p := Prune(t)
	if IsErrorType(p) {
		return true
	}
	if _, ok := IsRangeType(p); ok {
		return true
	}
	if _, ok := IsListType(p); ok {
		return true
	}
	if _, ok := IsSetType(p); ok {
		return true
	}
	if _, _, ok := IsMapType(p); ok {
		return true
	}
	return false
}

// validateHostABIContracts enforces the static Host ABI contract fragment
// (SHR-HOST-CONTRACT-001..004) on all `requires` and `ensures` clauses of a
// declaration bound to a closed Host ABI v1 operation.
func validateHostABIContracts(prog *Program, mod *Module, sig *FnSig, clauses []*cst.ContractClause) {
	if prog == nil || mod == nil || sig == nil || sig.HostOp == stdembed.HostOpNone || len(clauses) == 0 {
		return
	}

	v := &hostContractValidator{
		prog:        prog,
		mod:         mod,
		sig:         sig,
		paramNames:  make(map[string]bool, len(sig.Params)),
		emittedKeys: make(map[string]bool),
	}
	for _, p := range sig.Params {
		if p == nil {
			continue
		}
		if p.IsSelf {
			v.paramNames["self"] = true
		} else if p.Name != "" {
			v.paramNames[p.Name] = true
		}
	}

	for _, cl := range clauses {
		if cl == nil || cl.Expr == nil {
			continue
		}
		if cl.Kind != cst.ClauseRequires && cl.Kind != cst.ClauseEnsures {
			continue
		}
		v.allowResult = cl.Kind == cst.ClauseEnsures
		v.clauseKind = cl.Kind
		v.localScopes = nil
		v.clausePurityReported = false

		v.walkExpr(cl.Expr)

		// Fallback top-level purity check (SHR-HOST-CONTRACT-001) if no inner
		// call/expression already reported an impurity error.
		if !v.clausePurityReported {
			if eff := prog.ExprEffects[cl.Expr]; eff != nil && !eff.IsEmpty() {
				v.errorf(cl.Expr.NodeSpan(), "SHR-HOST-CONTRACT-001",
					"Host ABI `%s` contract on `%s` must be pure (`effects {}`), got %s",
					cl.Kind.String(), hostContractSigLabel(sig), eff.String())
			}
		}
	}
}

func hostContractSigLabel(sig *FnSig) string {
	if sig == nil {
		return "<unknown>"
	}
	if sig.ReceiverType != "" {
		return sig.ReceiverType + "." + sig.Name
	}
	return sig.Name
}

type hostContractValidator struct {
	prog                 *Program
	mod                  *Module
	sig                  *FnSig
	paramNames           map[string]bool
	allowResult          bool
	clauseKind           cst.ContractKind
	localScopes          []map[string]bool
	emittedKeys          map[string]bool
	clausePurityReported bool
}

func (v *hostContractValidator) errorf(span cst.Span, code, format string, args ...any) {
	if code == "SHR-HOST-CONTRACT-001" {
		v.clausePurityReported = true
	}
	msg := fmt.Sprintf(format, args...)
	key := fmt.Sprintf("%s:%d:%d:%s", code, span.Start.Line, span.Start.Column, msg)
	if v.emittedKeys[key] {
		return
	}
	v.emittedKeys[key] = true
	v.prog.Diagnostics = append(v.prog.Diagnostics, cst.Diagnostic{
		Code:     code,
		Severity: cst.SeverityError,
		File:     v.mod.FilePath,
		Span:     span,
		Message:  msg,
	})
}

func (v *hostContractValidator) pushScope() {
	v.localScopes = append(v.localScopes, make(map[string]bool))
}

func (v *hostContractValidator) popScope() {
	if len(v.localScopes) > 0 {
		v.localScopes = v.localScopes[:len(v.localScopes)-1]
	}
}

func (v *hostContractValidator) bindLocal(name string) {
	if name == "" || name == "_" || len(v.localScopes) == 0 {
		return
	}
	v.localScopes[len(v.localScopes)-1][name] = true
}

func (v *hostContractValidator) isLocalBound(name string) bool {
	for i := len(v.localScopes) - 1; i >= 0; i-- {
		if v.localScopes[i][name] {
			return true
		}
	}
	return false
}

func (v *hostContractValidator) bindPattern(pat cst.Pattern) {
	if pat == nil {
		return
	}
	switch p := pat.(type) {
	case *cst.IdentPattern:
		v.bindLocal(p.Name)
	case *cst.VariantPattern:
		for _, sub := range p.Args {
			v.bindPattern(sub)
		}
	}
}

func (v *hostContractValidator) walkExpr(expr cst.Expr) {
	if expr == nil {
		return
	}

	switch e := expr.(type) {
	case *cst.ParenExpr:
		v.walkExpr(e.Inner)

	case *cst.IdentExpr:
		v.checkIdent(e)

	case *cst.SelfExpr:
		if !v.sig.HasSelf {
			v.errorf(e.Span, "SHR-HOST-CONTRACT-002",
				"Host ABI contract on `%s` cannot reference `self`", hostContractSigLabel(v.sig))
		}

	case *cst.StringLit:
		// Validate interpolated identifier roots if present.
		for _, seg := range v.prog.ResolvedInterps[e] {
			if seg.RootConst != nil && seg.RootConst.Kind == RefConst {
				if !isHostContractConstType(seg.RootConst.Type) {
					v.errorf(e.Span, "SHR-HOST-CONTRACT-002",
						"Host ABI contract on `%s` may only reference primitive, `String`, or `Bytes` module constants (got `%s` of type `%s`)",
						hostContractSigLabel(v.sig), seg.RootConst.Name, seg.RootConst.Type.String())
				}
				continue
			}
			if seg.RootLocal != "" && !v.isAllowedIdent(seg.RootLocal) {
				v.errorf(e.Span, "SHR-HOST-CONTRACT-002",
					"Host ABI contract on `%s` cannot reference identifier `%s`",
					hostContractSigLabel(v.sig), seg.RootLocal)
			}
		}

	case *cst.FieldExpr:
		if ref := v.prog.ResolvedRefs[e]; ref != nil {
			switch ref.Kind {
			case RefConst:
				if !isHostContractConstType(ref.Type) {
					v.errorf(e.Span, "SHR-HOST-CONTRACT-002",
						"Host ABI contract on `%s` may only reference primitive, `String`, or `Bytes` module constants (got `%s` of type `%s`)",
						hostContractSigLabel(v.sig), ref.Name, ref.Type.String())
				}
				return
			case RefEnumUnit, RefFnValue:
				return
			case RefActorState, RefActorCtorParam:
				v.errorf(e.Span, "SHR-HOST-CONTRACT-002",
					"Host ABI contract on `%s` cannot reference actor state/parameter `%s`",
					hostContractSigLabel(v.sig), ref.Name)
				return
			}
		}
		v.walkExpr(e.X)

	case *cst.UnaryExpr:
		v.walkExpr(e.Operand)

	case *cst.BinaryExpr:
		v.walkExpr(e.Left)
		v.walkExpr(e.Right)

	case *cst.RangeExpr:
		v.walkExpr(e.Start)
		v.walkExpr(e.End)

	case *cst.ListLit:
		for _, el := range e.Elements {
			v.walkExpr(el)
		}

	case *cst.StructLit:
		for _, f := range e.Fields {
			if f != nil {
				v.walkExpr(f.Value)
			}
		}

	case *cst.IndexExpr:
		v.walkExpr(e.X)
		v.walkExpr(e.Index)

	case *cst.CallExpr:
		v.checkCall(e)

	case *cst.AwaitExpr:
		v.errorf(e.Span, "SHR-HOST-CONTRACT-001",
			"Host ABI contract on `%s` cannot use `.await` (must be pure `effects {}`)",
			hostContractSigLabel(v.sig))
		v.walkExpr(e.X)

	case *cst.TryExpr:
		v.walkExpr(e.X)

	case *cst.ReturnExpr:
		v.walkExpr(e.Value)

	case *cst.BlockExpr:
		v.pushScope()
		for _, st := range e.Stmts {
			v.walkStmt(st)
		}
		v.popScope()

	case *cst.IfExpr:
		v.walkExpr(e.Cond)
		v.walkExpr(e.Then)
		v.walkExpr(e.Else)

	case *cst.MatchExpr:
		v.walkExpr(e.Scrutinee)
		for _, arm := range e.Arms {
			if arm == nil {
				continue
			}
			v.pushScope()
			for _, pat := range arm.Patterns {
				v.bindPattern(pat)
			}
			v.walkExpr(arm.Body)
			v.popScope()
		}

	case *cst.WithExpr:
		v.errorf(e.Span, "SHR-HOST-CONTRACT-001",
			"Host ABI contract on `%s` cannot contain `with` expressions (must be pure `effects {}`)",
			hostContractSigLabel(v.sig))
		for _, b := range e.Bindings {
			if b != nil {
				v.walkExpr(b.Handler)
			}
		}
		v.walkExpr(e.Body)

	case *cst.TaskScopeExpr:
		v.errorf(e.Span, "SHR-HOST-CONTRACT-001",
			"Host ABI contract on `%s` cannot contain `task scope` (must be pure `effects {}`)",
			hostContractSigLabel(v.sig))
		v.walkExpr(e.Body)

	case *cst.SpawnExpr:
		v.errorf(e.Span, "SHR-HOST-CONTRACT-001",
			"Host ABI contract on `%s` cannot contain `spawn` (must be pure `effects {}`)",
			hostContractSigLabel(v.sig))
		v.walkExpr(e.Body)

	case *cst.ClosureExpr:
		v.pushScope()
		for _, p := range e.Params {
			if p != nil {
				v.bindLocal(p.Name)
			}
		}
		v.walkExpr(e.Body)
		v.popScope()

	case *cst.QuantifierExpr:
		if e.Domain == nil {
			v.errorf(e.Span, "SHR-HOST-CONTRACT-004",
				"Host ABI contract on `%s` cannot use unbounded quantifier `%s %s` (must have a finite collection or range domain)",
				hostContractSigLabel(v.sig), e.Kind, e.Var)
		} else {
			v.walkExpr(e.Domain)
			if dt := v.prog.ExprTypes[e.Domain]; dt != nil && !isFiniteQuantifierDomainType(dt) {
				v.errorf(e.Domain.NodeSpan(), "SHR-HOST-CONTRACT-004",
					"Host ABI contract quantifier `%s %s` requires a finite collection or range domain, got `%s`",
					e.Kind, e.Var, Prune(dt).String())
			}
		}
		v.pushScope()
		v.bindLocal(e.Var)
		v.walkExpr(e.Body)
		v.popScope()
	}
}

func (v *hostContractValidator) walkStmt(stmt cst.Stmt) {
	if stmt == nil {
		return
	}
	switch s := stmt.(type) {
	case *cst.LetStmt:
		v.walkExpr(s.Value)
		v.bindPattern(s.Pattern)
	case *cst.AssignStmt:
		v.walkExpr(s.Target)
		v.walkExpr(s.Value)
	case *cst.ReturnStmt:
		v.walkExpr(s.Value)
	case *cst.WhileStmt:
		v.walkExpr(s.Cond)
		v.walkExpr(s.Body)
	case *cst.ForStmt:
		v.walkExpr(s.Iter)
		v.pushScope()
		v.bindLocal(s.Var)
		v.walkExpr(s.Body)
		v.popScope()
	case *cst.AssertStmt:
		v.walkExpr(s.Expr)
	case *cst.ExprStmt:
		v.walkExpr(s.Expr)
	}
}

func (v *hostContractValidator) isAllowedIdent(name string) bool {
	if v.isLocalBound(name) {
		return true
	}
	if v.paramNames[name] {
		return true
	}
	if v.allowResult && name == "result" {
		return true
	}
	return false
}

func (v *hostContractValidator) checkIdent(id *cst.IdentExpr) {
	if id == nil || id.Name == "" {
		return
	}
	if v.isAllowedIdent(id.Name) {
		return
	}
	if ref := v.prog.ResolvedRefs[id]; ref != nil {
		switch ref.Kind {
		case RefConst:
			if !isHostContractConstType(ref.Type) {
				v.errorf(id.Span, "SHR-HOST-CONTRACT-002",
					"Host ABI contract on `%s` may only reference primitive, `String`, or `Bytes` module constants (got `%s` of type `%s`)",
					hostContractSigLabel(v.sig), ref.Name, ref.Type.String())
			}
			return
		case RefEnumUnit, RefFnValue:
			return
		case RefActorState, RefActorCtorParam:
			v.errorf(id.Span, "SHR-HOST-CONTRACT-002",
				"Host ABI contract on `%s` cannot reference actor state/parameter `%s`",
				hostContractSigLabel(v.sig), id.Name)
			return
		}
	}
	v.errorf(id.Span, "SHR-HOST-CONTRACT-002",
		"Host ABI contract on `%s` cannot reference identifier `%s` (only formal parameters, `result` in `ensures`, and primitive/`String`/`Bytes` module constants are permitted)",
		hostContractSigLabel(v.sig), id.Name)
}

func (v *hostContractValidator) checkCall(call *cst.CallExpr) {
	if call == nil {
		return
	}
	res := v.prog.CallTargets[call]

	// SHR-HOST-CONTRACT-003: Reject `old(...)` anywhere in Host ABI contracts.
	isOld := false
	if res != nil && res.Kind == CallBuiltin && res.Name == "old" {
		isOld = true
	} else if res == nil {
		if id, ok := unwrapParenExpr(call.Callee).(*cst.IdentExpr); ok && id != nil && id.Name == "old" {
			isOld = true
		}
	}
	if isOld {
		v.errorf(call.Span, "SHR-HOST-CONTRACT-003",
			"Host ABI contract on `%s` cannot use `old(...)`", hostContractSigLabel(v.sig))
		for _, a := range call.Args {
			if a != nil {
				v.walkExpr(a.Value)
			}
		}
		return
	}

	// SHR-HOST-CONTRACT-001: Reject any effectful or suspending call.
	if eff := v.prog.ExprEffects[call]; eff != nil && !eff.IsEmpty() {
		v.errorf(call.Span, "SHR-HOST-CONTRACT-001",
			"Host ABI contract on `%s` cannot invoke effectful/suspending call (got effects %s)",
			hostContractSigLabel(v.sig), eff.String())
	} else if res != nil {
		if res.Kind == CallEffectOp || (res.Sig != nil && res.Sig.Effects != nil && !res.Sig.Effects.IsEmpty()) {
			v.errorf(call.Span, "SHR-HOST-CONTRACT-001",
				"Host ABI contract on `%s` cannot invoke effectful/suspending operation `%s`",
				hostContractSigLabel(v.sig), res.Name)
		}
	}

	// Walk receiver / callee without flagging static module/function/type paths as free variables.
	if res != nil {
		switch res.Kind {
		case CallFn, CallAssocFn, CallVariant, CallBuiltin, CallActorCtor:
			// Static callable path — do not check callee as free variable.
		case CallMethod, CallInterfaceMethod:
			if fe, ok := unwrapParenExpr(call.Callee).(*cst.FieldExpr); ok && fe != nil {
				v.walkExpr(fe.X)
			}
		case CallEffectOp:
			// Already flagged by SHR-HOST-CONTRACT-001 above; if called on a handle variable,
			// only walk receiver if it is a lowercase local handle (not an Effect type name).
			if fe, ok := unwrapParenExpr(call.Callee).(*cst.FieldExpr); ok && fe != nil {
				if id, isID := unwrapParenExpr(fe.X).(*cst.IdentExpr); isID && id != nil && len(id.Name) > 0 && id.Name[0] >= 'a' && id.Name[0] <= 'z' {
					v.walkExpr(fe.X)
				}
			}
		case CallClosure:
			v.walkExpr(call.Callee)
		default:
			v.walkExpr(call.Callee)
		}
	} else {
		v.walkExpr(call.Callee)
	}

	for _, a := range call.Args {
		if a != nil {
			v.walkExpr(a.Value)
		}
	}
}
