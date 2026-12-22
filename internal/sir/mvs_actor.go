package sir

import (
	"strings"

	"github.com/sheerlang/sheer/internal/cst"
)

// -----------------------------------------------------------------------------
// Managed Value Semantics (MVS): Canonical Places & Disjoint `mut` Checking
// -----------------------------------------------------------------------------

// placeInfo represents a canonical variable/field place path (e.g. `x`, `x.f1.f2`, `self.items`).
type placeInfo struct {
	rootName string
	isSelf   bool
	segments []string
	valid    bool
}

// unwrapParenExpr removes any enclosing parenthesized expressions.
func unwrapParenExpr(expr cst.Expr) cst.Expr {
	for {
		p, ok := expr.(*cst.ParenExpr)
		if !ok || p == nil {
			return expr
		}
		expr = p.Inner
	}
}

// extractPlacePath extracts a canonical variable/field path suitable for `mut` arguments
// and `mut self` receivers (00_language_spec.md section 3.2: variable or field path only;
// index expressions are rejected for `mut` call arguments).
func extractPlacePath(expr cst.Expr) (placeInfo, bool) {
	expr = unwrapParenExpr(expr)
	if expr == nil {
		return placeInfo{}, false
	}
	switch e := expr.(type) {
	case *cst.IdentExpr:
		if e.Name == "" || e.Name == "_" {
			return placeInfo{}, false
		}
		return placeInfo{
			rootName: e.Name,
			segments: []string{e.Name},
			valid:    true,
		}, true
	case *cst.SelfExpr:
		return placeInfo{
			rootName: "self",
			isSelf:   true,
			segments: []string{"self"},
			valid:    true,
		}, true
	case *cst.FieldExpr:
		base, ok := extractPlacePath(e.X)
		if !ok {
			return placeInfo{}, false
		}
		segs := make([]string, len(base.segments)+1)
		copy(segs, base.segments)
		segs[len(base.segments)] = e.Field
		base.segments = segs
		return base, true
	default:
		return placeInfo{}, false
	}
}

// extractRootForAssign walks through field and index projections to find the root
// binding (`IdentExpr` or `SelfExpr`) of an assignment target.
func extractRootForAssign(expr cst.Expr) (placeInfo, bool) {
	expr = unwrapParenExpr(expr)
	if expr == nil {
		return placeInfo{}, false
	}
	switch e := expr.(type) {
	case *cst.IdentExpr:
		if e.Name == "" || e.Name == "_" {
			return placeInfo{}, false
		}
		return placeInfo{
			rootName: e.Name,
			segments: []string{e.Name},
			valid:    true,
		}, true
	case *cst.SelfExpr:
		return placeInfo{
			rootName: "self",
			isSelf:   true,
			segments: []string{"self"},
			valid:    true,
		}, true
	case *cst.FieldExpr:
		base, ok := extractRootForAssign(e.X)
		if !ok {
			return placeInfo{}, false
		}
		segs := make([]string, len(base.segments)+1)
		copy(segs, base.segments)
		segs[len(base.segments)] = e.Field
		base.segments = segs
		return base, true
	case *cst.IndexExpr:
		return extractRootForAssign(e.X)
	default:
		return placeInfo{}, false
	}
}

func isPlacePrefix(prefix, full []string) bool {
	if len(prefix) == 0 || len(prefix) > len(full) {
		return false
	}
	for i := range prefix {
		if prefix[i] != full[i] {
			return false
		}
	}
	return true
}

func placesOverlap(a, b []string) bool {
	return isPlacePrefix(a, b) || isPlacePrefix(b, a)
}

func formatPlace(segs []string) string {
	return strings.Join(segs, ".")
}

// callPlaceArg records a single argument (or receiver) participating in a call's
// disjoint-`mut` check.
type callPlaceArg struct {
	expr      cst.Expr
	span      cst.Span
	isMut     bool
	isRecv    bool
	place     placeInfo
	hasPlace  bool
}

// checkCallDisjointMut enforces MVS mutability and syntactic disjointness rules
// across the receiver (when hasRecv is true) and all call arguments.
func (tc *typeChecker) checkCallDisjointMut(
	hasRecv bool,
	recvExpr cst.Expr,
	recvMut bool,
	args []*cst.CallArg,
	paramMutFlags []bool,
) {
	items := make([]callPlaceArg, 0, len(args)+1)

	if tc.inContractDepth > 0 {
		hasMutCall := recvMut
		if !hasMutCall {
			for i, arg := range args {
				if arg == nil {
					continue
				}
				if arg.Mutable || (i < len(paramMutFlags) && paramMutFlags[i]) {
					hasMutCall = true
					break
				}
			}
		}
		if hasMutCall {
			reportSpan := cst.Span{}
			if hasRecv && recvExpr != nil {
				reportSpan = recvExpr.NodeSpan()
			} else if len(args) > 0 && args[0] != nil {
				reportSpan = args[0].Span
			}
			tc.errorf(reportSpan, "SHR-CONTRACT-IMPURE",
				"contracts, assertions, and quantifiers cannot call mutating methods or pass `mut` arguments")
			return
		}
	}

	if hasRecv && recvExpr != nil {
		p, ok := extractPlacePath(recvExpr)
		item := callPlaceArg{
			expr:     recvExpr,
			span:     recvExpr.NodeSpan(),
			isMut:    recvMut,
			isRecv:   true,
			place:    p,
			hasPlace: ok,
		}
		if recvMut {
			tc.checkMutablePlace(recvExpr, recvExpr.NodeSpan(), true)
		}
		items = append(items, item)
	}

	for i, arg := range args {
		if arg == nil {
			continue
		}
		wantMut := i < len(paramMutFlags) && paramMutFlags[i]
		isMut := arg.Mutable || wantMut
		p, ok := extractPlacePath(arg.Value)
		if arg.Mutable {
			tc.checkMutablePlace(arg.Value, arg.Span, false)
		}
		items = append(items, callPlaceArg{
			expr:     arg.Value,
			span:     arg.Span,
			isMut:    isMut,
			isRecv:   false,
			place:    p,
			hasPlace: ok,
		})
	}

	// Check every pair (i, j) where at least one is `mut` (including recursive
	// subexpressions of sibling arguments that read or mutate an overlapping place).
	for i := 0; i < len(items); i++ {
		for j := i + 1; j < len(items); j++ {
			if !items[i].isMut && !items[j].isMut {
				continue
			}
			if items[i].isMut && items[i].hasPlace {
				if overlapSegs, ok := exprMentionsPlaceOverlap(items[j].expr, items[i].place.segments); ok {
					reportSpan := items[i].span
					if items[j].isMut {
						reportSpan = items[j].span
					}
					tc.errorf(reportSpan, "SHR-MVS-MUT-ALIAS",
						"mutable argument place `%s` overlaps with `%s` in the same call",
						formatPlace(items[i].place.segments), formatPlace(overlapSegs))
					continue
				}
			}
			if items[j].isMut && items[j].hasPlace {
				if overlapSegs, ok := exprMentionsPlaceOverlap(items[i].expr, items[j].place.segments); ok {
					tc.errorf(items[j].span, "SHR-MVS-MUT-ALIAS",
						"mutable argument place `%s` overlaps with `%s` in the same call",
						formatPlace(items[j].place.segments), formatPlace(overlapSegs))
				}
			}
		}
	}
}

func patternBindsIdent(pat cst.Pattern, name string) bool {
	if pat == nil || name == "" {
		return false
	}
	switch p := pat.(type) {
	case *cst.IdentPattern:
		return p.Name == name
	case *cst.VariantPattern:
		for _, sub := range p.Args {
			if patternBindsIdent(sub, name) {
				return true
			}
		}
		return false
	default:
		return false
	}
}

func stringLitMentionsPlaceOverlap(raw string, mutPath []string) ([]string, bool) {
	if len(mutPath) == 0 {
		return nil, false
	}
	if strings.HasPrefix(raw, `"`) {
		raw = raw[1:]
	}
	if strings.HasSuffix(raw, `"`) {
		raw = raw[:len(raw)-1]
	}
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
			pathText := strings.TrimSpace(raw[start:i])
			if i < len(raw) && raw[i] == '}' {
				i++
			}
			if pathText != "" {
				segs := strings.Split(pathText, ".")
				if placesOverlap(segs, mutPath) {
					return segs, true
				}
			}
			continue
		}
		i++
	}
	return nil, false
}

// exprMentionsPlaceOverlap walks expr recursively and reports whether any
// unshadowed subexpression reads or mutates a variable/field place overlapping mutPath.
func exprMentionsPlaceOverlap(expr cst.Expr, mutPath []string) ([]string, bool) {
	if expr == nil || len(mutPath) == 0 {
		return nil, false
	}
	expr = unwrapParenExpr(expr)
	if expr == nil {
		return nil, false
	}
	// If expr itself is a canonical place path (e.g. `a`, `a.b`, `a.c`), compare
	// the full place path without descending into its prefix so disjoint sibling
	// fields like `a.b` and `a.c` remain allowed.
	if p, ok := extractPlacePath(expr); ok {
		if placesOverlap(p.segments, mutPath) {
			return p.segments, true
		}
		return nil, false
	}

	rootName := mutPath[0]

	switch e := expr.(type) {
	case *cst.StringLit:
		if e.Multiline {
			return nil, false
		}
		return stringLitMentionsPlaceOverlap(e.Raw, mutPath)
	case *cst.UnaryExpr:
		return exprMentionsPlaceOverlap(e.Operand, mutPath)
	case *cst.BinaryExpr:
		if segs, ok := exprMentionsPlaceOverlap(e.Left, mutPath); ok {
			return segs, true
		}
		return exprMentionsPlaceOverlap(e.Right, mutPath)
	case *cst.RangeExpr:
		if segs, ok := exprMentionsPlaceOverlap(e.Start, mutPath); ok {
			return segs, true
		}
		return exprMentionsPlaceOverlap(e.End, mutPath)
	case *cst.FieldExpr:
		return exprMentionsPlaceOverlap(e.X, mutPath)
	case *cst.IndexExpr:
		if segs, ok := exprMentionsPlaceOverlap(e.X, mutPath); ok {
			return segs, true
		}
		return exprMentionsPlaceOverlap(e.Index, mutPath)
	case *cst.CallExpr:
		if fe, ok := unwrapParenExpr(e.Callee).(*cst.FieldExpr); ok && fe != nil {
			if segs, ok := exprMentionsPlaceOverlap(fe.X, mutPath); ok {
				return segs, true
			}
		} else if segs, ok := exprMentionsPlaceOverlap(e.Callee, mutPath); ok {
			return segs, true
		}
		for _, a := range e.Args {
			if a != nil {
				if segs, ok := exprMentionsPlaceOverlap(a.Value, mutPath); ok {
					return segs, true
				}
			}
		}
		return nil, false
	case *cst.AwaitExpr:
		return exprMentionsPlaceOverlap(e.X, mutPath)
	case *cst.TryExpr:
		return exprMentionsPlaceOverlap(e.X, mutPath)
	case *cst.ReturnExpr:
		return exprMentionsPlaceOverlap(e.Value, mutPath)
	case *cst.ListLit:
		for _, el := range e.Elements {
			if segs, ok := exprMentionsPlaceOverlap(el, mutPath); ok {
				return segs, true
			}
		}
		return nil, false
	case *cst.StructLit:
		for _, fld := range e.Fields {
			if fld != nil {
				if segs, ok := exprMentionsPlaceOverlap(fld.Value, mutPath); ok {
					return segs, true
				}
			}
		}
		return nil, false
	case *cst.IfExpr:
		if segs, ok := exprMentionsPlaceOverlap(e.Cond, mutPath); ok {
			return segs, true
		}
		if segs, ok := blockMentionsPlaceOverlap(e.Then, mutPath); ok {
			return segs, true
		}
		return exprMentionsPlaceOverlap(e.Else, mutPath)
	case *cst.BlockExpr:
		return blockMentionsPlaceOverlap(e, mutPath)
	case *cst.MatchExpr:
		if segs, ok := exprMentionsPlaceOverlap(e.Scrutinee, mutPath); ok {
			return segs, true
		}
		for _, arm := range e.Arms {
			if arm == nil {
				continue
			}
			shadowed := false
			for _, pat := range arm.Patterns {
				if patternBindsIdent(pat, rootName) {
					shadowed = true
					break
				}
			}
			if !shadowed {
				if segs, ok := exprMentionsPlaceOverlap(arm.Body, mutPath); ok {
					return segs, true
				}
			}
		}
		return nil, false
	case *cst.WithExpr:
		for _, b := range e.Bindings {
			if b != nil {
				if segs, ok := exprMentionsPlaceOverlap(b.Handler, mutPath); ok {
					return segs, true
				}
			}
		}
		return blockMentionsPlaceOverlap(e.Body, mutPath)
	case *cst.TaskScopeExpr:
		return blockMentionsPlaceOverlap(e.Body, mutPath)
	case *cst.SpawnExpr:
		return blockMentionsPlaceOverlap(e.Body, mutPath)
	case *cst.ClosureExpr:
		for _, p := range e.Params {
			if p != nil && p.Name == rootName {
				return nil, false
			}
		}
		return exprMentionsPlaceOverlap(e.Body, mutPath)
	case *cst.QuantifierExpr:
		if segs, ok := exprMentionsPlaceOverlap(e.Domain, mutPath); ok {
			return segs, true
		}
		if e.Var == rootName {
			return nil, false
		}
		return exprMentionsPlaceOverlap(e.Body, mutPath)
	default:
		return nil, false
	}
}

func blockMentionsPlaceOverlap(blk *cst.BlockExpr, mutPath []string) ([]string, bool) {
	if blk == nil || len(mutPath) == 0 {
		return nil, false
	}
	rootName := mutPath[0]
	for _, stmt := range blk.Stmts {
		if stmt == nil {
			continue
		}
		switch s := stmt.(type) {
		case *cst.LetStmt:
			if segs, ok := exprMentionsPlaceOverlap(s.Value, mutPath); ok {
				return segs, true
			}
			if patternBindsIdent(s.Pattern, rootName) {
				// Subsequent statements in this block refer to the new shadowed binding.
				return nil, false
			}
		case *cst.AssignStmt:
			if segs, ok := exprMentionsPlaceOverlap(s.Target, mutPath); ok {
				return segs, true
			}
			if segs, ok := exprMentionsPlaceOverlap(s.Value, mutPath); ok {
				return segs, true
			}
		case *cst.ReturnStmt:
			if segs, ok := exprMentionsPlaceOverlap(s.Value, mutPath); ok {
				return segs, true
			}
		case *cst.AssertStmt:
			if segs, ok := exprMentionsPlaceOverlap(s.Expr, mutPath); ok {
				return segs, true
			}
		case *cst.WhileStmt:
			if segs, ok := exprMentionsPlaceOverlap(s.Cond, mutPath); ok {
				return segs, true
			}
			for _, c := range s.Contracts {
				if c != nil {
					if segs, ok := exprMentionsPlaceOverlap(c.Expr, mutPath); ok {
						return segs, true
					}
				}
			}
			if segs, ok := blockMentionsPlaceOverlap(s.Body, mutPath); ok {
				return segs, true
			}
		case *cst.ForStmt:
			if segs, ok := exprMentionsPlaceOverlap(s.Iter, mutPath); ok {
				return segs, true
			}
			if s.Var != rootName {
				for _, c := range s.Contracts {
					if c != nil {
						if segs, ok := exprMentionsPlaceOverlap(c.Expr, mutPath); ok {
							return segs, true
						}
					}
				}
				if segs, ok := blockMentionsPlaceOverlap(s.Body, mutPath); ok {
					return segs, true
				}
			}
		case *cst.ExprStmt:
			if segs, ok := exprMentionsPlaceOverlap(s.Expr, mutPath); ok {
				return segs, true
			}
		}
	}
	return nil, false
}

// checkMutablePlace verifies that expr is a valid variable/field place rooted at a
// mutable binding (or actor `self.<state>` inside `@exclusive`), respects closure/spawn
// capture immutability, and respects Task<T> task-scope depth.
func (tc *typeChecker) checkMutablePlace(expr cst.Expr, span cst.Span, isMutSelfRecv bool) {
	if tc.inContractDepth > 0 {
		tc.errorf(span, "SHR-CONTRACT-IMPURE",
			"contracts, assertions, and quantifiers cannot perform mutations or call mutating methods")
		return
	}
	place, ok := extractPlacePath(expr)
	if !ok {
		if isMutSelfRecv {
			tc.errorf(span, "SHR-MVS-MUT-PLACE",
				"`mut self` method receiver must be a mutable variable or field place")
		} else {
			tc.errorf(span, "SHR-MVS-MUT-PLACE",
				"`mut` argument must be a variable or field place (e.g. `x` or `x.field`)")
		}
		return
	}
	tc.checkMutablePlaceRoot(place, span)
}

func (tc *typeChecker) checkMutablePlaceRoot(place placeInfo, span cst.Span) {
	fn := tc.currentFn()

	if place.isSelf {
		if fn == nil || fn.selfType == nil {
			tc.errorf(span, "SHR-MVS-IMMUTABLE", "`self` is not in scope")
			return
		}
		// Actor state field mutation inside actor method or `impl E for ActorType`.
		if fn.actorDecl != nil {
			if len(place.segments) < 2 {
				tc.errorf(span, "SHR-MVS-IMMUTABLE", "cannot mutate actor `self` directly; mutate a `state` field inside an `@exclusive` method")
				return
			}
			stateName := place.segments[1]
			if !tc.hasActorState(fn.actorDecl, stateName) {
				tc.errorf(span, "SHR-MVS-IMMUTABLE", "`self.%s` is not a mutable state field on actor %q", stateName, fn.actorDecl.Name)
				return
			}
			if !fn.isExclusive {
				tc.errorf(span, "SHR-ACTOR-STATE-DIRECT",
					"non-`@exclusive` actor method cannot access `state` field `self.%s` directly; call a `self.<exclusiveMethod>(...)` instead",
					stateName)
				return
			}
			if tc.closureDepth > 0 || tc.spawnDepth > 0 {
				tc.errorf(span, "SHR-MVS-MUT-CAPTURE",
					"closures and `spawn` blocks cannot mutate actor state `self.%s` directly", stateName)
			}
			return
		}

		// Value method `mut self`.
		if !fn.selfMutable {
			tc.errorf(span, "SHR-MVS-IMMUTABLE",
				"cannot mutate immutable `self` (receiver must be `mut self`)")
			return
		}
		if tc.closureDepth > 0 || tc.spawnDepth > 0 {
			tc.errorf(span, "SHR-MVS-MUT-CAPTURE",
				"closures and `spawn` blocks cannot capture or mutate `mut self`")
		}
		return
	}

	binding := tc.lookupLocal(place.rootName)
	if binding == nil {
		// Undefined identifier is already reported during expression type checking.
		return
	}
	if binding.isDerived || ContainsAnyEffectHandle(binding.typ) {
		tc.errorf(span, "SHR-EFFECT-DERIVED-MUT",
			"derived effect handle %q cannot be mutated", binding.name)
		return
	}
	if !binding.mutable {
		tc.errorf(span, "SHR-MVS-IMMUTABLE",
			"cannot mutate immutable binding %q (declare with `let mut` or `mut` parameter)", binding.name)
		return
	}
	if binding.closureDepth < tc.closureDepth || binding.spawnDepth < tc.spawnDepth {
		tc.errorf(span, "SHR-MVS-MUT-CAPTURE",
			"closures and `spawn` blocks can only capture immutable bindings; cannot mutate %q", binding.name)
		return
	}
	site := mutationSite{depth: tc.taskScopeDepth, span: span}
	if ContainsTask(binding.typ) && binding.taskScopeDepth != tc.taskScopeDepth {
		tc.errorf(span, "SHR-TASK-ESCAPE",
			"binding %q containing `Task<T>` cannot be mutated across nested `task scope` boundaries", binding.name)
		site.reported = true
	}
	binding.mutatedSites = append(binding.mutatedSites, site)
}

// checkAssignTargetMutability verifies an AssignStmt target is mutable and obeys
// actor state, capture, and Task<T> non-escape rules.
func (tc *typeChecker) checkAssignTargetMutability(target cst.Expr, span cst.Span) {
	place, ok := extractRootForAssign(target)
	if !ok {
		return
	}
	tc.checkMutablePlaceRoot(place, span)
}

// checkBindingCapture checks capture immutability, derived handle escape, and
// Task<T> closure-escape when reading a local binding.
func (tc *typeChecker) checkBindingCapture(b *localBinding, span cst.Span) {
	if b == nil {
		return
	}
	if b.closureDepth < tc.closureDepth || b.spawnDepth < tc.spawnDepth {
		if b.mutable {
			tc.errorf(span, "SHR-MVS-MUT-CAPTURE",
				"closures and `spawn` blocks can only capture immutable bindings; %q is mutable (bind an immutable snapshot with `let snap = %s`)",
				b.name, b.name)
		}
		if b.isDerived || ContainsAnyEffectHandle(b.typ) {
			tc.errorf(span, "SHR-EFFECT-DERIVED-ESCAPE",
				"effect handle %q cannot be captured by a closure or `spawn` block", b.name)
		}
	}
	if b.closureDepth < tc.closureDepth {
		b.capturedInClosure = true
		b.capturedSpan = span
		if ContainsTask(b.typ) {
			tc.errorf(span, "SHR-TASK-ESCAPE",
				"binding %q containing `Task<T>` cannot be captured by a closure", b.name)
			b.taskCaptureReported = true
		}
	}
}

// checkSelfCapture checks capture rules when referencing `self` inside a closure or spawn.
func (tc *typeChecker) checkSelfCapture(span cst.Span) {
	fn := tc.currentFn()
	if fn == nil || fn.selfType == nil {
		return
	}
	if (tc.closureDepth > 0 || tc.spawnDepth > 0) && fn.selfMutable {
		tc.errorf(span, "SHR-MVS-MUT-CAPTURE",
			"closures and `spawn` blocks cannot capture `mut self`")
	}
}

// -----------------------------------------------------------------------------
// Leaf-Only `@exclusive` Actor Rules & Actor Body Checking
// -----------------------------------------------------------------------------

func (tc *typeChecker) hasActorState(actor *TypeDeclInfo, name string) bool {
	return tc.lookupActorState(actor, name) != nil
}

func (tc *typeChecker) lookupActorState(actor *TypeDeclInfo, name string) *FieldInfo {
	if actor == nil {
		return nil
	}
	for _, st := range actor.States {
		if st != nil && st.Name == name {
			return st
		}
	}
	return nil
}

// checkActorSelfFieldAccess checks `self.<field>` when `self` has an actor type.
// It returns (fieldType, handled).
func (tc *typeChecker) checkActorSelfFieldAccess(actor *TypeDeclInfo, fieldName string, span cst.Span) (Type, bool) {
	if actor == nil {
		return nil, false
	}
	st := tc.lookupActorState(actor, fieldName)
	if st == nil {
		return nil, false
	}

	fn := tc.currentFn()
	if fn == nil {
		return st.Type, true
	}

	switch fn.inContract {
	case contractActorCtorRequires:
		tc.errorf(span, "SHR-ACTOR-REQ-STATE",
			"actor constructor `requires` cannot reference `self.%s`", fieldName)
		return st.Type, true
	case contractRequires:
		if fn.isActorMethod {
			tc.errorf(span, "SHR-ACTOR-REQ-STATE",
				"actor method `requires` cannot reference mutable `self` state field `self.%s`", fieldName)
			return st.Type, true
		}
	case contractActorStateInit:
		if !fn.initializedActorStates[fieldName] {
			tc.errorf(span, "SHR-ACTOR-STATE-UNINIT",
				"actor state initializer for %q cannot read uninitialized state field `self.%s`",
				fn.initStateName, fieldName)
		}
		return st.Type, true
	case contractActorInvariant:
		// All state fields are initialized when checking actor invariants.
		return st.Type, true
	case contractEnsures:
		// Non-@exclusive actor methods cannot read mutable actor state directly in ensures (including old(...)).
		if !fn.isExclusive {
			tc.errorf(span, "SHR-ACTOR-STATE-DIRECT",
				"non-`@exclusive` actor method `ensures` cannot access `state` field `self.%s` directly",
				fieldName)
		}
		return st.Type, true
	}

	if tc.closureDepth > 0 || tc.spawnDepth > 0 {
		tc.errorf(span, "SHR-MVS-MUT-CAPTURE",
			"closures and `spawn` blocks cannot capture or read mutable actor state `self.%s`", fieldName)
		return st.Type, true
	}

	// Normal method body (or loop contract / assert inside method body).
	if !fn.isExclusive {
		tc.errorf(span, "SHR-ACTOR-STATE-DIRECT",
			"non-`@exclusive` actor method cannot access `state` field `self.%s` directly; call a `self.<exclusiveMethod>(...)` instead",
			fieldName)
	}
	return st.Type, true
}

func (tc *typeChecker) actorSelfNamedType(actor *TypeDeclInfo) *NamedType {
	var args []Type
	for _, tp := range actor.TypeParams {
		if tp != nil && !tp.IsEffectRow {
			args = append(args, &TypeParamType{Name: tp.Name, Bounds: tp.Bounds})
		}
	}
	return &NamedType{
		Module: actor.Module,
		Name:   actor.Name,
		Kind:   SymActor,
		Args:   args,
	}
}

func (tc *typeChecker) checkActorDecl(d *cst.ActorDecl, td *TypeDeclInfo) {
	if d == nil || td == nil {
		return
	}
	actorTP := buildTypeParamMap(td.TypeParams)
	actorSelf := tc.actorSelfNamedType(td)

	// 1. Actor constructor `requires`: only ctor params in scope (no `self`), pure effects {}.
	if len(d.Requires) > 0 {
		tc.pushFn(&fnContext{
			name:              d.Name,
			returnType:        TypeUnit,
			declaredEffects:   EmptyEffectRow(),
			actorDecl:         td,
			inContract:        contractActorCtorRequires,
			typeParams:        actorTP,
			hasTypeParamScope: true,
		})
		tc.pushScope()
		for _, cp := range td.CtorParams {
			tc.bindLocal(&localBinding{
				name:        cp.Name,
				typ:         cp.Type,
				mutable:     false,
				isCtorParam: true,
			})
		}
		for _, req := range d.Requires {
			if req != nil {
				tc.checkContractClause(req, contractActorCtorRequires)
			}
		}
		tc.popScope()
		tc.popFn()
	}

	// 2. State initializers & actor invariants: ctor params + earlier `self.<state>` in scope, pure effects {}.
	initCtx := &fnContext{
		name:                   d.Name,
		returnType:             TypeUnit,
		declaredEffects:        EmptyEffectRow(),
		actorDecl:              td,
		selfType:               actorSelf,
		inContract:             contractActorStateInit,
		initializedActorStates: make(map[string]bool),
		typeParams:             actorTP,
		hasTypeParamScope:      true,
	}
	tc.pushFn(initCtx)
	tc.pushScope()
	for _, cp := range td.CtorParams {
		tc.bindLocal(&localBinding{
			name:        cp.Name,
			typ:         cp.Type,
			mutable:     false,
			isCtorParam: true,
		})
	}
	tc.inContractDepth++
	for i, st := range d.States {
		if st == nil {
			continue
		}
		initCtx.initStateName = st.Name
		if st.Init != nil {
			var expected Type = TypeError
			if i < len(td.States) && td.States[i] != nil {
				expected = td.States[i].Type
			}
			initType, initEff := tc.checkExpr(st.Init, expected)
			if !IsErrorType(expected) && !IsErrorType(initType) {
				if ok, reported := tc.checkSubtype(initType, expected, nil, false, st.Init.NodeSpan()); !ok && !reported {
					tc.errorf(st.Init.NodeSpan(), "SHR-TYPE-MISMATCH",
						"actor state %q initializer has type `%s`, expected `%s`",
						st.Name, tc.displayType(initType), tc.displayType(expected))
				}
			}
			if !initEff.IsEmpty() {
				tc.errorf(st.Init.NodeSpan(), "SHR-CONTRACT-IMPURE",
					"actor state %q initializer must be pure (`effects {}`), got %s",
					st.Name, initEff.String())
			}
		}
		initCtx.initializedActorStates[st.Name] = true
	}
	tc.inContractDepth--

	tc.currentFn().inContract = contractActorInvariant
	for _, inv := range d.Invariants {
		if inv != nil {
			tc.checkContractClause(inv, contractActorInvariant)
		}
	}
	tc.popScope()
	tc.popFn()

	// 3. Actor methods.
	for i, m := range d.Methods {
		if m == nil {
			continue
		}
		var sig *FnSig
		if i < len(td.Methods) {
			sig = td.Methods[i]
		} else {
			for _, cand := range td.Methods {
				if cand != nil && cand.Decl == m {
					sig = cand
					break
				}
			}
		}
		if sig == nil {
			continue
		}
		tc.checkActorMethod(td, actorSelf, sig, m)
	}
}

func (tc *typeChecker) checkActorMethod(actor *TypeDeclInfo, actorSelf Type, sig *FnSig, m *cst.FnDecl) {
	tpMap := buildTypeParamMap(actor.TypeParams, sig.TypeParams)
	declaredEff := sig.Effects
	if declaredEff == nil {
		declaredEff = EmptyEffectRow()
	}

	ctx := &fnContext{
		name:              actor.Name + "." + sig.Name,
		returnType:        sig.Return,
		declaredEffects:   declaredEff,
		isExclusive:       sig.IsExclusive,
		isActorMethod:     true,
		actorDecl:         actor,
		selfType:          actorSelf,
		selfMutable:       false,
		typeParams:        tpMap,
		hasTypeParamScope: true,
	}
	tc.pushFn(ctx)
	tc.pushScope()

	// Actor immutable constructor parameters are in scope across requires, ensures, and body.
	for _, cp := range actor.CtorParams {
		tc.bindLocal(&localBinding{
			name:        cp.Name,
			typ:         cp.Type,
			mutable:     false,
			isCtorParam: true,
		})
	}
	paramBindingIDs := make(map[string]int)
	for _, p := range sig.Params {
		if p == nil || p.IsSelf {
			continue
		}
		b := &localBinding{
			name:          p.Name,
			typ:           p.Type,
			mutable:       p.Mutable,
			isModeBEffect: isEffectNamedType(p.Type),
		}
		tc.bindLocal(b)
		if b.id != 0 {
			paramBindingIDs[p.Name] = b.id
		}
	}
	declaredEff = bindUsesIDsInRow(declaredEff, paramBindingIDs)
	ctx.declaredEffects = declaredEff

	// Check requires / ensures contracts.
	tc.checkFnContracts(m.Contracts, sig.Return)

	// Check method body.
	if m.Body != nil {
		ctx.inContract = contractNone
		ctx.allowOld = false
		_, bodyEff := tc.checkBlockExpr(m.Body, TypeUnit, true)

		if sig.IsExclusive {
			if !bodyEff.IsEmpty() {
				tc.errorf(m.Span, "SHR-ACTOR-EXCL-EFFECT",
					"`@exclusive` actor method `%s.%s` body must be strictly pure (`effects {}`), got %s",
					actor.Name, sig.Name, bodyEff.String())
			}
		} else {
			tc.checkEffectSubsumption(m.Span, bodyEff, declaredEff, ctx.name)
		}

		if !isUnitOrError(sig.Return) && !blockDefinitelyReturns(m.Body) {
			tc.errorf(m.Span, "SHR-TYPE-RETURN",
				"actor method `%s.%s` must return a value of type `%s` on all paths",
				actor.Name, sig.Name, tc.displayType(sig.Return))
		}
	}

	tc.popScope()
	tc.popFn()
}
