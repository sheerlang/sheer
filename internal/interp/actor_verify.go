package interp

import (
	"context"
	"fmt"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/sir"
)

func cloneNamedFields(fields []NamedField) []NamedField {
	if fields == nil {
		return nil
	}
	out := make([]NamedField, len(fields))
	for i, f := range fields {
		out[i] = NamedField{Name: f.Name, Val: cloneVal(f.Val)}
	}
	return out
}

func buildActorTypeEnv(td *sir.TypeDeclInfo, typeArgs []sir.Type) []TypeArgBinding {
	if td == nil {
		return nil
	}
	var env []TypeArgBinding
	argIdx := 0
	for _, tp := range td.TypeParams {
		if tp == nil || tp.IsEffectRow {
			continue
		}
		if argIdx < len(typeArgs) {
			env = append(env, TypeArgBinding{Name: tp.Name, Type: typeArgs[argIdx]})
		}
		argIdx++
	}
	return env
}

// CheckActorCtorRequires evaluates an actor constructor's `requires` clauses in
// isolation before state initialization. Returns (false, nil) ONLY when a
// `requires` expression cleanly evaluates to `false`; any runtime/contract trap
// raised while evaluating a clause (e.g., helper precondition, division by zero,
// step limit, cancellation) is returned as (false, trap).
func (r *Runtime) CheckActorCtorRequires(
	ctx context.Context,
	modPath, actorName string,
	typeArgs []sir.Type,
	ctorArgs []Value,
) (bool, *TrapError) {
	ctx = r.resolveContext(ctx)
	mod := r.prog.CanonicalModule(modPath)
	td := r.prog.LookupType(modPath, actorName)
	decl := r.actorDeclIndex[declKey(modPath, actorName)]
	if mod == nil || td == nil || decl == nil {
		return false, NewTrap(TrapRuntime, cst.Span{}, fmt.Sprintf("unknown actor `%s`", declKey(modPath, actorName)))
	}
	if len(ctorArgs) != len(td.CtorParams) {
		return false, NewTrap(TrapRuntime, decl.Span,
			fmt.Sprintf("actor `%s` expects %d argument(s), got %d", actorName, len(td.CtorParams), len(ctorArgs))).WithLocation(mod.FilePath, decl.Span)
	}

	ctorFields := make([]NamedField, len(td.CtorParams))
	ctorScope := &evalScope{}
	for i, p := range td.CtorParams {
		val := cloneVal(ctorArgs[i])
		ctorFields[i] = NamedField{Name: p.Name, Val: val}
		ctorScope.define(p.Name, val, false)
	}

	ah := &ActorHandle{
		Module:     modPath,
		Name:       actorName,
		TypeArgs:   cloneTypeArgs(typeArgs),
		CtorParams: ctorFields,
		Decl:       decl,
		SirInfo:    td,
		Mod:        mod,
	}

	exec := r.newExecState(nil, mod.IsTestFile)
	frame := &evalFrame{
		exec:     exec,
		ctx:      ctx,
		mod:      mod,
		scope:    ctorScope,
		effEnv:   nil,
		typeEnv:  buildActorTypeEnv(td, typeArgs),
		selfSlot: &EnvSlot{Name: "self", Val: ah, Mutable: false},
		actor:    ah,
	}

	for _, c := range decl.Requires {
		if c == nil || c.Kind != cst.ClauseRequires {
			continue
		}
		val, _, trap := frame.evalExpr(c.Expr)
		if trap != nil {
			return false, trap.WithLocation(mod.FilePath, c.Span)
		}
		bv, ok := val.(BoolVal)
		if !ok {
			return false, frame.trapAt(TrapRuntime, c.Span, "requires clause did not evaluate to Bool")
		}
		if !bool(bv) {
			return false, nil
		}
	}
	return true, nil
}

// InstantiateActor constructs an actor using exact interpreter semantics
// (constructor `requires`, `state` initializers, and initial `invariant`s).
func (r *Runtime) InstantiateActor(
	ctx context.Context,
	modPath, actorName string,
	typeArgs []sir.Type,
	ctorArgs []Value,
) (*ActorHandle, *TrapError) {
	ctx = r.resolveContext(ctx)
	mod := r.prog.CanonicalModule(modPath)
	if mod == nil {
		return nil, NewTrap(TrapRuntime, cst.Span{}, fmt.Sprintf("module %q not found", modPath))
	}
	decl := r.actorDeclIndex[declKey(modPath, actorName)]
	var span cst.Span
	if decl != nil {
		span = decl.Span
	}
	clonedArgs := make([]Value, len(ctorArgs))
	for i, a := range ctorArgs {
		clonedArgs[i] = cloneVal(a)
	}

	exec := r.newExecState(nil, mod.IsTestFile)
	rootFrame := &evalFrame{
		exec:   exec,
		ctx:    ctx,
		mod:    mod,
		scope:  &evalScope{},
		effEnv: nil,
	}
	val, trap := rootFrame.evalActorCtor(modPath, actorName, typeArgs, clonedArgs, span)
	if trap != nil {
		return nil, trap.WithLocation(mod.FilePath, span)
	}
	ah, ok := val.(*ActorHandle)
	if !ok || ah == nil {
		return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("actor `%s` constructor did not yield an ActorHandle", actorName)).WithLocation(mod.FilePath, span)
	}
	return ah, nil
}

// CloneActorAtState creates a fresh, independent ActorHandle sharing proto's
// immutable identity and constructor parameters with a deep-cloned state slice.
func (r *Runtime) CloneActorAtState(proto *ActorHandle, state []NamedField) *ActorHandle {
	if proto == nil {
		return nil
	}
	return &ActorHandle{
		Module:     proto.Module,
		Name:       proto.Name,
		TypeArgs:   cloneTypeArgs(proto.TypeArgs),
		CtorParams: cloneNamedFields(proto.CtorParams),
		State:      cloneNamedFields(state),
		Decl:       proto.Decl,
		SirInfo:    proto.SirInfo,
		Mod:        proto.Mod,
	}
}

// CheckActorActionRequires evaluates an `@exclusive` actor action's `requires`
// clauses before executing its body. Returns (false, nil) ONLY when a `requires`
// expression cleanly evaluates to `false`; any trap inside a `requires` clause
// (e.g. helper `requires` violation, overflow, step limit, cancellation) is
// returned as (false, trap).
func (r *Runtime) CheckActorActionRequires(
	ctx context.Context,
	ah *ActorHandle,
	actionMod string,
	sig *sir.FnSig,
	args []Value,
) (bool, *TrapError) {
	ctx = r.resolveContext(ctx)
	if ah == nil {
		return false, NewTrap(TrapRuntime, cst.Span{}, "nil actor handle")
	}
	if sig == nil || sig.Decl == nil {
		return false, NewTrap(TrapRuntime, cst.Span{}, "missing actor action declaration")
	}
	mod := r.prog.CanonicalModule(actionMod)
	if mod == nil {
		return false, NewTrap(TrapRuntime, sig.Decl.Span, fmt.Sprintf("module %q not found", actionMod))
	}

	ctorScope := &evalScope{}
	for _, cp := range ah.CtorParams {
		ctorScope.define(cp.Name, cloneVal(cp.Val), false)
	}
	paramScope := &evalScope{parent: ctorScope}
	nonSelfParams := nonSelfParamList(sig.Params)
	if len(args) != len(nonSelfParams) {
		return false, NewTrap(TrapRuntime, sig.Decl.Span,
			fmt.Sprintf("method `%s.%s` expects %d argument(s), got %d", ah.Name, sig.Name, len(nonSelfParams), len(args))).WithLocation(mod.FilePath, sig.Decl.Span)
	}
	for i, p := range nonSelfParams {
		paramScope.define(p.Name, cloneVal(args[i]), p.Mutable)
	}

	exec := r.newExecState(nil, mod.IsTestFile)
	frame := &evalFrame{
		exec:     exec,
		ctx:      ctx,
		mod:      mod,
		scope:    paramScope,
		effEnv:   nil,
		typeEnv:  buildActorTypeEnv(ah.SirInfo, ah.TypeArgs),
		selfSlot: &EnvSlot{Name: "self", Val: ah, Mutable: false},
		actor:    ah,
	}

	for _, c := range sig.Decl.Contracts {
		if c == nil || c.Kind != cst.ClauseRequires {
			continue
		}
		val, _, trap := frame.evalExpr(c.Expr)
		if trap != nil {
			return false, trap.WithLocation(mod.FilePath, c.Span)
		}
		bv, ok := val.(BoolVal)
		if !ok {
			return false, frame.trapAt(TrapRuntime, c.Span, "requires clause did not evaluate to Bool")
		}
		if !bool(bv) {
			return false, nil
		}
	}
	return true, nil
}

// EvalActorExclusiveAction executes an `@exclusive` actor action using exact
// interpreter semantics, returning the committed state on success or the
// uncommitted working state on trap (while keeping ah.State unpoisoned).
func (r *Runtime) EvalActorExclusiveAction(
	ctx context.Context,
	ah *ActorHandle,
	actionMod string,
	sig *sir.FnSig,
	args []Value,
) (ret Value, committed []NamedField, uncommitted []NamedField, trap *TrapError) {
	ctx = r.resolveContext(ctx)
	if ah == nil {
		return nil, nil, nil, NewTrap(TrapRuntime, cst.Span{}, "nil actor handle")
	}
	if sig == nil || sig.Decl == nil {
		return nil, nil, nil, NewTrap(TrapRuntime, cst.Span{}, "missing `@exclusive` action declaration")
	}
	mod := r.prog.CanonicalModule(actionMod)
	if mod == nil {
		return nil, nil, nil, NewTrap(TrapRuntime, sig.Decl.Span, fmt.Sprintf("module %q not found", actionMod))
	}

	clonedArgs := make([]Value, len(args))
	for i, a := range args {
		clonedArgs[i] = cloneVal(a)
	}

	exec := r.newExecState(nil, mod.IsTestFile)
	rootFrame := &evalFrame{
		exec:   exec,
		ctx:    ctx,
		mod:    mod,
		scope:  &evalScope{},
		effEnv: nil,
	}

	typeEnv := buildActorTypeEnv(ah.SirInfo, ah.TypeArgs)
	retVal, _, uncomm, exTrap := rootFrame.evalActorExclusiveWithUncommitted(ah, mod, sig, clonedArgs, typeEnv, sig.Decl.Span)
	if exTrap != nil {
		return nil, ah.CloneState(), uncomm, exTrap.WithLocation(mod.FilePath, sig.Decl.Span)
	}
	return retVal, ah.CloneState(), nil, nil
}

// EvalFunctionWithMut executes a function, associated function, or value/actor
// method and returns the return value together with the post-call `self` value
// and post-call argument values (capturing `mut` out-parameter updates).
func (r *Runtime) EvalFunctionWithMut(
	ctx context.Context,
	modPath, fnName string,
	selfVal Value,
	args []Value,
	effEnv *EffectEnv,
) (ret Value, finalSelf Value, finalArgs []Value, trap *TrapError) {
	ctx = r.resolveContext(ctx)
	mod := r.prog.CanonicalModule(modPath)
	if mod == nil {
		return nil, nil, nil, NewTrap(TrapRuntime, cst.Span{}, fmt.Sprintf("module %q not found", modPath))
	}

	sig, rTrap := r.resolveCallableFn(mod, fnName)
	if rTrap != nil {
		return nil, nil, nil, rTrap
	}
	var callSpan cst.Span
	if sig.Decl != nil {
		callSpan = sig.Decl.Span
	}

	clonedArgs := make([]Value, len(args))
	for i, a := range args {
		clonedArgs[i] = cloneVal(a)
	}
	clonedSelf := cloneVal(selfVal)

	exec := r.newExecState(r.host, mod.IsTestFile)
	rootFrame := &evalFrame{
		exec:   exec,
		ctx:    ctx,
		mod:    mod,
		scope:  &evalScope{},
		effEnv: effEnv,
	}

	wrappedArgs, wrapTrap := rootFrame.wrapModeBArgs(sig, nil, clonedArgs, effEnv, callSpan)
	if wrapTrap != nil {
		return nil, clonedSelf, clonedArgs, wrapTrap.WithLocation(mod.FilePath, callSpan)
	}

	var recvType sir.Type
	if sig.HasSelf && clonedSelf != nil {
		recvType = rootFrame.runtimeTypeOfVal(clonedSelf, nil)
	}
	calleeRowEnv, calleeTypeEnv := rootFrame.computeCallEnvs(sig, recvType, nil, nil, wrappedArgs)

	if sig.HasSelf {
		if ah, isActor := clonedSelf.(*ActorHandle); isActor && ah != nil {
			if sig.IsExclusive {
				retVal, fArgs, _, exTrap := rootFrame.evalActorExclusiveWithUncommitted(ah, mod, sig, wrappedArgs, calleeTypeEnv, callSpan)
				if exTrap != nil {
					return nil, ah, fArgs, exTrap.WithLocation(mod.FilePath, callSpan)
				}
				return retVal, ah, fArgs, nil
			}
			retVal, fArgs, neTrap := rootFrame.evalActorNonExclusive(ah, mod, sig, wrappedArgs, effEnv, calleeRowEnv, calleeTypeEnv, callSpan)
			if neTrap != nil {
				return nil, ah, fArgs, neTrap.WithLocation(mod.FilePath, callSpan)
			}
			return retVal, ah, fArgs, nil
		}
	}

	retVal, fSelf, fArgs, callTrap := rootFrame.callFnSig(mod, sig, clonedSelf, wrappedArgs, effEnv, calleeRowEnv, calleeTypeEnv, callSpan)
	if callTrap != nil {
		return nil, fSelf, fArgs, callTrap.WithLocation(mod.FilePath, callSpan)
	}
	return retVal, fSelf, fArgs, nil
}

// EvalContractClause evaluates a single pure contract expression (`requires`,
// `ensures`, `invariant`, or `where` wrapped as a ContractClause) against the
// supplied post-state bindings, pre-state (`old(...)`) bindings, `self`, and
// actor state slices. Returns (passed, nil) on clean Bool evaluation, or
// (false, trap) if evaluation traps.
func (r *Runtime) EvalContractClause(
	ctx context.Context,
	modPath string,
	clause *cst.ContractClause,
	postBindings, oldBindings []EnvSlot,
	postSelf, oldSelf Value,
	postActorState, oldActorState []NamedField,
) (bool, *TrapError) {
	ctx = r.resolveContext(ctx)
	if clause == nil || clause.Expr == nil {
		return false, NewTrap(TrapRuntime, cst.Span{}, "nil contract clause")
	}
	mod := r.prog.CanonicalModule(modPath)
	if mod == nil {
		return false, NewTrap(TrapRuntime, clause.Span, fmt.Sprintf("module %q not found", modPath))
	}

	postScope := &evalScope{}
	for _, b := range postBindings {
		postScope.define(b.Name, cloneVal(b.Val), b.Mutable)
	}
	oldScope := &evalScope{}
	for _, b := range oldBindings {
		oldScope.define(b.Name, cloneVal(b.Val), b.Mutable)
	}

	var postSelfSlot, oldSelfSlot *EnvSlot
	var postActor *ActorHandle
	if postSelf != nil {
		cs := cloneVal(postSelf)
		postSelfSlot = &EnvSlot{Name: "self", Val: cs, Mutable: false}
		if ah, ok := cs.(*ActorHandle); ok {
			postActor = ah
		}
	}
	if oldSelf != nil {
		oldSelfSlot = &EnvSlot{Name: "self", Val: cloneVal(oldSelf), Mutable: false}
	}

	exec := r.newExecState(nil, mod.IsTestFile)
	frame := &evalFrame{
		exec:              exec,
		ctx:               ctx,
		mod:               mod,
		scope:             postScope,
		effEnv:            nil,
		selfSlot:          postSelfSlot,
		actor:             postActor,
		actorWorkingState: cloneNamedFields(postActorState),
		oldSnap: &oldSnapshot{
			scope:      oldScope,
			selfSlot:   oldSelfSlot,
			actorState: cloneNamedFields(oldActorState),
		},
		ensuresBaseScope: postScope,
	}

	val, _, trap := frame.evalExpr(clause.Expr)
	if trap != nil {
		return false, trap.WithLocation(mod.FilePath, clause.Span)
	}
	bv, ok := val.(BoolVal)
	if !ok {
		return false, frame.trapAt(TrapRuntime, clause.Span, "contract clause did not evaluate to Bool")
	}
	return bool(bv), nil
}

// EvalTypeFrom invokes a refined type wrapper's built-in `Type.from(innerVal)`
// constructor using exact interpreter semantics.
func (r *Runtime) EvalTypeFrom(
	ctx context.Context,
	modPath, typeName string,
	typeArgs []sir.Type,
	innerVal Value,
) (Value, *TrapError) {
	ctx = r.resolveContext(ctx)
	mod := r.prog.CanonicalModule(modPath)
	if mod == nil {
		return nil, NewTrap(TrapRuntime, cst.Span{}, fmt.Sprintf("module %q not found", modPath))
	}
	td := r.prog.LookupType(modPath, typeName)
	if td == nil || td.Kind != sir.SymTypeWrapper {
		return nil, NewTrap(TrapRuntime, cst.Span{}, fmt.Sprintf("type wrapper `%s` not found in module %q", typeName, modPath))
	}
	var span cst.Span
	if decl := r.typeDeclIndex[declKey(modPath, typeName)]; decl != nil {
		span = decl.Span
	}
	exec := r.newExecState(nil, mod.IsTestFile)
	frame := &evalFrame{
		exec:   exec,
		ctx:    ctx,
		mod:    mod,
		scope:  &evalScope{},
		effEnv: nil,
	}
	val, trap := frame.evalTypeWrapperFrom(td, typeArgs, cloneVal(innerVal), span)
	if trap != nil {
		return nil, trap.WithLocation(mod.FilePath, span)
	}
	return val, nil
}
