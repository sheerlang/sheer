package verify

import (
	"context"
	"fmt"
	"slices"
	"time"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/interp"
	"github.com/sheerlang/sheer/internal/sir"
	"github.com/sheerlang/sheer/internal/vir"
)

type bfsNode struct {
	id         int
	depth      int
	proto      *interp.ActorHandle
	ctorArgs   []interp.Value
	state      []interp.NamedField
	parentID   int
	actionName string
	actionArgs []interp.Value
}

// RunL3 executes the built-in Pure-Go bounded explicit-state BFS model checker
// over all `@exclusive` actor transitions in virProg using internal/interp directly.
func RunL3(ctx context.Context, prog *sir.Program, virProg *vir.Program, opts L3Options) ([]L3ActorResult, error) {
	if prog == nil {
		return nil, fmt.Errorf("RunL3: nil SIR program")
	}
	if virProg == nil {
		return nil, fmt.Errorf("RunL3: nil VIR program")
	}
	if len(virProg.Actors) == 0 {
		return nil, nil
	}
	if ctx == nil {
		ctx = context.Background()
	}
	opts = normalizeL3Options(opts)

	hasExecutableActor := false
	for _, actor := range virProg.Actors {
		if actor != nil && !actor.SkippedDependency {
			hasExecutableActor = true
			break
		}
	}

	var rt *interp.Runtime
	if hasExecutableActor {
		var err error
		rt, err = interp.New(prog, interp.Options{
			StepLimit: opts.StepLimitPerTransition,
			Context:   ctx,
		})
		if err != nil {
			return nil, err
		}
	}

	results := make([]L3ActorResult, 0, len(virProg.Actors))
	for _, actor := range virProg.Actors {
		if actor == nil {
			continue
		}
		if actor.SkippedDependency {
			results = append(results, L3ActorResult{
				Module:       actor.Module,
				Actor:        actor.Name,
				Package:      actor.Package,
				IsDependency: true,
				File:         actor.File,
				Span:         actor.Span,
				Status:       L3SkippedDependency,
				Detail:       "dependency actor skipped in default L3 mode (pass --verify-deps to model-check)",
			})
			continue
		}
		results = append(results, runL3Actor(ctx, prog, rt, actor, opts))
	}
	return results, nil
}

func runL3Actor(
	ctx context.Context,
	prog *sir.Program,
	rt *interp.Runtime,
	actor *vir.ActorMachine,
	opts L3Options,
) L3ActorResult {
	start := time.Now()
	res := L3ActorResult{
		Module:       actor.Module,
		Actor:        actor.Name,
		Package:      actor.Package,
		IsDependency: actor.IsDependency,
		File:         actor.File,
		Span:         actor.Span,
	}
	defer func() {
		res.DurationMs = time.Since(start).Milliseconds()
	}()

	// P0-6: Copy all non-@exclusive skipped methods honestly; never execute them atomically.
	for _, sm := range actor.SkippedMethods {
		res.SkippedMethods = append(res.SkippedMethods, L3SkippedMethod{
			Method: sm.MethodName,
			Span:   sm.Span,
			Reason: L3Status(sm.Reason),
		})
	}

	// P1-11: Actor-shape pre-check (generic actor, FnType/Actor/Effect/Interface fields).
	if actor.UnsupportedShape != "" {
		res.Status = L3DegradedUnsupportedActorShape
		res.Detail = actor.UnsupportedShape
		return res
	}
	if actor.Decl == nil {
		res.Status = L3DegradedUnsupportedActorShape
		res.Detail = "missing actor AST declaration"
		return res
	}

	// Cancellation check before beginning enumeration.
	if ctx.Err() != nil {
		res.Status = L3DegradedCancelled
		res.Detail = ctx.Err().Error()
		return res
	}

	var hitBoundCap bool
	var boundCapDetail string
	var hasUnboundedDomain bool
	var unboundedDetail string

	// Extract constructor `requires` clauses and enumerate finite constructor domains.
	var ctorReqExprs []cst.Expr
	for _, rc := range actor.Decl.Requires {
		if rc != nil && rc.Kind == cst.ClauseRequires && rc.Expr != nil {
			ctorReqExprs = append(ctorReqExprs, rc.Expr)
		}
	}

	modConstEnv := buildModuleConstIntEnv(prog, actor.Module)
	ctorDom := enumerateParamDomains(ctx, prog, rt, actor.CtorParams, ctorReqExprs, modConstEnv, opts)
	switch ctorDom.status {
	case domainCancelled:
		res.Status = L3DegradedCancelled
		res.Detail = ctorDom.detail
		return res
	case domainStepLimit:
		res.Status = L3DegradedStepLimit
		res.Detail = ctorDom.detail
		return res
	case domainTrap:
		res.Status = L3Refuted
		res.Detail = ctorDom.trap.Error()
		res.Trace = []L3TraceStep{{
			Step:        0,
			Action:      actor.Name,
			TrapCode:    ctorDom.trap.Code,
			TrapMessage: ctorDom.trap.Message,
		}}
		return res
	case domainUnbounded:
		res.Status = L3DegradedUnboundedDomain
		res.Detail = ctorDom.detail
		return res
	case domainBoundCap:
		hitBoundCap = true
		boundCapDetail = ctorDom.detail
	}

	visited := make(map[string]bool)
	var nodes []bfsNode
	var queue []int

	// Enumerate initial actor states from valid constructor argument tuples.
	for _, ctorArgs := range ctorDom.tuples {
		if ctx.Err() != nil {
			res.Status = L3DegradedCancelled
			res.Detail = ctx.Err().Error()
			return res
		}

		// Step 1: Check actor constructor `requires` cleanly before instantiation.
		enabled, trap := rt.CheckActorCtorRequires(ctx, actor.Module, actor.Name, nil, ctorArgs)
		if trap != nil {
			if trap.Code == interp.TrapCancelled {
				res.Status = L3DegradedCancelled
				res.Detail = trap.Message
				return res
			}
			if trap.Code == interp.TrapStepLimit {
				res.Status = L3DegradedStepLimit
				res.Detail = trap.Error()
				return res
			}
			// Any other trap inside constructor requires is a real refutation.
			res.Status = L3Refuted
			res.Detail = trap.Error()
			res.InitCtorArgs = formatSheerArgs(ctorArgs)
			res.Trace = []L3TraceStep{{
				Step:        0,
				Action:      actor.Name,
				Args:        res.InitCtorArgs,
				TrapCode:    trap.Code,
				TrapMessage: trap.Message,
			}}
			return res
		}
		if !enabled {
			continue
		}

		// Step 2: Instantiate actor (evaluates state initializers and initial invariants).
		ah, trap := rt.InstantiateActor(ctx, actor.Module, actor.Name, nil, ctorArgs)
		if trap != nil {
			if trap.Code == interp.TrapCancelled {
				res.Status = L3DegradedCancelled
				res.Detail = trap.Message
				return res
			}
			if trap.Code == interp.TrapStepLimit {
				res.Status = L3DegradedStepLimit
				res.Detail = trap.Error()
				return res
			}
			res.Status = L3Refuted
			res.Detail = trap.Error()
			res.InitCtorArgs = formatSheerArgs(ctorArgs)
			res.Trace = []L3TraceStep{{
				Step:        0,
				Action:      actor.Name,
				Args:        res.InitCtorArgs,
				TrapCode:    trap.Code,
				TrapMessage: trap.Message,
			}}
			return res
		}

		st := ah.CloneState()
		key := EncodeCanonicalState(ah.CtorParams, st)
		if visited[key] {
			continue
		}
		if len(nodes) >= opts.MaxStates {
			hitBoundCap = true
			if boundCapDetail == "" {
				boundCapDetail = fmt.Sprintf("reached L3 MaxStates (%d) during actor initialization", opts.MaxStates)
			}
			break
		}
		visited[key] = true
		id := len(nodes)
		nodes = append(nodes, bfsNode{
			id:       id,
			depth:    0,
			proto:    ah,
			ctorArgs: cloneValueSlice(ctorArgs),
			state:    st,
			parentID: -1,
		})
		queue = append(queue, id)
	}

	res.StatesExplored = len(nodes)
	if len(nodes) == 0 {
		if hitBoundCap {
			res.Status = L3DegradedBoundCap
			res.Detail = boundCapDetail
			return res
		}
		res.Status = L3Refuted
		res.Detail = "actor constructor requires is unsatisfiable (0 valid initial states)"
		return res
	}

	// Pre-extract action requires CST expressions in deterministic ExclusiveActions order.
	actionReqExprs := make([][]cst.Expr, len(actor.ExclusiveActions))
	for i, act := range actor.ExclusiveActions {
		if act.Sig != nil && act.Sig.Decl != nil {
			for _, c := range act.Sig.Decl.Contracts {
				if c != nil && c.Kind == cst.ClauseRequires && c.Expr != nil {
					actionReqExprs[i] = append(actionReqExprs[i], c.Expr)
				}
			}
		}
	}

	// Deterministic FIFO BFS over `@exclusive` transitions.
	for head := 0; head < len(queue); head++ {
		if ctx.Err() != nil {
			res.Status = L3DegradedCancelled
			res.Detail = ctx.Err().Error()
			return res
		}
		nodeID := queue[head]
		node := nodes[nodeID]
		if node.depth > res.MaxDepthSeen {
			res.MaxDepthSeen = node.depth
		}

		for actIdx, act := range actor.ExclusiveActions {
			if ctx.Err() != nil {
				res.Status = L3DegradedCancelled
				res.Detail = ctx.Err().Error()
				return res
			}
			if act.Sig == nil {
				continue
			}

			// Build concrete integer environment for action parameter domain derivation
			// (module constants + concrete actor ctor params + current state fields).
			actIntEnv := buildModuleConstIntEnv(prog, act.ActionMod)
			for _, cp := range node.proto.CtorParams {
				bindValueToIntEnv(actIntEnv, cp.Name, cp.Val)
			}
			for _, sf := range node.state {
				bindValueToIntEnv(actIntEnv, "self."+sf.Name, sf.Val)
			}

			actDom := enumerateParamDomains(ctx, prog, rt, act.NonSelfParams, actionReqExprs[actIdx], actIntEnv, opts)
			switch actDom.status {
			case domainCancelled:
				res.Status = L3DegradedCancelled
				res.Detail = actDom.detail
				return res
			case domainStepLimit:
				res.Status = L3DegradedStepLimit
				res.Detail = actDom.detail
				return res
			case domainTrap:
				attachRefutation(&res, nodes, nodeID, act.Sig.Name, nil, nil, nil, actDom.trap)
				return res
			case domainUnbounded:
				hasUnboundedDomain = true
				if unboundedDetail == "" {
					unboundedDetail = fmt.Sprintf("action `%s`: %s", act.Sig.Name, actDom.detail)
				}
				// Continue checking remaining actions so we can still catch real refutations.
				continue
			case domainBoundCap:
				hitBoundCap = true
				if boundCapDetail == "" {
					boundCapDetail = fmt.Sprintf("action `%s`: %s", act.Sig.Name, actDom.detail)
				}
			}

			for _, args := range actDom.tuples {
				if ctx.Err() != nil {
					res.Status = L3DegradedCancelled
					res.Detail = ctx.Err().Error()
					return res
				}

				ah := rt.CloneActorAtState(node.proto, node.state)

				// P0-6 STEP 1: Evaluate action `requires` strictly in isolation before the body.
				enabled, trap := rt.CheckActorActionRequires(ctx, ah, act.ActionMod, act.Sig, args)
				if trap != nil {
					if trap.Code == interp.TrapCancelled {
						res.Status = L3DegradedCancelled
						res.Detail = trap.Message
						return res
					}
					if trap.Code == interp.TrapStepLimit {
						res.Status = L3DegradedStepLimit
						res.Detail = trap.Error()
						return res
					}
					// Trap inside `requires` (e.g. helper precondition, divzero, overflow) -> L3Refuted!
					attachRefutation(&res, nodes, nodeID, act.Sig.Name, args, node.state, nil, trap)
					return res
				}
				if !enabled {
					continue
				}

				// P0-6 STEP 2: Execute `@exclusive` action body with Zero-Poison rollback + uncommitted capture.
				_, committed, uncommitted, trap := rt.EvalActorExclusiveAction(ctx, ah, act.ActionMod, act.Sig, args)
				if trap != nil {
					if trap.Code == interp.TrapCancelled {
						res.Status = L3DegradedCancelled
						res.Detail = trap.Message
						return res
					}
					if trap.Code == interp.TrapStepLimit {
						res.Status = L3DegradedStepLimit
						res.Detail = trap.Error()
						return res
					}
					// Any other trap (including TrapContract from body helper, invariant, ensures, AoRTE) -> L3Refuted!
					attachRefutation(&res, nodes, nodeID, act.Sig.Name, args, committed, uncommitted, trap)
					return res
				}

				nextKey := EncodeCanonicalState(ah.CtorParams, committed)
				if visited[nextKey] {
					continue
				}
				if node.depth >= opts.MaxDepth {
					hitBoundCap = true
					if boundCapDetail == "" {
						boundCapDetail = fmt.Sprintf("reached L3 MaxDepth (%d)", opts.MaxDepth)
					}
					continue
				}
				if len(nodes) >= opts.MaxStates {
					hitBoundCap = true
					if boundCapDetail == "" {
						boundCapDetail = fmt.Sprintf("reached L3 MaxStates (%d)", opts.MaxStates)
					}
					continue
				}

				visited[nextKey] = true
				nextID := len(nodes)
				nextDepth := node.depth + 1
				nodes = append(nodes, bfsNode{
					id:         nextID,
					depth:      nextDepth,
					proto:      node.proto,
					ctorArgs:   node.ctorArgs,
					state:      committed,
					parentID:   nodeID,
					actionName: act.Sig.Name,
					actionArgs: cloneValueSlice(args),
				})
				queue = append(queue, nextID)
				res.StatesExplored = len(nodes)
				if nextDepth > res.MaxDepthSeen {
					res.MaxDepthSeen = nextDepth
				}
			}
		}
	}

	res.StatesExplored = len(nodes)

	// Final Status Precedence (Fail-Closed & Honest):
	// L3Refuted > L3DegradedCancelled > L3DegradedStepLimit > L3DegradedUnboundedDomain
	// > L3DegradedBoundCap > L3DegradedUnboundedEffectDomain > L3DegradedNonExclusiveOrchestration > L3Verified.
	if hasUnboundedDomain {
		res.Status = L3DegradedUnboundedDomain
		res.Detail = unboundedDetail
		return res
	}
	if hitBoundCap {
		res.Status = L3DegradedBoundCap
		res.Detail = boundCapDetail
		return res
	}

	hasUnboundedEffect := false
	hasNonExclOrch := false
	for _, sm := range res.SkippedMethods {
		switch sm.Reason {
		case L3DegradedUnboundedEffectDomain:
			hasUnboundedEffect = true
		case L3DegradedNonExclusiveOrchestration:
			hasNonExclOrch = true
		}
	}
	if hasUnboundedEffect {
		res.Status = L3DegradedUnboundedEffectDomain
		res.Detail = "non-@exclusive method invokes external effect with unbounded domain"
		return res
	}
	if hasNonExclOrch {
		res.Status = L3DegradedNonExclusiveOrchestration
		res.Detail = "actor contains non-@exclusive orchestration method verified modularly at L2"
		return res
	}

	res.Status = L3Verified
	return res
}

func attachRefutation(
	res *L3ActorResult,
	nodes []bfsNode,
	failNodeID int,
	actionName string,
	actionArgs []interp.Value,
	committed []interp.NamedField,
	uncommitted []interp.NamedField,
	trap *interp.TrapError,
) {
	// Reconstruct shortest BFS path from root to failNodeID.
	var chain []bfsNode
	for cur := failNodeID; cur >= 0; cur = nodes[cur].parentID {
		chain = append(chain, nodes[cur])
	}
	slices.Reverse(chain)

	root := chain[0]
	res.Status = L3Refuted
	res.Detail = trap.Error()
	res.StatesExplored = len(nodes)
	res.InitCtorArgs = formatSheerArgs(root.ctorArgs)
	res.InitState = formatNamedFields(root.state)

	steps := make([]L3TraceStep, 0, len(chain))
	for i := 1; i < len(chain); i++ {
		steps = append(steps, L3TraceStep{
			Step:        i,
			Action:      chain[i].actionName,
			Args:        formatSheerArgs(chain[i].actionArgs),
			StateBefore: formatNamedFields(chain[i-1].state),
			StateAfter:  formatNamedFields(chain[i].state),
		})
	}
	failNode := chain[len(chain)-1]
	steps = append(steps, L3TraceStep{
		Step:             len(chain),
		Action:           actionName,
		Args:             formatSheerArgs(actionArgs),
		StateBefore:      formatNamedFields(failNode.state),
		StateAfter:       formatNamedFields(committed),
		UncommittedState: formatNamedFields(uncommitted),
		TrapCode:         trap.Code,
		TrapMessage:      trap.Message,
	})
	res.Trace = steps
	if len(steps) > res.MaxDepthSeen {
		res.MaxDepthSeen = len(steps)
	}
}

func cloneValueSlice(vals []interp.Value) []interp.Value {
	if len(vals) == 0 {
		return nil
	}
	out := make([]interp.Value, len(vals))
	for i, v := range vals {
		if v != nil {
			out[i] = v.Clone()
		}
	}
	return out
}
