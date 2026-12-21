package interp

import (
	"context"
	"fmt"
	"math"
	"slices"
	"strconv"
	"strings"
	"sync"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/sir"
)

// -----------------------------------------------------------------------------
// Lexical Scopes, Control Flow & Frame State
// -----------------------------------------------------------------------------

type evalScope struct {
	slots  []*EnvSlot
	parent *evalScope
}

func (s *evalScope) define(name string, val Value, mutable bool) *EnvSlot {
	slot := &EnvSlot{
		Name:    name,
		Val:     cloneVal(val),
		Mutable: mutable,
	}
	s.slots = append(s.slots, slot)
	return slot
}

func (s *evalScope) lookup(name string) *EnvSlot {
	for cur := s; cur != nil; cur = cur.parent {
		for i := len(cur.slots) - 1; i >= 0; i-- {
			if cur.slots[i].Name == name {
				return cur.slots[i]
			}
		}
	}
	return nil
}

// snapshotImmutable captures all visible immutable local bindings in deterministic
// innermost-first order, cloning each value snapshot.
func (s *evalScope) snapshotImmutable() []*EnvSlot {
	seen := make(map[string]bool)
	var out []*EnvSlot
	for cur := s; cur != nil; cur = cur.parent {
		for i := len(cur.slots) - 1; i >= 0; i-- {
			sl := cur.slots[i]
			if seen[sl.Name] {
				continue
			}
			seen[sl.Name] = true
			if sl.Mutable {
				continue
			}
			out = append(out, &EnvSlot{
				Name:    sl.Name,
				Val:     cloneVal(sl.Val),
				Mutable: false,
			})
		}
	}
	return out
}

// snapshotAll captures every visible local binding (both immutable and mutable)
// in innermost-first order, deep-cloning values for lazy `old(...)` evaluation.
func (s *evalScope) snapshotAll() *evalScope {
	seen := make(map[string]bool)
	var out []*EnvSlot
	for cur := s; cur != nil; cur = cur.parent {
		for i := len(cur.slots) - 1; i >= 0; i-- {
			sl := cur.slots[i]
			if seen[sl.Name] {
				continue
			}
			seen[sl.Name] = true
			out = append(out, &EnvSlot{
				Name:    sl.Name,
				Val:     cloneVal(sl.Val),
				Mutable: false,
			})
		}
	}
	return &evalScope{slots: out}
}

type oldSnapshot struct {
	scope      *evalScope
	selfSlot   *EnvSlot
	actorState []NamedField
}

type flowSignal struct {
	isReturn bool
	retVal   Value
}

type taskScopeState struct {
	ctx    context.Context
	cancel context.CancelFunc
	mu     sync.Mutex
	tasks  []*TaskVal
}

func (ts *taskScopeState) register(t *TaskVal) {
	ts.mu.Lock()
	ts.tasks = append(ts.tasks, t)
	ts.mu.Unlock()
}

func (ts *taskScopeState) snapshotTasks() []*TaskVal {
	ts.mu.Lock()
	out := make([]*TaskVal, len(ts.tasks))
	copy(out, ts.tasks)
	ts.mu.Unlock()
	return out
}

type evalFrame struct {
	exec               *execState
	ctx                context.Context
	parent             *evalFrame
	fnSig              *sir.FnSig
	mod                *sir.Module
	scope              *evalScope
	effEnv             *EffectEnv
	rowEnv             []*RowEvidenceEntry
	typeEnv            []TypeArgBinding
	expectedReturnType sir.Type
	staticReturnType   sir.Type
	constStack         []string
	selfSlot           *EnvSlot
	actor              *ActorHandle
	actorWorkingState  []NamedField
	oldSnap            *oldSnapshot
	ensuresBaseScope   *evalScope
	taskScope          *taskScopeState
	depth              int
}

func (f *evalFrame) pushScope() *evalScope {
	prev := f.scope
	f.scope = &evalScope{parent: prev}
	return prev
}

func (f *evalFrame) restoreScope(prev *evalScope) {
	f.scope = prev
}

func (f *evalFrame) filePath() string {
	if f.mod != nil {
		return f.mod.FilePath
	}
	return ""
}

func (f *evalFrame) trapAt(code string, span cst.Span, msg string) *TrapError {
	return NewTrap(code, span, msg).WithLocation(f.filePath(), span)
}

func (f *evalFrame) checkStep(span cst.Span) *TrapError {
	if f.ctx != nil && f.ctx.Err() != nil {
		return f.trapAt(TrapCancelled, span, fmt.Sprintf("execution cancelled: %v", f.ctx.Err()))
	}
	if f.exec != nil && f.exec.stepLimit > 0 {
		if f.exec.stepCount.Add(1) > f.exec.stepLimit {
			return f.trapAt(TrapStepLimit, span, fmt.Sprintf("step limit %d exceeded", f.exec.stepLimit))
		}
	}
	return nil
}

func (f *evalFrame) getActorWorkingField(name string) (Value, bool) {
	for _, fld := range f.actorWorkingState {
		if fld.Name == name {
			return fld.Val, true
		}
	}
	return nil, false
}

func (f *evalFrame) setActorWorkingField(name string, val Value) bool {
	for i := range f.actorWorkingState {
		if f.actorWorkingState[i].Name == name {
			f.actorWorkingState[i].Val = cloneVal(val)
			return true
		}
	}
	return false
}

// -----------------------------------------------------------------------------
// MVS Place Resolution, Read & CoW Write-Back
// -----------------------------------------------------------------------------

type placeStepKind int

const (
	placeStepField placeStepKind = iota
	placeStepIndex
)

type placeStep struct {
	kind  placeStepKind
	field string
	index Value
	span  cst.Span
}

type placeRef struct {
	isSelf          bool
	actorStateField string
	slot            *EnvSlot
	steps           []placeStep
	span            cst.Span
}

func unwrapParens(e cst.Expr) cst.Expr {
	for {
		p, ok := e.(*cst.ParenExpr)
		if !ok || p == nil {
			return e
		}
		e = p.Inner
	}
}

func (f *evalFrame) resolvePlace(expr cst.Expr) (*placeRef, flowSignal, *TrapError) {
	expr = unwrapParens(expr)
	switch e := expr.(type) {
	case *cst.IdentExpr:
		slot := f.scope.lookup(e.Name)
		if slot == nil {
			return nil, flowSignal{}, f.trapAt(TrapRuntime, e.Span, fmt.Sprintf("undefined mutable place %q", e.Name))
		}
		return &placeRef{slot: slot, span: e.Span}, flowSignal{}, nil

	case *cst.SelfExpr:
		if f.selfSlot == nil {
			return nil, flowSignal{}, f.trapAt(TrapRuntime, e.Span, "`self` is not in scope")
		}
		return &placeRef{isSelf: true, span: e.Span}, flowSignal{}, nil

	case *cst.FieldExpr:
		if _, isSelf := unwrapParens(e.X).(*cst.SelfExpr); isSelf && f.actorWorkingState != nil {
			if _, ok := f.getActorWorkingField(e.Field); ok {
				return &placeRef{
					isSelf:          true,
					actorStateField: e.Field,
					span:            e.Span,
				}, flowSignal{}, nil
			}
		}
		base, flow, trap := f.resolvePlace(e.X)
		if trap != nil || flow.isReturn {
			return nil, flow, trap
		}
		base.steps = append(base.steps, placeStep{
			kind:  placeStepField,
			field: e.Field,
			span:  e.Span,
		})
		base.span = e.Span
		return base, flowSignal{}, nil

	case *cst.IndexExpr:
		base, flow, trap := f.resolvePlace(e.X)
		if trap != nil || flow.isReturn {
			return nil, flow, trap
		}
		idxVal, flow, trap := f.evalExpr(e.Index)
		if trap != nil || flow.isReturn {
			return nil, flow, trap
		}
		base.steps = append(base.steps, placeStep{
			kind:  placeStepIndex,
			index: idxVal,
			span:  e.Span,
		})
		base.span = e.Span
		return base, flowSignal{}, nil

	default:
		return nil, flowSignal{}, f.trapAt(TrapRuntime, expr.NodeSpan(), "expression is not an assignable place")
	}
}

func (f *evalFrame) readPlaceRoot(ref *placeRef) (Value, *TrapError) {
	if ref.actorStateField != "" {
		v, ok := f.getActorWorkingField(ref.actorStateField)
		if !ok {
			return nil, f.trapAt(TrapRuntime, ref.span, fmt.Sprintf("unknown actor state field %q", ref.actorStateField))
		}
		return v, nil
	}
	if ref.isSelf {
		if f.selfSlot == nil {
			return nil, f.trapAt(TrapRuntime, ref.span, "`self` is not in scope")
		}
		return f.selfSlot.Val, nil
	}
	if ref.slot == nil {
		return nil, f.trapAt(TrapRuntime, ref.span, "invalid place reference")
	}
	return ref.slot.Val, nil
}

func (f *evalFrame) readPlace(ref *placeRef) (Value, *TrapError) {
	cur, trap := f.readPlaceRoot(ref)
	if trap != nil {
		return nil, trap
	}
	for _, st := range ref.steps {
		switch st.kind {
		case placeStepField:
			sv, ok := cur.(*StructVal)
			if !ok || sv == nil {
				return nil, f.trapAt(TrapRuntime, st.span, fmt.Sprintf("cannot read field %q on non-struct value", st.field))
			}
			fv, found := sv.GetField(st.field)
			if !found {
				return nil, f.trapAt(TrapRuntime, st.span, fmt.Sprintf("struct `%s` has no field %q", sv.Name, st.field))
			}
			cur = fv
		case placeStepIndex:
			elem, idxTrap := EvalIndex(cur, st.index, st.span)
			if idxTrap != nil {
				return nil, idxTrap.WithLocation(f.filePath(), st.span)
			}
			cur = elem
		}
	}
	return cloneVal(cur), nil
}

func (f *evalFrame) writePlace(ref *placeRef, newVal Value) *TrapError {
	if len(ref.steps) == 0 {
		if ref.actorStateField != "" {
			if !f.setActorWorkingField(ref.actorStateField, newVal) {
				return f.trapAt(TrapRuntime, ref.span, fmt.Sprintf("unknown actor state field %q", ref.actorStateField))
			}
			return nil
		}
		if ref.isSelf {
			if f.selfSlot == nil {
				return f.trapAt(TrapRuntime, ref.span, "`self` is not in scope")
			}
			f.selfSlot.Val = cloneVal(newVal)
			return nil
		}
		ref.slot.Val = cloneVal(newVal)
		return nil
	}

	root, trap := f.readPlaceRoot(ref)
	if trap != nil {
		return trap
	}
	updatedRoot, trap := f.updatePlaceSteps(root, ref.steps, newVal)
	if trap != nil {
		return trap
	}
	if ref.actorStateField != "" {
		f.setActorWorkingField(ref.actorStateField, updatedRoot)
		return nil
	}
	if ref.isSelf {
		f.selfSlot.Val = updatedRoot
		return nil
	}
	ref.slot.Val = updatedRoot
	return nil
}

func (f *evalFrame) updatePlaceSteps(cur Value, steps []placeStep, newVal Value) (Value, *TrapError) {
	st := steps[0]
	rest := steps[1:]

	switch st.kind {
	case placeStepField:
		sv, ok := cur.(*StructVal)
		if !ok || sv == nil {
			return nil, f.trapAt(TrapRuntime, st.span, fmt.Sprintf("cannot assign field %q on non-struct value", st.field))
		}
		updated := sv.Clone().(*StructVal)
		if len(rest) == 0 {
			if !updated.SetField(st.field, newVal) {
				return nil, f.trapAt(TrapRuntime, st.span, fmt.Sprintf("struct `%s` has no field %q", sv.Name, st.field))
			}
			return updated, nil
		}
		child, found := updated.GetField(st.field)
		if !found {
			return nil, f.trapAt(TrapRuntime, st.span, fmt.Sprintf("struct `%s` has no field %q", sv.Name, st.field))
		}
		nextChild, trap := f.updatePlaceSteps(child, rest, newVal)
		if trap != nil {
			return nil, trap
		}
		updated.SetField(st.field, nextChild)
		return updated, nil

	case placeStepIndex:
		if len(rest) == 0 {
			updated, trap := EvalIndexAssign(cur, st.index, newVal, st.span)
			if trap != nil {
				return nil, trap.WithLocation(f.filePath(), st.span)
			}
			return updated, nil
		}
		child, trap := EvalIndex(cur, st.index, st.span)
		if trap != nil {
			return nil, trap.WithLocation(f.filePath(), st.span)
		}
		nextChild, trap := f.updatePlaceSteps(child, rest, newVal)
		if trap != nil {
			return nil, trap
		}
		updated, trap := EvalIndexAssign(cur, st.index, nextChild, st.span)
		if trap != nil {
			return nil, trap.WithLocation(f.filePath(), st.span)
		}
		return updated, nil
	}
	return nil, f.trapAt(TrapRuntime, st.span, "invalid place update step")
}

// -----------------------------------------------------------------------------
// Blocks & Statements
// -----------------------------------------------------------------------------

func (f *evalFrame) evalBlockExpr(blk *cst.BlockExpr) (Value, flowSignal, *TrapError) {
	if blk == nil {
		return UnitValue, flowSignal{}, nil
	}
	prev := f.pushScope()
	defer f.restoreScope(prev)

	var lastVal Value = UnitValue
	for i, stmt := range blk.Stmts {
		if stmt == nil {
			continue
		}
		isLast := i == len(blk.Stmts)-1
		val, flow, trap := f.evalStmt(stmt)
		if trap != nil || flow.isReturn {
			return nil, flow, trap
		}
		if isLast {
			if _, isExprStmt := stmt.(*cst.ExprStmt); isExprStmt {
				lastVal = val
			} else {
				lastVal = UnitValue
			}
		}
	}
	return lastVal, flowSignal{}, nil
}

func (f *evalFrame) evalStmt(stmt cst.Stmt) (Value, flowSignal, *TrapError) {
	if trap := f.checkStep(stmt.NodeSpan()); trap != nil {
		return nil, flowSignal{}, trap
	}

	switch s := stmt.(type) {
	case *cst.LetStmt:
		val, flow, trap := f.evalExpr(s.Value)
		if trap != nil || flow.isReturn {
			return nil, flow, trap
		}
		if s.Type != nil && f.exec != nil && f.exec.rt != nil && f.exec.rt.prog != nil {
			if letType := f.exec.rt.prog.LetTypes[s]; letType != nil {
				val = f.coerceValueForWidening(val, f.exprType(s.Value), letType)
			}
		}
		if trap := f.bindLetPattern(s.Pattern, val, s.Mutable); trap != nil {
			return nil, flowSignal{}, trap
		}
		return UnitValue, flowSignal{}, nil

	case *cst.AssignStmt:
		ref, flow, trap := f.resolvePlace(s.Target)
		if trap != nil || flow.isReturn {
			return nil, flow, trap
		}
		rhs, flow, trap := f.evalExpr(s.Value)
		if trap != nil || flow.isReturn {
			return nil, flow, trap
		}
		var nextVal Value
		switch s.Op {
		case cst.TokAssign:
			nextVal = f.coerceValueForWidening(rhs, f.exprType(s.Value), f.exprType(s.Target))
		case cst.TokPlusAssign:
			curVal, readTrap := f.readPlace(ref)
			if readTrap != nil {
				return nil, flowSignal{}, readTrap
			}
			nextVal, trap = f.evalArithmeticBinary(cst.TokPlus, curVal, rhs, s.Span)
			if trap != nil {
				return nil, flowSignal{}, trap
			}
		case cst.TokMinusAssign:
			curVal, readTrap := f.readPlace(ref)
			if readTrap != nil {
				return nil, flowSignal{}, readTrap
			}
			nextVal, trap = f.evalArithmeticBinary(cst.TokMinus, curVal, rhs, s.Span)
			if trap != nil {
				return nil, flowSignal{}, trap
			}
		default:
			return nil, flowSignal{}, f.trapAt(TrapRuntime, s.Span, fmt.Sprintf("unsupported assignment operator `%s`", s.Op.String()))
		}
		if trap := f.writePlace(ref, nextVal); trap != nil {
			return nil, flowSignal{}, trap
		}
		return UnitValue, flowSignal{}, nil

	case *cst.ReturnStmt:
		var retVal Value = UnitValue
		if s.Value != nil {
			val, flow, trap := f.evalExpr(s.Value)
			if trap != nil || flow.isReturn {
				return nil, flow, trap
			}
			retVal = f.coerceValueForWidening(val, f.exprType(s.Value), f.staticReturnType)
		}
		return nil, flowSignal{isReturn: true, retVal: retVal}, nil

	case *cst.WhileStmt:
		return f.evalWhileStmt(s)

	case *cst.ForStmt:
		return f.evalForStmt(s)

	case *cst.AssertStmt:
		val, flow, trap := f.evalExpr(s.Expr)
		if trap != nil || flow.isReturn {
			return nil, flow, trap
		}
		bv, ok := val.(BoolVal)
		if !ok {
			return nil, flowSignal{}, f.trapAt(TrapRuntime, s.Span, "`assert` condition did not evaluate to Bool")
		}
		if !bool(bv) {
			return nil, flowSignal{}, f.trapAt(TrapContract, s.Span, "assertion failed")
		}
		return UnitValue, flowSignal{}, nil

	case *cst.ExprStmt:
		return f.evalExpr(s.Expr)

	default:
		return nil, flowSignal{}, f.trapAt(TrapRuntime, stmt.NodeSpan(), fmt.Sprintf("unsupported statement %T", stmt))
	}
}

func (f *evalFrame) bindLetPattern(pat cst.Pattern, val Value, mutable bool) *TrapError {
	if pat == nil {
		return nil
	}
	switch p := pat.(type) {
	case *cst.WildcardPattern:
		return nil
	case *cst.IdentPattern:
		if p.Name != "" && p.Name != "_" {
			f.scope.define(p.Name, val, mutable)
		}
		return nil
	default:
		return f.trapAt(TrapRuntime, pat.NodeSpan(), fmt.Sprintf("unsupported `let` pattern %T", pat))
	}
}

func (f *evalFrame) evalWhileStmt(s *cst.WhileStmt) (Value, flowSignal, *TrapError) {
	if trap := f.checkLoopInvariants(s.Contracts); trap != nil {
		return nil, flowSignal{}, trap
	}

	hasPrevMeasure := false
	var prevMeasure int64

	for {
		if trap := f.checkStep(s.Span); trap != nil {
			return nil, flowSignal{}, trap
		}
		condVal, flow, trap := f.evalExpr(s.Cond)
		if trap != nil || flow.isReturn {
			return nil, flow, trap
		}
		condBool, ok := condVal.(BoolVal)
		if !ok {
			return nil, flowSignal{}, f.trapAt(TrapRuntime, s.Cond.NodeSpan(), "`while` condition did not evaluate to Bool")
		}
		if !bool(condBool) {
			break
		}

		// Verify decreases clause before each iteration.
		if nextMeasure, hasDec, decTrap := f.checkLoopDecreases(s.Contracts, hasPrevMeasure, prevMeasure); decTrap != nil {
			return nil, flowSignal{}, decTrap
		} else if hasDec {
			hasPrevMeasure = true
			prevMeasure = nextMeasure
		}

		_, flow, trap = f.evalBlockExpr(s.Body)
		if trap != nil || flow.isReturn {
			return nil, flow, trap
		}

		// Verify invariants after each iteration (and on final exit).
		if trap := f.checkLoopInvariants(s.Contracts); trap != nil {
			return nil, flowSignal{}, trap
		}
	}

	return UnitValue, flowSignal{}, nil
}

func (f *evalFrame) evalForStmt(s *cst.ForStmt) (Value, flowSignal, *TrapError) {
	iterVal, flow, trap := f.evalExpr(s.Iter)
	if trap != nil || flow.isReturn {
		return nil, flow, trap
	}

	hasPrevMeasure := false
	var prevMeasure int64

	runIter := func(elem Value) (flowSignal, *TrapError) {
		if trap := f.checkStep(s.Span); trap != nil {
			return flowSignal{}, trap
		}
		prev := f.pushScope()
		f.scope.define(s.Var, elem, false)

		if trap := f.checkLoopInvariants(s.Contracts); trap != nil {
			f.restoreScope(prev)
			return flowSignal{}, trap
		}
		if nextMeasure, hasDec, decTrap := f.checkLoopDecreases(s.Contracts, hasPrevMeasure, prevMeasure); decTrap != nil {
			f.restoreScope(prev)
			return flowSignal{}, decTrap
		} else if hasDec {
			hasPrevMeasure = true
			prevMeasure = nextMeasure
		}

		_, iterFlow, iterTrap := f.evalBlockExpr(s.Body)
		f.restoreScope(prev)
		return iterFlow, iterTrap
	}

	var rangeEndVal Value
	hasRangeEnd := false

	switch iv := iterVal.(type) {
	case *RangeVal:
		if iv != nil {
			endVal := iv.End
			if iv.End < iv.Start {
				endVal = iv.Start
			}
			if iv.IsInt64 {
				rangeEndVal = Int64Val(endVal)
			} else {
				rangeEndVal = Int32Val(int32(endVal))
			}
			hasRangeEnd = true

			if iv.Start < iv.End {
				for cur := iv.Start; ; {
					var elem Value
					if iv.IsInt64 {
						elem = Int64Val(cur)
					} else {
						elem = Int32Val(int32(cur))
					}
					iterFlow, iterTrap := runIter(elem)
					if iterTrap != nil || iterFlow.isReturn {
						return nil, iterFlow, iterTrap
					}
					if cur == math.MaxInt64 || cur+1 >= iv.End {
						break
					}
					cur++
				}
			}
		}
	case *ListVal:
		if iv != nil {
			elems := make([]Value, len(iv.Elems))
			for i, e := range iv.Elems {
				elems[i] = cloneVal(e)
			}
			for _, elem := range elems {
				iterFlow, iterTrap := runIter(elem)
				if iterTrap != nil || iterFlow.isReturn {
					return nil, iterFlow, iterTrap
				}
			}
		}
	case *SetVal:
		if iv != nil {
			elems := make([]Value, len(iv.Elems))
			for i, e := range iv.Elems {
				elems[i] = cloneVal(e)
			}
			for _, elem := range elems {
				iterFlow, iterTrap := runIter(elem)
				if iterTrap != nil || iterFlow.isReturn {
					return nil, iterFlow, iterTrap
				}
			}
		}
	default:
		return nil, flowSignal{}, f.trapAt(TrapRuntime, s.Iter.NodeSpan(), "`for` iterable must be Range, List, or Set")
	}

	// Post-loop invariant verification.
	if len(s.Contracts) > 0 {
		if hasRangeEnd {
			prev := f.pushScope()
			f.scope.define(s.Var, rangeEndVal, false)
			trap := f.checkLoopInvariants(s.Contracts)
			f.restoreScope(prev)
			if trap != nil {
				return nil, flowSignal{}, trap
			}
		} else {
			for _, c := range s.Contracts {
				if c == nil || c.Kind != cst.ClauseInvariant {
					continue
				}
				if exprMentionsIdent(c.Expr, s.Var) {
					continue
				}
				if trap := f.evalContractBool(c, "loop invariant"); trap != nil {
					return nil, flowSignal{}, trap
				}
			}
		}
	}

	return UnitValue, flowSignal{}, nil
}

func stringLitMentionsIdent(raw, name string) bool {
	if strings.HasPrefix(raw, `"`) {
		raw = raw[1:]
	}
	if strings.HasSuffix(raw, `"`) {
		raw = raw[:len(raw)-1]
	}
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
			pathText := strings.TrimSpace(raw[start:i])
			if i < len(raw) && raw[i] == '}' {
				i++
			}
			if pathText != "" {
				root := pathText
				if dot := strings.IndexByte(root, '.'); dot >= 0 {
					root = root[:dot]
				}
				if root == name {
					return true
				}
			}
			continue
		}
		i++
	}
	return false
}

func patternDefinesIdent(pat cst.Pattern, name string) bool {
	if pat == nil || name == "" {
		return false
	}
	switch p := pat.(type) {
	case *cst.IdentPattern:
		return p.Name == name
	case *cst.VariantPattern:
		for _, sub := range p.Args {
			if patternDefinesIdent(sub, name) {
				return true
			}
		}
		return false
	default:
		return false
	}
}

func exprMentionsIdent(e cst.Expr, name string) bool {
	if e == nil {
		return false
	}
	switch n := e.(type) {
	case *cst.IdentExpr:
		return n.Name == name
	case *cst.StringLit:
		if n.Multiline {
			return false
		}
		return stringLitMentionsIdent(n.Raw, name)
	case *cst.ParenExpr:
		return exprMentionsIdent(n.Inner, name)
	case *cst.UnaryExpr:
		return exprMentionsIdent(n.Operand, name)
	case *cst.BinaryExpr:
		return exprMentionsIdent(n.Left, name) || exprMentionsIdent(n.Right, name)
	case *cst.RangeExpr:
		return exprMentionsIdent(n.Start, name) || exprMentionsIdent(n.End, name)
	case *cst.FieldExpr:
		return exprMentionsIdent(n.X, name)
	case *cst.IndexExpr:
		return exprMentionsIdent(n.X, name) || exprMentionsIdent(n.Index, name)
	case *cst.AwaitExpr:
		return exprMentionsIdent(n.X, name)
	case *cst.TryExpr:
		return exprMentionsIdent(n.X, name)
	case *cst.ReturnExpr:
		return exprMentionsIdent(n.Value, name)
	case *cst.CallExpr:
		if exprMentionsIdent(n.Callee, name) {
			return true
		}
		for _, a := range n.Args {
			if a != nil && exprMentionsIdent(a.Value, name) {
				return true
			}
		}
		return false
	case *cst.IfExpr:
		return exprMentionsIdent(n.Cond, name) || blockMentionsIdent(n.Then, name) || exprMentionsIdent(n.Else, name)
	case *cst.BlockExpr:
		return blockMentionsIdent(n, name)
	case *cst.MatchExpr:
		if exprMentionsIdent(n.Scrutinee, name) {
			return true
		}
		for _, arm := range n.Arms {
			if arm == nil {
				continue
			}
			shadowed := false
			for _, pat := range arm.Patterns {
				if patternDefinesIdent(pat, name) {
					shadowed = true
					break
				}
			}
			if !shadowed && exprMentionsIdent(arm.Body, name) {
				return true
			}
		}
		return false
	case *cst.ClosureExpr:
		for _, p := range n.Params {
			if p != nil && p.Name == name {
				return false
			}
		}
		return exprMentionsIdent(n.Body, name)
	case *cst.QuantifierExpr:
		if exprMentionsIdent(n.Domain, name) {
			return true
		}
		if n.Var == name {
			return false
		}
		return exprMentionsIdent(n.Body, name)
	case *cst.WithExpr:
		for _, b := range n.Bindings {
			if b != nil && exprMentionsIdent(b.Handler, name) {
				return true
			}
		}
		return blockMentionsIdent(n.Body, name)
	case *cst.TaskScopeExpr:
		return blockMentionsIdent(n.Body, name)
	case *cst.SpawnExpr:
		return blockMentionsIdent(n.Body, name)
	case *cst.ListLit:
		for _, el := range n.Elements {
			if exprMentionsIdent(el, name) {
				return true
			}
		}
		return false
	case *cst.StructLit:
		for _, fld := range n.Fields {
			if fld != nil && exprMentionsIdent(fld.Value, name) {
				return true
			}
		}
		return false
	default:
		return false
	}
}

func blockMentionsIdent(b *cst.BlockExpr, name string) bool {
	if b == nil {
		return false
	}
	for _, st := range b.Stmts {
		switch s := st.(type) {
		case *cst.LetStmt:
			if exprMentionsIdent(s.Value, name) {
				return true
			}
			if patternDefinesIdent(s.Pattern, name) {
				return false
			}
		case *cst.AssignStmt:
			if exprMentionsIdent(s.Target, name) || exprMentionsIdent(s.Value, name) {
				return true
			}
		case *cst.ReturnStmt:
			if exprMentionsIdent(s.Value, name) {
				return true
			}
		case *cst.AssertStmt:
			if exprMentionsIdent(s.Expr, name) {
				return true
			}
		case *cst.WhileStmt:
			if exprMentionsIdent(s.Cond, name) || blockMentionsIdent(s.Body, name) {
				return true
			}
		case *cst.ForStmt:
			if exprMentionsIdent(s.Iter, name) {
				return true
			}
			if s.Var != name && blockMentionsIdent(s.Body, name) {
				return true
			}
		case *cst.ExprStmt:
			if exprMentionsIdent(s.Expr, name) {
				return true
			}
		}
	}
	return false
}

// -----------------------------------------------------------------------------
// Expressions
// -----------------------------------------------------------------------------

func (f *evalFrame) evalExpr(expr cst.Expr) (Value, flowSignal, *TrapError) {
	if expr == nil {
		return UnitValue, flowSignal{}, nil
	}

	switch e := expr.(type) {
	case *cst.ParenExpr:
		return f.evalExpr(e.Inner)

	case *cst.UnitLit:
		return UnitValue, flowSignal{}, nil

	case *cst.BoolLit:
		return BoolVal(e.Value), flowSignal{}, nil

	case *cst.IntLit:
		v, trap := f.evalIntLit(e, false, f.exprType(e))
		return v, flowSignal{}, trap

	case *cst.FloatLit:
		v, trap := f.evalFloatLit(e, false)
		return v, flowSignal{}, trap

	case *cst.StringLit:
		v, trap := f.evalStringLit(e)
		return v, flowSignal{}, trap

	case *cst.ListLit:
		var listElemExpected sir.Type
		if nt, ok := sir.Prune(f.exprType(e)).(*sir.NamedType); ok && nt != nil && len(nt.Args) == 1 {
			listElemExpected = nt.Args[0]
		}
		elems := make([]Value, len(e.Elements))
		for i, el := range e.Elements {
			v, flow, trap := f.evalExpr(el)
			if trap != nil || flow.isReturn {
				return nil, flow, trap
			}
			if listElemExpected != nil {
				v = f.coerceValueForWidening(v, f.exprType(el), listElemExpected)
			}
			elems[i] = cloneVal(v)
		}
		var typeArgs []sir.Type
		if nt, ok := f.resolveRuntimeType(f.exprType(e)).(*sir.NamedType); ok && nt != nil {
			typeArgs = cloneTypeArgs(nt.Args)
		}
		return &ListVal{Elems: elems, TypeArgs: typeArgs}, flowSignal{}, nil

	case *cst.StructLit:
		return f.evalStructLit(e)

	case *cst.IdentExpr:
		v, trap := f.evalIdentExpr(e)
		return v, flowSignal{}, trap

	case *cst.SelfExpr:
		if f.selfSlot == nil {
			return nil, flowSignal{}, f.trapAt(TrapRuntime, e.Span, "`self` is not in scope")
		}
		return cloneVal(f.selfSlot.Val), flowSignal{}, nil

	case *cst.UnaryExpr:
		return f.evalUnaryExpr(e)

	case *cst.BinaryExpr:
		return f.evalBinaryExpr(e)

	case *cst.RangeExpr:
		return f.evalRangeExpr(e)

	case *cst.IndexExpr:
		xVal, flow, trap := f.evalExpr(e.X)
		if trap != nil || flow.isReturn {
			return nil, flow, trap
		}
		idxVal, flow, trap := f.evalExpr(e.Index)
		if trap != nil || flow.isReturn {
			return nil, flow, trap
		}
		elem, idxTrap := EvalIndex(xVal, idxVal, e.Span)
		if idxTrap != nil {
			return nil, flowSignal{}, idxTrap.WithLocation(f.filePath(), e.Span)
		}
		return elem, flowSignal{}, nil

	case *cst.FieldExpr:
		return f.evalFieldExpr(e)

	case *cst.CallExpr:
		return f.evalCallExpr(e)

	case *cst.AwaitExpr:
		return f.evalAwaitExpr(e)

	case *cst.TryExpr:
		return f.evalTryExpr(e)

	case *cst.BlockExpr:
		return f.evalBlockExpr(e)

	case *cst.IfExpr:
		return f.evalIfExpr(e)

	case *cst.MatchExpr:
		return f.evalMatchExpr(e)

	case *cst.WithExpr:
		return f.evalWithExpr(e)

	case *cst.TaskScopeExpr:
		return f.evalTaskScopeExpr(e)

	case *cst.SpawnExpr:
		return f.evalSpawnExpr(e)

	case *cst.ClosureExpr:
		return f.evalClosureExpr(e), flowSignal{}, nil

	case *cst.ReturnExpr:
		var retVal Value = UnitValue
		if e.Value != nil {
			val, flow, trap := f.evalExpr(e.Value)
			if trap != nil || flow.isReturn {
				return nil, flow, trap
			}
			retVal = f.coerceValueForWidening(val, f.exprType(e.Value), f.staticReturnType)
		}
		return nil, flowSignal{isReturn: true, retVal: retVal}, nil

	case *cst.QuantifierExpr:
		return f.evalQuantifierExpr(e)

	default:
		return nil, flowSignal{}, f.trapAt(TrapRuntime, expr.NodeSpan(), fmt.Sprintf("unsupported expression %T", expr))
	}
}

func (f *evalFrame) exprType(e cst.Expr) sir.Type {
	if f.exec == nil || f.exec.rt == nil || f.exec.rt.prog == nil || e == nil {
		return nil
	}
	return sir.Prune(f.exec.rt.prog.ExprTypes[e])
}

func (f *evalFrame) evalIntLit(lit *cst.IntLit, negative bool, targetType sir.Type) (Value, *TrapError) {
	clean := strings.ReplaceAll(lit.Raw, "_", "")
	if negative {
		clean = "-" + clean
	}
	isInt64 := false
	if pt, ok := sir.Prune(targetType).(*sir.PrimType); ok && pt.Kind == sir.PrimInt64 {
		isInt64 = true
	}
	if isInt64 {
		n, err := strconv.ParseInt(clean, 10, 64)
		if err != nil {
			return nil, f.trapAt(TrapOverflow, lit.Span, fmt.Sprintf("Int64 literal overflow: %s", clean))
		}
		return Int64Val(n), nil
	}
	n, err := strconv.ParseInt(clean, 10, 32)
	if err != nil {
		// Fallback to Int64 only if type was not resolved to Int32.
		if targetType == nil {
			if n64, err64 := strconv.ParseInt(clean, 10, 64); err64 == nil {
				return Int64Val(n64), nil
			}
		}
		return nil, f.trapAt(TrapOverflow, lit.Span, fmt.Sprintf("Int32 literal overflow: %s", clean))
	}
	return Int32Val(int32(n)), nil
}

func (f *evalFrame) evalFloatLit(lit *cst.FloatLit, negative bool) (Value, *TrapError) {
	clean := strings.ReplaceAll(lit.Raw, "_", "")
	if negative {
		clean = "-" + clean
	}
	v, err := strconv.ParseFloat(clean, 64)
	if err != nil {
		return nil, f.trapAt(TrapRuntime, lit.Span, fmt.Sprintf("invalid Float64 literal %q: %v", clean, err))
	}
	return Float64Val(v), nil
}

func (f *evalFrame) evalStringLit(s *cst.StringLit) (Value, *TrapError) {
	if s.Multiline {
		raw := s.Raw
		if strings.HasPrefix(raw, `"""`) && strings.HasSuffix(raw, `"""`) && len(raw) >= 6 {
			raw = raw[3 : len(raw)-3]
		}
		return StringVal(raw), nil
	}

	raw := s.Raw
	if strings.HasPrefix(raw, `"`) {
		raw = raw[1:]
	}
	if strings.HasSuffix(raw, `"`) {
		raw = raw[:len(raw)-1]
	}

	var b strings.Builder
	b.Grow(len(raw))
	for i := 0; i < len(raw); {
		if raw[i] == '\\' && i+1 < len(raw) {
			i++
			switch raw[i] {
			case '"':
				b.WriteByte('"')
			case '\\':
				b.WriteByte('\\')
			case 'n':
				b.WriteByte('\n')
			case 'r':
				b.WriteByte('\r')
			case 't':
				b.WriteByte('\t')
			case '0':
				b.WriteByte(0)
			case '$':
				b.WriteByte('$')
			default:
				b.WriteByte(raw[i])
			}
			i++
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
			val, trap := f.evalStringInterpPath(pathText, s.Span)
			if trap != nil {
				return nil, trap
			}
			b.WriteString(val.String())
			continue
		}
		b.WriteByte(raw[i])
		i++
	}
	return StringVal(b.String()), nil
}

func (f *evalFrame) evalStringInterpPath(pathText string, span cst.Span) (Value, *TrapError) {
	segs := strings.Split(pathText, ".")
	if len(segs) == 0 || segs[0] == "" {
		return nil, f.trapAt(TrapRuntime, span, fmt.Sprintf("empty string interpolation `${%s}`", pathText))
	}

	var cur Value
	startIdx := 1
	root := segs[0]

	if root == "self" {
		if len(segs) >= 2 && f.actorWorkingState != nil {
			if fv, ok := f.getActorWorkingField(segs[1]); ok {
				cur = fv
				startIdx = 2
			}
		}
		if cur == nil {
			if f.selfSlot == nil {
				return nil, f.trapAt(TrapRuntime, span, fmt.Sprintf("undefined `self` in string interpolation `${%s}`", pathText))
			}
			cur = f.selfSlot.Val
		}
	} else if slot := f.scope.lookup(root); slot != nil {
		cur = slot.Val
	} else if f.mod != nil {
		if _, ok := f.mod.Consts[root]; ok {
			v, trap := f.exec.rt.evalConst(f.exec, f.ctx, f.mod.Path, root, f.constStack)
			if trap != nil {
				return nil, trap.WithLocation(f.filePath(), span)
			}
			cur = v
		} else if imp := f.lookupImport(root); imp != nil {
			srcMod := f.exec.rt.prog.ModuleByPath[imp.SourceModule]
			if srcMod != nil {
				if _, ok := srcMod.Consts[imp.SourceName]; ok {
					v, trap := f.exec.rt.evalConst(f.exec, f.ctx, srcMod.Path, imp.SourceName, f.constStack)
					if trap != nil {
						return nil, trap.WithLocation(f.filePath(), span)
					}
					cur = v
				}
			}
		}
	}

	if cur == nil {
		return nil, f.trapAt(TrapRuntime, span, fmt.Sprintf("undefined identifier %q in string interpolation `${%s}`", root, pathText))
	}

	for i := startIdx; i < len(segs); i++ {
		fieldName := segs[i]
		switch v := cur.(type) {
		case *StructVal:
			fv, ok := v.GetField(fieldName)
			if !ok {
				return nil, f.trapAt(TrapRuntime, span, fmt.Sprintf("struct `%s` has no field %q", v.Name, fieldName))
			}
			cur = fv
		case *ActorHandle:
			if f.actor == v && f.actorWorkingState != nil {
				if fv, ok := f.getActorWorkingField(fieldName); ok {
					cur = fv
					continue
				}
			}
			return nil, f.trapAt(TrapRuntime, span, fmt.Sprintf("cannot access actor field %q outside `@exclusive`", fieldName))
		default:
			return nil, f.trapAt(TrapRuntime, span, fmt.Sprintf("cannot access field %q on %T in string interpolation", fieldName, cur))
		}
	}
	return cur, nil
}

func (f *evalFrame) evalStructLit(e *cst.StructLit) (Value, flowSignal, *TrapError) {
	// Evaluate field values in AST source order.
	evalFields := make([]NamedField, len(e.Fields))
	for i, fld := range e.Fields {
		if fld == nil {
			continue
		}
		val, flow, trap := f.evalExpr(fld.Value)
		if trap != nil || flow.isReturn {
			return nil, flow, trap
		}
		evalFields[i] = NamedField{Name: fld.Name, Val: cloneVal(val)}
	}

	var modPath, typeName string
	var typeArgs []sir.Type
	var td *sir.TypeDeclInfo
	if nt, ok := f.resolveRuntimeType(f.exprType(e)).(*sir.NamedType); ok && nt != nil {
		modPath = nt.Module
		typeName = nt.Name
		typeArgs = cloneTypeArgs(nt.Args)
		td = f.exec.rt.prog.LookupType(nt.Module, nt.Name)
	}
	if td == nil && len(e.TypePath) > 0 {
		td = f.resolveStaticTypePath(e.TypePath)
		if td != nil {
			modPath = td.Module
			typeName = td.Name
		} else {
			typeName = e.TypePath[len(e.TypePath)-1]
			if f.mod != nil {
				modPath = f.mod.Path
			}
		}
	}

	// Assemble fields in canonical declaration order (TypeDeclInfo.Fields) for deterministic EqualValues.
	if td != nil && len(td.Fields) > 0 {
		var staticStructArgs []sir.Type
		if staticNT, ok := sir.Prune(f.exprType(e)).(*sir.NamedType); ok && staticNT != nil {
			staticStructArgs = staticNT.Args
		}
		ordered := make([]NamedField, 0, len(td.Fields))
		for _, df := range td.Fields {
			if df == nil {
				continue
			}
			var val Value
			var fldExpr cst.Expr
			for idx, ef := range evalFields {
				if ef.Name == df.Name {
					val = ef.Val
					if idx < len(e.Fields) && e.Fields[idx] != nil {
						fldExpr = e.Fields[idx].Value
					}
					break
				}
			}
			if fldExpr != nil && df.Type != nil {
				expectedFieldType := substituteDeclTypeParams(df.Type, td.TypeParams, staticStructArgs)
				val = f.coerceValueForWidening(val, f.exprType(fldExpr), expectedFieldType)
			}
			ordered = append(ordered, NamedField{Name: df.Name, Val: val})
		}
		return &StructVal{Module: modPath, Name: typeName, TypeArgs: typeArgs, Fields: ordered}, flowSignal{}, nil
	}

	return &StructVal{Module: modPath, Name: typeName, TypeArgs: typeArgs, Fields: evalFields}, flowSignal{}, nil
}

func (f *evalFrame) lookupImport(localName string) *sir.ImportBinding {
	if f.mod == nil {
		return nil
	}
	for _, imp := range f.mod.Imports {
		if imp != nil && imp.LocalName == localName {
			return imp
		}
	}
	return nil
}

func (f *evalFrame) evalIdentExpr(e *cst.IdentExpr) (Value, *TrapError) {
	// 1. Local lexical binding.
	if slot := f.scope.lookup(e.Name); slot != nil {
		return cloneVal(slot.Val), nil
	}

	// 2. Module constant.
	if f.mod != nil {
		if _, ok := f.mod.Consts[e.Name]; ok {
			v, trap := f.exec.rt.evalConst(f.exec, f.ctx, f.mod.Path, e.Name, f.constStack)
			if trap != nil {
				return nil, trap.WithLocation(f.filePath(), e.Span)
			}
			return v, nil
		}

		// 3. Top-level function as a first-class value.
		if sig, ok := f.mod.Fns[e.Name]; ok && sig != nil {
			return f.makeFnRefClosure(f.mod, sig, e), nil
		}

		// 4. Imported symbol (const or fn).
		if imp := f.lookupImport(e.Name); imp != nil {
			srcMod := f.exec.rt.prog.ModuleByPath[imp.SourceModule]
			if srcMod != nil {
				if _, ok := srcMod.Consts[imp.SourceName]; ok {
					v, trap := f.exec.rt.evalConst(f.exec, f.ctx, srcMod.Path, imp.SourceName, f.constStack)
					if trap != nil {
						return nil, trap.WithLocation(f.filePath(), e.Span)
					}
					return v, nil
				}
				if sig, ok := srcMod.Fns[imp.SourceName]; ok && sig != nil {
					return f.makeFnRefClosure(srcMod, sig, e), nil
				}
			}
		}
	}

	// 5. Prelude 0-argument enum variant (`None`).
	if enumTD, variant, ok := sir.LookupPreludeVariant(e.Name); ok && len(variant.Payload) == 0 {
		var typeArgs []sir.Type
		if nt, isNT := f.resolveRuntimeType(f.exprType(e)).(*sir.NamedType); isNT && nt != nil {
			typeArgs = cloneTypeArgs(nt.Args)
		}
		return &EnumVal{
			Module:   enumTD.Module,
			EnumName: enumTD.Name,
			TypeArgs: typeArgs,
			Variant:  variant.Name,
		}, nil
	}

	return nil, f.trapAt(TrapRuntime, e.Span, fmt.Sprintf("undefined identifier %q", e.Name))
}

func (f *evalFrame) evalUnaryExpr(e *cst.UnaryExpr) (Value, flowSignal, *TrapError) {
	// Handle `-2147483648` / `-9223372036854775808` directly without intermediate positive overflow.
	if e.Op == cst.TokMinus {
		inner := unwrapParens(e.Operand)
		if intLit, ok := inner.(*cst.IntLit); ok {
			t := f.exprType(e)
			if t == nil {
				t = f.exprType(intLit)
			}
			v, trap := f.evalIntLit(intLit, true, t)
			return v, flowSignal{}, trap
		}
		if fltLit, ok := inner.(*cst.FloatLit); ok {
			v, trap := f.evalFloatLit(fltLit, true)
			return v, flowSignal{}, trap
		}
	}

	val, flow, trap := f.evalExpr(e.Operand)
	if trap != nil || flow.isReturn {
		return nil, flow, trap
	}

	switch e.Op {
	case cst.TokBang:
		bv, ok := val.(BoolVal)
		if !ok {
			return nil, flowSignal{}, f.trapAt(TrapRuntime, e.Span, "unary `!` requires Bool operand")
		}
		return BoolVal(!bool(bv)), flowSignal{}, nil

	case cst.TokMinus:
		switch v := val.(type) {
		case Int32Val:
			res, negTrap := CheckedNegInt32(int32(v))
			if negTrap != nil {
				return nil, flowSignal{}, negTrap.WithLocation(f.filePath(), e.Span)
			}
			return Int32Val(res), flowSignal{}, nil
		case Int64Val:
			res, negTrap := CheckedNegInt64(int64(v))
			if negTrap != nil {
				return nil, flowSignal{}, negTrap.WithLocation(f.filePath(), e.Span)
			}
			return Int64Val(res), flowSignal{}, nil
		case Float64Val:
			return Float64Val(-float64(v)), flowSignal{}, nil
		default:
			return nil, flowSignal{}, f.trapAt(TrapRuntime, e.Span, "unary `-` requires numeric operand")
		}

	default:
		return nil, flowSignal{}, f.trapAt(TrapRuntime, e.Span, fmt.Sprintf("unsupported unary operator `%s`", e.Op.String()))
	}
}

func (f *evalFrame) evalBinaryExpr(e *cst.BinaryExpr) (Value, flowSignal, *TrapError) {
	// Short-circuiting logical operators (`implies`, `&&`, `||`).
	if e.Op == cst.TokIdent && e.OpText == "implies" {
		lv, flow, trap := f.evalExpr(e.Left)
		if trap != nil || flow.isReturn {
			return nil, flow, trap
		}
		lb, ok := lv.(BoolVal)
		if !ok {
			return nil, flowSignal{}, f.trapAt(TrapRuntime, e.Span, "`implies` requires Bool operands")
		}
		if !bool(lb) {
			return TrueValue, flowSignal{}, nil
		}
		rv, flow, trap := f.evalExpr(e.Right)
		if trap != nil || flow.isReturn {
			return nil, flow, trap
		}
		rb, ok := rv.(BoolVal)
		if !ok {
			return nil, flowSignal{}, f.trapAt(TrapRuntime, e.Span, "`implies` requires Bool operands")
		}
		return rb, flowSignal{}, nil
	}

	if e.Op == cst.TokAnd {
		lv, flow, trap := f.evalExpr(e.Left)
		if trap != nil || flow.isReturn {
			return nil, flow, trap
		}
		lb, ok := lv.(BoolVal)
		if !ok {
			return nil, flowSignal{}, f.trapAt(TrapRuntime, e.Span, "`&&` requires Bool operands")
		}
		if !bool(lb) {
			return FalseValue, flowSignal{}, nil
		}
		rv, flow, trap := f.evalExpr(e.Right)
		if trap != nil || flow.isReturn {
			return nil, flow, trap
		}
		rb, ok := rv.(BoolVal)
		if !ok {
			return nil, flowSignal{}, f.trapAt(TrapRuntime, e.Span, "`&&` requires Bool operands")
		}
		return rb, flowSignal{}, nil
	}

	if e.Op == cst.TokOr {
		lv, flow, trap := f.evalExpr(e.Left)
		if trap != nil || flow.isReturn {
			return nil, flow, trap
		}
		lb, ok := lv.(BoolVal)
		if !ok {
			return nil, flowSignal{}, f.trapAt(TrapRuntime, e.Span, "`||` requires Bool operands")
		}
		if bool(lb) {
			return TrueValue, flowSignal{}, nil
		}
		rv, flow, trap := f.evalExpr(e.Right)
		if trap != nil || flow.isReturn {
			return nil, flow, trap
		}
		rb, ok := rv.(BoolVal)
		if !ok {
			return nil, flowSignal{}, f.trapAt(TrapRuntime, e.Span, "`||` requires Bool operands")
		}
		return rb, flowSignal{}, nil
	}

	lv, flow, trap := f.evalExpr(e.Left)
	if trap != nil || flow.isReturn {
		return nil, flow, trap
	}
	rv, flow, trap := f.evalExpr(e.Right)
	if trap != nil || flow.isReturn {
		return nil, flow, trap
	}

	switch e.Op {
	case cst.TokEq:
		return BoolVal(EqualValues(lv, rv)), flowSignal{}, nil
	case cst.TokNeq:
		return BoolVal(!EqualValues(lv, rv)), flowSignal{}, nil
	case cst.TokPlus, cst.TokMinus, cst.TokStar, cst.TokSlash, cst.TokPercent:
		res, opTrap := f.evalArithmeticBinary(e.Op, lv, rv, e.Span)
		return res, flowSignal{}, opTrap
	case cst.TokLt, cst.TokLe, cst.TokGt, cst.TokGe:
		res, cmpTrap := f.evalComparisonBinary(e.Op, lv, rv, e.Span)
		return res, flowSignal{}, cmpTrap
	default:
		return nil, flowSignal{}, f.trapAt(TrapRuntime, e.Span, fmt.Sprintf("unsupported binary operator `%s`", e.Op.String()))
	}
}

func (f *evalFrame) evalArithmeticBinary(op cst.TokenKind, lv, rv Value, span cst.Span) (Value, *TrapError) {
	switch l := lv.(type) {
	case Int32Val:
		r, ok := rv.(Int32Val)
		if !ok {
			return nil, f.trapAt(TrapRuntime, span, "mismatched Int32 operand types")
		}
		var out int32
		var trap *TrapError
		switch op {
		case cst.TokPlus:
			out, trap = CheckedAddInt32(int32(l), int32(r))
		case cst.TokMinus:
			out, trap = CheckedSubInt32(int32(l), int32(r))
		case cst.TokStar:
			out, trap = CheckedMulInt32(int32(l), int32(r))
		case cst.TokSlash:
			out, trap = CheckedDivInt32(int32(l), int32(r))
		case cst.TokPercent:
			out, trap = CheckedModInt32(int32(l), int32(r))
		}
		if trap != nil {
			return nil, trap.WithLocation(f.filePath(), span)
		}
		return Int32Val(out), nil

	case Int64Val:
		r, ok := rv.(Int64Val)
		if !ok {
			return nil, f.trapAt(TrapRuntime, span, "mismatched Int64 operand types")
		}
		var out int64
		var trap *TrapError
		switch op {
		case cst.TokPlus:
			out, trap = CheckedAddInt64(int64(l), int64(r))
		case cst.TokMinus:
			out, trap = CheckedSubInt64(int64(l), int64(r))
		case cst.TokStar:
			out, trap = CheckedMulInt64(int64(l), int64(r))
		case cst.TokSlash:
			out, trap = CheckedDivInt64(int64(l), int64(r))
		case cst.TokPercent:
			out, trap = CheckedModInt64(int64(l), int64(r))
		}
		if trap != nil {
			return nil, trap.WithLocation(f.filePath(), span)
		}
		return Int64Val(out), nil

	case Float64Val:
		r, ok := rv.(Float64Val)
		if !ok {
			return nil, f.trapAt(TrapRuntime, span, "mismatched Float64 operand types")
		}
		lf, rf := float64(l), float64(r)
		switch op {
		case cst.TokPlus:
			return Float64Val(lf + rf), nil
		case cst.TokMinus:
			return Float64Val(lf - rf), nil
		case cst.TokStar:
			return Float64Val(lf * rf), nil
		case cst.TokSlash:
			return Float64Val(lf / rf), nil
		default:
			return nil, f.trapAt(TrapRuntime, span, fmt.Sprintf("unsupported Float64 operator `%s`", op.String()))
		}

	default:
		return nil, f.trapAt(TrapRuntime, span, fmt.Sprintf("arithmetic operator `%s` requires numeric operands", op.String()))
	}
}

func (f *evalFrame) evalComparisonBinary(op cst.TokenKind, lv, rv Value, span cst.Span) (Value, *TrapError) {
	// Keep strict IEEE-754 Float64 comparisons (NaN < x, NaN <= x, etc. are all false).
	if lf, isF := lv.(Float64Val); isF {
		rf, ok := rv.(Float64Val)
		if !ok {
			return nil, f.trapAt(TrapRuntime, span, "mismatched Float64 comparison operands")
		}
		switch op {
		case cst.TokLt:
			return BoolVal(lf < rf), nil
		case cst.TokLe:
			return BoolVal(lf <= rf), nil
		case cst.TokGt:
			return BoolVal(lf > rf), nil
		case cst.TokGe:
			return BoolVal(lf >= rf), nil
		}
	}

	var prog *sir.Program
	if f.exec != nil && f.exec.rt != nil {
		prog = f.exec.rt.prog
	}
	c, ok := CompareValues(prog, lv, rv)
	if !ok {
		return nil, f.trapAt(TrapRuntime, span, fmt.Sprintf("comparison operator `%s` requires orderable operands", op.String()))
	}
	switch op {
	case cst.TokLt:
		return BoolVal(c < 0), nil
	case cst.TokLe:
		return BoolVal(c <= 0), nil
	case cst.TokGt:
		return BoolVal(c > 0), nil
	case cst.TokGe:
		return BoolVal(c >= 0), nil
	}
	return nil, f.trapAt(TrapRuntime, span, fmt.Sprintf("unsupported comparison operator `%s`", op.String()))
}

func (f *evalFrame) evalRangeExpr(e *cst.RangeExpr) (Value, flowSignal, *TrapError) {
	sv, flow, trap := f.evalExpr(e.Start)
	if trap != nil || flow.isReturn {
		return nil, flow, trap
	}
	ev, flow, trap := f.evalExpr(e.End)
	if trap != nil || flow.isReturn {
		return nil, flow, trap
	}
	switch s := sv.(type) {
	case Int32Val:
		end, ok := ev.(Int32Val)
		if !ok {
			return nil, flowSignal{}, f.trapAt(TrapRuntime, e.Span, "range bounds must have matching integer types")
		}
		return &RangeVal{Start: int64(s), End: int64(end), IsInt64: false}, flowSignal{}, nil
	case Int64Val:
		end, ok := ev.(Int64Val)
		if !ok {
			return nil, flowSignal{}, f.trapAt(TrapRuntime, e.Span, "range bounds must have matching integer types")
		}
		return &RangeVal{Start: int64(s), End: int64(end), IsInt64: true}, flowSignal{}, nil
	default:
		return nil, flowSignal{}, f.trapAt(TrapRuntime, e.Span, "range bounds must be Int32 or Int64")
	}
}

func extractStaticPath(e cst.Expr) ([]string, bool) {
	e = unwrapParens(e)
	switch n := e.(type) {
	case *cst.IdentExpr:
		return []string{n.Name}, true
	case *cst.FieldExpr:
		base, ok := extractStaticPath(n.X)
		if !ok {
			return nil, false
		}
		out := make([]string, len(base)+1)
		copy(out, base)
		out[len(base)] = n.Field
		return out, true
	default:
		return nil, false
	}
}

func (f *evalFrame) resolveStaticTypePath(path []string) *sir.TypeDeclInfo {
	if len(path) == 0 || f.exec == nil || f.exec.rt == nil {
		return nil
	}
	// Lexical local bindings (and module constants) always take priority over
	// module/type paths of any segment length.
	if f.scope.lookup(path[0]) != nil {
		return nil
	}
	if f.mod != nil {
		if _, isConst := f.mod.Consts[path[0]]; isConst {
			return nil
		}
	}
	if len(path) == 1 {
		name := path[0]
		if f.mod != nil {
			if td, ok := f.mod.Types[name]; ok {
				return td
			}
			if imp := f.lookupImport(name); imp != nil {
				if srcMod := f.exec.rt.prog.ModuleByPath[imp.SourceModule]; srcMod != nil {
					if td, ok := srcMod.Types[imp.SourceName]; ok {
						return td
					}
				}
			}
		}
		if td, ok := sir.LookupBuiltinType(name); ok {
			return td
		}
		return nil
	}
	modStr := strings.Join(path[:len(path)-1], ".")
	if srcMod := f.exec.rt.prog.ModuleByPath[modStr]; srcMod != nil {
		if td, ok := srcMod.Types[path[len(path)-1]]; ok {
			return td
		}
	}
	return nil
}

func (f *evalFrame) evalFieldExpr(e *cst.FieldExpr) (Value, flowSignal, *TrapError) {
	// 0. Static function reference resolved by SIR (associated functions like
	// `Pct.from`, `Box.make`, `List.new`, `HttpServer.default`, or module-qualified fns).
	if f.exec != nil && f.exec.rt != nil && f.exec.rt.prog != nil {
		if sig := f.exec.rt.prog.FnRefSigs[e]; sig != nil {
			targetMod := f.exec.rt.prog.ModuleByPath[sig.Module]
			return f.makeFnRefClosure(targetMod, sig, e), flowSignal{}, nil
		}
	}

	// 1. Static enum unit variant (`Tier.Standard`, `a.b.Tier.Standard`) or
	// static associated function fallback (`Pct.from`, `Box.make`, `List.new`).
	if path, ok := extractStaticPath(e.X); ok {
		if td := f.resolveStaticTypePath(path); td != nil {
			if td.Kind == sir.SymEnum {
				for _, v := range td.Variants {
					if v != nil && v.Name == e.Field {
						var typeArgs []sir.Type
						if nt, isNT := f.resolveRuntimeType(f.exprType(e)).(*sir.NamedType); isNT && nt != nil {
							typeArgs = cloneTypeArgs(nt.Args)
						}
						return &EnumVal{
							Module:   td.Module,
							EnumName: td.Name,
							TypeArgs: typeArgs,
							Variant:  v.Name,
						}, flowSignal{}, nil
					}
				}
			}
			if td.Kind == sir.SymBuiltin {
				if sig, found := sir.LookupPreludeAssocFn(td.Name, e.Field); found && sig != nil {
					return f.makeFnRefClosure(nil, sig, e), flowSignal{}, nil
				}
			}
			if td.Kind == sir.SymStruct || td.Kind == sir.SymEnum || td.Kind == sir.SymTypeWrapper {
				for _, m := range td.Methods {
					if m != nil && !m.HasSelf && m.Name == e.Field {
						targetMod := f.exec.rt.prog.ModuleByPath[m.Module]
						return f.makeFnRefClosure(targetMod, m, e), flowSignal{}, nil
					}
				}
			}
		}
		// 2. Module-qualified const or fn (`a.b.CONST`, `a.b.myFn`).
		// Local bindings and module constants always take priority over module paths
		// of ANY segment length.
		skipMod := f.scope.lookup(path[0]) != nil
		if !skipMod && f.mod != nil {
			if _, isConst := f.mod.Consts[path[0]]; isConst {
				skipMod = true
			}
		}
		if !skipMod {
			modStr := strings.Join(path, ".")
			if targetMod := f.exec.rt.prog.ModuleByPath[modStr]; targetMod != nil {
				if _, ok := targetMod.Consts[e.Field]; ok {
					v, trap := f.exec.rt.evalConst(f.exec, f.ctx, targetMod.Path, e.Field, f.constStack)
					if trap != nil {
						return nil, flowSignal{}, trap.WithLocation(f.filePath(), e.Span)
					}
					return v, flowSignal{}, nil
				}
				if sig, ok := targetMod.Fns[e.Field]; ok && sig != nil {
					return f.makeFnRefClosure(targetMod, sig, e), flowSignal{}, nil
				}
			}
		}
	}

	// 3. Actor `self.<state>` access inside `@exclusive`, state init, or invariant.
	if _, isSelf := unwrapParens(e.X).(*cst.SelfExpr); isSelf && f.actorWorkingState != nil {
		if v, ok := f.getActorWorkingField(e.Field); ok {
			return cloneVal(v), flowSignal{}, nil
		}
	}

	// 4. Value field access.
	xVal, flow, trap := f.evalExpr(e.X)
	if trap != nil || flow.isReturn {
		return nil, flow, trap
	}
	switch v := xVal.(type) {
	case *StructVal:
		fv, ok := v.GetField(e.Field)
		if !ok {
			return nil, flowSignal{}, f.trapAt(TrapRuntime, e.Span, fmt.Sprintf("struct `%s` has no field %q", v.Name, e.Field))
		}
		return cloneVal(fv), flowSignal{}, nil
	case *ActorHandle:
		if f.actor == v && f.actorWorkingState != nil {
			if fv, ok := f.getActorWorkingField(e.Field); ok {
				return cloneVal(fv), flowSignal{}, nil
			}
		}
		for _, cp := range v.CtorParams {
			if cp.Name == e.Field {
				return cloneVal(cp.Val), flowSignal{}, nil
			}
		}
		return nil, flowSignal{}, f.trapAt(TrapRuntime, e.Span, fmt.Sprintf("actor `%s` has no accessible field %q", v.Name, e.Field))
	default:
		return nil, flowSignal{}, f.trapAt(TrapRuntime, e.Span, fmt.Sprintf("cannot access field %q on value %T", e.Field, xVal))
	}
}

func (f *evalFrame) evalAwaitExpr(e *cst.AwaitExpr) (Value, flowSignal, *TrapError) {
	val, flow, trap := f.evalExpr(e.X)
	if trap != nil || flow.isReturn {
		return nil, flow, trap
	}
	// Waiting on a spawned `Task<T>` handle.
	if tv, ok := val.(*TaskVal); ok && tv != nil {
		var wrappers []*TaskVal
		cur := tv
		for cur.Inner != nil {
			wrappers = append(wrappers, cur)
			cur = cur.Inner
		}
		select {
		case <-cur.Done:
		case <-f.ctx.Done():
			return nil, flowSignal{}, f.trapAt(TrapCancelled, e.Span, fmt.Sprintf("await cancelled: %v", f.ctx.Err()))
		}
		if cur.Trap != nil {
			return nil, flowSignal{}, cur.Trap
		}
		resVal := cloneVal(cur.Val)
		for i := len(wrappers) - 1; i >= 0; i-- {
			w := wrappers[i]
			resVal = coerceValueForWideningWithRows(resVal, w.ActualType, w.ExpectType, w.WideningRow)
		}
		return resVal, flowSignal{}, nil
	}
	// Awaiting a suspending call (already evaluated synchronously in Go).
	if trap := f.checkStep(e.Span); trap != nil {
		return nil, flowSignal{}, trap
	}
	return val, flowSignal{}, nil
}

func (f *evalFrame) evalTryExpr(e *cst.TryExpr) (Value, flowSignal, *TrapError) {
	val, flow, trap := f.evalExpr(e.X)
	if trap != nil || flow.isReturn {
		return nil, flow, trap
	}
	ev, ok := val.(*EnumVal)
	if !ok || ev == nil {
		return nil, flowSignal{}, f.trapAt(TrapRuntime, e.Span, "`?` operator requires Result or Option value")
	}
	switch ev.Variant {
	case "Ok", "Some":
		if len(ev.Payload) != 1 {
			return nil, flowSignal{}, f.trapAt(TrapRuntime, e.Span, fmt.Sprintf("malformed `%s` value", ev.Variant))
		}
		return cloneVal(ev.Payload[0]), flowSignal{}, nil
	case "Err", "None":
		cloned := ev.Clone().(*EnumVal)
		var retTypeArgs []sir.Type
		if retT := f.resolveRuntimeType(f.expectedReturnType); retT != nil {
			if retNT, ok := sir.Prune(retT).(*sir.NamedType); ok && retNT != nil &&
				retNT.Module == cloned.Module && retNT.Name == cloned.EnumName &&
				len(retNT.Args) > 0 && !hasUnresolvedTypeParam(retNT.Args) {
				retTypeArgs = cloneTypeArgs(retNT.Args)
			}
		}
		cloned.TypeArgs = retTypeArgs
		if len(cloned.Payload) == 1 && cloned.Variant == "Err" {
			if _, actualErr, okActual := sir.IsResultType(f.exprType(e.X)); okActual {
				if _, expectedErr, okExp := sir.IsResultType(f.staticReturnType); okExp {
					cloned.Payload[0] = f.coerceValueForWidening(cloned.Payload[0], actualErr, expectedErr)
				}
			}
		}
		return nil, flowSignal{isReturn: true, retVal: cloned}, nil
	default:
		return nil, flowSignal{}, f.trapAt(TrapRuntime, e.Span, fmt.Sprintf("`?` operator cannot unpack variant `%s`", ev.Variant))
	}
}

func (f *evalFrame) evalIfExpr(e *cst.IfExpr) (Value, flowSignal, *TrapError) {
	condVal, flow, trap := f.evalExpr(e.Cond)
	if trap != nil || flow.isReturn {
		return nil, flow, trap
	}
	cb, ok := condVal.(BoolVal)
	if !ok {
		return nil, flowSignal{}, f.trapAt(TrapRuntime, e.Cond.NodeSpan(), "`if` condition must be Bool")
	}
	if bool(cb) {
		val, bFlow, bTrap := f.evalBlockExpr(e.Then)
		if bTrap != nil || bFlow.isReturn {
			return val, bFlow, bTrap
		}
		return f.coerceValueForWidening(val, f.exprType(e.Then), f.exprType(e)), flowSignal{}, nil
	}
	if e.Else != nil {
		val, eFlow, eTrap := f.evalExpr(e.Else)
		if eTrap != nil || eFlow.isReturn {
			return val, eFlow, eTrap
		}
		return f.coerceValueForWidening(val, f.exprType(e.Else), f.exprType(e)), flowSignal{}, nil
	}
	return UnitValue, flowSignal{}, nil
}

// -----------------------------------------------------------------------------
// Match Expressions & Pattern Matching
// -----------------------------------------------------------------------------

func (f *evalFrame) evalMatchExpr(e *cst.MatchExpr) (Value, flowSignal, *TrapError) {
	scrut, flow, trap := f.evalExpr(e.Scrutinee)
	if trap != nil || flow.isReturn {
		return nil, flow, trap
	}

	for _, arm := range e.Arms {
		if arm == nil {
			continue
		}
		for _, pat := range arm.Patterns {
			if pat == nil {
				continue
			}
			bindings, matched, matchTrap := f.matchPattern(pat, scrut)
			if matchTrap != nil {
				return nil, flowSignal{}, matchTrap
			}
			if matched {
				prev := f.pushScope()
				for _, b := range bindings {
					f.scope.define(b.Name, b.Val, false)
				}
				res, armFlow, armTrap := f.evalExpr(arm.Body)
				f.restoreScope(prev)
				if armTrap != nil || armFlow.isReturn {
					return res, armFlow, armTrap
				}
				return f.coerceValueForWidening(res, f.exprType(arm.Body), f.exprType(e)), flowSignal{}, nil
			}
		}
	}

	return nil, flowSignal{}, f.trapAt(TrapRuntime, e.Span, "non-exhaustive match at runtime")
}

func isASCIIUpperStart(s string) bool {
	return len(s) > 0 && s[0] >= 'A' && s[0] <= 'Z'
}

func (f *evalFrame) matchPattern(pat cst.Pattern, val Value) ([]NamedField, bool, *TrapError) {
	switch p := pat.(type) {
	case *cst.WildcardPattern:
		return nil, true, nil

	case *cst.IdentPattern:
		if isASCIIUpperStart(p.Name) {
			ev, ok := val.(*EnumVal)
			if !ok || ev == nil || ev.Variant != p.Name || len(ev.Payload) != 0 {
				return nil, false, nil
			}
			return nil, true, nil
		}
		if p.Name == "" || p.Name == "_" {
			return nil, true, nil
		}
		return []NamedField{{Name: p.Name, Val: cloneVal(val)}}, true, nil

	case *cst.LiteralPattern:
		litVal, trap := f.evalPatternLiteral(p, val)
		if trap != nil {
			return nil, false, trap
		}
		return nil, EqualValues(val, litVal), nil

	case *cst.VariantPattern:
		ev, ok := val.(*EnumVal)
		if !ok || ev == nil || len(p.Path) == 0 {
			return nil, false, nil
		}
		variantName := p.Path[len(p.Path)-1]
		if ev.Variant != variantName || len(ev.Payload) != len(p.Args) {
			return nil, false, nil
		}
		var bindings []NamedField
		for i, subPat := range p.Args {
			subBinds, matched, trap := f.matchPattern(subPat, ev.Payload[i])
			if trap != nil {
				return nil, false, trap
			}
			if !matched {
				return nil, false, nil
			}
			bindings = append(bindings, subBinds...)
		}
		return bindings, true, nil

	default:
		return nil, false, f.trapAt(TrapRuntime, pat.NodeSpan(), fmt.Sprintf("unsupported pattern %T", pat))
	}
}

func (f *evalFrame) evalPatternLiteral(p *cst.LiteralPattern, scrut Value) (Value, *TrapError) {
	switch lit := p.Literal.(type) {
	case *cst.BoolLit:
		return BoolVal(lit.Value), nil
	case *cst.IntLit:
		var target sir.Type = sir.TypeInt32
		if _, is64 := scrut.(Int64Val); is64 {
			target = sir.TypeInt64
		}
		return f.evalIntLit(lit, p.Negated, target)
	case *cst.FloatLit:
		return f.evalFloatLit(lit, p.Negated)
	case *cst.StringLit:
		return f.evalStringLit(lit)
	default:
		return nil, f.trapAt(TrapRuntime, p.Span, fmt.Sprintf("unsupported literal pattern %T", p.Literal))
	}
}

// -----------------------------------------------------------------------------
// Closures & Quantifiers
// -----------------------------------------------------------------------------

func collectSigRowVars(sig *sir.FnSig) []string {
	if sig == nil || len(sig.TypeParams) == 0 {
		return nil
	}
	var out []string
	for _, tp := range sig.TypeParams {
		if tp == nil || !tp.IsEffectRow || tp.Name == "" {
			continue
		}
		if !slices.Contains(out, tp.Name) {
			out = append(out, tp.Name)
		}
	}
	return out
}

func (f *evalFrame) makeFnRefClosure(mod *sir.Module, sig *sir.FnSig, expr cst.Expr) *ClosureVal {
	var fnType *sir.FnType
	if ft, isFn := f.resolveRuntimeType(f.exprType(expr)).(*sir.FnType); isFn && ft != nil {
		fnType = ft
	}
	var typeEnv []TypeArgBinding
	if fnType != nil && sig != nil {
		bindFnSigTypeParams(sig, fnType, &typeEnv)
	}
	var rowEnv []*RowEvidenceEntry
	if expr != nil && sig != nil && f.exec != nil && f.exec.rt != nil && f.exec.rt.prog != nil {
		if typeInsts := f.exec.rt.prog.FnRefTypeInsts[expr]; len(typeInsts) > 0 {
			instIdx := 0
			for _, tp := range sig.TypeParams {
				if tp == nil || tp.IsEffectRow {
					continue
				}
				if instIdx < len(typeInsts) {
					mergeTypeBinding(&typeEnv, tp.Name, f.resolveRuntimeType(typeInsts[instIdx]))
				}
				instIdx++
			}
		}
		if insts := f.exec.rt.prog.FnRefRowInsts[expr]; len(insts) > 0 {
			rowEnv = f.buildRowEntriesFromInsts(sig, insts)
		}
	}
	return &ClosureVal{
		FnRef:        sig,
		Module:       mod,
		RowEnv:       rowEnv,
		TypeEnv:      typeEnv,
		StaticFnType: fnType,
	}
}

func (f *evalFrame) evalClosureExpr(e *cst.ClosureExpr) *ClosureVal {
	var selfSnap Value
	if f.selfSlot != nil {
		selfSnap = cloneVal(f.selfSlot.Val)
	}
	var staticFnType *sir.FnType
	if ft, ok := f.exprType(e).(*sir.FnType); ok {
		staticFnType = ft
	}
	var capturedRowEnv []*RowEvidenceEntry
	if len(f.rowEnv) > 0 {
		capturedRowEnv = make([]*RowEvidenceEntry, len(f.rowEnv))
		copy(capturedRowEnv, f.rowEnv)
	}
	return &ClosureVal{
		Params:       e.Params,
		Body:         e.Body,
		Captured:     f.scope.snapshotImmutable(),
		SelfVal:      selfSnap,
		Module:       f.mod,
		RowEnv:       capturedRowEnv,
		TypeEnv:      f.typeEnv,
		StaticFnType: staticFnType,
	}
}

func (f *evalFrame) evalQuantifierExpr(e *cst.QuantifierExpr) (Value, flowSignal, *TrapError) {
	if e.Domain == nil {
		return nil, flowSignal{}, f.trapAt(TrapRuntime, e.Span, fmt.Sprintf("unbounded `%s` quantifier cannot be evaluated at runtime", e.Kind))
	}
	domVal, flow, trap := f.evalExpr(e.Domain)
	if trap != nil || flow.isReturn {
		return nil, flow, trap
	}

	isForall := e.Kind == "forall"
	evalBody := func(el Value) (done bool, shortVal Value, bodyFlow flowSignal, bodyTrap *TrapError) {
		if stepTrap := f.checkStep(e.Span); stepTrap != nil {
			return true, nil, flowSignal{}, stepTrap
		}
		prev := f.pushScope()
		f.scope.define(e.Var, el, false)
		bv, bf, bt := f.evalExpr(e.Body)
		f.restoreScope(prev)
		if bt != nil || bf.isReturn {
			return true, nil, bf, bt
		}
		b, ok := bv.(BoolVal)
		if !ok {
			return true, nil, flowSignal{}, f.trapAt(TrapRuntime, e.Body.NodeSpan(), fmt.Sprintf("`%s` body must evaluate to Bool", e.Kind))
		}
		if isForall && !bool(b) {
			return true, FalseValue, flowSignal{}, nil
		}
		if !isForall && bool(b) {
			return true, TrueValue, flowSignal{}, nil
		}
		return false, nil, flowSignal{}, nil
	}

	switch dv := domVal.(type) {
	case *RangeVal:
		if dv != nil && dv.Start < dv.End {
			for cur := dv.Start; ; {
				var el Value
				if dv.IsInt64 {
					el = Int64Val(cur)
				} else {
					el = Int32Val(int32(cur))
				}
				done, shortVal, bf, bt := evalBody(el)
				if done {
					return shortVal, bf, bt
				}
				if cur == math.MaxInt64 || cur+1 >= dv.End {
					break
				}
				cur++
			}
		}
	case *ListVal:
		if dv != nil {
			for _, el := range dv.Elems {
				done, shortVal, bf, bt := evalBody(el)
				if done {
					return shortVal, bf, bt
				}
			}
		}
	case *SetVal:
		if dv != nil {
			for _, el := range dv.Elems {
				done, shortVal, bf, bt := evalBody(el)
				if done {
					return shortVal, bf, bt
				}
			}
		}
	default:
		return nil, flowSignal{}, f.trapAt(TrapRuntime, e.Domain.NodeSpan(), fmt.Sprintf("`%s` domain must be Range, List, or Set", e.Kind))
	}

	return BoolVal(isForall), flowSignal{}, nil
}

// -----------------------------------------------------------------------------
// Scoped Effects (`with`)
// -----------------------------------------------------------------------------

func (f *evalFrame) resolveEffectDeclByName(name string) *sir.TypeDeclInfo {
	if f.mod != nil {
		if td, ok := f.mod.Types[name]; ok && td.Kind == sir.SymEffect {
			return td
		}
		if imp := f.lookupImport(name); imp != nil {
			if srcMod := f.exec.rt.prog.ModuleByPath[imp.SourceModule]; srcMod != nil {
				if td, ok := srcMod.Types[imp.SourceName]; ok && td.Kind == sir.SymEffect {
					return td
				}
			}
		}
	}
	return nil
}

func (f *evalFrame) evalWithExpr(w *cst.WithExpr) (Value, flowSignal, *TrapError) {
	outerEnv := f.effEnv
	bindings := make([]EffectBinding, 0, len(w.Bindings))

	// Evaluate ALL handler expressions left-to-right in the OUTER EffectEnv (sibling handlers invisible).
	for _, b := range w.Bindings {
		if b == nil {
			continue
		}
		effDecl := f.resolveEffectDeclByName(b.Effect)
		if effDecl == nil {
			return nil, flowSignal{}, f.trapAt(TrapUnhandledEffect, b.Span, fmt.Sprintf("unknown effect %q in `with`", b.Effect))
		}
		hVal, flow, trap := f.evalExpr(b.Handler)
		if trap != nil || flow.isReturn {
			return nil, flow, trap
		}
		hv, wrapTrap := f.wrapHandlerValue(effDecl.Module, effDecl.Name, hVal, f.exprType(b.Handler), outerEnv, b.Span)
		if wrapTrap != nil {
			return nil, flowSignal{}, wrapTrap
		}
		bindings = append(bindings, EffectBinding{
			EffectMod:  effDecl.Module,
			EffectName: effDecl.Name,
			Handler:    hv,
		})
	}

	childEnv := outerEnv.Extend(bindings)
	prevEnv := f.effEnv
	f.effEnv = childEnv
	val, flow, trap := f.evalBlockExpr(w.Body)
	f.effEnv = prevEnv
	return val, flow, trap
}

func (f *evalFrame) wrapHandlerValue(
	effMod, effName string,
	val Value,
	staticType sir.Type,
	capturedBg *EffectEnv,
	span cst.Span,
) (*HandlerVal, *TrapError) {
	// Already a HandlerVal (Mode B param or derived handle `tx`): preserve its captured background env!
	if hv, ok := val.(*HandlerVal); ok && hv != nil {
		return hv, nil
	}

	// Standard HTTP server adapter: `impl Http for HttpServer effects { Net }`.
	if effMod == "std.net.http" && effName == "Http" {
		if sv, ok := val.(*StructVal); ok && sv != nil && sv.Module == "std.net.http" && sv.Name == "HttpServer" {
			if f.exec.host == nil {
				return nil, f.trapAt(TrapUnhandledEffect, span, "`HttpServer` host runtime is unavailable in isolated `@test` execution")
			}
			hv := f.exec.host.HTTPServerHandler(func(cbCtx context.Context, cb Value, cbArgs []Value) (Value, *TrapError) {
				return f.exec.invokeCallbackValue(cbCtx, cb, cbArgs, capturedBg, span)
			})
			hv.CapturedBg = capturedBg
			return hv, nil
		}
	}

	rec, lookupTrap := f.lookupImplForValue(effMod, effName, val, staticType, span)
	if lookupTrap != nil {
		return nil, lookupTrap
	}
	if rec == nil {
		return nil, f.trapAt(TrapUnhandledEffect, span,
			fmt.Sprintf("no `impl %s` found for handler value %s", declKey(effMod, effName), val.String()))
	}
	implMod := f.exec.rt.prog.ModuleByPath[rec.Module]
	return &HandlerVal{
		EffectMod:  effMod,
		EffectName: effName,
		Concrete:   cloneVal(val),
		Impl:       rec,
		ImplMod:    implMod,
		CapturedBg: capturedBg,
	}, nil
}

func (f *evalFrame) resolveRuntimeType(t sir.Type) sir.Type {
	t = sir.Prune(t)
	if t == nil {
		return nil
	}
	switch v := t.(type) {
	case *sir.TypeParamType:
		for i := len(f.typeEnv) - 1; i >= 0; i-- {
			if f.typeEnv[i].Name == v.Name && f.typeEnv[i].Type != nil {
				return f.typeEnv[i].Type
			}
		}
		return v
	case *sir.NamedType:
		if len(v.Args) == 0 {
			return v
		}
		newArgs := make([]sir.Type, len(v.Args))
		changed := false
		for i, a := range v.Args {
			ra := f.resolveRuntimeType(a)
			newArgs[i] = ra
			if ra != a {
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
			rp := f.resolveRuntimeType(p.Type)
			newParams[i] = sir.FnParamType{Name: p.Name, Type: rp, Mutable: p.Mutable}
			if rp != p.Type {
				changed = true
			}
		}
		newRet := f.resolveRuntimeType(v.Return)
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

func (f *evalFrame) runtimeTypeOfVal(val Value, staticType sir.Type) sir.Type {
	resolvedStatic := f.resolveRuntimeType(staticType)
	staticArgsFor := func(mod, name string) []sir.Type {
		if nt, ok := resolvedStatic.(*sir.NamedType); ok && nt != nil && nt.Module == mod && nt.Name == name && len(nt.Args) > 0 && !hasUnresolvedTypeParam(nt.Args) {
			return nt.Args
		}
		return nil
	}
	pickArgs := func(valArgs []sir.Type, mod, name string) []sir.Type {
		if len(valArgs) > 0 && !hasUnresolvedTypeParam(valArgs) {
			return valArgs
		}
		if sArgs := staticArgsFor(mod, name); len(sArgs) > 0 {
			return sArgs
		}
		return nil
	}

	switch tv := val.(type) {
	case UnitVal:
		return sir.TypeUnit
	case BoolVal:
		return sir.TypeBool
	case Int32Val:
		return sir.TypeInt32
	case Int64Val:
		return sir.TypeInt64
	case Float64Val:
		return sir.TypeFloat64
	case StringVal:
		return sir.TypeString
	case *BytesVal:
		return sir.TypeBytes
	case *RangeVal:
		if tv != nil && tv.IsInt64 {
			return &sir.NamedType{Name: "Range", Kind: sir.SymBuiltin, Args: []sir.Type{sir.TypeInt64}}
		}
		return &sir.NamedType{Name: "Range", Kind: sir.SymBuiltin, Args: []sir.Type{sir.TypeInt32}}
	case *ListVal:
		var valArgs []sir.Type
		if tv != nil {
			valArgs = tv.TypeArgs
		}
		return &sir.NamedType{Name: "List", Kind: sir.SymBuiltin, Args: pickArgs(valArgs, "", "List")}
	case *MapVal:
		var valArgs []sir.Type
		if tv != nil {
			valArgs = tv.TypeArgs
		}
		return &sir.NamedType{Name: "Map", Kind: sir.SymBuiltin, Args: pickArgs(valArgs, "", "Map")}
	case *SetVal:
		var valArgs []sir.Type
		if tv != nil {
			valArgs = tv.TypeArgs
		}
		return &sir.NamedType{Name: "Set", Kind: sir.SymBuiltin, Args: pickArgs(valArgs, "", "Set")}
	case *StructVal:
		if tv != nil {
			return &sir.NamedType{Module: tv.Module, Name: tv.Name, Kind: sir.SymStruct, Args: pickArgs(tv.TypeArgs, tv.Module, tv.Name)}
		}
	case *EnumVal:
		if tv != nil {
			return &sir.NamedType{Module: tv.Module, Name: tv.EnumName, Kind: sir.SymEnum, Args: pickArgs(tv.TypeArgs, tv.Module, tv.EnumName)}
		}
	case *WrappedVal:
		if tv != nil {
			return &sir.NamedType{Module: tv.Module, Name: tv.TypeName, Kind: sir.SymTypeWrapper, Args: pickArgs(tv.TypeArgs, tv.Module, tv.TypeName)}
		}
	case *ActorHandle:
		if tv != nil {
			return &sir.NamedType{Module: tv.Module, Name: tv.Name, Kind: sir.SymActor, Args: pickArgs(tv.TypeArgs, tv.Module, tv.Name)}
		}
	}
	return resolvedStatic
}

func runtimeTypeIdentity(v Value) (modPath, typeName string, ok bool) {
	switch tv := v.(type) {
	case UnitVal:
		return "", "Unit", true
	case BoolVal:
		return "", "Bool", true
	case Int32Val:
		return "", "Int32", true
	case Int64Val:
		return "", "Int64", true
	case Float64Val:
		return "", "Float64", true
	case StringVal:
		return "", "String", true
	case *BytesVal:
		return "", "Bytes", true
	case *RangeVal:
		return "", "Range", true
	case *ListVal:
		return "", "List", true
	case *MapVal:
		return "", "Map", true
	case *SetVal:
		return "", "Set", true
	case *StructVal:
		if tv != nil {
			return tv.Module, tv.Name, true
		}
	case *EnumVal:
		if tv != nil {
			return tv.Module, tv.EnumName, true
		}
	case *WrappedVal:
		if tv != nil {
			return tv.Module, tv.TypeName, true
		}
	case *ActorHandle:
		if tv != nil {
			return tv.Module, tv.Name, true
		}
	}
	return "", "", false
}

func matchRuntimeImplPattern(pattern, actual sir.Type, bindings map[string]sir.Type) bool {
	pattern = sir.Prune(pattern)
	actual = sir.Prune(actual)
	if pattern == nil || actual == nil {
		return pattern == actual
	}
	if sir.IsErrorType(pattern) || sir.IsErrorType(actual) {
		return true
	}
	switch p := pattern.(type) {
	case *sir.TypeParamType:
		if bound, exists := bindings[p.Name]; exists {
			return bound.Equal(actual)
		}
		bindings[p.Name] = actual
		return true
	case *sir.PrimType:
		a, ok := actual.(*sir.PrimType)
		return ok && p.Kind == a.Kind
	case *sir.NamedType:
		switch a := actual.(type) {
		case *sir.NamedType:
			if p.Module != a.Module || p.Name != a.Name || len(p.Args) != len(a.Args) {
				return false
			}
			for i := range p.Args {
				if !matchRuntimeImplPattern(p.Args[i], a.Args[i], bindings) {
					return false
				}
			}
			return true
		case *sir.PrimType:
			return p.Module == "" && p.Name == a.String() && len(p.Args) == 0
		default:
			return false
		}
	case *sir.FnType:
		a, ok := actual.(*sir.FnType)
		if !ok || len(p.Params) != len(a.Params) {
			return false
		}
		for i := range p.Params {
			if p.Params[i].Mutable != a.Params[i].Mutable {
				return false
			}
			if !matchRuntimeImplPattern(p.Params[i].Type, a.Params[i].Type, bindings) {
				return false
			}
		}
		return matchRuntimeImplPattern(p.Return, a.Return, bindings)
	default:
		return pattern.Equal(actual)
	}
}

func typeHasUnresolvedParam(t sir.Type) bool {
	t = sir.Prune(t)
	if t == nil {
		return true
	}
	switch v := t.(type) {
	case *sir.TypeParamType, *sir.InferVar:
		return true
	case *sir.NamedType:
		for _, a := range v.Args {
			if typeHasUnresolvedParam(a) {
				return true
			}
		}
		return false
	case *sir.FnType:
		for _, p := range v.Params {
			if typeHasUnresolvedParam(p.Type) {
				return true
			}
		}
		return typeHasUnresolvedParam(v.Return)
	default:
		return false
	}
}

func hasUnresolvedTypeParam(args []sir.Type) bool {
	for _, a := range args {
		if typeHasUnresolvedParam(a) {
			return true
		}
	}
	return false
}

func typeContainsTypeParam(t sir.Type) bool {
	t = sir.Prune(t)
	if t == nil {
		return false
	}
	switch v := t.(type) {
	case *sir.TypeParamType:
		return true
	case *sir.NamedType:
		for _, a := range v.Args {
			if typeContainsTypeParam(a) {
				return true
			}
		}
		return false
	case *sir.FnType:
		for _, p := range v.Params {
			if typeContainsTypeParam(p.Type) {
				return true
			}
		}
		return typeContainsTypeParam(v.Return)
	default:
		return false
	}
}

func (f *evalFrame) lookupImplForValue(targetMod, targetName string, val Value, staticType sir.Type, span cst.Span) (*sir.ImplRecord, *TrapError) {
	prog := f.exec.rt.prog
	forMod, forName, ok := runtimeTypeIdentity(val)
	if !ok {
		return nil, nil
	}
	actualType := f.runtimeTypeOfVal(val, staticType)
	allowTest := (f.mod != nil && f.mod.IsTestFile) || (f.exec != nil && f.exec.allowTestImpls)

	var exactMatches []*sir.ImplRecord
	var nominalMatches []*sir.ImplRecord

	for _, rec := range prog.Impls {
		if rec == nil || rec.Target == nil || rec.ForType == nil {
			continue
		}
		if rec.IsTestFile && !allowTest {
			continue
		}
		if rec.Target.Module != targetMod || rec.Target.Name != targetName {
			continue
		}
		if rec.ForType.Module == forMod && rec.ForType.Name == forName {
			nominalMatches = append(nominalMatches, rec)
		}
		if actualType != nil {
			bindings := make(map[string]sir.Type)
			if matchRuntimeImplPattern(rec.ForType, actualType, bindings) {
				exactMatches = append(exactMatches, rec)
			}
		}
	}

	if len(exactMatches) == 1 {
		return exactMatches[0], nil
	}
	if len(exactMatches) > 1 {
		// Prefer a unique fully-concrete specialization over a blanket generic impl.
		var concrete []*sir.ImplRecord
		for _, rec := range exactMatches {
			if !typeContainsTypeParam(rec.ForType) {
				concrete = append(concrete, rec)
			}
		}
		if len(concrete) == 1 {
			return concrete[0], nil
		}
		return nil, f.trapAt(TrapRuntime, span,
			fmt.Sprintf("ambiguous `impl %s` dispatch for runtime type `%s`", declKey(targetMod, targetName), actualType.String()))
	}

	// Only fall back to nominal matching when the runtime value had erased type args
	// (e.g. a hand-constructed Go StructVal in EvalFunction) AND there is a unique match.
	actualNT, isNT := sir.Prune(actualType).(*sir.NamedType)
	if isNT && len(actualNT.Args) == 0 {
		if len(nominalMatches) == 1 {
			return nominalMatches[0], nil
		}
		if len(nominalMatches) > 1 {
			return nil, f.trapAt(TrapRuntime, span,
				fmt.Sprintf("ambiguous `impl %s` dispatch for `%s`: multiple specialized impls exist and runtime type arguments are missing",
					declKey(targetMod, targetName), declKey(forMod, forName)))
		}
	}

	return nil, nil
}

// -----------------------------------------------------------------------------
// Structured Concurrency (`task scope` / `spawn`)
// -----------------------------------------------------------------------------

func (f *evalFrame) evalTaskScopeExpr(e *cst.TaskScopeExpr) (Value, flowSignal, *TrapError) {
	parentCtx := f.ctx
	if parentCtx == nil {
		parentCtx = context.Background()
	}
	scopeCtx, cancel := context.WithCancel(parentCtx)
	scope := &taskScopeState{
		ctx:    scopeCtx,
		cancel: cancel,
	}

	prevCtx := f.ctx
	prevScope := f.taskScope
	f.ctx = scopeCtx
	f.taskScope = scope

	bodyVal, bodyFlow, bodyTrap := f.evalBlockExpr(e.Body)

	f.ctx = prevCtx
	f.taskScope = prevScope

	// On early return (`?` / `return`) or body Trap, immediately cancel all child tasks.
	if bodyTrap != nil || bodyFlow.isReturn {
		cancel()
	}

	// Join EVERY spawned task in deterministic spawn order before exiting `task scope`.
	var firstRealChildTrap *TrapError
	var firstCancelChildTrap *TrapError
	for _, t := range scope.snapshotTasks() {
		<-t.Done
		if t.Trap != nil {
			if t.Trap.Code == TrapCancelled {
				if firstCancelChildTrap == nil {
					firstCancelChildTrap = t.Trap
				}
			} else if firstRealChildTrap == nil {
				firstRealChildTrap = t.Trap
			}
		}
	}
	cancel()

	// Result priority: root-cause non-cancel trap > early return (whose own cancel()
	// caused sibling TrapCancelled) > parent cancellation trap > normal body value.
	if bodyTrap != nil {
		if bodyTrap.Code == TrapCancelled && firstRealChildTrap != nil {
			return nil, flowSignal{}, firstRealChildTrap
		}
		return nil, flowSignal{}, bodyTrap
	}
	if firstRealChildTrap != nil {
		return nil, flowSignal{}, firstRealChildTrap
	}
	if bodyFlow.isReturn {
		return nil, bodyFlow, nil
	}
	if firstCancelChildTrap != nil {
		return nil, flowSignal{}, firstCancelChildTrap
	}
	return bodyVal, flowSignal{}, nil
}

func (f *evalFrame) evalSpawnExpr(e *cst.SpawnExpr) (Value, flowSignal, *TrapError) {
	if f.taskScope == nil {
		return nil, flowSignal{}, f.trapAt(TrapRuntime, e.Span, "`spawn` used outside `task scope`")
	}

	// Snapshot immutable local bindings + self + current EffectEnv for child task.
	capturedSlots := f.scope.snapshotImmutable()
	childScope := &evalScope{slots: capturedSlots}
	var childSelf *EnvSlot
	if f.selfSlot != nil {
		childSelf = &EnvSlot{
			Name:    "self",
			Val:     cloneVal(f.selfSlot.Val),
			Mutable: false,
		}
	}
	var spawnRetType sir.Type
	if nt, ok := f.resolveRuntimeType(f.exprType(e)).(*sir.NamedType); ok && nt != nil && nt.Name == "Task" && len(nt.Args) == 1 {
		spawnRetType = nt.Args[0]
	}
	if f.depth+1 > f.exec.maxCallDepth {
		return nil, flowSignal{}, f.trapAt(TrapStackOverflow, e.Span, fmt.Sprintf("maximum call depth %d exceeded", f.exec.maxCallDepth))
	}
	childFrame := &evalFrame{
		exec:               f.exec,
		ctx:                f.taskScope.ctx,
		parent:             f,
		fnSig:              f.fnSig,
		mod:                f.mod,
		scope:              childScope,
		effEnv:             f.effEnv,
		rowEnv:             f.rowEnv,
		typeEnv:            f.typeEnv,
		expectedReturnType: spawnRetType,
		constStack:         f.constStack,
		selfSlot:           childSelf,
		actor:              f.actor,
		taskScope:          nil, // child goroutine must open its own nested task scope to spawn further tasks
		depth:              f.depth + 1,
	}

	t := &TaskVal{
		Done:   make(chan struct{}),
		Cancel: f.taskScope.cancel,
	}
	scope := f.taskScope
	scope.register(t)

	go func() {
		defer close(t.Done)
		val, _, trap := childFrame.evalBlockExpr(e.Body)
		if trap != nil {
			t.Trap = trap
			scope.cancel()
			return
		}
		if nt, ok := sir.Prune(f.exprType(e)).(*sir.NamedType); ok && nt != nil && nt.Name == "Task" && len(nt.Args) == 1 {
			val = childFrame.coerceValueForWidening(val, childFrame.exprType(e.Body), nt.Args[0])
		}
		t.Val = cloneVal(val)
	}()

	return t, flowSignal{}, nil
}

// -----------------------------------------------------------------------------
// Calls, Type Wrappers, Effect Operations, Actors, Closures
// -----------------------------------------------------------------------------

type mutArgOut struct {
	argIndex int
	place    *placeRef
}

func (f *evalFrame) evalCallArgs(args []*cst.CallArg) ([]Value, []mutArgOut, flowSignal, *TrapError) {
	vals := make([]Value, len(args))
	var mutOuts []mutArgOut
	// First pass: resolve `mut` place references and evaluate all non-`mut` arguments
	// left-to-right. Reading `mut` places is deferred until after all non-`mut`
	// argument expressions finish as defense-in-depth against nested mutations.
	for i, arg := range args {
		if arg == nil {
			continue
		}
		if arg.Mutable {
			ref, flow, trap := f.resolvePlace(arg.Value)
			if trap != nil || flow.isReturn {
				return nil, nil, flow, trap
			}
			mutOuts = append(mutOuts, mutArgOut{argIndex: i, place: ref})
		} else {
			v, flow, trap := f.evalExpr(arg.Value)
			if trap != nil || flow.isReturn {
				return nil, nil, flow, trap
			}
			vals[i] = v
		}
	}
	for _, mo := range mutOuts {
		v, readTrap := f.readPlace(mo.place)
		if readTrap != nil {
			return nil, nil, flowSignal{}, readTrap
		}
		vals[mo.argIndex] = v
	}
	return vals, mutOuts, flowSignal{}, nil
}

func (f *evalFrame) applyMutWriteBack(mutOuts []mutArgOut, finalArgs []Value) *TrapError {
	for _, mo := range mutOuts {
		if mo.argIndex < len(finalArgs) {
			if trap := f.writePlace(mo.place, finalArgs[mo.argIndex]); trap != nil {
				return trap
			}
		}
	}
	return nil
}

func (f *evalFrame) wrapModeBArgs(sig *sir.FnSig, callArgs []*cst.CallArg, args []Value, effEnv *EffectEnv, span cst.Span) ([]Value, *TrapError) {
	if sig == nil || len(args) == 0 {
		return args, nil
	}
	nonSelfIdx := 0
	out := make([]Value, len(args))
	copy(out, args)
	for _, p := range sig.Params {
		if p == nil || p.IsSelf {
			continue
		}
		if nonSelfIdx >= len(out) {
			break
		}
		if nt, ok := sir.Prune(p.Type).(*sir.NamedType); ok && nt != nil && nt.Kind == sir.SymEffect {
			if _, already := out[nonSelfIdx].(*HandlerVal); !already {
				var staticArgType sir.Type
				if nonSelfIdx < len(callArgs) && callArgs[nonSelfIdx] != nil {
					staticArgType = f.exprType(callArgs[nonSelfIdx].Value)
				}
				hv, trap := f.wrapHandlerValue(nt.Module, nt.Name, out[nonSelfIdx], staticArgType, effEnv, span)
				if trap != nil {
					return nil, trap
				}
				out[nonSelfIdx] = hv
			}
		}
		nonSelfIdx++
	}
	return out, nil
}

func mergeTypeBinding(out *[]TypeArgBinding, name string, typ sir.Type) {
	if name == "" || typ == nil {
		return
	}
	typ = sir.Prune(typ)
	if typ == nil || sir.IsErrorType(typ) {
		return
	}
	if _, isIV := typ.(*sir.InferVar); isIV {
		return
	}
	newConcrete := !typeHasUnresolvedParam(typ)
	for i := range *out {
		if (*out)[i].Name == name {
			if typeHasUnresolvedParam((*out)[i].Type) && newConcrete {
				(*out)[i].Type = typ
			}
			return
		}
	}
	*out = append(*out, TypeArgBinding{Name: name, Type: typ})
}

func bindFnSigTypeParams(sig *sir.FnSig, actualFn *sir.FnType, out *[]TypeArgBinding) {
	if sig == nil || actualFn == nil {
		return
	}
	nonSelfParams := nonSelfParamList(sig.Params)
	for i := 0; i < len(nonSelfParams) && i < len(actualFn.Params); i++ {
		if nonSelfParams[i] != nil {
			bindTypeParamsFromMatch(nonSelfParams[i].Type, actualFn.Params[i].Type, out)
		}
	}
	if sig.Return != nil && actualFn.Return != nil {
		bindTypeParamsFromMatch(sig.Return, actualFn.Return, out)
	}
}

func bindTypeParamsFromMatch(pattern, actual sir.Type, out *[]TypeArgBinding) {
	pattern = sir.Prune(pattern)
	actual = sir.Prune(actual)
	if pattern == nil || actual == nil || sir.IsErrorType(actual) {
		return
	}
	if _, isIV := actual.(*sir.InferVar); isIV {
		return
	}
	switch p := pattern.(type) {
	case *sir.TypeParamType:
		mergeTypeBinding(out, p.Name, actual)
	case *sir.NamedType:
		a, ok := actual.(*sir.NamedType)
		if !ok || a == nil || p.Module != a.Module || p.Name != a.Name || len(p.Args) != len(a.Args) {
			return
		}
		for i := range p.Args {
			bindTypeParamsFromMatch(p.Args[i], a.Args[i], out)
		}
	case *sir.FnType:
		a, ok := actual.(*sir.FnType)
		if !ok || a == nil || len(p.Params) != len(a.Params) {
			return
		}
		for i := range p.Params {
			bindTypeParamsFromMatch(p.Params[i].Type, a.Params[i].Type, out)
		}
		bindTypeParamsFromMatch(p.Return, a.Return, out)
	}
}

// findReachableOwnerEntry searches the symbolic RowEvidenceEntry DAG rooted at
// entries (never walking arbitrary dynamic parent frames) for an active entry
// matching (owner, rowName). Direct entries take priority over nested entries.
func findReachableOwnerEntry(entries []*RowEvidenceEntry, owner *evalFrame, rowName string) *RowEvidenceEntry {
	if owner == nil || len(entries) == 0 {
		return nil
	}
	for i := len(entries) - 1; i >= 0; i-- {
		e := entries[i]
		if e != nil && e.Owner == owner && e.Name == rowName {
			return e
		}
	}
	var visited []*RowEvidenceEntry
	var search func(e *RowEvidenceEntry) *RowEvidenceEntry
	search = func(e *RowEvidenceEntry) *RowEvidenceEntry {
		if e == nil || slices.Contains(visited, e) {
			return nil
		}
		visited = append(visited, e)
		for _, comp := range e.Components {
			if !comp.IsRowVar || comp.OwnerEntry == nil {
				continue
			}
			if comp.Owner == owner && comp.RowName == rowName {
				return comp.OwnerEntry
			}
			if found := search(comp.OwnerEntry); found != nil {
				return found
			}
		}
		return nil
	}
	for i := len(entries) - 1; i >= 0; i-- {
		if found := search(entries[i]); found != nil {
			return found
		}
	}
	return nil
}

// rowRootsFor returns the subset of entries corresponding to effect row
// variables explicitly mentioned in staticFn.Effects. When staticFn == nil
// (e.g. a host callback invoked without a CST callee type), all entries are
// returned as live roots.
func rowRootsFor(entries []*RowEvidenceEntry, staticFn *sir.FnType) []*RowEvidenceEntry {
	if len(entries) == 0 {
		return nil
	}
	if staticFn == nil {
		return entries
	}
	if staticFn.Effects == nil || len(staticFn.Effects.Atoms) == 0 {
		return nil
	}
	var roots []*RowEvidenceEntry
	for _, atom := range staticFn.Effects.Atoms {
		if atom.Kind != sir.AtomRowVar {
			continue
		}
		if entry := lookupRowEntry(entries, atom.Name); entry != nil && !slices.Contains(roots, entry) {
			roots = append(roots, entry)
		}
	}
	return roots
}

// resolveComponents resolves symbolic RowComponents against liveRoots and invEffEnv:
//   - OwnerRow components resolve recursively via rebindRowEntry, updating their
//     OwnerEntry pointer so nested symbolic lookups see the rebound entry.
//   - Named components resolve from invEffEnv and layer on top of OwnerRow envs.
func resolveComponents(
	comps []RowComponent,
	liveRoots []*RowEvidenceEntry,
	invEffEnv *EffectEnv,
	visiting []*RowEvidenceEntry,
) ([]RowComponent, *EffectEnv) {
	if len(comps) == 0 {
		return nil, nil
	}
	resolvedComps := make([]RowComponent, len(comps))
	var rowEnv *EffectEnv
	var concreteBindings []EffectBinding
	for i, comp := range comps {
		if comp.IsRowVar {
			sub := rebindRowEntry(comp.OwnerEntry, liveRoots, invEffEnv, visiting)
			if sub != nil {
				comp.OwnerEntry = sub
				rowEnv = mergeEffectEnvs(rowEnv, sub.ResolvedEnv)
			}
		} else {
			if hv, ok := invEffEnv.Lookup(comp.EffectMod, comp.EffectName); ok && hv != nil {
				concreteBindings = append(concreteBindings, EffectBinding{
					EffectMod:  comp.EffectMod,
					EffectName: comp.EffectName,
					Handler:    hv,
				})
			}
		}
		resolvedComps[i] = comp
	}
	if len(concreteBindings) > 0 {
		return resolvedComps, rowEnv.Extend(concreteBindings)
	}
	return resolvedComps, rowEnv
}

// rebindRowEntry resolves a symbolic RowEvidenceEntry against liveRoots and invEffEnv:
//  1. If (entry.Owner, entry.Name) is reachable in liveRoots' symbolic rowEnv DAG,
//     return that live entry untouched (preserving row parametricity).
//  2. Otherwise, resolve each symbolic component separately against liveRoots and
//     invEffEnv and return a fresh immutable entry.
func rebindRowEntry(
	entry *RowEvidenceEntry,
	liveRoots []*RowEvidenceEntry,
	invEffEnv *EffectEnv,
	visiting []*RowEvidenceEntry,
) *RowEvidenceEntry {
	if entry == nil {
		return nil
	}
	if len(liveRoots) > 0 {
		if live := findReachableOwnerEntry(liveRoots, entry.Owner, entry.Name); live != nil {
			return live
		}
	}
	if slices.Contains(visiting, entry) {
		return entry
	}
	nextVisiting := append(visiting, entry)
	newComps, resolvedEnv := resolveComponents(entry.Components, liveRoots, invEffEnv, nextVisiting)
	return &RowEvidenceEntry{
		Name:        entry.Name,
		Owner:       entry.Owner,
		Components:  newComps,
		ResolvedEnv: resolvedEnv,
	}
}

func rowIntroducesAtom(actual, expected *sir.EffectRow) bool {
	if expected == nil || len(expected.Atoms) == 0 {
		return false
	}
	for _, atom := range expected.Atoms {
		if atom.Kind != sir.AtomNamed && atom.Kind != sir.AtomRowVar {
			continue
		}
		if actual == nil || !actual.Contains(atom) {
			return true
		}
	}
	return false
}

func typeNeedsWideningCoercion(actual, expected sir.Type) bool {
	actual = sir.Prune(actual)
	expected = sir.Prune(expected)
	if actual == nil || expected == nil || actual == expected {
		return false
	}
	if sir.IsErrorType(actual) || sir.IsErrorType(expected) {
		return false
	}
	switch at := actual.(type) {
	case *sir.FnType:
		et, ok := expected.(*sir.FnType)
		if !ok || et == nil || len(at.Params) != len(et.Params) {
			return false
		}
		if rowIntroducesAtom(at.Effects, et.Effects) {
			return true
		}
		for i := range at.Params {
			if typeNeedsWideningCoercion(et.Params[i].Type, at.Params[i].Type) {
				return true
			}
		}
		return typeNeedsWideningCoercion(at.Return, et.Return)
	case *sir.NamedType:
		et, ok := expected.(*sir.NamedType)
		if !ok || et == nil || at.Module != et.Module || at.Name != et.Name || len(at.Args) != len(et.Args) {
			return false
		}
		for i := range at.Args {
			if typeNeedsWideningCoercion(at.Args[i], et.Args[i]) {
				return true
			}
		}
		return false
	default:
		return false
	}
}

func coerceValueForWideningWithRows(val Value, actual, expected sir.Type, rowEnv []*RowEvidenceEntry) Value {
	if val == nil || len(rowEnv) == 0 || !typeNeedsWideningCoercion(actual, expected) {
		return val
	}
	actual = sir.Prune(actual)
	expected = sir.Prune(expected)
	switch at := actual.(type) {
	case *sir.FnType:
		et, ok := expected.(*sir.FnType)
		if !ok || et == nil || len(at.Params) != len(et.Params) {
			return val
		}
		cv, ok := val.(*ClosureVal)
		if !ok || cv == nil {
			return val
		}
		cloned := *cv
		if rowIntroducesAtom(at.Effects, et.Effects) {
			steps := make([]wideningStep, 0, len(cv.WideningSteps)+1)
			steps = append(steps, cv.WideningSteps...)
			steps = append(steps, wideningStep{
				from:   at,
				rowEnv: rowEnv,
			})
			cloned.WideningSteps = steps
		}
		var newParamCoercions []paramCoercion
		if len(cv.ParamCoercions) > 0 {
			newParamCoercions = append(newParamCoercions, cv.ParamCoercions...)
		}
		for i := range at.Params {
			if typeNeedsWideningCoercion(et.Params[i].Type, at.Params[i].Type) {
				newParamCoercions = append(newParamCoercions, paramCoercion{
					paramIndex: i,
					rowEnv:     rowEnv,
					actual:     et.Params[i].Type,
					expected:   at.Params[i].Type,
				})
			}
		}
		cloned.ParamCoercions = newParamCoercions
		if typeNeedsWideningCoercion(at.Return, et.Return) {
			newRetCoercions := make([]returnCoercion, 0, len(cv.ReturnCoercions)+1)
			newRetCoercions = append(newRetCoercions, cv.ReturnCoercions...)
			newRetCoercions = append(newRetCoercions, returnCoercion{
				rowEnv:   rowEnv,
				actual:   at.Return,
				expected: et.Return,
			})
			cloned.ReturnCoercions = newRetCoercions
		}
		return &cloned

	case *sir.NamedType:
		et, ok := expected.(*sir.NamedType)
		if !ok || et == nil || len(at.Args) != len(et.Args) {
			return val
		}
		switch v := val.(type) {
		case *ListVal:
			if v == nil || len(at.Args) != 1 || len(v.Elems) == 0 {
				return val
			}
			elems := make([]Value, len(v.Elems))
			for i, el := range v.Elems {
				elems[i] = coerceValueForWideningWithRows(el, at.Args[0], et.Args[0], rowEnv)
			}
			return &ListVal{Elems: elems, TypeArgs: cloneTypeArgs(v.TypeArgs)}
		case *EnumVal:
			if v == nil || len(v.Payload) == 0 {
				return val
			}
			if at.Module == "" && at.Name == "Option" && len(at.Args) == 1 && v.Variant == "Some" && len(v.Payload) == 1 {
				return &EnumVal{
					Module:   v.Module,
					EnumName: v.EnumName,
					TypeArgs: cloneTypeArgs(v.TypeArgs),
					Variant:  v.Variant,
					Payload:  []Value{coerceValueForWideningWithRows(v.Payload[0], at.Args[0], et.Args[0], rowEnv)},
				}
			}
			if at.Module == "" && at.Name == "Result" && len(at.Args) == 2 && len(v.Payload) == 1 {
				argIdx := -1
				if v.Variant == "Ok" {
					argIdx = 0
				} else if v.Variant == "Err" {
					argIdx = 1
				}
				if argIdx >= 0 {
					return &EnumVal{
						Module:   v.Module,
						EnumName: v.EnumName,
						TypeArgs: cloneTypeArgs(v.TypeArgs),
						Variant:  v.Variant,
						Payload:  []Value{coerceValueForWideningWithRows(v.Payload[0], at.Args[argIdx], et.Args[argIdx], rowEnv)},
					}
				}
			}
			return val
		case *TaskVal:
			if v == nil || len(at.Args) != 1 {
				return val
			}
			return &TaskVal{
				Inner:       v,
				WideningRow: rowEnv,
				ActualType:  at.Args[0],
				ExpectType:  et.Args[0],
			}
		}
	}
	return val
}

func (f *evalFrame) coerceValueForWidening(val Value, actual, expected sir.Type) Value {
	return coerceValueForWideningWithRows(val, actual, expected, f.rowEnv)
}

func substituteDeclTypeParams(t sir.Type, params []*sir.TypeParamInfo, args []sir.Type) sir.Type {
	t = sir.Prune(t)
	if t == nil || len(params) == 0 || len(args) == 0 {
		return t
	}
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
		changed := false
		newArgs := make([]sir.Type, len(v.Args))
		for i, a := range v.Args {
			na := substituteDeclTypeParams(a, params, args)
			newArgs[i] = na
			if na != a {
				changed = true
			}
		}
		if !changed {
			return v
		}
		return &sir.NamedType{Module: v.Module, Name: v.Name, Kind: v.Kind, Args: newArgs}
	case *sir.FnType:
		changed := false
		newParams := make([]sir.FnParamType, len(v.Params))
		for i, p := range v.Params {
			np := substituteDeclTypeParams(p.Type, params, args)
			newParams[i] = sir.FnParamType{Name: p.Name, Type: np, Mutable: p.Mutable}
			if np != p.Type {
				changed = true
			}
		}
		newRet := substituteDeclTypeParams(v.Return, params, args)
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

func substituteCalleeBindingsInType(t sir.Type, typeBindings []TypeArgBinding, rowInsts []sir.RowInstantiation) sir.Type {
	t = sir.Prune(t)
	if t == nil || (len(typeBindings) == 0 && len(rowInsts) == 0) {
		return t
	}
	switch v := t.(type) {
	case *sir.TypeParamType:
		for i := len(typeBindings) - 1; i >= 0; i-- {
			if typeBindings[i].Name == v.Name && typeBindings[i].Type != nil {
				return typeBindings[i].Type
			}
		}
		return v
	case *sir.NamedType:
		if len(v.Args) == 0 {
			return v
		}
		changed := false
		newArgs := make([]sir.Type, len(v.Args))
		for i, a := range v.Args {
			na := substituteCalleeBindingsInType(a, typeBindings, rowInsts)
			newArgs[i] = na
			if na != a {
				changed = true
			}
		}
		if !changed {
			return v
		}
		return &sir.NamedType{Module: v.Module, Name: v.Name, Kind: v.Kind, Args: newArgs}
	case *sir.FnType:
		changed := false
		newParams := make([]sir.FnParamType, len(v.Params))
		for i, p := range v.Params {
			np := substituteCalleeBindingsInType(p.Type, typeBindings, rowInsts)
			newParams[i] = sir.FnParamType{Name: p.Name, Type: np, Mutable: p.Mutable}
			if np != p.Type {
				changed = true
			}
		}
		newRet := substituteCalleeBindingsInType(v.Return, typeBindings, rowInsts)
		if newRet != v.Return {
			changed = true
		}
		newEff := v.Effects
		if len(rowInsts) > 0 && v.Effects != nil && len(v.Effects.Atoms) > 0 {
			var atoms []sir.EffectAtom
			effChanged := false
			for _, atom := range v.Effects.Atoms {
				if atom.Kind == sir.AtomRowVar {
					matched := false
					for _, inst := range rowInsts {
						if inst.Param == atom.Name {
							matched = true
							effChanged = true
							if inst.Row != nil {
								atoms = append(atoms, inst.Row.Atoms...)
							}
							break
						}
					}
					if !matched {
						atoms = append(atoms, atom)
					}
				} else {
					atoms = append(atoms, atom)
				}
			}
			if effChanged {
				newEff = sir.NewEffectRow(atoms...)
				changed = true
			}
		}
		if !changed {
			return v
		}
		return &sir.FnType{Params: newParams, Return: newRet, Effects: newEff}
	default:
		return t
	}
}

func (f *evalFrame) coerceCallArgsForSig(
	sig *sir.FnSig,
	call *cst.CallExpr,
	argVals []Value,
	rowInsts []sir.RowInstantiation,
	typeBindings []TypeArgBinding,
) {
	if sig == nil || call == nil || len(f.rowEnv) == 0 || len(argVals) == 0 {
		return
	}
	nonSelf := nonSelfParamList(sig.Params)
	for i := 0; i < len(nonSelf) && i < len(call.Args) && i < len(argVals); i++ {
		if nonSelf[i] == nil || call.Args[i] == nil || call.Args[i].Mutable {
			continue
		}
		expected := substituteCalleeBindingsInType(nonSelf[i].Type, typeBindings, rowInsts)
		argVals[i] = f.coerceValueForWidening(argVals[i], f.exprType(call.Args[i].Value), expected)
	}
}

func (f *evalFrame) buildRowEntryFromRow(paramName string, row *sir.EffectRow) *RowEvidenceEntry {
	var comps []RowComponent
	if row != nil {
		for _, atom := range row.Atoms {
			switch atom.Kind {
			case sir.AtomNamed:
				comps = append(comps, RowComponent{
					IsRowVar:   false,
					EffectMod:  atom.Module,
					EffectName: atom.Name,
				})
			case sir.AtomRowVar:
				if ce := lookupRowEntry(f.rowEnv, atom.Name); ce != nil {
					comps = append(comps, RowComponent{
						IsRowVar:   true,
						Owner:      ce.Owner,
						RowName:    ce.Name,
						OwnerEntry: ce,
					})
				}
			}
		}
	}
	newComps, resolvedEnv := resolveComponents(comps, f.rowEnv, f.effEnv, nil)
	return &RowEvidenceEntry{
		Name:        paramName,
		Components:  newComps,
		ResolvedEnv: resolvedEnv,
	}
}

func (f *evalFrame) buildRowEntriesFromInsts(sig *sir.FnSig, insts []sir.RowInstantiation) []*RowEvidenceEntry {
	sigRowParams := collectSigRowVars(sig)
	if len(sigRowParams) == 0 {
		return nil
	}
	entries := make([]*RowEvidenceEntry, 0, len(sigRowParams))
	if len(insts) == len(sigRowParams) {
		for i, paramName := range sigRowParams {
			entries = append(entries, f.buildRowEntryFromRow(paramName, insts[i].Row))
		}
		return entries
	}
	for _, paramName := range sigRowParams {
		var matchedRow *sir.EffectRow
		for _, inst := range insts {
			if inst.Param == paramName {
				matchedRow = inst.Row
				break
			}
		}
		entries = append(entries, f.buildRowEntryFromRow(paramName, matchedRow))
	}
	return entries
}

func extractRowInstAtoms(rowName string, formal, actual sir.Type, atoms *[]sir.EffectAtom, matched *bool) {
	formal = sir.Prune(formal)
	actual = sir.Prune(actual)
	if formal == nil || actual == nil {
		return
	}
	switch ft := formal.(type) {
	case *sir.FnType:
		at, ok := actual.(*sir.FnType)
		if !ok || at == nil {
			return
		}
		if ft.Effects != nil && ft.Effects.Contains(sir.RowVarAtom(rowName)) {
			*matched = true
			if at.Effects != nil {
				for _, atom := range at.Effects.Atoms {
					if atom.Kind == sir.AtomNamed && ft.Effects.ContainsNamed(atom.Module, atom.Name) {
						continue
					}
					if atom.Kind == sir.AtomNamed || atom.Kind == sir.AtomRowVar {
						*atoms = append(*atoms, atom)
					}
				}
			}
		}
		for i := 0; i < len(ft.Params) && i < len(at.Params); i++ {
			extractRowInstAtoms(rowName, ft.Params[i].Type, at.Params[i].Type, atoms, matched)
		}
		extractRowInstAtoms(rowName, ft.Return, at.Return, atoms, matched)
	case *sir.NamedType:
		at, ok := actual.(*sir.NamedType)
		if !ok || at == nil {
			return
		}
		for i := 0; i < len(ft.Args) && i < len(at.Args); i++ {
			extractRowInstAtoms(rowName, ft.Args[i], at.Args[i], atoms, matched)
		}
	}
}

func extractRowInstsFromFnType(sig *sir.FnSig, actual *sir.FnType) ([]sir.RowInstantiation, bool) {
	if sig == nil || actual == nil {
		return nil, false
	}
	sigRowParams := collectSigRowVars(sig)
	if len(sigRowParams) == 0 {
		return nil, false
	}
	nonSelf := nonSelfParamList(sig.Params)
	var insts []sir.RowInstantiation
	anyMatched := false
	for _, rowName := range sigRowParams {
		var atoms []sir.EffectAtom
		matched := false
		for i := 0; i < len(nonSelf) && i < len(actual.Params); i++ {
			if nonSelf[i] != nil {
				extractRowInstAtoms(rowName, nonSelf[i].Type, actual.Params[i].Type, &atoms, &matched)
			}
		}
		if sig.Return != nil && actual.Return != nil {
			extractRowInstAtoms(rowName, sig.Return, actual.Return, &atoms, &matched)
		}
		if !matched && sig.Effects != nil && sig.Effects.Contains(sir.RowVarAtom(rowName)) && actual.Effects != nil {
			matched = true
			for _, atom := range actual.Effects.Atoms {
				if atom.Kind == sir.AtomNamed && sig.Effects.ContainsNamed(atom.Module, atom.Name) {
					continue
				}
				if atom.Kind == sir.AtomNamed || atom.Kind == sir.AtomRowVar {
					atoms = append(atoms, atom)
				}
			}
		}
		if matched {
			anyMatched = true
		}
		insts = append(insts, sir.RowInstantiation{
			Param: rowName,
			Row:   sir.NewEffectRow(atoms...),
		})
	}
	return insts, anyMatched
}

func (f *evalFrame) computeCallEnvs(
	sig *sir.FnSig,
	recvType sir.Type,
	implRec *sir.ImplRecord,
	call *cst.CallExpr,
	argVals []Value,
) ([]*RowEvidenceEntry, []TypeArgBinding) {
	if sig == nil {
		return nil, nil
	}

	var typeBindings []TypeArgBinding

	if recvType != nil {
		if implRec != nil && implRec.ForType != nil {
			bindTypeParamsFromMatch(implRec.ForType, recvType, &typeBindings)
		}
		if len(sig.Params) > 0 && sig.Params[0] != nil && sig.Params[0].IsSelf && sig.Params[0].Type != nil {
			bindTypeParamsFromMatch(sig.Params[0].Type, recvType, &typeBindings)
		}
		if sig.ReceiverType != "" && f.exec != nil && f.exec.rt != nil && f.exec.rt.prog != nil {
			if td := f.exec.rt.prog.LookupType(sig.Module, sig.ReceiverType); td != nil && len(td.TypeParams) > 0 {
				if nt, ok := sir.Prune(recvType).(*sir.NamedType); ok && nt != nil {
					argIdx := 0
					for _, tp := range td.TypeParams {
						if tp == nil || tp.IsEffectRow {
							continue
						}
						if argIdx < len(nt.Args) {
							bindTypeParamsFromMatch(&sir.TypeParamType{Name: tp.Name}, nt.Args[argIdx], &typeBindings)
						}
						argIdx++
					}
				}
			}
		}
	}

	nonSelfParams := nonSelfParamList(sig.Params)
	for i, p := range nonSelfParams {
		if p == nil {
			continue
		}
		var staticArgType sir.Type
		if call != nil && i < len(call.Args) && call.Args[i] != nil {
			staticArgType = f.exprType(call.Args[i].Value)
		}
		var actualArgType sir.Type
		if i < len(argVals) && argVals[i] != nil {
			actualArgType = f.runtimeTypeOfVal(argVals[i], staticArgType)
		} else if staticArgType != nil {
			actualArgType = f.resolveRuntimeType(staticArgType)
		}
		if actualArgType != nil {
			bindTypeParamsFromMatch(p.Type, actualArgType, &typeBindings)
		}
	}
	if sig.Return != nil && call != nil {
		if retActual := f.resolveRuntimeType(f.exprType(call)); retActual != nil {
			bindTypeParamsFromMatch(sig.Return, retActual, &typeBindings)
		}
	}

	var rowEntries []*RowEvidenceEntry
	sigRowParams := collectSigRowVars(sig)
	if len(sigRowParams) > 0 {
		var callInsts []sir.RowInstantiation
		if call != nil && f.exec != nil && f.exec.rt != nil && f.exec.rt.prog != nil {
			if res := f.exec.rt.prog.CallTargets[call]; res != nil && len(res.RowInstantiations) > 0 {
				callInsts = res.RowInstantiations
			}
		}
		if len(callInsts) > 0 {
			rowEntries = f.buildRowEntriesFromInsts(sig, callInsts)
		} else {
			for _, paramName := range sigRowParams {
				var atoms []sir.EffectAtom
				matched := false
				if call != nil {
					for i, p := range nonSelfParams {
						if p == nil || i >= len(call.Args) || call.Args[i] == nil {
							continue
						}
						actualType := f.exprType(call.Args[i].Value)
						extractRowInstAtoms(paramName, p.Type, actualType, &atoms, &matched)
					}
					if sig.Return != nil {
						extractRowInstAtoms(paramName, sig.Return, f.exprType(call), &atoms, &matched)
					}
				}
				if matched {
					rowEntries = append(rowEntries, f.buildRowEntryFromRow(paramName, sir.NewEffectRow(atoms...)))
				} else {
					ev := f.effEnv
					for _, re := range f.rowEnv {
						if re != nil {
							ev = mergeEffectEnvs(ev, re.ResolvedEnv)
						}
					}
					rowEntries = append(rowEntries, &RowEvidenceEntry{
						Name:        paramName,
						ResolvedEnv: ev,
					})
				}
			}
		}
	}

	return rowEntries, typeBindings
}

func (f *evalFrame) evalCallExpr(call *cst.CallExpr) (Value, flowSignal, *TrapError) {
	if trap := f.checkStep(call.Span); trap != nil {
		return nil, flowSignal{}, trap
	}

	res := f.exec.rt.prog.CallTargets[call]
	if res == nil {
		return nil, flowSignal{}, f.trapAt(TrapRuntime, call.Span, "unresolved call target in SIR")
	}

	switch res.Kind {
	case sir.CallBuiltin:
		if res.Name == "old" {
			if f.oldSnap == nil {
				return nil, flowSignal{}, f.trapAt(TrapRuntime, call.Span, "`old(...)` used without an entry snapshot")
			}
			if len(call.Args) != 1 || call.Args[0] == nil {
				return nil, flowSignal{}, f.trapAt(TrapRuntime, call.Span, "`old(...)` expects 1 argument")
			}
			oldScope := f.oldSnap.scope
			if f.ensuresBaseScope != nil {
				oldScope = reparentScopesAbove(f.scope, f.ensuresBaseScope, f.oldSnap.scope)
			}
			if f.depth+1 > f.exec.maxCallDepth {
				return nil, flowSignal{}, f.trapAt(TrapStackOverflow, call.Span, fmt.Sprintf("maximum call depth %d exceeded", f.exec.maxCallDepth))
			}
			oldFrame := &evalFrame{
				exec:              f.exec,
				ctx:               f.ctx,
				mod:               f.mod,
				scope:             oldScope,
				effEnv:            nil, // `old(...)` is strictly pure
				rowEnv:            f.rowEnv,
				typeEnv:           f.typeEnv,
				constStack:        f.constStack,
				selfSlot:          f.oldSnap.selfSlot,
				actor:             f.actor,
				actorWorkingState: f.oldSnap.actorState,
				depth:             f.depth + 1,
			}
			val, _, trap := oldFrame.evalExpr(call.Args[0].Value)
			if trap != nil {
				return nil, flowSignal{}, trap.WithLocation(f.filePath(), call.Span)
			}
			return cloneVal(val), flowSignal{}, nil
		}
		return nil, flowSignal{}, f.trapAt(TrapRuntime, call.Span, fmt.Sprintf("unknown builtin call `%s`", res.Name))

	case sir.CallVariant:
		argVals, _, flow, trap := f.evalCallArgs(call.Args)
		if trap != nil || flow.isReturn {
			return nil, flow, trap
		}
		var variantPayloadTypes []sir.Type
		if staticNT, ok := sir.Prune(f.exprType(call)).(*sir.NamedType); ok && staticNT != nil {
			if res.Module == "" && res.ReceiverType == "Option" && res.Name == "Some" && len(staticNT.Args) == 1 {
				variantPayloadTypes = []sir.Type{staticNT.Args[0]}
			} else if res.Module == "" && res.ReceiverType == "Result" && len(staticNT.Args) == 2 {
				if res.Name == "Ok" {
					variantPayloadTypes = []sir.Type{staticNT.Args[0]}
				} else if res.Name == "Err" {
					variantPayloadTypes = []sir.Type{staticNT.Args[1]}
				}
			} else if td := f.exec.rt.prog.LookupType(res.Module, res.ReceiverType); td != nil {
				for _, vr := range td.Variants {
					if vr != nil && vr.Name == res.Name {
						variantPayloadTypes = make([]sir.Type, len(vr.Payload))
						for i, pt := range vr.Payload {
							variantPayloadTypes[i] = substituteDeclTypeParams(pt, td.TypeParams, staticNT.Args)
						}
						break
					}
				}
			}
		}
		payload := make([]Value, len(argVals))
		for i, a := range argVals {
			if i < len(variantPayloadTypes) && i < len(call.Args) && call.Args[i] != nil {
				a = f.coerceValueForWidening(a, f.exprType(call.Args[i].Value), variantPayloadTypes[i])
			}
			payload[i] = cloneVal(a)
		}
		var typeArgs []sir.Type
		if nt, ok := f.resolveRuntimeType(f.exprType(call)).(*sir.NamedType); ok && nt != nil {
			typeArgs = cloneTypeArgs(nt.Args)
		}
		return &EnumVal{
			Module:   res.Module,
			EnumName: res.ReceiverType,
			TypeArgs: typeArgs,
			Variant:  res.Name,
			Payload:  payload,
		}, flowSignal{}, nil

	case sir.CallActorCtor:
		argVals, _, flow, trap := f.evalCallArgs(call.Args)
		if trap != nil || flow.isReturn {
			return nil, flow, trap
		}
		var typeArgs []sir.Type
		if nt, ok := f.resolveRuntimeType(f.exprType(call)).(*sir.NamedType); ok && nt != nil {
			typeArgs = cloneTypeArgs(nt.Args)
		}
		actorVal, ctorTrap := f.evalActorCtor(res.Module, res.Name, typeArgs, argVals, call.Span)
		return actorVal, flowSignal{}, ctorTrap

	case sir.CallFn:
		argVals, mutOuts, flow, trap := f.evalCallArgs(call.Args)
		if trap != nil || flow.isReturn {
			return nil, flow, trap
		}
		wrappedArgs, wrapTrap := f.wrapModeBArgs(res.Sig, call.Args, argVals, f.effEnv, call.Span)
		if wrapTrap != nil {
			return nil, flowSignal{}, wrapTrap
		}
		calleeRowEnv, calleeTypeEnv := f.computeCallEnvs(res.Sig, nil, nil, call, wrappedArgs)
		f.coerceCallArgsForSig(res.Sig, call, wrappedArgs, res.RowInstantiations, calleeTypeEnv)
		targetMod := f.exec.rt.prog.ModuleByPath[res.Module]
		ret, _, finalArgs, callTrap := f.callFnSig(targetMod, res.Sig, nil, wrappedArgs, f.effEnv, calleeRowEnv, calleeTypeEnv, call.Span)
		if callTrap != nil {
			return nil, flowSignal{}, callTrap
		}
		if wbTrap := f.applyMutWriteBack(mutOuts, finalArgs); wbTrap != nil {
			return nil, flowSignal{}, wbTrap
		}
		return ret, flowSignal{}, nil

	case sir.CallAssocFn:
		argVals, mutOuts, flow, trap := f.evalCallArgs(call.Args)
		if trap != nil || flow.isReturn {
			return nil, flow, trap
		}
		// Built-in Prelude & std.net.http.HttpServer.default associated functions.
		if res.Module == "" || (res.Module == "std.net.http" && res.ReceiverType == "HttpServer" && res.Name == "default") {
			v, bTrap := EvalPreludeAssocFn(res.ReceiverType, res.Name, argVals, call.Span)
			if bTrap != nil {
				return nil, flowSignal{}, bTrap.WithLocation(f.filePath(), call.Span)
			}
			if nt, ok := f.resolveRuntimeType(f.exprType(call)).(*sir.NamedType); ok && nt != nil && len(nt.Args) > 0 {
				switch cv := v.(type) {
				case *ListVal:
					cv.TypeArgs = cloneTypeArgs(nt.Args)
				case *MapVal:
					cv.TypeArgs = cloneTypeArgs(nt.Args)
				case *SetVal:
					cv.TypeArgs = cloneTypeArgs(nt.Args)
				}
			}
			return v, flowSignal{}, nil
		}
		td := f.exec.rt.prog.LookupType(res.Module, res.ReceiverType)
		if td != nil && td.Kind == sir.SymTypeWrapper && res.Name == "from" {
			if len(argVals) != 1 {
				return nil, flowSignal{}, f.trapAt(TrapRuntime, call.Span, fmt.Sprintf("`%s.from` expects 1 argument", td.Name))
			}
			var typeArgs []sir.Type
			if okT, _, isRes := sir.IsResultType(f.resolveRuntimeType(f.exprType(call))); isRes {
				if nt, ok := sir.Prune(okT).(*sir.NamedType); ok && nt != nil {
					typeArgs = cloneTypeArgs(nt.Args)
				}
			}
			v, wTrap := f.evalTypeWrapperFrom(td, typeArgs, argVals[0], call.Span)
			return v, flowSignal{}, wTrap
		}
		wrappedArgs, wrapTrap := f.wrapModeBArgs(res.Sig, call.Args, argVals, f.effEnv, call.Span)
		if wrapTrap != nil {
			return nil, flowSignal{}, wrapTrap
		}
		calleeRowEnv, calleeTypeEnv := f.computeCallEnvs(res.Sig, nil, nil, call, wrappedArgs)
		f.coerceCallArgsForSig(res.Sig, call, wrappedArgs, res.RowInstantiations, calleeTypeEnv)
		targetMod := f.exec.rt.prog.ModuleByPath[res.Module]
		ret, _, finalArgs, callTrap := f.callFnSig(targetMod, res.Sig, nil, wrappedArgs, f.effEnv, calleeRowEnv, calleeTypeEnv, call.Span)
		if callTrap != nil {
			return nil, flowSignal{}, callTrap
		}
		if wbTrap := f.applyMutWriteBack(mutOuts, finalArgs); wbTrap != nil {
			return nil, flowSignal{}, wbTrap
		}
		return ret, flowSignal{}, nil

	case sir.CallMethod:
		fe, ok := unwrapParens(call.Callee).(*cst.FieldExpr)
		if !ok || fe == nil {
			return nil, flowSignal{}, f.trapAt(TrapRuntime, call.Span, "method call missing field receiver")
		}
		var recvPlace *placeRef
		var recvVal Value
		var flow flowSignal
		var trap *TrapError
		if res.Sig != nil && res.Sig.SelfMutable {
			recvPlace, flow, trap = f.resolvePlace(fe.X)
			if trap != nil || flow.isReturn {
				return nil, flow, trap
			}
		} else {
			recvVal, flow, trap = f.evalExpr(fe.X)
			if trap != nil || flow.isReturn {
				return nil, flow, trap
			}
		}

		argVals, mutOuts, flow, trap := f.evalCallArgs(call.Args)
		if trap != nil || flow.isReturn {
			return nil, flow, trap
		}
		if recvPlace != nil {
			recvVal, trap = f.readPlace(recvPlace)
			if trap != nil {
				return nil, flowSignal{}, trap
			}
		}

		// Built-in Prelude value methods (`String`, `Bytes`, `List`, `Map`, `Set`).
		if res.Module == "" {
			if len(f.rowEnv) > 0 && len(argVals) > 0 {
				if recvNT, ok := sir.Prune(f.exprType(fe.X)).(*sir.NamedType); ok && recvNT != nil && recvNT.Module == "" {
					switch recvNT.Name {
					case "List":
						if len(recvNT.Args) == 1 {
							if res.Name == "push" && len(call.Args) >= 1 && call.Args[0] != nil {
								argVals[0] = f.coerceValueForWidening(argVals[0], f.exprType(call.Args[0].Value), recvNT.Args[0])
							} else if res.Name == "set" && len(call.Args) >= 2 && call.Args[1] != nil {
								argVals[1] = f.coerceValueForWidening(argVals[1], f.exprType(call.Args[1].Value), recvNT.Args[0])
							}
						}
					case "Map":
						if len(recvNT.Args) == 2 && res.Name == "insert" && len(call.Args) >= 2 && call.Args[1] != nil {
							argVals[1] = f.coerceValueForWidening(argVals[1], f.exprType(call.Args[1].Value), recvNT.Args[1])
						}
					}
				}
			}
			updatedRecv, ret, bTrap := EvalPreludeMethod(recvVal, res.Name, argVals, call.Span)
			if bTrap != nil {
				return nil, flowSignal{}, bTrap.WithLocation(f.filePath(), call.Span)
			}
			if recvPlace != nil {
				if wbTrap := f.writePlace(recvPlace, updatedRecv); wbTrap != nil {
					return nil, flowSignal{}, wbTrap
				}
			}
			return ret, flowSignal{}, nil
		}

		td := f.exec.rt.prog.LookupType(res.Module, res.ReceiverType)
		if td != nil && td.Kind == sir.SymTypeWrapper && res.Name == "value" {
			wv, ok := recvVal.(*WrappedVal)
			if !ok || wv == nil {
				return nil, flowSignal{}, f.trapAt(TrapRuntime, call.Span, fmt.Sprintf("expected wrapped value `%s`", td.Name))
			}
			return cloneVal(wv.Inner), flowSignal{}, nil
		}

		wrappedArgs, wrapTrap := f.wrapModeBArgs(res.Sig, call.Args, argVals, f.effEnv, call.Span)
		if wrapTrap != nil {
			return nil, flowSignal{}, wrapTrap
		}
		recvType := f.runtimeTypeOfVal(recvVal, f.exprType(fe.X))
		calleeRowEnv, calleeTypeEnv := f.computeCallEnvs(res.Sig, recvType, nil, call, wrappedArgs)
		f.coerceCallArgsForSig(res.Sig, call, wrappedArgs, res.RowInstantiations, calleeTypeEnv)

		targetMod := f.exec.rt.prog.ModuleByPath[res.Module]
		if td != nil && td.Kind == sir.SymActor {
			ah, ok := recvVal.(*ActorHandle)
			if !ok || ah == nil {
				return nil, flowSignal{}, f.trapAt(TrapRuntime, call.Span, fmt.Sprintf("expected actor handle `%s`", td.Name))
			}
			if res.Sig.IsExclusive {
				ret, finalArgs, exTrap := f.evalActorExclusive(ah, targetMod, res.Sig, wrappedArgs, calleeTypeEnv, call.Span)
				if exTrap != nil {
					return nil, flowSignal{}, exTrap
				}
				if wbTrap := f.applyMutWriteBack(mutOuts, finalArgs); wbTrap != nil {
					return nil, flowSignal{}, wbTrap
				}
				return ret, flowSignal{}, nil
			}
			ret, finalArgs, neTrap := f.evalActorNonExclusive(ah, targetMod, res.Sig, wrappedArgs, f.effEnv, calleeRowEnv, calleeTypeEnv, call.Span)
			if neTrap != nil {
				return nil, flowSignal{}, neTrap
			}
			if wbTrap := f.applyMutWriteBack(mutOuts, finalArgs); wbTrap != nil {
				return nil, flowSignal{}, wbTrap
			}
			return ret, flowSignal{}, nil
		}

		ret, finalSelf, finalArgs, callTrap := f.callFnSig(targetMod, res.Sig, recvVal, wrappedArgs, f.effEnv, calleeRowEnv, calleeTypeEnv, call.Span)
		if callTrap != nil {
			return nil, flowSignal{}, callTrap
		}
		if recvPlace != nil {
			if wbTrap := f.writePlace(recvPlace, finalSelf); wbTrap != nil {
				return nil, flowSignal{}, wbTrap
			}
		}
		if wbTrap := f.applyMutWriteBack(mutOuts, finalArgs); wbTrap != nil {
			return nil, flowSignal{}, wbTrap
		}
		return ret, flowSignal{}, nil

	case sir.CallInterfaceMethod:
		fe, ok := unwrapParens(call.Callee).(*cst.FieldExpr)
		if !ok || fe == nil {
			return nil, flowSignal{}, f.trapAt(TrapRuntime, call.Span, "interface method call missing receiver")
		}
		recvVal, flow, trap := f.evalExpr(fe.X)
		if trap != nil || flow.isReturn {
			return nil, flow, trap
		}
		argVals, mutOuts, flow, trap := f.evalCallArgs(call.Args)
		if trap != nil || flow.isReturn {
			return nil, flow, trap
		}
		rec, lookupTrap := f.lookupImplForValue(res.Module, res.ReceiverType, recvVal, f.exprType(fe.X), call.Span)
		if lookupTrap != nil {
			return nil, flowSignal{}, lookupTrap
		}
		if rec == nil {
			return nil, flowSignal{}, f.trapAt(TrapRuntime, call.Span,
				fmt.Sprintf("no `impl %s` found for value %s", declKey(res.Module, res.ReceiverType), recvVal.String()))
		}
		var methodSig *sir.FnSig
		for _, m := range rec.Methods {
			if m != nil && m.Name == res.Name {
				methodSig = m
				break
			}
		}
		if methodSig == nil {
			return nil, flowSignal{}, f.trapAt(TrapRuntime, call.Span,
				fmt.Sprintf("impl `%s` missing method %q", declKey(res.Module, res.ReceiverType), res.Name))
		}
		recvType := f.runtimeTypeOfVal(recvVal, f.exprType(fe.X))
		calleeRowEnv, calleeTypeEnv := f.computeCallEnvs(methodSig, recvType, rec, call, argVals)
		implMod := f.exec.rt.prog.ModuleByPath[rec.Module]
		// Interface methods are strictly pure (`effects {}`).
		ret, _, finalArgs, callTrap := f.callFnSig(implMod, methodSig, recvVal, argVals, nil, calleeRowEnv, calleeTypeEnv, call.Span)
		if callTrap != nil {
			return nil, flowSignal{}, callTrap
		}
		if wbTrap := f.applyMutWriteBack(mutOuts, finalArgs); wbTrap != nil {
			return nil, flowSignal{}, wbTrap
		}
		return ret, flowSignal{}, nil

	case sir.CallEffectOp:
		fe, ok := unwrapParens(call.Callee).(*cst.FieldExpr)
		if !ok || fe == nil {
			return nil, flowSignal{}, f.trapAt(TrapRuntime, call.Span, "effect operation call missing receiver")
		}
		var handler *HandlerVal
		if res.EffectAtom != nil && res.EffectAtom.Kind == sir.AtomNamed {
			hv, found := f.effEnv.Lookup(res.Module, res.ReceiverType)
			if !found || hv == nil {
				return nil, flowSignal{}, f.trapAt(TrapUnhandledEffect, call.Span,
					fmt.Sprintf("unhandled effect `%s.%s`", declKey(res.Module, res.ReceiverType), res.Name))
			}
			handler = hv
		} else {
			recvVal, flow, trap := f.evalExpr(fe.X)
			if trap != nil || flow.isReturn {
				return nil, flow, trap
			}
			hv, ok := recvVal.(*HandlerVal)
			if !ok || hv == nil {
				return nil, flowSignal{}, f.trapAt(TrapUnhandledEffect, call.Span,
					fmt.Sprintf("expected effect handler for `%s.%s`", declKey(res.Module, res.ReceiverType), res.Name))
			}
			handler = hv
		}

		argVals, mutOuts, flow, trap := f.evalCallArgs(call.Args)
		if trap != nil || flow.isReturn {
			return nil, flow, trap
		}
		f.coerceCallArgsForSig(res.Sig, call, argVals, res.RowInstantiations, nil)
		ret, finalArgs, opTrap := f.evalEffectOpCall(handler, res.Module, res.ReceiverType, res.Name, res.Sig, call, argVals, f.effEnv, call.Span)
		if opTrap != nil {
			return nil, flowSignal{}, opTrap
		}
		if wbTrap := f.applyMutWriteBack(mutOuts, finalArgs); wbTrap != nil {
			return nil, flowSignal{}, wbTrap
		}
		return ret, flowSignal{}, nil

	case sir.CallClosure:
		calleeVal, flow, trap := f.evalExpr(call.Callee)
		if trap != nil || flow.isReturn {
			return nil, flow, trap
		}
		argVals, mutOuts, flow, trap := f.evalCallArgs(call.Args)
		if trap != nil || flow.isReturn {
			return nil, flow, trap
		}
		cv, ok := calleeVal.(*ClosureVal)
		if !ok || cv == nil {
			return nil, flowSignal{}, f.trapAt(TrapRuntime, call.Span, "attempt to call non-function value")
		}
		var calleeFnType *sir.FnType
		if ft, isFn := f.exprType(call.Callee).(*sir.FnType); isFn {
			calleeFnType = ft
		}
		if calleeFnType != nil && len(f.rowEnv) > 0 {
			for i := 0; i < len(calleeFnType.Params) && i < len(call.Args) && i < len(argVals); i++ {
				if call.Args[i] == nil || call.Args[i].Mutable {
					continue
				}
				argVals[i] = f.coerceValueForWidening(argVals[i], f.exprType(call.Args[i].Value), calleeFnType.Params[i].Type)
			}
		}
		ret, finalArgs, callTrap := f.callClosure(cv, argVals, f.effEnv, calleeFnType, call.Span)
		if callTrap != nil {
			return nil, flowSignal{}, callTrap
		}
		if wbTrap := f.applyMutWriteBack(mutOuts, finalArgs); wbTrap != nil {
			return nil, flowSignal{}, wbTrap
		}
		return ret, flowSignal{}, nil

	default:
		return nil, flowSignal{}, f.trapAt(TrapRuntime, call.Span, fmt.Sprintf("unsupported call kind `%s`", res.Kind.String()))
	}
}

// -----------------------------------------------------------------------------
// Refined Type Wrapper (`Type.from(v)`)
// -----------------------------------------------------------------------------

func (f *evalFrame) evalTypeWrapperFrom(td *sir.TypeDeclInfo, typeArgs []sir.Type, innerVal Value, span cst.Span) (Value, *TrapError) {
	decl := f.exec.rt.typeDeclIndex[declKey(td.Module, td.Name)]
	if decl != nil && decl.Where != nil {
		if f.depth+1 > f.exec.maxCallDepth {
			return nil, f.trapAt(TrapStackOverflow, span, fmt.Sprintf("maximum call depth %d exceeded", f.exec.maxCallDepth))
		}
		targetMod := f.exec.rt.prog.ModuleByPath[td.Module]
		whereScope := &evalScope{}
		whereScope.define("value", innerVal, false)
		var whereTypeEnv []TypeArgBinding
		argIdx := 0
		for _, tp := range td.TypeParams {
			if tp == nil || tp.IsEffectRow {
				continue
			}
			if argIdx < len(typeArgs) {
				whereTypeEnv = append(whereTypeEnv, TypeArgBinding{Name: tp.Name, Type: typeArgs[argIdx]})
			}
			argIdx++
		}
		whereFrame := &evalFrame{
			exec:       f.exec,
			ctx:        f.ctx,
			mod:        targetMod,
			scope:      whereScope,
			effEnv:     nil, // `where` predicates are strictly pure (`effects {}`)
			typeEnv:    whereTypeEnv,
			constStack: f.constStack,
			depth:      f.depth + 1,
		}
		condVal, _, trap := whereFrame.evalExpr(decl.Where)
		if trap != nil {
			return nil, trap.WithLocation(targetMod.FilePath, decl.Where.NodeSpan())
		}
		bv, ok := condVal.(BoolVal)
		if !ok {
			return nil, f.trapAt(TrapRuntime, span, fmt.Sprintf("`%s` where-clause did not evaluate to Bool", td.Name))
		}
		if !bool(bv) {
			return NewErr(StringVal("refinement constraint failed for " + td.Name)), nil
		}
	}
	return NewOk(&WrappedVal{
		Module:   td.Module,
		TypeName: td.Name,
		TypeArgs: cloneTypeArgs(typeArgs),
		Inner:    cloneVal(innerVal),
	}), nil
}

// -----------------------------------------------------------------------------
// Effect Operation Invocation, Boundary Contract Verification & Derived Handles
// -----------------------------------------------------------------------------

func (f *evalFrame) evalEffectOpCall(
	handler *HandlerVal,
	effMod, effName, opName string,
	opSig *sir.FnSig,
	call *cst.CallExpr,
	args []Value,
	callerEffEnv *EffectEnv,
	callSpan cst.Span,
) (Value, []Value, *TrapError) {
	if f.depth+1 > f.exec.maxCallDepth {
		return nil, nil, f.trapAt(TrapStackOverflow, callSpan, fmt.Sprintf("maximum call depth %d exceeded", f.exec.maxCallDepth))
	}

	effModObj := f.exec.rt.prog.ModuleByPath[effMod]
	var opDecl *cst.FnDecl
	if opSig != nil {
		opDecl = opSig.Decl
	}

	// Build contract frame for the effect operation's `requires` / `ensures`.
	var contractFrame *evalFrame
	var contractArgSlots []*EnvSlot
	var contractArgParams []*sir.ParamInfo
	if opDecl != nil && len(opDecl.Contracts) > 0 {
		cScope := &evalScope{}
		argIdx := 0
		for _, p := range opSig.Params {
			if p == nil || p.IsSelf {
				continue
			}
			if argIdx < len(args) {
				slot := cScope.define(p.Name, args[argIdx], p.Mutable)
				contractArgSlots = append(contractArgSlots, slot)
				contractArgParams = append(contractArgParams, p)
				argIdx++
			}
		}
		contractFrame = &evalFrame{
			exec:       f.exec,
			ctx:        f.ctx,
			mod:        effModObj,
			scope:      cScope,
			effEnv:     nil,
			constStack: f.constStack,
			depth:      f.depth + 1,
		}
		if trap := contractFrame.checkRequires(opDecl.Contracts); trap != nil {
			return nil, nil, trap
		}
		contractFrame.captureEntrySnapshot(opDecl.Contracts)
	}

	opArgs := make([]Value, len(args))
	for i, a := range args {
		opArgs[i] = cloneVal(a)
	}

	var retVal Value
	finalArgs := opArgs
	var opTrap *TrapError

	if handler.HostOp != nil {
		// Special-case std.net.http.HttpServer so `<effects E>` callback invocations
		// receive the exact parametric evidence captured at `Http.listen(...)`.
		if effMod == "std.net.http" && effName == "Http" && f.exec.host != nil {
			if sv, ok := handler.Concrete.(*StructVal); ok && sv != nil && sv.Module == "std.net.http" && sv.Name == "HttpServer" {
				opRowEnv, _ := f.computeCallEnvs(opSig, nil, nil, call, opArgs)
				cbEffEnv := callerEffEnv
				if len(opRowEnv) > 0 {
					var merged *EffectEnv
					for _, re := range opRowEnv {
						if re != nil {
							merged = mergeEffectEnvs(merged, re.ResolvedEnv)
						}
					}
					cbEffEnv = merged
				}
				perCall := f.exec.host.HTTPServerHandler(func(cbCtx context.Context, cb Value, cbArgs []Value) (Value, *TrapError) {
					return f.exec.invokeCallbackValue(cbCtx, cb, cbArgs, cbEffEnv, callSpan)
				})
				retVal, opTrap = perCall.HostOp(f.ctx, opName, opArgs)
			} else {
				retVal, opTrap = handler.HostOp(f.ctx, opName, opArgs)
			}
		} else {
			retVal, opTrap = handler.HostOp(f.ctx, opName, opArgs)
		}
		if opTrap != nil {
			return nil, nil, opTrap.WithLocation(f.filePath(), callSpan)
		}
	} else {
		if handler.Impl == nil {
			return nil, nil, f.trapAt(TrapUnhandledEffect, callSpan,
				fmt.Sprintf("handler for `%s.%s` has no implementation", declKey(effMod, effName), opName))
		}
		var implMethod *sir.FnSig
		for _, m := range handler.Impl.Methods {
			if m != nil && m.Name == opName {
				implMethod = m
				break
			}
		}
		if implMethod == nil {
			return nil, nil, f.trapAt(TrapRuntime, callSpan,
				fmt.Sprintf("impl for `%s` missing operation %q", declKey(effMod, effName), opName))
		}
		implMod := handler.ImplMod
		if implMod == nil {
			implMod = f.exec.rt.prog.ModuleByPath[handler.Impl.Module]
		}

		recvType := f.runtimeTypeOfVal(handler.Concrete, nil)
		implRowEnv, implTypeEnv := f.computeCallEnvs(implMethod, recvType, handler.Impl, call, opArgs)

		// Execute impl method in handler.CapturedBg (lexical background capture!)
		// with parametric `<effects E>` row evidence passed explicitly in implRowEnv.
		if ah, isActor := handler.Concrete.(*ActorHandle); isActor && ah != nil && implMethod.IsExclusive {
			retVal, finalArgs, opTrap = f.evalActorExclusive(ah, implMod, implMethod, opArgs, implTypeEnv, callSpan)
		} else if ah, isActor := handler.Concrete.(*ActorHandle); isActor && ah != nil {
			retVal, finalArgs, opTrap = f.evalActorNonExclusive(ah, implMod, implMethod, opArgs, handler.CapturedBg, implRowEnv, implTypeEnv, callSpan)
		} else {
			retVal, _, finalArgs, opTrap = f.callFnSig(implMod, implMethod, handler.Concrete, opArgs, handler.CapturedBg, implRowEnv, implTypeEnv, callSpan)
		}
		if opTrap != nil {
			return nil, nil, opTrap
		}
	}

	// Verify effect boundary `ensures` contracts (§1.4 & §4.1 — always enabled!).
	// Update `mut` parameter slots in contractFrame with post-call `finalArgs`
	// while `old(...)` continues to read the entry snapshot captured before the call.
	if contractFrame != nil {
		for i, sl := range contractArgSlots {
			if i < len(contractArgParams) && contractArgParams[i].Mutable && i < len(finalArgs) {
				sl.Val = cloneVal(finalArgs[i])
			}
		}
		if trap := contractFrame.checkEnsures(opDecl.Contracts, retVal); trap != nil {
			return nil, nil, trap
		}
	}

	// Wrap self-returning derived effect handles (`E`, `Result<E, Err>`, `Option<E>`).
	if opSig != nil {
		wrapped, wrapTrap := f.wrapSelfReturningEffectValue(opSig.Return, effMod, effName, retVal, handler.CapturedBg, handler.ImplMod, callSpan)
		if wrapTrap != nil {
			return nil, nil, wrapTrap
		}
		retVal = wrapped
	}

	return retVal, finalArgs, nil
}

func (f *evalFrame) wrapSelfReturningEffectValue(
	retType sir.Type,
	effMod, effName string,
	val Value,
	capturedBg *EffectEnv,
	implMod *sir.Module,
	span cst.Span,
) (Value, *TrapError) {
	rt := sir.Prune(retType)
	if rt == nil {
		return val, nil
	}

	wrapConcrete := func(inner Value) (Value, *TrapError) {
		if hv, ok := inner.(*HandlerVal); ok && hv != nil {
			return hv, nil
		}
		lookupFrame := f
		if implMod != nil {
			lookupFrame = &evalFrame{exec: f.exec, ctx: f.ctx, mod: implMod}
		}
		return lookupFrame.wrapHandlerValue(effMod, effName, inner, nil, capturedBg, span)
	}

	if nt, ok := rt.(*sir.NamedType); ok && nt.Kind == sir.SymEffect && nt.Module == effMod && nt.Name == effName {
		return wrapConcrete(val)
	}
	if okT, _, isRes := sir.IsResultType(rt); isRes {
		if nt, ok := sir.Prune(okT).(*sir.NamedType); ok && nt.Kind == sir.SymEffect && nt.Module == effMod && nt.Name == effName {
			if ev, ok := val.(*EnumVal); ok && ev != nil && ev.Variant == "Ok" && len(ev.Payload) == 1 {
				wrapped, trap := wrapConcrete(ev.Payload[0])
				if trap != nil {
					return nil, trap
				}
				return NewOk(wrapped), nil
			}
		}
	}
	if innerT, isOpt := sir.IsOptionType(rt); isOpt {
		if nt, ok := sir.Prune(innerT).(*sir.NamedType); ok && nt.Kind == sir.SymEffect && nt.Module == effMod && nt.Name == effName {
			if ev, ok := val.(*EnumVal); ok && ev != nil && ev.Variant == "Some" && len(ev.Payload) == 1 {
				wrapped, trap := wrapConcrete(ev.Payload[0])
				if trap != nil {
					return nil, trap
				}
				return NewSome(wrapped), nil
			}
		}
	}
	return val, nil
}

func (s *execState) invokeCallbackValue(ctx context.Context, cb Value, args []Value, effEnv *EffectEnv, span cst.Span) (Value, *TrapError) {
	cv, ok := cb.(*ClosureVal)
	if !ok || cv == nil {
		return nil, NewTrap(TrapRuntime, span, "callback is not a closure or function")
	}
	frame := &evalFrame{
		exec:   s,
		ctx:    ctx,
		mod:    cv.Module,
		scope:  &evalScope{},
		effEnv: effEnv,
	}
	ret, _, trap := frame.callClosure(cv, args, effEnv, nil, span)
	return ret, trap
}

// -----------------------------------------------------------------------------
// Leaf-Only `@exclusive` Actors (Atomic CoW Commit — Zero Poison!)
// -----------------------------------------------------------------------------

func (f *evalFrame) evalActorCtor(modPath, actorName string, typeArgs []sir.Type, args []Value, callSpan cst.Span) (Value, *TrapError) {
	if f.depth+1 > f.exec.maxCallDepth {
		return nil, f.trapAt(TrapStackOverflow, callSpan, fmt.Sprintf("maximum call depth %d exceeded", f.exec.maxCallDepth))
	}
	mod := f.exec.rt.prog.ModuleByPath[modPath]
	td := f.exec.rt.prog.LookupType(modPath, actorName)
	decl := f.exec.rt.actorDeclIndex[declKey(modPath, actorName)]
	if mod == nil || td == nil || decl == nil {
		return nil, f.trapAt(TrapRuntime, callSpan, fmt.Sprintf("unknown actor `%s`", declKey(modPath, actorName)))
	}
	if len(args) != len(td.CtorParams) {
		return nil, f.trapAt(TrapRuntime, callSpan,
			fmt.Sprintf("actor `%s` expects %d argument(s), got %d", actorName, len(td.CtorParams), len(args)))
	}

	ctorFields := make([]NamedField, len(td.CtorParams))
	ctorScope := &evalScope{}
	for i, p := range td.CtorParams {
		val := cloneVal(args[i])
		ctorFields[i] = NamedField{Name: p.Name, Val: val}
		ctorScope.define(p.Name, val, false)
	}

	var actorTypeEnv []TypeArgBinding
	argIdx := 0
	for _, tp := range td.TypeParams {
		if tp == nil || tp.IsEffectRow {
			continue
		}
		if argIdx < len(typeArgs) {
			actorTypeEnv = append(actorTypeEnv, TypeArgBinding{Name: tp.Name, Type: typeArgs[argIdx]})
		}
		argIdx++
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

	// Check actor constructor `requires` clauses (pure).
	initFrame := &evalFrame{
		exec:       f.exec,
		ctx:        f.ctx,
		mod:        mod,
		scope:      ctorScope,
		effEnv:     nil,
		typeEnv:    actorTypeEnv,
		constStack: f.constStack,
		selfSlot:   &EnvSlot{Name: "self", Val: ah, Mutable: false},
		actor:      ah,
		depth:      f.depth + 1,
	}
	if trap := initFrame.checkRequires(decl.Requires); trap != nil {
		return nil, trap
	}

	// Evaluate each `state` initializer in declaration order (pure; sees ctorParams and earlier states).
	states := make([]NamedField, 0, len(decl.States))
	for _, st := range decl.States {
		if st == nil {
			continue
		}
		initFrame.actorWorkingState = states
		val, flow, trap := initFrame.evalExpr(st.Init)
		if trap != nil {
			return nil, trap.WithLocation(mod.FilePath, st.Span)
		}
		if flow.isReturn {
			return nil, initFrame.trapAt(TrapRuntime, st.Span, "unexpected return in actor state initializer")
		}
		states = append(states, NamedField{Name: st.Name, Val: cloneVal(val)})
	}
	initFrame.actorWorkingState = states

	// Check all actor `invariant` clauses against initial state.
	if trap := initFrame.checkActorInvariants(decl.Invariants); trap != nil {
		return nil, trap
	}

	ah.State = states
	return ah, nil
}

func (f *evalFrame) evalActorExclusive(
	ah *ActorHandle,
	methodMod *sir.Module,
	sig *sir.FnSig,
	args []Value,
	typeEnv []TypeArgBinding,
	callSpan cst.Span,
) (Value, []Value, *TrapError) {
	ret, finalArgs, _, trap := f.evalActorExclusiveWithUncommitted(ah, methodMod, sig, args, typeEnv, callSpan)
	return ret, finalArgs, trap
}

func (f *evalFrame) evalActorExclusiveWithUncommitted(
	ah *ActorHandle,
	methodMod *sir.Module,
	sig *sir.FnSig,
	args []Value,
	typeEnv []TypeArgBinding,
	callSpan cst.Span,
) (Value, []Value, []NamedField, *TrapError) {
	if f.depth+1 > f.exec.maxCallDepth {
		return nil, nil, nil, f.trapAt(TrapStackOverflow, callSpan, fmt.Sprintf("maximum call depth %d exceeded", f.exec.maxCallDepth))
	}
	if sig == nil || sig.Decl == nil {
		return nil, nil, nil, f.trapAt(TrapRuntime, callSpan, "missing `@exclusive` method declaration")
	}

	// 1. Lock mutex for exclusive leaf-only pure transition.
	ah.Mu.Lock()
	defer ah.Mu.Unlock()

	// 2. Build frame with immutable ctorParams + cloned method args.
	ctorScope := &evalScope{}
	for _, cp := range ah.CtorParams {
		ctorScope.define(cp.Name, cp.Val, false)
	}
	paramScope := &evalScope{parent: ctorScope}
	nonSelfParams := nonSelfParamList(sig.Params)
	if len(args) != len(nonSelfParams) {
		return nil, nil, nil, f.trapAt(TrapRuntime, callSpan,
			fmt.Sprintf("method `%s.%s` expects %d argument(s), got %d", ah.Name, sig.Name, len(nonSelfParams), len(args)))
	}
	argSlots := make([]*EnvSlot, len(nonSelfParams))
	for i, p := range nonSelfParams {
		argSlots[i] = paramScope.define(p.Name, args[i], p.Mutable)
	}

	frame := &evalFrame{
		exec:               f.exec,
		ctx:                f.ctx,
		mod:                methodMod,
		scope:              paramScope,
		effEnv:             nil, // `@exclusive` is strictly pure (`effects {}`)
		typeEnv:            typeEnv,
		expectedReturnType: sig.Return,
		staticReturnType:   sig.Return,
		constStack:         f.constStack,
		selfSlot:           &EnvSlot{Name: "self", Val: ah, Mutable: false},
		actor:              ah,
		depth:              f.depth + 1,
	}

	// 3. Check method `requires` (cannot reference mutable state; sees ctorParams & args).
	if trap := frame.checkRequires(sig.Decl.Contracts); trap != nil {
		return nil, nil, nil, trap
	}

	// 4. Snapshot transaction working copy of actor state (MVS CoW — Zero Poison!).
	workingState := ah.CloneState()
	frame.actorWorkingState = workingState

	// 5. Capture entry snapshot for lazy `old(...)` evaluation inside `ensures`.
	frame.captureEntrySnapshot(sig.Decl.Contracts)

	// 6. Execute pure body against workingState.
	bodyVal, flow, trap := frame.evalBlockExpr(sig.Decl.Body)
	if trap != nil {
		// Discard workingState; ah.State remains untouched (Zero Poison!).
		return nil, nil, cloneNamedFields(workingState), trap
	}
	retVal := bodyVal
	if flow.isReturn {
		retVal = flow.retVal
	}
	if isDeclaredUnitReturn(sig) {
		retVal = UnitValue
	}

	// 7. Verify ALL actor `invariant` clauses against workingState (evaluated in actor's defining module!).
	if ah.Decl != nil && len(ah.Decl.Invariants) > 0 {
		invScope := &evalScope{}
		for _, cp := range ah.CtorParams {
			invScope.define(cp.Name, cp.Val, false)
		}
		invFrame := &evalFrame{
			exec:              f.exec,
			ctx:               f.ctx,
			mod:               ah.Mod,
			scope:             invScope,
			effEnv:            nil,
			typeEnv:           typeEnv,
			constStack:        f.constStack,
			selfSlot:          &EnvSlot{Name: "self", Val: ah, Mutable: false},
			actor:             ah,
			actorWorkingState: workingState,
			depth:             f.depth + 1,
		}
		if invTrap := invFrame.checkActorInvariants(ah.Decl.Invariants); invTrap != nil {
			// Discard workingState; ah.State remains untouched!
			return nil, nil, cloneNamedFields(workingState), invTrap
		}
	}

	// 8. Verify method `ensures` clauses against workingState with `result` and lazy `old(...)`.
	if ensTrap := frame.checkEnsures(sig.Decl.Contracts, retVal); ensTrap != nil {
		// Discard workingState; ah.State remains untouched!
		return nil, nil, cloneNamedFields(workingState), ensTrap
	}

	// 9. Atomic Commit!
	ah.State = workingState

	finalArgs := make([]Value, len(argSlots))
	for i, sl := range argSlots {
		finalArgs[i] = cloneVal(sl.Val)
	}
	return cloneVal(retVal), finalArgs, nil, nil
}

func (f *evalFrame) evalActorNonExclusive(
	ah *ActorHandle,
	methodMod *sir.Module,
	sig *sir.FnSig,
	args []Value,
	effEnv *EffectEnv,
	rowEnv []*RowEvidenceEntry,
	typeEnv []TypeArgBinding,
	callSpan cst.Span,
) (Value, []Value, *TrapError) {
	if f.depth+1 > f.exec.maxCallDepth {
		return nil, nil, f.trapAt(TrapStackOverflow, callSpan, fmt.Sprintf("maximum call depth %d exceeded", f.exec.maxCallDepth))
	}
	if sig == nil || sig.Decl == nil {
		return nil, nil, f.trapAt(TrapRuntime, callSpan, "missing actor method declaration")
	}

	// Non-`@exclusive` methods do NOT lock ah.Mu and have NO actorWorkingState!
	ctorScope := &evalScope{}
	for _, cp := range ah.CtorParams {
		ctorScope.define(cp.Name, cp.Val, false)
	}
	paramScope := &evalScope{parent: ctorScope}
	nonSelfParams := nonSelfParamList(sig.Params)
	if len(args) != len(nonSelfParams) {
		return nil, nil, f.trapAt(TrapRuntime, callSpan,
			fmt.Sprintf("method `%s.%s` expects %d argument(s), got %d", ah.Name, sig.Name, len(nonSelfParams), len(args)))
	}
	argSlots := make([]*EnvSlot, len(nonSelfParams))
	for i, p := range nonSelfParams {
		argSlots[i] = paramScope.define(p.Name, args[i], p.Mutable)
	}

	frame := &evalFrame{
		exec:               f.exec,
		ctx:                f.ctx,
		parent:             f,
		fnSig:              sig,
		mod:                methodMod,
		scope:              paramScope,
		effEnv:             effEnv,
		typeEnv:            typeEnv,
		expectedReturnType: sig.Return,
		staticReturnType:   sig.Return,
		constStack:         f.constStack,
		selfSlot:           &EnvSlot{Name: "self", Val: ah, Mutable: false},
		actor:              ah,
		depth:              f.depth + 1,
	}
	if len(rowEnv) > 0 {
		owned := make([]*RowEvidenceEntry, len(rowEnv))
		for i, re := range rowEnv {
			if re == nil {
				continue
			}
			owned[i] = &RowEvidenceEntry{
				Name:        re.Name,
				Owner:       frame,
				Components:  re.Components,
				ResolvedEnv: re.ResolvedEnv,
			}
		}
		frame.rowEnv = owned
	}

	if trap := frame.checkRequires(sig.Decl.Contracts); trap != nil {
		return nil, nil, trap
	}
	frame.captureEntrySnapshot(sig.Decl.Contracts)

	bodyVal, flow, trap := frame.evalBlockExpr(sig.Decl.Body)
	if trap != nil {
		return nil, nil, trap
	}
	retVal := bodyVal
	if flow.isReturn {
		retVal = flow.retVal
	} else {
		retVal = frame.coerceValueForWidening(bodyVal, frame.exprType(sig.Decl.Body), sig.Return)
	}
	if isDeclaredUnitReturn(sig) {
		retVal = UnitValue
	}

	if ensTrap := frame.checkEnsures(sig.Decl.Contracts, retVal); ensTrap != nil {
		return nil, nil, ensTrap
	}

	finalArgs := make([]Value, len(argSlots))
	for i, sl := range argSlots {
		finalArgs[i] = cloneVal(sl.Val)
	}
	return cloneVal(retVal), finalArgs, nil
}

// -----------------------------------------------------------------------------
// Regular Function, Value Method & Closure Invocation
// -----------------------------------------------------------------------------

func nonSelfParamList(params []*sir.ParamInfo) []*sir.ParamInfo {
	var out []*sir.ParamInfo
	for _, p := range params {
		if p != nil && !p.IsSelf {
			out = append(out, p)
		}
	}
	return out
}

func isDeclaredUnitReturn(sig *sir.FnSig) bool {
	if sig == nil || sig.Return == nil {
		return true
	}
	pt, ok := sir.Prune(sig.Return).(*sir.PrimType)
	return ok && pt.Kind == sir.PrimUnit
}

func (f *evalFrame) callFnSig(
	targetMod *sir.Module,
	sig *sir.FnSig,
	selfVal Value,
	args []Value,
	effEnv *EffectEnv,
	rowEnv []*RowEvidenceEntry,
	typeEnv []TypeArgBinding,
	callSpan cst.Span,
) (ret Value, finalSelf Value, finalArgs []Value, trap *TrapError) {
	if f.depth+1 > f.exec.maxCallDepth {
		return nil, nil, nil, f.trapAt(TrapStackOverflow, callSpan, fmt.Sprintf("maximum call depth %d exceeded", f.exec.maxCallDepth))
	}
	if sig == nil || sig.Decl == nil || sig.Decl.Body == nil {
		name := "<unknown>"
		if sig != nil {
			name = sig.Name
		}
		return nil, nil, nil, f.trapAt(TrapRuntime, callSpan, fmt.Sprintf("function `%s` has no body to execute", name))
	}

	nonSelfParams := nonSelfParamList(sig.Params)
	if len(args) != len(nonSelfParams) {
		return nil, nil, nil, f.trapAt(TrapRuntime, callSpan,
			fmt.Sprintf("function `%s` expects %d argument(s), got %d", sig.Name, len(nonSelfParams), len(args)))
	}

	paramScope := &evalScope{}
	argSlots := make([]*EnvSlot, len(nonSelfParams))
	for i, p := range nonSelfParams {
		argSlots[i] = paramScope.define(p.Name, args[i], p.Mutable)
	}

	var selfSlot *EnvSlot
	if sig.HasSelf {
		selfSlot = &EnvSlot{
			Name:    "self",
			Val:     cloneVal(selfVal),
			Mutable: sig.SelfMutable,
		}
	}

	frame := &evalFrame{
		exec:               f.exec,
		ctx:                f.ctx,
		parent:             f,
		fnSig:              sig,
		mod:                targetMod,
		scope:              paramScope,
		effEnv:             effEnv,
		typeEnv:            typeEnv,
		expectedReturnType: sig.Return,
		staticReturnType:   sig.Return,
		constStack:         f.constStack,
		selfSlot:           selfSlot,
		depth:              f.depth + 1,
	}
	if len(rowEnv) > 0 {
		owned := make([]*RowEvidenceEntry, len(rowEnv))
		for i, re := range rowEnv {
			if re == nil {
				continue
			}
			owned[i] = &RowEvidenceEntry{
				Name:        re.Name,
				Owner:       frame,
				Components:  re.Components,
				ResolvedEnv: re.ResolvedEnv,
			}
		}
		frame.rowEnv = owned
	}

	if reqTrap := frame.checkRequires(sig.Decl.Contracts); reqTrap != nil {
		return nil, nil, nil, reqTrap
	}
	frame.captureEntrySnapshot(sig.Decl.Contracts)

	bodyVal, flow, bodyTrap := frame.evalBlockExpr(sig.Decl.Body)
	if bodyTrap != nil {
		return nil, nil, nil, bodyTrap
	}
	retVal := bodyVal
	if flow.isReturn {
		retVal = flow.retVal
	} else {
		retVal = frame.coerceValueForWidening(bodyVal, frame.exprType(sig.Decl.Body), sig.Return)
	}
	if isDeclaredUnitReturn(sig) {
		retVal = UnitValue
	}

	if ensTrap := frame.checkEnsures(sig.Decl.Contracts, retVal); ensTrap != nil {
		return nil, nil, nil, ensTrap
	}

	outArgs := make([]Value, len(argSlots))
	for i, sl := range argSlots {
		outArgs[i] = cloneVal(sl.Val)
	}
	var outSelf Value
	if selfSlot != nil {
		outSelf = cloneVal(selfSlot.Val)
	}
	return cloneVal(retVal), outSelf, outArgs, nil
}

func (f *evalFrame) buildClosureEffEnv(cv *ClosureVal, invocationEffEnv *EffectEnv, calleeStaticFnType *sir.FnType) *EffectEnv {
	if calleeStaticFnType == nil || calleeStaticFnType.Effects == nil {
		// Direct host callback (e.g. HTTPServerHandler) where no CST callee expression
		// exists: invocationEffEnv already holds the resolved parametric evidence.
		return invocationEffEnv
	}
	var env *EffectEnv
	// 1. Pull parametric evidence for every row variable in calleeStaticFnType.Effects.
	for _, atom := range calleeStaticFnType.Effects.Atoms {
		if atom.Kind != sir.AtomRowVar {
			continue
		}
		var rvEnv *EffectEnv
		if entry := lookupRowEntry(f.rowEnv, atom.Name); entry != nil {
			rvEnv = entry.ResolvedEnv
		} else if cv != nil {
			rvEnv = lookupRowEnv(cv.RowEnv, atom.Name)
		}
		if rvEnv != nil {
			env = mergeEffectEnvs(env, rvEnv)
		}
	}
	// 2. Layer concrete named effects from invocationEffEnv ON TOP (spec §4.3).
	var concreteBindings []EffectBinding
	for _, atom := range calleeStaticFnType.Effects.Atoms {
		if atom.Kind != sir.AtomNamed {
			continue
		}
		if hv, ok := invocationEffEnv.Lookup(atom.Module, atom.Name); ok && hv != nil {
			concreteBindings = append(concreteBindings, EffectBinding{
				EffectMod:  atom.Module,
				EffectName: atom.Name,
				Handler:    hv,
			})
		}
	}
	if len(concreteBindings) > 0 {
		env = env.Extend(concreteBindings)
	}
	return env
}

func (f *evalFrame) callClosure(
	cv *ClosureVal,
	args []Value,
	invocationEffEnv *EffectEnv,
	calleeStaticFnType *sir.FnType,
	callSpan cst.Span,
) (Value, []Value, *TrapError) {
	if len(cv.ParamCoercions) > 0 && len(args) > 0 {
		coerced := make([]Value, len(args))
		copy(coerced, args)
		for i := len(cv.ParamCoercions) - 1; i >= 0; i-- {
			pc := cv.ParamCoercions[i]
			if pc.paramIndex >= 0 && pc.paramIndex < len(coerced) {
				coerced[pc.paramIndex] = coerceValueForWideningWithRows(coerced[pc.paramIndex], pc.actual, pc.expected, pc.rowEnv)
			}
		}
		args = coerced
	}
	effEnv := f.buildClosureEffEnv(cv, invocationEffEnv, calleeStaticFnType)
	liveRoots := rowRootsFor(f.rowEnv, calleeStaticFnType)
	for i := len(cv.WideningSteps) - 1; i >= 0; i-- {
		ws := cv.WideningSteps[i]
		var roots []*RowEvidenceEntry
		for _, e := range rowRootsFor(ws.rowEnv, ws.from) {
			roots = append(roots, rebindRowEntry(e, liveRoots, effEnv, nil))
		}
		tmp := *f
		tmp.rowEnv = roots
		effEnv = tmp.buildClosureEffEnv(cv, effEnv, ws.from)
		liveRoots = roots
	}

	if cv.FnRef != nil {
		wrappedArgs, wrapTrap := f.wrapModeBArgs(cv.FnRef, nil, args, effEnv, callSpan)
		if wrapTrap != nil {
			return nil, nil, wrapTrap
		}
		_, calleeTypeEnv := f.computeCallEnvs(cv.FnRef, nil, nil, nil, wrappedArgs)
		for _, b := range cv.TypeEnv {
			mergeTypeBinding(&calleeTypeEnv, b.Name, b.Type)
		}
		if calleeStaticFnType != nil {
			if resolvedCallFn, ok := f.resolveRuntimeType(calleeStaticFnType).(*sir.FnType); ok && resolvedCallFn != nil {
				bindFnSigTypeParams(cv.FnRef, resolvedCallFn, &calleeTypeEnv)
			}
		}
		if cv.FnRef.IsBuiltin {
			if cv.FnRef.Module == "" || (cv.FnRef.Module == "std.net.http" && cv.FnRef.ReceiverType == "HttpServer" && cv.FnRef.Name == "default") {
				ret, bTrap := EvalPreludeAssocFn(cv.FnRef.ReceiverType, cv.FnRef.Name, wrappedArgs, callSpan)
				if bTrap != nil {
					return nil, nil, bTrap.WithLocation(f.filePath(), callSpan)
				}
				var retType sir.Type
				if calleeStaticFnType != nil && calleeStaticFnType.Return != nil {
					retType = f.resolveRuntimeType(calleeStaticFnType.Return)
				} else if cv.StaticFnType != nil && cv.StaticFnType.Return != nil {
					retType = cv.StaticFnType.Return
				}
				if nt, ok := sir.Prune(retType).(*sir.NamedType); ok && nt != nil && len(nt.Args) > 0 {
					switch val := ret.(type) {
					case *ListVal:
						val.TypeArgs = cloneTypeArgs(nt.Args)
					case *MapVal:
						val.TypeArgs = cloneTypeArgs(nt.Args)
					case *SetVal:
						val.TypeArgs = cloneTypeArgs(nt.Args)
					}
				}
				for _, rc := range cv.ReturnCoercions {
					ret = coerceValueForWideningWithRows(ret, rc.actual, rc.expected, rc.rowEnv)
				}
				return ret, nil, nil
			}
			if td := f.exec.rt.prog.LookupType(cv.FnRef.Module, cv.FnRef.ReceiverType); td != nil && td.Kind == sir.SymTypeWrapper && cv.FnRef.Name == "from" {
				if len(wrappedArgs) != 1 {
					return nil, nil, f.trapAt(TrapRuntime, callSpan, fmt.Sprintf("`%s.from` expects 1 argument", td.Name))
				}
				var retType sir.Type
				if calleeStaticFnType != nil && calleeStaticFnType.Return != nil {
					retType = f.resolveRuntimeType(calleeStaticFnType.Return)
				} else if cv.StaticFnType != nil && cv.StaticFnType.Return != nil {
					retType = cv.StaticFnType.Return
				}
				var retTypeArgs []sir.Type
				if okT, _, isRes := sir.IsResultType(retType); isRes {
					if nt, ok := sir.Prune(okT).(*sir.NamedType); ok && nt != nil {
						retTypeArgs = cloneTypeArgs(nt.Args)
					}
				}
				var typeArgs []sir.Type
				argIdx := 0
				for _, tp := range td.TypeParams {
					if tp == nil || tp.IsEffectRow {
						continue
					}
					var bound sir.Type
					for _, b := range calleeTypeEnv {
						if b.Name == tp.Name {
							bound = b.Type
							break
						}
					}
					if (bound == nil || typeHasUnresolvedParam(bound)) && argIdx < len(retTypeArgs) && retTypeArgs[argIdx] != nil {
						bound = retTypeArgs[argIdx]
					}
					typeArgs = append(typeArgs, bound)
					argIdx++
				}
				ret, wTrap := f.evalTypeWrapperFrom(td, typeArgs, wrappedArgs[0], callSpan)
				if wTrap != nil {
					return nil, nil, wTrap
				}
				for _, rc := range cv.ReturnCoercions {
					ret = coerceValueForWideningWithRows(ret, rc.actual, rc.expected, rc.rowEnv)
				}
				return ret, nil, nil
			}
		}
		var calleeRowEnv []*RowEvidenceEntry
		if len(cv.RowEnv) > 0 {
			calleeRowEnv = make([]*RowEvidenceEntry, len(cv.RowEnv))
			for i, re := range cv.RowEnv {
				calleeRowEnv[i] = rebindRowEntry(re, liveRoots, effEnv, nil)
			}
		} else if sigRowParams := collectSigRowVars(cv.FnRef); len(sigRowParams) > 0 {
			if insts, ok := extractRowInstsFromFnType(cv.FnRef, calleeStaticFnType); ok {
				calleeRowEnv = f.buildRowEntriesFromInsts(cv.FnRef, insts)
			} else {
				for _, paramName := range sigRowParams {
					calleeRowEnv = append(calleeRowEnv, &RowEvidenceEntry{
						Name:        paramName,
						ResolvedEnv: effEnv,
					})
				}
			}
		}
		ret, _, finalArgs, trap := f.callFnSig(cv.Module, cv.FnRef, nil, wrappedArgs, effEnv, calleeRowEnv, calleeTypeEnv, callSpan)
		if trap == nil && len(cv.ReturnCoercions) > 0 {
			for _, rc := range cv.ReturnCoercions {
				ret = coerceValueForWideningWithRows(ret, rc.actual, rc.expected, rc.rowEnv)
			}
		}
		return ret, finalArgs, trap
	}

	if f.depth+1 > f.exec.maxCallDepth {
		return nil, nil, f.trapAt(TrapStackOverflow, callSpan, fmt.Sprintf("maximum call depth %d exceeded", f.exec.maxCallDepth))
	}
	if len(args) != len(cv.Params) {
		return nil, nil, f.trapAt(TrapRuntime, callSpan,
			fmt.Sprintf("closure expects %d argument(s), got %d", len(cv.Params), len(args)))
	}

	capScope := &evalScope{slots: make([]*EnvSlot, len(cv.Captured))}
	for i, sl := range cv.Captured {
		capScope.slots[i] = &EnvSlot{
			Name:    sl.Name,
			Val:     cloneVal(sl.Val),
			Mutable: false,
		}
	}
	paramScope := &evalScope{parent: capScope}
	argSlots := make([]*EnvSlot, len(cv.Params))
	for i, p := range cv.Params {
		argSlots[i] = paramScope.define(p.Name, args[i], false)
	}

	var selfSlot *EnvSlot
	var actorHandle *ActorHandle
	if cv.SelfVal != nil {
		selfSlot = &EnvSlot{Name: "self", Val: cloneVal(cv.SelfVal), Mutable: false}
		if ah, ok := cv.SelfVal.(*ActorHandle); ok {
			actorHandle = ah
		}
	}

	var childRowEnv []*RowEvidenceEntry
	if len(cv.RowEnv) > 0 {
		childRowEnv = make([]*RowEvidenceEntry, len(cv.RowEnv))
		for i, re := range cv.RowEnv {
			childRowEnv[i] = rebindRowEntry(re, liveRoots, effEnv, nil)
		}
	}

	var expectedRet sir.Type
	if calleeStaticFnType != nil && calleeStaticFnType.Return != nil {
		if r := f.resolveRuntimeType(calleeStaticFnType.Return); r != nil && !typeHasUnresolvedParam(r) {
			expectedRet = r
		}
	}
	if expectedRet == nil && cv.StaticFnType != nil {
		expectedRet = cv.StaticFnType.Return
	}

	var cvStaticRet sir.Type
	if cv.StaticFnType != nil {
		cvStaticRet = cv.StaticFnType.Return
	}

	frame := &evalFrame{
		exec:               f.exec,
		ctx:                f.ctx,
		parent:             f,
		mod:                cv.Module,
		scope:              paramScope,
		effEnv:             effEnv,
		rowEnv:             childRowEnv,
		typeEnv:            cv.TypeEnv,
		expectedReturnType: expectedRet,
		staticReturnType:   cvStaticRet,
		constStack:         f.constStack,
		selfSlot:           selfSlot,
		actor:              actorHandle,
		depth:              f.depth + 1,
	}

	val, flow, trap := frame.evalExpr(cv.Body)
	if trap != nil {
		return nil, nil, trap
	}
	retVal := val
	if flow.isReturn {
		retVal = flow.retVal
	} else if cv.StaticFnType != nil && cv.StaticFnType.Return != nil {
		retVal = frame.coerceValueForWidening(val, frame.exprType(cv.Body), cv.StaticFnType.Return)
	}
	for _, rc := range cv.ReturnCoercions {
		retVal = coerceValueForWideningWithRows(retVal, rc.actual, rc.expected, rc.rowEnv)
	}
	finalArgs := make([]Value, len(argSlots))
	for i, sl := range argSlots {
		finalArgs[i] = cloneVal(sl.Val)
	}
	return cloneVal(retVal), finalArgs, nil
}

// -----------------------------------------------------------------------------
// Runtime Contract Verification (`requires`, `old`, `ensures`, `invariant`, `decreases`)
// -----------------------------------------------------------------------------

func (f *evalFrame) evalContractBool(clause *cst.ContractClause, kindLabel string) *TrapError {
	prevEnv := f.effEnv
	f.effEnv = nil // contract expressions are strictly pure (`effects {}`)
	val, _, trap := f.evalExpr(clause.Expr)
	f.effEnv = prevEnv
	if trap != nil {
		return trap.WithLocation(f.filePath(), clause.Span)
	}
	bv, ok := val.(BoolVal)
	if !ok {
		return f.trapAt(TrapRuntime, clause.Span, fmt.Sprintf("%s clause did not evaluate to Bool", kindLabel))
	}
	if !bool(bv) {
		return f.trapAt(TrapContract, clause.Span, fmt.Sprintf("%s contract violated", kindLabel))
	}
	return nil
}

func (f *evalFrame) checkRequires(contracts []*cst.ContractClause) *TrapError {
	for _, c := range contracts {
		if c == nil || c.Kind != cst.ClauseRequires {
			continue
		}
		if trap := f.evalContractBool(c, "requires"); trap != nil {
			return trap
		}
	}
	return nil
}

func (f *evalFrame) checkEnsures(contracts []*cst.ContractClause, retVal Value) *TrapError {
	hasEnsures := false
	for _, c := range contracts {
		if c != nil && c.Kind == cst.ClauseEnsures {
			hasEnsures = true
			break
		}
	}
	if !hasEnsures {
		return nil
	}
	prevEnsuresBase := f.ensuresBaseScope
	f.ensuresBaseScope = f.scope
	prev := f.pushScope()
	f.scope.define("result", retVal, false)
	defer func() {
		f.restoreScope(prev)
		f.ensuresBaseScope = prevEnsuresBase
	}()

	for _, c := range contracts {
		if c == nil || c.Kind != cst.ClauseEnsures {
			continue
		}
		if trap := f.evalContractBool(c, "ensures"); trap != nil {
			return trap
		}
	}
	return nil
}

func (f *evalFrame) checkActorInvariants(invariants []*cst.ContractClause) *TrapError {
	for _, c := range invariants {
		if c == nil || c.Kind != cst.ClauseInvariant {
			continue
		}
		if trap := f.evalContractBool(c, "actor invariant"); trap != nil {
			return trap
		}
	}
	return nil
}

func (f *evalFrame) checkLoopInvariants(contracts []*cst.ContractClause) *TrapError {
	for _, c := range contracts {
		if c == nil || c.Kind != cst.ClauseInvariant {
			continue
		}
		if trap := f.evalContractBool(c, "loop invariant"); trap != nil {
			return trap
		}
	}
	return nil
}

func (f *evalFrame) checkLoopDecreases(contracts []*cst.ContractClause, hasPrev bool, prev int64) (int64, bool, *TrapError) {
	var decClause *cst.ContractClause
	for _, c := range contracts {
		if c != nil && c.Kind == cst.ClauseDecreases {
			decClause = c
			break
		}
	}
	if decClause == nil {
		return 0, false, nil
	}

	prevEnv := f.effEnv
	f.effEnv = nil
	val, _, trap := f.evalExpr(decClause.Expr)
	f.effEnv = prevEnv
	if trap != nil {
		return 0, true, trap.WithLocation(f.filePath(), decClause.Span)
	}

	var measure int64
	switch v := val.(type) {
	case Int32Val:
		measure = int64(v)
	case Int64Val:
		measure = int64(v)
	default:
		return 0, true, f.trapAt(TrapRuntime, decClause.Span, "`decreases` expression must evaluate to an integer")
	}

	if measure < 0 {
		return 0, true, f.trapAt(TrapContract, decClause.Span,
			fmt.Sprintf("`decreases` measure became negative (%d)", measure))
	}
	if hasPrev && measure >= prev {
		return 0, true, f.trapAt(TrapContract, decClause.Span,
			fmt.Sprintf("`decreases` measure did not strictly decrease (%d -> %d)", prev, measure))
	}
	return measure, true, nil
}

func (f *evalFrame) captureEntrySnapshot(contracts []*cst.ContractClause) {
	hasEnsures := false
	for _, c := range contracts {
		if c != nil && c.Kind == cst.ClauseEnsures {
			hasEnsures = true
			break
		}
	}
	if !hasEnsures {
		return
	}
	var selfSnap *EnvSlot
	if f.selfSlot != nil {
		selfSnap = &EnvSlot{
			Name:    "self",
			Val:     cloneVal(f.selfSlot.Val),
			Mutable: false,
		}
	}
	var actorSnap []NamedField
	if len(f.actorWorkingState) > 0 {
		actorSnap = make([]NamedField, len(f.actorWorkingState))
		for i, fld := range f.actorWorkingState {
			actorSnap[i] = NamedField{Name: fld.Name, Val: cloneVal(fld.Val)}
		}
	}
	f.oldSnap = &oldSnapshot{
		scope:      f.scope.snapshotAll(),
		selfSlot:   selfSnap,
		actorState: actorSnap,
	}
}

func reparentScopesAbove(top, stop, newBase *evalScope) *evalScope {
	if top == nil || top == stop {
		return newBase
	}
	var chain []*evalScope
	for cur := top; cur != nil && cur != stop; cur = cur.parent {
		chain = append(chain, cur)
	}
	res := newBase
	for i := len(chain) - 1; i >= 0; i-- {
		res = &evalScope{
			slots:  chain[i].slots,
			parent: res,
		}
	}
	return res
}
