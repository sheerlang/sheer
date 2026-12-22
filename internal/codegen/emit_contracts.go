package codegen

import (
	"fmt"
	"strconv"
	"strings"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/sir"
)

// -----------------------------------------------------------------------------
// Runtime Contract Checks (`requires`, `ensures`, `invariant`, `decreases`)
// -----------------------------------------------------------------------------

func (e *fnEmitter) emitContractBoolCheck(clause *cst.ContractClause, kindLabel string) error {
	if clause == nil || clause.Expr == nil {
		return nil
	}
	prevEvExpr := e.evExpr
	prevEvRow := e.evRow
	e.evExpr = "struct{}{}"
	e.evRow = sir.EmptyEffectRow()
	condExpr, err := e.emitExpr(clause.Expr, sir.TypeBool)
	e.evExpr = prevEvExpr
	e.evRow = prevEvRow
	if err != nil {
		return err
	}
	sp := formatSpanLiteral(e.filePath(), clause.Span)
	e.emitLine(fmt.Sprintf("shrCheckContract(%s, %s, %s)", condExpr, sp, strconv.Quote(kindLabel+" contract violated")))
	return nil
}

func (e *fnEmitter) emitRequires(contracts []*cst.ContractClause) error {
	for _, c := range contracts {
		if c == nil || c.Kind != cst.ClauseRequires {
			continue
		}
		if err := e.emitContractBoolCheck(c, "requires"); err != nil {
			return err
		}
	}
	return nil
}

func (e *fnEmitter) emitEnsures(contracts []*cst.ContractClause, resultVar string, resultType sir.Type) error {
	if !hasContractKind(contracts, cst.ClauseEnsures) {
		return nil
	}
	e.pushScope()
	prevInEnsures := e.inEnsures
	e.inEnsures = true
	e.bindLocal("result", resultVar, resultType, false, false, "")
	for _, c := range contracts {
		if c == nil || c.Kind != cst.ClauseEnsures {
			continue
		}
		if err := e.emitContractBoolCheck(c, "ensures"); err != nil {
			e.inEnsures = prevInEnsures
			e.popScope()
			return err
		}
	}
	e.inEnsures = prevInEnsures
	e.popScope()
	return nil
}

func (e *fnEmitter) emitActorInvariants(
	actorMod *sir.Module,
	actorTD *sir.TypeDeclInfo,
	invariants []*cst.ContractClause,
	selfExpr string,
	workingVar string,
) error {
	if len(invariants) == 0 {
		return nil
	}
	invEmitter := newFnEmitter(e.pe, e.fb, actorMod, TypeEnv{}, sir.TypeBool, false, "struct{}{}", sir.EmptyEffectRow())
	invEmitter.ctxVar = e.ctxVar
	invEmitter.nextLocal = e.nextLocal
	invEmitter.actorDecl = actorTD
	invEmitter.actorWorkingVar = workingVar
	invEmitter.inActorExclusive = true
	actorSelfType := &sir.NamedType{Module: actorTD.Module, Name: actorTD.Name, Kind: sir.SymActor}
	for _, tp := range actorTD.TypeParams {
		if tp != nil && !tp.IsEffectRow {
			actorSelfType.Args = append(actorSelfType.Args, &sir.TypeParamType{Name: tp.Name, Bounds: tp.Bounds})
		}
	}
	invEmitter.selfBinding = &localBinding{goExpr: selfExpr, typ: actorSelfType}
	for _, cp := range actorTD.CtorParams {
		if cp == nil {
			continue
		}
		ctorExpr := selfExpr + ".ctor." + MangleField(cp.Name)
		invEmitter.bindLocal(cp.Name, ctorExpr, cp.Type, false, false, ctorExpr)
	}
	for _, c := range invariants {
		if c == nil || c.Kind != cst.ClauseInvariant {
			continue
		}
		if err := invEmitter.emitContractBoolCheck(c, "actor invariant"); err != nil {
			return err
		}
	}
	e.nextLocal = invEmitter.nextLocal
	e.stmts = append(e.stmts, invEmitter.stmts...)
	return nil
}

func (e *fnEmitter) emitLoopInvariants(contracts []*cst.ContractClause) error {
	for _, c := range contracts {
		if c == nil || c.Kind != cst.ClauseInvariant {
			continue
		}
		if err := e.emitContractBoolCheck(c, "loop invariant"); err != nil {
			return err
		}
	}
	return nil
}

func (e *fnEmitter) emitLoopDecreases(contracts []*cst.ContractClause, hasPrevVar, prevVar string) error {
	var decClause *cst.ContractClause
	for _, c := range contracts {
		if c != nil && c.Kind == cst.ClauseDecreases {
			decClause = c
			break
		}
	}
	if decClause == nil || decClause.Expr == nil {
		return nil
	}
	prevEvExpr := e.evExpr
	prevEvRow := e.evRow
	e.evExpr = "struct{}{}"
	e.evRow = sir.EmptyEffectRow()
	valExpr, err := e.emitExpr(decClause.Expr, nil)
	e.evExpr = prevEvExpr
	e.evRow = prevEvRow
	if err != nil {
		return err
	}
	mVar := e.freshTemp("_dec")
	sp := formatSpanLiteral(e.filePath(), decClause.Span)
	e.fb.useImport("fmt")
	e.emitLine(fmt.Sprintf("%s := int64(%s)", mVar, valExpr))
	e.emitLine(fmt.Sprintf("if %s < 0 {", mVar))
	e.emitLine(fmt.Sprintf("\tshrThrow(shrTrapContract, %s, fmt.Sprintf(\"`decreases` measure became negative (%%d)\", %s))", sp, mVar))
	e.emitLine("}")
	e.emitLine(fmt.Sprintf("if %s && %s >= %s {", hasPrevVar, mVar, prevVar))
	e.emitLine(fmt.Sprintf("\tshrThrow(shrTrapContract, %s, fmt.Sprintf(\"`decreases` measure did not strictly decrease (%%d -> %%d)\", %s, %s))", sp, prevVar, mVar))
	e.emitLine("}")
	e.emitLine(fmt.Sprintf("%s = true", hasPrevVar))
	e.emitLine(fmt.Sprintf("%s = %s", prevVar, mVar))
	return nil
}

// -----------------------------------------------------------------------------
// Loops (`while` and `for`) with Invariants, Decreases & Step Polling
// -----------------------------------------------------------------------------

func (e *fnEmitter) emitWhileStmt(s *cst.WhileStmt) error {
	if err := e.emitLoopInvariants(s.Contracts); err != nil {
		return err
	}

	hasDec := hasContractKind(s.Contracts, cst.ClauseDecreases)
	var hasPrevVar, prevVar string
	if hasDec {
		hasPrevVar = e.freshTemp("_hasDec")
		prevVar = e.freshTemp("_prevDec")
		e.emitLine(fmt.Sprintf("%s := false", hasPrevVar))
		e.emitLine(fmt.Sprintf("var %s int64", prevVar))
	}

	e.emitLine("for {")
	loopBody, err := e.captureSubStmts(func() error {
		e.emitLine(fmt.Sprintf("%s.step(%s)", e.ctxVar, formatSpanLiteral(e.filePath(), s.Span)))
		if e.exprDiverges(s.Cond) {
			if _, condErr := e.emitExpr(s.Cond, nil); condErr != nil {
				return condErr
			}
			return nil
		}
		condExpr, condErr := e.emitExpr(s.Cond, sir.TypeBool)
		if condErr != nil {
			return condErr
		}
		e.emitLine(fmt.Sprintf("if !(%s) {\n\tbreak\n}", condExpr))

		if hasDec {
			if decErr := e.emitLoopDecreases(s.Contracts, hasPrevVar, prevVar); decErr != nil {
				return decErr
			}
		}

		if bodyErr := e.emitBlockStmtsDiscard(s.Body); bodyErr != nil {
			return bodyErr
		}

		return e.emitLoopInvariants(s.Contracts)
	})
	if err != nil {
		return err
	}
	e.emitIndented(loopBody)
	e.emitLine("}")
	return nil
}

func (e *fnEmitter) emitForStmt(s *cst.ForStmt) error {
	if e.exprDiverges(s.Iter) {
		_, err := e.emitExpr(s.Iter, nil)
		return err
	}
	iterExpr, err := e.emitExpr(s.Iter, nil)
	if err != nil {
		return err
	}
	iterVar := e.freshTemp("_iter")
	e.emitLine(fmt.Sprintf("%s := %s", iterVar, iterExpr))

	iterType := sir.Prune(e.exprType(s.Iter))
	hasDec := hasContractKind(s.Contracts, cst.ClauseDecreases)
	var hasPrevVar, prevVar string
	if hasDec {
		hasPrevVar = e.freshTemp("_hasDec")
		prevVar = e.freshTemp("_prevDec")
		e.emitLine(fmt.Sprintf("%s := false", hasPrevVar))
		e.emitLine(fmt.Sprintf("var %s int64", prevVar))
	}

	emitIterBody := func(elemGoExpr string, elemType sir.Type) ([]string, error) {
		return e.captureSubStmts(func() error {
			e.emitLine(fmt.Sprintf("%s.step(%s)", e.ctxVar, formatSpanLiteral(e.filePath(), s.Span)))
			e.pushScope()
			defer e.popScope()

			vGo := e.freshLocal(s.Var)
			e.emitLine(fmt.Sprintf("%s := %s", vGo, elemGoExpr))
			e.emitLine(fmt.Sprintf("_ = %s", vGo))
			e.bindLocal(s.Var, vGo, elemType, false, false, "")

			if invErr := e.emitLoopInvariants(s.Contracts); invErr != nil {
				return invErr
			}
			if hasDec {
				if decErr := e.emitLoopDecreases(s.Contracts, hasPrevVar, prevVar); decErr != nil {
					return decErr
				}
			}
			return e.emitBlockStmtsDiscard(s.Body)
		})
	}

	// Range<Int32> / Range<Int64>
	if elemT, isRange := sir.IsRangeType(iterType); isRange {
		isI64 := false
		if pt, ok := sir.Prune(elemT).(*sir.PrimType); ok && pt.Kind == sir.PrimInt64 {
			isI64 = true
		}
		curVar := e.freshTemp("_cur")
		e.emitLine(fmt.Sprintf("if %s.start < %s.end {", iterVar, iterVar))
		loopBlock, blockErr := e.captureSubStmts(func() error {
			e.emitLine(fmt.Sprintf("for %s := %s.start; ; {", curVar, iterVar))
			innerBody, innerErr := emitIterBody(curVar, elemT)
			if innerErr != nil {
				return innerErr
			}
			e.emitIndented(innerBody)
			if isI64 {
				e.fb.useImport("math")
				e.emitLine(fmt.Sprintf("\tif %s == math.MaxInt64 || %s+1 >= %s.end {\n\t\tbreak\n\t}", curVar, curVar, iterVar))
			} else {
				e.fb.useImport("math")
				e.emitLine(fmt.Sprintf("\tif %s == math.MaxInt32 || %s+1 >= %s.end {\n\t\tbreak\n\t}", curVar, curVar, iterVar))
			}
			e.emitLine(fmt.Sprintf("\t%s++", curVar))
			e.emitLine("}")
			return nil
		})
		if blockErr != nil {
			return blockErr
		}
		e.emitIndented(loopBlock)
		e.emitLine("}")

		// Post-loop invariant verification with v = max(start, end).
		if hasContractKind(s.Contracts, cst.ClauseInvariant) {
			endVar := e.freshTemp("_end")
			e.emitLine(fmt.Sprintf("%s := %s.end", endVar, iterVar))
			e.emitLine(fmt.Sprintf("if %s.end < %s.start { %s = %s.start }", iterVar, iterVar, endVar, iterVar))
			e.pushScope()
			e.bindLocal(s.Var, endVar, elemT, false, false, "")
			invErr := e.emitLoopInvariants(s.Contracts)
			e.popScope()
			if invErr != nil {
				return invErr
			}
		}
		return nil
	}

	// List<T>, Set<T>, or Map<K, V>
	elVar := e.freshTemp("_el")
	var elemT sir.Type
	var elemGoExpr string
	if lt, isList := sir.IsListType(iterType); isList {
		elemT = lt
		elemGoExpr = elVar
		e.emitLine(fmt.Sprintf("for _, %s := range %s.sliceView() {", elVar, iterVar))
	} else if st, isSet := sir.IsSetType(iterType); isSet {
		elemT = st
		elemGoExpr = elVar + ".val"
		e.emitLine(fmt.Sprintf("for _, %s := range %s.slots {", elVar, iterVar))
	} else if kT, vT, isMap := sir.IsMapType(iterType); isMap {
		elemT = &sir.NamedType{Name: "MapEntry", Kind: sir.SymStruct, Args: []sir.Type{kT, vT}}
		elemGoExpr = elVar
		e.emitLine(fmt.Sprintf("for _, %s := range %s.entries().sliceView() {", elVar, iterVar))
	} else {
		return fmt.Errorf("codegen: unsupported `for` iterable type %v", iterType)
	}

	innerBody, innerErr := emitIterBody(elemGoExpr, elemT)
	if innerErr != nil {
		return innerErr
	}
	e.emitIndented(innerBody)
	e.emitLine("}")

	// Post-loop invariant verification for List/Set: skip clauses referencing loop var `s.Var`.
	for _, c := range s.Contracts {
		if c == nil || c.Kind != cst.ClauseInvariant {
			continue
		}
		if exprMentionsIdent(c.Expr, s.Var) {
			continue
		}
		if invErr := e.emitContractBoolCheck(c, "loop invariant"); invErr != nil {
			return invErr
		}
	}
	return nil
}

// -----------------------------------------------------------------------------
// Quantifier Expressions (`forall` / `exists`)
// -----------------------------------------------------------------------------

func (e *fnEmitter) emitQuantifierExpr(q *cst.QuantifierExpr) (string, error) {
	if q.Domain == nil {
		sp := formatSpanLiteral(e.filePath(), q.Span)
		e.emitLine(fmt.Sprintf("shrThrow(shrTrapRuntime, %s, %s)", sp,
			strconv.Quote(fmt.Sprintf("unbounded `%s` quantifier cannot be evaluated at runtime", q.Kind))))
		return "false", nil
	}

	domExpr, err := e.emitExpr(q.Domain, nil)
	if err != nil {
		return "", err
	}
	domVar := e.freshTemp("_dom")
	e.emitLine(fmt.Sprintf("%s := %s", domVar, domExpr))

	isForall := q.Kind == "forall"
	resVar := e.freshTemp("_qres")
	if isForall {
		e.emitLine(fmt.Sprintf("%s := true", resVar))
	} else {
		e.emitLine(fmt.Sprintf("%s := false", resVar))
	}

	domType := sir.Prune(e.exprType(q.Domain))
	emitStep := func(elemGo string, elemType sir.Type) ([]string, error) {
		return e.captureSubStmts(func() error {
			e.emitLine(fmt.Sprintf("%s.step(%s)", e.ctxVar, formatSpanLiteral(e.filePath(), q.Span)))
			e.pushScope()
			defer e.popScope()
			vGo := e.freshLocal(q.Var)
			e.emitLine(fmt.Sprintf("%s := %s", vGo, elemGo))
			e.emitLine(fmt.Sprintf("_ = %s", vGo))
			e.bindLocal(q.Var, vGo, elemType, false, false, "")

			bodyExpr, bodyErr := e.emitExpr(q.Body, sir.TypeBool)
			if bodyErr != nil {
				return bodyErr
			}
			if isForall {
				e.emitLine(fmt.Sprintf("if !(%s) {\n\t%s = false\n\tbreak\n}", bodyExpr, resVar))
			} else {
				e.emitLine(fmt.Sprintf("if %s {\n\t%s = true\n\tbreak\n}", bodyExpr, resVar))
			}
			return nil
		})
	}

	if elemT, isRange := sir.IsRangeType(domType); isRange {
		isI64 := false
		if pt, ok := sir.Prune(elemT).(*sir.PrimType); ok && pt.Kind == sir.PrimInt64 {
			isI64 = true
		}
		curVar := e.freshTemp("_qcur")
		e.emitLine(fmt.Sprintf("if %s.start < %s.end {", domVar, domVar))
		loopBlock, blockErr := e.captureSubStmts(func() error {
			e.emitLine(fmt.Sprintf("for %s := %s.start; ; {", curVar, domVar))
			inner, innerErr := emitStep(curVar, elemT)
			if innerErr != nil {
				return innerErr
			}
			e.emitIndented(inner)
			if isI64 {
				e.fb.useImport("math")
				e.emitLine(fmt.Sprintf("\tif %s == math.MaxInt64 || %s+1 >= %s.end {\n\t\tbreak\n\t}", curVar, curVar, domVar))
			} else {
				e.fb.useImport("math")
				e.emitLine(fmt.Sprintf("\tif %s == math.MaxInt32 || %s+1 >= %s.end {\n\t\tbreak\n\t}", curVar, curVar, domVar))
			}
			e.emitLine(fmt.Sprintf("\t%s++", curVar))
			e.emitLine("}")
			return nil
		})
		if blockErr != nil {
			return "", blockErr
		}
		e.emitIndented(loopBlock)
		e.emitLine("}")
		return resVar, nil
	}

	elVar := e.freshTemp("_qel")
	var elemT sir.Type
	var elemGoExpr string
	if lt, isList := sir.IsListType(domType); isList {
		elemT = lt
		elemGoExpr = elVar
		e.emitLine(fmt.Sprintf("for _, %s := range %s.sliceView() {", elVar, domVar))
	} else if st, isSet := sir.IsSetType(domType); isSet {
		elemT = st
		elemGoExpr = elVar + ".val"
		e.emitLine(fmt.Sprintf("for _, %s := range %s.slots {", elVar, domVar))
	} else if kT, vT, isMap := sir.IsMapType(domType); isMap {
		elemT = &sir.NamedType{Name: "MapEntry", Kind: sir.SymStruct, Args: []sir.Type{kT, vT}}
		elemGoExpr = elVar
		e.emitLine(fmt.Sprintf("for _, %s := range %s.entries().sliceView() {", elVar, domVar))
	} else {
		return "", fmt.Errorf("codegen: unsupported `%s` domain type %v", q.Kind, domType)
	}

	inner, innerErr := emitStep(elemGoExpr, elemT)
	if innerErr != nil {
		return "", innerErr
	}
	e.emitIndented(inner)
	e.emitLine("}")
	return resVar, nil
}

// -----------------------------------------------------------------------------
// Free-Variable Mention Check for `for` Post-Loop Invariants (Matches Phase 3)
// -----------------------------------------------------------------------------

func stringLitMentionsIdent(raw, name string) bool {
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
				continue
			}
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
