package codegen

import (
	"fmt"
	"math"
	"strconv"
	"strings"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/sir"
	"github.com/sheerlang/sheer/internal/stdembed"
)

type localBinding struct {
	goExpr         string
	typ            sir.Type
	mutable        bool
	isPtr          bool
	oldExpr        string
	isEnsuresLocal bool
}

type localScope struct {
	entries []localScopeEntry
}

type localScopeEntry struct {
	name    string
	binding *localBinding
}

func (s *localScope) set(name string, b *localBinding) {
	s.entries = append(s.entries, localScopeEntry{name: name, binding: b})
}

func (s *localScope) get(name string) *localBinding {
	for i := len(s.entries) - 1; i >= 0; i-- {
		if s.entries[i].name == name {
			return s.entries[i].binding
		}
	}
	return nil
}

type fnEmitter struct {
	pe               *programEmitter
	fb               *fileBuilder
	mod              *sir.Module
	fnEnv            TypeEnv
	fnTypeParams     []*sir.TypeParamInfo
	returnType       sir.Type
	isUnitRet        bool
	ctxVar           string
	evExpr           string
	evRow            *sir.EffectRow
	scopes           []*localScope
	selfBinding      *localBinding
	actorDecl        *sir.TypeDeclInfo
	actorAST         *cst.ActorDecl
	actorWorkingVar  string
	actorOldStateVar string
	inActorExclusive bool
	inEnsures        bool
	inOld            bool
	inTaskScope      bool
	taskScopeVar     string
	taskScopeValType string
	stmts            []string
	nextLocal        int
}

func newFnEmitter(
	pe *programEmitter,
	fb *fileBuilder,
	mod *sir.Module,
	fnEnv TypeEnv,
	returnType sir.Type,
	isUnitRet bool,
	evExpr string,
	evRow *sir.EffectRow,
) *fnEmitter {
	if evRow == nil {
		evRow = sir.EmptyEffectRow()
	}
	return &fnEmitter{
		pe:         pe,
		fb:         fb,
		mod:        mod,
		fnEnv:      fnEnv,
		returnType: returnType,
		isUnitRet:  isUnitRet,
		ctxVar:     "_c",
		evExpr:     evExpr,
		evRow:      evRow,
		scopes:     []*localScope{{}},
	}
}

func (e *fnEmitter) filePath() string {
	if e.mod != nil {
		return e.mod.FilePath
	}
	return ""
}

func (e *fnEmitter) freshTemp(prefix string) string {
	id := e.nextLocal
	e.nextLocal++
	return prefix + strconv.Itoa(id)
}

func (e *fnEmitter) freshLocal(name string) string {
	id := e.nextLocal
	e.nextLocal++
	return MangleLocal(name, id)
}

func (e *fnEmitter) pushScope() {
	e.scopes = append(e.scopes, &localScope{})
}

func (e *fnEmitter) popScope() {
	if len(e.scopes) > 1 {
		e.scopes = e.scopes[:len(e.scopes)-1]
	}
}

func (e *fnEmitter) bindLocal(name, goExpr string, typ sir.Type, mutable, isPtr bool, oldExpr string) {
	if len(e.scopes) == 0 {
		e.scopes = []*localScope{{}}
	}
	e.scopes[len(e.scopes)-1].set(name, &localBinding{
		goExpr:         goExpr,
		typ:            typ,
		mutable:        mutable,
		isPtr:          isPtr,
		oldExpr:        oldExpr,
		isEnsuresLocal: e.inEnsures,
	})
}

func (e *fnEmitter) lookupLocal(name string) *localBinding {
	for i := len(e.scopes) - 1; i >= 0; i-- {
		if b := e.scopes[i].get(name); b != nil {
			return b
		}
	}
	return nil
}

func (e *fnEmitter) emitLine(line string) {
	e.stmts = append(e.stmts, line)
}

func (e *fnEmitter) emitIndented(lines []string) {
	for _, ln := range lines {
		e.stmts = append(e.stmts, "\t"+strings.ReplaceAll(ln, "\n", "\n\t"))
	}
}

func (e *fnEmitter) flushTo(fb *fileBuilder, indent string) {
	for _, st := range e.stmts {
		fb.writeString(indent)
		fb.writeString(strings.ReplaceAll(st, "\n", "\n"+indent))
		fb.writeString("\n")
	}
	e.stmts = nil
}

func (e *fnEmitter) captureSubStmts(fn func() error) ([]string, error) {
	prev := e.stmts
	e.stmts = nil
	err := fn()
	captured := e.stmts
	e.stmts = prev
	return captured, err
}

func (e *fnEmitter) exprType(expr cst.Expr) sir.Type {
	if expr == nil || e.pe == nil || e.pe.prog == nil {
		return nil
	}
	if t := e.pe.prog.ExprTypes[expr]; t != nil {
		return sir.Prune(t)
	}
	inner := unwrapParens(expr)
	if inner != expr {
		if t := e.pe.prog.ExprTypes[inner]; t != nil {
			return sir.Prune(t)
		}
	}
	// When SIR checks a struct-field closure call (`s.cb(args)` or `(s.cb)(args)`),
	// checkFieldCall resolves the field directly on `fe.X` without recording `ExprTypes[fe]`.
	if fe, ok := inner.(*cst.FieldExpr); ok && fe != nil {
		if nt, ok := sir.Prune(e.exprType(fe.X)).(*sir.NamedType); ok && nt != nil {
			td := LookupTypeDecl(e.pe.prog, nt.Module, nt.Name)
			if td == nil && nt.Module == "" {
				td, _ = sir.LookupBuiltinType(nt.Name)
			}
			if td != nil && td.Kind == sir.SymStruct {
				for _, f := range td.Fields {
					if f != nil && f.Name == fe.Field {
						return sir.Prune(substituteDeclTypeParamsLocal(f.Type, td.TypeParams, nt.Args))
					}
				}
			}
		}
	}
	return nil
}

func (e *fnEmitter) effectiveExprType(expr cst.Expr) sir.Type {
	if expr != nil && e.pe != nil && e.pe.prog != nil {
		if rec := e.pe.prog.ExprImpls[expr]; rec != nil && rec.Target != nil {
			return rec.Target
		}
	}
	return e.exprType(expr)
}

func (e *fnEmitter) exprDiverges(expr cst.Expr) bool {
	if expr == nil {
		return false
	}
	if e.pe != nil && e.pe.prog != nil && e.pe.prog.ExprDiverges[expr] {
		return true
	}
	switch n := expr.(type) {
	case *cst.ParenExpr:
		return e.exprDiverges(n.Inner)
	case *cst.ReturnExpr:
		return true
	case *cst.BlockExpr:
		for _, st := range n.Stmts {
			if e.stmtDiverges(st) {
				return true
			}
		}
		return false
	case *cst.IfExpr:
		if e.exprDiverges(n.Cond) {
			return true
		}
		return n.Else != nil && e.exprDiverges(n.Then) && e.exprDiverges(n.Else)
	case *cst.MatchExpr:
		if e.exprDiverges(n.Scrutinee) {
			return true
		}
		if len(n.Arms) == 0 {
			return false
		}
		for _, arm := range n.Arms {
			if arm == nil || !e.exprDiverges(arm.Body) {
				return false
			}
		}
		return true
	case *cst.WithExpr:
		for _, b := range n.Bindings {
			if b != nil && e.exprDiverges(b.Handler) {
				return true
			}
		}
		return e.exprDiverges(n.Body)
	case *cst.TaskScopeExpr:
		return e.exprDiverges(n.Body)
	case *cst.UnaryExpr:
		return e.exprDiverges(n.Operand)
	case *cst.BinaryExpr:
		if e.exprDiverges(n.Left) {
			return true
		}
		if (n.Op == cst.TokIdent && n.OpText == "implies") || n.Op == cst.TokAnd || n.Op == cst.TokOr {
			return false
		}
		return e.exprDiverges(n.Right)
	case *cst.RangeExpr:
		return e.exprDiverges(n.Start) || e.exprDiverges(n.End)
	case *cst.IndexExpr:
		return e.exprDiverges(n.X) || e.exprDiverges(n.Index)
	case *cst.FieldExpr:
		return e.exprDiverges(n.X)
	case *cst.AwaitExpr:
		return e.exprDiverges(n.X)
	case *cst.TryExpr:
		return e.exprDiverges(n.X)
	case *cst.ListLit:
		for _, el := range n.Elements {
			if e.exprDiverges(el) {
				return true
			}
		}
		return false
	case *cst.StructLit:
		for _, f := range n.Fields {
			if f != nil && e.exprDiverges(f.Value) {
				return true
			}
		}
		return false
	case *cst.CallExpr:
		if e.exprDiverges(n.Callee) {
			return true
		}
		for _, a := range n.Args {
			if a != nil && e.exprDiverges(a.Value) {
				return true
			}
		}
		return false
	}
	return false
}

func (e *fnEmitter) stmtDiverges(st cst.Stmt) bool {
	if st == nil {
		return false
	}
	switch s := st.(type) {
	case *cst.ReturnStmt:
		return true
	case *cst.LetStmt:
		return e.exprDiverges(s.Value)
	case *cst.AssignStmt:
		return e.exprDiverges(s.Target) || e.exprDiverges(s.Value)
	case *cst.AssertStmt:
		return e.exprDiverges(s.Expr)
	case *cst.WhileStmt:
		return e.exprDiverges(s.Cond)
	case *cst.ForStmt:
		return e.exprDiverges(s.Iter)
	case *cst.ExprStmt:
		return e.exprDiverges(s.Expr)
	}
	return false
}

func (e *fnEmitter) lowerType(t sir.Type) string {
	return LowerGoType(e.pe.prog, t, e.fnEnv)
}

func (e *fnEmitter) typeRep(t sir.Type) string {
	return EmitTypeRepExpr(e.pe.prog, t, e.fnEnv)
}

func (e *fnEmitter) adaptValue(valExpr string, srcType sir.Type, srcEnv TypeEnv, dstType sir.Type, dstEnv TypeEnv) (string, error) {
	if srcType == nil || dstType == nil {
		return valExpr, nil
	}
	stmts, resExpr, err := e.pe.adapterGen.AdaptExpr(valExpr, srcType, srcEnv, dstType, dstEnv)
	if err != nil {
		return "", err
	}
	e.stmts = append(e.stmts, stmts...)
	return resExpr, nil
}

func (e *fnEmitter) packEv(dstRow *sir.EffectRow, dstEnv TypeEnv) (string, error) {
	stmts, resExpr, err := e.pe.adapterGen.RepackEv(e.evExpr, e.evRow, e.fnEnv, dstRow, dstEnv)
	if err != nil {
		return "", err
	}
	e.stmts = append(e.stmts, stmts...)
	return resExpr, nil
}

func (e *fnEmitter) wrapHandlerFromImpl(rec *sir.ImplRecord, concreteExpr string) (string, error) {
	implIdx, ok := e.pe.implIdxByRec[rec]
	if !ok {
		return "", fmt.Errorf("codegen: handler impl %s for %s not indexed", rec.Target.String(), rec.ForType.String())
	}
	bgExpr, err := e.packEv(rec.BackgroundEffects, TypeEnv{})
	if err != nil {
		return "", err
	}
	return fmt.Sprintf("%s{self: %s, bg: %s}", MangleHandlerIdx(implIdx), concreteExpr, bgExpr), nil
}

func (e *fnEmitter) emitReturnWithValue(valExpr string) {
	if e.inTaskScope {
		zVar := e.freshTemp("_tsZero")
		e.emitLine(fmt.Sprintf("var %s %s", zVar, e.taskScopeValType))
		e.emitLine(fmt.Sprintf("return %s, %s, true", zVar, valExpr))
		return
	}
	e.emitLine("return " + valExpr)
}

// -----------------------------------------------------------------------------
// Function Body & Statement Lowering
// -----------------------------------------------------------------------------

func (e *fnEmitter) emitFunctionBodyBlock(blk *cst.BlockExpr) (endedWithReturn bool, err error) {
	if blk == nil {
		if e.isUnitRet {
			e.emitReturnWithValue("shrUnit{}")
			return true, nil
		}
		return false, nil
	}
	e.pushScope()
	defer e.popScope()

	if len(blk.Stmts) == 0 {
		if e.isUnitRet {
			e.emitReturnWithValue("shrUnit{}")
			return true, nil
		}
		return false, nil
	}

	for i, st := range blk.Stmts {
		if st == nil {
			continue
		}
		isLast := i == len(blk.Stmts)-1
		if isLast {
			if es, ok := st.(*cst.ExprStmt); ok {
				if e.exprDiverges(es.Expr) {
					if _, err := e.emitExpr(es.Expr, nil); err != nil {
						return false, err
					}
					return isDirectReturnExpr(es.Expr), nil
				}
				if e.isUnitRet {
					valExpr, err := e.emitExpr(es.Expr, nil)
					if err != nil {
						return false, err
					}
					if valExpr != "" && valExpr != "shrUnit{}" {
						e.emitLine("_ = " + valExpr)
					}
					e.emitReturnWithValue("shrUnit{}")
					return true, nil
				}
				valExpr, err := e.emitExpr(es.Expr, e.returnType)
				if err != nil {
					return false, err
				}
				e.emitReturnWithValue(valExpr)
				return true, nil
			}
			if rs, ok := st.(*cst.ReturnStmt); ok {
				if err := e.emitReturnStmt(rs); err != nil {
					return false, err
				}
				if rs.Value != nil && e.exprDiverges(rs.Value) {
					return isDirectReturnExpr(rs.Value), nil
				}
				return true, nil
			}
		}
		if err := e.emitStmt(st); err != nil {
			return false, err
		}
		if e.stmtDiverges(st) {
			if rs, ok := st.(*cst.ReturnStmt); ok {
				if rs.Value != nil && e.exprDiverges(rs.Value) {
					return isDirectReturnExpr(rs.Value), nil
				}
				return true, nil
			}
			if es, ok := st.(*cst.ExprStmt); ok {
				return isDirectReturnExpr(es.Expr), nil
			}
			return false, nil
		}
	}

	if e.isUnitRet {
		e.emitReturnWithValue("shrUnit{}")
		return true, nil
	}
	return false, nil
}

func isDirectReturnExpr(expr cst.Expr) bool {
	_, ok := unwrapParens(expr).(*cst.ReturnExpr)
	return ok
}

func (e *fnEmitter) emitBlockStmtsDiscard(blk *cst.BlockExpr) error {
	if blk == nil {
		return nil
	}
	e.pushScope()
	defer e.popScope()
	for _, st := range blk.Stmts {
		if st == nil {
			continue
		}
		if err := e.emitStmt(st); err != nil {
			return err
		}
		if e.stmtDiverges(st) {
			break
		}
	}
	return nil
}

func (e *fnEmitter) emitBlockExpr(blk *cst.BlockExpr, expectedType sir.Type) (string, error) {
	if blk == nil || len(blk.Stmts) == 0 {
		return "shrUnit{}", nil
	}
	diverges := e.exprDiverges(blk)
	resType := expectedType
	if resType == nil {
		resType = e.exprType(blk)
	}
	if resType == nil {
		resType = sir.TypeUnit
	}

	var resVar string
	isUnit := isPrimUnit(resType)
	if !diverges && !isUnit {
		resVar = e.freshTemp("_blk")
		e.emitLine(fmt.Sprintf("var %s %s", resVar, e.lowerType(resType)))
	}

	e.emitLine("{")
	sub, err := e.captureSubStmts(func() error {
		e.pushScope()
		defer e.popScope()
		for i, st := range blk.Stmts {
			if st == nil {
				continue
			}
			isLast := i == len(blk.Stmts)-1
			if isLast {
				if es, ok := st.(*cst.ExprStmt); ok {
					if diverges || e.exprDiverges(es.Expr) {
						_, exErr := e.emitExpr(es.Expr, nil)
						return exErr
					}
					if isUnit {
						val, exErr := e.emitExpr(es.Expr, nil)
						if exErr != nil {
							return exErr
						}
						if val != "" && val != "shrUnit{}" {
							e.emitLine("_ = " + val)
						}
						return nil
					}
					val, exErr := e.emitExpr(es.Expr, resType)
					if exErr != nil {
						return exErr
					}
					e.emitLine(fmt.Sprintf("%s = %s", resVar, val))
					return nil
				}
			}
			if stErr := e.emitStmt(st); stErr != nil {
				return stErr
			}
			if e.stmtDiverges(st) {
				return nil
			}
		}
		return nil
	})
	if err != nil {
		return "", err
	}
	e.emitIndented(sub)
	e.emitLine("}")

	if diverges || isUnit {
		return "shrUnit{}", nil
	}
	return resVar, nil
}

func (e *fnEmitter) emitStmt(stmt cst.Stmt) error {
	e.emitLine(fmt.Sprintf("%s.step(%s)", e.ctxVar, formatSpanLiteral(e.filePath(), stmt.NodeSpan())))

	switch s := stmt.(type) {
	case *cst.LetStmt:
		if e.exprDiverges(s.Value) {
			_, err := e.emitExpr(s.Value, nil)
			return err
		}
		letType := e.pe.prog.LetTypes[s]
		if letType == nil {
			letType = e.exprType(s.Value)
		}
		valExpr, err := e.emitExpr(s.Value, letType)
		if err != nil {
			return err
		}
		switch pat := s.Pattern.(type) {
		case *cst.WildcardPattern:
			if valExpr != "" && valExpr != "shrUnit{}" {
				e.emitLine("_ = " + valExpr)
			}
		case *cst.IdentPattern:
			if pat.Name == "" || pat.Name == "_" {
				if valExpr != "" && valExpr != "shrUnit{}" {
					e.emitLine("_ = " + valExpr)
				}
			} else {
				vGo := e.freshLocal(pat.Name)
				if letType != nil {
					e.emitLine(fmt.Sprintf("var %s %s = %s", vGo, e.lowerType(letType), valExpr))
				} else {
					e.emitLine(fmt.Sprintf("%s := %s", vGo, valExpr))
				}
				e.emitLine("_ = " + vGo)
				e.bindLocal(pat.Name, vGo, letType, s.Mutable, false, "")
			}
		default:
			if valExpr != "" {
				e.emitLine("_ = " + valExpr)
			}
		}
		return nil

	case *cst.AssignStmt:
		return e.emitAssignStmt(s)

	case *cst.ReturnStmt:
		return e.emitReturnStmt(s)

	case *cst.WhileStmt:
		return e.emitWhileStmt(s)

	case *cst.ForStmt:
		return e.emitForStmt(s)

	case *cst.AssertStmt:
		if e.exprDiverges(s.Expr) {
			_, err := e.emitExpr(s.Expr, nil)
			return err
		}
		condExpr, err := e.emitExpr(s.Expr, sir.TypeBool)
		if err != nil {
			return err
		}
		sp := formatSpanLiteral(e.filePath(), s.Span)
		e.emitLine(fmt.Sprintf("shrCheckContract(%s, %s, \"assertion failed\")", condExpr, sp))
		return nil

	case *cst.ExprStmt:
		valExpr, err := e.emitExpr(s.Expr, nil)
		if err != nil {
			return err
		}
		if !e.exprDiverges(s.Expr) && valExpr != "" && valExpr != "shrUnit{}" {
			e.emitLine("_ = " + valExpr)
		}
		return nil

	default:
		return fmt.Errorf("codegen: unsupported statement %T", stmt)
	}
}

func (e *fnEmitter) emitReturnStmt(s *cst.ReturnStmt) error {
	if s.Value == nil || e.isUnitRet {
		if s.Value != nil {
			valExpr, err := e.emitExpr(s.Value, nil)
			if err != nil {
				return err
			}
			if e.exprDiverges(s.Value) {
				return nil
			}
			if valExpr != "" && valExpr != "shrUnit{}" {
				e.emitLine("_ = " + valExpr)
			}
		}
		e.emitReturnWithValue("shrUnit{}")
		return nil
	}
	valExpr, err := e.emitExpr(s.Value, e.returnType)
	if err != nil {
		return err
	}
	if e.exprDiverges(s.Value) {
		return nil
	}
	e.emitReturnWithValue(valExpr)
	return nil
}

// -----------------------------------------------------------------------------
// Place Resolution, Read & CoW Write-Back
// -----------------------------------------------------------------------------

type loweredPlaceStep struct {
	isIndex       bool
	goField       string
	indexVar      string
	containerType sir.Type
	resultType    sir.Type
	span          cst.Span
}

type loweredPlace struct {
	isActorState bool
	actorField   string
	rootGoVar    string
	rootIsPtr    bool
	rootType     sir.Type
	finalType    sir.Type
	steps        []loweredPlaceStep
	diverged     bool
}

func (e *fnEmitter) resolvePlace(expr cst.Expr) (*loweredPlace, error) {
	expr = unwrapParens(expr)
	switch n := expr.(type) {
	case *cst.IdentExpr:
		b := e.lookupLocal(n.Name)
		if b == nil {
			return nil, fmt.Errorf("codegen: undefined mutable place %q", n.Name)
		}
		return &loweredPlace{
			rootGoVar: b.goExpr,
			rootIsPtr: b.isPtr,
			rootType:  b.typ,
			finalType: b.typ,
		}, nil

	case *cst.SelfExpr:
		if e.selfBinding == nil {
			return nil, fmt.Errorf("codegen: `self` not in scope for mutable place")
		}
		return &loweredPlace{
			rootGoVar: e.selfBinding.goExpr,
			rootIsPtr: e.selfBinding.isPtr,
			rootType:  e.selfBinding.typ,
			finalType: e.selfBinding.typ,
		}, nil

	case *cst.FieldExpr:
		if _, isSelf := unwrapParens(n.X).(*cst.SelfExpr); isSelf && e.inActorExclusive && e.actorDecl != nil {
			if stInfo := lookupActorStateField(e.actorDecl, n.Field); stInfo != nil {
				return &loweredPlace{
					isActorState: true,
					actorField:   MangleField(n.Field),
					rootType:     stInfo.Type,
					finalType:    stInfo.Type,
				}, nil
			}
		}
		base, err := e.resolvePlace(n.X)
		if err != nil {
			return nil, err
		}
		contType := sir.Prune(base.finalType)
		goField := MangleField(n.Field)
		if nt, ok := contType.(*sir.NamedType); ok && nt != nil {
			goField = mangleStructField(nt.Module, nt.Name, n.Field)
		}
		fType := e.exprType(n)
		base.steps = append(base.steps, loweredPlaceStep{
			isIndex:       false,
			goField:       goField,
			containerType: contType,
			resultType:    fType,
			span:          n.Span,
		})
		base.finalType = fType
		return base, nil

	case *cst.IndexExpr:
		base, err := e.resolvePlace(n.X)
		if err != nil {
			return nil, err
		}
		if base.diverged {
			return base, nil
		}
		if e.exprDiverges(n.Index) {
			for _, st := range base.steps {
				if st.isIndex && st.indexVar != "" {
					e.emitLine("_ = " + st.indexVar)
				}
			}
			if _, idxErr := e.emitExpr(n.Index, nil); idxErr != nil {
				return nil, idxErr
			}
			base.diverged = true
			return base, nil
		}
		idxExpr, err := e.emitExpr(n.Index, nil)
		if err != nil {
			return nil, err
		}
		idxVar := e.freshTemp("_idx")
		e.emitLine(fmt.Sprintf("%s := int64(%s)", idxVar, idxExpr))
		elemType := e.exprType(n)
		base.steps = append(base.steps, loweredPlaceStep{
			isIndex:       true,
			indexVar:      idxVar,
			containerType: sir.Prune(base.finalType),
			resultType:    elemType,
			span:          n.Span,
		})
		base.finalType = elemType
		return base, nil

	default:
		return nil, fmt.Errorf("codegen: expression %T is not a mutable place", expr)
	}
}

func (e *fnEmitter) readPlaceRootExpr(p *loweredPlace) string {
	if p.isActorState {
		return e.actorWorkingVar + "." + p.actorField
	}
	if p.rootIsPtr {
		return "(*" + p.rootGoVar + ")"
	}
	return p.rootGoVar
}

func (e *fnEmitter) readPlaceExpr(p *loweredPlace) string {
	cur := e.readPlaceRootExpr(p)
	for _, st := range p.steps {
		if !st.isIndex {
			cur = cur + "." + st.goField
		} else {
			sp := formatSpanLiteral(e.filePath(), st.span)
			cur = fmt.Sprintf("%s.index(%s, %s)", cur, st.indexVar, sp)
		}
	}
	return cur
}

func (e *fnEmitter) writePlaceExpr(p *loweredPlace, newValExpr string) {
	if len(p.steps) == 0 {
		if p.isActorState {
			e.emitLine(fmt.Sprintf("%s.%s = %s", e.actorWorkingVar, p.actorField, newValExpr))
		} else if p.rootIsPtr {
			e.emitLine(fmt.Sprintf("*%s = %s", p.rootGoVar, newValExpr))
		} else {
			e.emitLine(fmt.Sprintf("%s = %s", p.rootGoVar, newValExpr))
		}
		return
	}

	// Read intermediate containers into temps, then reconstruct CoW chain bottom-up.
	temps := make([]string, len(p.steps))
	temps[0] = e.freshTemp("_pl")
	e.emitLine(fmt.Sprintf("%s := %s", temps[0], e.readPlaceRootExpr(p)))
	for i := 0; i < len(p.steps)-1; i++ {
		st := p.steps[i]
		nextT := e.freshTemp("_pl")
		if !st.isIndex {
			e.emitLine(fmt.Sprintf("%s := %s.%s", nextT, temps[i], st.goField))
		} else {
			sp := formatSpanLiteral(e.filePath(), st.span)
			e.emitLine(fmt.Sprintf("%s := %s.index(%s, %s)", nextT, temps[i], st.indexVar, sp))
		}
		temps[i+1] = nextT
	}

	upd := newValExpr
	for i := len(p.steps) - 1; i >= 0; i-- {
		st := p.steps[i]
		if !st.isIndex {
			e.emitLine(fmt.Sprintf("%s.%s = %s", temps[i], st.goField, upd))
			upd = temps[i]
		} else {
			sp := formatSpanLiteral(e.filePath(), st.span)
			updVar := e.freshTemp("_pu")
			if pt, ok := sir.Prune(st.containerType).(*sir.PrimType); ok && pt.Kind == sir.PrimBytes {
				e.emitLine(fmt.Sprintf("%s := %s.set(%s, %s, %s)", updVar, temps[i], st.indexVar, upd, sp))
			} else {
				e.emitLine(fmt.Sprintf("%s := %s.setIndex(%s, %s, %s)", updVar, temps[i], st.indexVar, upd, sp))
			}
			upd = updVar
		}
	}

	if p.isActorState {
		e.emitLine(fmt.Sprintf("%s.%s = %s", e.actorWorkingVar, p.actorField, upd))
	} else if p.rootIsPtr {
		e.emitLine(fmt.Sprintf("*%s = %s", p.rootGoVar, upd))
	} else {
		e.emitLine(fmt.Sprintf("%s = %s", p.rootGoVar, upd))
	}
}

func (e *fnEmitter) emitAssignStmt(s *cst.AssignStmt) error {
	// P0-6: resolve place (index exprs left-to-right), THEN evaluate rhs,
	// THEN read old place value for `+=`/`-=`, THEN write back.
	place, err := e.resolvePlace(s.Target)
	if err != nil {
		return err
	}
	if place.diverged {
		return nil
	}
	targetType := place.finalType
	if targetType == nil {
		targetType = e.exprType(s.Target)
	}

	if e.exprDiverges(s.Value) {
		for _, st := range place.steps {
			if st.isIndex && st.indexVar != "" {
				e.emitLine("_ = " + st.indexVar)
			}
		}
		_, rhsErr := e.emitExpr(s.Value, nil)
		return rhsErr
	}
	rhsExpr, err := e.emitExpr(s.Value, targetType)
	if err != nil {
		return err
	}
	rhsVar := e.freshTemp("_rhs")
	e.emitLine(fmt.Sprintf("%s := %s", rhsVar, rhsExpr))

	switch s.Op {
	case cst.TokAssign:
		e.writePlaceExpr(place, rhsVar)
		return nil

	case cst.TokPlusAssign, cst.TokMinusAssign:
		curVar := e.freshTemp("_cur")
		e.emitLine(fmt.Sprintf("%s := %s", curVar, e.readPlaceExpr(place)))
		binOp := cst.TokPlus
		if s.Op == cst.TokMinusAssign {
			binOp = cst.TokMinus
		}
		nextExpr, opErr := e.emitCheckedArithExpr(binOp, curVar, rhsVar, targetType, s.Span)
		if opErr != nil {
			return opErr
		}
		e.writePlaceExpr(place, nextExpr)
		return nil

	default:
		return fmt.Errorf("codegen: unsupported assignment operator %s", s.Op.String())
	}
}

// -----------------------------------------------------------------------------
// Expression Lowering (ANF Left-to-Right)
// -----------------------------------------------------------------------------

func (e *fnEmitter) emitExpr(expr cst.Expr, expectedType sir.Type) (string, error) {
	if expr == nil {
		return "shrUnit{}", nil
	}

	rawExpr, rawType, err := e.emitExprRaw(expr, expectedType)
	if err != nil {
		return "", err
	}
	if e.exprDiverges(expr) {
		return rawExpr, nil
	}

	// Concrete -> Effect handler wrapping (Mode B arg / Form-A self-return).
	if rec := e.pe.prog.ExprImpls[expr]; rec != nil {
		wrapped, wrapErr := e.wrapHandlerFromImpl(rec, rawExpr)
		if wrapErr != nil {
			return "", wrapErr
		}
		rawExpr = wrapped
		rawType = rec.Target
	}

	// Representation adaptation if expectedType differs in Go layout (widening, boxing, etc.).
	if expectedType != nil && rawType != nil {
		adapted, adErr := e.adaptValue(rawExpr, rawType, e.fnEnv, expectedType, e.fnEnv)
		if adErr != nil {
			return "", adErr
		}
		rawExpr = adapted
	}
	return rawExpr, nil
}

func (e *fnEmitter) emitExprRaw(expr cst.Expr, expectedType sir.Type) (string, sir.Type, error) {
	actualType := e.exprType(expr)

	// First-class function reference (`foo`, `a.b.foo`, `Box.make`, `Type.from`).
	if fnSig := e.pe.prog.FnRefSigs[expr]; fnSig != nil {
		fnExpr, err := e.emitFnRef(expr, fnSig)
		return fnExpr, actualType, err
	}

	switch n := expr.(type) {
	case *cst.ParenExpr:
		v, err := e.emitExpr(n.Inner, expectedType)
		if err != nil {
			return "", nil, err
		}
		if expectedType != nil {
			return v, expectedType, nil
		}
		return v, actualType, nil

	case *cst.UnitLit:
		return "shrUnit{}", sir.TypeUnit, nil

	case *cst.BoolLit:
		if n.Value {
			return "true", sir.TypeBool, nil
		}
		return "false", sir.TypeBool, nil

	case *cst.IntLit:
		t := actualType
		if t == nil {
			t = expectedType
		}
		lit, err := emitIntLitExpr(n.Raw, false, t)
		return lit, t, err

	case *cst.FloatLit:
		lit, err := e.emitFloatLitExpr(n.Raw, false)
		return lit, sir.TypeFloat64, err

	case *cst.StringLit:
		sExpr, err := e.emitStringLit(n)
		return sExpr, sir.TypeString, err

	case *cst.ListLit:
		lExpr, err := e.emitListLit(n, actualType)
		return lExpr, actualType, err

	case *cst.StructLit:
		sExpr, err := e.emitStructLit(n, actualType)
		return sExpr, actualType, err

	case *cst.IdentExpr:
		idExpr, idType, err := e.emitIdentExpr(n, actualType)
		return idExpr, idType, err

	case *cst.SelfExpr:
		if e.selfBinding == nil {
			return "", nil, fmt.Errorf("codegen: `self` not in scope")
		}
		if e.inOld && e.selfBinding.oldExpr != "" {
			return e.selfBinding.oldExpr, e.selfBinding.typ, nil
		}
		if e.selfBinding.isPtr {
			return "(*" + e.selfBinding.goExpr + ")", e.selfBinding.typ, nil
		}
		return e.selfBinding.goExpr, e.selfBinding.typ, nil

	case *cst.UnaryExpr:
		uExpr, uType, err := e.emitUnaryExpr(n, actualType)
		return uExpr, uType, err

	case *cst.BinaryExpr:
		bExpr, bType, err := e.emitBinaryExpr(n, actualType)
		return bExpr, bType, err

	case *cst.RangeExpr:
		rExpr, err := e.emitRangeExpr(n, actualType)
		return rExpr, actualType, err

	case *cst.IndexExpr:
		iExpr, err := e.emitIndexExpr(n)
		return iExpr, actualType, err

	case *cst.FieldExpr:
		fExpr, fType, err := e.emitFieldExpr(n, actualType)
		return fExpr, fType, err

	case *cst.CallExpr:
		cExpr, cType, err := e.emitCallExpr(n, actualType)
		return cExpr, cType, err

	case *cst.AwaitExpr:
		aExpr, err := e.emitAwaitExpr(n)
		return aExpr, actualType, err

	case *cst.TryExpr:
		tExpr, err := e.emitTryExpr(n)
		return tExpr, actualType, err

	case *cst.BlockExpr:
		target := expectedType
		if target == nil {
			target = actualType
		}
		bExpr, err := e.emitBlockExpr(n, target)
		return bExpr, target, err

	case *cst.IfExpr:
		target := expectedType
		if target == nil {
			target = actualType
		}
		iExpr, err := e.emitIfExpr(n, target)
		return iExpr, target, err

	case *cst.MatchExpr:
		target := expectedType
		if target == nil {
			target = actualType
		}
		mExpr, err := e.emitMatchExpr(n, target)
		return mExpr, target, err

	case *cst.WithExpr:
		target := expectedType
		if target == nil {
			target = actualType
		}
		wExpr, err := e.emitWithExpr(n, target)
		return wExpr, target, err

	case *cst.TaskScopeExpr:
		target := expectedType
		if target == nil {
			target = actualType
		}
		tsExpr, err := e.emitTaskScopeExpr(n, target)
		return tsExpr, target, err

	case *cst.SpawnExpr:
		spExpr, err := e.emitSpawnExpr(n, actualType)
		return spExpr, actualType, err

	case *cst.ClosureExpr:
		cExpr, err := e.emitClosureExpr(n, actualType)
		return cExpr, actualType, err

	case *cst.ReturnExpr:
		if n.Value == nil || e.isUnitRet {
			if n.Value != nil {
				v, err := e.emitExpr(n.Value, nil)
				if err != nil {
					return "", nil, err
				}
				if !e.exprDiverges(n.Value) && v != "" && v != "shrUnit{}" {
					e.emitLine("_ = " + v)
				}
			}
			e.emitReturnWithValue("shrUnit{}")
		} else {
			v, err := e.emitExpr(n.Value, e.returnType)
			if err != nil {
				return "", nil, err
			}
			if !e.exprDiverges(n.Value) {
				e.emitReturnWithValue(v)
			}
		}
		return "shrUnit{}", actualType, nil

	case *cst.QuantifierExpr:
		qExpr, err := e.emitQuantifierExpr(n)
		return qExpr, sir.TypeBool, err

	default:
		return "", nil, fmt.Errorf("codegen: unsupported expression %T", expr)
	}
}

// -----------------------------------------------------------------------------
// Literals, Strings, Lists, Structs, Idents, Fields
// -----------------------------------------------------------------------------

func emitIntLitExpr(raw string, negative bool, targetType sir.Type) (string, error) {
	v, ok := cst.ParseIntLitValue(raw, negative)
	if !ok || v == nil {
		return "", fmt.Errorf("codegen: invalid integer literal %q", raw)
	}
	isI64 := false
	if pt, ok := sir.Prune(targetType).(*sir.PrimType); ok && pt.Kind == sir.PrimInt64 {
		isI64 = true
	}
	if isI64 {
		if !v.IsInt64() {
			return "", fmt.Errorf("codegen: Int64 literal %q out of range", raw)
		}
		return fmt.Sprintf("int64(%d)", v.Int64()), nil
	}
	if v.IsInt64() {
		n := v.Int64()
		if n >= math.MinInt32 && n <= math.MaxInt32 {
			return fmt.Sprintf("int32(%d)", n), nil
		}
		if targetType == nil {
			return fmt.Sprintf("int64(%d)", n), nil
		}
	}
	return "", fmt.Errorf("codegen: Int32 literal %q out of range", raw)
}

func (e *fnEmitter) emitFloatLitExpr(raw string, negative bool) (string, error) {
	clean := strings.ReplaceAll(raw, "_", "")
	if negative {
		clean = "-" + clean
	}
	v, err := strconv.ParseFloat(clean, 64)
	if err != nil {
		return "", fmt.Errorf("codegen: Float64 literal %q: %w", clean, err)
	}
	e.fb.useImport("math")
	bits := math.Float64bits(v)
	return fmt.Sprintf("shrF64(math.Float64frombits(0x%016x))", bits), nil
}

func (e *fnEmitter) emitStringLit(s *cst.StringLit) (string, error) {
	if s.Multiline {
		raw := s.Raw
		if strings.HasPrefix(raw, `"""`) && strings.HasSuffix(raw, `"""`) && len(raw) >= 6 {
			raw = raw[3 : len(raw)-3]
		}
		return strconv.Quote(raw), nil
	}

	raw := s.Raw
	if strings.HasPrefix(raw, `"`) {
		raw = raw[1:]
	}
	if strings.HasSuffix(raw, `"`) {
		raw = raw[:len(raw)-1]
	}

	resolvedInterps := e.pe.prog.ResolvedInterps[s]
	segIdx := 0

	var parts []string
	var litBuf strings.Builder
	flushLit := func() {
		if litBuf.Len() > 0 {
			parts = append(parts, strconv.Quote(litBuf.String()))
			litBuf.Reset()
		}
	}

	for i := 0; i < len(raw); {
		if raw[i] == '\\' {
			r, nextIdx, ok := cst.DecodeStringEscape(raw, i)
			if !ok {
				return "", fmt.Errorf("codegen: invalid string escape in %q", s.Raw)
			}
			litBuf.WriteRune(r)
			i = nextIdx
			continue
		}
		if raw[i] == '$' && i+1 < len(raw) && raw[i+1] == '{' {
			flushLit()
			i += 2
			start := i
			depth := 1
			for i < len(raw) && depth > 0 {
				if raw[i] == '\\' && i+1 < len(raw) {
					i += 2
					continue
				}
				if raw[i] == '{' {
					depth++
				} else if raw[i] == '}' {
					depth--
				}
				i++
			}
			pathText := strings.TrimSpace(raw[start : i-1])
			if segIdx >= len(resolvedInterps) {
				return "", fmt.Errorf("codegen: unresolved string interpolation `${%s}`", pathText)
			}
			seg := resolvedInterps[segIdx]
			segIdx++
			segExpr, err := e.emitStringInterpSeg(seg)
			if err != nil {
				return "", err
			}
			parts = append(parts, segExpr)
			continue
		}
		litBuf.WriteByte(raw[i])
		i++
	}
	flushLit()

	if len(parts) == 0 {
		return `""`, nil
	}
	return strings.Join(parts, " + "), nil
}

func (e *fnEmitter) emitStringInterpSeg(seg sir.InterpSegmentRef) (string, error) {
	var curExpr string
	var curType sir.Type
	fieldStart := 0

	if seg.RootLocal == "self" {
		if len(seg.FieldRefs) > 0 && seg.FieldRefs[0] != nil && seg.FieldRefs[0].Kind == sir.RefActorState && e.inActorExclusive && e.actorDecl != nil {
			stateVar := e.actorWorkingVar
			if e.inOld && e.actorOldStateVar != "" {
				stateVar = e.actorOldStateVar
			}
			curExpr = stateVar + "." + MangleField(seg.FieldRefs[0].Name)
			curType = seg.FieldRefs[0].Type
			fieldStart = 1
		}
		if curExpr == "" {
			if e.selfBinding == nil {
				return "", fmt.Errorf("codegen: `self` not in scope in string interpolation `${%s}`", seg.RawPath)
			}
			if e.inOld && e.selfBinding.oldExpr != "" {
				curExpr = e.selfBinding.oldExpr
			} else if e.selfBinding.isPtr {
				curExpr = "(*" + e.selfBinding.goExpr + ")"
			} else {
				curExpr = e.selfBinding.goExpr
			}
			curType = e.selfBinding.typ
		}
	} else if seg.RootLocal != "" {
		b := e.lookupLocal(seg.RootLocal)
		if b == nil {
			return "", fmt.Errorf("codegen: unresolved identifier %q in string interpolation `${%s}`", seg.RootLocal, seg.RawPath)
		}
		if e.inOld && !b.isEnsuresLocal && b.oldExpr != "" {
			curExpr = b.oldExpr
		} else if b.isPtr {
			curExpr = "(*" + b.goExpr + ")"
		} else {
			curExpr = b.goExpr
		}
		curType = b.typ
	} else if seg.RootConst != nil {
		curExpr = fmt.Sprintf("%s(%s)", mangleGetConst(seg.RootConst.Module, seg.RootConst.Name), e.ctxVar)
		curType = seg.RootConst.Type
	} else {
		return "", fmt.Errorf("codegen: unresolved string interpolation `${%s}`", seg.RawPath)
	}

	for i := fieldStart; i < len(seg.FieldRefs); i++ {
		fref := seg.FieldRefs[i]
		if fref == nil {
			continue
		}
		if fref.Kind == sir.RefActorState {
			stateVar := e.actorWorkingVar
			if e.inOld && e.actorOldStateVar != "" {
				stateVar = e.actorOldStateVar
			}
			curExpr = stateVar + "." + MangleField(fref.Name)
		} else {
			curExpr = curExpr + "." + mangleStructField(fref.Module, fref.TypeName, fref.Name)
		}
		if fref.Type != nil {
			curType = fref.Type
		}
	}

	finalType := seg.FinalType
	if finalType == nil {
		finalType = curType
	}
	resolvedFinal, _ := resolveTypeParam(finalType, e.fnEnv)
	if pt, ok := sir.Prune(resolvedFinal).(*sir.PrimType); ok && pt.Kind == sir.PrimString {
		return curExpr, nil
	}
	return fmt.Sprintf("%s.str(%s)", e.typeRep(finalType), curExpr), nil
}

func (e *fnEmitter) emitListLit(n *cst.ListLit, listType sir.Type) (string, error) {
	var elemType sir.Type
	if lt, ok := sir.IsListType(listType); ok {
		elemType = lt
	}
	elemGo := e.lowerType(elemType)
	if len(n.Elements) == 0 {
		return fmt.Sprintf("shrListNew[%s]()", elemGo), nil
	}
	elemVars := make([]string, 0, len(n.Elements))
	for _, el := range n.Elements {
		if e.exprDiverges(el) {
			for _, prev := range elemVars {
				e.emitLine("_ = " + prev)
			}
			if _, err := e.emitExpr(el, nil); err != nil {
				return "", err
			}
			return "shrUnit{}", nil
		}
		v, err := e.emitExpr(el, elemType)
		if err != nil {
			return "", err
		}
		tv := e.freshTemp("_le")
		e.emitLine(fmt.Sprintf("%s := %s", tv, v))
		elemVars = append(elemVars, tv)
	}
	return fmt.Sprintf("shrListOf[%s](%s)", elemGo, strings.Join(elemVars, ", ")), nil
}

func (e *fnEmitter) emitStructLit(n *cst.StructLit, structType sir.Type) (string, error) {
	nt, ok := sir.Prune(structType).(*sir.NamedType)
	if !ok || nt == nil {
		return "", fmt.Errorf("codegen: struct literal missing NamedType (got %v)", structType)
	}
	td := LookupTypeDecl(e.pe.prog, nt.Module, nt.Name)
	if td == nil && nt.Module == "" {
		td, _ = sir.LookupBuiltinType(nt.Name)
	}
	fieldExpected := make(map[string]sir.Type)
	if td != nil {
		for _, df := range td.Fields {
			if df != nil {
				fieldExpected[df.Name] = substituteDeclTypeParamsLocal(df.Type, td.TypeParams, nt.Args)
			}
		}
	}

	// Evaluate field values in exact AST source order into temps (P0-6).
	valByField := make(map[string]string, len(n.Fields))
	var emittedTemps []string
	for _, fld := range n.Fields {
		if fld == nil {
			continue
		}
		if e.exprDiverges(fld.Value) {
			for _, prev := range emittedTemps {
				e.emitLine("_ = " + prev)
			}
			if _, err := e.emitExpr(fld.Value, nil); err != nil {
				return "", err
			}
			return "shrUnit{}", nil
		}
		v, err := e.emitExpr(fld.Value, fieldExpected[fld.Name])
		if err != nil {
			return "", err
		}
		tv := e.freshTemp("_sf")
		e.emitLine(fmt.Sprintf("%s := %s", tv, v))
		valByField[fld.Name] = tv
		emittedTemps = append(emittedTemps, tv)
	}

	goType := e.lowerType(structType)
	var inits []string
	if td != nil && len(td.Fields) > 0 {
		for _, df := range td.Fields {
			if df == nil {
				continue
			}
			if tv, ok := valByField[df.Name]; ok {
				inits = append(inits, mangleStructField(nt.Module, nt.Name, df.Name)+": "+tv)
			}
		}
	} else {
		for _, fld := range n.Fields {
			if fld != nil {
				inits = append(inits, mangleStructField(nt.Module, nt.Name, fld.Name)+": "+valByField[fld.Name])
			}
		}
	}
	return fmt.Sprintf("%s{%s}", goType, strings.Join(inits, ", ")), nil
}

func (e *fnEmitter) emitIdentExpr(n *cst.IdentExpr, actualType sir.Type) (string, sir.Type, error) {
	if ref := e.pe.prog.ResolvedRefs[n]; ref != nil {
		switch ref.Kind {
		case sir.RefConst:
			ct := ref.Type
			if ct == nil {
				ct = actualType
			}
			return fmt.Sprintf("%s(%s)", mangleGetConst(ref.Module, ref.Name), e.ctxVar), ct, nil
		case sir.RefEnumUnit:
			if ref.Module == "" && ref.TypeName == "Option" && ref.Name == "None" {
				if inner, ok := sir.IsOptionType(actualType); ok {
					return fmt.Sprintf("shrNone[%s]()", e.lowerType(inner)), actualType, nil
				}
				return "shrNone[shrUnit]()", actualType, nil
			}
			if td := LookupTypeDecl(e.pe.prog, ref.Module, ref.TypeName); td != nil && td.Kind == sir.SymEnum {
				for k, vr := range td.Variants {
					if vr != nil && vr.Name == ref.Name && len(vr.Payload) == 0 {
						return fmt.Sprintf("%s{tag: %d}", e.lowerType(actualType), k), actualType, nil
					}
				}
			}
		case sir.RefActorCtorParam:
			// Actor constructor parameters are bound in lexical scope; fall through.
		}
	}

	// Lexical local binding.
	if b := e.lookupLocal(n.Name); b != nil {
		if e.inOld && !b.isEnsuresLocal && b.oldExpr != "" {
			return b.oldExpr, b.typ, nil
		}
		if b.isPtr {
			return "(*" + b.goExpr + ")", b.typ, nil
		}
		return b.goExpr, b.typ, nil
	}

	return "", nil, fmt.Errorf("codegen: unresolved identifier %q", n.Name)
}

func (e *fnEmitter) emitFieldExpr(n *cst.FieldExpr, actualType sir.Type) (string, sir.Type, error) {
	if ref := e.pe.prog.ResolvedRefs[n]; ref != nil {
		switch ref.Kind {
		case sir.RefConst:
			ct := ref.Type
			if ct == nil {
				ct = actualType
			}
			return fmt.Sprintf("%s(%s)", mangleGetConst(ref.Module, ref.Name), e.ctxVar), ct, nil
		case sir.RefEnumUnit:
			if ref.Module == "" && ref.TypeName == "Option" && ref.Name == "None" {
				if inner, isOpt := sir.IsOptionType(actualType); isOpt {
					return fmt.Sprintf("shrNone[%s]()", e.lowerType(inner)), actualType, nil
				}
				return "shrNone[shrUnit]()", actualType, nil
			}
			if td := LookupTypeDecl(e.pe.prog, ref.Module, ref.TypeName); td != nil && td.Kind == sir.SymEnum {
				for k, vr := range td.Variants {
					if vr != nil && vr.Name == ref.Name && len(vr.Payload) == 0 {
						return fmt.Sprintf("%s{tag: %d}", e.lowerType(actualType), k), actualType, nil
					}
				}
			}
			return "", nil, fmt.Errorf("codegen: enum unit variant `%s.%s` not found", ref.TypeName, ref.Name)
		case sir.RefActorState:
			if e.inActorExclusive && e.actorDecl != nil {
				stateVar := e.actorWorkingVar
				if e.inOld && e.actorOldStateVar != "" {
					stateVar = e.actorOldStateVar
				}
				return stateVar + "." + MangleField(ref.Name), actualType, nil
			}
		case sir.RefStructField:
			if e.exprDiverges(n.X) {
				if _, err := e.emitExpr(n.X, nil); err != nil {
					return "", nil, err
				}
				return "shrUnit{}", actualType, nil
			}
			xExpr, err := e.emitExpr(n.X, nil)
			if err != nil {
				return "", nil, err
			}
			return xExpr + "." + mangleStructField(ref.Module, ref.TypeName, ref.Name), actualType, nil
		}
	}

	// Actor `self.<state>` access inside `@exclusive`, state init, or invariant.
	if _, isSelf := unwrapParens(n.X).(*cst.SelfExpr); isSelf && e.inActorExclusive && e.actorDecl != nil {
		if st := lookupActorStateField(e.actorDecl, n.Field); st != nil {
			stateVar := e.actorWorkingVar
			if e.inOld && e.actorOldStateVar != "" {
				stateVar = e.actorOldStateVar
			}
			return stateVar + "." + MangleField(n.Field), actualType, nil
		}
	}

	// Value field access.
	if e.exprDiverges(n.X) {
		if _, err := e.emitExpr(n.X, nil); err != nil {
			return "", nil, err
		}
		return "shrUnit{}", actualType, nil
	}
	xExpr, err := e.emitExpr(n.X, nil)
	if err != nil {
		return "", nil, err
	}
	xType := sir.Prune(e.exprType(n.X))
	if nt, ok := xType.(*sir.NamedType); ok && nt != nil {
		td := LookupTypeDecl(e.pe.prog, nt.Module, nt.Name)
		if td != nil && td.Kind == sir.SymActor {
			if cp := lookupActorCtorParam(td, n.Field); cp != nil {
				return xExpr + ".ctor." + MangleField(n.Field), actualType, nil
			}
		}
		return xExpr + "." + mangleStructField(nt.Module, nt.Name, n.Field), actualType, nil
	}
	return xExpr + "." + MangleField(n.Field), actualType, nil
}

// -----------------------------------------------------------------------------
// Unary, Binary, Range, Index, Await, Try
// -----------------------------------------------------------------------------

func (e *fnEmitter) emitUnaryExpr(n *cst.UnaryExpr, actualType sir.Type) (string, sir.Type, error) {
	if n.Op == cst.TokMinus {
		if intLit, ok := n.Operand.(*cst.IntLit); ok {
			t := actualType
			if t == nil {
				t = e.exprType(intLit)
			}
			lit, err := emitIntLitExpr(intLit.Raw, true, t)
			return lit, t, err
		}
		if fltLit, ok := unwrapParens(n.Operand).(*cst.FloatLit); ok {
			lit, err := e.emitFloatLitExpr(fltLit.Raw, true)
			return lit, sir.TypeFloat64, err
		}
	}

	if e.exprDiverges(n.Operand) {
		if _, err := e.emitExpr(n.Operand, nil); err != nil {
			return "", nil, err
		}
		return "shrUnit{}", actualType, nil
	}
	opExpr, err := e.emitExpr(n.Operand, nil)
	if err != nil {
		return "", nil, err
	}
	opVar := e.freshTemp("_un")
	e.emitLine(fmt.Sprintf("%s := %s", opVar, opExpr))

	switch n.Op {
	case cst.TokBang:
		return fmt.Sprintf("(!%s)", opVar), sir.TypeBool, nil
	case cst.TokMinus:
		sp := formatSpanLiteral(e.filePath(), n.Span)
		if pt, ok := sir.Prune(actualType).(*sir.PrimType); ok {
			switch pt.Kind {
			case sir.PrimInt32:
				return fmt.Sprintf("shrNegI32(%s, %s)", opVar, sp), sir.TypeInt32, nil
			case sir.PrimInt64:
				return fmt.Sprintf("shrNegI64(%s, %s)", opVar, sp), sir.TypeInt64, nil
			case sir.PrimFloat64:
				return fmt.Sprintf("float64(-%s)", opVar), sir.TypeFloat64, nil
			}
		}
		return fmt.Sprintf("shrNegI32(%s, %s)", opVar, sp), actualType, nil
	default:
		return "", nil, fmt.Errorf("codegen: unsupported unary operator %s", n.Op.String())
	}
}

func (e *fnEmitter) emitBinaryExpr(n *cst.BinaryExpr, actualType sir.Type) (string, sir.Type, error) {
	// Short-circuiting logical operators (`implies`, `&&`, `||`).
	if (n.Op == cst.TokIdent && n.OpText == "implies") || n.Op == cst.TokAnd || n.Op == cst.TokOr {
		if e.exprDiverges(n.Left) {
			if _, err := e.emitExpr(n.Left, nil); err != nil {
				return "", nil, err
			}
			return "shrUnit{}", sir.TypeBool, nil
		}
		lExpr, err := e.emitExpr(n.Left, sir.TypeBool)
		if err != nil {
			return "", nil, err
		}
		resVar := e.freshTemp("_sc")
		emitRight := func() error {
			if e.exprDiverges(n.Right) {
				_, rErr := e.emitExpr(n.Right, nil)
				return rErr
			}
			rExpr, rErr := e.emitExpr(n.Right, sir.TypeBool)
			if rErr != nil {
				return rErr
			}
			e.emitLine(fmt.Sprintf("%s = %s", resVar, rExpr))
			return nil
		}
		switch {
		case n.Op == cst.TokAnd:
			e.emitLine(fmt.Sprintf("%s := %s", resVar, lExpr))
			e.emitLine(fmt.Sprintf("if %s {", resVar))
			sub, subErr := e.captureSubStmts(emitRight)
			if subErr != nil {
				return "", nil, subErr
			}
			e.emitIndented(sub)
			e.emitLine("}")
		case n.Op == cst.TokOr:
			e.emitLine(fmt.Sprintf("%s := %s", resVar, lExpr))
			e.emitLine(fmt.Sprintf("if !%s {", resVar))
			sub, subErr := e.captureSubStmts(emitRight)
			if subErr != nil {
				return "", nil, subErr
			}
			e.emitIndented(sub)
			e.emitLine("}")
		default: // implies: !lhs || rhs
			e.emitLine(fmt.Sprintf("%s := true", resVar))
			e.emitLine(fmt.Sprintf("if %s {", lExpr))
			sub, subErr := e.captureSubStmts(emitRight)
			if subErr != nil {
				return "", nil, subErr
			}
			e.emitIndented(sub)
			e.emitLine("}")
		}
		return resVar, sir.TypeBool, nil
	}

	// ANF left-to-right spill of lhs and rhs.
	if e.exprDiverges(n.Left) {
		if _, err := e.emitExpr(n.Left, nil); err != nil {
			return "", nil, err
		}
		return "shrUnit{}", actualType, nil
	}
	lType := sir.Prune(e.exprType(n.Left))
	lExpr, err := e.emitExpr(n.Left, nil)
	if err != nil {
		return "", nil, err
	}
	lVar := e.freshTemp("_lhs")
	e.emitLine(fmt.Sprintf("%s := %s", lVar, lExpr))

	if e.exprDiverges(n.Right) {
		e.emitLine("_ = " + lVar)
		if _, err := e.emitExpr(n.Right, nil); err != nil {
			return "", nil, err
		}
		return "shrUnit{}", actualType, nil
	}
	rExpr, err := e.emitExpr(n.Right, nil)
	if err != nil {
		return "", nil, err
	}
	rVar := e.freshTemp("_rhs")
	e.emitLine(fmt.Sprintf("%s := %s", rVar, rExpr))

	switch n.Op {
	case cst.TokEq, cst.TokNeq:
		if pt, ok := lType.(*sir.PrimType); ok && pt.Kind == sir.PrimFloat64 {
			if n.Op == cst.TokEq {
				return fmt.Sprintf("(%s == %s)", lVar, rVar), sir.TypeBool, nil
			}
			return fmt.Sprintf("(%s != %s)", lVar, rVar), sir.TypeBool, nil
		}
		eqExpr := fmt.Sprintf("%s.eq(%s, %s)", e.typeRep(lType), lVar, rVar)
		if n.Op == cst.TokNeq {
			return "!(" + eqExpr + ")", sir.TypeBool, nil
		}
		return eqExpr, sir.TypeBool, nil

	case cst.TokLt, cst.TokLe, cst.TokGt, cst.TokGe:
		if pt, ok := lType.(*sir.PrimType); ok && pt.Kind == sir.PrimFloat64 {
			opStr := map[cst.TokenKind]string{
				cst.TokLt: "<",
				cst.TokLe: "<=",
				cst.TokGt: ">",
				cst.TokGe: ">=",
			}[n.Op]
			return fmt.Sprintf("(%s %s %s)", lVar, opStr, rVar), sir.TypeBool, nil
		}
		cmpCall := fmt.Sprintf("%s.cmp(%s, %s)", e.typeRep(lType), lVar, rVar)
		switch n.Op {
		case cst.TokLt:
			return fmt.Sprintf("(%s < 0)", cmpCall), sir.TypeBool, nil
		case cst.TokLe:
			return fmt.Sprintf("(%s <= 0)", cmpCall), sir.TypeBool, nil
		case cst.TokGt:
			return fmt.Sprintf("(%s > 0)", cmpCall), sir.TypeBool, nil
		case cst.TokGe:
			return fmt.Sprintf("(%s >= 0)", cmpCall), sir.TypeBool, nil
		}

	case cst.TokPlus, cst.TokMinus, cst.TokStar, cst.TokSlash, cst.TokPercent:
		res, opErr := e.emitCheckedArithExpr(n.Op, lVar, rVar, actualType, n.Span)
		return res, actualType, opErr
	}

	return "", nil, fmt.Errorf("codegen: unsupported binary operator %s", n.Op.String())
}

func (e *fnEmitter) emitCheckedArithExpr(op cst.TokenKind, lVar, rVar string, typ sir.Type, span cst.Span) (string, error) {
	sp := formatSpanLiteral(e.filePath(), span)
	pt, ok := sir.Prune(typ).(*sir.PrimType)
	if !ok {
		return "", fmt.Errorf("codegen: arithmetic operator on non-primitive type %v", typ)
	}
	switch pt.Kind {
	case sir.PrimInt32:
		switch op {
		case cst.TokPlus:
			return fmt.Sprintf("shrAddI32(%s, %s, %s)", lVar, rVar, sp), nil
		case cst.TokMinus:
			return fmt.Sprintf("shrSubI32(%s, %s, %s)", lVar, rVar, sp), nil
		case cst.TokStar:
			return fmt.Sprintf("shrMulI32(%s, %s, %s)", lVar, rVar, sp), nil
		case cst.TokSlash:
			return fmt.Sprintf("shrDivI32(%s, %s, %s)", lVar, rVar, sp), nil
		case cst.TokPercent:
			return fmt.Sprintf("shrModI32(%s, %s, %s)", lVar, rVar, sp), nil
		}
	case sir.PrimInt64:
		switch op {
		case cst.TokPlus:
			return fmt.Sprintf("shrAddI64(%s, %s, %s)", lVar, rVar, sp), nil
		case cst.TokMinus:
			return fmt.Sprintf("shrSubI64(%s, %s, %s)", lVar, rVar, sp), nil
		case cst.TokStar:
			return fmt.Sprintf("shrMulI64(%s, %s, %s)", lVar, rVar, sp), nil
		case cst.TokSlash:
			return fmt.Sprintf("shrDivI64(%s, %s, %s)", lVar, rVar, sp), nil
		case cst.TokPercent:
			return fmt.Sprintf("shrModI64(%s, %s, %s)", lVar, rVar, sp), nil
		}
	case sir.PrimFloat64:
		// Explicit `float64(...)` prevents FMA contraction per P0-7!
		switch op {
		case cst.TokPlus:
			return fmt.Sprintf("float64(%s + %s)", lVar, rVar), nil
		case cst.TokMinus:
			return fmt.Sprintf("float64(%s - %s)", lVar, rVar), nil
		case cst.TokStar:
			return fmt.Sprintf("float64(%s * %s)", lVar, rVar), nil
		case cst.TokSlash:
			return fmt.Sprintf("float64(%s / %s)", lVar, rVar), nil
		}
	}
	return "", fmt.Errorf("codegen: unsupported arithmetic op %s on %s", op.String(), pt.Kind.String())
}

func (e *fnEmitter) emitRangeExpr(n *cst.RangeExpr, rangeType sir.Type) (string, error) {
	if e.exprDiverges(n.Start) {
		_, err := e.emitExpr(n.Start, nil)
		return "shrUnit{}", err
	}
	sExpr, err := e.emitExpr(n.Start, nil)
	if err != nil {
		return "", err
	}
	sVar := e.freshTemp("_rs")
	e.emitLine(fmt.Sprintf("%s := %s", sVar, sExpr))

	if e.exprDiverges(n.End) {
		e.emitLine("_ = " + sVar)
		_, err := e.emitExpr(n.End, nil)
		return "shrUnit{}", err
	}
	eExpr, err := e.emitExpr(n.End, nil)
	if err != nil {
		return "", err
	}
	eVar := e.freshTemp("_re")
	e.emitLine(fmt.Sprintf("%s := %s", eVar, eExpr))

	if elemT, isR := sir.IsRangeType(rangeType); isR {
		if pt, ok := sir.Prune(elemT).(*sir.PrimType); ok && pt.Kind == sir.PrimInt64 {
			return fmt.Sprintf("shrRangeI64{start: %s, end: %s}", sVar, eVar), nil
		}
	}
	return fmt.Sprintf("shrRangeI32{start: %s, end: %s}", sVar, eVar), nil
}

func (e *fnEmitter) emitIndexExpr(n *cst.IndexExpr) (string, error) {
	if e.exprDiverges(n.X) {
		_, err := e.emitExpr(n.X, nil)
		return "shrUnit{}", err
	}
	xExpr, err := e.emitExpr(n.X, nil)
	if err != nil {
		return "", err
	}
	xVar := e.freshTemp("_ix")
	e.emitLine(fmt.Sprintf("%s := %s", xVar, xExpr))

	if e.exprDiverges(n.Index) {
		e.emitLine("_ = " + xVar)
		_, err := e.emitExpr(n.Index, nil)
		return "shrUnit{}", err
	}
	iExpr, err := e.emitExpr(n.Index, nil)
	if err != nil {
		return "", err
	}
	iVar := e.freshTemp("_ii")
	e.emitLine(fmt.Sprintf("%s := int64(%s)", iVar, iExpr))

	sp := formatSpanLiteral(e.filePath(), n.Span)
	return fmt.Sprintf("%s.index(%s, %s)", xVar, iVar, sp), nil
}

func (e *fnEmitter) emitAwaitExpr(n *cst.AwaitExpr) (string, error) {
	if e.exprDiverges(n.X) {
		_, err := e.emitExpr(n.X, nil)
		return "shrUnit{}", err
	}
	xExpr, err := e.emitExpr(n.X, nil)
	if err != nil {
		return "", err
	}
	sp := formatSpanLiteral(e.filePath(), n.Span)
	if _, isTask := sir.IsTaskType(e.exprType(n.X)); isTask {
		return fmt.Sprintf("shrAwaitTask(%s, %s, %s)", e.ctxVar, xExpr, sp), nil
	}
	// Sync suspending call: already evaluated, poll step/cancel.
	tv := e.freshTemp("_aw")
	e.emitLine(fmt.Sprintf("%s := %s", tv, xExpr))
	e.emitLine(fmt.Sprintf("%s.step(%s)", e.ctxVar, sp))
	return tv, nil
}

func (e *fnEmitter) emitTryExpr(n *cst.TryExpr) (string, error) {
	if e.exprDiverges(n.X) {
		_, err := e.emitExpr(n.X, nil)
		return "shrUnit{}", err
	}
	xExpr, err := e.emitExpr(n.X, nil)
	if err != nil {
		return "", err
	}
	tv := e.freshTemp("_try")
	e.emitLine(fmt.Sprintf("%s := %s", tv, xExpr))

	xType := sir.Prune(e.exprType(n.X))
	if _, actualErr, isRes := sir.IsResultType(xType); isRes {
		retOk, retErr, isRetRes := sir.IsResultType(e.returnType)
		if !isRetRes {
			return "", fmt.Errorf("codegen: `?` on Result used in non-Result return type %v", e.returnType)
		}
		e.emitLine(fmt.Sprintf("if !%s.isOk {", tv))
		sub, subErr := e.captureSubStmts(func() error {
			errVal, adErr := e.adaptValue(tv+".errVal()", actualErr, e.fnEnv, retErr, e.fnEnv)
			if adErr != nil {
				return adErr
			}
			e.emitReturnWithValue(fmt.Sprintf("shrErr[%s, %s](%s)", e.lowerType(retOk), e.lowerType(retErr), errVal))
			return nil
		})
		if subErr != nil {
			return "", subErr
		}
		e.emitIndented(sub)
		e.emitLine("}")
		return tv + ".okVal()", nil
	}

	if _, isOpt := sir.IsOptionType(xType); isOpt {
		retInner, isRetOpt := sir.IsOptionType(e.returnType)
		if !isRetOpt {
			return "", fmt.Errorf("codegen: `?` on Option used in non-Option return type %v", e.returnType)
		}
		e.emitLine(fmt.Sprintf("if %s.val == nil {", tv))
		sub, subErr := e.captureSubStmts(func() error {
			e.emitReturnWithValue(fmt.Sprintf("shrNone[%s]()", e.lowerType(retInner)))
			return nil
		})
		if subErr != nil {
			return "", subErr
		}
		e.emitIndented(sub)
		e.emitLine("}")
		return "(*" + tv + ".val)", nil
	}

	return "", fmt.Errorf("codegen: `?` requires Result or Option (got %v)", xType)
}

// -----------------------------------------------------------------------------
// Control Flow: `if`, `match`, `with`, `task scope`, `spawn`, `ClosureExpr`
// -----------------------------------------------------------------------------

func (e *fnEmitter) emitIfExpr(n *cst.IfExpr, targetType sir.Type) (string, error) {
	if e.exprDiverges(n.Cond) {
		_, err := e.emitExpr(n.Cond, nil)
		return "shrUnit{}", err
	}
	condExpr, err := e.emitExpr(n.Cond, sir.TypeBool)
	if err != nil {
		return "", err
	}

	diverges := e.exprDiverges(n)
	isUnit := n.Else == nil || isPrimUnit(targetType)
	var resVar string
	if !diverges && !isUnit {
		resVar = e.freshTemp("_if")
		e.emitLine(fmt.Sprintf("var %s %s", resVar, e.lowerType(targetType)))
	}

	e.emitLine(fmt.Sprintf("if %s {", condExpr))
	thenStmts, err := e.captureSubStmts(func() error {
		if e.exprDiverges(n.Then) {
			_, tErr := e.emitBlockExpr(n.Then, nil)
			return tErr
		}
		if isUnit {
			v, tErr := e.emitBlockExpr(n.Then, sir.TypeUnit)
			if tErr != nil {
				return tErr
			}
			if v != "" && v != "shrUnit{}" {
				e.emitLine("_ = " + v)
			}
			return nil
		}
		v, tErr := e.emitBlockExpr(n.Then, targetType)
		if tErr != nil {
			return tErr
		}
		e.emitLine(fmt.Sprintf("%s = %s", resVar, v))
		return nil
	})
	if err != nil {
		return "", err
	}
	e.emitIndented(thenStmts)

	if n.Else != nil {
		e.emitLine("} else {")
		elseStmts, err := e.captureSubStmts(func() error {
			if e.exprDiverges(n.Else) {
				_, eErr := e.emitExpr(n.Else, nil)
				return eErr
			}
			if isUnit {
				v, eErr := e.emitExpr(n.Else, nil)
				if eErr != nil {
					return eErr
				}
				if v != "" && v != "shrUnit{}" {
					e.emitLine("_ = " + v)
				}
				return nil
			}
			v, eErr := e.emitExpr(n.Else, targetType)
			if eErr != nil {
				return eErr
			}
			e.emitLine(fmt.Sprintf("%s = %s", resVar, v))
			return nil
		})
		if err != nil {
			return "", err
		}
		e.emitIndented(elseStmts)
	}
	e.emitLine("}")

	if diverges || isUnit {
		return "shrUnit{}", nil
	}
	return resVar, nil
}

func (e *fnEmitter) emitMatchExpr(n *cst.MatchExpr, targetType sir.Type) (string, error) {
	if e.exprDiverges(n.Scrutinee) {
		_, err := e.emitExpr(n.Scrutinee, nil)
		return "shrUnit{}", err
	}
	scrutExpr, err := e.emitExpr(n.Scrutinee, nil)
	if err != nil {
		return "", err
	}
	scrutVar := e.freshTemp("_scrut")
	scrutType := sir.Prune(e.exprType(n.Scrutinee))
	e.emitLine(fmt.Sprintf("%s := %s", scrutVar, scrutExpr))
	e.emitLine("_ = " + scrutVar)

	diverges := e.exprDiverges(n)
	isUnit := isPrimUnit(targetType)
	var resVar string
	if !diverges && !isUnit {
		resVar = e.freshTemp("_mres")
		e.emitLine(fmt.Sprintf("var %s %s", resVar, e.lowerType(targetType)))
	}

	matchedVar := e.freshTemp("_matched")
	e.emitLine(fmt.Sprintf("%s := false", matchedVar))

	for _, arm := range n.Arms {
		if arm == nil || len(arm.Patterns) == 0 {
			continue
		}
		e.emitLine(fmt.Sprintf("if !%s {", matchedVar))
		armStmts, armErr := e.captureSubStmts(func() error {
			if len(arm.Patterns) == 1 {
				return e.emitSinglePatternArm(arm.Patterns[0], scrutVar, scrutType, arm.Body, matchedVar, resVar, diverges, isUnit, targetType)
			}
			// OR-pattern arm (`p1 | p2 => body`): test each alternative pattern
			// and bind any shared variables into arm-scoped Go locals.
			type orAlt struct {
				cond  string
				binds []patternBind
			}
			var alts []orAlt
			for _, pat := range arm.Patterns {
				if pat == nil {
					continue
				}
				cond, binds, cErr := e.buildPatternTest(pat, scrutVar, scrutType)
				if cErr != nil {
					return cErr
				}
				alts = append(alts, orAlt{cond: cond, binds: binds})
			}

			type orDeclBind struct {
				name  string
				goVar string
				typ   sir.Type
			}
			var declBinds []orDeclBind
			bindByName := make(map[string]*orDeclBind)
			if len(alts) > 0 {
				for _, b := range alts[0].binds {
					if _, exists := bindByName[b.name]; exists {
						continue
					}
					vGo := e.freshLocal(b.name)
					e.emitLine(fmt.Sprintf("var %s %s", vGo, e.lowerType(b.typ)))
					e.emitLine("_ = " + vGo)
					declBinds = append(declBinds, orDeclBind{name: b.name, goVar: vGo, typ: b.typ})
					bindByName[b.name] = &declBinds[len(declBinds)-1]
				}
			}

			orHit := e.freshTemp("_orHit")
			e.emitLine(fmt.Sprintf("%s := false", orHit))
			for _, alt := range alts {
				e.emitLine(fmt.Sprintf("if !%s {", orHit))
				checkStmts, pErr := e.captureSubStmts(func() error {
					e.emitLine(fmt.Sprintf("if %s {", alt.cond))
					assignStmts, aErr := e.captureSubStmts(func() error {
						e.emitLine(fmt.Sprintf("%s = true", orHit))
						for _, b := range alt.binds {
							if db, ok := bindByName[b.name]; ok {
								valExpr, adErr := e.adaptValue(b.valExpr, b.typ, e.fnEnv, db.typ, e.fnEnv)
								if adErr != nil {
									return adErr
								}
								e.emitLine(fmt.Sprintf("%s = %s", db.goVar, valExpr))
							}
						}
						return nil
					})
					if aErr != nil {
						return aErr
					}
					e.emitIndented(assignStmts)
					e.emitLine("}")
					return nil
				})
				if pErr != nil {
					return pErr
				}
				e.emitIndented(checkStmts)
				e.emitLine("}")
			}
			e.emitLine(fmt.Sprintf("if %s {", orHit))
			bodyStmts, bErr := e.captureSubStmts(func() error {
				e.emitLine(fmt.Sprintf("%s = true", matchedVar))
				e.pushScope()
				defer e.popScope()
				for _, db := range declBinds {
					e.bindLocal(db.name, db.goVar, db.typ, false, false, "")
				}
				return e.emitMatchArmBody(arm.Body, resVar, diverges, isUnit, targetType)
			})
			if bErr != nil {
				return bErr
			}
			e.emitIndented(bodyStmts)
			e.emitLine("}")
			return nil
		})
		if armErr != nil {
			return "", armErr
		}
		e.emitIndented(armStmts)
		e.emitLine("}")
	}

	sp := formatSpanLiteral(e.filePath(), n.Span)
	e.emitLine(fmt.Sprintf("if !%s {\n\tshrThrow(shrTrapRuntime, %s, \"non-exhaustive match at runtime\")\n}", matchedVar, sp))

	if diverges || isUnit {
		return "shrUnit{}", nil
	}
	return resVar, nil
}

type patternBind struct {
	name    string
	valExpr string
	typ     sir.Type
}

func (e *fnEmitter) emitSinglePatternArm(
	pat cst.Pattern,
	scrutVar string,
	scrutType sir.Type,
	body cst.Expr,
	matchedVar, resVar string,
	diverges, isUnit bool,
	targetType sir.Type,
) error {
	cond, binds, err := e.buildPatternTest(pat, scrutVar, scrutType)
	if err != nil {
		return err
	}
	e.emitLine(fmt.Sprintf("if %s {", cond))
	sub, err := e.captureSubStmts(func() error {
		e.emitLine(fmt.Sprintf("%s = true", matchedVar))
		e.pushScope()
		defer e.popScope()
		for _, b := range binds {
			vGo := e.freshLocal(b.name)
			e.emitLine(fmt.Sprintf("%s := %s", vGo, b.valExpr))
			e.emitLine("_ = " + vGo)
			e.bindLocal(b.name, vGo, b.typ, false, false, "")
		}
		return e.emitMatchArmBody(body, resVar, diverges, isUnit, targetType)
	})
	if err != nil {
		return err
	}
	e.emitIndented(sub)
	e.emitLine("}")
	return nil
}

func (e *fnEmitter) emitMatchArmBody(body cst.Expr, resVar string, diverges, isUnit bool, targetType sir.Type) error {
	if diverges || e.exprDiverges(body) {
		_, err := e.emitExpr(body, nil)
		return err
	}
	if isUnit {
		v, err := e.emitExpr(body, nil)
		if err != nil {
			return err
		}
		if v != "" && v != "shrUnit{}" {
			e.emitLine("_ = " + v)
		}
		return nil
	}
	v, err := e.emitExpr(body, targetType)
	if err != nil {
		return err
	}
	e.emitLine(fmt.Sprintf("%s = %s", resVar, v))
	return nil
}

func (e *fnEmitter) buildPatternTest(pat cst.Pattern, valExpr string, valType sir.Type) (string, []patternBind, error) {
	valType = sir.Prune(valType)
	switch p := pat.(type) {
	case *cst.WildcardPattern:
		return "true", nil, nil

	case *cst.IdentPattern:
		if isASCIIUpperStart(p.Name) {
			return e.buildVariantPatternTest([]string{p.Name}, nil, valExpr, valType)
		}
		if p.Name == "" || p.Name == "_" {
			return "true", nil, nil
		}
		return "true", []patternBind{{name: p.Name, valExpr: valExpr, typ: valType}}, nil

	case *cst.LiteralPattern:
		litExpr, err := e.emitPatternLit(p, valType)
		if err != nil {
			return "", nil, err
		}
		if pt, ok := valType.(*sir.PrimType); ok && pt.Kind == sir.PrimFloat64 {
			return fmt.Sprintf("(%s == %s)", valExpr, litExpr), nil, nil
		}
		return fmt.Sprintf("%s.eq(%s, %s)", e.typeRep(valType), valExpr, litExpr), nil, nil

	case *cst.VariantPattern:
		return e.buildVariantPatternTest(p.Path, p.Args, valExpr, valType)

	default:
		return "", nil, fmt.Errorf("codegen: unsupported pattern %T", pat)
	}
}

func (e *fnEmitter) buildVariantPatternTest(path []string, args []cst.Pattern, valExpr string, valType sir.Type) (string, []patternBind, error) {
	if len(path) == 0 {
		return "false", nil, nil
	}
	variantName := path[len(path)-1]

	// Option<T>
	if innerT, isOpt := sir.IsOptionType(valType); isOpt {
		switch variantName {
		case "None":
			return fmt.Sprintf("(%s.val == nil)", valExpr), nil, nil
		case "Some":
			cond := fmt.Sprintf("(%s.val != nil)", valExpr)
			if len(args) == 1 {
				subCond, binds, err := e.buildPatternTest(args[0], "(*"+valExpr+".val)", innerT)
				if err != nil {
					return "", nil, err
				}
				if subCond != "true" {
					cond = fmt.Sprintf("(%s && %s)", cond, subCond)
				}
				return cond, binds, nil
			}
			return cond, nil, nil
		}
	}

	// Result<T, E>
	if okT, errT, isRes := sir.IsResultType(valType); isRes {
		switch variantName {
		case "Ok":
			cond := fmt.Sprintf("(%s.isOk)", valExpr)
			if len(args) == 1 {
				subCond, binds, err := e.buildPatternTest(args[0], valExpr+".okVal()", okT)
				if err != nil {
					return "", nil, err
				}
				if subCond != "true" {
					cond = fmt.Sprintf("(%s && %s)", cond, subCond)
				}
				return cond, binds, nil
			}
			return cond, nil, nil
		case "Err":
			cond := fmt.Sprintf("(!%s.isOk)", valExpr)
			if len(args) == 1 {
				subCond, binds, err := e.buildPatternTest(args[0], valExpr+".errVal()", errT)
				if err != nil {
					return "", nil, err
				}
				if subCond != "true" {
					cond = fmt.Sprintf("(%s && %s)", cond, subCond)
				}
				return cond, binds, nil
			}
			return cond, nil, nil
		}
	}

	// User-defined nominal enum.
	nt, ok := valType.(*sir.NamedType)
	if !ok || nt == nil {
		return "", nil, fmt.Errorf("codegen: variant pattern %q against non-enum type %v", variantName, valType)
	}
	td := LookupTypeDecl(e.pe.prog, nt.Module, nt.Name)
	if td == nil {
		return "", nil, fmt.Errorf("codegen: enum %s.%s not found", nt.Module, nt.Name)
	}
	varIdx := -1
	var vr *sir.VariantInfo
	for k, cand := range td.Variants {
		if cand != nil && cand.Name == variantName {
			varIdx = k
			vr = cand
			break
		}
	}
	if varIdx < 0 || vr == nil {
		return "", nil, fmt.Errorf("codegen: enum %s has no variant %q", td.Name, variantName)
	}

	conds := []string{fmt.Sprintf("(%s.tag == %d)", valExpr, varIdx)}
	if len(vr.Payload) > 0 {
		vf := EnumVariantFieldName(varIdx)
		conds = append(conds, fmt.Sprintf("(%s.%s != nil)", valExpr, vf))
		var allBinds []patternBind
		for i, subPat := range args {
			if i >= len(vr.Payload) {
				break
			}
			pType := substituteDeclTypeParamsLocal(vr.Payload[i], td.TypeParams, nt.Args)
			pExpr := fmt.Sprintf("%s.%s.%s", valExpr, vf, EnumPayloadFieldName(i))
			subCond, binds, err := e.buildPatternTest(subPat, pExpr, pType)
			if err != nil {
				return "", nil, err
			}
			if subCond != "true" {
				conds = append(conds, subCond)
			}
			allBinds = append(allBinds, binds...)
		}
		return "(" + strings.Join(conds, " && ") + ")", allBinds, nil
	}
	return conds[0], nil, nil
}

func (e *fnEmitter) emitPatternLit(p *cst.LiteralPattern, valType sir.Type) (string, error) {
	switch lit := p.Literal.(type) {
	case *cst.BoolLit:
		if lit.Value {
			return "true", nil
		}
		return "false", nil
	case *cst.IntLit:
		return emitIntLitExpr(lit.Raw, p.Negated, valType)
	case *cst.FloatLit:
		return e.emitFloatLitExpr(lit.Raw, p.Negated)
	case *cst.StringLit:
		return e.emitStringLit(lit)
	default:
		return "", fmt.Errorf("codegen: unsupported literal pattern %T", p.Literal)
	}
}

func (e *fnEmitter) emitWithExpr(w *cst.WithExpr, targetType sir.Type) (string, error) {
	type boundHandler struct {
		effMod  string
		effName string
		varName string
	}
	handlers := make([]boundHandler, 0, len(w.Bindings))

	// Evaluate ALL handler expressions left-to-right in OUTER evScope (sibling handlers invisible).
	for _, b := range w.Bindings {
		if b == nil {
			continue
		}
		effDecl := e.resolveEffectDeclByName(b.Effect)
		if effDecl == nil {
			return "", fmt.Errorf("codegen: unknown effect %q in `with`", b.Effect)
		}
		if e.exprDiverges(b.Handler) {
			_, err := e.emitExpr(b.Handler, nil)
			return "shrUnit{}", err
		}
		hExpr, err := e.emitExpr(b.Handler, nil)
		if err != nil {
			return "", err
		}
		if rec := e.pe.prog.WithBindingImpls[b]; rec != nil {
			wrapped, wErr := e.wrapHandlerFromImpl(rec, hExpr)
			if wErr != nil {
				return "", wErr
			}
			hExpr = wrapped
		}
		hVar := e.freshTemp("_wh")
		e.emitLine(fmt.Sprintf("var %s %s = %s", hVar, MangleEffect(effDecl.Module, effDecl.Name), hExpr))
		e.emitLine("_ = " + hVar)
		handlers = append(handlers, boundHandler{
			effMod:  effDecl.Module,
			effName: effDecl.Name,
			varName: hVar,
		})
	}

	// Build merged child EffectRow and materialize `_ev_<id>` for the `with` body.
	addedAtoms := make([]sir.EffectAtom, 0, len(handlers))
	overrideByKey := make(map[string]string, len(handlers))
	for _, h := range handlers {
		atom := sir.NamedEffectAtom(h.effMod, h.effName)
		addedAtoms = append(addedAtoms, atom)
		overrideByKey[atom.Key()] = h.varName
	}
	mergedRow := e.evRow.Union(sir.NewEffectRow(addedAtoms...))
	mergedSlots := runtimeEvSlots(mergedRow, e.fnEnv)

	var childEvExpr string
	if len(mergedSlots) == 0 {
		childEvExpr = "struct{}{}"
	} else if len(mergedSlots) == 1 {
		slot := mergedSlots[0]
		if ov, ok := overrideByKey[slot.orig.Key()]; ok {
			childEvExpr = ov
		} else {
			packed, pErr := e.packEv(sir.NewEffectRow(slot.orig), e.fnEnv)
			if pErr != nil {
				return "", pErr
			}
			childEvExpr = packed
		}
	} else {
		var fields []string
		for _, slot := range mergedSlots {
			var val string
			if ov, ok := overrideByKey[slot.orig.Key()]; ok {
				val = ov
			} else {
				packed, pErr := e.packEv(sir.NewEffectRow(slot.orig), e.fnEnv)
				if pErr != nil {
					return "", pErr
				}
				val = packed
			}
			fields = append(fields, EvFieldName(slot.orig, e.fnEnv)+": "+val)
		}
		childEvVar := e.freshTemp("_evw")
		e.emitLine(fmt.Sprintf("%s := %s{%s}", childEvVar, LowerEvType(mergedRow, e.fnEnv), strings.Join(fields, ", ")))
		e.emitLine("_ = " + childEvVar)
		childEvExpr = childEvVar
	}

	prevEvExpr := e.evExpr
	prevEvRow := e.evRow
	e.evExpr = childEvExpr
	e.evRow = mergedRow

	resExpr, err := e.emitBlockExpr(w.Body, targetType)

	e.evExpr = prevEvExpr
	e.evRow = prevEvRow
	return resExpr, err
}

func (e *fnEmitter) emitTaskScopeExpr(ts *cst.TaskScopeExpr, targetType sir.Type) (string, error) {
	if targetType == nil {
		targetType = sir.TypeUnit
	}
	valGo := e.lowerType(targetType)
	outerRetGo := e.lowerType(e.returnType)

	scopeVar := e.freshTemp("_scope")
	ctxInner := e.freshTemp("_tsC")
	tsValVar := e.freshTemp("_tsVal")
	tsEarlyVar := e.freshTemp("_tsEarly")
	tsDidRetVar := e.freshTemp("_tsDidRet")

	// Save enclosing task scope state.
	prevInTS := e.inTaskScope
	prevTSVar := e.taskScopeVar
	prevTSValType := e.taskScopeValType
	prevCtx := e.ctxVar

	e.inTaskScope = true
	e.taskScopeVar = scopeVar
	e.taskScopeValType = valGo
	e.ctxVar = ctxInner

	bodyStmts, err := e.captureSubStmts(func() error {
		e.emitLine("_ = " + scopeVar)
		e.emitLine("_ = " + ctxInner)
		if e.exprDiverges(ts.Body) {
			if _, bErr := e.emitBlockExpr(ts.Body, nil); bErr != nil {
				return bErr
			}
			e.emitLine("panic(\"unreachable\")")
			return nil
		}
		bVal, bErr := e.emitBlockExpr(ts.Body, targetType)
		if bErr != nil {
			return bErr
		}
		zOuter := e.freshTemp("_tsZeroOuter")
		e.emitLine(fmt.Sprintf("var %s %s", zOuter, outerRetGo))
		e.emitLine(fmt.Sprintf("return %s, %s, false", bVal, zOuter))
		return nil
	})

	e.inTaskScope = prevInTS
	e.taskScopeVar = prevTSVar
	e.taskScopeValType = prevTSValType
	e.ctxVar = prevCtx

	if err != nil {
		return "", err
	}

	diverges := e.exprDiverges(ts) || e.exprDiverges(ts.Body)
	lhsVal := tsValVar
	if diverges {
		lhsVal = "_"
	}
	e.emitLine(fmt.Sprintf("%s, %s, %s := shrRunTaskScope[%s, %s](%s, func(%s shrCtx, %s *shrTaskScope) (%s, %s, bool) {",
		lhsVal, tsEarlyVar, tsDidRetVar, valGo, outerRetGo, e.ctxVar, ctxInner, scopeVar, valGo, outerRetGo))
	e.emitIndented(bodyStmts)
	e.emitLine("})")
	e.emitLine(fmt.Sprintf("if %s {", tsDidRetVar))
	if prevInTS {
		zParent := e.freshTemp("_tsZeroP")
		e.emitLine(fmt.Sprintf("\tvar %s %s", zParent, prevTSValType))
		e.emitLine(fmt.Sprintf("\treturn %s, %s, true", zParent, tsEarlyVar))
	} else {
		e.emitLine(fmt.Sprintf("\treturn %s", tsEarlyVar))
	}
	e.emitLine("}")
	if diverges {
		e.emitLine("panic(\"unreachable\")")
		return "shrUnit{}", nil
	}

	return tsValVar, nil
}

func (e *fnEmitter) emitSpawnExpr(sp *cst.SpawnExpr, taskType sir.Type) (string, error) {
	innerT, ok := sir.IsTaskType(taskType)
	if !ok {
		innerT = sir.TypeUnit
	}
	innerGo := e.lowerType(innerT)
	ctxChild := e.freshTemp("_spC")

	prevInTS := e.inTaskScope
	prevTSVar := e.taskScopeVar
	prevRetType := e.returnType
	prevIsUnit := e.isUnitRet
	prevCtx := e.ctxVar

	e.inTaskScope = false
	e.taskScopeVar = ""
	e.returnType = innerT
	e.isUnitRet = isPrimUnit(innerT)
	e.ctxVar = ctxChild

	bodyStmts, err := e.captureSubStmts(func() error {
		e.emitLine("_ = " + ctxChild)
		if e.exprDiverges(sp.Body) {
			if _, bErr := e.emitBlockExpr(sp.Body, nil); bErr != nil {
				return bErr
			}
			e.emitLine("panic(\"unreachable\")")
			return nil
		}
		bVal, bErr := e.emitBlockExpr(sp.Body, innerT)
		if bErr != nil {
			return bErr
		}
		e.emitLine("return " + bVal)
		return nil
	})

	e.inTaskScope = prevInTS
	e.taskScopeVar = prevTSVar
	e.returnType = prevRetType
	e.isUnitRet = prevIsUnit
	e.ctxVar = prevCtx

	if err != nil {
		return "", err
	}

	scopeExpr := e.taskScopeVar
	if scopeExpr == "" {
		scopeExpr = "nil"
	}
	spanLit := formatSpanLiteral(e.filePath(), sp.Span)
	var b strings.Builder
	fmt.Fprintf(&b, "shrSpawn[%s](%s, %s, %s, func(%s shrCtx) %s {\n",
		innerGo, e.ctxVar, scopeExpr, spanLit, ctxChild, innerGo)
	for _, st := range bodyStmts {
		b.WriteString("\t" + strings.ReplaceAll(st, "\n", "\n\t") + "\n")
	}
	b.WriteString("})")
	return b.String(), nil
}

func (e *fnEmitter) emitClosureExpr(cl *cst.ClosureExpr, fnType sir.Type) (string, error) {
	ft, ok := sir.Prune(fnType).(*sir.FnType)
	if !ok || ft == nil {
		return "", fmt.Errorf("codegen: closure missing FnType (got %v)", fnType)
	}

	ctxVar := e.freshTemp("_clC")
	evVar := e.freshTemp("_clEv")
	evGo := LowerEvType(ft.Effects, e.fnEnv)
	retGo := e.lowerType(ft.Return)

	var sigParams []string
	sigParams = append(sigParams, ctxVar+" shrCtx", evVar+" "+evGo)
	pGoNames := make([]string, len(cl.Params))
	for i, p := range cl.Params {
		pName := "_"
		if p != nil && p.Name != "" {
			pName = p.Name
		}
		var pType sir.Type
		var pMut bool
		if i < len(ft.Params) {
			pType = ft.Params[i].Type
			pMut = ft.Params[i].Mutable
		}
		pg := e.freshLocal(pName)
		pGoNames[i] = pg
		ptGo := e.lowerType(pType)
		if pMut {
			ptGo = "*" + ptGo
		}
		sigParams = append(sigParams, pg+" "+ptGo)
	}

	// Save enclosing function emitter state.
	prevCtx := e.ctxVar
	prevEvExpr := e.evExpr
	prevEvRow := e.evRow
	prevRetType := e.returnType
	prevIsUnit := e.isUnitRet
	prevInTS := e.inTaskScope
	prevTSVar := e.taskScopeVar

	e.ctxVar = ctxVar
	e.evExpr = evVar
	e.evRow = ft.Effects
	e.returnType = ft.Return
	e.isUnitRet = isPrimUnit(ft.Return)
	e.inTaskScope = false
	e.taskScopeVar = ""

	bodyStmts, err := e.captureSubStmts(func() error {
		e.emitLine(fmt.Sprintf("%s = %s.enter(%s)", ctxVar, ctxVar, formatSpanLiteral(e.filePath(), cl.Span)))
		e.emitLine("_ = " + ctxVar)
		e.emitLine("_ = " + evVar)
		e.pushScope()
		defer e.popScope()
		for i, p := range cl.Params {
			if p == nil || p.Name == "" || p.Name == "_" {
				continue
			}
			var pType sir.Type
			var pMut bool
			if i < len(ft.Params) {
				pType = ft.Params[i].Type
				pMut = ft.Params[i].Mutable
			}
			e.bindLocal(p.Name, pGoNames[i], pType, pMut, pMut, "")
		}

		if blk, isBlk := cl.Body.(*cst.BlockExpr); isBlk {
			ended, bErr := e.emitFunctionBodyBlock(blk)
			if bErr != nil {
				return bErr
			}
			if !ended {
				e.emitLine("panic(\"unreachable\")")
			}
			return nil
		}
		if e.exprDiverges(cl.Body) {
			if _, bErr := e.emitExpr(cl.Body, nil); bErr != nil {
				return bErr
			}
			if !isDirectReturnExpr(cl.Body) {
				e.emitLine("panic(\"unreachable\")")
			}
			return nil
		}
		if e.isUnitRet {
			v, bErr := e.emitExpr(cl.Body, nil)
			if bErr != nil {
				return bErr
			}
			if v != "" && v != "shrUnit{}" {
				e.emitLine("_ = " + v)
			}
			e.emitLine("return shrUnit{}")
			return nil
		}
		v, bErr := e.emitExpr(cl.Body, ft.Return)
		if bErr != nil {
			return bErr
		}
		e.emitLine("return " + v)
		return nil
	})

	e.ctxVar = prevCtx
	e.evExpr = prevEvExpr
	e.evRow = prevEvRow
	e.returnType = prevRetType
	e.isUnitRet = prevIsUnit
	e.inTaskScope = prevInTS
	e.taskScopeVar = prevTSVar

	if err != nil {
		return "", err
	}

	var b strings.Builder
	fmt.Fprintf(&b, "func(%s) %s {\n", strings.Join(sigParams, ", "), retGo)
	for _, st := range bodyStmts {
		b.WriteString("\t" + strings.ReplaceAll(st, "\n", "\n\t") + "\n")
	}
	b.WriteString("}")
	return b.String(), nil
}

// -----------------------------------------------------------------------------
// Function Reference Values (`FnRefSigs`)
// -----------------------------------------------------------------------------

func (e *fnEmitter) emitFnRef(expr cst.Expr, sig *sir.FnSig) (string, error) {
	fnType, ok := sir.Prune(e.exprType(expr)).(*sir.FnType)
	if !ok || fnType == nil {
		return "", fmt.Errorf("codegen: FnRef %q missing FnType", sig.Name)
	}

	typeInsts := e.pe.prog.FnRefTypeInsts[expr]
	rowInsts := e.pe.prog.FnRefRowInsts[expr]
	witnesses := e.pe.prog.FnRefWitnesses[expr]

	calleeEnv, goTypeArgs, trArgs, wArgs, err := e.buildInstantiationArgs(sig.TypeParams, typeInsts, rowInsts, witnesses)
	if err != nil {
		return "", err
	}

	ctxVar := e.freshTemp("_frC")
	evVar := e.freshTemp("_frEv")
	evGo := LowerEvType(fnType.Effects, e.fnEnv)
	retGo := e.lowerType(fnType.Return)

	var sigParams []string
	sigParams = append(sigParams, ctxVar+" shrCtx", evVar+" "+evGo)
	pVars := make([]string, len(fnType.Params))
	for i, p := range fnType.Params {
		pv := e.freshTemp("_frP")
		pVars[i] = pv
		ptGo := e.lowerType(p.Type)
		if p.Mutable {
			ptGo = "*" + ptGo
		}
		sigParams = append(sigParams, pv+" "+ptGo)
	}

	// Build eta-wrapper body (NO `_c.enter` — transparent to call depth!).
	var body []string
	evStmts, targetEv, evErr := e.pe.adapterGen.RepackEv(evVar, fnType.Effects, e.fnEnv, sig.Effects, calleeEnv)
	if evErr != nil {
		return "", evErr
	}
	body = append(body, evStmts...)

	nonSelf := nonSelfParams(sig.Params)
	var callArgs []string
	callArgs = append(callArgs, ctxVar, targetEv)
	callArgs = append(callArgs, trArgs...)
	callArgs = append(callArgs, wArgs...)

	type mutCO struct {
		ptrVar string
		locVar string
		srcT   sir.Type
		dstT   sir.Type
	}
	var copyOuts []mutCO

	for i, pv := range pVars {
		if i >= len(nonSelf) {
			break
		}
		sp := nonSelf[i]
		dp := fnType.Params[i]
		if sp.Mutable || dp.Mutable {
			if typesHaveIdenticalRuntimeRep(e.pe.prog, dp.Type, e.fnEnv, sp.Type, calleeEnv) {
				callArgs = append(callArgs, pv)
			} else {
				inS, inE, aErr := e.pe.adapterGen.AdaptExpr("*"+pv, dp.Type, e.fnEnv, sp.Type, calleeEnv)
				if aErr != nil {
					return "", aErr
				}
				body = append(body, inS...)
				loc := e.freshTemp("_frm")
				body = append(body, loc+" := "+inE)
				callArgs = append(callArgs, "&"+loc)
				copyOuts = append(copyOuts, mutCO{ptrVar: pv, locVar: loc, srcT: sp.Type, dstT: dp.Type})
			}
		} else {
			aS, aE, aErr := e.pe.adapterGen.AdaptExpr(pv, dp.Type, e.fnEnv, sp.Type, calleeEnv)
			if aErr != nil {
				return "", aErr
			}
			body = append(body, aS...)
			callArgs = append(callArgs, aE)
		}
	}

	var targetCall string
	if sig.Module == "" && sig.ReceiverType != "" {
		// Prelude associated function refs (`Int32.*`, `Int64.*`, `Float64.*`, `String.*`, `Bytes.*`, `List.*`, `Map.*`, `Set.*`).
		sp := formatSpanLiteral(e.filePath(), expr.NodeSpan())
		switch sig.ReceiverType {
		case "Int32":
			switch sig.Name {
			case "truncFrom":
				targetCall = fmt.Sprintf("shrI32TruncFrom(%s)", pVars[0])
			case "tryFrom":
				targetCall = fmt.Sprintf("shrI32TryFrom(%s)", pVars[0])
			}
		case "Int64":
			switch sig.Name {
			case "fromInt32":
				targetCall = fmt.Sprintf("shrI64FromI32(%s)", pVars[0])
			case "fromInt32Unsigned":
				targetCall = fmt.Sprintf("shrI64FromI32Unsigned(%s)", pVars[0])
			case "fromHiLo":
				targetCall = fmt.Sprintf("shrI64FromHiLo(%s, %s)", pVars[0], pVars[1])
			}
		case "Float64":
			if sig.Name == "fromBits" {
				targetCall = fmt.Sprintf("shrF64FromBits(%s)", pVars[0])
			}
		case "String":
			if sig.Name == "fromUtf8" {
				targetCall = fmt.Sprintf("shrStringFromUtf8(%s)", pVars[0])
			}
		case "Bytes":
			switch sig.Name {
			case "new":
				targetCall = "shrBytesNew()"
			case "withCapacity":
				targetCall = fmt.Sprintf("shrBytesWithCapacity(%s, %s.spanOr(%s))", pVars[0], ctxVar, sp)
			case "fromList":
				targetCall = fmt.Sprintf("shrBytesFromList(%s)", pVars[0])
			}
		case "List":
			elemGo := e.lowerType(typeInsts[0])
			if sig.Name == "withCapacity" {
				targetCall = fmt.Sprintf("shrListWithCapacity[%s](%s, %s.spanOr(%s))", elemGo, pVars[0], ctxVar, sp)
			} else {
				targetCall = fmt.Sprintf("shrListNew[%s]()", elemGo)
			}
		case "Map":
			targetCall = fmt.Sprintf("shrMapNew[%s, %s]()", e.lowerType(typeInsts[0]), e.lowerType(typeInsts[1]))
		case "Set":
			targetCall = fmt.Sprintf("shrSetNew[%s]()", e.lowerType(typeInsts[0]))
		}
		if targetCall == "" {
			return "", fmt.Errorf("codegen: unsupported Prelude FnRef %s.%s", sig.ReceiverType, sig.Name)
		}
	} else if sig.HostOp == stdembed.HostOpHttpServerDefault {
		targetCall = "shrNewHostHttpServer()"
	} else {
		var goName string
		if sig.ReceiverType != "" && !sig.HasSelf {
			goName = MangleAssocFn(sig.Module, sig.ReceiverType, sig.Name)
		} else {
			goName = MangleFn(sig.Module, sig.Name)
		}
		if len(goTypeArgs) > 0 {
			goName += "[" + strings.Join(goTypeArgs, ", ") + "]"
		}
		targetCall = goName + "(" + strings.Join(callArgs, ", ") + ")"
	}

	resVar := e.freshTemp("_frRes")
	body = append(body, resVar+" := "+targetCall)
	for _, co := range copyOuts {
		outS, outE, aErr := e.pe.adapterGen.AdaptExpr(co.locVar, co.srcT, calleeEnv, co.dstT, e.fnEnv)
		if aErr != nil {
			return "", aErr
		}
		body = append(body, outS...)
		body = append(body, "*"+co.ptrVar+" = "+outE)
	}
	retS, retE, rErr := e.pe.adapterGen.AdaptExpr(resVar, sig.Return, calleeEnv, fnType.Return, e.fnEnv)
	if rErr != nil {
		return "", rErr
	}
	body = append(body, retS...)
	body = append(body, "return "+retE)

	var b strings.Builder
	fmt.Fprintf(&b, "func(%s) %s {\n", strings.Join(sigParams, ", "), retGo)
	for _, st := range body {
		b.WriteString("\t" + strings.ReplaceAll(st, "\n", "\n\t") + "\n")
	}
	b.WriteString("}")
	return b.String(), nil
}

// -----------------------------------------------------------------------------
// Call Expressions (All 9 CallKinds)
// -----------------------------------------------------------------------------

type mutArgBinding struct {
	argIndex int
	place    *loweredPlace
	tmpVar   string
	srcType  sir.Type // caller place type
	dstType  sir.Type // callee param type
	dstEnv   TypeEnv
}

func (e *fnEmitter) emitCallExpr(call *cst.CallExpr, actualRetType sir.Type) (string, sir.Type, error) {
	e.emitLine(fmt.Sprintf("%s.step(%s)", e.ctxVar, formatSpanLiteral(e.filePath(), call.Span)))

	res := e.pe.prog.CallTargets[call]
	if res == nil {
		return "", nil, fmt.Errorf("codegen: unresolved call target at %s:%d:%d", e.filePath(), call.Span.Start.Line, call.Span.Start.Column)
	}

	switch res.Kind {
	case sir.CallBuiltin:
		if res.Name == "old" {
			if len(call.Args) != 1 || call.Args[0] == nil {
				return "", nil, fmt.Errorf("codegen: `old(...)` expects 1 argument")
			}
			prevOld := e.inOld
			prevCtx := e.ctxVar
			prevEvExpr := e.evExpr
			prevEvRow := e.evRow
			oldCtx := e.freshTemp("_oldC")
			e.emitLine(fmt.Sprintf("%s := %s.enter(%s)", oldCtx, prevCtx, formatSpanLiteral(e.filePath(), call.Span)))
			e.emitLine("_ = " + oldCtx)
			e.inOld = true
			e.ctxVar = oldCtx
			e.evExpr = "struct{}{}"
			e.evRow = sir.EmptyEffectRow()
			valExpr, err := e.emitExpr(call.Args[0].Value, nil)
			e.inOld = prevOld
			e.ctxVar = prevCtx
			e.evExpr = prevEvExpr
			e.evRow = prevEvRow
			return valExpr, actualRetType, err
		}
		return "", nil, fmt.Errorf("codegen: unsupported builtin call %q", res.Name)

	case sir.CallVariant:
		return e.emitCallVariant(call, res, actualRetType)

	case sir.CallActorCtor:
		return e.emitCallActorCtor(call, res, actualRetType)

	case sir.CallFn:
		return e.emitCallDirectFn(call, res, MangleFn(res.Module, res.Name), actualRetType)

	case sir.CallAssocFn:
		return e.emitCallAssocFn(call, res, actualRetType)

	case sir.CallMethod:
		return e.emitCallMethod(call, res, actualRetType)

	case sir.CallInterfaceMethod:
		return e.emitCallInterfaceMethod(call, res, actualRetType)

	case sir.CallEffectOp:
		return e.emitCallEffectOp(call, res, actualRetType)

	case sir.CallClosure:
		return e.emitCallClosure(call, actualRetType)

	default:
		return "", nil, fmt.Errorf("codegen: unsupported call kind %s", res.Kind.String())
	}
}

func (e *fnEmitter) emitCallVariant(call *cst.CallExpr, res *sir.CallResolution, actualRetType sir.Type) (string, sir.Type, error) {
	nt, ok := sir.Prune(actualRetType).(*sir.NamedType)
	if !ok || nt == nil {
		return "", nil, fmt.Errorf("codegen: variant call %s.%s missing NamedType", res.ReceiverType, res.Name)
	}

	// Prelude Option / Result.
	if res.Module == "" {
		if res.ReceiverType == "Option" && res.Name == "Some" && len(nt.Args) == 1 && len(call.Args) == 1 {
			if e.exprDiverges(call.Args[0].Value) {
				_, err := e.emitExpr(call.Args[0].Value, nil)
				return "shrUnit{}", actualRetType, err
			}
			v, err := e.emitExpr(call.Args[0].Value, nt.Args[0])
			if err != nil {
				return "", nil, err
			}
			return fmt.Sprintf("shrSome[%s](%s)", e.lowerType(nt.Args[0]), v), actualRetType, nil
		}
		if res.ReceiverType == "Result" && len(nt.Args) == 2 && len(call.Args) == 1 {
			okGo := e.lowerType(nt.Args[0])
			errGo := e.lowerType(nt.Args[1])
			if res.Name == "Ok" {
				if e.exprDiverges(call.Args[0].Value) {
					_, err := e.emitExpr(call.Args[0].Value, nil)
					return "shrUnit{}", actualRetType, err
				}
				v, err := e.emitExpr(call.Args[0].Value, nt.Args[0])
				if err != nil {
					return "", nil, err
				}
				return fmt.Sprintf("shrOk[%s, %s](%s)", okGo, errGo, v), actualRetType, nil
			}
			if res.Name == "Err" {
				if e.exprDiverges(call.Args[0].Value) {
					_, err := e.emitExpr(call.Args[0].Value, nil)
					return "shrUnit{}", actualRetType, err
				}
				v, err := e.emitExpr(call.Args[0].Value, nt.Args[1])
				if err != nil {
					return "", nil, err
				}
				return fmt.Sprintf("shrErr[%s, %s](%s)", okGo, errGo, v), actualRetType, nil
			}
		}
	}

	td := LookupTypeDecl(e.pe.prog, res.Module, res.ReceiverType)
	if td == nil {
		return "", nil, fmt.Errorf("codegen: enum %s.%s not found", res.Module, res.ReceiverType)
	}
	varIdx := -1
	var vr *sir.VariantInfo
	for k, cand := range td.Variants {
		if cand != nil && cand.Name == res.Name {
			varIdx = k
			vr = cand
			break
		}
	}
	if varIdx < 0 || vr == nil {
		return "", nil, fmt.Errorf("codegen: enum %s has no variant %q", td.Name, res.Name)
	}

	enumGo := e.lowerType(actualRetType)
	if len(vr.Payload) == 0 {
		return fmt.Sprintf("%s{tag: %d}", enumGo, varIdx), actualRetType, nil
	}

	payloadInits := make([]string, len(vr.Payload))
	var emittedTemps []string
	for i, pt := range vr.Payload {
		if e.exprDiverges(call.Args[i].Value) {
			for _, prev := range emittedTemps {
				e.emitLine("_ = " + prev)
			}
			_, err := e.emitExpr(call.Args[i].Value, nil)
			return "shrUnit{}", actualRetType, err
		}
		expT := substituteDeclTypeParamsLocal(pt, td.TypeParams, nt.Args)
		v, err := e.emitExpr(call.Args[i].Value, expT)
		if err != nil {
			return "", nil, err
		}
		tv := e.freshTemp("_vp")
		e.emitLine(fmt.Sprintf("%s := %s", tv, v))
		emittedTemps = append(emittedTemps, tv)
		payloadInits[i] = EnumPayloadFieldName(i) + ": " + tv
	}
	payloadType := MangleEnumPayloadType(td.Module, td.Name, vr.Name) + formatNamedGoTypeArgs(e.pe.prog, nt, e.fnEnv)
	return fmt.Sprintf("%s{tag: %d, %s: &%s{%s}}",
		enumGo, varIdx, EnumVariantFieldName(varIdx), payloadType, strings.Join(payloadInits, ", ")), actualRetType, nil
}

func (e *fnEmitter) emitCallActorCtor(call *cst.CallExpr, res *sir.CallResolution, actualRetType sir.Type) (string, sir.Type, error) {
	td := LookupTypeDecl(e.pe.prog, res.Module, res.Name)
	if td == nil {
		return "", nil, fmt.Errorf("codegen: actor %s.%s not found", res.Module, res.Name)
	}
	calleeEnv, goTypeArgs, trArgs, wArgs, err := e.buildInstantiationArgs(td.TypeParams, res.TypeInstantiations, nil, res.BoundWitnesses)
	if err != nil {
		return "", nil, err
	}

	argVars := make([]string, 0, len(call.Args))
	for i, arg := range call.Args {
		if arg == nil {
			continue
		}
		if e.exprDiverges(arg.Value) {
			for _, prev := range argVars {
				e.emitLine("_ = " + prev)
			}
			_, err := e.emitExpr(arg.Value, nil)
			return "shrUnit{}", actualRetType, err
		}
		v, err := e.emitExpr(arg.Value, nil)
		if err != nil {
			return "", nil, err
		}
		if i < len(td.CtorParams) && td.CtorParams[i] != nil {
			v, err = e.adaptValue(v, e.effectiveExprType(arg.Value), e.fnEnv, td.CtorParams[i].Type, calleeEnv)
			if err != nil {
				return "", nil, err
			}
		}
		tv := e.freshTemp("_ac")
		e.emitLine(fmt.Sprintf("%s := %s", tv, v))
		argVars = append(argVars, tv)
	}

	sp := formatSpanLiteral(e.filePath(), call.Span)
	var allArgs []string
	allArgs = append(allArgs, fmt.Sprintf("%s.at(%s)", e.ctxVar, sp))
	allArgs = append(allArgs, trArgs...)
	allArgs = append(allArgs, wArgs...)
	allArgs = append(allArgs, argVars...)

	fnName := mangleActorCtor(res.Module, res.Name)
	if len(goTypeArgs) > 0 {
		fnName += "[" + strings.Join(goTypeArgs, ", ") + "]"
	}
	return fmt.Sprintf("%s(%s)", fnName, strings.Join(allArgs, ", ")), actualRetType, nil
}

func (e *fnEmitter) emitCallAssocFn(call *cst.CallExpr, res *sir.CallResolution, actualRetType sir.Type) (string, sir.Type, error) {
	// Prelude associated functions (`Int32.*`, `Int64.*`, `Float64.*`, `String.*`, `Bytes.*`, `List.*`, `Map.*`, `Set.*`).
	if res.Module == "" {
		sp := formatSpanLiteral(e.filePath(), call.Span)
		evalArg := func(idx int, exp sir.Type, prevTemps ...string) (string, bool, error) {
			if idx >= len(call.Args) || call.Args[idx] == nil {
				return "", false, fmt.Errorf("codegen: missing arg %d for %s.%s", idx, res.ReceiverType, res.Name)
			}
			if e.exprDiverges(call.Args[idx].Value) {
				for _, pt := range prevTemps {
					e.emitLine("_ = " + pt)
				}
				_, err := e.emitExpr(call.Args[idx].Value, nil)
				return "", true, err
			}
			v, err := e.emitExpr(call.Args[idx].Value, exp)
			if err != nil {
				return "", false, err
			}
			tv := e.freshTemp("_aa")
			e.emitLine(fmt.Sprintf("%s := %s", tv, v))
			return tv, false, nil
		}

		switch res.ReceiverType {
		case "Int32":
			switch res.Name {
			case "truncFrom":
				a0, div, err := evalArg(0, sir.TypeInt64)
				if err != nil || div {
					return "shrUnit{}", actualRetType, err
				}
				return fmt.Sprintf("shrI32TruncFrom(%s)", a0), actualRetType, nil
			case "tryFrom":
				a0, div, err := evalArg(0, sir.TypeInt64)
				if err != nil || div {
					return "shrUnit{}", actualRetType, err
				}
				return fmt.Sprintf("shrI32TryFrom(%s)", a0), actualRetType, nil
			}
		case "Int64":
			switch res.Name {
			case "fromInt32":
				a0, div, err := evalArg(0, sir.TypeInt32)
				if err != nil || div {
					return "shrUnit{}", actualRetType, err
				}
				return fmt.Sprintf("shrI64FromI32(%s)", a0), actualRetType, nil
			case "fromInt32Unsigned":
				a0, div, err := evalArg(0, sir.TypeInt32)
				if err != nil || div {
					return "shrUnit{}", actualRetType, err
				}
				return fmt.Sprintf("shrI64FromI32Unsigned(%s)", a0), actualRetType, nil
			case "fromHiLo":
				a0, div, err := evalArg(0, sir.TypeInt32)
				if err != nil || div {
					return "shrUnit{}", actualRetType, err
				}
				a1, div, err := evalArg(1, sir.TypeInt32, a0)
				if err != nil || div {
					return "shrUnit{}", actualRetType, err
				}
				return fmt.Sprintf("shrI64FromHiLo(%s, %s)", a0, a1), actualRetType, nil
			}
		case "Float64":
			if res.Name == "fromBits" {
				a0, div, err := evalArg(0, sir.TypeInt64)
				if err != nil || div {
					return "shrUnit{}", actualRetType, err
				}
				return fmt.Sprintf("shrF64FromBits(%s)", a0), actualRetType, nil
			}
		case "String":
			if res.Name == "fromUtf8" {
				a0, div, err := evalArg(0, sir.TypeBytes)
				if err != nil || div {
					return "shrUnit{}", actualRetType, err
				}
				return fmt.Sprintf("shrStringFromUtf8(%s)", a0), actualRetType, nil
			}
		case "Bytes":
			switch res.Name {
			case "new":
				return "shrBytesNew()", actualRetType, nil
			case "withCapacity":
				a0, div, err := evalArg(0, sir.TypeInt32)
				if err != nil || div {
					return "shrUnit{}", actualRetType, err
				}
				return fmt.Sprintf("shrBytesWithCapacity(%s, %s)", a0, sp), actualRetType, nil
			case "fromList":
				listI32 := &sir.NamedType{Name: "List", Kind: sir.SymBuiltin, Args: []sir.Type{sir.TypeInt32}}
				a0, div, err := evalArg(0, listI32)
				if err != nil || div {
					return "shrUnit{}", actualRetType, err
				}
				return fmt.Sprintf("shrBytesFromList(%s)", a0), actualRetType, nil
			}
		case "List":
			elemT, _ := sir.IsListType(actualRetType)
			elemGo := e.lowerType(elemT)
			if res.Name == "withCapacity" {
				a0, div, err := evalArg(0, sir.TypeInt32)
				if err != nil || div {
					return "shrUnit{}", actualRetType, err
				}
				return fmt.Sprintf("shrListWithCapacity[%s](%s, %s)", elemGo, a0, sp), actualRetType, nil
			}
			if res.Name == "new" {
				return fmt.Sprintf("shrListNew[%s]()", elemGo), actualRetType, nil
			}
		case "Map":
			if res.Name == "new" {
				kT, vT, _ := sir.IsMapType(actualRetType)
				return fmt.Sprintf("shrMapNew[%s, %s]()", e.lowerType(kT), e.lowerType(vT)), actualRetType, nil
			}
		case "Set":
			if res.Name == "new" {
				elemT, _ := sir.IsSetType(actualRetType)
				return fmt.Sprintf("shrSetNew[%s]()", e.lowerType(elemT)), actualRetType, nil
			}
		}
		return "", nil, fmt.Errorf("codegen: unsupported Prelude associated function %s.%s", res.ReceiverType, res.Name)
	}

	// Closed Host ABI v1 associated functions (std.net.http.HttpServer.default).
	if res.Sig != nil && res.Sig.HostOp == stdembed.HostOpHttpServerDefault {
		return "shrNewHostHttpServer()", actualRetType, nil
	}

	return e.emitCallDirectFn(call, res, MangleAssocFn(res.Module, res.ReceiverType, res.Name), actualRetType)
}

func (e *fnEmitter) emitCallDirectFn(call *cst.CallExpr, res *sir.CallResolution, goFnName string, actualRetType sir.Type) (string, sir.Type, error) {
	sig := res.Sig
	if sig == nil {
		return "", nil, fmt.Errorf("codegen: call to %s missing FnSig", goFnName)
	}
	calleeEnv, goTypeArgs, trArgs, wArgs, err := e.buildInstantiationArgs(sig.TypeParams, res.TypeInstantiations, res.RowInstantiations, res.BoundWitnesses)
	if err != nil {
		return "", nil, err
	}

	nonSelf := nonSelfParams(sig.Params)
	valArgs, mutBindings, diverged, err := e.emitCallArgsWithMut(call.Args, nonSelf, calleeEnv)
	if err != nil {
		return "", nil, err
	}
	if diverged {
		return "shrUnit{}", actualRetType, nil
	}

	evExpr, err := e.packEv(sig.Effects, calleeEnv)
	if err != nil {
		return "", nil, err
	}

	sp := formatSpanLiteral(e.filePath(), call.Span)
	var allArgs []string
	allArgs = append(allArgs, fmt.Sprintf("%s.at(%s)", e.ctxVar, sp), evExpr)
	allArgs = append(allArgs, trArgs...)
	allArgs = append(allArgs, wArgs...)
	allArgs = append(allArgs, valArgs...)

	calleeExpr := goFnName
	if len(goTypeArgs) > 0 {
		calleeExpr += "[" + strings.Join(goTypeArgs, ", ") + "]"
	}
	resVar := e.freshTemp("_call")
	e.emitLine(fmt.Sprintf("%s := %s(%s)", resVar, calleeExpr, strings.Join(allArgs, ", ")))

	if err := e.emitMutWriteBacks(mutBindings); err != nil {
		return "", nil, err
	}

	adapted, err := e.adaptValue(resVar, sig.Return, calleeEnv, actualRetType, e.fnEnv)
	return adapted, actualRetType, err
}

func (e *fnEmitter) emitCallMethod(call *cst.CallExpr, res *sir.CallResolution, actualRetType sir.Type) (string, sir.Type, error) {
	fe, ok := unwrapParens(call.Callee).(*cst.FieldExpr)
	if !ok || fe == nil {
		return "", nil, fmt.Errorf("codegen: method call missing FieldExpr callee")
	}

	// Built-in Prelude value methods (`String`, `Bytes`, `List`, `Map`, `Set`).
	if res.Module == "" {
		return e.emitCallPreludeMethod(call, fe, res, actualRetType)
	}

	sig := res.Sig
	if sig == nil {
		return "", nil, fmt.Errorf("codegen: method call %s.%s missing FnSig", res.ReceiverType, res.Name)
	}

	// Check if receiver is a generic actor (need to prepend actor type args to Go type args).
	recvType := sir.Prune(e.exprType(fe.X))
	ownerTD := LookupTypeDecl(e.pe.prog, res.Module, res.ReceiverType)
	isActor := ownerTD != nil && ownerTD.Kind == sir.SymActor

	var extraActorTypeArgs []string
	var actorTypeSubst map[string]sir.Type
	if isActor && len(ownerTD.TypeParams) > 0 {
		if nt, isNT := recvType.(*sir.NamedType); isNT && nt != nil {
			actorTypeSubst = make(map[string]sir.Type)
			argIdx := 0
			for _, tp := range ownerTD.TypeParams {
				if tp == nil || tp.IsEffectRow {
					continue
				}
				if argIdx < len(nt.Args) {
					actorTypeSubst[tp.Name] = nt.Args[argIdx]
					extraActorTypeArgs = append(extraActorTypeArgs, e.lowerType(nt.Args[argIdx]))
				}
				argIdx++
			}
		}
	}

	calleeEnv, goTypeArgs, trArgs, wArgs, err := e.buildInstantiationArgs(sig.TypeParams, res.TypeInstantiations, res.RowInstantiations, res.BoundWitnesses)
	if err != nil {
		return "", nil, err
	}
	if len(actorTypeSubst) > 0 {
		if calleeEnv.TypeSubst == nil {
			calleeEnv.TypeSubst = make(map[string]sir.Type)
		}
		for _, tp := range ownerTD.TypeParams {
			if tp != nil && !tp.IsEffectRow {
				if sub, exists := actorTypeSubst[tp.Name]; exists {
					calleeEnv.TypeSubst[tp.Name] = sub
				}
			}
		}
	}

	// Evaluate receiver (or resolve mutable receiver place) BEFORE arguments (P0-6).
	var recvPlace *loweredPlace
	var recvVar string
	if sig.SelfMutable {
		recvPlace, err = e.resolvePlace(fe.X)
		if err != nil {
			return "", nil, err
		}
		if recvPlace.diverged {
			return "shrUnit{}", actualRetType, nil
		}
	} else {
		if e.exprDiverges(fe.X) {
			_, rvErr := e.emitExpr(fe.X, nil)
			return "shrUnit{}", actualRetType, rvErr
		}
		rv, rvErr := e.emitExpr(fe.X, nil)
		if rvErr != nil {
			return "", nil, rvErr
		}
		recvVar = e.freshTemp("_recv")
		e.emitLine(fmt.Sprintf("%s := %s", recvVar, rv))
	}

	nonSelf := nonSelfParams(sig.Params)
	valArgs, mutBindings, diverged, err := e.emitCallArgsWithMut(call.Args, nonSelf, calleeEnv)
	if err != nil {
		return "", nil, err
	}
	if diverged {
		if recvVar != "" {
			e.emitLine("_ = " + recvVar)
		}
		if recvPlace != nil {
			for _, st := range recvPlace.steps {
				if st.isIndex && st.indexVar != "" {
					e.emitLine("_ = " + st.indexVar)
				}
			}
		}
		return "shrUnit{}", actualRetType, nil
	}

	var selfArgExpr string
	var selfTmp string
	var selfParamType sir.Type
	for _, p := range sig.Params {
		if p != nil && p.IsSelf {
			selfParamType = p.Type
			break
		}
	}
	if recvPlace != nil {
		selfRead := e.readPlaceExpr(recvPlace)
		selfRead, err = e.adaptValue(selfRead, recvType, e.fnEnv, selfParamType, calleeEnv)
		if err != nil {
			return "", nil, err
		}
		selfTmp = e.freshTemp("_mself")
		e.emitLine(fmt.Sprintf("%s := %s", selfTmp, selfRead))
		selfArgExpr = "&" + selfTmp
	} else {
		adaptedRecv, adErr := e.adaptValue(recvVar, recvType, e.fnEnv, selfParamType, calleeEnv)
		if adErr != nil {
			return "", nil, adErr
		}
		selfArgExpr = adaptedRecv
	}

	evExpr, err := e.packEv(sig.Effects, calleeEnv)
	if err != nil {
		return "", nil, err
	}

	sp := formatSpanLiteral(e.filePath(), call.Span)
	var allArgs []string
	allArgs = append(allArgs, fmt.Sprintf("%s.at(%s)", e.ctxVar, sp), evExpr)
	allArgs = append(allArgs, trArgs...)
	allArgs = append(allArgs, wArgs...)
	allArgs = append(allArgs, selfArgExpr)
	allArgs = append(allArgs, valArgs...)

	allTypeArgs := make([]string, 0, len(extraActorTypeArgs)+len(goTypeArgs))
	allTypeArgs = append(allTypeArgs, extraActorTypeArgs...)
	allTypeArgs = append(allTypeArgs, goTypeArgs...)

	calleeExpr := MangleMethod(res.Module, res.ReceiverType, res.Name)
	if len(allTypeArgs) > 0 {
		calleeExpr += "[" + strings.Join(allTypeArgs, ", ") + "]"
	}
	resVar := e.freshTemp("_mcall")
	e.emitLine(fmt.Sprintf("%s := %s(%s)", resVar, calleeExpr, strings.Join(allArgs, ", ")))

	// P0-6: Write back `mut self` BEFORE `mut` arguments!
	if recvPlace != nil {
		wbVal, wbErr := e.adaptValue(selfTmp, selfParamType, calleeEnv, recvType, e.fnEnv)
		if wbErr != nil {
			return "", nil, wbErr
		}
		e.writePlaceExpr(recvPlace, wbVal)
	}
	if err := e.emitMutWriteBacks(mutBindings); err != nil {
		return "", nil, err
	}

	adapted, err := e.adaptValue(resVar, sig.Return, calleeEnv, actualRetType, e.fnEnv)
	return adapted, actualRetType, err
}

func (e *fnEmitter) emitCallPreludeMethod(call *cst.CallExpr, fe *cst.FieldExpr, res *sir.CallResolution, actualRetType sir.Type) (string, sir.Type, error) {
	sig := res.Sig
	sp := formatSpanLiteral(e.filePath(), call.Span)
	recvType := sir.Prune(e.exprType(fe.X))

	var recvPlace *loweredPlace
	var recvVar string
	var err error
	if sig != nil && sig.SelfMutable {
		recvPlace, err = e.resolvePlace(fe.X)
		if err != nil {
			return "", nil, err
		}
		if recvPlace.diverged {
			return "shrUnit{}", actualRetType, nil
		}
	} else {
		if e.exprDiverges(fe.X) {
			_, rvErr := e.emitExpr(fe.X, nil)
			return "shrUnit{}", actualRetType, rvErr
		}
		rv, rvErr := e.emitExpr(fe.X, nil)
		if rvErr != nil {
			return "", nil, rvErr
		}
		recvVar = e.freshTemp("_precv")
		e.emitLine(fmt.Sprintf("%s := %s", recvVar, rv))
	}

	// Determine expected argument types for widening on Prelude types & containers.
	argExpected := make([]sir.Type, len(call.Args))
	if res.ReceiverType == "Int32" && len(argExpected) >= 1 {
		switch res.Name {
		case "wrappingAdd", "wrappingSub", "wrappingMul", "bitAnd", "bitOr", "bitXor", "shl", "shrU", "shrS", "rotl", "rotr":
			argExpected[0] = sir.TypeInt32
		}
	} else if res.ReceiverType == "Int64" && len(argExpected) >= 1 {
		switch res.Name {
		case "wrappingAdd", "wrappingSub", "wrappingMul", "mulHiU", "bitAnd", "bitOr", "bitXor":
			argExpected[0] = sir.TypeInt64
		case "shl", "shrU", "shrS", "rotl", "rotr":
			argExpected[0] = sir.TypeInt32
		}
	} else if res.ReceiverType == "String" && len(argExpected) >= 1 {
		switch res.Name {
		case "byteAt", "getByte":
			argExpected[0] = sir.TypeInt32
		case "slice":
			argExpected[0] = &sir.NamedType{Name: "Range", Kind: sir.SymBuiltin, Args: []sir.Type{sir.TypeInt32}}
		case "startsWith", "endsWith", "contains", "indexOf", "split":
			argExpected[0] = sir.TypeString
		case "replace":
			argExpected[0] = sir.TypeString
			if len(argExpected) >= 2 {
				argExpected[1] = sir.TypeString
			}
		}
	} else if res.ReceiverType == "Bytes" && len(argExpected) >= 1 {
		switch res.Name {
		case "get", "byteAt", "push":
			argExpected[0] = sir.TypeInt32
		case "slice":
			argExpected[0] = &sir.NamedType{Name: "Range", Kind: sir.SymBuiltin, Args: []sir.Type{sir.TypeInt32}}
		case "append", "concat":
			argExpected[0] = sir.TypeBytes
		}
	} else if nt, ok := recvType.(*sir.NamedType); ok && nt != nil && nt.Module == "" {
		switch nt.Name {
		case "List":
			if len(nt.Args) == 1 && len(argExpected) >= 1 {
				if res.Name == "push" {
					argExpected[0] = nt.Args[0]
				} else if res.Name == "append" || res.Name == "concat" {
					argExpected[0] = nt
				} else if res.Name == "get" {
					argExpected[0] = sir.TypeInt32
				} else if res.Name == "slice" {
					argExpected[0] = &sir.NamedType{Name: "Range", Kind: sir.SymBuiltin, Args: []sir.Type{sir.TypeInt32}}
				}
			}
		case "Map":
			if len(nt.Args) == 2 {
				if res.Name == "insert" && len(argExpected) >= 2 {
					argExpected[0] = nt.Args[0]
					argExpected[1] = nt.Args[1]
				} else if (res.Name == "get" || res.Name == "containsKey" || res.Name == "remove") && len(argExpected) >= 1 {
					argExpected[0] = nt.Args[0]
				} else if res.Name == "sameEntries" && len(argExpected) >= 1 {
					argExpected[0] = nt
				}
			}
		case "Set":
			if len(nt.Args) == 1 {
				if (res.Name == "insert" || res.Name == "contains" || res.Name == "remove") && len(argExpected) >= 1 {
					argExpected[0] = nt.Args[0]
				} else if res.Name == "sameElements" && len(argExpected) >= 1 {
					argExpected[0] = nt
				}
			}
		case "Option":
			if len(nt.Args) == 1 && res.Name == "unwrapOr" && len(argExpected) >= 1 {
				argExpected[0] = nt.Args[0]
			}
		case "Result":
			if len(nt.Args) == 2 && res.Name == "unwrapOr" && len(argExpected) >= 1 {
				argExpected[0] = nt.Args[0]
			}
		}
	}

	argVars := make([]string, 0, len(call.Args))
	for i, arg := range call.Args {
		if arg == nil {
			continue
		}
		if e.exprDiverges(arg.Value) {
			if recvVar != "" {
				e.emitLine("_ = " + recvVar)
			}
			if recvPlace != nil {
				for _, st := range recvPlace.steps {
					if st.isIndex && st.indexVar != "" {
						e.emitLine("_ = " + st.indexVar)
					}
				}
			}
			for _, prev := range argVars {
				e.emitLine("_ = " + prev)
			}
			_, aErr := e.emitExpr(arg.Value, nil)
			return "shrUnit{}", actualRetType, aErr
		}
		v, aErr := e.emitExpr(arg.Value, argExpected[i])
		if aErr != nil {
			return "", nil, aErr
		}
		av := e.freshTemp("_parg")
		e.emitLine(fmt.Sprintf("%s := %s", av, v))
		argVars = append(argVars, av)
	}

	if recvPlace != nil {
		recvVar = e.freshTemp("_pmrecv")
		e.emitLine(fmt.Sprintf("%s := %s", recvVar, e.readPlaceExpr(recvPlace)))
	}

	switch res.ReceiverType {
	case "Int32":
		switch res.Name {
		case "wrappingAdd":
			return fmt.Sprintf("shrI32WrappingAdd(%s, %s)", recvVar, argVars[0]), actualRetType, nil
		case "wrappingSub":
			return fmt.Sprintf("shrI32WrappingSub(%s, %s)", recvVar, argVars[0]), actualRetType, nil
		case "wrappingMul":
			return fmt.Sprintf("shrI32WrappingMul(%s, %s)", recvVar, argVars[0]), actualRetType, nil
		case "toFloat64":
			return fmt.Sprintf("shrI32ToF64(%s)", recvVar), actualRetType, nil
		case "bitAnd":
			return fmt.Sprintf("shrI32BitAnd(%s, %s)", recvVar, argVars[0]), actualRetType, nil
		case "bitOr":
			return fmt.Sprintf("shrI32BitOr(%s, %s)", recvVar, argVars[0]), actualRetType, nil
		case "bitXor":
			return fmt.Sprintf("shrI32BitXor(%s, %s)", recvVar, argVars[0]), actualRetType, nil
		case "bitNot":
			return fmt.Sprintf("shrI32BitNot(%s)", recvVar), actualRetType, nil
		case "shl":
			return fmt.Sprintf("shrI32Shl(%s, %s, %s)", recvVar, argVars[0], sp), actualRetType, nil
		case "shrU":
			return fmt.Sprintf("shrI32ShrU(%s, %s, %s)", recvVar, argVars[0], sp), actualRetType, nil
		case "shrS":
			return fmt.Sprintf("shrI32ShrS(%s, %s, %s)", recvVar, argVars[0], sp), actualRetType, nil
		case "rotl":
			return fmt.Sprintf("shrI32Rotl(%s, %s, %s)", recvVar, argVars[0], sp), actualRetType, nil
		case "rotr":
			return fmt.Sprintf("shrI32Rotr(%s, %s, %s)", recvVar, argVars[0], sp), actualRetType, nil
		}

	case "Int64":
		switch res.Name {
		case "wrappingAdd":
			return fmt.Sprintf("shrI64WrappingAdd(%s, %s)", recvVar, argVars[0]), actualRetType, nil
		case "wrappingSub":
			return fmt.Sprintf("shrI64WrappingSub(%s, %s)", recvVar, argVars[0]), actualRetType, nil
		case "wrappingMul":
			return fmt.Sprintf("shrI64WrappingMul(%s, %s)", recvVar, argVars[0]), actualRetType, nil
		case "mulHiU":
			return fmt.Sprintf("shrI64MulHiU(%s, %s)", recvVar, argVars[0]), actualRetType, nil
		case "toFloat64":
			return fmt.Sprintf("shrI64ToF64(%s)", recvVar), actualRetType, nil
		case "bitAnd":
			return fmt.Sprintf("shrI64BitAnd(%s, %s)", recvVar, argVars[0]), actualRetType, nil
		case "bitOr":
			return fmt.Sprintf("shrI64BitOr(%s, %s)", recvVar, argVars[0]), actualRetType, nil
		case "bitXor":
			return fmt.Sprintf("shrI64BitXor(%s, %s)", recvVar, argVars[0]), actualRetType, nil
		case "bitNot":
			return fmt.Sprintf("shrI64BitNot(%s)", recvVar), actualRetType, nil
		case "shl":
			return fmt.Sprintf("shrI64Shl(%s, %s, %s)", recvVar, argVars[0], sp), actualRetType, nil
		case "shrU":
			return fmt.Sprintf("shrI64ShrU(%s, %s, %s)", recvVar, argVars[0], sp), actualRetType, nil
		case "shrS":
			return fmt.Sprintf("shrI64ShrS(%s, %s, %s)", recvVar, argVars[0], sp), actualRetType, nil
		case "rotl":
			return fmt.Sprintf("shrI64Rotl(%s, %s, %s)", recvVar, argVars[0], sp), actualRetType, nil
		case "rotr":
			return fmt.Sprintf("shrI64Rotr(%s, %s, %s)", recvVar, argVars[0], sp), actualRetType, nil
		}

	case "Float64":
		switch res.Name {
		case "toBits":
			return fmt.Sprintf("shrF64ToBits(%s)", recvVar), actualRetType, nil
		case "isNaN":
			return fmt.Sprintf("shrF64IsNaN(%s)", recvVar), actualRetType, nil
		case "isInfinite":
			return fmt.Sprintf("shrF64IsInfinite(%s)", recvVar), actualRetType, nil
		case "isFinite":
			return fmt.Sprintf("shrF64IsFinite(%s)", recvVar), actualRetType, nil
		}

	case "String":
		switch res.Name {
		case "len":
			return fmt.Sprintf("shrStringLen(%s, %s)", recvVar, sp), actualRetType, nil
		case "startsWith":
			return fmt.Sprintf("shrStringStartsWith(%s, %s)", recvVar, argVars[0]), actualRetType, nil
		case "endsWith":
			return fmt.Sprintf("shrStringEndsWith(%s, %s)", recvVar, argVars[0]), actualRetType, nil
		case "contains":
			return fmt.Sprintf("shrStringContains(%s, %s)", recvVar, argVars[0]), actualRetType, nil
		case "isEmpty":
			return fmt.Sprintf("shrStringIsEmpty(%s)", recvVar), actualRetType, nil
		case "trim":
			return fmt.Sprintf("shrStringTrim(%s)", recvVar), actualRetType, nil
		case "byteAt":
			return fmt.Sprintf("shrStringByteAt(%s, %s, %s)", recvVar, argVars[0], sp), actualRetType, nil
		case "getByte":
			return fmt.Sprintf("shrStringGetByte(%s, %s)", recvVar, argVars[0]), actualRetType, nil
		case "slice":
			return fmt.Sprintf("shrStringSlice(%s, %s, %s)", recvVar, argVars[0], sp), actualRetType, nil
		case "toBytes":
			return fmt.Sprintf("shrStringToBytes(%s)", recvVar), actualRetType, nil
		case "indexOf":
			return fmt.Sprintf("shrStringIndexOf(%s, %s, %s)", recvVar, argVars[0], sp), actualRetType, nil
		case "split":
			return fmt.Sprintf("shrStringSplit(%s, %s, %s)", recvVar, argVars[0], sp), actualRetType, nil
		case "replace":
			return fmt.Sprintf("shrStringReplace(%s, %s, %s, %s)", recvVar, argVars[0], argVars[1], sp), actualRetType, nil
		}

	case "Bytes":
		switch res.Name {
		case "len":
			return fmt.Sprintf("%s.len(%s)", recvVar, sp), actualRetType, nil
		case "isEmpty":
			return fmt.Sprintf("%s.isEmpty()", recvVar), actualRetType, nil
		case "get":
			return fmt.Sprintf("%s.get(%s)", recvVar, argVars[0]), actualRetType, nil
		case "byteAt":
			return fmt.Sprintf("%s.byteAt(%s, %s)", recvVar, argVars[0], sp), actualRetType, nil
		case "push":
			upd := e.freshTemp("_bupd")
			e.emitLine(fmt.Sprintf("%s := %s.push(%s, %s)", upd, recvVar, argVars[0], sp))
			e.writePlaceExpr(recvPlace, upd)
			return "shrUnit{}", sir.TypeUnit, nil
		case "append":
			upd := e.freshTemp("_bupd")
			e.emitLine(fmt.Sprintf("%s := %s.append(%s, %s)", upd, recvVar, argVars[0], sp))
			e.writePlaceExpr(recvPlace, upd)
			return "shrUnit{}", sir.TypeUnit, nil
		case "concat":
			return fmt.Sprintf("%s.concat(%s, %s)", recvVar, argVars[0], sp), actualRetType, nil
		case "slice":
			return fmt.Sprintf("%s.slice(%s, %s)", recvVar, argVars[0], sp), actualRetType, nil
		case "compact":
			return fmt.Sprintf("%s.compact()", recvVar), actualRetType, nil
		}

	case "List":
		switch res.Name {
		case "len":
			return fmt.Sprintf("%s.len(%s)", recvVar, sp), actualRetType, nil
		case "isEmpty":
			return fmt.Sprintf("%s.isEmpty()", recvVar), actualRetType, nil
		case "push":
			upd := e.freshTemp("_lupd")
			e.emitLine(fmt.Sprintf("%s := %s.push(%s, %s)", upd, recvVar, argVars[0], sp))
			e.writePlaceExpr(recvPlace, upd)
			return "shrUnit{}", sir.TypeUnit, nil
		case "pop":
			upd := e.freshTemp("_lupd")
			popped := e.freshTemp("_lpop")
			e.emitLine(fmt.Sprintf("%s, %s := %s.pop()", upd, popped, recvVar))
			e.writePlaceExpr(recvPlace, upd)
			return popped, actualRetType, nil
		case "append":
			upd := e.freshTemp("_lupd")
			e.emitLine(fmt.Sprintf("%s := %s.append(%s, %s)", upd, recvVar, argVars[0], sp))
			e.writePlaceExpr(recvPlace, upd)
			return "shrUnit{}", sir.TypeUnit, nil
		case "concat":
			return fmt.Sprintf("%s.concat(%s, %s)", recvVar, argVars[0], sp), actualRetType, nil
		case "clear":
			upd := e.freshTemp("_lupd")
			e.emitLine(fmt.Sprintf("%s := %s.clear()", upd, recvVar))
			e.writePlaceExpr(recvPlace, upd)
			return "shrUnit{}", sir.TypeUnit, nil
		case "slice":
			return fmt.Sprintf("%s.slice(%s, %s)", recvVar, argVars[0], sp), actualRetType, nil
		case "compact":
			return fmt.Sprintf("%s.compact()", recvVar), actualRetType, nil
		case "get":
			return fmt.Sprintf("%s.get(%s)", recvVar, argVars[0]), actualRetType, nil
		}

	case "Map":
		kT, vT, _ := sir.IsMapType(recvType)
		kRep := e.typeRep(kT)
		vRep := e.typeRep(vT)
		switch res.Name {
		case "len":
			return fmt.Sprintf("%s.len(%s)", recvVar, sp), actualRetType, nil
		case "isEmpty":
			return fmt.Sprintf("%s.isEmpty()", recvVar), actualRetType, nil
		case "insert":
			upd := e.freshTemp("_mupd")
			e.emitLine(fmt.Sprintf("%s := %s.insert(%s, %s, %s)", upd, recvVar, argVars[0], argVars[1], kRep))
			e.writePlaceExpr(recvPlace, upd)
			return "shrUnit{}", sir.TypeUnit, nil
		case "get":
			return fmt.Sprintf("%s.get(%s, %s)", recvVar, argVars[0], kRep), actualRetType, nil
		case "containsKey":
			return fmt.Sprintf("%s.containsKey(%s, %s)", recvVar, argVars[0], kRep), actualRetType, nil
		case "remove":
			upd := e.freshTemp("_mupd")
			rem := e.freshTemp("_mrem")
			e.emitLine(fmt.Sprintf("%s, %s := %s.remove(%s, %s)", upd, rem, recvVar, argVars[0], kRep))
			e.writePlaceExpr(recvPlace, upd)
			return rem, actualRetType, nil
		case "sameEntries":
			return fmt.Sprintf("%s.sameEntries(%s, %s, %s)", recvVar, argVars[0], kRep, vRep), actualRetType, nil
		case "keys":
			return fmt.Sprintf("%s.keys()", recvVar), actualRetType, nil
		case "values":
			return fmt.Sprintf("%s.values()", recvVar), actualRetType, nil
		case "entries":
			return fmt.Sprintf("%s.entries()", recvVar), actualRetType, nil
		}

	case "Set":
		elemT, _ := sir.IsSetType(recvType)
		tRep := e.typeRep(elemT)
		switch res.Name {
		case "len":
			return fmt.Sprintf("%s.len(%s)", recvVar, sp), actualRetType, nil
		case "isEmpty":
			return fmt.Sprintf("%s.isEmpty()", recvVar), actualRetType, nil
		case "insert":
			upd := e.freshTemp("_supd")
			e.emitLine(fmt.Sprintf("%s := %s.insert(%s, %s)", upd, recvVar, argVars[0], tRep))
			e.writePlaceExpr(recvPlace, upd)
			return "shrUnit{}", sir.TypeUnit, nil
		case "contains":
			return fmt.Sprintf("%s.contains(%s, %s)", recvVar, argVars[0], tRep), actualRetType, nil
		case "remove":
			upd := e.freshTemp("_supd")
			rem := e.freshTemp("_srem")
			e.emitLine(fmt.Sprintf("%s, %s := %s.remove(%s, %s)", upd, rem, recvVar, argVars[0], tRep))
			e.writePlaceExpr(recvPlace, upd)
			return rem, actualRetType, nil
		case "sameElements":
			return fmt.Sprintf("%s.sameElements(%s, %s)", recvVar, argVars[0], tRep), actualRetType, nil
		}

	case "Option":
		switch res.Name {
		case "isSome":
			return fmt.Sprintf("%s.isSome()", recvVar), actualRetType, nil
		case "isNone":
			return fmt.Sprintf("%s.isNone()", recvVar), actualRetType, nil
		case "unwrapOr":
			return fmt.Sprintf("%s.unwrapOr(%s)", recvVar, argVars[0]), actualRetType, nil
		}

	case "Result":
		switch res.Name {
		case "isOk":
			return fmt.Sprintf("(%s.isOk)", recvVar), actualRetType, nil
		case "isErr":
			return fmt.Sprintf("%s.isErr()", recvVar), actualRetType, nil
		case "ok":
			return fmt.Sprintf("%s.okOpt()", recvVar), actualRetType, nil
		case "err":
			return fmt.Sprintf("%s.errOpt()", recvVar), actualRetType, nil
		case "unwrapOr":
			return fmt.Sprintf("%s.unwrapOr(%s)", recvVar, argVars[0]), actualRetType, nil
		}
	}

	return "", nil, fmt.Errorf("codegen: unsupported Prelude method %s.%s", res.ReceiverType, res.Name)
}

func (e *fnEmitter) lookupCallerBound(paramName string, boundIdx int) *sir.NamedType {
	for _, tp := range e.fnTypeParams {
		if tp == nil || tp.IsEffectRow || tp.Name != paramName {
			continue
		}
		idx := 0
		for _, b := range tp.Bounds {
			if IsBuiltinEqOrOrd(b) {
				continue
			}
			if idx == boundIdx {
				return b
			}
			idx++
		}
	}
	return nil
}

func (e *fnEmitter) emitCallInterfaceMethod(call *cst.CallExpr, res *sir.CallResolution, actualRetType sir.Type) (string, sir.Type, error) {
	fe, ok := unwrapParens(call.Callee).(*cst.FieldExpr)
	if !ok || fe == nil {
		return "", nil, fmt.Errorf("codegen: interface method call missing FieldExpr callee")
	}
	sig := res.Sig
	recvType := sir.Prune(e.exprType(fe.X))
	ifaceTD := LookupTypeDecl(e.pe.prog, res.Module, res.ReceiverType)
	sp := formatSpanLiteral(e.filePath(), call.Span)
	ctxAt := fmt.Sprintf("%s.at(%s)", e.ctxVar, sp)

	// Direct concrete impl call when statically resolved (`res.Impl != nil`).
	if res.Impl != nil {
		implIdx, ok := e.pe.implIdxByRec[res.Impl]
		if !ok {
			return "", nil, fmt.Errorf("codegen: interface impl %s not indexed", res.Impl.ForType.String())
		}
		ifaceEnv := TypeEnv{}
		if ifaceTD != nil && res.Impl.Target != nil && len(res.Impl.Target.Args) > 0 {
			ifaceEnv = instantiateDeclEnv(ifaceTD, res.Impl.Target.Args, e.fnEnv)
		}
		var recvPlace *loweredPlace
		var recvVar string
		var err error
		if sig != nil && sig.SelfMutable {
			recvPlace, err = e.resolvePlace(fe.X)
			if err != nil {
				return "", nil, err
			}
			if recvPlace.diverged {
				return "shrUnit{}", actualRetType, nil
			}
		} else {
			if e.exprDiverges(fe.X) {
				_, rvErr := e.emitExpr(fe.X, nil)
				return "shrUnit{}", actualRetType, rvErr
			}
			rv, rvErr := e.emitExpr(fe.X, nil)
			if rvErr != nil {
				return "", nil, rvErr
			}
			recvVar = e.freshTemp("_irecv")
			e.emitLine(fmt.Sprintf("%s := %s", recvVar, rv))
		}
		nonSelf := nonSelfParams(sig.Params)
		valArgs, mutBindings, diverged, err := e.emitCallArgsWithMut(call.Args, nonSelf, ifaceEnv)
		if err != nil {
			return "", nil, err
		}
		if diverged {
			if recvVar != "" {
				e.emitLine("_ = " + recvVar)
			}
			if recvPlace != nil {
				for _, st := range recvPlace.steps {
					if st.isIndex && st.indexVar != "" {
						e.emitLine("_ = " + st.indexVar)
					}
				}
			}
			return "shrUnit{}", actualRetType, nil
		}
		var selfArg, selfTmp string
		if recvPlace != nil {
			selfTmp = e.freshTemp("_miself")
			e.emitLine(fmt.Sprintf("%s := %s", selfTmp, e.readPlaceExpr(recvPlace)))
			selfArg = "&" + selfTmp
		} else {
			selfArg = recvVar
		}
		allArgs := append([]string{ctxAt, "struct{}{}", selfArg}, valArgs...)
		resVar := e.freshTemp("_icall")
		e.emitLine(fmt.Sprintf("%s := %s(%s)", resVar, MangleImplFnIdx(implIdx, res.Name), strings.Join(allArgs, ", ")))
		if recvPlace != nil {
			e.writePlaceExpr(recvPlace, selfTmp)
		}
		if err := e.emitMutWriteBacks(mutBindings); err != nil {
			return "", nil, err
		}
		if sig != nil && actualRetType != nil {
			resVar, err = e.adaptValue(resVar, sig.Return, ifaceEnv, actualRetType, e.fnEnv)
			if err != nil {
				return "", nil, err
			}
		}
		return resVar, actualRetType, nil
	}

	// Generic type parameter witness dispatch (`_w_<BoundParamName>_<BoundIndex>.shrO_<Name>`).
	witnessVar := MangleWitnessParam(res.BoundParamName, res.BoundIndex)
	ifaceEnv := e.fnEnv
	if bound := e.lookupCallerBound(res.BoundParamName, res.BoundIndex); bound != nil && ifaceTD != nil {
		ifaceEnv = instantiateDeclEnv(ifaceTD, bound.Args, e.fnEnv)
	}

	var recvPlace *loweredPlace
	var recvVar string
	var err error
	if sig != nil && sig.SelfMutable {
		recvPlace, err = e.resolvePlace(fe.X)
		if err != nil {
			return "", nil, err
		}
		if recvPlace.diverged {
			return "shrUnit{}", actualRetType, nil
		}
	} else {
		if e.exprDiverges(fe.X) {
			_, rvErr := e.emitExpr(fe.X, nil)
			return "shrUnit{}", actualRetType, rvErr
		}
		rv, rvErr := e.emitExpr(fe.X, nil)
		if rvErr != nil {
			return "", nil, rvErr
		}
		recvVar = e.freshTemp("_wrecv")
		e.emitLine(fmt.Sprintf("%s := %s", recvVar, rv))
	}

	var nonSelf []*sir.ParamInfo
	if sig != nil {
		nonSelf = nonSelfParams(sig.Params)
	}
	valArgs, mutBindings, diverged, err := e.emitCallArgsWithMut(call.Args, nonSelf, ifaceEnv)
	if err != nil {
		return "", nil, err
	}
	if diverged {
		if recvVar != "" {
			e.emitLine("_ = " + recvVar)
		}
		if recvPlace != nil {
			for _, st := range recvPlace.steps {
				if st.isIndex && st.indexVar != "" {
					e.emitLine("_ = " + st.indexVar)
				}
			}
		}
		return "shrUnit{}", actualRetType, nil
	}
	if recvPlace != nil {
		recvVar = e.freshTemp("_wmrecv")
		e.emitLine(fmt.Sprintf("%s := %s", recvVar, e.readPlaceExpr(recvPlace)))
	}

	allArgs := append([]string{ctxAt, "struct{}{}", recvVar}, valArgs...)
	resVar := e.freshTemp("_wcall")
	if sig != nil && sig.SelfMutable {
		newSelfVar := e.freshTemp("_wns")
		e.emitLine(fmt.Sprintf("%s, %s := %s.%s(%s)", resVar, newSelfVar, witnessVar, MangleOp(res.Name), strings.Join(allArgs, ", ")))
		e.writePlaceExpr(recvPlace, fmt.Sprintf("%s.(%s)", newSelfVar, e.lowerType(recvType)))
	} else {
		e.emitLine(fmt.Sprintf("%s := %s.%s(%s)", resVar, witnessVar, MangleOp(res.Name), strings.Join(allArgs, ", ")))
	}
	if err := e.emitMutWriteBacks(mutBindings); err != nil {
		return "", nil, err
	}
	if sig != nil && actualRetType != nil {
		resVar, err = e.adaptValue(resVar, sig.Return, ifaceEnv, actualRetType, e.fnEnv)
		if err != nil {
			return "", nil, err
		}
	}
	return resVar, actualRetType, nil
}

func (e *fnEmitter) emitCallEffectOp(call *cst.CallExpr, res *sir.CallResolution, actualRetType sir.Type) (string, sir.Type, error) {
	fe, ok := unwrapParens(call.Callee).(*cst.FieldExpr)
	if !ok || fe == nil {
		return "", nil, fmt.Errorf("codegen: effect op call missing FieldExpr callee")
	}
	opSig := res.Sig
	if opSig == nil {
		return "", nil, fmt.Errorf("codegen: effect op %s.%s missing FnSig", res.ReceiverType, res.Name)
	}

	// 1. Obtain handler value (named effect from evScope OR Mode B / derived handle expr).
	var handlerVar string
	if res.EffectAtom != nil && res.EffectAtom.Kind == sir.AtomNamed {
		hExpr, err := e.packEv(sir.NewEffectRow(sir.NamedEffectAtom(res.Module, res.ReceiverType)), TypeEnv{})
		if err != nil {
			return "", nil, err
		}
		handlerVar = e.freshTemp("_eh")
		e.emitLine(fmt.Sprintf("%s := %s", handlerVar, hExpr))
	} else {
		if e.exprDiverges(fe.X) {
			_, err := e.emitExpr(fe.X, nil)
			return "shrUnit{}", actualRetType, err
		}
		hExpr, err := e.emitExpr(fe.X, nil)
		if err != nil {
			return "", nil, err
		}
		handlerVar = e.freshTemp("_eh")
		e.emitLine(fmt.Sprintf("%s := %s", handlerVar, hExpr))
	}

	// 2. Build boxed RowSubst for op-level `<effects R_j>` (P0-4) and pack `_ev_<R_j> any`.
	rowSubst := make(map[string]RowSubst)
	boxedRows := make(map[string]bool)
	var opRowEvArgs []string
	for _, tp := range opSig.TypeParams {
		if tp == nil || !tp.IsEffectRow {
			continue
		}
		var instRow *sir.EffectRow = sir.EmptyEffectRow()
		for _, ri := range res.RowInstantiations {
			if ri.Param == tp.Name && ri.Row != nil {
				instRow = ri.Row
				break
			}
		}
		renamedInstRow := renameEffectRow(instRow, e.fnEnv.RowRename)
		rowSubst[tp.Name] = RowSubst{Row: renamedInstRow, Boxed: true}
		boxedRows[tp.Name] = true

		packed, pErr := e.packEv(instRow, e.fnEnv)
		if pErr != nil {
			return "", nil, pErr
		}
		opRowEvArgs = append(opRowEvArgs, "any("+packed+")")
	}
	opCallEnv := TypeEnv{
		RowSubst:  rowSubst,
		BoxedRows: boxedRows,
	}

	// 3. Evaluate arguments left-to-right and adapt to boxed op param types.
	nonSelf := nonSelfParams(opSig.Params)
	valArgs, mutBindings, diverged, err := e.emitCallArgsWithMut(call.Args, nonSelf, opCallEnv)
	if err != nil {
		return "", nil, err
	}
	if diverged {
		e.emitLine("_ = " + handlerVar)
		return "shrUnit{}", actualRetType, nil
	}

	sp := formatSpanLiteral(e.filePath(), call.Span)
	var allArgs []string
	allArgs = append(allArgs, e.ctxVar, sp, handlerVar)
	allArgs = append(allArgs, opRowEvArgs...)
	allArgs = append(allArgs, valArgs...)

	resVar := e.freshTemp("_eop")
	e.emitLine(fmt.Sprintf("%s := %s(%s)", resVar, mangleInvokeEffectOp(res.Module, res.ReceiverType, res.Name), strings.Join(allArgs, ", ")))

	if err := e.emitMutWriteBacks(mutBindings); err != nil {
		return "", nil, err
	}

	adapted, err := e.adaptValue(resVar, opSig.Return, opCallEnv, actualRetType, e.fnEnv)
	return adapted, actualRetType, err
}

func (e *fnEmitter) emitCallClosure(call *cst.CallExpr, actualRetType sir.Type) (string, sir.Type, error) {
	if e.exprDiverges(call.Callee) {
		_, err := e.emitExpr(call.Callee, nil)
		return "shrUnit{}", actualRetType, err
	}
	calleeExpr, err := e.emitExpr(call.Callee, nil)
	if err != nil {
		return "", nil, err
	}
	calleeVar := e.freshTemp("_clv")
	e.emitLine(fmt.Sprintf("%s := %s", calleeVar, calleeExpr))

	ft, ok := sir.Prune(e.exprType(call.Callee)).(*sir.FnType)
	if !ok || ft == nil {
		return "", nil, fmt.Errorf("codegen: closure call callee missing FnType")
	}

	formalParams := make([]*sir.ParamInfo, len(ft.Params))
	for i, p := range ft.Params {
		formalParams[i] = &sir.ParamInfo{Name: p.Name, Type: p.Type, Mutable: p.Mutable}
	}

	valArgs, mutBindings, diverged, err := e.emitCallArgsWithMut(call.Args, formalParams, e.fnEnv)
	if err != nil {
		return "", nil, err
	}
	if diverged {
		e.emitLine("_ = " + calleeVar)
		return "shrUnit{}", actualRetType, nil
	}

	evExpr, err := e.packEv(ft.Effects, e.fnEnv)
	if err != nil {
		return "", nil, err
	}

	sp := formatSpanLiteral(e.filePath(), call.Span)
	allArgs := append([]string{fmt.Sprintf("%s.at(%s)", e.ctxVar, sp), evExpr}, valArgs...)
	resVar := e.freshTemp("_clres")
	e.emitLine(fmt.Sprintf("%s := %s(%s)", resVar, calleeVar, strings.Join(allArgs, ", ")))

	if err := e.emitMutWriteBacks(mutBindings); err != nil {
		return "", nil, err
	}

	adapted, err := e.adaptValue(resVar, ft.Return, e.fnEnv, actualRetType, e.fnEnv)
	return adapted, actualRetType, err
}

// -----------------------------------------------------------------------------
// Call Argument Evaluation, Generic Instantiation & Helper Utilities
// -----------------------------------------------------------------------------

func (e *fnEmitter) emitCallArgsWithMut(
	args []*cst.CallArg,
	formalParams []*sir.ParamInfo,
	calleeEnv TypeEnv,
) ([]string, []mutArgBinding, bool, error) {
	valArgs := make([]string, len(args))
	var mutBindings []mutArgBinding

	discardPrior := func() {
		for _, av := range valArgs {
			if av != "" {
				e.emitLine("_ = " + av)
			}
		}
		for _, mb := range mutBindings {
			if mb.place != nil {
				for _, st := range mb.place.steps {
					if st.isIndex && st.indexVar != "" {
						e.emitLine("_ = " + st.indexVar)
					}
				}
			}
		}
	}

	// Pass 1 (P0-6): resolve `mut` places and evaluate non-`mut` args strictly left-to-right.
	for i, arg := range args {
		if arg == nil {
			continue
		}
		var dstType sir.Type
		if i < len(formalParams) && formalParams[i] != nil {
			dstType = formalParams[i].Type
		}
		if arg.Mutable {
			pl, err := e.resolvePlace(arg.Value)
			if err != nil {
				return nil, nil, false, err
			}
			if pl.diverged {
				discardPrior()
				return nil, nil, true, nil
			}
			mutBindings = append(mutBindings, mutArgBinding{
				argIndex: i,
				place:    pl,
				srcType:  e.exprType(arg.Value),
				dstType:  dstType,
				dstEnv:   calleeEnv,
			})
		} else {
			if e.exprDiverges(arg.Value) {
				discardPrior()
				if _, err := e.emitExpr(arg.Value, nil); err != nil {
					return nil, nil, false, err
				}
				return nil, nil, true, nil
			}
			v, err := e.emitExpr(arg.Value, nil)
			if err != nil {
				return nil, nil, false, err
			}
			if dstType != nil {
				v, err = e.adaptValue(v, e.effectiveExprType(arg.Value), e.fnEnv, dstType, calleeEnv)
				if err != nil {
					return nil, nil, false, err
				}
			}
			av := e.freshTemp("_arg")
			e.emitLine(fmt.Sprintf("%s := %s", av, v))
			valArgs[i] = av
		}
	}

	// Pass 2: read `mut` places into copy-in addressable temps after all non-`mut` args finish.
	for k := range mutBindings {
		mb := &mutBindings[k]
		raw := e.readPlaceExpr(mb.place)
		if mb.dstType != nil {
			var err error
			raw, err = e.adaptValue(raw, mb.srcType, e.fnEnv, mb.dstType, mb.dstEnv)
			if err != nil {
				return nil, nil, false, err
			}
		}
		tmp := e.freshTemp("_mutArg")
		e.emitLine(fmt.Sprintf("%s := %s", tmp, raw))
		mb.tmpVar = tmp
		valArgs[mb.argIndex] = "&" + tmp
	}

	return valArgs, mutBindings, false, nil
}

func (e *fnEmitter) emitMutWriteBacks(mutBindings []mutArgBinding) error {
	for _, mb := range mutBindings {
		val := mb.tmpVar
		if mb.dstType != nil && mb.srcType != nil {
			var err error
			val, err = e.adaptValue(val, mb.dstType, mb.dstEnv, mb.srcType, e.fnEnv)
			if err != nil {
				return err
			}
		}
		e.writePlaceExpr(mb.place, val)
	}
	return nil
}

func (e *fnEmitter) buildInstantiationArgs(
	typeParams []*sir.TypeParamInfo,
	typeInsts []sir.Type,
	rowInsts []sir.RowInstantiation,
	witnesses []sir.BoundWitness,
) (calleeEnv TypeEnv, goTypeArgs []string, trArgs []string, wArgs []string, err error) {
	if len(typeParams) == 0 {
		return TypeEnv{}, nil, nil, nil, nil
	}

	typeSubst := make(map[string]sir.Type)
	rowSubst := make(map[string]RowSubst)

	dataIdx := 0
	for _, tp := range typeParams {
		if tp == nil {
			continue
		}
		if tp.IsEffectRow {
			var inst sir.RowInstantiation
			found := false
			for _, ri := range rowInsts {
				if ri.Param == tp.Name {
					inst = ri
					found = true
					break
				}
			}
			if !found {
				inst = sir.RowInstantiation{Param: tp.Name, Row: sir.EmptyEffectRow()}
			}
			renamedRow := renameEffectRow(inst.Row, e.fnEnv.RowRename)
			rowSubst[tp.Name] = RowSubst{Row: renamedRow, Boxed: inst.Boxed}
			if inst.Boxed {
				goTypeArgs = append(goTypeArgs, "any")
			} else {
				goTypeArgs = append(goTypeArgs, LowerEvType(renamedRow, TypeEnv{}))
			}
		} else {
			var actualT sir.Type = sir.TypeUnit
			if dataIdx < len(typeInsts) && typeInsts[dataIdx] != nil {
				actualT = sir.Prune(typeInsts[dataIdx])
			}
			dataIdx++
			typeSubst[tp.Name] = actualT
			goTypeArgs = append(goTypeArgs, e.lowerType(actualT))
			trArgs = append(trArgs, e.typeRep(actualT))
		}
	}

	// Build interface witness arguments in exact LowerSigParams order.
	for _, tp := range typeParams {
		if tp == nil || tp.IsEffectRow {
			continue
		}
		boundIdx := 0
		for _, b := range tp.Bounds {
			if IsBuiltinEqOrOrd(b) {
				continue
			}
			var matched *sir.BoundWitness
			for i := range witnesses {
				if witnesses[i].TypeParam == tp.Name && witnesses[i].BoundIndex == boundIdx {
					matched = &witnesses[i]
					break
				}
			}
			if matched == nil {
				return TypeEnv{}, nil, nil, nil, fmt.Errorf("codegen: missing BoundWitness for %s bound #%d (%s)", tp.Name, boundIdx, b.String())
			}
			if matched.Impl != nil {
				implIdx, ok := e.pe.implIdxByRec[matched.Impl]
				if !ok {
					return TypeEnv{}, nil, nil, nil, fmt.Errorf("codegen: witness impl %s not indexed", matched.Impl.ForType.String())
				}
				wArgs = append(wArgs, MangleImplDictIdx(implIdx))
			} else {
				wArgs = append(wArgs, MangleWitnessParam(matched.FromParam, matched.FromIndex))
			}
			boundIdx++
		}
	}

	calleeEnv = TypeEnv{
		TypeSubst: typeSubst,
		RowSubst:  rowSubst,
	}
	return calleeEnv, goTypeArgs, trArgs, wArgs, nil
}

func renameEffectRow(row *sir.EffectRow, rename map[string]string) *sir.EffectRow {
	if row == nil || len(rename) == 0 || len(row.Atoms) == 0 {
		return row
	}
	changed := false
	atoms := make([]sir.EffectAtom, len(row.Atoms))
	for i, a := range row.Atoms {
		if a.Kind == sir.AtomRowVar {
			if rn, ok := rename[a.Name]; ok && rn != "" && rn != a.Name {
				a.Name = rn
				changed = true
			}
		}
		atoms[i] = a
	}
	if !changed {
		return row
	}
	return sir.NewEffectRow(atoms...)
}

func (e *fnEmitter) resolveEffectDeclByName(name string) *sir.TypeDeclInfo {
	if e.mod != nil {
		if td, ok := e.mod.Types[name]; ok && td != nil && td.Kind == sir.SymEffect {
			return td
		}
		if imp := lookupModuleImport(e.mod, name); imp != nil {
			if td := LookupTypeDecl(e.pe.prog, imp.SourceModule, imp.SourceName); td != nil && td.Kind == sir.SymEffect {
				return td
			}
		}
	}
	return nil
}

func lookupModuleImport(mod *sir.Module, localName string) *sir.ImportBinding {
	if mod == nil {
		return nil
	}
	for _, imp := range mod.Imports {
		if imp != nil && imp.LocalName == localName {
			return imp
		}
	}
	return nil
}

func lookupActorStateField(td *sir.TypeDeclInfo, name string) *sir.FieldInfo {
	if td == nil {
		return nil
	}
	for _, st := range td.States {
		if st != nil && st.Name == name {
			return st
		}
	}
	return nil
}

func lookupActorCtorParam(td *sir.TypeDeclInfo, name string) *sir.ParamInfo {
	if td == nil {
		return nil
	}
	for _, cp := range td.CtorParams {
		if cp != nil && cp.Name == name {
			return cp
		}
	}
	return nil
}

func isPrimUnit(t sir.Type) bool {
	if t == nil {
		return true
	}
	pt, ok := sir.Prune(t).(*sir.PrimType)
	return ok && pt.Kind == sir.PrimUnit
}

func isASCIIUpperStart(s string) bool {
	return len(s) > 0 && s[0] >= 'A' && s[0] <= 'Z'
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

func substituteDeclTypeParamsLocal(t sir.Type, params []*sir.TypeParamInfo, args []sir.Type) sir.Type {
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
			na := substituteDeclTypeParamsLocal(a, params, args)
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
			np := substituteDeclTypeParamsLocal(p.Type, params, args)
			newParams[i] = sir.FnParamType{Name: p.Name, Type: np, Mutable: p.Mutable}
			if np != p.Type {
				changed = true
			}
		}
		newRet := substituteDeclTypeParamsLocal(v.Return, params, args)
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
