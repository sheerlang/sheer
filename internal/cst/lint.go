package cst

import (
	"fmt"
	"strings"
)

// Lint runs all CST-level lint and static syntax/structure checks on file and
// returns a deterministically sorted slice of diagnostics.
func Lint(file *File) []Diagnostic {
	if file == nil {
		return nil
	}

	l := &linter{
		file:                file.Path,
		topFns:              make(map[string]bool),
		actors:              make(map[string]bool),
		enumVariants:        map[string]bool{"Ok": true, "Err": true, "Some": true},
		declaredMethods:     make(map[string]bool),
		closureStructFields: make(map[string]bool),
	}
	l.collectFileSymbols(file)
	l.lintFile(file)
	SortDiagnostics(l.diags)
	return l.diags
}

// LintSource parses src and then runs Lint on the resulting AST, returning the
// parsed file and the merged, deterministically sorted diagnostics.
func LintSource(filename, src string) (*File, []Diagnostic) {
	file, parseDiags := Parse(filename, src)
	if file == nil {
		return nil, parseDiags
	}
	lintDiags := Lint(file)
	diags := make([]Diagnostic, 0, len(parseDiags)+len(lintDiags))
	diags = append(diags, parseDiags...)
	diags = append(diags, lintDiags...)
	SortDiagnostics(diags)
	return file, diags
}

type attrTarget int

const (
	targetModule attrTarget = iota
	targetStruct
	targetStructField
	targetEnum
	targetEnumVariant
	targetType
	targetConst
	targetEffect
	targetEffectOp
	targetInterface
	targetInterfaceMethod
	targetImpl
	targetImplMethod
	targetActor
	targetActorState
	targetActorMethod
	targetTopLevelFn
	targetValueMethodOrAssocFn
	targetWithExpr
)

func (t attrTarget) String() string {
	switch t {
	case targetModule:
		return "`module` declaration"
	case targetStruct:
		return "`struct` declaration"
	case targetStructField:
		return "`struct` field"
	case targetEnum:
		return "`enum` declaration"
	case targetEnumVariant:
		return "`enum` variant"
	case targetType:
		return "`type` declaration"
	case targetConst:
		return "`const` declaration"
	case targetEffect:
		return "`effect` declaration"
	case targetEffectOp:
		return "`effect` operation"
	case targetInterface:
		return "`interface` declaration"
	case targetInterfaceMethod:
		return "`interface` method"
	case targetImpl:
		return "`impl` declaration"
	case targetImplMethod:
		return "`impl` method"
	case targetActor:
		return "`actor` declaration"
	case targetActorState:
		return "`actor` state"
	case targetActorMethod:
		return "`actor` method"
	case targetTopLevelFn:
		return "top-level `fn` declaration"
	case targetValueMethodOrAssocFn:
		return "value method or associated function"
	case targetWithExpr:
		return "`with` expression"
	default:
		return "declaration"
	}
}

type linter struct {
	file                string
	diags               []Diagnostic
	topFns              map[string]bool
	actors              map[string]bool
	enumVariants        map[string]bool
	declaredMethods     map[string]bool
	closureStructFields map[string]bool
	scopes              []map[string]bool
	inSpawn             bool
	inTaskScope         bool
	hasMutSelf          bool
}

func (l *linter) errorf(code string, span Span, format string, args ...any) {
	l.diags = append(l.diags, Diagnostic{
		Code:     code,
		Severity: SeverityError,
		File:     l.file,
		Span:     span,
		Message:  fmt.Sprintf(format, args...),
	})
}

func (l *linter) pushScope() {
	l.scopes = append(l.scopes, make(map[string]bool))
}

func (l *linter) popScope() {
	if len(l.scopes) > 0 {
		l.scopes = l.scopes[:len(l.scopes)-1]
	}
}

func (l *linter) bindLocal(name string) {
	if name == "" || name == "_" || len(l.scopes) == 0 {
		return
	}
	l.scopes[len(l.scopes)-1][name] = true
}

func (l *linter) isLocalBound(name string) bool {
	for i := len(l.scopes) - 1; i >= 0; i-- {
		if l.scopes[i][name] {
			return true
		}
	}
	return false
}

func isTopLevelPlainFn(fn *FnDecl) bool {
	if fn == nil || fn.ReceiverType != "" {
		return false
	}
	for _, p := range fn.Params {
		if p != nil && p.IsSelf {
			return false
		}
	}
	return true
}

func unwrapParenType(ty TypeExpr) TypeExpr {
	for {
		p, ok := ty.(*ParenType)
		if !ok || p == nil {
			return ty
		}
		ty = p.Inner
	}
}

func unwrapParenExpr(expr Expr) Expr {
	for {
		p, ok := expr.(*ParenExpr)
		if !ok || p == nil {
			return expr
		}
		expr = p.Inner
	}
}

func isASCIIUpperStart(s string) bool {
	return len(s) > 0 && s[0] >= 'A' && s[0] <= 'Z'
}

func isASCIILowerStart(s string) bool {
	return len(s) > 0 && s[0] >= 'a' && s[0] <= 'z'
}

func isIdentStartByte(ch byte) bool {
	return (ch >= 'a' && ch <= 'z') || (ch >= 'A' && ch <= 'Z') || ch == '_'
}

func isIdentContByte(ch byte) bool {
	return isIdentStartByte(ch) || (ch >= '0' && ch <= '9')
}

func isUppercaseReceiver(expr Expr) bool {
	switch e := expr.(type) {
	case *IdentExpr:
		return isASCIIUpperStart(e.Name)
	case *FieldExpr:
		return isASCIIUpperStart(e.Field)
	default:
		return false
	}
}

func isValidAssignTarget(expr Expr, allowMutSelf bool) bool {
	if expr == nil {
		return false
	}
	switch e := expr.(type) {
	case *IdentExpr:
		return e.Name != "" && e.Name != "_"
	case *SelfExpr:
		return allowMutSelf
	case *FieldExpr:
		if _, isSelf := e.X.(*SelfExpr); isSelf {
			return true
		}
		return isValidAssignTarget(e.X, allowMutSelf)
	case *IndexExpr:
		return isValidAssignTarget(e.X, allowMutSelf)
	default:
		return false
	}
}

func (l *linter) collectFileSymbols(file *File) {
	for _, decl := range file.Decls {
		switch d := decl.(type) {
		case *FnDecl:
			if d.Name == "" {
				continue
			}
			if isTopLevelPlainFn(d) {
				l.topFns[d.Name] = true
			} else {
				l.declaredMethods[d.Name] = true
			}
		case *ActorDecl:
			if d.Name != "" {
				l.actors[d.Name] = true
			}
			for _, st := range d.States {
				if st != nil && st.Name != "" {
					if _, isFn := unwrapParenType(st.Type).(*FnType); isFn {
						l.closureStructFields[st.Name] = true
					}
				}
			}
			for _, m := range d.Methods {
				if m != nil && m.Name != "" {
					l.declaredMethods[m.Name] = true
				}
			}
		case *EnumDecl:
			for _, v := range d.Variants {
				if v != nil && v.Name != "" {
					l.enumVariants[v.Name] = true
				}
			}
		case *StructDecl:
			for _, f := range d.Fields {
				if f != nil && f.Name != "" {
					if _, isFn := unwrapParenType(f.Type).(*FnType); isFn {
						l.closureStructFields[f.Name] = true
					}
				}
			}
		case *ImplDecl:
			for _, m := range d.Methods {
				if m != nil && m.Name != "" {
					l.declaredMethods[m.Name] = true
				}
			}
		case *EffectDecl:
			for _, op := range d.Ops {
				if op != nil && op.Name != "" {
					l.declaredMethods[op.Name] = true
				}
			}
		case *InterfaceDecl:
			for _, m := range d.Methods {
				if m != nil && m.Name != "" {
					l.declaredMethods[m.Name] = true
				}
			}
		}
	}
}

func (l *linter) checkRetiredIdent(name string, span Span) {
	if name != "" && IsRetiredToken(name) {
		l.errorf("SHR-LINT-RETIRED-001", span, "identifier %q is a retired/forbidden Sheer keyword", name)
	}
}

func (l *linter) checkRetiredPath(path []string, span Span) {
	for _, seg := range path {
		l.checkRetiredIdent(seg, span)
	}
}

// -----------------------------------------------------------------------------
// Attributes
// -----------------------------------------------------------------------------

func isNonRepeatableFlagAttr(name string) bool {
	switch name {
	case "sealed", "exclusive", "test", "sensitive", "idempotent":
		return true
	default:
		return false
	}
}

func isAttrAllowedOn(name string, target attrTarget) bool {
	switch name {
	case "doc":
		return target != targetWithExpr
	case "why":
		return true
	case "sealed":
		return target == targetEffect
	case "exclusive":
		return target == targetActorMethod || target == targetImplMethod
	case "test":
		return target == targetTopLevelFn
	case "sensitive":
		return target == targetType || target == targetStruct || target == targetEnum || target == targetStructField
	case "idempotent":
		switch target {
		case targetTopLevelFn, targetValueMethodOrAssocFn, targetActorMethod, targetEffectOp, targetInterfaceMethod, targetImplMethod:
			return true
		default:
			return false
		}
	default:
		return false
	}
}

func stringLitContent(s *StringLit) string {
	raw := s.Raw
	if s.Multiline {
		if strings.HasPrefix(raw, `"""`) {
			raw = raw[3:]
		}
		if strings.HasSuffix(raw, `"""`) {
			raw = raw[:len(raw)-3]
		}
		return raw
	}
	if strings.HasPrefix(raw, `"`) {
		raw = raw[1:]
	}
	if strings.HasSuffix(raw, `"`) {
		raw = raw[:len(raw)-1]
	}
	return raw
}

func (l *linter) lintAttrs(attrs []*Attr, target attrTarget) {
	seenFlags := make(map[string]bool)
	for _, attr := range attrs {
		if attr == nil {
			continue
		}
		// Walk argument expressions for general expression lints.
		for _, arg := range attr.Args {
			l.lintExpr(arg)
		}

		// SHR-LINT-ATTR-001: Unknown or retired attribute.
		if !IsStandardAttribute(attr.Name) {
			if IsRetiredToken("@" + attr.Name) {
				l.errorf("SHR-LINT-ATTR-001", attr.Span, "attribute \"@%s\" is retired/forbidden in Sheer", attr.Name)
			} else {
				l.errorf("SHR-LINT-ATTR-001", attr.Span, "unknown attribute \"@%s\"", attr.Name)
			}
			continue
		}

		// SHR-LINT-ATTR-002: Attribute argument validation.
		switch attr.Name {
		case "doc", "why":
			if !attr.HasParens || len(attr.Args) != 1 {
				l.errorf("SHR-LINT-ATTR-002", attr.Span, "attribute \"@%s\" requires a single non-empty string literal argument", attr.Name)
			} else {
				strLit, ok := attr.Args[0].(*StringLit)
				if !ok {
					l.errorf("SHR-LINT-ATTR-002", attr.Span, "attribute \"@%s\" argument must be a string literal", attr.Name)
				} else if strings.TrimSpace(stringLitContent(strLit)) == "" {
					l.errorf("SHR-LINT-ATTR-002", attr.Span, "attribute \"@%s\" string argument must not be empty", attr.Name)
				}
			}
		case "sensitive", "test", "exclusive", "idempotent", "sealed":
			if attr.HasParens {
				l.errorf("SHR-LINT-ATTR-002", attr.Span, "attribute \"@%s\" does not accept arguments", attr.Name)
			}
		}

		// SHR-LINT-ATTR-003: Placement validation.
		if !isAttrAllowedOn(attr.Name, target) {
			l.errorf("SHR-LINT-ATTR-003", attr.Span, "attribute \"@%s\" is not allowed on %s", attr.Name, target.String())
		}

		// SHR-LINT-ATTR-004: Duplicate non-repeatable flag attribute.
		if isNonRepeatableFlagAttr(attr.Name) {
			if seenFlags[attr.Name] {
				l.errorf("SHR-LINT-ATTR-004", attr.Span, "duplicate attribute \"@%s\" on %s", attr.Name, target.String())
			} else {
				seenFlags[attr.Name] = true
			}
		}
	}
}

// -----------------------------------------------------------------------------
// File & Top-Level Declarations
// -----------------------------------------------------------------------------

func (l *linter) lintFile(file *File) {
	if file.Module != nil {
		l.lintAttrs(file.Module.Attrs, targetModule)
		l.checkRetiredPath(file.Module.Path, file.Module.Span)
	}
	for _, imp := range file.Imports {
		if imp == nil {
			continue
		}
		l.checkRetiredPath(imp.Path, imp.Span)
		l.checkRetiredIdent(imp.Alias, imp.Span)
		for _, item := range imp.Items {
			if item == nil {
				continue
			}
			l.checkRetiredIdent(item.Name, item.Span)
			l.checkRetiredIdent(item.Alias, item.Span)
		}
	}
	for _, decl := range file.Decls {
		l.lintDecl(decl)
	}
}

func (l *linter) lintDecl(decl Decl) {
	if decl == nil {
		return
	}
	switch d := decl.(type) {
	case *StructDecl:
		l.lintStructDecl(d)
	case *EnumDecl:
		l.lintEnumDecl(d)
	case *TypeDecl:
		l.lintTypeDecl(d)
	case *ConstDecl:
		l.lintConstDecl(d)
	case *EffectDecl:
		l.lintEffectDecl(d)
	case *InterfaceDecl:
		l.lintInterfaceDecl(d)
	case *ImplDecl:
		l.lintImplDecl(d)
	case *ActorDecl:
		l.lintActorDecl(d)
	case *FnDecl:
		target := targetTopLevelFn
		if !isTopLevelPlainFn(d) {
			target = targetValueMethodOrAssocFn
		}
		l.lintFnDecl(d, target, false)
	}
}

func (l *linter) lintTypeParams(tps []*TypeParam) {
	seen := make(map[string]bool, len(tps))
	for _, tp := range tps {
		if tp == nil {
			continue
		}
		l.checkRetiredIdent(tp.Name, tp.Span)
		if tp.Name != "" {
			if seen[tp.Name] {
				l.errorf("SHR-LINT-DUP-001", tp.Span, "duplicate type parameter %q", tp.Name)
			} else {
				seen[tp.Name] = true
			}
		}
		for _, b := range tp.Bounds {
			l.lintTypeExpr(b)
		}
	}
}

func (l *linter) lintStructDecl(d *StructDecl) {
	l.lintAttrs(d.Attrs, targetStruct)
	l.checkRetiredIdent(d.Name, d.Span)
	l.lintTypeParams(d.TypeParams)

	seenFields := make(map[string]bool, len(d.Fields))
	for _, f := range d.Fields {
		if f == nil {
			continue
		}
		l.lintAttrs(f.Attrs, targetStructField)
		l.checkRetiredIdent(f.Name, f.Span)
		if f.Name != "" {
			if seenFields[f.Name] {
				l.errorf("SHR-LINT-DUP-001", f.Span, "duplicate field %q in struct %q", f.Name, d.Name)
			} else {
				seenFields[f.Name] = true
			}
		}
		l.lintTypeExpr(f.Type)
	}
}

func (l *linter) lintEnumDecl(d *EnumDecl) {
	l.lintAttrs(d.Attrs, targetEnum)
	l.checkRetiredIdent(d.Name, d.Span)
	l.lintTypeParams(d.TypeParams)

	seenVariants := make(map[string]bool, len(d.Variants))
	for _, v := range d.Variants {
		if v == nil {
			continue
		}
		l.lintAttrs(v.Attrs, targetEnumVariant)
		l.checkRetiredIdent(v.Name, v.Span)
		if v.Name != "" {
			if seenVariants[v.Name] {
				l.errorf("SHR-LINT-DUP-001", v.Span, "duplicate variant %q in enum %q", v.Name, d.Name)
			} else {
				seenVariants[v.Name] = true
			}
		}
		for _, ty := range v.Payload {
			l.lintTypeExpr(ty)
		}
	}
}

func (l *linter) lintTypeDecl(d *TypeDecl) {
	l.lintAttrs(d.Attrs, targetType)
	l.checkRetiredIdent(d.Name, d.Span)
	l.lintTypeParams(d.TypeParams)
	l.lintTypeExpr(d.Inner)
	if d.Where != nil {
		l.pushScope()
		l.bindLocal("value")
		l.lintExpr(d.Where)
		l.popScope()
	}
}

func (l *linter) lintConstDecl(d *ConstDecl) {
	l.lintAttrs(d.Attrs, targetConst)
	l.checkRetiredIdent(d.Name, d.Span)
	l.lintTypeExpr(d.Type)
	l.lintExpr(d.Value)
}

func (l *linter) lintEffectDecl(d *EffectDecl) {
	l.lintAttrs(d.Attrs, targetEffect)
	l.checkRetiredIdent(d.Name, d.Span)
	seenOps := make(map[string]bool, len(d.Ops))
	for _, op := range d.Ops {
		if op == nil {
			continue
		}
		if op.Name != "" {
			if seenOps[op.Name] {
				l.errorf("SHR-LINT-DUP-001", op.Span, "duplicate operation %q in effect %q", op.Name, d.Name)
			} else {
				seenOps[op.Name] = true
			}
		}
		if op.Pub {
			l.errorf("SHR-LINT-IMPL-001", op.Span, "`pub` is not allowed on operation %q inside `effect` %q", op.Name, d.Name)
		}
		l.lintFnDecl(op, targetEffectOp, false)
	}
}

func (l *linter) lintInterfaceDecl(d *InterfaceDecl) {
	l.lintAttrs(d.Attrs, targetInterface)
	l.checkRetiredIdent(d.Name, d.Span)
	l.lintTypeParams(d.TypeParams)
	seenMethods := make(map[string]bool, len(d.Methods))
	for _, m := range d.Methods {
		if m == nil {
			continue
		}
		if m.Name != "" {
			if seenMethods[m.Name] {
				l.errorf("SHR-LINT-DUP-001", m.Span, "duplicate method %q in interface %q", m.Name, d.Name)
			} else {
				seenMethods[m.Name] = true
			}
		}
		if m.Pub {
			l.errorf("SHR-LINT-IMPL-001", m.Span, "`pub` is not allowed on method %q inside `interface` %q", m.Name, d.Name)
		}
		l.lintFnDecl(m, targetInterfaceMethod, false)
	}
}

func (l *linter) lintImplDecl(d *ImplDecl) {
	l.lintAttrs(d.Attrs, targetImpl)
	if d.Pub {
		l.errorf("SHR-LINT-IMPL-001", d.Span, "`pub` is not allowed on `impl` declarations")
	}
	l.lintTypeExpr(d.Target)
	l.lintTypeExpr(d.ForType)
	l.lintEffectClause(d.Effects)
	seenMethods := make(map[string]bool, len(d.Methods))
	for _, m := range d.Methods {
		if m == nil {
			continue
		}
		if m.Name != "" {
			if seenMethods[m.Name] {
				l.errorf("SHR-LINT-DUP-001", m.Span, "duplicate method %q in `impl`", m.Name)
			} else {
				seenMethods[m.Name] = true
			}
		}
		if m.Pub {
			l.errorf("SHR-LINT-IMPL-001", m.Span, "`pub` is not allowed on method %q inside `impl`", m.Name)
		}
		l.lintFnDecl(m, targetImplMethod, true)
	}
}

func (l *linter) lintActorDecl(d *ActorDecl) {
	l.lintAttrs(d.Attrs, targetActor)
	l.checkRetiredIdent(d.Name, d.Span)
	l.lintTypeParams(d.TypeParams)

	l.pushScope()
	defer l.popScope()

	seenParams := make(map[string]bool, len(d.Params))
	for _, p := range d.Params {
		if p == nil {
			continue
		}
		if p.IsSelf {
			l.errorf("SHR-LINT-SELF-001", p.Span, "`actor` constructor %q must not have a `self` parameter", d.Name)
		} else {
			l.checkRetiredIdent(p.Name, p.Span)
		}
		key := p.Name
		if p.IsSelf {
			key = "self"
		}
		if key != "" && key != "_" {
			if seenParams[key] {
				l.errorf("SHR-LINT-DUP-001", p.Span, "duplicate parameter %q in actor %q", key, d.Name)
			} else {
				seenParams[key] = true
			}
		}
		l.lintTypeExpr(p.Type)
		if !p.IsSelf {
			l.bindLocal(p.Name)
		}
	}

	for _, req := range d.Requires {
		if req != nil {
			l.lintExpr(req.Expr)
		}
	}

	seenStates := make(map[string]bool, len(d.States))
	for _, st := range d.States {
		if st == nil {
			continue
		}
		l.lintAttrs(st.Attrs, targetActorState)
		l.checkRetiredIdent(st.Name, st.Span)
		if st.Name != "" {
			if seenStates[st.Name] {
				l.errorf("SHR-LINT-DUP-001", st.Span, "duplicate state %q in actor %q", st.Name, d.Name)
			} else {
				seenStates[st.Name] = true
			}
		}
		l.lintTypeExpr(st.Type)
		l.lintExpr(st.Init)
	}

	for _, inv := range d.Invariants {
		if inv != nil {
			l.lintExpr(inv.Expr)
		}
	}

	seenMethods := make(map[string]bool, len(d.Methods))
	for _, m := range d.Methods {
		if m != nil && m.Name != "" {
			if seenMethods[m.Name] {
				l.errorf("SHR-LINT-DUP-001", m.Span, "duplicate method %q in actor %q", m.Name, d.Name)
			} else {
				seenMethods[m.Name] = true
			}
		}
		l.lintFnDecl(m, targetActorMethod, false)
	}
}

func (l *linter) lintSelfParams(fn *FnDecl, target attrTarget) {
	for i, p := range fn.Params {
		if p == nil || !p.IsSelf {
			continue
		}
		if i > 0 {
			l.errorf("SHR-LINT-SELF-001", p.Span, "`self` parameter is only allowed as the first parameter")
		}
	}

	var first *Param
	if len(fn.Params) > 0 {
		first = fn.Params[0]
	}

	switch target {
	case targetTopLevelFn, targetValueMethodOrAssocFn:
		if fn.ReceiverType != "" {
			if first != nil && first.IsSelf {
				l.errorf("SHR-LINT-SELF-001", first.Span, "associated function `%s.%s` must not have a `self` parameter", fn.ReceiverType, fn.Name)
			}
		} else {
			if first != nil && first.IsSelf && first.Type == nil {
				l.errorf("SHR-LINT-SELF-001", first.Span, "value method %q must specify an explicit receiver type on `self` (e.g. `self: Type`)", fn.Name)
			}
		}
	case targetImplMethod:
		if first == nil || !first.IsSelf {
			l.errorf("SHR-LINT-SELF-001", fn.Span, "`impl` method %q must have an untyped `self` first parameter", fn.Name)
		} else if first.Type != nil {
			l.errorf("SHR-LINT-SELF-001", first.Span, "`impl` method %q `self` parameter must not have a type annotation", fn.Name)
		}
	case targetActorMethod:
		if first == nil || !first.IsSelf {
			l.errorf("SHR-LINT-SELF-001", fn.Span, "`actor` method %q must have an untyped immutable `self` first parameter", fn.Name)
		} else {
			if first.Type != nil {
				l.errorf("SHR-LINT-SELF-001", first.Span, "`actor` method %q `self` parameter must not have a type annotation", fn.Name)
			}
			if first.Mutable {
				l.errorf("SHR-LINT-SELF-001", first.Span, "`actor` method %q `self` parameter must not be `mut`", fn.Name)
			}
		}
	case targetEffectOp:
		if first != nil && first.IsSelf {
			l.errorf("SHR-LINT-SELF-001", first.Span, "`effect` operation %q must not have a `self` parameter", fn.Name)
		}
	case targetInterfaceMethod:
		if first == nil || !first.IsSelf {
			l.errorf("SHR-LINT-SELF-001", fn.Span, "`interface` method %q must have an untyped `self` first parameter", fn.Name)
		} else if first.Type != nil {
			l.errorf("SHR-LINT-SELF-001", first.Span, "`interface` method %q `self` parameter must not have a type annotation", fn.Name)
		}
	}
}

func (l *linter) lintFnDecl(fn *FnDecl, target attrTarget, inImpl bool) {
	if fn == nil {
		return
	}
	l.lintAttrs(fn.Attrs, target)
	l.checkRetiredIdent(fn.ReceiverType, fn.Span)
	l.checkRetiredIdent(fn.Name, fn.Span)
	l.lintTypeParams(fn.TypeParams)
	l.lintSelfParams(fn, target)

	hasEnsures := false
	for _, c := range fn.Contracts {
		if c != nil && c.Kind == ClauseEnsures {
			hasEnsures = true
			break
		}
	}

	l.pushScope()
	defer l.popScope()

	seenParams := make(map[string]bool, len(fn.Params))
	for _, p := range fn.Params {
		if p == nil {
			continue
		}
		if p.IsSelf {
			if inImpl && p.Mutable {
				l.errorf("SHR-LINT-IMPL-002", p.Span, "`mut self` receiver is not allowed on `impl` method %q", fn.Name)
			}
		} else {
			l.checkRetiredIdent(p.Name, p.Span)
			if hasEnsures && p.Name == "result" {
				l.errorf("SHR-LINT-RESULT-001", p.Span, "parameter cannot be named \"result\" on function %q with an `ensures` clause", fn.Name)
			}
		}

		key := p.Name
		if p.IsSelf {
			key = "self"
		}
		if key != "" && key != "_" {
			if seenParams[key] {
				l.errorf("SHR-LINT-DUP-001", p.Span, "duplicate parameter %q in function %q", key, fn.Name)
			} else {
				seenParams[key] = true
			}
		}
		l.lintTypeExpr(p.Type)
		if !p.IsSelf {
			l.bindLocal(p.Name)
		}
	}

	l.lintTypeExpr(fn.ReturnType)
	l.lintEffectClause(fn.Effects)

	for _, c := range fn.Contracts {
		if c != nil {
			l.lintExpr(c.Expr)
		}
	}

	if fn.Body != nil {
		prevInSpawn := l.inSpawn
		prevInTaskScope := l.inTaskScope
		prevHasMutSelf := l.hasMutSelf
		l.inSpawn = false
		l.inTaskScope = false
		l.hasMutSelf = target == targetValueMethodOrAssocFn &&
			len(fn.Params) > 0 && fn.Params[0] != nil &&
			fn.Params[0].IsSelf && fn.Params[0].Mutable
		l.lintBlockExpr(fn.Body)
		l.inSpawn = prevInSpawn
		l.inTaskScope = prevInTaskScope
		l.hasMutSelf = prevHasMutSelf
	}
}

// -----------------------------------------------------------------------------
// Types & Effect Clauses
// -----------------------------------------------------------------------------

func (l *linter) lintEffectClause(ec *EffectClause) {
	if ec == nil {
		return
	}
	seen := make(map[string]bool, len(ec.Items))
	for _, item := range ec.Items {
		if item == nil {
			continue
		}
		var key, label string
		switch item.Kind {
		case EffectNamed:
			l.checkRetiredPath(item.Path, item.Span)
			if len(item.Path) > 0 {
				label = strings.Join(item.Path, ".")
				key = "named:" + label
			}
		case EffectSuspends:
			label = "suspends"
			key = "suspends"
		case EffectStateful:
			label = "stateful"
			key = "stateful"
		case EffectUses:
			l.checkRetiredIdent(item.UsesParam, item.Span)
			if item.UsesParam != "" {
				label = "uses(" + item.UsesParam + ")"
				key = "uses:" + item.UsesParam
			}
		}
		if key != "" {
			if seen[key] {
				l.errorf("SHR-LINT-DUP-001", item.Span, "duplicate effect %q in `effects` clause", label)
			} else {
				seen[key] = true
			}
		}
	}
}

func (l *linter) lintTypeExpr(ty TypeExpr) {
	if ty == nil {
		return
	}
	switch t := ty.(type) {
	case *NamedType:
		l.checkRetiredPath(t.Path, t.Span)
		for _, arg := range t.TypeArgs {
			l.lintTypeExpr(arg)
		}
	case *FnType:
		for _, p := range t.Params {
			l.lintTypeExpr(p)
		}
		l.lintTypeExpr(t.ReturnType)
		l.lintEffectClause(t.Effects)
	case *ParenType:
		l.lintTypeExpr(t.Inner)
	}
}

// -----------------------------------------------------------------------------
// Statements
// -----------------------------------------------------------------------------

func (l *linter) lintBlockExpr(b *BlockExpr) {
	if b == nil {
		return
	}
	l.pushScope()
	defer l.popScope()
	for _, stmt := range b.Stmts {
		l.lintStmt(stmt)
	}
}

func (l *linter) lintLoopContracts(contracts []*ContractClause) {
	seenDecreases := false
	for _, c := range contracts {
		if c == nil {
			continue
		}
		if c.Kind == ClauseDecreases {
			if seenDecreases {
				l.errorf("SHR-LINT-LOOP-001", c.Span, "loop may have at most one `decreases` clause")
			} else {
				seenDecreases = true
			}
		}
		l.lintExpr(c.Expr)
	}
}

func (l *linter) lintStmt(stmt Stmt) {
	if stmt == nil {
		return
	}
	switch s := stmt.(type) {
	case *LetStmt:
		l.lintTypeExpr(s.Type)
		l.lintExpr(s.Value)
		l.lintPattern(s.Pattern, true, make(map[string]bool))
	case *AssignStmt:
		if !isValidAssignTarget(s.Target, l.hasMutSelf) {
			targetSpan := s.Span
			if s.Target != nil {
				targetSpan = s.Target.NodeSpan()
			}
			l.errorf("SHR-LINT-ASSIGN-001", targetSpan, "invalid assignment target; expected a variable, field, or index place expression")
		}
		l.lintExpr(s.Target)
		l.lintExpr(s.Value)
	case *ReturnStmt:
		if l.inSpawn {
			l.errorf("SHR-LINT-SPAWN-001", s.Span, "`return` is not allowed directly inside `spawn { ... }`")
		}
		l.lintExpr(s.Value)
	case *WhileStmt:
		l.lintExpr(s.Cond)
		l.lintLoopContracts(s.Contracts)
		l.lintBlockExpr(s.Body)
	case *ForStmt:
		l.lintExpr(s.Iter)
		l.checkRetiredIdent(s.Var, s.Span)
		l.pushScope()
		l.bindLocal(s.Var)
		l.lintLoopContracts(s.Contracts)
		l.lintBlockExpr(s.Body)
		l.popScope()
	case *AssertStmt:
		l.lintExpr(s.Expr)
	case *ExprStmt:
		l.lintExpr(s.Expr)
	}
}

// -----------------------------------------------------------------------------
// Expressions
// -----------------------------------------------------------------------------

func (l *linter) lintStringInterpolation(s *StringLit) {
	if s == nil || s.Multiline {
		return
	}
	content := stringLitContent(s)
	for i := 0; i < len(content); {
		if content[i] == '\\' {
			i += 2
			continue
		}
		if content[i] == '$' && i+1 < len(content) && content[i+1] == '{' {
			i += 2
			start := i
			depth := 1
			inQuote := false
			for i < len(content) && depth > 0 {
				ch := content[i]
				if inQuote {
					if ch == '\\' {
						i += 2
						continue
					}
					if ch == '"' {
						inQuote = false
					}
					i++
					continue
				}
				switch ch {
				case '"':
					inQuote = true
				case '{':
					depth++
				case '}':
					depth--
					if depth == 0 {
						l.checkRetiredInInterpolation(content[start:i], s.Span)
					}
				}
				i++
			}
			continue
		}
		i++
	}
}

func (l *linter) checkRetiredInInterpolation(expr string, span Span) {
	inQuote := false
	for i := 0; i < len(expr); {
		ch := expr[i]
		if inQuote {
			if ch == '\\' {
				i += 2
				continue
			}
			if ch == '"' {
				inQuote = false
			}
			i++
			continue
		}
		if ch == '"' {
			inQuote = true
			i++
			continue
		}
		if isIdentStartByte(ch) {
			start := i
			i++
			for i < len(expr) && isIdentContByte(expr[i]) {
				i++
			}
			l.checkRetiredIdent(expr[start:i], span)
			continue
		}
		i++
	}
}

func (l *linter) lintExpr(expr Expr) {
	if expr == nil {
		return
	}
	switch e := expr.(type) {
	case *IdentExpr:
		l.checkRetiredIdent(e.Name, e.Span)
	case *StringLit:
		l.lintStringInterpolation(e)
	case *SelfExpr, *IntLit, *FloatLit, *BoolLit, *UnitLit:
		// Nothing to lint.
	case *ListLit:
		for _, elem := range e.Elements {
			l.lintExpr(elem)
		}
	case *StructLit:
		l.checkRetiredPath(e.TypePath, e.Span)
		seenFields := make(map[string]bool, len(e.Fields))
		for _, f := range e.Fields {
			if f == nil {
				continue
			}
			l.checkRetiredIdent(f.Name, f.Span)
			if f.Name != "" {
				if seenFields[f.Name] {
					l.errorf("SHR-LINT-DUP-001", f.Span, "duplicate field %q in struct literal", f.Name)
				} else {
					seenFields[f.Name] = true
				}
			}
			l.lintExpr(f.Value)
		}
	case *ParenExpr:
		l.lintExpr(e.Inner)
	case *UnaryExpr:
		l.lintExpr(e.Operand)
	case *BinaryExpr:
		l.lintExpr(e.Left)
		l.lintExpr(e.Right)
	case *RangeExpr:
		l.lintExpr(e.Start)
		l.lintExpr(e.End)
	case *CallExpr:
		l.lintCallExpr(e)
	case *FieldExpr:
		l.lintExpr(e.X)
		l.checkRetiredIdent(e.Field, e.Span)
	case *AwaitExpr:
		l.lintExpr(e.X)
	case *TryExpr:
		if l.inSpawn {
			l.errorf("SHR-LINT-SPAWN-001", e.Span, "postfix `?` is not allowed directly inside `spawn { ... }`")
		}
		l.lintExpr(e.X)
	case *IndexExpr:
		l.lintExpr(e.X)
		l.lintExpr(e.Index)
	case *BlockExpr:
		l.lintBlockExpr(e)
	case *IfExpr:
		l.lintExpr(e.Cond)
		l.lintBlockExpr(e.Then)
		l.lintExpr(e.Else)
	case *MatchExpr:
		l.lintExpr(e.Scrutinee)
		for _, arm := range e.Arms {
			if arm == nil {
				continue
			}
			l.pushScope()
			for _, pat := range arm.Patterns {
				l.lintPattern(pat, true, make(map[string]bool))
			}
			l.lintExpr(arm.Body)
			l.popScope()
		}
	case *WithExpr:
		l.lintAttrs(e.Attrs, targetWithExpr)
		if len(e.Bindings) == 0 {
			l.errorf("SHR-LINT-WITH-001", e.Span, "`with` expression must bind at least one effect handler")
		}
		seenEffects := make(map[string]bool, len(e.Bindings))
		for _, b := range e.Bindings {
			if b == nil {
				continue
			}
			l.checkRetiredIdent(b.Effect, b.Span)
			if b.Effect != "" {
				if seenEffects[b.Effect] {
					l.errorf("SHR-LINT-WITH-002", b.Span, "duplicate effect %q in `with` expression", b.Effect)
				} else {
					seenEffects[b.Effect] = true
				}
			}
			l.lintExpr(b.Handler)
		}
		l.lintBlockExpr(e.Body)
	case *TaskScopeExpr:
		prevInTaskScope := l.inTaskScope
		l.inTaskScope = true
		l.lintBlockExpr(e.Body)
		l.inTaskScope = prevInTaskScope
	case *SpawnExpr:
		if !l.inTaskScope {
			l.errorf("SHR-LINT-SPAWN-002", e.Span, "`spawn` is only allowed directly inside a `task scope` block, outside nested closures")
		}
		prevInSpawn := l.inSpawn
		l.inSpawn = true
		l.lintBlockExpr(e.Body)
		l.inSpawn = prevInSpawn
	case *ClosureExpr:
		l.pushScope()
		seenParams := make(map[string]bool, len(e.Params))
		for _, p := range e.Params {
			if p == nil {
				continue
			}
			l.checkRetiredIdent(p.Name, p.Span)
			if p.Name != "" && p.Name != "_" {
				if seenParams[p.Name] {
					l.errorf("SHR-LINT-DUP-001", p.Span, "duplicate parameter %q in closure", p.Name)
				} else {
					seenParams[p.Name] = true
				}
			}
			l.lintTypeExpr(p.Type)
			l.bindLocal(p.Name)
		}
		prevInSpawn := l.inSpawn
		prevInTaskScope := l.inTaskScope
		prevHasMutSelf := l.hasMutSelf
		l.inSpawn = false
		l.inTaskScope = false
		l.hasMutSelf = false
		l.lintExpr(e.Body)
		l.inSpawn = prevInSpawn
		l.inTaskScope = prevInTaskScope
		l.hasMutSelf = prevHasMutSelf
		l.popScope()
	case *ReturnExpr:
		if l.inSpawn {
			l.errorf("SHR-LINT-SPAWN-001", e.Span, "`return` is not allowed directly inside `spawn { ... }`")
		}
		l.lintExpr(e.Value)
	case *QuantifierExpr:
		l.checkRetiredIdent(e.Var, e.Span)
		l.lintTypeExpr(e.Type)
		l.lintExpr(e.Domain)
		l.pushScope()
		l.bindLocal(e.Var)
		l.lintExpr(e.Body)
		l.popScope()
	}
}

func (l *linter) lintCallExpr(call *CallExpr) {
	l.lintExpr(call.Callee)

	someLabeled := false
	someUnlabeled := false
	seenLabels := make(map[string]bool, len(call.Args))

	for _, arg := range call.Args {
		if arg == nil {
			continue
		}
		if arg.Label != "" {
			someLabeled = true
			l.checkRetiredIdent(arg.Label, arg.Span)
			if seenLabels[arg.Label] {
				l.errorf("SHR-LINT-LABEL-003", arg.Span, "duplicate argument label %q in call", arg.Label)
			} else {
				seenLabels[arg.Label] = true
			}
		} else {
			someUnlabeled = true
		}
		l.lintExpr(arg.Value)
	}

	if len(call.Args) == 1 && someLabeled {
		l.errorf("SHR-LINT-LABEL-001", call.Args[0].Span, "single-argument calls must not use an argument label (%q)", call.Args[0].Label)
		return
	}

	if len(call.Args) >= 2 {
		switch callee := unwrapParenExpr(call.Callee).(type) {
		case *ClosureExpr:
			if someLabeled {
				l.errorf("SHR-LINT-LABEL-005", call.Span, "closure or function-value calls must not use argument labels")
			}
			return
		case *IdentExpr:
			if l.isLocalBound(callee.Name) {
				if someLabeled {
					l.errorf("SHR-LINT-LABEL-005", call.Span, "closure or function-value calls must not use argument labels")
				}
				return
			}
			if l.enumVariants[callee.Name] && !l.actors[callee.Name] {
				if someLabeled {
					l.errorf("SHR-LINT-LABEL-005", call.Span, "enum variant constructors must not use argument labels")
				}
				return
			}
			if someLabeled && someUnlabeled {
				l.errorf("SHR-LINT-LABEL-002", call.Span, "call cannot mix labeled and unlabeled arguments")
				return
			}
			if !someLabeled && (l.topFns[callee.Name] || l.actors[callee.Name]) {
				l.errorf("SHR-LINT-LABEL-004", call.Span, "calls to %q with 2 or more arguments must label all arguments", callee.Name)
			}
		case *FieldExpr:
			if isASCIIUpperStart(callee.Field) {
				if isUppercaseReceiver(callee.X) {
					if someLabeled {
						l.errorf("SHR-LINT-LABEL-005", call.Span, "enum variant constructors must not use argument labels")
					}
					return
				}
				if someLabeled && someUnlabeled {
					l.errorf("SHR-LINT-LABEL-002", call.Span, "call cannot mix labeled and unlabeled arguments")
				}
				return
			}
			if someLabeled && someUnlabeled {
				l.errorf("SHR-LINT-LABEL-002", call.Span, "call cannot mix labeled and unlabeled arguments")
				return
			}
			if !someLabeled && isASCIILowerStart(callee.Field) {
				if isUppercaseReceiver(callee.X) {
					l.errorf("SHR-LINT-LABEL-004", call.Span, "calls to `.%s` with 2 or more arguments must label all arguments", callee.Field)
				} else if l.declaredMethods[callee.Field] && !l.closureStructFields[callee.Field] {
					l.errorf("SHR-LINT-LABEL-004", call.Span, "calls to `.%s` with 2 or more arguments must label all arguments", callee.Field)
				}
			}
		default:
			if someLabeled && someUnlabeled {
				l.errorf("SHR-LINT-LABEL-002", call.Span, "call cannot mix labeled and unlabeled arguments")
			}
		}
	}
}

// -----------------------------------------------------------------------------
// Patterns
// -----------------------------------------------------------------------------

func (l *linter) lintPattern(pat Pattern, bind bool, seen map[string]bool) {
	if pat == nil {
		return
	}
	switch p := pat.(type) {
	case *WildcardPattern:
		// Nothing to lint.
	case *IdentPattern:
		l.checkRetiredIdent(p.Name, p.Span)
		if p.Name != "" && p.Name != "_" && !isASCIIUpperStart(p.Name) {
			if seen != nil {
				if seen[p.Name] {
					l.errorf("SHR-LINT-DUP-001", p.Span, "duplicate pattern binding %q", p.Name)
				} else {
					seen[p.Name] = true
				}
			}
			if bind {
				l.bindLocal(p.Name)
			}
		}
	case *LiteralPattern:
		l.lintExpr(p.Literal)
	case *VariantPattern:
		l.checkRetiredPath(p.Path, p.Span)
		for _, arg := range p.Args {
			l.lintPattern(arg, bind, seen)
		}
	}
}
