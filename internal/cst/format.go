package cst

import (
	"strings"
	"unicode/utf8"
)

const (
	indentUnit   = "    "
	maxLineWidth = 100
)

// Format deterministically formats a parsed Sheer CST/AST File into canonical
// Sheer source text using 4-space indentation and LF line endings.
func Format(file *File) string {
	if file == nil {
		return ""
	}
	f := &formatter{
		widthCache: make(map[Node]int),
	}
	f.formatFile(file)
	return f.buf.String()
}

// FormatSource lexes, parses, and formats Sheer source text.
// If lexing or parsing produces any SeverityError diagnostic, FormatSource
// returns an empty string and the sorted diagnostics.
func FormatSource(filename, src string) (string, []Diagnostic) {
	file, diags := Parse(filename, src)
	if HasErrors(diags) {
		return "", diags
	}
	return Format(file), diags
}

type formatter struct {
	buf        strings.Builder
	widthCache map[Node]int
}

func indentStr(level int) string {
	if level <= 0 {
		return ""
	}
	return strings.Repeat(indentUnit, level)
}

func runeLen(s string) int {
	return utf8.RuneCountInString(s)
}

func colAfter(s string, startCol int) int {
	if idx := strings.LastIndexByte(s, '\n'); idx >= 0 {
		return runeLen(s[idx+1:])
	}
	return startCol + runeLen(s)
}

func (f *formatter) formatFile(file *File) {
	hasPrevSection := false

	if file.Module != nil {
		f.writeModuleDecl(file.Module)
		hasPrevSection = true
	}

	if len(file.Imports) > 0 {
		if hasPrevSection {
			f.buf.WriteByte('\n')
		}
		for _, imp := range file.Imports {
			f.writeImportDecl(imp)
		}
		hasPrevSection = true
	}

	if len(file.Decls) > 0 {
		if hasPrevSection {
			f.buf.WriteByte('\n')
		}
		for i, decl := range file.Decls {
			if i > 0 {
				f.buf.WriteByte('\n')
			}
			f.writeDecl(decl)
		}
	}
}

func (f *formatter) writeAttrs(attrs []*Attr, indent int) {
	ind := indentStr(indent)
	for _, attr := range attrs {
		f.buf.WriteString(ind)
		f.buf.WriteString(f.formatAttrInline(attr, indent, indent*4))
		f.buf.WriteByte('\n')
	}
}

func (f *formatter) formatAttrInline(attr *Attr, indent int, col int) string {
	var b strings.Builder
	b.WriteByte('@')
	b.WriteString(attr.Name)
	if attr.HasParens || len(attr.Args) > 0 {
		b.WriteByte('(')
		curCol := col + runeLen(b.String())
		for i, arg := range attr.Args {
			if i > 0 {
				b.WriteString(", ")
				curCol += 2
			}
			s := f.formatExpr(arg, indent, curCol, false)
			b.WriteString(s)
			curCol = colAfter(s, curCol)
		}
		b.WriteByte(')')
	}
	return b.String()
}

func (f *formatter) writeModuleDecl(mod *ModuleDecl) {
	f.writeAttrs(mod.Attrs, 0)
	f.buf.WriteString("module ")
	f.buf.WriteString(strings.Join(mod.Path, "."))
	f.buf.WriteByte('\n')
}

func (f *formatter) writeImportDecl(imp *ImportDecl) {
	f.buf.WriteString("import ")
	f.buf.WriteString(strings.Join(imp.Path, "."))
	if imp.Items != nil {
		f.buf.WriteString(".{")
		for i, item := range imp.Items {
			if i > 0 {
				f.buf.WriteString(", ")
			}
			f.buf.WriteString(item.Name)
			if item.Alias != "" {
				f.buf.WriteString(" as ")
				f.buf.WriteString(item.Alias)
			}
		}
		f.buf.WriteByte('}')
	} else if imp.Alias != "" {
		f.buf.WriteString(" as ")
		f.buf.WriteString(imp.Alias)
	}
	f.buf.WriteByte('\n')
}

func (f *formatter) writeDecl(decl Decl) {
	switch d := decl.(type) {
	case *StructDecl:
		f.writeStructDecl(d)
	case *EnumDecl:
		f.writeEnumDecl(d)
	case *TypeDecl:
		f.writeTypeDecl(d)
	case *ConstDecl:
		f.writeConstDecl(d)
	case *EffectDecl:
		f.writeEffectDecl(d)
	case *InterfaceDecl:
		f.writeInterfaceDecl(d)
	case *ImplDecl:
		f.writeImplDecl(d)
	case *ActorDecl:
		f.writeActorDecl(d)
	case *FnDecl:
		f.writeFnDecl(d, 0)
	}
}

func (f *formatter) writeStructDecl(d *StructDecl) {
	f.writeAttrs(d.Attrs, 0)
	if d.Pub {
		f.buf.WriteString("pub ")
	}
	f.buf.WriteString("struct ")
	f.buf.WriteString(d.Name)
	f.buf.WriteString(f.formatTypeParams(d.TypeParams))
	if len(d.Fields) == 0 {
		f.buf.WriteString(" {}\n")
		return
	}
	f.buf.WriteString(" {\n")
	for _, field := range d.Fields {
		f.writeAttrs(field.Attrs, 1)
		f.buf.WriteString(indentStr(1))
		if field.Pub {
			f.buf.WriteString("pub ")
		}
		f.buf.WriteString(field.Name)
		f.buf.WriteString(": ")
		f.buf.WriteString(f.formatType(field.Type))
		f.buf.WriteString(",\n")
	}
	f.buf.WriteString("}\n")
}

func (f *formatter) writeEnumDecl(d *EnumDecl) {
	f.writeAttrs(d.Attrs, 0)
	if d.Pub {
		f.buf.WriteString("pub ")
	}
	f.buf.WriteString("enum ")
	f.buf.WriteString(d.Name)
	f.buf.WriteString(f.formatTypeParams(d.TypeParams))
	if len(d.Variants) == 0 {
		f.buf.WriteString(" {}\n")
		return
	}
	f.buf.WriteString(" {\n")
	for _, v := range d.Variants {
		f.writeAttrs(v.Attrs, 1)
		f.buf.WriteString(indentStr(1))
		f.buf.WriteString(v.Name)
		if len(v.Payload) > 0 {
			f.buf.WriteByte('(')
			for i, ty := range v.Payload {
				if i > 0 {
					f.buf.WriteString(", ")
				}
				f.buf.WriteString(f.formatType(ty))
			}
			f.buf.WriteByte(')')
		}
		f.buf.WriteString(",\n")
	}
	f.buf.WriteString("}\n")
}

func (f *formatter) writeTypeDecl(d *TypeDecl) {
	f.writeAttrs(d.Attrs, 0)
	var line strings.Builder
	if d.Pub {
		line.WriteString("pub ")
	}
	line.WriteString("type ")
	line.WriteString(d.Name)
	line.WriteString(f.formatTypeParams(d.TypeParams))
	line.WriteByte('(')
	line.WriteString(f.formatType(d.Inner))
	line.WriteByte(')')
	if d.Where != nil {
		line.WriteString(" where ")
		line.WriteString(f.formatExpr(d.Where, 0, runeLen(line.String()), false))
	}
	f.buf.WriteString(line.String())
	f.buf.WriteByte('\n')
}

func (f *formatter) writeConstDecl(d *ConstDecl) {
	f.writeAttrs(d.Attrs, 0)
	var line strings.Builder
	if d.Pub {
		line.WriteString("pub ")
	}
	line.WriteString("const ")
	line.WriteString(d.Name)
	line.WriteString(": ")
	line.WriteString(f.formatType(d.Type))
	line.WriteString(" = ")
	line.WriteString(f.formatExpr(d.Value, 0, runeLen(line.String()), false))
	f.buf.WriteString(line.String())
	f.buf.WriteByte('\n')
}

func isSimpleSingleLineSig(fn *FnDecl) bool {
	return fn.Body == nil && len(fn.Attrs) == 0 && len(fn.Contracts) == 0 && fn.Effects == nil
}

func (f *formatter) writeFnMembers(fns []*FnDecl, indent int) {
	for i, fn := range fns {
		if i > 0 && !(isSimpleSingleLineSig(fns[i-1]) && isSimpleSingleLineSig(fn)) {
			f.buf.WriteByte('\n')
		}
		f.writeFnDecl(fn, indent)
	}
}

func (f *formatter) writeEffectDecl(d *EffectDecl) {
	f.writeAttrs(d.Attrs, 0)
	if d.Pub {
		f.buf.WriteString("pub ")
	}
	f.buf.WriteString("effect ")
	f.buf.WriteString(d.Name)
	if len(d.Ops) == 0 {
		f.buf.WriteString(" {}\n")
		return
	}
	f.buf.WriteString(" {\n")
	f.writeFnMembers(d.Ops, 1)
	f.buf.WriteString("}\n")
}

func (f *formatter) writeInterfaceDecl(d *InterfaceDecl) {
	f.writeAttrs(d.Attrs, 0)
	if d.Pub {
		f.buf.WriteString("pub ")
	}
	f.buf.WriteString("interface ")
	f.buf.WriteString(d.Name)
	f.buf.WriteString(f.formatTypeParams(d.TypeParams))
	if len(d.Methods) == 0 {
		f.buf.WriteString(" {}\n")
		return
	}
	f.buf.WriteString(" {\n")
	f.writeFnMembers(d.Methods, 1)
	f.buf.WriteString("}\n")
}

func (f *formatter) writeImplDecl(d *ImplDecl) {
	f.writeAttrs(d.Attrs, 0)
	if d.Pub {
		f.buf.WriteString("pub ")
	}
	f.buf.WriteString("impl ")
	f.buf.WriteString(f.formatType(d.Target))
	f.buf.WriteString(" for ")
	f.buf.WriteString(f.formatType(d.ForType))

	hasClauses := d.Effects != nil
	if d.Effects != nil {
		f.buf.WriteByte('\n')
		f.buf.WriteString(indentStr(1))
		f.buf.WriteString(f.formatEffectClause(d.Effects))
	}

	if len(d.Methods) == 0 {
		if hasClauses {
			f.buf.WriteString("\n{}\n")
		} else {
			f.buf.WriteString(" {}\n")
		}
		return
	}

	if hasClauses {
		f.buf.WriteString("\n{\n")
	} else {
		f.buf.WriteString(" {\n")
	}
	f.writeFnMembers(d.Methods, 1)
	f.buf.WriteString("}\n")
}

func (f *formatter) writeActorDecl(d *ActorDecl) {
	f.writeAttrs(d.Attrs, 0)
	if d.Pub {
		f.buf.WriteString("pub ")
	}
	f.buf.WriteString("actor ")
	f.buf.WriteString(d.Name)
	f.buf.WriteString(f.formatTypeParams(d.TypeParams))
	f.buf.WriteString(f.formatParamList(d.Params))

	hasClauses := len(d.Requires) > 0
	for _, req := range d.Requires {
		f.buf.WriteByte('\n')
		f.buf.WriteString(f.formatContractClause(req, 1))
	}

	emptyBody := len(d.States) == 0 && len(d.Invariants) == 0 && len(d.Methods) == 0
	if emptyBody {
		if hasClauses {
			f.buf.WriteString("\n{}\n")
		} else {
			f.buf.WriteString(" {}\n")
		}
		return
	}

	if hasClauses {
		f.buf.WriteString("\n{\n")
	} else {
		f.buf.WriteString(" {\n")
	}

	hasPrev := false
	if len(d.States) > 0 {
		for _, st := range d.States {
			f.writeStateDecl(st, 1)
		}
		hasPrev = true
	}

	if len(d.Invariants) > 0 {
		if hasPrev {
			f.buf.WriteByte('\n')
		}
		for _, inv := range d.Invariants {
			f.buf.WriteString(f.formatContractClause(inv, 1))
			f.buf.WriteByte('\n')
		}
		hasPrev = true
	}

	if len(d.Methods) > 0 {
		if hasPrev {
			f.buf.WriteByte('\n')
		}
		f.writeFnMembers(d.Methods, 1)
	}

	f.buf.WriteString("}\n")
}

func (f *formatter) writeStateDecl(st *StateDecl, indent int) {
	f.writeAttrs(st.Attrs, indent)
	var line strings.Builder
	line.WriteString(indentStr(indent))
	line.WriteString("state ")
	line.WriteString(st.Name)
	line.WriteString(": ")
	line.WriteString(f.formatType(st.Type))
	line.WriteString(" = ")
	line.WriteString(f.formatExpr(st.Init, indent, runeLen(line.String()), false))
	f.buf.WriteString(line.String())
	f.buf.WriteByte('\n')
}

func (f *formatter) writeFnDecl(d *FnDecl, indent int) {
	f.writeAttrs(d.Attrs, indent)
	ind := indentStr(indent)
	f.buf.WriteString(ind)
	if d.Pub {
		f.buf.WriteString("pub ")
	}
	f.buf.WriteString("fn ")
	if d.ReceiverType != "" {
		f.buf.WriteString(d.ReceiverType)
		f.buf.WriteByte('.')
	}
	f.buf.WriteString(d.Name)
	f.buf.WriteString(f.formatTypeParams(d.TypeParams))
	f.buf.WriteString(f.formatParamList(d.Params))
	if d.ReturnType != nil {
		f.buf.WriteString(" -> ")
		f.buf.WriteString(f.formatType(d.ReturnType))
	}

	hasClauses := len(d.Contracts) > 0 || d.Effects != nil
	for _, c := range d.Contracts {
		f.buf.WriteByte('\n')
		f.buf.WriteString(f.formatContractClause(c, indent+1))
	}
	if d.Effects != nil {
		f.buf.WriteByte('\n')
		f.buf.WriteString(indentStr(indent + 1))
		f.buf.WriteString(f.formatEffectClause(d.Effects))
	}

	if d.Body == nil {
		f.buf.WriteByte('\n')
		return
	}

	if hasClauses {
		f.buf.WriteByte('\n')
		f.buf.WriteString(ind)
	} else {
		f.buf.WriteByte(' ')
	}
	f.buf.WriteString(f.formatBlock(d.Body, indent))
	f.buf.WriteByte('\n')
}

func (f *formatter) formatTypeParams(tps []*TypeParam) string {
	if len(tps) == 0 {
		return ""
	}
	var b strings.Builder
	b.WriteByte('<')
	for i, tp := range tps {
		if i > 0 {
			b.WriteString(", ")
		}
		if tp.IsEffectRow {
			b.WriteString("effects ")
			b.WriteString(tp.Name)
		} else {
			b.WriteString(tp.Name)
			if len(tp.Bounds) > 0 {
				b.WriteString(": ")
				for j, bound := range tp.Bounds {
					if j > 0 {
						b.WriteString(" + ")
					}
					b.WriteString(f.formatType(bound))
				}
			}
		}
	}
	b.WriteByte('>')
	return b.String()
}

func (f *formatter) formatParamList(params []*Param) string {
	var b strings.Builder
	b.WriteByte('(')
	for i, p := range params {
		if i > 0 {
			b.WriteString(", ")
		}
		b.WriteString(f.formatParam(p))
	}
	b.WriteByte(')')
	return b.String()
}

func (f *formatter) formatParam(p *Param) string {
	var b strings.Builder
	if p.Mutable {
		b.WriteString("mut ")
	}
	if p.IsSelf {
		b.WriteString("self")
	} else {
		b.WriteString(p.Name)
	}
	if p.Type != nil {
		b.WriteString(": ")
		b.WriteString(f.formatType(p.Type))
	}
	return b.String()
}

func (f *formatter) formatType(ty TypeExpr) string {
	if ty == nil {
		return ""
	}
	switch t := ty.(type) {
	case *NamedType:
		var b strings.Builder
		b.WriteString(strings.Join(t.Path, "."))
		if len(t.TypeArgs) > 0 {
			b.WriteByte('<')
			for i, arg := range t.TypeArgs {
				if i > 0 {
					b.WriteString(", ")
				}
				b.WriteString(f.formatType(arg))
			}
			b.WriteByte('>')
		}
		return b.String()
	case *FnType:
		var b strings.Builder
		b.WriteString("fn(")
		for i, param := range t.Params {
			if i > 0 {
				b.WriteString(", ")
			}
			b.WriteString(f.formatType(param))
		}
		b.WriteByte(')')
		if t.ReturnType != nil {
			b.WriteString(" -> ")
			b.WriteString(f.formatType(t.ReturnType))
		}
		if t.Effects != nil {
			b.WriteByte(' ')
			b.WriteString(f.formatEffectClause(t.Effects))
		}
		return b.String()
	case *ParenType:
		return "(" + f.formatType(t.Inner) + ")"
	default:
		return ""
	}
}

func (f *formatter) formatEffectClause(ec *EffectClause) string {
	if ec == nil {
		return ""
	}
	if len(ec.Items) == 0 {
		return "effects {}"
	}
	var b strings.Builder
	b.WriteString("effects { ")
	for i, item := range ec.Items {
		if i > 0 {
			b.WriteString(", ")
		}
		switch item.Kind {
		case EffectNamed:
			b.WriteString(strings.Join(item.Path, "."))
		case EffectSuspends:
			b.WriteString("suspends")
		case EffectStateful:
			b.WriteString("stateful")
		case EffectUses:
			b.WriteString("uses(")
			b.WriteString(item.UsesParam)
			b.WriteByte(')')
		}
	}
	b.WriteString(" }")
	return b.String()
}

func (f *formatter) formatContractClause(c *ContractClause, indent int) string {
	prefix := indentStr(indent) + c.Kind.String() + " "
	return prefix + f.formatExpr(c.Expr, indent, runeLen(prefix), false)
}

func stmtHasBlankBefore(stmt Stmt) bool {
	switch s := stmt.(type) {
	case *LetStmt:
		return s.BlankBefore
	case *AssignStmt:
		return s.BlankBefore
	case *ReturnStmt:
		return s.BlankBefore
	case *WhileStmt:
		return s.BlankBefore
	case *ForStmt:
		return s.BlankBefore
	case *AssertStmt:
		return s.BlankBefore
	case *ExprStmt:
		return s.BlankBefore
	default:
		return false
	}
}

func (f *formatter) formatBlock(block *BlockExpr, indent int) string {
	if block == nil || len(block.Stmts) == 0 {
		return "{}"
	}
	var b strings.Builder
	b.WriteString("{\n")
	for i, stmt := range block.Stmts {
		if i > 0 && stmtHasBlankBefore(stmt) {
			b.WriteByte('\n')
		}
		b.WriteString(f.formatStmt(stmt, indent+1))
		b.WriteByte('\n')
	}
	b.WriteString(indentStr(indent))
	b.WriteByte('}')
	return b.String()
}

func (f *formatter) formatStmt(stmt Stmt, indent int) string {
	ind := indentStr(indent)
	switch s := stmt.(type) {
	case *LetStmt:
		var b strings.Builder
		b.WriteString(ind)
		b.WriteString("let ")
		if s.Mutable {
			b.WriteString("mut ")
		}
		b.WriteString(f.formatPattern(s.Pattern))
		if s.Type != nil {
			b.WriteString(": ")
			b.WriteString(f.formatType(s.Type))
		}
		b.WriteString(" = ")
		b.WriteString(f.formatExpr(s.Value, indent, runeLen(b.String()), false))
		return b.String()

	case *AssignStmt:
		var b strings.Builder
		b.WriteString(ind)
		target := f.formatExpr(s.Target, indent, indent*4, false)
		b.WriteString(target)
		b.WriteByte(' ')
		b.WriteString(s.Op.String())
		b.WriteByte(' ')
		curCol := colAfter(b.String(), 0)
		b.WriteString(f.formatExpr(s.Value, indent, curCol, false))
		return b.String()

	case *ReturnStmt:
		if s.Value == nil {
			return ind + "return"
		}
		prefix := ind + "return "
		return prefix + f.formatExpr(s.Value, indent, runeLen(prefix), false)

	case *WhileStmt:
		var b strings.Builder
		prefix := ind + "while "
		b.WriteString(prefix)
		b.WriteString(f.formatExpr(s.Cond, indent, runeLen(prefix), false))
		if len(s.Contracts) == 0 {
			b.WriteByte(' ')
			b.WriteString(f.formatBlock(s.Body, indent))
			return b.String()
		}
		for _, c := range s.Contracts {
			b.WriteByte('\n')
			b.WriteString(f.formatContractClause(c, indent+1))
		}
		b.WriteByte('\n')
		b.WriteString(ind)
		b.WriteString(f.formatBlock(s.Body, indent))
		return b.String()

	case *ForStmt:
		var b strings.Builder
		prefix := ind + "for " + s.Var + " in "
		b.WriteString(prefix)
		b.WriteString(f.formatExpr(s.Iter, indent, runeLen(prefix), false))
		if len(s.Contracts) == 0 {
			b.WriteByte(' ')
			b.WriteString(f.formatBlock(s.Body, indent))
			return b.String()
		}
		for _, c := range s.Contracts {
			b.WriteByte('\n')
			b.WriteString(f.formatContractClause(c, indent+1))
		}
		b.WriteByte('\n')
		b.WriteString(ind)
		b.WriteString(f.formatBlock(s.Body, indent))
		return b.String()

	case *AssertStmt:
		prefix := ind + "assert "
		return prefix + f.formatExpr(s.Expr, indent, runeLen(prefix), false)

	case *ExprStmt:
		return ind + f.formatExpr(s.Expr, indent, indent*4, true)

	default:
		return ind
	}
}

func (f *formatter) formatExpr(expr Expr, indent int, col int, inStmtPos bool) string {
	if expr == nil {
		return ""
	}
	switch e := expr.(type) {
	case *IdentExpr:
		return e.Name
	case *SelfExpr:
		return "self"
	case *IntLit:
		return formatIntLitRaw(e.Raw)
	case *FloatLit:
		return e.Raw
	case *BoolLit:
		if e.Value {
			return "true"
		}
		return "false"
	case *StringLit:
		return e.Raw
	case *UnitLit:
		return "()"
	case *ListLit:
		return f.formatListLit(e, indent, col)
	case *StructLit:
		return f.formatStructLit(e, indent, col)
	case *ParenExpr:
		return "(" + f.formatExpr(e.Inner, indent, col+1, false) + ")"
	case *UnaryExpr:
		op := e.Op.String()
		return op + f.formatExpr(e.Operand, indent, col+runeLen(op), false)
	case *BinaryExpr:
		opText := e.OpText
		if opText == "" {
			opText = e.Op.String()
		}
		left := f.formatExpr(e.Left, indent, col, false)
		nextCol := colAfter(left, col) + runeLen(opText) + 2
		right := f.formatExpr(e.Right, indent, nextCol, false)
		return left + " " + opText + " " + right
	case *RangeExpr:
		start := f.formatExpr(e.Start, indent, col, false)
		end := f.formatExpr(e.End, indent, colAfter(start, col)+3, false)
		return start + "..<" + end
	case *CallExpr:
		return f.formatCallExpr(e, indent, col)
	case *FieldExpr:
		return f.formatExpr(e.X, indent, col, false) + "." + e.Field
	case *AwaitExpr:
		return f.formatExpr(e.X, indent, col, false) + ".await"
	case *TryExpr:
		return f.formatExpr(e.X, indent, col, false) + "?"
	case *IndexExpr:
		x := f.formatExpr(e.X, indent, col, false)
		idx := f.formatExpr(e.Index, indent, colAfter(x, col)+1, false)
		return x + "[" + idx + "]"
	case *BlockExpr:
		return f.formatBlock(e, indent)
	case *IfExpr:
		return f.formatIfExpr(e, indent, col, inStmtPos)
	case *MatchExpr:
		return f.formatMatchExpr(e, indent, col)
	case *WithExpr:
		return f.formatWithExpr(e, indent, col)
	case *TaskScopeExpr:
		return "task scope " + f.formatBlock(e.Body, indent)
	case *SpawnExpr:
		return "spawn " + f.formatBlock(e.Body, indent)
	case *ClosureExpr:
		return f.formatClosureExpr(e, indent, col)
	case *ReturnExpr:
		if e.Value == nil {
			return "return"
		}
		return "return " + f.formatExpr(e.Value, indent, col+7, false)
	case *QuantifierExpr:
		return f.formatQuantifierExpr(e, indent, col)
	default:
		return ""
	}
}

func joinedPathRuneLen(path []string) int {
	if len(path) == 0 {
		return 0
	}
	w := len(path) - 1
	for _, seg := range path {
		w += runeLen(seg)
	}
	return w
}

// flatWidth returns the exact single-line rune width of node (<= maxLineWidth),
// or -1 if node must break across multiple lines or exceeds maxLineWidth.
// Results are memoized in widthCache so each AST node is measured at most once.
func (f *formatter) flatWidth(node Node) int {
	if node == nil {
		return 0
	}
	if f.widthCache == nil {
		f.widthCache = make(map[Node]int)
	}
	if w, ok := f.widthCache[node]; ok {
		return w
	}
	w := f.computeFlatWidth(node)
	if w > maxLineWidth {
		w = -1
	}
	f.widthCache[node] = w
	return w
}

func (f *formatter) flatCallArgsWidth(e *CallExpr) int {
	if e == nil || len(e.Args) == 0 {
		return 0
	}
	w := 0
	for i, arg := range e.Args {
		if i > 0 {
			w += 2 // ", "
		}
		aw := f.flatWidth(arg)
		if aw < 0 {
			return -1
		}
		w += aw
		if w > maxLineWidth {
			return -1
		}
	}
	return w
}

func (f *formatter) flatEffectClauseWidth(ec *EffectClause) int {
	if ec == nil {
		return 0
	}
	if len(ec.Items) == 0 {
		return len("effects {}")
	}
	w := len("effects { ") + len(" }")
	for i, item := range ec.Items {
		if i > 0 {
			w += 2 // ", "
		}
		switch item.Kind {
		case EffectNamed:
			w += joinedPathRuneLen(item.Path)
		case EffectSuspends:
			w += len("suspends")
		case EffectStateful:
			w += len("stateful")
		case EffectUses:
			w += len("uses(") + runeLen(item.UsesParam) + 1
		}
		if w > maxLineWidth {
			return -1
		}
	}
	return w
}

func (f *formatter) computeFlatWidth(node Node) int {
	switch n := node.(type) {
	case *IdentExpr:
		if n == nil {
			return 0
		}
		return runeLen(n.Name)
	case *SelfExpr:
		if n == nil {
			return 0
		}
		return 4 // "self"
	case *IntLit:
		if n == nil {
			return 0
		}
		return runeLen(n.Raw)
	case *FloatLit:
		if n == nil {
			return 0
		}
		return runeLen(n.Raw)
	case *BoolLit:
		if n == nil {
			return 0
		}
		if n.Value {
			return 4 // "true"
		}
		return 5 // "false"
	case *StringLit:
		if n == nil {
			return 0
		}
		if strings.ContainsRune(n.Raw, '\n') {
			return -1
		}
		return runeLen(n.Raw)
	case *UnitLit:
		if n == nil {
			return 0
		}
		return 2 // "()"
	case *ListLit:
		if n == nil {
			return 0
		}
		if len(n.Elements) == 0 {
			return 2 // "[]"
		}
		w := 2 // "[" + "]"
		for i, elem := range n.Elements {
			if i > 0 {
				w += 2 // ", "
			}
			ew := f.flatWidth(elem)
			if ew < 0 {
				return -1
			}
			w += ew
			if w > maxLineWidth {
				return -1
			}
		}
		return w
	case *StructLit:
		if n == nil {
			return 0
		}
		prefixLen := joinedPathRuneLen(n.TypePath)
		if len(n.Fields) == 0 {
			return prefixLen + 3 // " {}"
		}
		if len(n.Fields) > 3 {
			return -1
		}
		w := prefixLen + 5 // " { " + " }"
		if w > maxLineWidth {
			return -1
		}
		for i, field := range n.Fields {
			if i > 0 {
				w += 2 // ", "
			}
			vw := f.flatWidth(field.Value)
			if vw < 0 {
				return -1
			}
			w += runeLen(field.Name) + 2 + vw
			if w > maxLineWidth {
				return -1
			}
		}
		return w
	case *ParenExpr:
		if n == nil {
			return 0
		}
		iw := f.flatWidth(n.Inner)
		if iw < 0 {
			return -1
		}
		return iw + 2
	case *UnaryExpr:
		if n == nil {
			return 0
		}
		ow := f.flatWidth(n.Operand)
		if ow < 0 {
			return -1
		}
		return runeLen(n.Op.String()) + ow
	case *BinaryExpr:
		if n == nil {
			return 0
		}
		lw := f.flatWidth(n.Left)
		if lw < 0 {
			return -1
		}
		rw := f.flatWidth(n.Right)
		if rw < 0 {
			return -1
		}
		opText := n.OpText
		if opText == "" {
			opText = n.Op.String()
		}
		return lw + 2 + runeLen(opText) + rw
	case *RangeExpr:
		if n == nil {
			return 0
		}
		sw := f.flatWidth(n.Start)
		if sw < 0 {
			return -1
		}
		ew := f.flatWidth(n.End)
		if ew < 0 {
			return -1
		}
		return sw + 3 + ew // "..<"
	case *CallArg:
		if n == nil {
			return 0
		}
		w := 0
		if n.Label != "" {
			w += runeLen(n.Label) + 2 // ": "
		}
		if n.Mutable {
			w += 4 // "mut "
		}
		vw := f.flatWidth(n.Value)
		if vw < 0 {
			return -1
		}
		return w + vw
	case *CallExpr:
		if n == nil {
			return 0
		}
		cw := f.flatWidth(n.Callee)
		if cw < 0 {
			return -1
		}
		if len(n.Args) == 0 {
			return cw + 2 // "()"
		}
		labeledCount := 0
		for _, arg := range n.Args {
			if arg.Label != "" {
				labeledCount++
			}
		}
		if labeledCount >= 4 {
			return -1
		}
		aw := f.flatCallArgsWidth(n)
		if aw < 0 {
			return -1
		}
		return cw + 2 + aw // "(" + args + ")"
	case *FieldExpr:
		if n == nil {
			return 0
		}
		xw := f.flatWidth(n.X)
		if xw < 0 {
			return -1
		}
		return xw + 1 + runeLen(n.Field)
	case *AwaitExpr:
		if n == nil {
			return 0
		}
		xw := f.flatWidth(n.X)
		if xw < 0 {
			return -1
		}
		return xw + 6 // ".await"
	case *TryExpr:
		if n == nil {
			return 0
		}
		xw := f.flatWidth(n.X)
		if xw < 0 {
			return -1
		}
		return xw + 1 // "?"
	case *IndexExpr:
		if n == nil {
			return 0
		}
		xw := f.flatWidth(n.X)
		if xw < 0 {
			return -1
		}
		iw := f.flatWidth(n.Index)
		if iw < 0 {
			return -1
		}
		return xw + 2 + iw // "[" + idx + "]"
	case *BlockExpr:
		if n == nil || len(n.Stmts) == 0 {
			return 2 // "{}"
		}
		return -1
	case *IfExpr:
		if n == nil {
			return 0
		}
		if n.Then == nil || len(n.Then.Stmts) != 1 {
			return -1
		}
		elseBlk, ok := n.Else.(*BlockExpr)
		if !ok || elseBlk == nil || len(elseBlk.Stmts) != 1 {
			return -1
		}
		thenStmt, ok := n.Then.Stmts[0].(*ExprStmt)
		if !ok || !isSimpleInlineBranchExpr(thenStmt.Expr) {
			return -1
		}
		elseStmt, ok := elseBlk.Stmts[0].(*ExprStmt)
		if !ok || !isSimpleInlineBranchExpr(elseStmt.Expr) {
			return -1
		}
		cw := f.flatWidth(n.Cond)
		if cw < 0 {
			return -1
		}
		tw := f.flatWidth(thenStmt.Expr)
		if tw < 0 {
			return -1
		}
		ew := f.flatWidth(elseStmt.Expr)
		if ew < 0 {
			return -1
		}
		// "if " (3) + cond + " { " (3) + then + " } else { " (10) + else + " }" (2) = 18 + ...
		return 18 + cw + tw + ew
	case *MatchExpr:
		if n == nil {
			return 0
		}
		if len(n.Arms) > 0 {
			return -1
		}
		sw := f.flatWidth(n.Scrutinee)
		if sw < 0 {
			return -1
		}
		return 9 + sw // "match " (6) + scrutinee + " {}" (3)
	case *WithExpr:
		if n == nil {
			return 0
		}
		if len(n.Attrs) > 0 {
			return -1
		}
		if n.Body != nil && len(n.Body.Stmts) > 0 {
			return -1
		}
		if len(n.Bindings) == 0 {
			return 10 // "with {} {}"
		}
		if len(n.Bindings) > 1 {
			return -1
		}
		bind := n.Bindings[0]
		hw := f.flatWidth(bind.Handler)
		if hw < 0 {
			return -1
		}
		// "with { " (7) + effect + ": " (2) + handler + " } {}" (5) = 14 + ...
		return 14 + runeLen(bind.Effect) + hw
	case *TaskScopeExpr:
		if n == nil {
			return 0
		}
		if n.Body == nil || len(n.Body.Stmts) == 0 {
			return 13 // "task scope {}"
		}
		return -1
	case *SpawnExpr:
		if n == nil {
			return 0
		}
		if n.Body == nil || len(n.Body.Stmts) == 0 {
			return 8 // "spawn {}"
		}
		return -1
	case *ClosureExpr:
		if n == nil {
			return 0
		}
		w := 6 // "(" + ") => "
		for i, p := range n.Params {
			if i > 0 {
				w += 2 // ", "
			}
			w += runeLen(p.Name)
			if p.Type != nil {
				tw := f.flatWidth(p.Type)
				if tw < 0 {
					return -1
				}
				w += 2 + tw // ": " + type
			}
			if w > maxLineWidth {
				return -1
			}
		}
		bw := f.flatWidth(n.Body)
		if bw < 0 {
			return -1
		}
		return w + bw
	case *ReturnExpr:
		if n == nil {
			return 0
		}
		if n.Value == nil {
			return 6 // "return"
		}
		vw := f.flatWidth(n.Value)
		if vw < 0 {
			return -1
		}
		return 7 + vw // "return " + value
	case *QuantifierExpr:
		if n == nil {
			return 0
		}
		w := runeLen(n.Kind) + 1 + runeLen(n.Var)
		if n.Type != nil {
			tw := f.flatWidth(n.Type)
			if tw < 0 {
				return -1
			}
			w += 2 + tw // ": "
			if w > maxLineWidth {
				return -1
			}
		}
		if n.Domain != nil {
			dw := f.flatWidth(n.Domain)
			if dw < 0 {
				return -1
			}
			w += 4 + dw // " in "
			if w > maxLineWidth {
				return -1
			}
		}
		bw := f.flatWidth(n.Body)
		if bw < 0 {
			return -1
		}
		return w + 4 + bw // " => "
	case *NamedType:
		if n == nil {
			return 0
		}
		w := joinedPathRuneLen(n.Path)
		if w > maxLineWidth {
			return -1
		}
		if len(n.TypeArgs) > 0 {
			w += 2 // "<" + ">"
			for i, arg := range n.TypeArgs {
				if i > 0 {
					w += 2 // ", "
				}
				aw := f.flatWidth(arg)
				if aw < 0 {
					return -1
				}
				w += aw
				if w > maxLineWidth {
					return -1
				}
			}
		}
		return w
	case *FnType:
		if n == nil {
			return 0
		}
		w := 4 // "fn()"
		for i, param := range n.Params {
			if i > 0 {
				w += 2 // ", "
			}
			pw := f.flatWidth(param)
			if pw < 0 {
				return -1
			}
			w += pw
			if w > maxLineWidth {
				return -1
			}
		}
		if n.ReturnType != nil {
			rw := f.flatWidth(n.ReturnType)
			if rw < 0 {
				return -1
			}
			w += 4 + rw // " -> "
			if w > maxLineWidth {
				return -1
			}
		}
		if n.Effects != nil {
			ew := f.flatEffectClauseWidth(n.Effects)
			if ew < 0 {
				return -1
			}
			w += 1 + ew // " " + effects
			if w > maxLineWidth {
				return -1
			}
		}
		return w
	case *ParenType:
		if n == nil {
			return 0
		}
		iw := f.flatWidth(n.Inner)
		if iw < 0 {
			return -1
		}
		return iw + 2
	default:
		return -1
	}
}

func (f *formatter) formatListLit(e *ListLit, indent int, col int) string {
	if len(e.Elements) == 0 {
		return "[]"
	}

	if w := f.flatWidth(e); w >= 0 && col+w <= maxLineWidth {
		var b strings.Builder
		b.WriteByte('[')
		curCol := col + 1
		for i, elem := range e.Elements {
			if i > 0 {
				b.WriteString(", ")
				curCol += 2
			}
			s := f.formatExpr(elem, indent, curCol, false)
			b.WriteString(s)
			curCol += runeLen(s)
		}
		b.WriteByte(']')
		return b.String()
	}

	var b strings.Builder
	b.WriteString("[\n")
	elemIndent := indent + 1
	elemInd := indentStr(elemIndent)
	for _, elem := range e.Elements {
		b.WriteString(elemInd)
		b.WriteString(f.formatExpr(elem, elemIndent, elemIndent*4, false))
		b.WriteString(",\n")
	}
	b.WriteString(indentStr(indent))
	b.WriteByte(']')
	return b.String()
}

func (f *formatter) formatStructLit(e *StructLit, indent int, col int) string {
	prefix := strings.Join(e.TypePath, ".")
	if len(e.Fields) == 0 {
		return prefix + " {}"
	}

	if w := f.flatWidth(e); w >= 0 && col+w <= maxLineWidth {
		var b strings.Builder
		b.WriteString(prefix)
		b.WriteString(" { ")
		curCol := col + runeLen(prefix) + 3 // " { "
		for i, field := range e.Fields {
			if i > 0 {
				b.WriteString(", ")
				curCol += 2
			}
			fPrefix := field.Name + ": "
			b.WriteString(fPrefix)
			val := f.formatExpr(field.Value, indent, curCol+runeLen(fPrefix), false)
			b.WriteString(val)
			curCol += runeLen(fPrefix) + runeLen(val)
		}
		b.WriteString(" }")
		return b.String()
	}

	var b strings.Builder
	b.WriteString(prefix)
	b.WriteString(" {\n")
	fieldIndent := indent + 1
	fieldInd := indentStr(fieldIndent)
	for _, field := range e.Fields {
		linePrefix := fieldInd + field.Name + ": "
		b.WriteString(linePrefix)
		b.WriteString(f.formatExpr(field.Value, fieldIndent, runeLen(linePrefix), false))
		b.WriteString(",\n")
	}
	b.WriteString(indentStr(indent))
	b.WriteByte('}')
	return b.String()
}

func (f *formatter) formatCallArg(arg *CallArg, indent int, col int) string {
	var prefix strings.Builder
	if arg.Label != "" {
		prefix.WriteString(arg.Label)
		prefix.WriteString(": ")
	}
	if arg.Mutable {
		prefix.WriteString("mut ")
	}
	p := prefix.String()
	return p + f.formatExpr(arg.Value, indent, col+runeLen(p), false)
}

func (f *formatter) formatCallExpr(e *CallExpr, indent int, col int) string {
	callee := f.formatExpr(e.Callee, indent, col, false)
	if len(e.Args) == 0 {
		return callee + "()"
	}

	calleeEndCol := colAfter(callee, col)
	labeledCount := 0
	for _, arg := range e.Args {
		if arg.Label != "" {
			labeledCount++
		}
	}

	if labeledCount < 4 {
		argsWidth := f.flatCallArgsWidth(e)
		if argsWidth >= 0 && calleeEndCol+1+argsWidth+1 <= maxLineWidth {
			var b strings.Builder
			b.WriteString(callee)
			b.WriteByte('(')
			curCol := calleeEndCol + 1
			for i, arg := range e.Args {
				if i > 0 {
					b.WriteString(", ")
					curCol += 2
				}
				s := f.formatCallArg(arg, indent, curCol)
				b.WriteString(s)
				curCol += runeLen(s)
			}
			b.WriteByte(')')
			return b.String()
		}
	}

	var b strings.Builder
	b.WriteString(callee)
	b.WriteString("(\n")
	argIndent := indent + 1
	argInd := indentStr(argIndent)
	for _, arg := range e.Args {
		b.WriteString(argInd)
		b.WriteString(f.formatCallArg(arg, argIndent, argIndent*4))
		b.WriteString(",\n")
	}
	b.WriteString(indentStr(indent))
	b.WriteByte(')')
	return b.String()
}

func isSimpleInlineBranchExpr(e Expr) bool {
	if e == nil {
		return false
	}
	switch e.(type) {
	case *BlockExpr, *IfExpr, *MatchExpr, *WithExpr, *TaskScopeExpr, *SpawnExpr, *ReturnExpr:
		return false
	default:
		return true
	}
}

func (f *formatter) tryInlineIfExpr(e *IfExpr, indent int, col int) (string, bool) {
	w := f.flatWidth(e)
	if w < 0 || col+w > maxLineWidth {
		return "", false
	}

	thenStmt := e.Then.Stmts[0].(*ExprStmt)
	elseBlk := e.Else.(*BlockExpr)
	elseStmt := elseBlk.Stmts[0].(*ExprStmt)

	condStr := f.formatExpr(e.Cond, indent, col+3, false)
	thenCol := col + 3 + runeLen(condStr) + 3
	thenStr := f.formatExpr(thenStmt.Expr, indent, thenCol, false)
	elseCol := thenCol + runeLen(thenStr) + 10 // " } else { "
	elseStr := f.formatExpr(elseStmt.Expr, indent, elseCol, false)

	return "if " + condStr + " { " + thenStr + " } else { " + elseStr + " }", true
}

func (f *formatter) formatIfExpr(e *IfExpr, indent int, col int, inStmtPos bool) string {
	if !inStmtPos {
		if inline, ok := f.tryInlineIfExpr(e, indent, col); ok {
			return inline
		}
	}

	var b strings.Builder
	b.WriteString("if ")
	b.WriteString(f.formatExpr(e.Cond, indent, col+3, false))
	b.WriteByte(' ')
	b.WriteString(f.formatBlock(e.Then, indent))

	if e.Else != nil {
		switch el := e.Else.(type) {
		case *IfExpr:
			b.WriteString(" else ")
			b.WriteString(f.formatIfExpr(el, indent, indent*4+len("} else "), true))
		case *BlockExpr:
			b.WriteString(" else ")
			b.WriteString(f.formatBlock(el, indent))
		}
	}
	return b.String()
}

func (f *formatter) formatMatchExpr(e *MatchExpr, indent int, col int) string {
	var b strings.Builder
	b.WriteString("match ")
	b.WriteString(f.formatExpr(e.Scrutinee, indent, col+6, false))
	if len(e.Arms) == 0 {
		b.WriteString(" {}")
		return b.String()
	}
	b.WriteString(" {\n")
	armIndent := indent + 1
	armInd := indentStr(armIndent)
	for _, arm := range e.Arms {
		var armLine strings.Builder
		armLine.WriteString(armInd)
		for i, pat := range arm.Patterns {
			if i > 0 {
				armLine.WriteString(" | ")
			}
			armLine.WriteString(f.formatPattern(pat))
		}
		armLine.WriteString(" => ")
		armLine.WriteString(f.formatExpr(arm.Body, armIndent, runeLen(armLine.String()), false))
		armLine.WriteString(",\n")
		b.WriteString(armLine.String())
	}
	b.WriteString(indentStr(indent))
	b.WriteByte('}')
	return b.String()
}

func (f *formatter) formatWithExpr(e *WithExpr, indent int, col int) string {
	var b strings.Builder
	ind := indentStr(indent)
	withCol := col

	if len(e.Attrs) > 0 {
		for i, attr := range e.Attrs {
			if i > 0 {
				b.WriteByte('\n')
				b.WriteString(ind)
			}
			attrCol := indent * 4
			if i == 0 {
				attrCol = col
			}
			b.WriteString(f.formatAttrInline(attr, indent, attrCol))
		}
		b.WriteByte('\n')
		b.WriteString(ind)
		withCol = indent * 4
	}

	if len(e.Bindings) == 0 {
		b.WriteString("with {} ")
		b.WriteString(f.formatBlock(e.Body, indent))
		return b.String()
	}

	if len(e.Bindings) == 1 {
		bind := e.Bindings[0]
		prefix := "with { " + bind.Effect + ": "
		hw := f.flatWidth(bind.Handler)
		if hw >= 0 && withCol+runeLen(prefix)+hw+4 <= maxLineWidth {
			handler := f.formatExpr(bind.Handler, indent, withCol+runeLen(prefix), false)
			b.WriteString(prefix)
			b.WriteString(handler)
			b.WriteString(" } ")
			b.WriteString(f.formatBlock(e.Body, indent))
			return b.String()
		}
	}

	b.WriteString("with {\n")
	bindIndent := indent + 1
	bindInd := indentStr(bindIndent)
	for _, bind := range e.Bindings {
		linePrefix := bindInd + bind.Effect + ": "
		b.WriteString(linePrefix)
		b.WriteString(f.formatExpr(bind.Handler, bindIndent, runeLen(linePrefix), false))
		b.WriteString(",\n")
	}
	b.WriteString(ind)
	b.WriteString("} ")
	b.WriteString(f.formatBlock(e.Body, indent))
	return b.String()
}

func (f *formatter) formatClosureExpr(e *ClosureExpr, indent int, col int) string {
	var header strings.Builder
	header.WriteByte('(')
	for i, p := range e.Params {
		if i > 0 {
			header.WriteString(", ")
		}
		header.WriteString(p.Name)
		if p.Type != nil {
			header.WriteString(": ")
			header.WriteString(f.formatType(p.Type))
		}
	}
	header.WriteString(") => ")
	h := header.String()
	return h + f.formatExpr(e.Body, indent, col+runeLen(h), false)
}

func (f *formatter) formatQuantifierExpr(e *QuantifierExpr, indent int, col int) string {
	var b strings.Builder
	b.WriteString(e.Kind)
	b.WriteByte(' ')
	b.WriteString(e.Var)
	if e.Type != nil {
		b.WriteString(": ")
		b.WriteString(f.formatType(e.Type))
	}
	if e.Domain != nil {
		b.WriteString(" in ")
		domCol := col + runeLen(b.String())
		b.WriteString(f.formatExpr(e.Domain, indent, domCol, false))
	}
	b.WriteString(" => ")
	bodyCol := colAfter(b.String(), col)
	b.WriteString(f.formatExpr(e.Body, indent, bodyCol, false))
	return b.String()
}

func formatIntLitRaw(raw string) string {
	if !strings.HasPrefix(raw, "0x") {
		return raw
	}
	hasLower := false
	for i := 2; i < len(raw); i++ {
		if raw[i] >= 'a' && raw[i] <= 'f' {
			hasLower = true
			break
		}
	}
	if !hasLower {
		return raw
	}
	b := []byte(raw)
	for i := 2; i < len(b); i++ {
		if b[i] >= 'a' && b[i] <= 'f' {
			b[i] -= 'a' - 'A'
		}
	}
	return string(b)
}

func (f *formatter) formatPattern(pat Pattern) string {
	if pat == nil {
		return ""
	}
	switch p := pat.(type) {
	case *WildcardPattern:
		return "_"
	case *IdentPattern:
		return p.Name
	case *LiteralPattern:
		if p.Negated {
			return "-" + f.formatExpr(p.Literal, 0, 0, false)
		}
		return f.formatExpr(p.Literal, 0, 0, false)
	case *VariantPattern:
		var b strings.Builder
		b.WriteString(strings.Join(p.Path, "."))
		if p.HasParens || len(p.Args) > 0 {
			b.WriteByte('(')
			for i, arg := range p.Args {
				if i > 0 {
					b.WriteString(", ")
				}
				b.WriteString(f.formatPattern(arg))
			}
			b.WriteByte(')')
		}
		return b.String()
	default:
		return ""
	}
}
