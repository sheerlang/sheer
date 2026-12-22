package gate

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"io/fs"
	"os"
	"path/filepath"
	"sort"
	"strings"
)

var sirRefTargetDirs = []string{
	"internal/codegen",
	"internal/interp",
	"internal/sir",
	"internal/spec",
	"internal/stdembed",
	"internal/verify",
	"internal/vir",
}

var sirRefExcludedFiles = map[string]bool{
	"internal/sir/resolve.go":   true,
	"internal/sir/typecheck.go": true,
}

// CheckSIRResolvedRefs parses non-test .go files across downstream compiler,
// verifier, interpreter, codegen, spec, and non-resolution SIR passes in
// deterministic sorted order and enforces SHR-GATE-SIR-001:
//  1. No indexing into .ModuleByPath[...] outside internal/sir/.
//  2. No calls to .CanonicalModule(arg) or .LookupType(arg, ...) where arg is
//     dynamically constructed via strings.Join, fmt.Sprintf, or binary '+' /
//     '+=' string concatenation (directly or via a local variable in the same
//     function).
func CheckSIRResolvedRefs(root string) []Violation {
	var vs []Violation
	var relPaths []string

	for _, dir := range sirRefTargetDirs {
		absDir := filepath.Join(root, filepath.FromSlash(dir))
		info, err := os.Stat(absDir)
		if err != nil {
			if os.IsNotExist(err) {
				continue
			}
			vs = append(vs, Violation{
				Code:    "SHR-GATE-SIR-000",
				Check:   "sir-refs",
				File:    dir,
				Message: fmt.Sprintf("unable to stat directory: %v", err),
			})
			continue
		}
		if !info.IsDir() {
			continue
		}

		walkErr := filepath.WalkDir(absDir, func(path string, d fs.DirEntry, err error) error {
			if err != nil {
				return err
			}
			if d.IsDir() {
				name := d.Name()
				if name == ".git" || name == "vendor" || name == "testdata" {
					return filepath.SkipDir
				}
				return nil
			}
			name := d.Name()
			if !strings.HasSuffix(name, ".go") || strings.HasSuffix(name, "_test.go") {
				return nil
			}
			rel, relErr := filepath.Rel(root, path)
			if relErr != nil {
				rel = path
			}
			rel = filepath.ToSlash(rel)
			if sirRefExcludedFiles[rel] {
				return nil
			}
			relPaths = append(relPaths, rel)
			return nil
		})
		if walkErr != nil {
			vs = append(vs, Violation{
				Code:    "SHR-GATE-SIR-000",
				Check:   "sir-refs",
				File:    dir,
				Message: fmt.Sprintf("walk failed: %v", walkErr),
			})
		}
	}

	sort.Strings(relPaths)

	for _, rel := range relPaths {
		fullPath := filepath.Join(root, filepath.FromSlash(rel))
		src, err := os.ReadFile(fullPath)
		if err != nil {
			vs = append(vs, Violation{
				Code:    "SHR-GATE-SIR-000",
				Check:   "sir-refs",
				File:    rel,
				Message: fmt.Sprintf("failed to read file: %v", err),
			})
			continue
		}
		vs = append(vs, CheckSIRResolvedRefsFile(rel, src)...)
	}

	return vs
}

// CheckSIRResolvedRefsFile inspects a single Go source file's AST for
// SHR-GATE-SIR-001 violations.
func CheckSIRResolvedRefsFile(relPath string, src []byte) []Violation {
	relPath = filepath.ToSlash(relPath)
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, relPath, src, parser.SkipObjectResolution)
	if err != nil {
		return []Violation{{
			Code:    "SHR-GATE-SIR-000",
			Check:   "sir-refs",
			File:    relPath,
			Message: fmt.Sprintf("go/parser error: %v", err),
		}}
	}

	c := &sirRefChecker{
		relPath:    relPath,
		fset:       fset,
		inSIR:      strings.HasPrefix(relPath, "internal/sir/"),
		stringsImp: collectPkgImports(file, "strings"),
		fmtImp:     collectPkgImports(file, "fmt"),
	}

	pkgTainted := make(map[string]string)
	pkgModMapAliases := make(map[string]bool)

	// Inspect package-level variable/constant declarations first.
	for _, decl := range file.Decls {
		if gd, ok := decl.(*ast.GenDecl); ok {
			c.walkGenDecl(gd, pkgTainted, pkgModMapAliases, nil)
		}
	}

	// Inspect every function and method declaration.
	for _, decl := range file.Decls {
		fn, ok := decl.(*ast.FuncDecl)
		if !ok || fn.Body == nil {
			continue
		}
		tainted := cloneStringMap(pkgTainted)
		modMapAliases := cloneBoolMap(pkgModMapAliases)
		removeFieldListNames(fn.Recv, tainted, modMapAliases)
		if fn.Type != nil {
			removeFieldListNames(fn.Type.Params, tainted, modMapAliases)
			removeFieldListNames(fn.Type.Results, tainted, modMapAliases)
		}
		c.walkBlock(fn.Body, tainted, modMapAliases, nil)
	}

	return c.vs
}

type sirRefChecker struct {
	relPath    string
	fset       *token.FileSet
	inSIR      bool
	stringsImp pkgImportInfo
	fmtImp     pkgImportInfo
	vs         []Violation
}

func (c *sirRefChecker) addViolation(pos token.Pos, msg string) {
	p := c.fset.Position(pos)
	c.vs = append(c.vs, Violation{
		Code:    "SHR-GATE-SIR-001",
		Check:   "sir-refs",
		File:    c.relPath,
		Line:    p.Line,
		Message: msg,
	})
}

func (c *sirRefChecker) walkGenDecl(gd *ast.GenDecl, tainted map[string]string, modMapAliases map[string]bool, localDecls map[string]bool) {
	for _, spec := range gd.Specs {
		vs, ok := spec.(*ast.ValueSpec)
		if !ok {
			continue
		}
		for _, v := range vs.Values {
			c.inspectExpr(v, tainted, modMapAliases)
		}
		for i, name := range vs.Names {
			if name == nil || name.Name == "_" {
				continue
			}
			if localDecls != nil {
				localDecls[name.Name] = true
			}
			if i < len(vs.Values) {
				if reason := c.dynamicModuleReason(vs.Values[i], tainted); reason != "" {
					tainted[name.Name] = reason
				} else {
					delete(tainted, name.Name)
				}
				if !c.inSIR && isModuleByPathSelector(vs.Values[i]) {
					modMapAliases[name.Name] = true
				} else {
					delete(modMapAliases, name.Name)
				}
			} else {
				delete(tainted, name.Name)
				delete(modMapAliases, name.Name)
			}
		}
	}
}

func (c *sirRefChecker) walkBlock(block *ast.BlockStmt, tainted map[string]string, modMapAliases map[string]bool, localDecls map[string]bool) {
	if block == nil {
		return
	}
	for _, stmt := range block.List {
		c.walkStmt(stmt, tainted, modMapAliases, localDecls)
	}
}

func (c *sirRefChecker) walkStmt(stmt ast.Stmt, tainted map[string]string, modMapAliases map[string]bool, localDecls map[string]bool) {
	if stmt == nil {
		return
	}
	switch s := stmt.(type) {
	case *ast.BlockStmt:
		subTainted := cloneStringMap(tainted)
		subAliases := cloneBoolMap(modMapAliases)
		subDecls := make(map[string]bool)
		c.walkBlock(s, subTainted, subAliases, subDecls)
		mergeBranchTaint(tainted, modMapAliases, subTainted, subAliases, subDecls)

	case *ast.DeclStmt:
		if gd, ok := s.Decl.(*ast.GenDecl); ok {
			c.walkGenDecl(gd, tainted, modMapAliases, localDecls)
		}

	case *ast.AssignStmt:
		for _, rhs := range s.Rhs {
			c.inspectExpr(rhs, tainted, modMapAliases)
		}
		for _, lhs := range s.Lhs {
			c.inspectExpr(lhs, tainted, modMapAliases)
		}
		if s.Tok == token.ADD_ASSIGN {
			if len(s.Lhs) == 1 {
				if id, ok := unwrapParens(s.Lhs[0]).(*ast.Ident); ok && id.Name != "_" {
					tainted[id.Name] = "compound '+=' string concatenation"
					delete(modMapAliases, id.Name)
				}
			}
			return
		}
		if s.Tok == token.DEFINE || s.Tok == token.ASSIGN {
			if len(s.Lhs) == len(s.Rhs) {
				for i := range s.Lhs {
					id, ok := unwrapParens(s.Lhs[i]).(*ast.Ident)
					if !ok || id.Name == "_" {
						continue
					}
					if s.Tok == token.DEFINE && localDecls != nil {
						localDecls[id.Name] = true
					}
					if reason := c.dynamicModuleReason(s.Rhs[i], tainted); reason != "" {
						tainted[id.Name] = reason
					} else {
						delete(tainted, id.Name)
					}
					if !c.inSIR && isModuleByPathSelector(s.Rhs[i]) {
						modMapAliases[id.Name] = true
					} else {
						delete(modMapAliases, id.Name)
					}
				}
			} else {
				for _, lhs := range s.Lhs {
					if id, ok := unwrapParens(lhs).(*ast.Ident); ok && id.Name != "_" {
						if s.Tok == token.DEFINE && localDecls != nil {
							localDecls[id.Name] = true
						}
						delete(tainted, id.Name)
						delete(modMapAliases, id.Name)
					}
				}
			}
		}

	case *ast.ExprStmt:
		c.inspectExpr(s.X, tainted, modMapAliases)

	case *ast.ReturnStmt:
		for _, res := range s.Results {
			c.inspectExpr(res, tainted, modMapAliases)
		}

	case *ast.DeferStmt:
		c.inspectExpr(s.Call, tainted, modMapAliases)

	case *ast.GoStmt:
		c.inspectExpr(s.Call, tainted, modMapAliases)

	case *ast.SendStmt:
		c.inspectExpr(s.Chan, tainted, modMapAliases)
		c.inspectExpr(s.Value, tainted, modMapAliases)

	case *ast.IncDecStmt:
		c.inspectExpr(s.X, tainted, modMapAliases)

	case *ast.LabeledStmt:
		c.walkStmt(s.Stmt, tainted, modMapAliases, localDecls)

	case *ast.IfStmt:
		ifTainted := cloneStringMap(tainted)
		ifAliases := cloneBoolMap(modMapAliases)
		ifDecls := make(map[string]bool)
		if s.Init != nil {
			c.walkStmt(s.Init, ifTainted, ifAliases, ifDecls)
		}
		c.inspectExpr(s.Cond, ifTainted, ifAliases)

		bodyTainted := cloneStringMap(ifTainted)
		bodyAliases := cloneBoolMap(ifAliases)
		bodyDecls := make(map[string]bool)
		c.walkBlock(s.Body, bodyTainted, bodyAliases, bodyDecls)
		mergeBranchTaint(ifTainted, ifAliases, bodyTainted, bodyAliases, bodyDecls)

		if s.Else != nil {
			elseTainted := cloneStringMap(ifTainted)
			elseAliases := cloneBoolMap(ifAliases)
			elseDecls := make(map[string]bool)
			c.walkStmt(s.Else, elseTainted, elseAliases, elseDecls)
			mergeBranchTaint(ifTainted, ifAliases, elseTainted, elseAliases, elseDecls)
		}
		mergeBranchTaint(tainted, modMapAliases, ifTainted, ifAliases, ifDecls)

	case *ast.ForStmt:
		forTainted := cloneStringMap(tainted)
		forAliases := cloneBoolMap(modMapAliases)
		forDecls := make(map[string]bool)
		if s.Init != nil {
			c.walkStmt(s.Init, forTainted, forAliases, forDecls)
		}
		c.inspectExpr(s.Cond, forTainted, forAliases)
		c.walkBlock(s.Body, forTainted, forAliases, forDecls)
		if s.Post != nil {
			c.walkStmt(s.Post, forTainted, forAliases, forDecls)
		}
		mergeBranchTaint(tainted, modMapAliases, forTainted, forAliases, forDecls)

	case *ast.RangeStmt:
		c.inspectExpr(s.X, tainted, modMapAliases)
		rngTainted := cloneStringMap(tainted)
		rngAliases := cloneBoolMap(modMapAliases)
		rngDecls := make(map[string]bool)
		for _, expr := range []ast.Expr{s.Key, s.Value} {
			if id, ok := unwrapParens(expr).(*ast.Ident); ok && id.Name != "_" {
				if s.Tok == token.DEFINE {
					rngDecls[id.Name] = true
				}
				delete(rngTainted, id.Name)
				delete(rngAliases, id.Name)
			}
		}
		c.walkBlock(s.Body, rngTainted, rngAliases, rngDecls)
		mergeBranchTaint(tainted, modMapAliases, rngTainted, rngAliases, rngDecls)

	case *ast.SwitchStmt:
		swTainted := cloneStringMap(tainted)
		swAliases := cloneBoolMap(modMapAliases)
		swDecls := make(map[string]bool)
		if s.Init != nil {
			c.walkStmt(s.Init, swTainted, swAliases, swDecls)
		}
		c.inspectExpr(s.Tag, swTainted, swAliases)
		if s.Body != nil {
			for _, clauseStmt := range s.Body.List {
				cc, ok := clauseStmt.(*ast.CaseClause)
				if !ok {
					continue
				}
				for _, expr := range cc.List {
					c.inspectExpr(expr, swTainted, swAliases)
				}
				caseTainted := cloneStringMap(swTainted)
				caseAliases := cloneBoolMap(swAliases)
				caseDecls := make(map[string]bool)
				for _, st := range cc.Body {
					c.walkStmt(st, caseTainted, caseAliases, caseDecls)
				}
				mergeBranchTaint(swTainted, swAliases, caseTainted, caseAliases, caseDecls)
			}
		}
		mergeBranchTaint(tainted, modMapAliases, swTainted, swAliases, swDecls)

	case *ast.TypeSwitchStmt:
		swTainted := cloneStringMap(tainted)
		swAliases := cloneBoolMap(modMapAliases)
		swDecls := make(map[string]bool)
		if s.Init != nil {
			c.walkStmt(s.Init, swTainted, swAliases, swDecls)
		}
		c.walkStmt(s.Assign, swTainted, swAliases, swDecls)
		if s.Body != nil {
			for _, clauseStmt := range s.Body.List {
				cc, ok := clauseStmt.(*ast.CaseClause)
				if !ok {
					continue
				}
				caseTainted := cloneStringMap(swTainted)
				caseAliases := cloneBoolMap(swAliases)
				caseDecls := make(map[string]bool)
				for _, st := range cc.Body {
					c.walkStmt(st, caseTainted, caseAliases, caseDecls)
				}
				mergeBranchTaint(swTainted, swAliases, caseTainted, caseAliases, caseDecls)
			}
		}
		mergeBranchTaint(tainted, modMapAliases, swTainted, swAliases, swDecls)

	case *ast.SelectStmt:
		if s.Body != nil {
			for _, clauseStmt := range s.Body.List {
				cc, ok := clauseStmt.(*ast.CommClause)
				if !ok {
					continue
				}
				caseTainted := cloneStringMap(tainted)
				caseAliases := cloneBoolMap(modMapAliases)
				caseDecls := make(map[string]bool)
				if cc.Comm != nil {
					c.walkStmt(cc.Comm, caseTainted, caseAliases, caseDecls)
				}
				for _, st := range cc.Body {
					c.walkStmt(st, caseTainted, caseAliases, caseDecls)
				}
				mergeBranchTaint(tainted, modMapAliases, caseTainted, caseAliases, caseDecls)
			}
		}
	}
}

func (c *sirRefChecker) inspectExpr(expr ast.Expr, tainted map[string]string, modMapAliases map[string]bool) {
	if expr == nil {
		return
	}
	ast.Inspect(expr, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		switch node := n.(type) {
		case *ast.FuncLit:
			litTainted := cloneStringMap(tainted)
			litAliases := cloneBoolMap(modMapAliases)
			if node.Type != nil {
				removeFieldListNames(node.Type.Params, litTainted, litAliases)
				removeFieldListNames(node.Type.Results, litTainted, litAliases)
			}
			c.walkBlock(node.Body, litTainted, litAliases, nil)
			return false

		case *ast.IndexExpr:
			if !c.inSIR {
				x := unwrapParens(node.X)
				if isModuleByPathSelector(x) {
					c.addViolation(node.Pos(), "direct indexing into .ModuleByPath[...] outside internal/sir/ is forbidden; use sir.Program.CanonicalModule with pre-resolved SIR metadata")
				} else if id, ok := x.(*ast.Ident); ok && modMapAliases[id.Name] {
					c.addViolation(node.Pos(), fmt.Sprintf("indexing into local alias %q of .ModuleByPath outside internal/sir/ is forbidden; use sir.Program.CanonicalModule with pre-resolved SIR metadata", id.Name))
				}
			}

		case *ast.CallExpr:
			if sel, ok := unwrapParens(node.Fun).(*ast.SelectorExpr); ok && sel.Sel != nil {
				if (sel.Sel.Name == "CanonicalModule" || sel.Sel.Name == "LookupType") && len(node.Args) >= 1 {
					if reason := c.dynamicModuleReason(node.Args[0], tainted); reason != "" {
						c.addViolation(
							node.Pos(),
							fmt.Sprintf("call to .%s(...) with dynamically constructed module path (%s) is forbidden; pass a pre-resolved canonical module path from SIR metadata", sel.Sel.Name, reason),
						)
					}
				}
			}
		}
		return true
	})
}

func (c *sirRefChecker) dynamicModuleReason(expr ast.Expr, tainted map[string]string) string {
	if expr == nil {
		return ""
	}
	switch e := unwrapParens(expr).(type) {
	case *ast.BinaryExpr:
		if e.Op == token.ADD {
			return "binary '+' string concatenation"
		}
	case *ast.CallExpr:
		if matchImportedFunc(e.Fun, "Join", c.stringsImp) {
			return "strings.Join(...)"
		}
		if matchImportedFunc(e.Fun, "Sprintf", c.fmtImp) {
			return "fmt.Sprintf(...)"
		}
		if id, ok := unwrapParens(e.Fun).(*ast.Ident); ok && id.Name == "string" && len(e.Args) == 1 {
			return c.dynamicModuleReason(e.Args[0], tainted)
		}
	case *ast.Ident:
		if reason, ok := tainted[e.Name]; ok {
			return fmt.Sprintf("local variable %q initialized via %s", e.Name, reason)
		}
	}
	return ""
}

func isModuleByPathSelector(expr ast.Expr) bool {
	if expr == nil {
		return false
	}
	sel, ok := unwrapParens(expr).(*ast.SelectorExpr)
	return ok && sel.Sel != nil && sel.Sel.Name == "ModuleByPath"
}

func matchImportedFunc(fun ast.Expr, funcName string, imp pkgImportInfo) bool {
	switch f := unwrapParens(fun).(type) {
	case *ast.SelectorExpr:
		if f.Sel == nil || f.Sel.Name != funcName {
			return false
		}
		if id, ok := unwrapParens(f.X).(*ast.Ident); ok {
			return imp.aliases[id.Name]
		}
	case *ast.Ident:
		return imp.dotImported && f.Name == funcName
	}
	return false
}

func removeFieldListNames(fl *ast.FieldList, tainted map[string]string, modMapAliases map[string]bool) {
	if fl == nil {
		return
	}
	for _, field := range fl.List {
		for _, name := range field.Names {
			if name != nil {
				delete(tainted, name.Name)
				delete(modMapAliases, name.Name)
			}
		}
	}
}

func cloneStringMap(m map[string]string) map[string]string {
	out := make(map[string]string, len(m))
	for k, v := range m {
		out[k] = v
	}
	return out
}

func cloneBoolMap(m map[string]bool) map[string]bool {
	out := make(map[string]bool, len(m))
	for k, v := range m {
		out[k] = v
	}
	return out
}

func mergeBranchTaint(parentTainted map[string]string, parentAliases map[string]bool, childTainted map[string]string, childAliases map[string]bool, childDecls map[string]bool) {
	for k, v := range childTainted {
		if !childDecls[k] {
			parentTainted[k] = v
		}
	}
	for k, v := range childAliases {
		if v && !childDecls[k] {
			parentAliases[k] = true
		}
	}
}
