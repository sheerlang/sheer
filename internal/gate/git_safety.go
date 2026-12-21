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
	"strconv"
	"strings"
)

var gitSafetyTargetDirs = []string{
	"cmd",
	"internal",
}

// CheckGitSafety parses all non-test .go files under internal/ and cmd/
// (excluding internal/gate/) in deterministic sorted order and enforces
// SHR-GATE-GIT-001:
//  1. No import of "archive/tar".
//  2. No exec.Command / exec.CommandContext invocation passing "archive" as a
//     string literal argument alongside a git invocation, and no helper string
//     literal containing "git archive".
func CheckGitSafety(root string) []Violation {
	var vs []Violation
	var relPaths []string

	for _, dir := range gitSafetyTargetDirs {
		absDir := filepath.Join(root, filepath.FromSlash(dir))
		info, err := os.Stat(absDir)
		if err != nil {
			if os.IsNotExist(err) {
				continue
			}
			vs = append(vs, Violation{
				Code:    "SHR-GATE-GIT-000",
				Check:   "git-safety",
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
			rel, relErr := filepath.Rel(root, path)
			if relErr != nil {
				rel = path
			}
			rel = filepath.ToSlash(rel)
			if d.IsDir() {
				name := d.Name()
				if name == ".git" || name == "vendor" || name == "testdata" {
					return filepath.SkipDir
				}
				if rel == "internal/gate" || strings.HasPrefix(rel, "internal/gate/") {
					return filepath.SkipDir
				}
				return nil
			}
			name := d.Name()
			if !strings.HasSuffix(name, ".go") || strings.HasSuffix(name, "_test.go") {
				return nil
			}
			if strings.HasPrefix(rel, "internal/gate/") {
				return nil
			}
			relPaths = append(relPaths, rel)
			return nil
		})
		if walkErr != nil {
			vs = append(vs, Violation{
				Code:    "SHR-GATE-GIT-000",
				Check:   "git-safety",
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
				Code:    "SHR-GATE-GIT-000",
				Check:   "git-safety",
				File:    rel,
				Message: fmt.Sprintf("failed to read file: %v", err),
			})
			continue
		}
		vs = append(vs, CheckGitSafetyFile(rel, src)...)
	}

	return vs
}

// CheckGitSafetyFile inspects a single Go source file's AST for
// SHR-GATE-GIT-001 violations.
func CheckGitSafetyFile(relPath string, src []byte) []Violation {
	relPath = filepath.ToSlash(relPath)
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, relPath, src, parser.SkipObjectResolution)
	if err != nil {
		return []Violation{{
			Code:    "SHR-GATE-GIT-000",
			Check:   "git-safety",
			File:    relPath,
			Message: fmt.Sprintf("go/parser error: %v", err),
		}}
	}

	var vs []Violation
	execImp := collectImportAliases(file, "os/exec", "exec")

	// 1. Reject any import of "archive/tar".
	importPathLits := make(map[*ast.BasicLit]bool, len(file.Imports))
	for _, imp := range file.Imports {
		importPathLits[imp.Path] = true
		importPath, unqErr := strconv.Unquote(imp.Path.Value)
		if unqErr != nil {
			continue
		}
		if importPath == "archive/tar" {
			pos := fset.Position(imp.Pos())
			vs = append(vs, Violation{
				Code:    "SHR-GATE-GIT-001",
				Check:   "git-safety",
				File:    relPath,
				Line:    pos.Line,
				Message: `forbidden import "archive/tar" (git archive / tar extraction is banned; use git ls-tree + git cat-file --batch)`,
			})
		}
	}

	// Collect package-level string/slice helpers that reference "git" or "archive".
	pkgGitVars := make(map[string]bool)
	pkgArchiveVars := make(map[string]bool)
	pkgArchiveSlices := make(map[string]bool)
	for _, decl := range file.Decls {
		gd, ok := decl.(*ast.GenDecl)
		if !ok {
			continue
		}
		for _, spec := range gd.Specs {
			vsSpec, ok := spec.(*ast.ValueSpec)
			if !ok {
				continue
			}
			for i, name := range vsSpec.Names {
				if name == nil || name.Name == "_" || i >= len(vsSpec.Values) {
					continue
				}
				recordGitSafetyBinding(name.Name, vsSpec.Values[i], execImp, pkgGitVars, pkgArchiveVars, pkgArchiveSlices)
			}
		}
	}

	// 2. Reject exec.Command / exec.CommandContext passing "archive" to git,
	// and any helper string literal containing "git archive".
	checkCall := func(call *ast.CallExpr, gitVars, archiveVars, archiveSlices map[string]bool) {
		var nameExpr ast.Expr
		var cmdArgs []ast.Expr
		switch {
		case matchImportedFunc(call.Fun, "Command", execImp) && len(call.Args) >= 2:
			nameExpr = call.Args[0]
			cmdArgs = call.Args[1:]
		case matchImportedFunc(call.Fun, "CommandContext", execImp) && len(call.Args) >= 3:
			nameExpr = call.Args[1]
			cmdArgs = call.Args[2:]
		default:
			return
		}
		if isGitInvocationExpr(nameExpr, execImp, gitVars) && hasArchiveCommandArg(cmdArgs, archiveVars, archiveSlices) {
			pos := fset.Position(call.Pos())
			vs = append(vs, Violation{
				Code:    "SHR-GATE-GIT-001",
				Check:   "git-safety",
				File:    relPath,
				Line:    pos.Line,
				Message: `forbidden git "archive" invocation via exec.Command/CommandContext; use git ls-tree + git cat-file --batch`,
			})
		}
	}

	inspectNodeForCalls := func(root ast.Node, gitVars, archiveVars, archiveSlices map[string]bool) {
		ast.Inspect(root, func(n ast.Node) bool {
			if n == nil {
				return false
			}
			switch node := n.(type) {
			case *ast.AssignStmt:
				if len(node.Lhs) == len(node.Rhs) {
					for i := range node.Lhs {
						if id, ok := unwrapParens(node.Lhs[i]).(*ast.Ident); ok && id.Name != "_" {
							recordGitSafetyBinding(id.Name, node.Rhs[i], execImp, gitVars, archiveVars, archiveSlices)
						}
					}
				} else if len(node.Rhs) == 1 && len(node.Lhs) >= 1 {
					if id, ok := unwrapParens(node.Lhs[0]).(*ast.Ident); ok && id.Name != "_" {
						recordGitSafetyBinding(id.Name, node.Rhs[0], execImp, gitVars, archiveVars, archiveSlices)
					}
				}
			case *ast.ValueSpec:
				for i, name := range node.Names {
					if name != nil && name.Name != "_" && i < len(node.Values) {
						recordGitSafetyBinding(name.Name, node.Values[i], execImp, gitVars, archiveVars, archiveSlices)
					}
				}
			case *ast.CallExpr:
				checkCall(node, gitVars, archiveVars, archiveSlices)
			}
			return true
		})
	}

	// Inspect each function body with its own copy of binding sets, and inspect
	// package-level initializers directly.
	for _, decl := range file.Decls {
		switch d := decl.(type) {
		case *ast.FuncDecl:
			if d.Body == nil {
				continue
			}
			inspectNodeForCalls(d.Body, cloneBoolMap(pkgGitVars), cloneBoolMap(pkgArchiveVars), cloneBoolMap(pkgArchiveSlices))
		case *ast.GenDecl:
			inspectNodeForCalls(d, cloneBoolMap(pkgGitVars), cloneBoolMap(pkgArchiveVars), cloneBoolMap(pkgArchiveSlices))
		}
	}

	// Also reject any string literal helper referencing "git archive".
	ast.Inspect(file, func(n ast.Node) bool {
		lit, ok := n.(*ast.BasicLit)
		if !ok || lit.Kind != token.STRING || importPathLits[lit] {
			return true
		}
		val, unqErr := strconv.Unquote(lit.Value)
		if unqErr != nil {
			val = lit.Value
		}
		if strings.Contains(strings.ToLower(val), "git archive") {
			pos := fset.Position(lit.Pos())
			vs = append(vs, Violation{
				Code:    "SHR-GATE-GIT-001",
				Check:   "git-safety",
				File:    relPath,
				Line:    pos.Line,
				Message: `forbidden helper literal referencing "git archive"; use git ls-tree + git cat-file --batch`,
			})
		}
		return true
	})

	return vs
}

func collectImportAliases(file *ast.File, targetImportPath, defaultPkgName string) pkgImportInfo {
	info := pkgImportInfo{
		aliases: make(map[string]bool),
	}
	for _, imp := range file.Imports {
		importPath, err := strconv.Unquote(imp.Path.Value)
		if err != nil || importPath != targetImportPath {
			continue
		}
		if imp.Name == nil {
			info.aliases[defaultPkgName] = true
		} else if imp.Name.Name == "." {
			info.dotImported = true
		} else if imp.Name.Name != "_" {
			info.aliases[imp.Name.Name] = true
		}
	}
	return info
}

func recordGitSafetyBinding(name string, rhs ast.Expr, execImp pkgImportInfo, gitVars, archiveVars, archiveSlices map[string]bool) {
	if isGitInvocationExpr(rhs, execImp, gitVars) {
		gitVars[name] = true
	} else {
		delete(gitVars, name)
	}
	if isArchiveLiteralExpr(rhs, archiveVars) {
		archiveVars[name] = true
	} else {
		delete(archiveVars, name)
	}
	if exprContainsArchiveArg(rhs, archiveVars, archiveSlices) {
		archiveSlices[name] = true
	} else {
		delete(archiveSlices, name)
	}
}

func isGitBinaryString(val string) bool {
	norm := strings.ToLower(strings.ReplaceAll(strings.TrimSpace(val), "\\", "/"))
	return norm == "git" || norm == "git.exe" || strings.HasSuffix(norm, "/git") || strings.HasSuffix(norm, "/git.exe")
}

func isGitInvocationExpr(expr ast.Expr, execImp pkgImportInfo, gitVars map[string]bool) bool {
	if expr == nil {
		return false
	}
	switch e := unwrapParens(expr).(type) {
	case *ast.BasicLit:
		if e.Kind != token.STRING {
			return false
		}
		val, err := strconv.Unquote(e.Value)
		return err == nil && isGitBinaryString(val)
	case *ast.Ident:
		return gitVars[e.Name] || strings.Contains(strings.ToLower(e.Name), "git")
	case *ast.SelectorExpr:
		return e.Sel != nil && strings.Contains(strings.ToLower(e.Sel.Name), "git")
	case *ast.CallExpr:
		if matchImportedFunc(e.Fun, "LookPath", execImp) && len(e.Args) == 1 {
			return isGitInvocationExpr(e.Args[0], execImp, gitVars)
		}
		switch fn := unwrapParens(e.Fun).(type) {
		case *ast.Ident:
			return strings.Contains(strings.ToLower(fn.Name), "git")
		case *ast.SelectorExpr:
			return fn.Sel != nil && strings.Contains(strings.ToLower(fn.Sel.Name), "git")
		}
	}
	return false
}

func isArchiveLiteralExpr(expr ast.Expr, archiveVars map[string]bool) bool {
	if expr == nil {
		return false
	}
	switch e := unwrapParens(expr).(type) {
	case *ast.BasicLit:
		if e.Kind != token.STRING {
			return false
		}
		val, err := strconv.Unquote(e.Value)
		return err == nil && val == "archive"
	case *ast.Ident:
		return archiveVars[e.Name]
	}
	return false
}

func exprContainsArchiveArg(expr ast.Expr, archiveVars, archiveSlices map[string]bool) bool {
	if expr == nil {
		return false
	}
	switch e := unwrapParens(expr).(type) {
	case *ast.CompositeLit:
		for _, elt := range e.Elts {
			if isArchiveLiteralExpr(elt, archiveVars) {
				return true
			}
		}
	case *ast.CallExpr:
		if id, ok := unwrapParens(e.Fun).(*ast.Ident); ok && id.Name == "append" {
			for _, arg := range e.Args {
				if isArchiveLiteralExpr(arg, archiveVars) || exprContainsArchiveArg(arg, archiveVars, archiveSlices) {
					return true
				}
			}
		}
	case *ast.Ident:
		return archiveSlices[e.Name]
	}
	return false
}

func hasArchiveCommandArg(args []ast.Expr, archiveVars, archiveSlices map[string]bool) bool {
	for _, arg := range args {
		if isArchiveLiteralExpr(arg, archiveVars) || exprContainsArchiveArg(arg, archiveVars, archiveSlices) {
			return true
		}
	}
	return false
}
