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

var protocolNeutralCoreDirs = []string{
	"internal/codegen",
	"internal/cst",
	"internal/interp",
	"internal/pkg",
	"internal/sir",
	"internal/spec",
	"internal/stdembed",
	"internal/verify",
	"internal/vir",
}

var forbiddenProtocolTokens = []string{
	"asyncapi",
	"graphql",
	"openapi",
	"swagger",
}

var retiredLayerTargetDirs = []string{
	"cmd",
	"internal",
}

var retiredLayerIdentifiers = map[string]bool{
	"LayerDomain":          true,
	"LayerWorkflow":        true,
	"LayerService":         true,
	"StdModuleMinLayer":    true,
	"IsExternalDriverPath": true,
	"DefaultLayerConfig":   true,
}

// CheckProtocolNeutrality parses every non-test .go file across Sheer's core
// packages (`internal/{cst,sir,interp,codegen,vir,verify,spec}/`) in
// deterministic sorted path order and rejects any AST identifier or string
// literal referencing protocol-specific generator tokens (`openapi`,
// `asyncapi`, `graphql`, `swagger`).
func CheckProtocolNeutrality(repoRoot string) []Violation {
	var vs []Violation
	var relPaths []string

	for _, coreDir := range protocolNeutralCoreDirs {
		absDir := filepath.Join(repoRoot, filepath.FromSlash(coreDir))
		info, err := os.Stat(absDir)
		if err != nil {
			if os.IsNotExist(err) {
				continue
			}
			vs = append(vs, Violation{
				Code:    "SHR-GATE-PROTO-000",
				Check:   "protocol-neutrality",
				File:    coreDir,
				Message: fmt.Sprintf("unable to stat core directory: %v", err),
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
			rel, relErr := filepath.Rel(repoRoot, path)
			if relErr != nil {
				rel = path
			}
			relPaths = append(relPaths, filepath.ToSlash(rel))
			return nil
		})
		if walkErr != nil {
			vs = append(vs, Violation{
				Code:    "SHR-GATE-PROTO-000",
				Check:   "protocol-neutrality",
				File:    coreDir,
				Message: fmt.Sprintf("walk failed: %v", walkErr),
			})
		}
	}

	sort.Strings(relPaths)

	for _, rel := range relPaths {
		fullPath := filepath.Join(repoRoot, filepath.FromSlash(rel))
		src, err := os.ReadFile(fullPath)
		if err != nil {
			vs = append(vs, Violation{
				Code:    "SHR-GATE-PROTO-000",
				Check:   "protocol-neutrality",
				File:    rel,
				Message: fmt.Sprintf("failed to read file: %v", err),
			})
			continue
		}
		vs = append(vs, CheckProtocolNeutralityFile(rel, src)...)
	}

	return vs
}

// CheckProtocolNeutralityFile inspects a single Go source file's AST for
// forbidden protocol-specific generator identifiers and string literals.
func CheckProtocolNeutralityFile(relPath string, src []byte) []Violation {
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, relPath, src, parser.SkipObjectResolution)
	if err != nil {
		return []Violation{{
			Code:    "SHR-GATE-PROTO-000",
			Check:   "protocol-neutrality",
			File:    relPath,
			Message: fmt.Sprintf("go/parser error: %v", err),
		}}
	}

	var vs []Violation
	ast.Inspect(file, func(n ast.Node) bool {
		switch node := n.(type) {
		case *ast.Ident:
			lower := strings.ToLower(node.Name)
			for _, tok := range forbiddenProtocolTokens {
				if strings.Contains(lower, tok) {
					pos := fset.Position(node.Pos())
					vs = append(vs, Violation{
						Code:    "SHR-GATE-PROTO-001",
						Check:   "protocol-neutrality",
						File:    relPath,
						Line:    pos.Line,
						Message: fmt.Sprintf("forbidden protocol-specific identifier %q matches %q (Sheer core must remain protocol-neutral)", node.Name, tok),
					})
				}
			}
		case *ast.BasicLit:
			if node.Kind != token.STRING {
				return true
			}
			val, unqErr := strconv.Unquote(node.Value)
			if unqErr != nil {
				val = node.Value
			}
			lower := strings.ToLower(val)
			for _, tok := range forbiddenProtocolTokens {
				if strings.Contains(lower, tok) {
					pos := fset.Position(node.Pos())
					vs = append(vs, Violation{
						Code:    "SHR-GATE-PROTO-001",
						Check:   "protocol-neutrality",
						File:    relPath,
						Line:    pos.Line,
						Message: fmt.Sprintf("forbidden protocol-specific string literal %q matches %q (Sheer core must remain protocol-neutral)", val, tok),
					})
				}
			}
		}
		return true
	})

	return vs
}

// CheckRetiredLayerIdentifiers parses every non-test .go file under internal/
// (excluding internal/gate/) and cmd/ in deterministic sorted path order and
// rejects any AST identifier re-introducing retired 3-layer hardcoded symbols
// (LayerDomain, LayerWorkflow, LayerService, StdModuleMinLayer,
// IsExternalDriverPath, DefaultLayerConfig).
func CheckRetiredLayerIdentifiers(repoRoot string) []Violation {
	var vs []Violation
	var relPaths []string

	for _, dir := range retiredLayerTargetDirs {
		absDir := filepath.Join(repoRoot, filepath.FromSlash(dir))
		info, err := os.Stat(absDir)
		if err != nil {
			if os.IsNotExist(err) {
				continue
			}
			vs = append(vs, Violation{
				Code:    "SHR-GATE-LAYER-000",
				Check:   "retired-layers",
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
			rel, relErr := filepath.Rel(repoRoot, path)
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
				Code:    "SHR-GATE-LAYER-000",
				Check:   "retired-layers",
				File:    dir,
				Message: fmt.Sprintf("walk failed: %v", walkErr),
			})
		}
	}

	sort.Strings(relPaths)

	for _, rel := range relPaths {
		fullPath := filepath.Join(repoRoot, filepath.FromSlash(rel))
		src, err := os.ReadFile(fullPath)
		if err != nil {
			vs = append(vs, Violation{
				Code:    "SHR-GATE-LAYER-000",
				Check:   "retired-layers",
				File:    rel,
				Message: fmt.Sprintf("failed to read file: %v", err),
			})
			continue
		}
		vs = append(vs, CheckRetiredLayerIdentifiersFile(rel, src)...)
	}

	return vs
}

// CheckRetiredLayerIdentifiersFile inspects a single Go source file's AST for
// retired 3-layer hardcoded identifiers.
func CheckRetiredLayerIdentifiersFile(relPath string, src []byte) []Violation {
	relPath = filepath.ToSlash(relPath)
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, relPath, src, parser.SkipObjectResolution)
	if err != nil {
		return []Violation{{
			Code:    "SHR-GATE-LAYER-000",
			Check:   "retired-layers",
			File:    relPath,
			Message: fmt.Sprintf("go/parser error: %v", err),
		}}
	}

	var vs []Violation
	ast.Inspect(file, func(n ast.Node) bool {
		ident, ok := n.(*ast.Ident)
		if !ok {
			return true
		}
		if retiredLayerIdentifiers[ident.Name] {
			pos := fset.Position(ident.Pos())
			vs = append(vs, Violation{
				Code:    "SHR-GATE-LAYER-001",
				Check:   "retired-layers",
				File:    relPath,
				Line:    pos.Line,
				Message: fmt.Sprintf("forbidden retired 3-layer identifier %q (architectural layers must use generic [layers.<name>] rules)", ident.Name),
			})
		}
		return true
	})

	return vs
}
