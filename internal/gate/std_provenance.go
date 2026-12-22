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

	"github.com/sheerlang/sheer/internal/codegen"
	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/interp"
	"github.com/sheerlang/sheer/internal/sir"
	"github.com/sheerlang/sheer/internal/stdembed"
	"github.com/sheerlang/sheer/internal/vir"
)

var stdProvenanceTargetDirs = []string{
	"cmd",
	"internal",
}

// CheckStdProvenance parses every non-test .go file under internal/ (excluding
// internal/gate/) and cmd/ in deterministic sorted path order and enforces
// SHR-GATE-STD-001:
//  1. OriginEmbeddedStd may only be referenced in internal/sir/types.go and,
//     guarded by an `if <x>.embeddedStd` branch, in internal/sir/resolve.go.
//  2. Writes to `.origin` or keyed `origin:` fields are only permitted in
//     internal/sir/resolve.go, and even there must assign `OriginUserRoot`,
//     `OriginExternalDep`, or `OriginEmbeddedStd` directly (never integer
//     literals, casts, arithmetic, compound assignments, inc/dec, or `&x.origin`).
//  3. Unkeyed `FileInput{...}` or `Module{...}` composite literals are forbidden
//     in non-test .go files under internal/sir/.
//  4. Non-false writes to the `embeddedStd` field (`embeddedStd: ...` or
//     `.embeddedStd = ...`) or taking its address (`&x.embeddedStd`) may only
//     appear in internal/sir/std_loader.go.
//  5. Non-test .go files in internal/stdembed/ must contain at least one
//     `"embed"` import and must never import `"os"` or `"os/exec"` (or `"os/*"`).
func CheckStdProvenance(repoRoot string) []Violation {
	var vs []Violation
	var relPaths []string

	for _, dir := range stdProvenanceTargetDirs {
		absDir := filepath.Join(repoRoot, filepath.FromSlash(dir))
		info, err := os.Stat(absDir)
		if err != nil {
			if os.IsNotExist(err) {
				continue
			}
			vs = append(vs, Violation{
				Code:    "SHR-GATE-STD-000",
				Check:   "std-provenance",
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
				Code:    "SHR-GATE-STD-000",
				Check:   "std-provenance",
				File:    dir,
				Message: fmt.Sprintf("walk failed: %v", walkErr),
			})
		}
	}

	sort.Strings(relPaths)

	stdembedFileCount := 0
	stdembedHasEmbedImport := false

	for _, rel := range relPaths {
		fullPath := filepath.Join(repoRoot, filepath.FromSlash(rel))
		src, err := os.ReadFile(fullPath)
		if err != nil {
			vs = append(vs, Violation{
				Code:    "SHR-GATE-STD-000",
				Check:   "std-provenance",
				File:    rel,
				Message: fmt.Sprintf("failed to read file: %v", err),
			})
			continue
		}
		fileVs, hasEmbed := checkStdProvenanceFileInternal(rel, src)
		vs = append(vs, fileVs...)
		if strings.HasPrefix(rel, "internal/stdembed/") {
			stdembedFileCount++
			if hasEmbed {
				stdembedHasEmbedImport = true
			}
		}
	}

	if stdembedFileCount == 0 || !stdembedHasEmbedImport {
		vs = append(vs, Violation{
			Code:    "SHR-GATE-STD-001",
			Check:   "std-provenance",
			File:    "internal/stdembed",
			Message: `internal/stdembed/ must contain at least one non-test .go file importing "embed"`,
		})
	}

	return vs
}

// CheckStdProvenanceFile inspects a single non-test Go source file's AST for
// SHR-GATE-STD-001 violations.
func CheckStdProvenanceFile(relPath string, src []byte) []Violation {
	vs, _ := checkStdProvenanceFileInternal(relPath, src)
	return vs
}

func checkStdProvenanceFileInternal(relPath string, src []byte) ([]Violation, bool) {
	relPath = filepath.ToSlash(relPath)
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, relPath, src, parser.SkipObjectResolution)
	if err != nil {
		return []Violation{{
			Code:    "SHR-GATE-STD-000",
			Check:   "std-provenance",
			File:    relPath,
			Message: fmt.Sprintf("go/parser error: %v", err),
		}}, false
	}

	var vs []Violation
	hasEmbedImport := false
	inStdEmbed := strings.HasPrefix(relPath, "internal/stdembed/")

	for _, imp := range file.Imports {
		importPath, unqErr := strconv.Unquote(imp.Path.Value)
		if unqErr != nil {
			continue
		}
		if importPath == "embed" {
			hasEmbedImport = true
		}
		if inStdEmbed && (importPath == "os" || importPath == "os/exec" || strings.HasPrefix(importPath, "os/")) {
			pos := fset.Position(imp.Pos())
			vs = append(vs, Violation{
				Code:    "SHR-GATE-STD-001",
				Check:   "std-provenance",
				File:    relPath,
				Line:    pos.Line,
				Message: fmt.Sprintf("forbidden import %q in internal/stdembed/ (embedded std sources must be loaded strictly via //go:embed, never from host filesystem/exec)", importPath),
			})
		}
	}

	allowOriginUnrestricted := relPath == "internal/sir/types.go"
	allowOriginGuarded := relPath == "internal/sir/resolve.go"
	allowOriginWrite := relPath == "internal/sir/resolve.go"
	allowEmbeddedStdWrite := relPath == "internal/sir/std_loader.go"
	inSirPkg := strings.HasPrefix(relPath, "internal/sir/")

	var stack []ast.Node
	ast.Inspect(file, func(n ast.Node) bool {
		if n == nil {
			stack = stack[:len(stack)-1]
			return false
		}

		switch node := n.(type) {
		case *ast.Ident:
			if node.Name == "OriginEmbeddedStd" && !allowOriginUnrestricted {
				if !(allowOriginGuarded && isInsideEmbeddedStdGuard(stack)) {
					pos := fset.Position(node.Pos())
					vs = append(vs, Violation{
						Code:    "SHR-GATE-STD-001",
						Check:   "std-provenance",
						File:    relPath,
						Line:    pos.Line,
						Message: "OriginEmbeddedStd may only be referenced in internal/sir/types.go or inside an `if <in>.embeddedStd` branch in internal/sir/resolve.go",
					})
				}
			}

		case *ast.KeyValueExpr:
			if keyIdent, ok := unwrapParens(node.Key).(*ast.Ident); ok {
				if keyIdent.Name == "embeddedStd" && !allowEmbeddedStdWrite {
					if !isFalseIdent(node.Value) {
						pos := fset.Position(node.Pos())
						vs = append(vs, Violation{
							Code:    "SHR-GATE-STD-001",
							Check:   "std-provenance",
							File:    relPath,
							Line:    pos.Line,
							Message: "setting `embeddedStd` to a non-false value is only permitted in internal/sir/std_loader.go",
						})
					}
				}
				if keyIdent.Name == "origin" {
					if !allowOriginWrite {
						pos := fset.Position(node.Pos())
						vs = append(vs, Violation{
							Code:    "SHR-GATE-STD-001",
							Check:   "std-provenance",
							File:    relPath,
							Line:    pos.Line,
							Message: "setting `origin` in a composite literal is only permitted in internal/sir/resolve.go",
						})
					} else if !isAllowedOriginIdent(node.Value) {
						pos := fset.Position(node.Pos())
						vs = append(vs, Violation{
							Code:    "SHR-GATE-STD-001",
							Check:   "std-provenance",
							File:    relPath,
							Line:    pos.Line,
							Message: "setting `origin` in internal/sir/resolve.go must use OriginUserRoot, OriginExternalDep, or OriginEmbeddedStd directly",
						})
					}
				}
			}

		case *ast.AssignStmt:
			for i, lhs := range node.Lhs {
				if !allowEmbeddedStdWrite && isEmbeddedStdSelector(lhs) {
					safeClear := node.Tok == token.ASSIGN &&
						len(node.Lhs) == len(node.Rhs) &&
						isFalseIdent(node.Rhs[i])
					if !safeClear {
						pos := fset.Position(lhs.Pos())
						vs = append(vs, Violation{
							Code:    "SHR-GATE-STD-001",
							Check:   "std-provenance",
							File:    relPath,
							Line:    pos.Line,
							Message: "assigning a non-false value to `.embeddedStd` is only permitted in internal/sir/std_loader.go",
						})
					}
				}
				if isOriginSelector(lhs) {
					if !allowOriginWrite {
						pos := fset.Position(lhs.Pos())
						vs = append(vs, Violation{
							Code:    "SHR-GATE-STD-001",
							Check:   "std-provenance",
							File:    relPath,
							Line:    pos.Line,
							Message: "assigning to `.origin` is only permitted in internal/sir/resolve.go",
						})
					} else {
						validOriginAssign := node.Tok == token.ASSIGN &&
							len(node.Lhs) == len(node.Rhs) &&
							isAllowedOriginIdent(node.Rhs[i])
						if !validOriginAssign {
							pos := fset.Position(lhs.Pos())
							vs = append(vs, Violation{
								Code:    "SHR-GATE-STD-001",
								Check:   "std-provenance",
								File:    relPath,
								Line:    pos.Line,
								Message: "assigning to `.origin` in internal/sir/resolve.go must use `= OriginUserRoot`, `= OriginExternalDep`, or `= OriginEmbeddedStd` directly",
							})
						}
					}
				}
			}

		case *ast.IncDecStmt:
			if isOriginSelector(node.X) {
				pos := fset.Position(node.Pos())
				vs = append(vs, Violation{
					Code:    "SHR-GATE-STD-001",
					Check:   "std-provenance",
					File:    relPath,
					Line:    pos.Line,
					Message: "incrementing or decrementing `.origin` is forbidden",
				})
			}

		case *ast.UnaryExpr:
			if node.Op == token.AND {
				if !allowEmbeddedStdWrite && isEmbeddedStdSelector(node.X) {
					pos := fset.Position(node.Pos())
					vs = append(vs, Violation{
						Code:    "SHR-GATE-STD-001",
						Check:   "std-provenance",
						File:    relPath,
						Line:    pos.Line,
						Message: "taking the address of `.embeddedStd` is only permitted in internal/sir/std_loader.go",
					})
				}
				if isOriginSelector(node.X) {
					pos := fset.Position(node.Pos())
					vs = append(vs, Violation{
						Code:    "SHR-GATE-STD-001",
						Check:   "std-provenance",
						File:    relPath,
						Line:    pos.Line,
						Message: "taking the address of `.origin` is forbidden",
					})
				}
			}

		case *ast.CompositeLit:
			if inSirPkg && len(node.Elts) > 0 && hasUnkeyedCompositeElt(node.Elts) {
				if typeName, ok := isFileInputOrModuleLit(node, stack); ok {
					pos := fset.Position(node.Pos())
					vs = append(vs, Violation{
						Code:    "SHR-GATE-STD-001",
						Check:   "std-provenance",
						File:    relPath,
						Line:    pos.Line,
						Message: fmt.Sprintf("unkeyed `%s{...}` composite literal is forbidden in internal/sir/ (use keyed fields so `embeddedStd`/`origin` cannot be set positionally)", typeName),
					})
				}
			}
		}

		stack = append(stack, n)
		return true
	})

	return vs, hasEmbedImport
}

func isFalseIdent(expr ast.Expr) bool {
	id, ok := unwrapParens(expr).(*ast.Ident)
	return ok && id.Name == "false"
}

func isEmbeddedStdSelector(expr ast.Expr) bool {
	sel, ok := unwrapParens(expr).(*ast.SelectorExpr)
	return ok && sel.Sel != nil && sel.Sel.Name == "embeddedStd"
}

func isOriginSelector(expr ast.Expr) bool {
	sel, ok := unwrapParens(expr).(*ast.SelectorExpr)
	return ok && sel.Sel != nil && sel.Sel.Name == "origin"
}

func isAllowedOriginIdent(expr ast.Expr) bool {
	id, ok := unwrapParens(expr).(*ast.Ident)
	if !ok {
		return false
	}
	return id.Name == "OriginUserRoot" || id.Name == "OriginExternalDep" || id.Name == "OriginEmbeddedStd"
}

func hasUnkeyedCompositeElt(elts []ast.Expr) bool {
	for _, elt := range elts {
		if _, ok := elt.(*ast.KeyValueExpr); !ok {
			return true
		}
	}
	return false
}

func isFileInputOrModuleType(expr ast.Expr) (string, bool) {
	for {
		switch t := expr.(type) {
		case *ast.ParenExpr:
			expr = t.X
		case *ast.StarExpr:
			expr = t.X
		case *ast.Ident:
			if t.Name == "FileInput" || t.Name == "Module" {
				return t.Name, true
			}
			return "", false
		default:
			return "", false
		}
	}
}

func isFileInputOrModuleLit(lit *ast.CompositeLit, stack []ast.Node) (string, bool) {
	t := enclosingCompositeLitType(lit, stack)
	if t == nil {
		return "", false
	}
	return isFileInputOrModuleType(t)
}

func enclosingCompositeLitType(lit *ast.CompositeLit, stack []ast.Node) ast.Expr {
	if lit.Type != nil {
		return lit.Type
	}
	depth := 0
	child := ast.Node(lit)
	for i := len(stack) - 1; i >= 0; i-- {
		switch p := stack[i].(type) {
		case *ast.KeyValueExpr:
			if p.Value != child {
				return nil
			}
			child = p
		case *ast.CompositeLit:
			depth++
			if p.Type != nil {
				t := p.Type
				for d := 0; d < depth; d++ {
					t = unwrapParens(t)
					switch ct := t.(type) {
					case *ast.ArrayType:
						t = ct.Elt
					case *ast.MapType:
						t = ct.Value
					default:
						return nil
					}
				}
				return t
			}
			child = p
		default:
			return nil
		}
	}
	return nil
}

// isInsideEmbeddedStdGuard reports whether the current AST node (whose ancestor
// chain is stack) lies inside the Body of an `if <x>.embeddedStd { ... }` stmt.
func isInsideEmbeddedStdGuard(stack []ast.Node) bool {
	for i := len(stack) - 1; i >= 0; i-- {
		ifStmt, ok := stack[i].(*ast.IfStmt)
		if !ok {
			continue
		}
		if !isEmbeddedStdSelector(ifStmt.Cond) {
			continue
		}
		if i+1 < len(stack) && stack[i+1] == ifStmt.Body {
			return true
		}
	}
	return false
}

type boundHostOpInfo struct {
	mod    string
	kind   stdembed.HostBindingKind
	owner  string
	target string
	opName string
	label  string
}

// CheckHostABIParity enforces SHR-GATE-HOST-001 across all 4 layers:
//  1. stdembed.LoadVerifyManifest() bijection with stdembed.Files().
//  2. sir.CheckFiles(nil, nil, sir.CheckOptions{}) binds EVERY HostOpID in
//     stdembed.AllHostABIOps() (exact 18-op bijection across prog.StdModules)
//     with 0 errors and IsBuiltin == false.
//  3. interp.SupportsHostOp, codegen.SupportsHostOp, and vir.SupportsHostOp
//     all return true for every op in stdembed.AllHostABIOps() and false for
//     HostOpNone.
func CheckHostABIParity() []Violation {
	var vs []Violation

	files, filesErr := stdembed.Files()
	if filesErr != nil {
		return []Violation{{
			Code:    "SHR-GATE-HOST-001",
			Check:   "host-abi-parity",
			File:    "internal/stdembed/embed.go",
			Message: fmt.Sprintf("stdembed.Files() failed: %v", filesErr),
		}}
	}

	manifest, manifestErr := stdembed.LoadVerifyManifest()
	if manifestErr != nil {
		vs = append(vs, Violation{
			Code:    "SHR-GATE-HOST-001",
			Check:   "host-abi-parity",
			File:    "internal/stdembed/std/verify_manifest.toml",
			Message: fmt.Sprintf("stdembed.LoadVerifyManifest() failed: %v", manifestErr),
		})
	} else if manifest == nil || len(manifest.Modules) != len(files) {
		got := 0
		if manifest != nil {
			got = len(manifest.Modules)
		}
		vs = append(vs, Violation{
			Code:    "SHR-GATE-HOST-001",
			Check:   "host-abi-parity",
			File:    "internal/stdembed/std/verify_manifest.toml",
			Message: fmt.Sprintf("manifest module count (%d) does not match embedded file count (%d)", got, len(files)),
		})
	}

	allOps := stdembed.AllHostABIOps()
	if len(allOps) != 18 {
		vs = append(vs, Violation{
			Code:    "SHR-GATE-HOST-001",
			Check:   "host-abi-parity",
			File:    "internal/stdembed/host_abi.go",
			Message: fmt.Sprintf("closed Host ABI v1 must define exactly 18 operations, got %d", len(allOps)),
		})
	}

	prog := sir.CheckFiles(nil, nil, sir.CheckOptions{})
	if prog == nil {
		vs = append(vs, Violation{
			Code:    "SHR-GATE-HOST-001",
			Check:   "host-abi-parity",
			File:    "internal/sir",
			Message: "sir.CheckFiles(nil, nil, CheckOptions{}) returned nil program",
		})
		return vs
	}

	if cst.HasErrors(prog.Diagnostics) {
		for _, d := range prog.Diagnostics {
			if d.Severity != cst.SeverityError {
				continue
			}
			vs = append(vs, Violation{
				Code:    "SHR-GATE-HOST-001",
				Check:   "host-abi-parity",
				File:    d.File,
				Line:    d.Span.Start.Line,
				Message: fmt.Sprintf("embedded std SIR check error [%s]: %s", d.Code, d.Message),
			})
		}
	}

	bound := make(map[stdembed.HostOpID]boundHostOpInfo, len(allOps))
	recordSig := func(sig *sir.FnSig, modPath string, kind stdembed.HostBindingKind, owner, target, label string) {
		if sig == nil {
			return
		}
		if sig.IsBuiltin {
			vs = append(vs, Violation{
				Code:    "SHR-GATE-HOST-001",
				Check:   "host-abi-parity",
				File:    "internal/sir",
				Message: fmt.Sprintf("embedded std declaration %s must have IsBuiltin == false", label),
			})
		}
		if sig.HostOp == stdembed.HostOpNone {
			return
		}
		if _, known := stdembed.LookupHostABIByID(sig.HostOp); !known {
			vs = append(vs, Violation{
				Code:    "SHR-GATE-HOST-001",
				Check:   "host-abi-parity",
				File:    "internal/sir",
				Message: fmt.Sprintf("embedded std declaration %s bound unknown HostOpID %s", label, sig.HostOp),
			})
			return
		}
		if prev, dup := bound[sig.HostOp]; dup {
			vs = append(vs, Violation{
				Code:    "SHR-GATE-HOST-001",
				Check:   "host-abi-parity",
				File:    "internal/sir",
				Message: fmt.Sprintf("duplicate HostOpID %s bound to both %s and %s", sig.HostOp, prev.label, label),
			})
			return
		}
		bound[sig.HostOp] = boundHostOpInfo{
			mod:    modPath,
			kind:   kind,
			owner:  owner,
			target: target,
			opName: sig.Name,
			label:  label,
		}
	}

	for _, mod := range prog.StdModules {
		if mod == nil {
			continue
		}
		for _, fnName := range mod.FnOrder {
			recordSig(mod.Fns[fnName], mod.Path, 0, "", "", mod.Path+"."+fnName)
		}
		for _, typeName := range mod.TypeOrder {
			td := mod.Types[typeName]
			if td == nil {
				continue
			}
			for _, op := range td.Ops {
				recordSig(op, mod.Path, stdembed.HostBindingEffectOp, typeName, "", mod.Path+"."+typeName+"."+op.Name)
			}
			for _, m := range td.Methods {
				recordSig(m, mod.Path, stdembed.HostBindingAssocFn, typeName, "", mod.Path+"."+typeName+"."+m.Name)
			}
		}
		for _, rec := range mod.Impls {
			if rec == nil {
				continue
			}
			owner := ""
			if rec.ForType != nil {
				owner = rec.ForType.Name
			}
			target := ""
			if rec.Target != nil {
				target = rec.Target.Name
			}
			for _, m := range rec.Methods {
				recordSig(m, mod.Path, stdembed.HostBindingImplMethod, owner, target, mod.Path+".impl("+target+" for "+owner+")."+m.Name)
			}
		}
	}

	for _, e := range allOps {
		got, ok := bound[e.ID]
		if !ok {
			vs = append(vs, Violation{
				Code:    "SHR-GATE-HOST-001",
				Check:   "host-abi-parity",
				File:    "internal/sir",
				Message: fmt.Sprintf("Host ABI op %s (%s.%s.%s) is not bound in prog.StdModules", e.ID, e.Module, e.Owner, e.OpName),
			})
		} else if got.mod != e.Module || got.kind != e.Kind || got.owner != e.Owner || got.target != e.Target || got.opName != e.OpName {
			vs = append(vs, Violation{
				Code:    "SHR-GATE-HOST-001",
				Check:   "host-abi-parity",
				File:    "internal/sir",
				Message: fmt.Sprintf("Host ABI op %s bound to mismatched declaration %s (want %s %s.%s.%s target=%q)", e.ID, got.label, e.Kind, e.Module, e.Owner, e.OpName, e.Target),
			})
		}

		if !interp.SupportsHostOp(e.ID) {
			vs = append(vs, Violation{
				Code:    "SHR-GATE-HOST-001",
				Check:   "host-abi-parity",
				File:    "internal/interp/host.go",
				Message: fmt.Sprintf("interp.SupportsHostOp(%s) returned false", e.ID),
			})
		}
		if !codegen.SupportsHostOp(e.ID) {
			vs = append(vs, Violation{
				Code:    "SHR-GATE-HOST-001",
				Check:   "host-abi-parity",
				File:    "internal/codegen/emit_program.go",
				Message: fmt.Sprintf("codegen.SupportsHostOp(%s) returned false", e.ID),
			})
		}
		if !vir.SupportsHostOp(e.ID) {
			vs = append(vs, Violation{
				Code:    "SHR-GATE-HOST-001",
				Check:   "host-abi-parity",
				File:    "internal/vir/lower.go",
				Message: fmt.Sprintf("vir.SupportsHostOp(%s) returned false", e.ID),
			})
		}
	}

	if interp.SupportsHostOp(stdembed.HostOpNone) {
		vs = append(vs, Violation{
			Code:    "SHR-GATE-HOST-001",
			Check:   "host-abi-parity",
			File:    "internal/interp/host.go",
			Message: "interp.SupportsHostOp(HostOpNone) must return false",
		})
	}
	if codegen.SupportsHostOp(stdembed.HostOpNone) {
		vs = append(vs, Violation{
			Code:    "SHR-GATE-HOST-001",
			Check:   "host-abi-parity",
			File:    "internal/codegen/emit_program.go",
			Message: "codegen.SupportsHostOp(HostOpNone) must return false",
		})
	}
	if vir.SupportsHostOp(stdembed.HostOpNone) {
		vs = append(vs, Violation{
			Code:    "SHR-GATE-HOST-001",
			Check:   "host-abi-parity",
			File:    "internal/vir/lower.go",
			Message: "vir.SupportsHostOp(HostOpNone) must return false",
		})
	}

	return vs
}
