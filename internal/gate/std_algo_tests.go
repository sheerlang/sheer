package gate

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"maps"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/stdembed"
)

// StdAlgoTestSpec pairs an `l2_algo_checked` std.* module with its mandatory
// external-oracle cross-backend differential test file (Opus B6).
type StdAlgoTestSpec struct {
	TestFile             string   // repo-relative path, e.g. "internal/codegen/m3a_text_conv_diff_test.go"
	OracleNote           string   // human description of oracle
	ExpectedOracleImport string   // optional per-module Go stdlib oracle import required even in shared test files
	RFCMarkers           []string // optional explicit RFC/spec markers checked if no Go stdlib oracle pkg is imported
}

// StdAlgoTestRegistry maps every l2_algo_checked std.* module to its
// mandatory external-oracle cross-backend differential test file.
var StdAlgoTestRegistry = map[string]StdAlgoTestSpec{
	"std.cli": {
		TestFile:   "internal/codegen/m3a_cli_diff_test.go",
		OracleNote: "POSIX Utility Syntax and GNU getopt cross-backend differential suite covering spec validation, long/short/clustered options, -- terminator, stdin '-', defaults, repeatability, deterministic help rendering, and query helpers.",
		RFCMarkers: []string{"POSIX Utility Syntax", "GNU getopt"},
	},
	"std.collections": {
		TestFile:             "internal/codegen/m3a_collections_path_diff_test.go",
		ExpectedOracleImport: "slices",
		OracleNote:           "Go slices stdlib oracle cross-backend differential suite covering Deque, stable merge sort, binary search, dedup, and list combinators.",
	},
	"std.encoding.base64": {
		TestFile:             "internal/codegen/m3a_encodings_diff_test.go",
		ExpectedOracleImport: "encoding/base64",
		OracleNote:           "Go encoding/base64 Strict oracle cross-backend differential suite covering RFC 4648 Std/URL padded/raw codecs and canonical trailing-bit rejection.",
	},
	"std.encoding.hex": {
		TestFile:             "internal/codegen/m3a_encodings_diff_test.go",
		ExpectedOracleImport: "encoding/hex",
		OracleNote:           "Go encoding/hex oracle cross-backend differential suite covering RFC 4648 base16 lowercase/uppercase encode and strict decode.",
	},
	"std.encoding.json": {
		TestFile:             "internal/codegen/m3a_json_diff_test.go",
		ExpectedOracleImport: "encoding/json",
		OracleNote:           "Go encoding/json oracle plus RFC 8259 / JSONTestSuite cross-backend differential suite covering strict JSON parsing, canonical stringify/stringifyPretty, and typed accessors.",
	},
	"std.encoding.toml": {
		TestFile:   "internal/codegen/m3a_toml_diff_test.go",
		OracleNote: "Strict TOML v1.0 subset and sheer.toml / verify_manifest.toml cross-backend differential suite covering structural table-path disambiguation, canonical stringify, and typed accessors.",
		RFCMarkers: []string{"TOML v1.0", "sheer.toml"},
	},
	"std.encoding.utf8": {
		TestFile:             "internal/codegen/m3a_encodings_diff_test.go",
		ExpectedOracleImport: "unicode/utf8",
		OracleNote:           "Go unicode/utf8 oracle cross-backend differential suite covering strict RFC 3629 UTF-8 scalar codecs and maximal-subpart lossy decoding.",
	},
	"std.path": {
		TestFile:             "internal/codegen/m3a_collections_path_diff_test.go",
		ExpectedOracleImport: "path",
		OracleNote:           "Go path stdlib oracle cross-backend differential suite covering lexical Clean, Join, Dir, Base, Ext, stem, normalizeSlashes, splitSegments, and hasTraversal.",
	},
	"std.text": {
		TestFile:             "internal/codegen/m3a_text_conv_diff_test.go",
		ExpectedOracleImport: "strings",
		OracleNote:           "Go strings stdlib oracle cross-backend differential suite covering all exported std.text functions.",
	},
	"std.text.conv": {
		TestFile:             "internal/codegen/m3a_text_conv_diff_test.go",
		ExpectedOracleImport: "strconv",
		OracleNote:           "Go strconv stdlib oracle cross-backend differential suite covering Bool/Int32/Int64/Float64 formatting and parsing.",
	},
}

var approvedStdAlgoOracleImports = map[string]bool{
	"strconv":         true,
	"strings":         true,
	"encoding/json":   true,
	"encoding/base64": true,
	"encoding/hex":    true,
	"encoding/csv":    true,
	"unicode/utf8":    true,
	"path":            true,
	"slices":          true,
	"sort":            true,
	"crypto/sha256":   true,
	"crypto/hmac":     true,
	"crypto/subtle":   true,
	"regexp":          true,
	"compress/flate":  true,
	"compress/zlib":   true,
	"compress/gzip":   true,
	"hash/crc32":      true,
	"hash/adler32":    true,
}

// CheckStdAlgoTests enforces SHR-GATE-STD-ALGO-001 (Opus B6):
//  1. Every `l2_algo_checked` module in `verify_manifest.toml` must be registered
//     in StdAlgoTestRegistry and paired with an existing non-empty Go test file.
//  2. The paired test file must declare at least one `func Test...(*testing.T)`.
//  3. The paired test file's AST must import at least one approved independent
//     Go oracle package OR contain every non-empty marker in spec.RFCMarkers.
//  4. Every exported `pub fn` (including associated functions and value methods)
//     in the module's embedded `.sheer.src` must appear in the paired test file.
//  5. Reverse hygiene: every entry in StdAlgoTestRegistry must correspond to an
//     active `l2_algo_checked` module in `verify_manifest.toml`.
func CheckStdAlgoTests(repoRoot string) []Violation {
	manifest, err := stdembed.LoadVerifyManifest()
	if err != nil {
		return []Violation{{
			Code:    "SHR-GATE-STD-ALGO-001",
			Check:   "std-algo-tests",
			File:    "internal/stdembed/std/verify_manifest.toml",
			Message: fmt.Sprintf("failed to load std verification manifest: %v", err),
		}}
	}
	return checkStdAlgoTestsWithManifest(repoRoot, manifest, StdAlgoTestRegistry, func(modPath string) (string, bool) {
		ef, ok := stdembed.FileByModule(modPath)
		if !ok {
			return "", false
		}
		return ef.Source, true
	})
}

func checkStdAlgoTestsWithManifest(
	repoRoot string,
	manifest *stdembed.VerifyManifest,
	registry map[string]StdAlgoTestSpec,
	srcLookup func(modPath string) (string, bool),
) []Violation {
	if manifest == nil {
		return []Violation{{
			Code:    "SHR-GATE-STD-ALGO-001",
			Check:   "std-algo-tests",
			File:    "internal/stdembed/std/verify_manifest.toml",
			Message: "std verification manifest is nil",
		}}
	}

	var vs []Violation
	algoMods := make(map[string]bool)

	for _, m := range manifest.Modules {
		if m.VerifyLevel != stdembed.VerifyLevelL2AlgoChecked {
			continue
		}
		algoMods[m.Module] = true

		spec, ok := registry[m.Module]
		if !ok {
			vs = append(vs, Violation{
				Code:    "SHR-GATE-STD-ALGO-001",
				Check:   "std-algo-tests",
				File:    "internal/gate/std_algo_tests.go",
				Message: fmt.Sprintf("l2_algo_checked module %q is missing a StdAlgoTestRegistry entry", m.Module),
			})
			continue
		}

		sheerSrc, hasSrc := srcLookup(m.Module)
		if !hasSrc {
			vs = append(vs, Violation{
				Code:    "SHR-GATE-STD-ALGO-001",
				Check:   "std-algo-tests",
				File:    "internal/stdembed/std/verify_manifest.toml",
				Message: fmt.Sprintf("embedded source for l2_algo_checked module %q could not be loaded", m.Module),
			})
			continue
		}

		vs = append(vs, checkStdAlgoModule(repoRoot, m.Module, sheerSrc, spec)...)
	}

	// Reverse hygiene: reject stale registry entries not marked l2_algo_checked in manifest.
	for _, modPath := range slices.Sorted(maps.Keys(registry)) {
		if !algoMods[modPath] {
			vs = append(vs, Violation{
				Code:    "SHR-GATE-STD-ALGO-001",
				Check:   "std-algo-tests",
				File:    "internal/gate/std_algo_tests.go",
				Message: fmt.Sprintf("StdAlgoTestRegistry entry %q does not match an l2_algo_checked module in verify_manifest.toml", modPath),
			})
		}
	}

	return vs
}

func checkStdAlgoModule(repoRoot, modPath, sheerSrc string, spec StdAlgoTestSpec) []Violation {
	var vs []Violation

	testRel := filepath.ToSlash(strings.TrimSpace(spec.TestFile))
	if testRel == "" {
		return []Violation{{
			Code:    "SHR-GATE-STD-ALGO-001",
			Check:   "std-algo-tests",
			File:    "internal/gate/std_algo_tests.go",
			Message: fmt.Sprintf("l2_algo_checked module %q has empty TestFile in StdAlgoTestRegistry", modPath),
		}}
	}

	fullPath := filepath.Join(repoRoot, filepath.FromSlash(testRel))
	rawTest, err := os.ReadFile(fullPath)
	if err != nil {
		return []Violation{{
			Code:    "SHR-GATE-STD-ALGO-001",
			Check:   "std-algo-tests",
			File:    testRel,
			Message: fmt.Sprintf("unable to read paired differential test file for %q: %v", modPath, err),
		}}
	}
	testText := string(rawTest)
	if strings.TrimSpace(testText) == "" {
		return []Violation{{
			Code:    "SHR-GATE-STD-ALGO-001",
			Check:   "std-algo-tests",
			File:    testRel,
			Message: fmt.Sprintf("paired differential test file for %q is empty", modPath),
		}}
	}

	fset := token.NewFileSet()
	goFile, parseErr := parser.ParseFile(fset, testRel, rawTest, parser.ParseComments|parser.SkipObjectResolution)
	if parseErr != nil {
		return []Violation{{
			Code:    "SHR-GATE-STD-ALGO-001",
			Check:   "std-algo-tests",
			File:    testRel,
			Message: fmt.Sprintf("failed to parse paired Go test file for %q: %v", modPath, parseErr),
		}}
	}

	// Collect testing import aliases and approved Go oracle imports.
	testingAliases := make(map[string]bool)
	importedPkgs := make(map[string]bool)
	hasOracleImport := false
	for _, imp := range goFile.Imports {
		importPath, unqErr := strconv.Unquote(imp.Path.Value)
		if unqErr != nil {
			continue
		}
		importedPkgs[importPath] = true
		if importPath == "testing" {
			if imp.Name == nil {
				testingAliases["testing"] = true
			} else if imp.Name.Name != "_" && imp.Name.Name != "." {
				testingAliases[imp.Name.Name] = true
			}
		}
		if approvedStdAlgoOracleImports[importPath] {
			hasOracleImport = true
		}
	}

	// Check (a): file contains at least one `func Test...(*testing.T)` declaration.
	hasTestFunc := false
	for _, decl := range goFile.Decls {
		fn, ok := decl.(*ast.FuncDecl)
		if !ok || fn.Recv != nil || fn.Name == nil || fn.Type == nil {
			continue
		}
		if !strings.HasPrefix(fn.Name.Name, "Test") {
			continue
		}
		if isTestingTFunc(fn.Type, testingAliases) {
			hasTestFunc = true
			break
		}
	}
	if !hasTestFunc {
		vs = append(vs, Violation{
			Code:    "SHR-GATE-STD-ALGO-001",
			Check:   "std-algo-tests",
			File:    testRel,
			Message: fmt.Sprintf("paired test file for %q must declare at least one `func Test...(*testing.T)`", modPath),
		})
	}

	// Check (b): per-module expected oracle import (if specified), or approved
	// independent Go oracle import / explicit RFC markers.
	if spec.ExpectedOracleImport != "" {
		if !approvedStdAlgoOracleImports[spec.ExpectedOracleImport] || !importedPkgs[spec.ExpectedOracleImport] {
			vs = append(vs, Violation{
				Code:    "SHR-GATE-STD-ALGO-001",
				Check:   "std-algo-tests",
				File:    testRel,
				Message: fmt.Sprintf("paired test file for %q must import required oracle package %q", modPath, spec.ExpectedOracleImport),
			})
		}
	} else if !hasOracleImport {
		if len(spec.RFCMarkers) == 0 {
			vs = append(vs, Violation{
				Code:    "SHR-GATE-STD-ALGO-001",
				Check:   "std-algo-tests",
				File:    testRel,
				Message: fmt.Sprintf("paired test file for %q must import an approved Go oracle package or declare non-empty RFCMarkers", modPath),
			})
		} else {
			for _, marker := range spec.RFCMarkers {
				if strings.TrimSpace(marker) == "" {
					vs = append(vs, Violation{
						Code:    "SHR-GATE-STD-ALGO-001",
						Check:   "std-algo-tests",
						File:    testRel,
						Message: fmt.Sprintf("paired test spec for %q contains an empty RFCMarkers entry", modPath),
					})
					continue
				}
				if !strings.Contains(testText, marker) {
					vs = append(vs, Violation{
						Code:    "SHR-GATE-STD-ALGO-001",
						Check:   "std-algo-tests",
						File:    testRel,
						Message: fmt.Sprintf("paired test file for %q is missing required RFC/spec marker %q", modPath, marker),
					})
				}
			}
		}
	}

	// Check (c): parse embedded `.sheer.src` via cst.Parse and verify that Sheer
	// test source strings in declarations that actually `import <modPath>` call
	// EVERY exported `pub fn` (preventing Go keywords, comments, or sibling-module
	// tests in shared files from satisfying coverage).
	parsedSheer, diags := cst.Parse(modPath+".sheer", sheerSrc)
	if parsedSheer == nil || cst.HasErrors(diags) {
		vs = append(vs, Violation{
			Code:    "SHR-GATE-STD-ALGO-001",
			Check:   "std-algo-tests",
			File:    testRel,
			Message: fmt.Sprintf("failed to parse embedded Sheer source for %q: %v", modPath, diags),
		})
		return vs
	}

	modSheerCorpus, hasModImport := extractModuleSheerTestCorpus(goFile, modPath)
	if !hasModImport {
		vs = append(vs, Violation{
			Code:    "SHR-GATE-STD-ALGO-001",
			Check:   "std-algo-tests",
			File:    testRel,
			Message: fmt.Sprintf("paired test file for %q does not contain any Sheer test source importing %q", modPath, modPath),
		})
		return vs
	}

	exportedFns := collectExportedPubFnNames(parsedSheer)
	for _, fnName := range exportedFns {
		if !containsSheerCall(modSheerCorpus, fnName) {
			vs = append(vs, Violation{
				Code:    "SHR-GATE-STD-ALGO-001",
				Check:   "std-algo-tests",
				File:    testRel,
				Message: fmt.Sprintf("paired test file for %q does not invoke exported pub fn %q inside Sheer test sources importing %q", modPath, fnName, modPath),
			})
		}
	}

	return vs
}

// extractModuleSheerTestCorpus inspects each top-level Go declaration in `goFile`,
// collects its string literals, and concatenates the string literals of every
// declaration that contains a Sheer import of `modPath` (`import <modPath>.` or
// `import <modPath>\n`). This isolates per-module coverage even in shared test files
// and prevents Go comments or Go identifiers from satisfying Sheer pub fn checks.
func extractModuleSheerTestCorpus(goFile *ast.File, modPath string) (string, bool) {
	var corpus strings.Builder
	foundImport := false
	for _, decl := range goFile.Decls {
		if gd, ok := decl.(*ast.GenDecl); ok && gd.Tok == token.IMPORT {
			continue
		}
		var lits []string
		declImportsMod := false
		ast.Inspect(decl, func(n ast.Node) bool {
			bl, ok := n.(*ast.BasicLit)
			if !ok || bl.Kind != token.STRING {
				return true
			}
			s, err := strconv.Unquote(bl.Value)
			if err != nil {
				return true
			}
			lits = append(lits, s)
			if sheerStringImportsModule(s, modPath) {
				declImportsMod = true
			}
			return true
		})
		if declImportsMod {
			foundImport = true
			for _, s := range lits {
				corpus.WriteString(s)
				corpus.WriteByte('\n')
			}
		}
	}
	return corpus.String(), foundImport
}

func sheerStringImportsModule(s, modPath string) bool {
	needle := "import " + modPath
	offset := 0
	for {
		idx := strings.Index(s[offset:], needle)
		if idx < 0 {
			return false
		}
		pos := offset + idx
		end := pos + len(needle)
		leftOK := pos == 0 || !isSheerIdentChar(s[pos-1])
		rightOK := end == len(s) || s[end] == '.' || s[end] == ' ' || s[end] == '\t' || s[end] == '\n' || s[end] == '\r' || s[end] == '{'
		if leftOK && rightOK {
			return true
		}
		offset = pos + 1
	}
}

func containsSheerCall(haystack, needle string) bool {
	if needle == "" {
		return false
	}
	offset := 0
	for {
		idx := strings.Index(haystack[offset:], needle)
		if idx < 0 {
			return false
		}
		pos := offset + idx
		end := pos + len(needle)
		leftOK := pos == 0 || !isSheerIdentChar(haystack[pos-1])
		if leftOK {
			j := end
			for j < len(haystack) && (haystack[j] == ' ' || haystack[j] == '\t') {
				j++
			}
			if j < len(haystack) && (haystack[j] == '(' || haystack[j] == '<') {
				return true
			}
		}
		offset = pos + 1
	}
}

func isTestingTFunc(ft *ast.FuncType, testingAliases map[string]bool) bool {
	if ft == nil || ft.Params == nil {
		return false
	}
	if ft.Results != nil && len(ft.Results.List) > 0 {
		return false
	}
	if len(ft.Params.List) != 1 {
		return false
	}
	field := ft.Params.List[0]
	if len(field.Names) > 1 {
		return false
	}
	star, ok := unwrapParens(field.Type).(*ast.StarExpr)
	if !ok {
		return false
	}
	sel, ok := unwrapParens(star.X).(*ast.SelectorExpr)
	if !ok || sel.Sel == nil || sel.Sel.Name != "T" {
		return false
	}
	pkgIdent, ok := unwrapParens(sel.X).(*ast.Ident)
	if !ok {
		return false
	}
	return testingAliases[pkgIdent.Name]
}

func collectExportedPubFnNames(file *cst.File) []string {
	if file == nil {
		return nil
	}
	seen := make(map[string]bool)
	var names []string
	add := func(name string) {
		if name == "" || seen[name] {
			return
		}
		seen[name] = true
		names = append(names, name)
	}
	for _, decl := range file.Decls {
		switch d := decl.(type) {
		case *cst.FnDecl:
			if !d.Pub || d.Name == "" {
				continue
			}
			if d.ReceiverType != "" {
				add(d.ReceiverType + "." + d.Name)
			} else {
				add(d.Name)
			}
		case *cst.ActorDecl:
			if !d.Pub {
				continue
			}
			for _, m := range d.Methods {
				if m != nil && m.Pub && m.Name != "" {
					add(m.Name)
				}
			}
		}
	}
	slices.Sort(names)
	return names
}

func containsSheerIdent(haystack, needle string) bool {
	if needle == "" {
		return false
	}
	offset := 0
	for {
		idx := strings.Index(haystack[offset:], needle)
		if idx < 0 {
			return false
		}
		pos := offset + idx
		end := pos + len(needle)
		leftOK := pos == 0 || !isSheerIdentChar(haystack[pos-1])
		rightOK := end == len(haystack) || !isSheerIdentChar(haystack[end])
		if leftOK && rightOK {
			return true
		}
		offset = pos + 1
	}
}

func isSheerIdentChar(c byte) bool {
	return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c == '_'
}
