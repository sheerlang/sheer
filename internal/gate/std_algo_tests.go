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
	"std.compress.inflate": {
		TestFile:             "internal/codegen/m3b_inflate_diff_test.go",
		ExpectedOracleImport: "compress/flate",
		OracleNote:           "Go compress/flate, compress/zlib, compress/gzip, hash/crc32, and hash/adler32 oracle cross-backend differential suite covering raw DEFLATE, zlib, multi-member gzip with FHCRC, Adler-32, IEEE CRC-32, bomb caps, and malformed stream rejections.",
	},
	"std.crypto.constant_time": {
		TestFile:             "internal/codegen/m3b_crypto_diff_test.go",
		ExpectedOracleImport: "crypto/subtle",
		OracleNote:           "Go crypto/subtle oracle cross-backend differential suite covering branchless constantTimeEq, constantTimeByteEq, and constantTimeSelect.",
	},
	"std.crypto.hkdf": {
		TestFile:             "internal/codegen/m3b_crypto_diff_test.go",
		ExpectedOracleImport: "crypto/hkdf",
		OracleNote:           "Go crypto/hkdf oracle and RFC 5869 Appendix A cross-backend differential suite covering extractSha256, expandSha256, deriveSha256, zero-length, max-length 8160, and error bounds.",
	},
	"std.crypto.hmac": {
		TestFile:             "internal/codegen/m3b_crypto_diff_test.go",
		ExpectedOracleImport: "crypto/hmac",
		OracleNote:           "Go crypto/hmac oracle and RFC 4231 cases 1-7 cross-backend differential suite covering sha256, sha256Hex, and verifySha256 across short, block-size, and over-block keys.",
	},
	"std.crypto.sha256": {
		TestFile:             "internal/codegen/m3b_crypto_diff_test.go",
		ExpectedOracleImport: "crypto/sha256",
		OracleNote:           "Go crypto/sha256 oracle and NIST FIPS 180-4 cross-backend differential suite covering hash, hashString, hashHex, 55/56/63/64/65/119/120/128-byte boundaries, and 1,000,000 'a' codegen test.",
	},
	"std.encoding.base64": {
		TestFile:             "internal/codegen/m3a_encodings_diff_test.go",
		ExpectedOracleImport: "encoding/base64",
		OracleNote:           "Go encoding/base64 Strict oracle cross-backend differential suite covering RFC 4648 Std/URL padded/raw codecs and canonical trailing-bit rejection.",
	},
	"std.encoding.csv": {
		TestFile:             "internal/codegen/m3b_csv_log_diff_test.go",
		ExpectedOracleImport: "encoding/csv",
		OracleNote:           "Go encoding/csv oracle cross-backend differential suite covering RFC 4180 CSV/TSV parsing, parseRecords, format, formatWith, single-empty-field round-trip, and malformed input rejections.",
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
	"std.log": {
		TestFile:             "internal/codegen/m3b_csv_log_diff_test.go",
		ExpectedOracleImport: "encoding/json",
		OracleNote:           "Go encoding/json oracle cross-backend differential suite covering log levels, parseLevel, shouldLog, field, deterministic logfmt formatText, and canonical exact-Int64 JSON line formatJson.",
	},
	"std.path": {
		TestFile:             "internal/codegen/m3a_collections_path_diff_test.go",
		ExpectedOracleImport: "path",
		OracleNote:           "Go path stdlib oracle cross-backend differential suite covering lexical Clean, Join, Dir, Base, Ext, stem, normalizeSlashes, splitSegments, and hasTraversal.",
	},
	"std.regex": {
		TestFile:             "internal/codegen/m3b_regex_diff_test.go",
		ExpectedOracleImport: "regexp",
		OracleNote:           "Go regexp oracle cross-backend differential suite covering linear-time Unicode-scalar Thompson NFA compile, isMatch, isFullMatch, find, findAll, replaceAll, split, empty-match parity, ReDoS resistance, deep epsilon chains, and strict syntax/limit rejections.",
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
	"crypto/hkdf":     true,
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

	modSheerCorpus, importedSyms, hasModImport := extractModuleSheerTestCorpus(goFile, modPath)
	if !hasModImport {
		vs = append(vs, Violation{
			Code:    "SHR-GATE-STD-ALGO-001",
			Check:   "std-algo-tests",
			File:    testRel,
			Message: fmt.Sprintf("paired test file for %q does not contain any Sheer test source importing %q", modPath, modPath),
		})
		return vs
	}

	exportedFns := collectExportedPubFnSpecs(parsedSheer)
	for _, fnSpec := range exportedFns {
		if fnSpec.isMethod {
			// Value method on type `fnSpec.ownerType` (or actor method): require
			// `ownerType` imported from `modPath` (if known) and `.method(` invoked.
			if fnSpec.ownerType != "" && len(importedSyms[fnSpec.ownerType]) == 0 {
				vs = append(vs, Violation{
					Code:    "SHR-GATE-STD-ALGO-001",
					Check:   "std-algo-tests",
					File:    testRel,
					Message: fmt.Sprintf("paired test file for %q does not import receiver type %q from %q for method %q", modPath, fnSpec.ownerType, modPath, fnSpec.name),
				})
				continue
			}
			if !containsSheerCall(modSheerCorpus, "."+fnSpec.name) && !containsSheerCall(modSheerCorpus, fnSpec.name) {
				vs = append(vs, Violation{
					Code:    "SHR-GATE-STD-ALGO-001",
					Check:   "std-algo-tests",
					File:    testRel,
					Message: fmt.Sprintf("paired test file for %q does not invoke exported method %q inside Sheer test sources importing %q", modPath, fnSpec.name, modPath),
				})
			}
			continue
		}
		if fnSpec.ownerType != "" {
			// Associated function `Type.fn`: require `Type` imported from `modPath`
			// and `<localType>.fn(` called outside import list.
			localTypes := importedSyms[fnSpec.ownerType]
			if len(localTypes) == 0 {
				vs = append(vs, Violation{
					Code:    "SHR-GATE-STD-ALGO-001",
					Check:   "std-algo-tests",
					File:    testRel,
					Message: fmt.Sprintf("paired test file for %q does not import type %q from %q for associated fn %q", modPath, fnSpec.ownerType, modPath, fnSpec.fullName),
				})
				continue
			}
			called := false
			for _, lt := range localTypes {
				if containsSheerCall(modSheerCorpus, lt+"."+fnSpec.name) {
					called = true
					break
				}
			}
			if !called {
				vs = append(vs, Violation{
					Code:    "SHR-GATE-STD-ALGO-001",
					Check:   "std-algo-tests",
					File:    testRel,
					Message: fmt.Sprintf("paired test file for %q does not invoke associated pub fn %q inside Sheer test sources importing %q", modPath, fnSpec.fullName, modPath),
				})
			}
			continue
		}
		// Top-level pub fn: MUST appear in an `import <modPath>.{ ... }` list and
		// its local alias (or original name) MUST be called as `localName(` outside imports.
		localNames := importedSyms[fnSpec.name]
		if len(localNames) == 0 {
			vs = append(vs, Violation{
				Code:    "SHR-GATE-STD-ALGO-001",
				Check:   "std-algo-tests",
				File:    testRel,
				Message: fmt.Sprintf("paired test file for %q does not import exported pub fn %q from %q", modPath, fnSpec.name, modPath),
			})
			continue
		}
		called := false
		for _, ln := range localNames {
			if containsSheerCall(modSheerCorpus, ln) {
				called = true
				break
			}
		}
		if !called {
			vs = append(vs, Violation{
				Code:    "SHR-GATE-STD-ALGO-001",
				Check:   "std-algo-tests",
				File:    testRel,
				Message: fmt.Sprintf("paired test file for %q imports %q from %q but does not invoke it in Sheer test sources", modPath, fnSpec.name, modPath),
			})
		}
	}

	return vs
}

type exportedPubFnSpec struct {
	fullName  string
	name      string
	ownerType string
	isMethod  bool
}

// extractModuleSheerTestCorpus inspects each top-level Go declaration in `goFile`,
// parses `import <modPath>.{ ... }` symbol lists (supporting multi-line lists and
// `Orig as Local` aliases), and concatenates non-import body text from declarations
// that import `modPath`.
func extractModuleSheerTestCorpus(goFile *ast.File, modPath string) (string, map[string][]string, bool) {
	var corpus strings.Builder
	imported := make(map[string][]string)
	foundImport := false
	addSym := func(orig, local string) {
		if orig == "" || local == "" {
			return
		}
		if !slices.Contains(imported[orig], local) {
			imported[orig] = append(imported[orig], local)
		}
	}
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
			if parseSheerModuleImports(s, modPath, addSym) {
				declImportsMod = true
			}
			return true
		})
		if declImportsMod {
			foundImport = true
			for _, s := range lits {
				corpus.WriteString(stripSheerImportBlocks(s))
				corpus.WriteByte('\n')
			}
		}
	}
	return corpus.String(), imported, foundImport
}

// parseSheerModuleImports finds every `import <modPath>.{ ... }` occurrence in `s`
// and calls `add(origName, localName)` for each imported symbol (supporting `as`).
func parseSheerModuleImports(s, modPath string, add func(orig, local string)) bool {
	prefix := "import " + modPath + "."
	matched := false
	offset := 0
	for {
		idx := strings.Index(s[offset:], prefix)
		if idx < 0 {
			return matched
		}
		pos := offset + idx
		leftOK := pos == 0 || !isSheerIdentChar(s[pos-1])
		j := pos + len(prefix)
		for j < len(s) && (s[j] == ' ' || s[j] == '\t' || s[j] == '\r' || s[j] == '\n') {
			j++
		}
		if leftOK && j < len(s) && s[j] == '{' {
			closeIdx := strings.IndexByte(s[j+1:], '}')
			if closeIdx >= 0 {
				matched = true
				inside := s[j+1 : j+1+closeIdx]
				for _, part := range strings.Split(inside, ",") {
					// Strip // comments if present on a line.
					var cleanLines []string
					for _, ln := range strings.Split(part, "\n") {
						if ci := strings.Index(ln, "//"); ci >= 0 {
							ln = ln[:ci]
						}
						cleanLines = append(cleanLines, ln)
					}
					toks := strings.Fields(strings.Join(cleanLines, " "))
					if len(toks) == 1 {
						add(toks[0], toks[0])
					} else if len(toks) == 3 && toks[1] == "as" {
						add(toks[0], toks[2])
					}
				}
				offset = j + 1 + closeIdx + 1
				continue
			}
		}
		offset = pos + 1
	}
}

// stripSheerImportBlocks removes `import ...{...}` lines/blocks so symbols inside
// import lists cannot satisfy call checks.
func stripSheerImportBlocks(s string) string {
	var out strings.Builder
	i := 0
	for i < len(s) {
		idx := strings.Index(s[i:], "import ")
		if idx < 0 {
			out.WriteString(s[i:])
			break
		}
		pos := i + idx
		leftOK := pos == 0 || !isSheerIdentChar(s[pos-1])
		if !leftOK {
			out.WriteString(s[i : pos+7])
			i = pos + 7
			continue
		}
		out.WriteString(s[i:pos])
		// Skip through matching `}` if braced import, else end of line.
		brace := strings.IndexByte(s[pos:], '{')
		nl := strings.IndexByte(s[pos:], '\n')
		if brace >= 0 && (nl < 0 || brace < nl) {
			if closeBrace := strings.IndexByte(s[pos+brace:], '}'); closeBrace >= 0 {
				i = pos + brace + closeBrace + 1
				continue
			}
		}
		if nl >= 0 {
			i = pos + nl + 1
		} else {
			break
		}
	}
	return out.String()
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

func collectExportedPubFnSpecs(file *cst.File) []exportedPubFnSpec {
	if file == nil {
		return nil
	}
	seen := make(map[string]bool)
	var specs []exportedPubFnSpec
	add := func(sp exportedPubFnSpec) {
		if sp.fullName == "" || seen[sp.fullName] {
			return
		}
		seen[sp.fullName] = true
		specs = append(specs, sp)
	}
	for _, decl := range file.Decls {
		switch d := decl.(type) {
		case *cst.FnDecl:
			if !d.Pub || d.Name == "" {
				continue
			}
			if d.ReceiverType != "" {
				add(exportedPubFnSpec{
					fullName:  d.ReceiverType + "." + d.Name,
					name:      d.Name,
					ownerType: d.ReceiverType,
					isMethod:  false,
				})
			} else if len(d.Params) > 0 && d.Params[0] != nil && d.Params[0].Name == "self" {
				owner := ""
				if nt, ok := d.Params[0].Type.(*cst.NamedType); ok && nt != nil && len(nt.Path) > 0 {
					owner = nt.Path[len(nt.Path)-1]
				}
				add(exportedPubFnSpec{
					fullName:  d.Name,
					name:      d.Name,
					ownerType: owner,
					isMethod:  true,
				})
			} else {
				add(exportedPubFnSpec{
					fullName: d.Name,
					name:     d.Name,
				})
			}
		case *cst.ActorDecl:
			if !d.Pub {
				continue
			}
			for _, m := range d.Methods {
				if m != nil && m.Pub && m.Name != "" {
					add(exportedPubFnSpec{
						fullName:  m.Name,
						name:      m.Name,
						ownerType: d.Name,
						isMethod:  true,
					})
				}
			}
		}
	}
	slices.SortFunc(specs, func(a, b exportedPubFnSpec) int {
		return strings.Compare(a.fullName, b.fullName)
	})
	return specs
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
