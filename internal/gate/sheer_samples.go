package gate

import (
	"context"
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"sort"
	"strings"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/interp"
	"github.com/sheerlang/sheer/internal/pkg"
)

var defaultRetiredForbidden = []string{
	"move", "panics", "reads", "writes", "record", "newtype", "inout",
	"cap", "capability", "Host", "iff", "static", "component", "unsafe",
	"gc", "alloc", "Unique", "Frozen", "SecondClass", "@approved",
}

// CheckSheerSamples validates every .sheer file under examples/.
func CheckSheerSamples(root string) []Violation {
	retired := defaultRetiredForbidden
	if spec, err := LoadKeywordSpec(root); err == nil && len(spec.RetiredForbidden) > 0 {
		retired = spec.RetiredForbidden
	}

	examplesDir := filepath.Join(root, "examples")
	var files []string
	err := filepath.WalkDir(examplesDir, func(path string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if d.IsDir() {
			return nil
		}
		if strings.HasSuffix(d.Name(), ".sheer") {
			files = append(files, path)
		}
		return nil
	})
	if err != nil {
		return []Violation{{
			Code:    "SHR-GATE-SHR-000",
			Check:   "sheer-samples",
			File:    "examples",
			Message: fmt.Sprintf("unable to scan examples/: %v", err),
		}}
	}
	if len(files) == 0 {
		return []Violation{{
			Code:    "SHR-GATE-SHR-000",
			Check:   "sheer-samples",
			File:    "examples",
			Message: "no .sheer sample files found under examples/",
		}}
	}

	extDir := filepath.Join(root, "packages", "ext")
	if st, statErr := os.Stat(extDir); statErr == nil && st.IsDir() {
		extWalkErr := filepath.WalkDir(extDir, func(path string, d fs.DirEntry, err error) error {
			if err != nil {
				return err
			}
			if d.IsDir() {
				return nil
			}
			if strings.HasSuffix(d.Name(), ".sheer") {
				files = append(files, path)
			}
			return nil
		})
		if extWalkErr != nil {
			return []Violation{{
				Code:    "SHR-GATE-SHR-000",
				Check:   "sheer-samples",
				File:    "packages/ext",
				Message: fmt.Sprintf("unable to scan packages/ext/: %v", extWalkErr),
			}}
		}
	}

	stdDir := filepath.Join(root, "internal", "stdembed", "std")
	if st, statErr := os.Stat(stdDir); statErr == nil && st.IsDir() {
		stdCount := 0
		stdWalkErr := filepath.WalkDir(stdDir, func(path string, d fs.DirEntry, err error) error {
			if err != nil {
				return err
			}
			if d.IsDir() {
				return nil
			}
			if strings.HasSuffix(d.Name(), ".sheer.src") {
				files = append(files, path)
				stdCount++
			}
			return nil
		})
		if stdWalkErr != nil {
			return []Violation{{
				Code:    "SHR-GATE-SHR-000",
				Check:   "sheer-samples",
				File:    "internal/stdembed/std",
				Message: fmt.Sprintf("unable to scan internal/stdembed/std/: %v", stdWalkErr),
			}}
		}
		if stdCount == 0 {
			return []Violation{{
				Code:    "SHR-GATE-SHR-000",
				Check:   "sheer-samples",
				File:    "internal/stdembed/std",
				Message: "no .sheer.src files found under internal/stdembed/std/",
			}}
		}
	}

	sort.Strings(files)

	var vs []Violation
	for _, path := range files {
		rel, err := filepath.Rel(root, path)
		if err != nil {
			rel = path
		}
		rel = filepath.ToSlash(rel)
		data, err := os.ReadFile(path)
		if err != nil {
			vs = append(vs, Violation{
				Code:    "SHR-GATE-SHR-000",
				Check:   "sheer-samples",
				File:    rel,
				Message: fmt.Sprintf("unable to read file: %v", err),
			})
			continue
		}
		content := string(data)
		vs = append(vs, CheckSheerContent(rel, content, retired)...)
		vs = append(vs, CheckSheerSampleCST(rel, content)...)
	}

	manifestPath := filepath.Join(root, "sheer.toml")
	if st, statErr := os.Stat(manifestPath); statErr == nil && !st.IsDir() {
		prog, _, checkErr := pkg.CheckDir(root, pkg.LoadOptions{})
		if checkErr != nil {
			vs = append(vs, Violation{
				Code:    "SHR-GATE-SHR-007",
				Check:   "sheer-samples",
				File:    "sheer.toml",
				Message: fmt.Sprintf("Phase 2 SIR check failed: %v", checkErr),
			})
		} else if prog != nil {
			for _, d := range prog.Diagnostics {
				if d.Severity != cst.SeverityError {
					continue
				}
				vs = append(vs, Violation{
					Code:    "SHR-GATE-SHR-007",
					Check:   "sheer-samples",
					File:    d.File,
					Line:    d.Span.Start.Line,
					Message: fmt.Sprintf("[%s] %s", d.Code, d.Message),
				})
			}
			if !cst.HasErrors(prog.Diagnostics) {
				rt, rtErr := interp.New(prog, interp.Options{StepLimit: 1_000_000})
				if rtErr != nil {
					vs = append(vs, Violation{
						Code:    "SHR-GATE-SHR-008",
						Check:   "sheer-samples",
						File:    "sheer.toml",
						Message: fmt.Sprintf("Phase 3 interpreter initialization failed: %v", rtErr),
					})
				} else {
					summary := rt.RunTests(context.Background(), "")
					for _, res := range summary.Results {
						if res.Passed {
							continue
						}
						line := 0
						if res.Trap != nil {
							line = res.Trap.Span.Start.Line
						}
						vs = append(vs, Violation{
							Code:    "SHR-GATE-SHR-008",
							Check:   "sheer-samples",
							File:    res.File,
							Line:    line,
							Message: fmt.Sprintf("@test %s.%s failed: %v", res.Module, res.Name, res.Trap),
						})
					}
				}
			}
		}
	}

	return vs
}

// CheckSheerSampleCST runs Phase 1 CST parsing, linting, and formatter idempotence
// verification on a single .sheer source file.
func CheckSheerSampleCST(relPath, content string) []Violation {
	var vs []Violation
	file, diags := cst.LintSource(relPath, content)
	parseOK := file != nil
	if cst.HasErrors(diags) {
		for _, d := range diags {
			if d.Severity != cst.SeverityError {
				continue
			}
			vs = append(vs, Violation{
				Code:    "SHR-GATE-SHR-005",
				Check:   "sheer-samples",
				File:    relPath,
				Line:    d.Span.Start.Line,
				Message: fmt.Sprintf("[%s] %s", d.Code, d.Message),
			})
		}
		if parseOK {
			_, parseDiags := cst.Parse(relPath, content)
			parseOK = !cst.HasErrors(parseDiags)
		}
	}

	if parseOK {
		out1 := cst.Format(file)
		file2, diags2 := cst.Parse(relPath, out1)
		if cst.HasErrors(diags2) {
			for _, d := range diags2 {
				if d.Severity != cst.SeverityError {
					continue
				}
				vs = append(vs, Violation{
					Code:    "SHR-GATE-SHR-006",
					Check:   "sheer-samples",
					File:    relPath,
					Line:    d.Span.Start.Line,
					Message: fmt.Sprintf("formatted output failed re-parse: [%s] %s", d.Code, d.Message),
				})
			}
			return vs
		}
		out2 := cst.Format(file2)
		if out1 != out2 {
			vs = append(vs, Violation{
				Code:    "SHR-GATE-SHR-006",
				Check:   "sheer-samples",
				File:    relPath,
				Message: "cst.Format is not idempotent across re-parse",
			})
		}
		normalized := strings.ReplaceAll(strings.ReplaceAll(content, "\r\n", "\n"), "\r", "\n")
		if out1 != normalized {
			vs = append(vs, Violation{
				Code:    "SHR-GATE-SHR-006",
				Check:   "sheer-samples",
				File:    relPath,
				Message: "sample is not canonically formatted; run `sheer fmt -w`",
			})
		}
	}

	return vs
}

// CheckSheerContent checks a single .sheer file's source text against lexical and header rules.
func CheckSheerContent(relPath, content string, retired []string) []Violation {
	src := strings.ReplaceAll(content, "\r\n", "\n")

	retiredIdents := make(map[string]bool, len(retired))
	retiredAttrs := make(map[string]bool, len(retired))
	for _, r := range retired {
		if strings.HasPrefix(r, "@") {
			retiredAttrs[r] = true
		} else {
			retiredIdents[r] = true
		}
	}

	var vs []Violation
	n := len(src)
	line := 1
	i := 0
	for i < n {
		c := src[i]
		if c == '\n' {
			line++
			i++
			continue
		}

		// Skip triple-quoted string literals """..."""
		if c == '"' && i+2 < n && src[i+1] == '"' && src[i+2] == '"' {
			i += 3
			for i < n {
				if src[i] == '\n' {
					line++
					i++
					continue
				}
				if src[i] == '"' && i+2 < n && src[i+1] == '"' && src[i+2] == '"' {
					i += 3
					break
				}
				i++
			}
			continue
		}

		// Skip standard double-quoted string literals "..."
		if c == '"' {
			i++
			for i < n {
				if src[i] == '\\' && i+1 < n {
					if src[i+1] == '\n' {
						line++
					}
					i += 2
					continue
				}
				if src[i] == '\n' {
					line++
					i++
					break
				}
				if src[i] == '"' {
					i++
					break
				}
				i++
			}
			continue
		}

		// Check forbidden prose comments: // or /*
		if c == '/' && i+1 < n && (src[i+1] == '/' || src[i+1] == '*') {
			kind := src[i : i+2]
			vs = append(vs, Violation{
				Code:    "SHR-GATE-SHR-001",
				Check:   "sheer-samples",
				File:    relPath,
				Line:    line,
				Message: fmt.Sprintf("forbidden prose comment %q; use @doc or @why instead", kind),
			})
			i += 2
			continue
		}

		// Check forbidden separator ::
		if c == ':' && i+1 < n && src[i+1] == ':' {
			vs = append(vs, Violation{
				Code:    "SHR-GATE-SHR-002",
				Check:   "sheer-samples",
				File:    relPath,
				Line:    line,
				Message: "forbidden separator \"::\"; use \".\" exclusively",
			})
			i += 2
			continue
		}

		// Check @attribute tokens against retired attributes
		if c == '@' && i+1 < n && isIdentStart(src[i+1]) {
			start := i
			i++
			for i < n && isIdentCont(src[i]) {
				i++
			}
			attr := src[start:i]
			if retiredAttrs[attr] {
				vs = append(vs, Violation{
					Code:    "SHR-GATE-SHR-003",
					Check:   "sheer-samples",
					File:    relPath,
					Line:    line,
					Message: fmt.Sprintf("forbidden retired attribute %q", attr),
				})
			}
			continue
		}

		// Check identifier tokens against retired keywords
		if isIdentStart(c) {
			start := i
			i++
			for i < n && isIdentCont(src[i]) {
				i++
			}
			ident := src[start:i]
			if retiredIdents[ident] {
				vs = append(vs, Violation{
					Code:    "SHR-GATE-SHR-003",
					Check:   "sheer-samples",
					File:    relPath,
					Line:    line,
					Message: fmt.Sprintf("forbidden retired keyword %q", ident),
				})
			}
			continue
		}

		i++
	}

	if ok, msg, errLine := validateModuleHeader(src); !ok {
		vs = append(vs, Violation{
			Code:    "SHR-GATE-SHR-004",
			Check:   "sheer-samples",
			File:    relPath,
			Line:    errLine,
			Message: msg,
		})
	}

	return vs
}

func isIdentStart(b byte) bool {
	return (b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z') || b == '_'
}

func isIdentCont(b byte) bool {
	return isIdentStart(b) || (b >= '0' && b <= '9')
}

// validateModuleHeader ensures the file begins with optional @doc("..." | """...""")
// attributes followed by a valid `module <ident>(.<ident>)*` declaration.
func validateModuleHeader(src string) (bool, string, int) {
	i := 0
	n := len(src)
	line := 1

	skipWS := func() {
		for i < n && (src[i] == ' ' || src[i] == '\t' || src[i] == '\n') {
			if src[i] == '\n' {
				line++
			}
			i++
		}
	}

	skipWS()

	// Allow zero or more leading @doc(...) attributes before module declaration.
	for strings.HasPrefix(src[i:], "@doc") && (i+4 >= n || !isIdentCont(src[i+4])) {
		i += 4
		skipWS()
		if i >= n || src[i] != '(' {
			return false, "expected '(' after @doc before module declaration", line
		}
		i++
		skipWS()
		if i+2 < n && src[i] == '"' && src[i+1] == '"' && src[i+2] == '"' {
			i += 3
			closed := false
			for i < n {
				if src[i] == '\n' {
					line++
					i++
					continue
				}
				if src[i] == '"' && i+2 < n && src[i+1] == '"' && src[i+2] == '"' {
					i += 3
					closed = true
					break
				}
				i++
			}
			if !closed {
				return false, "unterminated multi-line @doc string before module declaration", line
			}
		} else if i < n && src[i] == '"' {
			i++
			closed := false
			for i < n {
				if src[i] == '\\' && i+1 < n {
					i += 2
					continue
				}
				if src[i] == '\n' {
					break
				}
				if src[i] == '"' {
					i++
					closed = true
					break
				}
				i++
			}
			if !closed {
				return false, "unterminated @doc string before module declaration", line
			}
		} else {
			return false, "expected string literal inside @doc(...)", line
		}
		skipWS()
		if i >= n || src[i] != ')' {
			return false, "expected ')' to close @doc(...) before module declaration", line
		}
		i++
		skipWS()
	}

	if !strings.HasPrefix(src[i:], "module") || (i+6 < n && isIdentCont(src[i+6])) {
		return false, "file must begin with a valid `module <path>` declaration (after optional @doc)", line
	}
	i += 6

	if i >= n || (src[i] != ' ' && src[i] != '\t') {
		return false, "expected whitespace after `module` keyword", line
	}
	for i < n && (src[i] == ' ' || src[i] == '\t') {
		i++
	}

	// Parse <ident>(.<ident>)* on the same line.
	if i >= n || !isIdentStart(src[i]) {
		return false, "expected valid module identifier after `module`", line
	}
	for {
		if i >= n || !isIdentStart(src[i]) {
			return false, "expected identifier segment in module path", line
		}
		for i < n && isIdentCont(src[i]) {
			i++
		}
		if i < n && src[i] == '.' {
			i++
			continue
		}
		break
	}

	for i < n && (src[i] == ' ' || src[i] == '\t') {
		i++
	}
	if i < n && src[i] != '\n' {
		return false, "unexpected trailing tokens on `module` declaration line", line
	}
	return true, "", 0
}
