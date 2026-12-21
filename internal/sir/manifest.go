package sir

import (
	"fmt"
	"os"
	"path/filepath"
	"strconv"
	"strings"

	"github.com/sheerlang/sheer/internal/cst"
)

// Layer represents a module's architectural tier in the strict 3-layer chain:
// domain < workflow < service.
type Layer int

const (
	LayerUnknown Layer = iota
	LayerDomain
	LayerWorkflow
	LayerService
)

// String returns the canonical lowercase layer name.
func (l Layer) String() string {
	switch l {
	case LayerDomain:
		return "domain"
	case LayerWorkflow:
		return "workflow"
	case LayerService:
		return "service"
	default:
		return "unknown"
	}
}

// LayerConfig holds the glob patterns configured under [layers] in sheer.toml.
type LayerConfig struct {
	Domain   []string
	Workflow []string
	Service  []string
}

// DefaultLayerConfig returns the specification default [layers] patterns
// (01_stdlib_and_layers.md section 3.2).
func DefaultLayerConfig() LayerConfig {
	return LayerConfig{
		Domain:   []string{"src/domain/**"},
		Workflow: []string{"src/workflow/**"},
		Service:  []string{"src/service/**"},
	}
}

// Manifest represents a parsed sheer.toml package manifest.
type Manifest struct {
	Path        string
	PackageName string
	Version     string
	Edition     string
	Layers      LayerConfig
}

// LoadManifest reads and parses <root>/sheer.toml.
func LoadManifest(root string) (*Manifest, []cst.Diagnostic) {
	manifestPath := filepath.Join(root, "sheer.toml")
	data, err := os.ReadFile(manifestPath)
	if err != nil {
		return nil, []cst.Diagnostic{{
			Code:     "SHR-MANIFEST-SYNTAX",
			Severity: cst.SeverityError,
			File:     manifestPath,
			Span:     cst.Span{Start: cst.Pos{Line: 1, Column: 1}, End: cst.Pos{Line: 1, Column: 1}},
			Message:  fmt.Sprintf("failed to read sheer.toml: %v", err),
		}}
	}
	return ParseManifest(manifestPath, string(data))
}

type manifestValue struct {
	isArray bool
	str     string
	arr     []string
	line    int
}

// ParseManifest parses the TOML subset used by sheer.toml ([package] and [layers]).
// Any omitted [layers] keys are filled from DefaultLayerConfig().
func ParseManifest(path, content string) (*Manifest, []cst.Diagnostic) {
	normalized := strings.ReplaceAll(content, "\r\n", "\n")
	normalized = strings.ReplaceAll(normalized, "\r", "\n")
	lines := strings.Split(normalized, "\n")

	var diags []cst.Diagnostic
	addErr := func(lineNum int, msg string) {
		diags = append(diags, cst.Diagnostic{
			Code:     "SHR-MANIFEST-SYNTAX",
			Severity: cst.SeverityError,
			File:     path,
			Span: cst.Span{
				Start: cst.Pos{Line: lineNum, Column: 1},
				End:   cst.Pos{Line: lineNum, Column: 1},
			},
			Message: msg,
		})
	}

	sections := make(map[string]map[string]manifestValue)
	var layerKeys []string
	section := ""
	i := 0
	for i < len(lines) {
		lineNum := i + 1
		raw := stripManifestComment(lines[i])
		trimmed := strings.TrimSpace(raw)
		i++
		if trimmed == "" {
			continue
		}

		if strings.HasPrefix(trimmed, "[") {
			if !strings.HasSuffix(trimmed, "]") {
				addErr(lineNum, "unterminated TOML section header")
				continue
			}
			sec := strings.TrimSpace(trimmed[1 : len(trimmed)-1])
			if sec == "" || strings.ContainsAny(sec, "[]\t ") {
				addErr(lineNum, fmt.Sprintf("invalid TOML section header %q", trimmed))
				continue
			}
			section = sec
			if _, ok := sections[section]; !ok {
				sections[section] = make(map[string]manifestValue)
			}
			continue
		}

		eq := strings.IndexByte(trimmed, '=')
		if eq < 0 {
			addErr(lineNum, "expected `key = value` in sheer.toml")
			continue
		}
		key := strings.TrimSpace(trimmed[:eq])
		valPart := strings.TrimSpace(trimmed[eq+1:])
		if key == "" || strings.ContainsAny(key, " \t[]\"'") {
			addErr(lineNum, fmt.Sprintf("invalid TOML key %q", key))
			continue
		}
		if valPart == "" {
			addErr(lineNum, fmt.Sprintf("missing value for key %q", key))
			continue
		}
		if _, ok := sections[section]; !ok {
			sections[section] = make(map[string]manifestValue)
		}
		if _, dup := sections[section][key]; dup {
			addErr(lineNum, fmt.Sprintf("duplicate key %q in section [%s]", key, section))
			continue
		}

		if strings.HasPrefix(valPart, "\"") {
			s, err := parseManifestString(valPart)
			if err != nil {
				addErr(lineNum, err.Error())
				continue
			}
			sections[section][key] = manifestValue{str: s, line: lineNum}
			if section == "layers" {
				layerKeys = append(layerKeys, key)
			}
			continue
		}

		if strings.HasPrefix(valPart, "[") {
			var buf strings.Builder
			buf.WriteString(valPart)
			closed := hasManifestClosingBracket(valPart)
			for !closed && i < len(lines) {
				next := strings.TrimSpace(stripManifestComment(lines[i]))
				i++
				if next == "" {
					continue
				}
				buf.WriteByte(' ')
				buf.WriteString(next)
				if hasManifestClosingBracket(next) {
					closed = true
				}
			}
			if !closed {
				addErr(lineNum, fmt.Sprintf("unterminated array for key %q", key))
				continue
			}
			arr, err := parseManifestStringArray(buf.String())
			if err != nil {
				addErr(lineNum, err.Error())
				continue
			}
			sections[section][key] = manifestValue{isArray: true, arr: arr, line: lineNum}
			if section == "layers" {
				layerKeys = append(layerKeys, key)
			}
			continue
		}

		addErr(lineNum, fmt.Sprintf("unsupported TOML value %q for key %q", valPart, key))
	}

	m := &Manifest{
		Path:   path,
		Layers: DefaultLayerConfig(),
	}

	if pkg, ok := sections["package"]; ok {
		if v, exists := pkg["name"]; exists {
			if v.isArray {
				addErr(v.line, "[package].name must be a string")
			} else {
				m.PackageName = v.str
			}
		}
		if v, exists := pkg["version"]; exists {
			if v.isArray {
				addErr(v.line, "[package].version must be a string")
			} else {
				m.Version = v.str
			}
		}
		if v, exists := pkg["edition"]; exists {
			if v.isArray {
				addErr(v.line, "[package].edition must be a string")
			} else {
				m.Edition = v.str
			}
		}
	}

	if layers, ok := sections["layers"]; ok {
		for _, k := range layerKeys {
			v := layers[k]
			switch k {
			case "domain":
				if !v.isArray {
					addErr(v.line, "[layers].domain must be a string array")
				} else {
					m.Layers.Domain = v.arr
				}
			case "workflow":
				if !v.isArray {
					addErr(v.line, "[layers].workflow must be a string array")
				} else {
					m.Layers.Workflow = v.arr
				}
			case "service":
				if !v.isArray {
					addErr(v.line, "[layers].service must be a string array")
				} else {
					m.Layers.Service = v.arr
				}
			default:
				diags = append(diags, cst.Diagnostic{
					Code:     "SHR-MANIFEST-LAYER",
					Severity: cst.SeverityError,
					File:     path,
					Span: cst.Span{
						Start: cst.Pos{Line: v.line, Column: 1},
						End:   cst.Pos{Line: v.line, Column: 1},
					},
					Message: fmt.Sprintf("unknown key %q in `[layers]` section of sheer.toml; expected `domain`, `workflow`, or `service`", k),
				})
			}
		}
	}

	if len(diags) > 0 {
		cst.SortDiagnostics(diags)
		return nil, diags
	}
	return m, nil
}

func stripManifestComment(line string) string {
	inStr := false
	escaped := false
	for i := 0; i < len(line); i++ {
		c := line[i]
		if inStr {
			if escaped {
				escaped = false
				continue
			}
			if c == '\\' {
				escaped = true
			} else if c == '"' {
				inStr = false
			}
			continue
		}
		if c == '"' {
			inStr = true
		} else if c == '#' {
			return line[:i]
		}
	}
	return line
}

func hasManifestClosingBracket(s string) bool {
	inStr := false
	escaped := false
	for i := 0; i < len(s); i++ {
		c := s[i]
		if inStr {
			if escaped {
				escaped = false
				continue
			}
			if c == '\\' {
				escaped = true
			} else if c == '"' {
				inStr = false
			}
			continue
		}
		if c == '"' {
			inStr = true
		} else if c == ']' {
			return true
		}
	}
	return false
}

func parseManifestString(s string) (string, error) {
	s = strings.TrimSpace(s)
	if len(s) < 2 || s[0] != '"' || s[len(s)-1] != '"' {
		return "", fmt.Errorf("invalid string literal %q", s)
	}
	unq, err := strconv.Unquote(s)
	if err != nil {
		return "", fmt.Errorf("invalid string literal %q: %w", s, err)
	}
	return unq, nil
}

func parseManifestStringArray(s string) ([]string, error) {
	s = strings.TrimSpace(s)
	if !strings.HasPrefix(s, "[") || !strings.HasSuffix(s, "]") {
		return nil, fmt.Errorf("invalid array literal %q", s)
	}
	inner := strings.TrimSpace(s[1 : len(s)-1])
	if inner == "" {
		return []string{}, nil
	}

	var out []string
	i := 0
	for i < len(inner) {
		for i < len(inner) && (inner[i] == ' ' || inner[i] == '\t' || inner[i] == '\n') {
			i++
		}
		if i >= len(inner) {
			break
		}
		if inner[i] != '"' {
			return nil, fmt.Errorf("expected string element in array near %q", inner[i:])
		}
		start := i
		i++
		escaped := false
		closed := false
		for i < len(inner) {
			c := inner[i]
			if escaped {
				escaped = false
				i++
				continue
			}
			if c == '\\' {
				escaped = true
				i++
				continue
			}
			if c == '"' {
				i++
				closed = true
				break
			}
			i++
		}
		if !closed {
			return nil, fmt.Errorf("unterminated string element in array near %q", inner[start:])
		}
		val, err := parseManifestString(inner[start:i])
		if err != nil {
			return nil, err
		}
		out = append(out, val)

		for i < len(inner) && (inner[i] == ' ' || inner[i] == '\t' || inner[i] == '\n') {
			i++
		}
		if i < len(inner) {
			if inner[i] != ',' {
				return nil, fmt.Errorf("expected ',' between array elements near %q", inner[i:])
			}
			i++
		}
	}
	return out, nil
}

// normalizeGlobPath converts backslashes to forward slashes and strips leading "./".
func normalizeGlobPath(p string) string {
	p = strings.ReplaceAll(p, "\\", "/")
	for strings.HasPrefix(p, "./") {
		p = p[2:]
	}
	return p
}

func splitGlobSegments(p string) []string {
	p = normalizeGlobPath(p)
	if p == "" {
		return nil
	}
	raw := strings.Split(p, "/")
	out := make([]string, 0, len(raw))
	for _, seg := range raw {
		if seg == "" || seg == "." {
			continue
		}
		out = append(out, seg)
	}
	return out
}

// MatchGlob reports whether relPath matches pattern.
// Both arguments normalize '\' to '/' and trim leading "./".
// Supported wildcards:
//   - `**` as a path segment: matches zero or more path segments
//   - `*` within a segment: matches zero or more non-'/' characters
//   - `?` within a segment: matches any single non-'/' rune
func MatchGlob(pattern, relPath string) bool {
	patSegs := splitGlobSegments(pattern)
	pathSegs := splitGlobSegments(relPath)

	m := len(patSegs)
	n := len(pathSegs)

	// dp[i][j] reports whether patSegs[i:] matches pathSegs[j:].
	dp := make([][]bool, m+1)
	for i := range dp {
		dp[i] = make([]bool, n+1)
	}
	dp[m][n] = true
	for i := m - 1; i >= 0; i-- {
		if patSegs[i] == "**" {
			dp[i][n] = dp[i+1][n]
		}
	}

	for i := m - 1; i >= 0; i-- {
		for j := n - 1; j >= 0; j-- {
			if patSegs[i] == "**" {
				// Match zero segments (dp[i+1][j]) or consume one path segment (dp[i][j+1]).
				dp[i][j] = dp[i+1][j] || dp[i][j+1]
			} else if matchSegment(patSegs[i], pathSegs[j]) {
				dp[i][j] = dp[i+1][j+1]
			}
		}
	}

	return dp[0][0]
}

// matchSegment matches a single path segment (no '/') supporting '*' and '?'.
func matchSegment(pat, text string) bool {
	pr := []rune(pat)
	tr := []rune(text)
	pi, ti := 0, 0
	starIdx := -1
	matchIdx := 0

	for ti < len(tr) {
		if pi < len(pr) && (pr[pi] == '?' || pr[pi] == tr[ti]) {
			pi++
			ti++
		} else if pi < len(pr) && pr[pi] == '*' {
			starIdx = pi
			matchIdx = ti
			pi++
		} else if starIdx != -1 {
			pi = starIdx + 1
			matchIdx++
			ti = matchIdx
		} else {
			return false
		}
	}

	for pi < len(pr) && pr[pi] == '*' {
		pi++
	}
	return pi == len(pr)
}

// IsTestFilePath reports whether relPath is a Sheer test-only source file (*_test.sheer).
func IsTestFilePath(relPath string) bool {
	return strings.HasSuffix(normalizeGlobPath(relPath), "_test.sheer")
}

func matchAnyGlob(patterns []string, relPath string) bool {
	for _, pat := range patterns {
		if MatchGlob(pat, relPath) {
			return true
		}
	}
	return false
}

// ClassifyFile assigns relPath to a single layer in {domain, workflow, service}.
// It returns a SHR-MANIFEST-LAYER diagnostic if relPath matches zero or multiple layers.
func (m *Manifest) ClassifyFile(relPath string) (Layer, []cst.Diagnostic) {
	normPath := normalizeGlobPath(relPath)
	if m == nil {
		return LayerUnknown, []cst.Diagnostic{{
			Code:     "SHR-MANIFEST-LAYER",
			Severity: cst.SeverityError,
			File:     normPath,
			Span:     cst.Span{Start: cst.Pos{Line: 1, Column: 1}, End: cst.Pos{Line: 1, Column: 1}},
			Message:  "file does not match any [layers] pattern in sheer.toml",
		}}
	}

	var matched []Layer
	if matchAnyGlob(m.Layers.Domain, normPath) {
		matched = append(matched, LayerDomain)
	}
	if matchAnyGlob(m.Layers.Workflow, normPath) {
		matched = append(matched, LayerWorkflow)
	}
	if matchAnyGlob(m.Layers.Service, normPath) {
		matched = append(matched, LayerService)
	}

	if len(matched) == 0 {
		return LayerUnknown, []cst.Diagnostic{{
			Code:     "SHR-MANIFEST-LAYER",
			Severity: cst.SeverityError,
			File:     normPath,
			Span:     cst.Span{Start: cst.Pos{Line: 1, Column: 1}, End: cst.Pos{Line: 1, Column: 1}},
			Message:  "file does not match any [layers] pattern in sheer.toml",
		}}
	}
	if len(matched) > 1 {
		names := make([]string, len(matched))
		for i, l := range matched {
			names[i] = l.String()
		}
		return LayerUnknown, []cst.Diagnostic{{
			Code:     "SHR-MANIFEST-LAYER",
			Severity: cst.SeverityError,
			File:     normPath,
			Span:     cst.Span{Start: cst.Pos{Line: 1, Column: 1}, End: cst.Pos{Line: 1, Column: 1}},
			Message:  fmt.Sprintf("file matches multiple [layers] patterns in sheer.toml (%s)", strings.Join(names, ", ")),
		}}
	}
	return matched[0], nil
}
