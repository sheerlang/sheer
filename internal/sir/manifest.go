package sir

import (
	"cmp"
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"unicode/utf8"

	"github.com/sheerlang/sheer/internal/cst"
)

// DepSpec represents a single declared dependency entry in [dependencies].
type DepSpec struct {
	Alias   string
	Source  string // "path" or "git"
	Path    string
	Git     string
	Tag     string
	Rev     string
	Subdir  string
	Package string
	Line    int
}

// ExpectedCanonicalName returns the canonical package namespace expected from
// this dependency: CanonicalPackageNamespace(Package) when `package` is set,
// otherwise Alias.
func (d DepSpec) ExpectedCanonicalName() string {
	if d.Package != "" {
		return CanonicalPackageNamespace(d.Package)
	}
	return d.Alias
}

// OverrideSpec represents a root-only [overrides] entry keyed by canonical package namespace.
type OverrideSpec struct {
	CanonicalName string
	Source        string // "path" or "git"
	Path          string
	Git           string
	Tag           string
	Rev           string
	Subdir        string
	Line          int
}

// LayerRule represents a single [layers.<name>] architectural layer definition.
type LayerRule struct {
	Name                string
	Paths               []string
	DependsOn           []string
	AllowStd            []string
	AllowDeps           []string
	AllowEffects        []string
	AllowEffectDecls    bool
	AllowEffectDeclsSet bool
	AllowActors         bool
	AllowMain           bool
	PublicBoundary      bool
	PublicBoundarySet   bool
	Line                int
}

// Manifest represents a parsed sheer.toml package manifest.
type Manifest struct {
	Path           string
	PackageName    string
	CanonicalName  string
	Version        string
	Edition        string
	Layered        bool
	Layers         []*LayerRule
	LayerByName    map[string]*LayerRule
	Deps           []DepSpec
	DepByAlias     map[string]*DepSpec
	Overrides      []OverrideSpec
	OverrideByName map[string]*OverrideSpec
}

// CanonicalPackageNamespace converts a package name (e.g. "acme-money")
// into its canonical Sheer module namespace ("acme_money").
func CanonicalPackageNamespace(name string) string {
	return strings.ReplaceAll(name, "-", "_")
}

var forbiddenNamespaces = map[string]bool{
	// Reserved namespaces and contextual member-forbidden keyword.
	"std":   true,
	"await": true,
	// 15 hard keywords (spec/keywords.toml [hard]).
	"fn":     true,
	"let":    true,
	"mut":    true,
	"self":   true,
	"if":     true,
	"else":   true,
	"match":  true,
	"while":  true,
	"for":    true,
	"in":     true,
	"return": true,
	"true":   true,
	"false":  true,
	"spawn":  true,
	"with":   true,
	// 20 retired forbidden tokens (spec/keywords.toml [retired]).
	"move":        true,
	"panics":      true,
	"reads":       true,
	"writes":      true,
	"record":      true,
	"newtype":     true,
	"inout":       true,
	"cap":         true,
	"capability":  true,
	"Host":        true,
	"iff":         true,
	"static":      true,
	"component":   true,
	"unsafe":      true,
	"gc":          true,
	"alloc":       true,
	"Unique":      true,
	"Frozen":      true,
	"SecondClass": true,
	"@approved":   true,
}

// IsForbiddenNamespace reports whether ns is forbidden as a canonical package
// namespace or dependency alias ("std", "await", the 15 hard keywords, or any
// of the 20 retired forbidden tokens from spec/keywords.toml).
func IsForbiddenNamespace(ns string) bool {
	return forbiddenNamespaces[ns]
}

// isValidPackageName checks ^[a-z](?:[a-z0-9]|[-_][a-z0-9]){0,62}$ with length 1..64.
func isValidPackageName(name string) bool {
	if len(name) == 0 || len(name) > 64 {
		return false
	}
	if name[0] < 'a' || name[0] > 'z' {
		return false
	}
	prevSep := false
	for i := 1; i < len(name); i++ {
		c := name[i]
		isAlnum := (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9')
		isSep := c == '-' || c == '_'
		if !isAlnum && !isSep {
			return false
		}
		if isSep {
			if prevSep {
				return false
			}
			prevSep = true
		} else {
			prevSep = false
		}
	}
	return !prevSep
}

// isValidManifestIdent checks ^[a-z][a-z0-9_]*$ with length 1..64.
func isValidManifestIdent(s string) bool {
	if len(s) == 0 || len(s) > 64 {
		return false
	}
	if s[0] < 'a' || s[0] > 'z' {
		return false
	}
	for i := 1; i < len(s); i++ {
		c := s[i]
		if !((c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c == '_') {
			return false
		}
	}
	return true
}

func isHex40Lower(s string) bool {
	if len(s) != 40 {
		return false
	}
	for i := 0; i < 40; i++ {
		c := s[i]
		if !((c >= '0' && c <= '9') || (c >= 'a' && c <= 'f')) {
			return false
		}
	}
	return true
}

func isBareTOMLKey(s string) bool {
	if len(s) == 0 {
		return false
	}
	for i := 0; i < len(s); i++ {
		c := s[i]
		if !((c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c == '_' || c == '-') {
			return false
		}
	}
	return true
}

func isValidRelativeGlob(pat string) bool {
	if pat == "" || strings.HasPrefix(pat, "/") || strings.Contains(pat, `\`) {
		return false
	}
	if len(pat) >= 2 && pat[1] == ':' {
		return false
	}
	segs := strings.Split(pat, "/")
	for _, seg := range segs {
		if seg == "" || seg == ".." {
			return false
		}
	}
	return true
}

func isValidRelativeSubdir(sub string) bool {
	if sub == "" || strings.HasPrefix(sub, "/") || strings.Contains(sub, `\`) {
		return false
	}
	if len(sub) >= 2 && sub[1] == ':' {
		return false
	}
	segs := strings.Split(sub, "/")
	for _, seg := range segs {
		if seg == "" || seg == "." || seg == ".." {
			return false
		}
	}
	return true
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
	return ParseManifestBytes(manifestPath, data)
}

// ParseManifest parses a sheer.toml string using the strict TOML v1.0 subset.
func ParseManifest(path, content string) (*Manifest, []cst.Diagnostic) {
	return ParseManifestBytes(path, []byte(content))
}

// -----------------------------------------------------------------------------
// Strict TOML v1.0 Subset Parser
// -----------------------------------------------------------------------------

type tomlValKind int

const (
	tomlValString tomlValKind = iota
	tomlValBool
	tomlValStringArray
	tomlValInlineTable
)

type tomlValue struct {
	kind       tomlValKind
	str        string
	bval       bool
	arr        []string
	tableKeys  []string
	tableItems map[string]tomlValue
	line       int
}

type tomlTable struct {
	name     string
	segs     []string
	line     int
	keyOrder []string
	entries  map[string]tomlValue
}

type manifestParser struct {
	path  string
	src   string
	pos   int
	line  int
	diags []cst.Diagnostic
}

func (p *manifestParser) addDiag(line int, code, msg string) {
	if line <= 0 {
		line = 1
	}
	p.diags = append(p.diags, cst.Diagnostic{
		Code:     code,
		Severity: cst.SeverityError,
		File:     p.path,
		Span: cst.Span{
			Start: cst.Pos{Line: line, Column: 1},
			End:   cst.Pos{Line: line, Column: 1},
		},
		Message: msg,
	})
}

func (p *manifestParser) addSyntaxErr(line int, msg string) {
	p.addDiag(line, "SHR-MANIFEST-SYNTAX", msg)
}

func (p *manifestParser) eof() bool {
	return p.pos >= len(p.src)
}

func (p *manifestParser) peek() byte {
	if p.pos >= len(p.src) {
		return 0
	}
	return p.src[p.pos]
}

func (p *manifestParser) skipHorizWS() {
	for !p.eof() && (p.src[p.pos] == ' ' || p.src[p.pos] == '\t') {
		p.pos++
	}
}

func (p *manifestParser) skipToEndOfLine() {
	for !p.eof() && p.src[p.pos] != '\n' {
		p.pos++
	}
	if !p.eof() && p.src[p.pos] == '\n' {
		p.pos++
		p.line++
	}
}

func (p *manifestParser) skipWSAndComments() {
	for !p.eof() {
		c := p.src[p.pos]
		if c == ' ' || c == '\t' {
			p.pos++
			continue
		}
		if c == '\n' {
			p.pos++
			p.line++
			continue
		}
		if c == '#' {
			for !p.eof() && p.src[p.pos] != '\n' {
				p.pos++
			}
			continue
		}
		break
	}
}

func (p *manifestParser) expectEndOfLine(line int) bool {
	p.skipHorizWS()
	if p.eof() {
		return true
	}
	if p.src[p.pos] == '#' {
		p.skipToEndOfLine()
		return true
	}
	if p.src[p.pos] == '\n' {
		p.pos++
		p.line++
		return true
	}
	p.addSyntaxErr(line, fmt.Sprintf("unexpected trailing characters near %q", snippet(p.src[p.pos:])))
	p.skipToEndOfLine()
	return false
}

func snippet(s string) string {
	if idx := strings.IndexByte(s, '\n'); idx >= 0 {
		s = s[:idx]
	}
	if len(s) > 32 {
		return s[:32] + "..."
	}
	return s
}

func (p *manifestParser) parseBareKey(line int) (string, bool) {
	start := p.pos
	if p.eof() {
		p.addSyntaxErr(line, "expected TOML key")
		return "", false
	}
	if p.src[p.pos] == '"' || p.src[p.pos] == '\'' {
		p.addSyntaxErr(line, "quoted TOML keys are forbidden in sheer.toml; use bare ASCII keys")
		return "", false
	}
	for !p.eof() {
		c := p.src[p.pos]
		if (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c == '_' || c == '-' {
			p.pos++
			continue
		}
		break
	}
	key := p.src[start:p.pos]
	if key == "" {
		p.addSyntaxErr(line, fmt.Sprintf("invalid TOML key near %q", snippet(p.src[p.pos:])))
		return "", false
	}
	return key, true
}

func (p *manifestParser) parseBasicString(line int) (string, bool) {
	if p.eof() || p.src[p.pos] != '"' {
		p.addSyntaxErr(line, "expected string literal")
		return "", false
	}
	// Reject multiline """...""" strings in sheer.toml subset.
	if p.pos+2 < len(p.src) && p.src[p.pos+1] == '"' && p.src[p.pos+2] == '"' {
		p.addSyntaxErr(line, "multiline basic strings (`\"\"\"`) are not supported in sheer.toml")
		return "", false
	}
	p.pos++ // consume opening '"'
	var b strings.Builder
	for !p.eof() {
		c := p.src[p.pos]
		if c == '\n' {
			p.addSyntaxErr(line, "unterminated string literal")
			return "", false
		}
		if c == '"' {
			p.pos++
			return b.String(), true
		}
		if c == '\\' {
			p.pos++
			if p.eof() || p.src[p.pos] == '\n' {
				p.addSyntaxErr(line, "unterminated escape sequence in string literal")
				return "", false
			}
			esc := p.src[p.pos]
			p.pos++
			switch esc {
			case '"':
				b.WriteByte('"')
			case '\\':
				b.WriteByte('\\')
			case 'b':
				b.WriteByte('\b')
			case 't':
				b.WriteByte('\t')
			case 'n':
				b.WriteByte('\n')
			case 'f':
				b.WriteByte('\f')
			case 'r':
				b.WriteByte('\r')
			case 'u':
				r, ok := p.parseUnicodeEscape(4, line)
				if !ok {
					return "", false
				}
				b.WriteRune(r)
			case 'U':
				r, ok := p.parseUnicodeEscape(8, line)
				if !ok {
					return "", false
				}
				b.WriteRune(r)
			default:
				p.addSyntaxErr(line, fmt.Sprintf("invalid TOML v1.0 escape sequence `\\%c`", esc))
				return "", false
			}
			continue
		}
		b.WriteByte(c)
		p.pos++
	}
	p.addSyntaxErr(line, "unterminated string literal")
	return "", false
}

func (p *manifestParser) parseUnicodeEscape(digits int, line int) (rune, bool) {
	if p.pos+digits > len(p.src) {
		p.addSyntaxErr(line, fmt.Sprintf("truncated unicode escape sequence (expected %d hex digits)", digits))
		return 0, false
	}
	hexStr := p.src[p.pos : p.pos+digits]
	for i := 0; i < digits; i++ {
		c := hexStr[i]
		isHex := (c >= '0' && c <= '9') || (c >= 'a' && c <= 'f') || (c >= 'A' && c <= 'F')
		if !isHex {
			p.addSyntaxErr(line, fmt.Sprintf("invalid hex digit %q in unicode escape sequence", c))
			return 0, false
		}
	}
	val, err := strconv.ParseUint(hexStr, 16, 32)
	if err != nil || val > 0x10FFFF || (val >= 0xD800 && val <= 0xDFFF) {
		p.addSyntaxErr(line, fmt.Sprintf("invalid unicode scalar value `\\u%s`", hexStr))
		return 0, false
	}
	p.pos += digits
	return rune(val), true
}

func (p *manifestParser) parseStringArray(line int) ([]string, bool) {
	p.pos++ // consume '['
	out := []string{}
	p.skipWSAndComments()
	if !p.eof() && p.src[p.pos] == ']' {
		p.pos++
		return out, true
	}
	for {
		p.skipWSAndComments()
		if p.eof() {
			p.addSyntaxErr(line, "unterminated array literal")
			return nil, false
		}
		if p.src[p.pos] == ']' {
			p.pos++
			return out, true
		}
		if p.src[p.pos] != '"' {
			p.addSyntaxErr(p.line, fmt.Sprintf("expected string element in array near %q", snippet(p.src[p.pos:])))
			return nil, false
		}
		elem, ok := p.parseBasicString(p.line)
		if !ok {
			return nil, false
		}
		out = append(out, elem)

		p.skipWSAndComments()
		if p.eof() {
			p.addSyntaxErr(line, "unterminated array literal")
			return nil, false
		}
		if p.src[p.pos] == ',' {
			p.pos++
			continue
		}
		if p.src[p.pos] == ']' {
			p.pos++
			return out, true
		}
		p.addSyntaxErr(p.line, fmt.Sprintf("expected ',' or ']' in array near %q", snippet(p.src[p.pos:])))
		return nil, false
	}
}

func (p *manifestParser) parseInlineTable(line int) (tomlValue, bool) {
	p.pos++ // consume '{'
	val := tomlValue{
		kind:       tomlValInlineTable,
		tableItems: make(map[string]tomlValue),
		line:       line,
	}
	p.skipHorizWS()
	if p.eof() || p.src[p.pos] == '\n' {
		p.addSyntaxErr(line, "inline table must be on a single line (newlines are forbidden inside `{ ... }` per TOML v1.0)")
		return tomlValue{}, false
	}
	if p.src[p.pos] == '}' {
		p.pos++
		return val, true
	}
	for {
		p.skipHorizWS()
		if p.eof() || p.src[p.pos] == '\n' {
			p.addSyntaxErr(line, "inline table must be on a single line (newlines are forbidden inside `{ ... }` per TOML v1.0)")
			return tomlValue{}, false
		}
		if p.src[p.pos] == '}' {
			p.addSyntaxErr(line, "trailing comma is forbidden inside inline table `{ ... }` per TOML v1.0")
			return tomlValue{}, false
		}
		k, ok := p.parseBareKey(line)
		if !ok {
			return tomlValue{}, false
		}
		p.skipHorizWS()
		if !p.eof() && p.src[p.pos] == '.' {
			p.addSyntaxErr(line, "dotted keys are forbidden in sheer.toml")
			return tomlValue{}, false
		}
		if p.eof() || p.src[p.pos] != '=' {
			p.addSyntaxErr(line, fmt.Sprintf("expected '=' after key %q in inline table", k))
			return tomlValue{}, false
		}
		p.pos++ // consume '='
		p.skipHorizWS()
		if p.eof() || p.src[p.pos] == '\n' {
			p.addSyntaxErr(line, fmt.Sprintf("missing value for key %q in inline table", k))
			return tomlValue{}, false
		}
		if p.src[p.pos] == '{' {
			p.addSyntaxErr(line, "nested inline tables are not supported in sheer.toml")
			return tomlValue{}, false
		}
		entryVal, ok := p.parseValue(line, false)
		if !ok {
			return tomlValue{}, false
		}
		if _, dup := val.tableItems[k]; dup {
			p.addSyntaxErr(line, fmt.Sprintf("duplicate key %q in inline table", k))
			return tomlValue{}, false
		}
		val.tableKeys = append(val.tableKeys, k)
		val.tableItems[k] = entryVal

		p.skipHorizWS()
		if p.eof() || p.src[p.pos] == '\n' {
			p.addSyntaxErr(line, "unterminated inline table (newlines are forbidden inside `{ ... }` per TOML v1.0)")
			return tomlValue{}, false
		}
		if p.src[p.pos] == ',' {
			p.pos++
			continue
		}
		if p.src[p.pos] == '}' {
			p.pos++
			return val, true
		}
		p.addSyntaxErr(line, fmt.Sprintf("expected ',' or '}' in inline table near %q", snippet(p.src[p.pos:])))
		return tomlValue{}, false
	}
}

func (p *manifestParser) parseValue(line int, allowInlineTable bool) (tomlValue, bool) {
	if p.eof() || p.src[p.pos] == '\n' {
		p.addSyntaxErr(line, "missing TOML value")
		return tomlValue{}, false
	}
	c := p.src[p.pos]
	switch c {
	case '"':
		s, ok := p.parseBasicString(line)
		if !ok {
			return tomlValue{}, false
		}
		return tomlValue{kind: tomlValString, str: s, line: line}, true
	case '[':
		arr, ok := p.parseStringArray(line)
		if !ok {
			return tomlValue{}, false
		}
		return tomlValue{kind: tomlValStringArray, arr: arr, line: line}, true
	case '{':
		if !allowInlineTable {
			p.addSyntaxErr(line, "nested inline tables are not supported in sheer.toml")
			return tomlValue{}, false
		}
		return p.parseInlineTable(line)
	case 't':
		if strings.HasPrefix(p.src[p.pos:], "true") && isBoolTerminator(p.src, p.pos+4) {
			p.pos += 4
			return tomlValue{kind: tomlValBool, bval: true, line: line}, true
		}
	case 'f':
		if strings.HasPrefix(p.src[p.pos:], "false") && isBoolTerminator(p.src, p.pos+5) {
			p.pos += 5
			return tomlValue{kind: tomlValBool, bval: false, line: line}, true
		}
	}
	p.addSyntaxErr(line, fmt.Sprintf("unsupported TOML value near %q", snippet(p.src[p.pos:])))
	return tomlValue{}, false
}

func isBoolTerminator(s string, idx int) bool {
	if idx >= len(s) {
		return true
	}
	c := s[idx]
	return c == ' ' || c == '\t' || c == '\n' || c == '#' || c == ',' || c == '}' || c == ']'
}

func (p *manifestParser) parseTableHeader(line int) ([]string, bool) {
	p.pos++ // consume '['
	if !p.eof() && p.src[p.pos] == '[' {
		p.addSyntaxErr(line, "TOML array-of-tables (`[[...]]`) is not supported in sheer.toml")
		p.skipToEndOfLine()
		return nil, false
	}
	start := p.pos
	for !p.eof() && p.src[p.pos] != ']' && p.src[p.pos] != '\n' {
		p.pos++
	}
	if p.eof() || p.src[p.pos] != ']' {
		p.addSyntaxErr(line, "unterminated TOML table header")
		p.skipToEndOfLine()
		return nil, false
	}
	rawHeader := strings.TrimSpace(p.src[start:p.pos])
	p.pos++ // consume ']'
	if !p.expectEndOfLine(line) {
		return nil, false
	}
	if rawHeader == "" {
		p.addSyntaxErr(line, "empty TOML table header `[]`")
		return nil, false
	}
	if strings.ContainsAny(rawHeader, " \t[]\"'") {
		p.addSyntaxErr(line, fmt.Sprintf("invalid TOML table header `[%s]`", rawHeader))
		return nil, false
	}
	segs := strings.Split(rawHeader, ".")
	for _, seg := range segs {
		if !isBareTOMLKey(seg) {
			p.addSyntaxErr(line, fmt.Sprintf("invalid TOML table header `[%s]`", rawHeader))
			return nil, false
		}
	}
	return segs, true
}

// ParseManifestBytes parses raw sheer.toml bytes using the strict TOML v1.0 subset
// and validates the closed table/key whitelist, [package], [dependencies], [overrides],
// and [layers.<name>] DAG schema.
func ParseManifestBytes(path string, raw []byte) (*Manifest, []cst.Diagnostic) {
	p := &manifestParser{path: path, line: 1}

	// Pre-scan raw bytes: reject UTF-8 BOM, invalid UTF-8, NUL, bare \r, and ASCII control chars.
	if len(raw) >= 3 && raw[0] == 0xEF && raw[1] == 0xBB && raw[2] == 0xBF {
		p.addSyntaxErr(1, "UTF-8 BOM is forbidden in sheer.toml")
		cst.SortDiagnostics(p.diags)
		return nil, p.diags
	}
	if !utf8.Valid(raw) {
		p.addSyntaxErr(1, "sheer.toml must be valid UTF-8")
		cst.SortDiagnostics(p.diags)
		return nil, p.diags
	}
	scanLine := 1
	for i := 0; i < len(raw); i++ {
		b := raw[i]
		if b == 0x00 {
			p.addSyntaxErr(scanLine, "NUL byte is forbidden in sheer.toml")
			continue
		}
		if b == '\n' {
			scanLine++
			continue
		}
		if b == '\r' {
			if i+1 >= len(raw) || raw[i+1] != '\n' {
				p.addSyntaxErr(scanLine, "bare carriage return (`\\r`) is forbidden in sheer.toml; use `\\n` or `\\r\\n`")
			}
			continue
		}
		if (b >= 0x01 && b <= 0x08) || (b >= 0x0B && b <= 0x0C) || (b >= 0x0E && b <= 0x1F) || b == 0x7F {
			p.addSyntaxErr(scanLine, fmt.Sprintf("ASCII control character 0x%02X is forbidden in sheer.toml", b))
		}
	}
	if len(p.diags) > 0 {
		cst.SortDiagnostics(p.diags)
		return nil, p.diags
	}

	p.src = strings.ReplaceAll(string(raw), "\r\n", "\n")

	var tableOrder []*tomlTable
	tablesByName := make(map[string]*tomlTable)
	var curTable *tomlTable

	for !p.eof() {
		p.skipWSAndComments()
		if p.eof() {
			break
		}
		line := p.line
		if p.src[p.pos] == '[' {
			segs, ok := p.parseTableHeader(line)
			if !ok {
				continue
			}
			fullName := strings.Join(segs, ".")
			if existing, dup := tablesByName[fullName]; dup {
				p.addSyntaxErr(line, fmt.Sprintf("duplicate table header `[%s]` (first declared on line %d)", fullName, existing.line))
				curTable = existing
				continue
			}
			tbl := &tomlTable{
				name:    fullName,
				segs:    segs,
				line:    line,
				entries: make(map[string]tomlValue),
			}
			tablesByName[fullName] = tbl
			tableOrder = append(tableOrder, tbl)
			curTable = tbl
			continue
		}

		// Parse `key = value`.
		key, ok := p.parseBareKey(line)
		if !ok {
			p.skipToEndOfLine()
			continue
		}
		p.skipHorizWS()
		if !p.eof() && p.src[p.pos] == '.' {
			p.addSyntaxErr(line, "dotted keys are forbidden in sheer.toml")
			p.skipToEndOfLine()
			continue
		}
		if p.eof() || p.src[p.pos] != '=' {
			p.addSyntaxErr(line, fmt.Sprintf("expected `=` after key %q in sheer.toml", key))
			p.skipToEndOfLine()
			continue
		}
		p.pos++ // consume '='
		p.skipHorizWS()
		val, ok := p.parseValue(line, true)
		if !ok {
			p.skipToEndOfLine()
			continue
		}
		if !p.expectEndOfLine(line) {
			continue
		}
		if curTable == nil {
			p.addSyntaxErr(line, fmt.Sprintf("top-level key %q outside any [table] header is forbidden in sheer.toml", key))
			continue
		}
		if _, dup := curTable.entries[key]; dup {
			p.addSyntaxErr(line, fmt.Sprintf("duplicate key %q in table `[%s]`", key, curTable.name))
			continue
		}
		curTable.keyOrder = append(curTable.keyOrder, key)
		curTable.entries[key] = val
	}

	if len(p.diags) > 0 {
		cst.SortDiagnostics(p.diags)
		return nil, p.diags
	}

	// Validate closed table whitelist and dispatch sections in deterministic document order.
	m := &Manifest{
		Path:           path,
		LayerByName:    make(map[string]*LayerRule),
		DepByAlias:     make(map[string]*DepSpec),
		OverrideByName: make(map[string]*OverrideSpec),
	}

	var pkgTable *tomlTable
	var depsTable *tomlTable
	var depSubtables []*tomlTable
	var overridesTable *tomlTable
	var overrideSubtables []*tomlTable
	var layerSubtables []*tomlTable

	for _, tbl := range tableOrder {
		switch {
		case len(tbl.segs) == 1 && tbl.segs[0] == "package":
			pkgTable = tbl
		case len(tbl.segs) == 1 && tbl.segs[0] == "dependencies":
			depsTable = tbl
		case len(tbl.segs) == 2 && tbl.segs[0] == "dependencies":
			depSubtables = append(depSubtables, tbl)
		case len(tbl.segs) == 1 && tbl.segs[0] == "overrides":
			overridesTable = tbl
		case len(tbl.segs) == 2 && tbl.segs[0] == "overrides":
			overrideSubtables = append(overrideSubtables, tbl)
		case len(tbl.segs) == 1 && tbl.segs[0] == "layers":
			// P1-12: Dedicated migration diagnostic for legacy flat [layers].
			p.addDiag(tbl.line, "SHR-MANIFEST-LAYER",
				"legacy flat `[layers]` table is not supported; define named `[layers.<name>]` subtables (e.g. `[layers.domain]`) or omit `[layers.*]` for unlayered mode")
		case len(tbl.segs) == 2 && tbl.segs[0] == "layers":
			layerSubtables = append(layerSubtables, tbl)
		default:
			// P0-6: Closed table whitelist rejects all unknown tables fail-closed.
			p.addSyntaxErr(tbl.line, fmt.Sprintf("unknown table `[%s]` in sheer.toml", tbl.name))
		}
	}

	// 1. Validate [package] (required).
	if pkgTable == nil {
		p.addDiag(1, "SHR-MANIFEST-PKG", "missing required `[package]` table in sheer.toml")
	} else {
		for _, k := range pkgTable.keyOrder {
			v := pkgTable.entries[k]
			switch k {
			case "name":
				if v.kind != tomlValString {
					p.addSyntaxErr(v.line, "[package].name must be a string")
				} else {
					m.PackageName = v.str
				}
			case "version":
				if v.kind != tomlValString {
					p.addSyntaxErr(v.line, "[package].version must be a string")
				} else {
					m.Version = v.str
				}
			case "edition":
				if v.kind != tomlValString {
					p.addSyntaxErr(v.line, "[package].edition must be a string")
				} else if v.str != "2026" {
					p.addDiag(v.line, "SHR-MANIFEST-PKG", fmt.Sprintf("unsupported [package].edition %q (expected \"2026\")", v.str))
				} else {
					m.Edition = v.str
				}
			default:
				p.addSyntaxErr(v.line, fmt.Sprintf("unknown key %q in `[package]`", k))
			}
		}
		if m.PackageName == "" {
			if _, hasName := pkgTable.entries["name"]; !hasName {
				p.addDiag(pkgTable.line, "SHR-MANIFEST-PKG", "missing required `[package].name` in sheer.toml")
			} else if pkgTable.entries["name"].kind == tomlValString {
				p.addDiag(pkgTable.entries["name"].line, "SHR-MANIFEST-PKG", "`[package].name` must not be empty")
			}
		} else {
			nameLine := pkgTable.entries["name"].line
			if !isValidPackageName(m.PackageName) {
				p.addDiag(nameLine, "SHR-MANIFEST-PKG",
					fmt.Sprintf("invalid `[package].name` %q (must match ^[a-z](?:[a-z0-9]|[-_][a-z0-9]){0,62}$ and be 1..64 chars)", m.PackageName))
			} else {
				m.CanonicalName = CanonicalPackageNamespace(m.PackageName)
				if IsForbiddenNamespace(m.CanonicalName) {
					p.addDiag(nameLine, "SHR-PKG-NAMESPACE",
						fmt.Sprintf("canonical package namespace %q (from %q) is forbidden", m.CanonicalName, m.PackageName))
				}
			}
		}
	}

	// 2. Validate [dependencies] and [dependencies.<alias>].
	depInlineAliases := make(map[string]int)
	if depsTable != nil {
		for _, alias := range depsTable.keyOrder {
			v := depsTable.entries[alias]
			depInlineAliases[alias] = v.line
			if v.kind != tomlValInlineTable {
				p.addSyntaxErr(v.line, fmt.Sprintf("[dependencies].%s must be an inline table `{ ... }`", alias))
				continue
			}
			if spec, ok := p.parseDepEntry(alias, v.tableKeys, v.tableItems, v.line); ok {
				m.Deps = append(m.Deps, spec)
			}
		}
	}
	for _, sub := range depSubtables {
		alias := sub.segs[1]
		if prevLine, clash := depInlineAliases[alias]; clash {
			p.addSyntaxErr(sub.line, fmt.Sprintf("cannot combine `[dependencies]` entry %q (line %d) with `[dependencies.%s]` subtable", alias, prevLine, alias))
			continue
		}
		if spec, ok := p.parseDepEntry(alias, sub.keyOrder, sub.entries, sub.line); ok {
			m.Deps = append(m.Deps, spec)
		}
	}
	slices.SortFunc(m.Deps, func(a, b DepSpec) int {
		return cmp.Compare(a.Alias, b.Alias)
	})
	for i := range m.Deps {
		m.DepByAlias[m.Deps[i].Alias] = &m.Deps[i]
	}

	// 3. Validate [overrides] and [overrides.<ns>].
	ovInlineNames := make(map[string]int)
	if overridesTable != nil {
		for _, ns := range overridesTable.keyOrder {
			v := overridesTable.entries[ns]
			ovInlineNames[ns] = v.line
			if v.kind != tomlValInlineTable {
				p.addSyntaxErr(v.line, fmt.Sprintf("[overrides].%s must be an inline table `{ ... }`", ns))
				continue
			}
			if spec, ok := p.parseOverrideEntry(ns, v.tableKeys, v.tableItems, v.line); ok {
				m.Overrides = append(m.Overrides, spec)
			}
		}
	}
	for _, sub := range overrideSubtables {
		ns := sub.segs[1]
		if prevLine, clash := ovInlineNames[ns]; clash {
			p.addSyntaxErr(sub.line, fmt.Sprintf("cannot combine `[overrides]` entry %q (line %d) with `[overrides.%s]` subtable", ns, prevLine, ns))
			continue
		}
		if spec, ok := p.parseOverrideEntry(ns, sub.keyOrder, sub.entries, sub.line); ok {
			m.Overrides = append(m.Overrides, spec)
		}
	}
	slices.SortFunc(m.Overrides, func(a, b OverrideSpec) int {
		return cmp.Compare(a.CanonicalName, b.CanonicalName)
	})
	for i := range m.Overrides {
		m.OverrideByName[m.Overrides[i].CanonicalName] = &m.Overrides[i]
	}

	// 4. Validate [layers.<name>] subtables and build canonical topological DAG order.
	rawLayers := make([]*LayerRule, 0, len(layerSubtables))
	rawLayerByName := make(map[string]*LayerRule, len(layerSubtables))

	for _, tbl := range layerSubtables {
		layerName := tbl.segs[1]
		if !isValidManifestIdent(layerName) {
			p.addDiag(tbl.line, "SHR-MANIFEST-LAYER",
				fmt.Sprintf("invalid layer name %q in `[layers.%s]` (must match ^[a-z][a-z0-9_]*$ and be 1..64 chars)", layerName, layerName))
			continue
		}
		rule := &LayerRule{
			Name: layerName,
			Line: tbl.line,
		}
		hasPaths := false
		for _, k := range tbl.keyOrder {
			v := tbl.entries[k]
			switch k {
			case "paths":
				hasPaths = true
				if v.kind != tomlValStringArray {
					p.addSyntaxErr(v.line, fmt.Sprintf("[layers.%s].paths must be a string array", layerName))
				} else {
					rule.Paths = v.arr
					if len(v.arr) == 0 {
						p.addDiag(v.line, "SHR-MANIFEST-LAYER", fmt.Sprintf("[layers.%s].paths must not be empty", layerName))
					}
					for _, pat := range v.arr {
						if !isValidRelativeGlob(pat) {
							p.addDiag(v.line, "SHR-MANIFEST-LAYER",
								fmt.Sprintf("invalid glob pattern %q in `[layers.%s].paths` (must be a non-empty relative slash path without `..` or `\\`)", pat, layerName))
						}
					}
				}
			case "depends_on":
				if v.kind != tomlValStringArray {
					p.addSyntaxErr(v.line, fmt.Sprintf("[layers.%s].depends_on must be a string array", layerName))
				} else {
					rule.DependsOn = v.arr
				}
			case "allow_std":
				if v.kind != tomlValStringArray {
					p.addSyntaxErr(v.line, fmt.Sprintf("[layers.%s].allow_std must be a string array", layerName))
				} else {
					rule.AllowStd = v.arr
					for _, pat := range v.arr {
						if !IsKnownStdNamespacePattern(pat) {
							p.addDiag(v.line, "SHR-MANIFEST-LAYER",
								fmt.Sprintf("unknown standard library pattern %q in `[layers.%s].allow_std`", pat, layerName))
						}
					}
				}
			case "allow_deps":
				if v.kind != tomlValStringArray {
					p.addSyntaxErr(v.line, fmt.Sprintf("[layers.%s].allow_deps must be a string array", layerName))
				} else {
					rule.AllowDeps = v.arr
					for _, depEntry := range v.arr {
						if depEntry == "*" {
							continue
						}
						if _, ok := m.DepByAlias[depEntry]; !ok {
							p.addDiag(v.line, "SHR-MANIFEST-LAYER",
								fmt.Sprintf("undeclared dependency alias %q in `[layers.%s].allow_deps`", depEntry, layerName))
						}
					}
				}
			case "allow_effects":
				if v.kind != tomlValStringArray {
					p.addSyntaxErr(v.line, fmt.Sprintf("[layers.%s].allow_effects must be a string array", layerName))
				} else {
					rule.AllowEffects = v.arr
					for _, effPat := range v.arr {
						if errMsg := validateAllowEffectPattern(m, effPat); errMsg != "" {
							p.addDiag(v.line, "SHR-MANIFEST-LAYER",
								fmt.Sprintf("invalid effect pattern %q in `[layers.%s].allow_effects`: %s", effPat, layerName, errMsg))
						}
					}
				}
			case "allow_effect_decls":
				if v.kind != tomlValBool {
					p.addSyntaxErr(v.line, fmt.Sprintf("[layers.%s].allow_effect_decls must be a boolean", layerName))
				} else {
					rule.AllowEffectDecls = v.bval
					rule.AllowEffectDeclsSet = true
				}
			case "allow_actors":
				if v.kind != tomlValBool {
					p.addSyntaxErr(v.line, fmt.Sprintf("[layers.%s].allow_actors must be a boolean", layerName))
				} else {
					rule.AllowActors = v.bval
				}
			case "allow_main":
				if v.kind != tomlValBool {
					p.addSyntaxErr(v.line, fmt.Sprintf("[layers.%s].allow_main must be a boolean", layerName))
				} else {
					rule.AllowMain = v.bval
				}
			case "public_boundary":
				if v.kind != tomlValBool {
					p.addSyntaxErr(v.line, fmt.Sprintf("[layers.%s].public_boundary must be a boolean", layerName))
				} else {
					rule.PublicBoundary = v.bval
					rule.PublicBoundarySet = true
				}
			default:
				p.addSyntaxErr(v.line, fmt.Sprintf("unknown key %q in `[layers.%s]`", k, layerName))
			}
		}

		if !hasPaths {
			p.addDiag(tbl.line, "SHR-MANIFEST-LAYER", fmt.Sprintf("missing required `paths` in `[layers.%s]`", layerName))
		}

		// P1-2: allow_effect_decls default & validation.
		if !rule.AllowEffectDeclsSet {
			rule.AllowEffectDecls = slices.Contains(rule.AllowEffects, "*") || slices.Contains(rule.AllowEffects, "self.*")
		} else if rule.AllowEffectDecls {
			if !hasNamedEffectPattern(rule.AllowEffects) {
				p.addDiag(tbl.line, "SHR-MANIFEST-LAYER",
					fmt.Sprintf("`[layers.%s]` sets `allow_effect_decls = true` but `allow_effects` contains no named-effect pattern", layerName))
			}
		}

		// P1-3: public_boundary mandatory when allow_main = true.
		if rule.AllowMain && !rule.PublicBoundarySet {
			p.addDiag(tbl.line, "SHR-MANIFEST-LAYER",
				fmt.Sprintf("`[layers.%s]` sets `allow_main = true` and must explicitly specify `public_boundary = true` or `public_boundary = false`", layerName))
		}

		rawLayers = append(rawLayers, rule)
		rawLayerByName[rule.Name] = rule
	}

	// Validate depends_on targets and DAG order via Kahn's algorithm with lexicographic tie-break.
	if len(rawLayers) > 0 {
		allNames := make([]string, 0, len(rawLayers))
		for _, r := range rawLayers {
			allNames = append(allNames, r.Name)
		}
		slices.Sort(allNames)

		inDegree := make(map[string]int, len(rawLayers))
		dependents := make(map[string][]string, len(rawLayers))
		for _, name := range allNames {
			inDegree[name] = 0
		}

		for _, name := range allNames {
			rule := rawLayerByName[name]
			seenDep := make(map[string]bool)
			for _, dep := range rule.DependsOn {
				if dep == rule.Name {
					p.addDiag(rule.Line, "SHR-MANIFEST-LAYER",
						fmt.Sprintf("layer %q cannot depend on itself in `depends_on`", rule.Name))
					continue
				}
				if _, exists := rawLayerByName[dep]; !exists {
					p.addDiag(rule.Line, "SHR-MANIFEST-LAYER",
						fmt.Sprintf("layer %q depends on undefined layer %q", rule.Name, dep))
					continue
				}
				if seenDep[dep] {
					continue
				}
				seenDep[dep] = true
				inDegree[rule.Name]++
				dependents[dep] = append(dependents[dep], rule.Name)
			}
		}

		for _, name := range allNames {
			slices.Sort(dependents[name])
		}

		var ready []string
		for _, name := range allNames {
			if inDegree[name] == 0 {
				ready = append(ready, name)
			}
		}
		slices.Sort(ready)

		var topo []*LayerRule
		for len(ready) > 0 {
			curr := ready[0]
			ready = ready[1:]
			topo = append(topo, rawLayerByName[curr])
			for _, next := range dependents[curr] {
				inDegree[next]--
				if inDegree[next] == 0 {
					ready = append(ready, next)
					slices.Sort(ready)
				}
			}
		}

		if len(topo) < len(allNames) {
			var cycleNames []string
			for _, name := range allNames {
				if inDegree[name] > 0 {
					cycleNames = append(cycleNames, name)
				}
			}
			firstLine := rawLayerByName[cycleNames[0]].Line
			p.addDiag(firstLine, "SHR-MANIFEST-LAYER",
				fmt.Sprintf("cyclic layer dependencies detected involving: %s", strings.Join(cycleNames, ", ")))
		} else {
			m.Layers = topo
			m.Layered = true
			for _, r := range topo {
				m.LayerByName[r.Name] = r
			}
		}
	}

	if len(p.diags) > 0 {
		cst.SortDiagnostics(p.diags)
		return nil, p.diags
	}
	return m, nil
}

func (p *manifestParser) parseDepEntry(alias string, keyOrder []string, entries map[string]tomlValue, line int) (DepSpec, bool) {
	spec := DepSpec{Alias: alias, Line: line}
	ok := true
	if !isValidManifestIdent(alias) {
		p.addDiag(line, "SHR-MANIFEST-DEP",
			fmt.Sprintf("invalid dependency alias %q (must match ^[a-z][a-z0-9_]*$ and be 1..64 chars)", alias))
		ok = false
	} else if IsForbiddenNamespace(alias) {
		p.addDiag(line, "SHR-PKG-NAMESPACE",
			fmt.Sprintf("dependency alias %q is a forbidden namespace", alias))
		ok = false
	}

	var hasPath, hasGit, hasTag, hasRev, hasSubdir, hasPackage bool
	for _, k := range keyOrder {
		v := entries[k]
		switch k {
		case "path":
			if v.kind != tomlValString {
				p.addSyntaxErr(v.line, fmt.Sprintf("[dependencies.%s].path must be a string", alias))
				ok = false
			} else {
				hasPath = true
				spec.Path = v.str
			}
		case "git":
			if v.kind != tomlValString {
				p.addSyntaxErr(v.line, fmt.Sprintf("[dependencies.%s].git must be a string", alias))
				ok = false
			} else {
				hasGit = true
				spec.Git = v.str
			}
		case "tag":
			if v.kind != tomlValString {
				p.addSyntaxErr(v.line, fmt.Sprintf("[dependencies.%s].tag must be a string", alias))
				ok = false
			} else {
				hasTag = true
				spec.Tag = v.str
			}
		case "rev":
			if v.kind != tomlValString {
				p.addSyntaxErr(v.line, fmt.Sprintf("[dependencies.%s].rev must be a string", alias))
				ok = false
			} else {
				hasRev = true
				spec.Rev = v.str
			}
		case "subdir":
			if v.kind != tomlValString {
				p.addSyntaxErr(v.line, fmt.Sprintf("[dependencies.%s].subdir must be a string", alias))
				ok = false
			} else {
				hasSubdir = true
				spec.Subdir = v.str
			}
		case "package":
			if v.kind != tomlValString {
				p.addSyntaxErr(v.line, fmt.Sprintf("[dependencies.%s].package must be a string", alias))
				ok = false
			} else {
				hasPackage = true
				spec.Package = v.str
			}
		case "branch":
			p.addDiag(v.line, "SHR-MANIFEST-DEP",
				fmt.Sprintf("`branch` is forbidden in `[dependencies.%s]`; pin an immutable `tag` or 40-hex `rev`", alias))
			ok = false
		default:
			p.addSyntaxErr(v.line, fmt.Sprintf("unknown key %q in `[dependencies.%s]`", k, alias))
			ok = false
		}
	}

	if hasPath == hasGit {
		p.addDiag(line, "SHR-MANIFEST-DEP",
			fmt.Sprintf("dependency %q must specify exactly one of `path` or `git`", alias))
		ok = false
	} else if hasPath {
		spec.Source = "path"
		if spec.Path == "" {
			p.addDiag(line, "SHR-MANIFEST-DEP", fmt.Sprintf("[dependencies.%s].path must not be empty", alias))
			ok = false
		}
		if hasTag || hasRev || hasSubdir {
			p.addDiag(line, "SHR-MANIFEST-DEP",
				fmt.Sprintf("`path` dependency %q cannot specify `tag`, `rev`, or `subdir`", alias))
			ok = false
		}
	} else {
		spec.Source = "git"
		if spec.Git == "" {
			p.addDiag(line, "SHR-MANIFEST-DEP", fmt.Sprintf("[dependencies.%s].git must not be empty", alias))
			ok = false
		}
		if hasTag == hasRev {
			p.addDiag(line, "SHR-MANIFEST-DEP",
				fmt.Sprintf("`git` dependency %q must specify exactly one of `tag` or 40-hex lowercase `rev`", alias))
			ok = false
		} else if hasTag && spec.Tag == "" {
			p.addDiag(line, "SHR-MANIFEST-DEP", fmt.Sprintf("[dependencies.%s].tag must not be empty", alias))
			ok = false
		} else if hasRev && !isHex40Lower(spec.Rev) {
			p.addDiag(line, "SHR-MANIFEST-DEP",
				fmt.Sprintf("[dependencies.%s].rev %q must be a 40-character lowercase hexadecimal commit SHA", alias, spec.Rev))
			ok = false
		}
		if hasSubdir && !isValidRelativeSubdir(spec.Subdir) {
			p.addDiag(line, "SHR-MANIFEST-DEP",
				fmt.Sprintf("[dependencies.%s].subdir %q must be a non-empty relative slash path without `.` or `..`", alias, spec.Subdir))
			ok = false
		}
	}

	if hasPackage {
		if !isValidPackageName(spec.Package) {
			p.addDiag(line, "SHR-MANIFEST-DEP",
				fmt.Sprintf("invalid `[dependencies.%s].package` %q", alias, spec.Package))
			ok = false
		} else if IsForbiddenNamespace(CanonicalPackageNamespace(spec.Package)) {
			p.addDiag(line, "SHR-PKG-NAMESPACE",
				fmt.Sprintf("canonical namespace of `[dependencies.%s].package` (%q) is forbidden", alias, spec.Package))
			ok = false
		}
	}

	return spec, ok
}

func (p *manifestParser) parseOverrideEntry(ns string, keyOrder []string, entries map[string]tomlValue, line int) (OverrideSpec, bool) {
	spec := OverrideSpec{CanonicalName: ns, Line: line}
	ok := true
	if !isValidManifestIdent(ns) {
		p.addDiag(line, "SHR-MANIFEST-DEP",
			fmt.Sprintf("invalid override namespace %q (must match ^[a-z][a-z0-9_]*$ and be 1..64 chars)", ns))
		ok = false
	} else if IsForbiddenNamespace(ns) {
		p.addDiag(line, "SHR-PKG-NAMESPACE",
			fmt.Sprintf("override namespace %q is a forbidden namespace", ns))
		ok = false
	}

	var hasPath, hasGit, hasTag, hasRev, hasSubdir bool
	for _, k := range keyOrder {
		v := entries[k]
		switch k {
		case "path":
			if v.kind != tomlValString {
				p.addSyntaxErr(v.line, fmt.Sprintf("[overrides.%s].path must be a string", ns))
				ok = false
			} else {
				hasPath = true
				spec.Path = v.str
			}
		case "git":
			if v.kind != tomlValString {
				p.addSyntaxErr(v.line, fmt.Sprintf("[overrides.%s].git must be a string", ns))
				ok = false
			} else {
				hasGit = true
				spec.Git = v.str
			}
		case "tag":
			if v.kind != tomlValString {
				p.addSyntaxErr(v.line, fmt.Sprintf("[overrides.%s].tag must be a string", ns))
				ok = false
			} else {
				hasTag = true
				spec.Tag = v.str
			}
		case "rev":
			if v.kind != tomlValString {
				p.addSyntaxErr(v.line, fmt.Sprintf("[overrides.%s].rev must be a string", ns))
				ok = false
			} else {
				hasRev = true
				spec.Rev = v.str
			}
		case "subdir":
			if v.kind != tomlValString {
				p.addSyntaxErr(v.line, fmt.Sprintf("[overrides.%s].subdir must be a string", ns))
				ok = false
			} else {
				hasSubdir = true
				spec.Subdir = v.str
			}
		case "branch":
			p.addDiag(v.line, "SHR-MANIFEST-DEP",
				fmt.Sprintf("`branch` is forbidden in `[overrides.%s]`; pin an immutable `tag` or 40-hex `rev`", ns))
			ok = false
		default:
			// `package` and any other key are forbidden in [overrides].
			p.addSyntaxErr(v.line, fmt.Sprintf("unknown key %q in `[overrides.%s]`", k, ns))
			ok = false
		}
	}

	if hasPath == hasGit {
		p.addDiag(line, "SHR-MANIFEST-DEP",
			fmt.Sprintf("override %q must specify exactly one of `path` or `git`", ns))
		ok = false
	} else if hasPath {
		spec.Source = "path"
		if spec.Path == "" {
			p.addDiag(line, "SHR-MANIFEST-DEP", fmt.Sprintf("[overrides.%s].path must not be empty", ns))
			ok = false
		}
		if hasTag || hasRev || hasSubdir {
			p.addDiag(line, "SHR-MANIFEST-DEP",
				fmt.Sprintf("`path` override %q cannot specify `tag`, `rev`, or `subdir`", ns))
			ok = false
		}
	} else {
		spec.Source = "git"
		if spec.Git == "" {
			p.addDiag(line, "SHR-MANIFEST-DEP", fmt.Sprintf("[overrides.%s].git must not be empty", ns))
			ok = false
		}
		if hasTag == hasRev {
			p.addDiag(line, "SHR-MANIFEST-DEP",
				fmt.Sprintf("`git` override %q must specify exactly one of `tag` or 40-hex lowercase `rev`", ns))
			ok = false
		} else if hasTag && spec.Tag == "" {
			p.addDiag(line, "SHR-MANIFEST-DEP", fmt.Sprintf("[overrides.%s].tag must not be empty", ns))
			ok = false
		} else if hasRev && !isHex40Lower(spec.Rev) {
			p.addDiag(line, "SHR-MANIFEST-DEP",
				fmt.Sprintf("[overrides.%s].rev %q must be a 40-character lowercase hexadecimal commit SHA", ns, spec.Rev))
			ok = false
		}
		if hasSubdir && !isValidRelativeSubdir(spec.Subdir) {
			p.addDiag(line, "SHR-MANIFEST-DEP",
				fmt.Sprintf("[overrides.%s].subdir %q must be a non-empty relative slash path without `.` or `..`", ns, spec.Subdir))
			ok = false
		}
	}

	return spec, ok
}

func isValidEffectSubPattern(rest string) bool {
	if rest == "" {
		return false
	}
	if rest == "*" {
		return true
	}
	segs := strings.Split(rest, ".")
	for i, seg := range segs {
		if seg == "" {
			return false
		}
		if seg == "*" {
			if i != len(segs)-1 {
				return false
			}
			continue
		}
		if strings.Contains(seg, "*") {
			return false
		}
		for j := 0; j < len(seg); j++ {
			c := seg[j]
			isOK := (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c == '_'
			if !isOK {
				return false
			}
		}
	}
	return true
}

func validateAllowEffectPattern(m *Manifest, pat string) string {
	switch pat {
	case "*", "suspends", "stateful", "self.*":
		return ""
	}
	if strings.HasPrefix(pat, "self.") {
		rest := strings.TrimPrefix(pat, "self.")
		if !isValidEffectSubPattern(rest) {
			return "malformed `self.<pattern>`"
		}
		return ""
	}
	if strings.HasPrefix(pat, "std.") {
		if !IsKnownStdEffectPattern(pat) {
			return "unknown standard library effect pattern"
		}
		return ""
	}
	dot := strings.IndexByte(pat, '.')
	if dot <= 0 {
		return "must be `*`, `suspends`, `stateful`, `self.<pat>`, `std.<pat>`, or `<dep_alias>.<pat>`"
	}
	prefix := pat[:dot]
	rest := pat[dot+1:]
	if !isValidEffectSubPattern(rest) {
		return "malformed dependency effect pattern"
	}
	if m == nil || m.DepByAlias[prefix] == nil {
		return fmt.Sprintf("dependency alias %q is not declared in `[dependencies]`", prefix)
	}
	return ""
}

func hasNamedEffectPattern(patterns []string) bool {
	for _, pat := range patterns {
		if pat != "suspends" && pat != "stateful" {
			return true
		}
	}
	return false
}

// -----------------------------------------------------------------------------
// Glob & File Classification
// -----------------------------------------------------------------------------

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

// ClassifyFile assigns a production source relPath to a single layer name in m.Layers.
// When m == nil || !m.Layered (unlayered mode), returns ("", nil).
// When m.Layered, matching 0 or >1 layers emits a SHR-MANIFEST-LAYER diagnostic.
func (m *Manifest) ClassifyFile(relPath string) (string, []cst.Diagnostic) {
	if m == nil || !m.Layered {
		return "", nil
	}
	normPath := normalizeGlobPath(relPath)

	var matched []string
	for _, rule := range m.Layers {
		if rule != nil && matchAnyGlob(rule.Paths, normPath) {
			matched = append(matched, rule.Name)
		}
	}

	if len(matched) == 0 {
		return "", []cst.Diagnostic{{
			Code:     "SHR-MANIFEST-LAYER",
			Severity: cst.SeverityError,
			File:     normPath,
			Span:     cst.Span{Start: cst.Pos{Line: 1, Column: 1}, End: cst.Pos{Line: 1, Column: 1}},
			Message:  "file does not match any [layers.<name>] pattern in sheer.toml",
		}}
	}
	if len(matched) > 1 {
		return "", []cst.Diagnostic{{
			Code:     "SHR-MANIFEST-LAYER",
			Severity: cst.SeverityError,
			File:     normPath,
			Span:     cst.Span{Start: cst.Pos{Line: 1, Column: 1}, End: cst.Pos{Line: 1, Column: 1}},
			Message:  fmt.Sprintf("file matches multiple [layers.<name>] patterns in sheer.toml (%s)", strings.Join(matched, ", ")),
		}}
	}
	return matched[0], nil
}

// ClassifyTestFile assigns a test file relPath (*_test.sheer) to a layer name if it
// matches one layer; 0 matches returns ("", nil), and >1 matches emits SHR-MANIFEST-LAYER.
func (m *Manifest) ClassifyTestFile(relPath string) (string, []cst.Diagnostic) {
	if m == nil || !m.Layered {
		return "", nil
	}
	normPath := normalizeGlobPath(relPath)

	var matched []string
	for _, rule := range m.Layers {
		if rule != nil && matchAnyGlob(rule.Paths, normPath) {
			matched = append(matched, rule.Name)
		}
	}

	if len(matched) == 0 {
		return "", nil
	}
	if len(matched) > 1 {
		return "", []cst.Diagnostic{{
			Code:     "SHR-MANIFEST-LAYER",
			Severity: cst.SeverityError,
			File:     normPath,
			Span:     cst.Span{Start: cst.Pos{Line: 1, Column: 1}, End: cst.Pos{Line: 1, Column: 1}},
			Message:  fmt.Sprintf("test file matches multiple [layers.<name>] patterns in sheer.toml (%s)", strings.Join(matched, ", ")),
		}}
	}
	return matched[0], nil
}
