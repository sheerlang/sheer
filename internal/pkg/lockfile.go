package pkg

import (
	"bytes"
	"cmp"
	"fmt"
	"slices"
	"strconv"
	"strings"
	"unicode/utf8"

	"github.com/sheerlang/sheer/internal/sir"
)

// LockFileVersion is the current sheer.lock schema version.
const LockFileVersion = 1

// LockFile represents a parsed conditional sheer.lock v1 file.
type LockFile struct {
	Version  int
	Packages []LockedPackage
}

// LockedPackage represents a single [[package]] entry in sheer.lock v1.
type LockedPackage struct {
	Name          string   // canonical <ns>
	Source        string   // "git"
	URL           string   // canonical git URL
	Subdir        string   // normalized subdir inside git repo ("" if repo root)
	RequestedRefs []string // sorted: "tag:<t>", "rev:<sha40>", "override:tag:<t>", "override:rev:<sha40>"
	ViaParent     string   // C5: canonical <ns> of parent git package when derived via path-in-git
	ViaPath       string   // C5: normalized relative path from parent git package
	Rev           string   // 40-char lowercase hex commit SHA
	ContentHash   string   // "sha256:<64-hex>"
	Dependencies  []string // sorted canonical <ns>
}

// FormatLockFile serializes lf into canonical, deterministic LF-only TOML v1.0
// sorted by package Name.
func FormatLockFile(lf *LockFile) []byte {
	version := LockFileVersion
	if lf != nil && lf.Version > 0 {
		version = lf.Version
	}
	pkgs := canonicalizeLockedPackages(lf)

	var b strings.Builder
	b.WriteString("version = ")
	b.WriteString(strconv.Itoa(version))
	b.WriteByte('\n')

	for _, p := range pkgs {
		b.WriteString("\n[[package]]\n")
		writeTOMLKVString(&b, "name", p.Name)
		writeTOMLKVString(&b, "source", p.Source)
		writeTOMLKVString(&b, "url", p.URL)
		writeTOMLKVString(&b, "subdir", p.Subdir)
		if len(p.RequestedRefs) > 0 {
			writeTOMLKVStringArray(&b, "requested_refs", p.RequestedRefs)
		}
		if p.ViaParent != "" {
			writeTOMLKVString(&b, "via_parent", p.ViaParent)
			writeTOMLKVString(&b, "via_path", p.ViaPath)
		}
		writeTOMLKVString(&b, "rev", p.Rev)
		writeTOMLKVString(&b, "content_hash", p.ContentHash)
		writeTOMLKVStringArray(&b, "dependencies", p.Dependencies)
	}
	return []byte(b.String())
}

func writeTOMLKVString(b *strings.Builder, key, val string) {
	b.WriteString(key)
	b.WriteString(" = ")
	b.WriteString(quoteTOMLString(val))
	b.WriteByte('\n')
}

func writeTOMLKVStringArray(b *strings.Builder, key string, items []string) {
	b.WriteString(key)
	b.WriteString(" = [")
	for i, item := range items {
		if i > 0 {
			b.WriteString(", ")
		}
		b.WriteString(quoteTOMLString(item))
	}
	b.WriteString("]\n")
}

func quoteTOMLString(s string) string {
	var b strings.Builder
	b.WriteByte('"')
	for i := 0; i < len(s); i++ {
		c := s[i]
		switch c {
		case '"':
			b.WriteString(`\"`)
		case '\\':
			b.WriteString(`\\`)
		case '\b':
			b.WriteString(`\b`)
		case '\t':
			b.WriteString(`\t`)
		case '\n':
			b.WriteString(`\n`)
		case '\f':
			b.WriteString(`\f`)
		case '\r':
			b.WriteString(`\r`)
		default:
			if c < 0x20 || c == 0x7F {
				fmt.Fprintf(&b, `\u%04X`, c)
			} else {
				b.WriteByte(c)
			}
		}
	}
	b.WriteByte('"')
	return b.String()
}

func canonicalizeLockedPackages(lf *LockFile) []LockedPackage {
	if lf == nil || len(lf.Packages) == 0 {
		return nil
	}
	out := make([]LockedPackage, len(lf.Packages))
	for i, p := range lf.Packages {
		cp := p
		cp.RequestedRefs = dedupSortedStrings(p.RequestedRefs)
		cp.Dependencies = dedupSortedStrings(p.Dependencies)
		out[i] = cp
	}
	slices.SortFunc(out, func(a, b LockedPackage) int {
		return cmp.Compare(a.Name, b.Name)
	})
	return out
}

func dedupSortedStrings(in []string) []string {
	if len(in) == 0 {
		return nil
	}
	cp := slices.Clone(in)
	slices.Sort(cp)
	return slices.Compact(cp)
}

// EqualLockFiles performs semantic equality comparison of two LockFiles (C4),
// ignoring whitespace/CRLF/entry-order differences.
func EqualLockFiles(a, b *LockFile) bool {
	if a == nil && b == nil {
		return true
	}
	if a == nil || b == nil {
		return false
	}
	if a.Version != b.Version {
		return false
	}
	pa := canonicalizeLockedPackages(a)
	pb := canonicalizeLockedPackages(b)
	if len(pa) != len(pb) {
		return false
	}
	for i := range pa {
		x, y := pa[i], pb[i]
		if x.Name != y.Name ||
			x.Source != y.Source ||
			x.URL != y.URL ||
			x.Subdir != y.Subdir ||
			x.ViaParent != y.ViaParent ||
			x.ViaPath != y.ViaPath ||
			x.Rev != y.Rev ||
			x.ContentHash != y.ContentHash {
			return false
		}
		if !slices.Equal(x.RequestedRefs, y.RequestedRefs) {
			return false
		}
		if !slices.Equal(x.Dependencies, y.Dependencies) {
			return false
		}
	}
	return true
}

// -----------------------------------------------------------------------------
// Strict TOML v1.0 Subset Parser for sheer.lock v1
// -----------------------------------------------------------------------------

type lockParser struct {
	path string
	src  string
	pos  int
	line int
}

func (p *lockParser) eof() bool { return p.pos >= len(p.src) }

func (p *lockParser) skipHorizWS() {
	for !p.eof() && (p.src[p.pos] == ' ' || p.src[p.pos] == '\t') {
		p.pos++
	}
}

func (p *lockParser) skipWSAndComments() {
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

func (p *lockParser) expectEOL(line int) error {
	p.skipHorizWS()
	if p.eof() {
		return nil
	}
	if p.src[p.pos] == '#' {
		for !p.eof() && p.src[p.pos] != '\n' {
			p.pos++
		}
	}
	if p.eof() {
		return nil
	}
	if p.src[p.pos] == '\n' {
		p.pos++
		p.line++
		return nil
	}
	return NewErrorAt(CodeManifestSyntax, p.path, line, fmt.Sprintf("unexpected trailing tokens in sheer.lock near %q", lockSnippet(p.src[p.pos:])))
}

func lockSnippet(s string) string {
	if idx := strings.IndexByte(s, '\n'); idx >= 0 {
		s = s[:idx]
	}
	if len(s) > 32 {
		return s[:32] + "..."
	}
	return s
}

func (p *lockParser) parseBareKey(line int) (string, error) {
	if p.eof() {
		return "", NewErrorAt(CodeManifestSyntax, p.path, line, "expected key in sheer.lock")
	}
	if p.src[p.pos] == '"' || p.src[p.pos] == '\'' {
		return "", NewErrorAt(CodeManifestSyntax, p.path, line, "quoted keys are forbidden in sheer.lock")
	}
	start := p.pos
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
		return "", NewErrorAt(CodeManifestSyntax, p.path, line, fmt.Sprintf("invalid key in sheer.lock near %q", lockSnippet(p.src[p.pos:])))
	}
	return key, nil
}

func (p *lockParser) parseBasicString(line int) (string, error) {
	if p.eof() || p.src[p.pos] != '"' {
		return "", NewErrorAt(CodeManifestSyntax, p.path, line, "expected string literal in sheer.lock")
	}
	if p.pos+2 < len(p.src) && p.src[p.pos+1] == '"' && p.src[p.pos+2] == '"' {
		return "", NewErrorAt(CodeManifestSyntax, p.path, line, "multiline strings are not supported in sheer.lock")
	}
	p.pos++
	var b strings.Builder
	for !p.eof() {
		c := p.src[p.pos]
		if c == '\n' {
			return "", NewErrorAt(CodeManifestSyntax, p.path, line, "unterminated string literal in sheer.lock")
		}
		if c == '"' {
			p.pos++
			return b.String(), nil
		}
		if c == '\\' {
			p.pos++
			if p.eof() || p.src[p.pos] == '\n' {
				return "", NewErrorAt(CodeManifestSyntax, p.path, line, "unterminated escape sequence in sheer.lock")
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
				r, err := p.parseUnicodeEscape(4, line)
				if err != nil {
					return "", err
				}
				b.WriteRune(r)
			case 'U':
				r, err := p.parseUnicodeEscape(8, line)
				if err != nil {
					return "", err
				}
				b.WriteRune(r)
			default:
				return "", NewErrorAt(CodeManifestSyntax, p.path, line, fmt.Sprintf("invalid escape sequence `\\%c` in sheer.lock", esc))
			}
			continue
		}
		b.WriteByte(c)
		p.pos++
	}
	return "", NewErrorAt(CodeManifestSyntax, p.path, line, "unterminated string literal in sheer.lock")
}

func (p *lockParser) parseUnicodeEscape(digits, line int) (rune, error) {
	if p.pos+digits > len(p.src) {
		return 0, NewErrorAt(CodeManifestSyntax, p.path, line, "truncated unicode escape in sheer.lock")
	}
	hexStr := p.src[p.pos : p.pos+digits]
	for i := 0; i < digits; i++ {
		if _, ok := fromHexNibble(hexStr[i]); !ok {
			return 0, NewErrorAt(CodeManifestSyntax, p.path, line, fmt.Sprintf("invalid hex digit %q in unicode escape", hexStr[i]))
		}
	}
	val, err := strconv.ParseUint(hexStr, 16, 32)
	if err != nil || val > 0x10FFFF || (val >= 0xD800 && val <= 0xDFFF) {
		return 0, NewErrorAt(CodeManifestSyntax, p.path, line, fmt.Sprintf("invalid unicode scalar `\\u%s`", hexStr))
	}
	p.pos += digits
	return rune(val), nil
}

func (p *lockParser) parseStringArray(line int) ([]string, error) {
	if p.eof() || p.src[p.pos] != '[' {
		return nil, NewErrorAt(CodeManifestSyntax, p.path, line, "expected string array in sheer.lock")
	}
	p.pos++
	out := []string{}
	p.skipWSAndComments()
	if !p.eof() && p.src[p.pos] == ']' {
		p.pos++
		return out, nil
	}
	for {
		p.skipWSAndComments()
		if p.eof() {
			return nil, NewErrorAt(CodeManifestSyntax, p.path, line, "unterminated array literal in sheer.lock")
		}
		if p.src[p.pos] == ']' {
			p.pos++
			return out, nil
		}
		if p.src[p.pos] != '"' {
			return nil, NewErrorAt(CodeManifestSyntax, p.path, p.line, fmt.Sprintf("expected string element in array near %q", lockSnippet(p.src[p.pos:])))
		}
		elem, err := p.parseBasicString(p.line)
		if err != nil {
			return nil, err
		}
		out = append(out, elem)

		p.skipWSAndComments()
		if p.eof() {
			return nil, NewErrorAt(CodeManifestSyntax, p.path, line, "unterminated array literal in sheer.lock")
		}
		if p.src[p.pos] == ',' {
			p.pos++
			continue
		}
		if p.src[p.pos] == ']' {
			p.pos++
			return out, nil
		}
		return nil, NewErrorAt(CodeManifestSyntax, p.path, p.line, fmt.Sprintf("expected ',' or ']' in array near %q", lockSnippet(p.src[p.pos:])))
	}
}

func (p *lockParser) parseInt(line int) (int, error) {
	start := p.pos
	for !p.eof() && p.src[p.pos] >= '0' && p.src[p.pos] <= '9' {
		p.pos++
	}
	if p.pos == start {
		return 0, NewErrorAt(CodeManifestSyntax, p.path, line, fmt.Sprintf("expected integer near %q", lockSnippet(p.src[p.pos:])))
	}
	n, err := strconv.Atoi(p.src[start:p.pos])
	if err != nil {
		return 0, NewErrorAt(CodeManifestSyntax, p.path, line, fmt.Sprintf("invalid integer %q in sheer.lock", p.src[start:p.pos]))
	}
	return n, nil
}

func isValidContentHash(h string) bool {
	if !strings.HasPrefix(h, "sha256:") {
		return false
	}
	hexPart := strings.TrimPrefix(h, "sha256:")
	if len(hexPart) != 64 {
		return false
	}
	for i := 0; i < 64; i++ {
		c := hexPart[i]
		if !((c >= '0' && c <= '9') || (c >= 'a' && c <= 'f')) {
			return false
		}
	}
	return true
}

func isValidCanonicalIdent(s string) bool {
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
	return !sir.IsForbiddenNamespace(s)
}

// ParseLockFileBytes parses and strictly validates a sheer.lock v1 file.
// Accepts both LF and CRLF line endings (C4) and rejects bare '\r', BOM,
// unknown tables, unknown keys, duplicate keys, or duplicate packages.
func ParseLockFileBytes(path string, raw []byte) (*LockFile, error) {
	if len(raw) >= 3 && raw[0] == 0xEF && raw[1] == 0xBB && raw[2] == 0xBF {
		return nil, NewErrorAt(CodeManifestSyntax, path, 1, "UTF-8 BOM is forbidden in sheer.lock")
	}
	if !utf8.Valid(raw) {
		return nil, NewErrorAt(CodeManifestSyntax, path, 1, "sheer.lock must be valid UTF-8")
	}
	if bytes.IndexByte(raw, 0x00) >= 0 {
		return nil, NewErrorAt(CodeManifestSyntax, path, 1, "NUL byte is forbidden in sheer.lock")
	}
	scanLine := 1
	for i := 0; i < len(raw); i++ {
		b := raw[i]
		if b == '\n' {
			scanLine++
			continue
		}
		if b == '\r' {
			if i+1 >= len(raw) || raw[i+1] != '\n' {
				return nil, NewErrorAt(CodeManifestSyntax, path, scanLine, "bare carriage return (`\\r`) is forbidden in sheer.lock")
			}
			continue
		}
		if (b >= 0x01 && b <= 0x08) || (b >= 0x0B && b <= 0x0C) || (b >= 0x0E && b <= 0x1F) || b == 0x7F {
			return nil, NewErrorAt(CodeManifestSyntax, path, scanLine, fmt.Sprintf("ASCII control character 0x%02X is forbidden in sheer.lock", b))
		}
	}

	p := &lockParser{
		path: path,
		src:  strings.ReplaceAll(string(raw), "\r\n", "\n"),
		line: 1,
	}

	lf := &LockFile{}
	hasVersion := false
	inPackage := false
	var curPkg *LockedPackage
	var curSeen map[string]bool
	var curLine int

	pkgNamesSeen := make(map[string]int)

	finalizePkg := func() error {
		if curPkg == nil {
			return nil
		}
		if curPkg.Name == "" {
			return NewErrorAt(CodeManifestSyntax, path, curLine, "missing required `name` in [[package]]")
		}
		if !isValidCanonicalIdent(curPkg.Name) {
			return NewErrorAt(CodeManifestSyntax, path, curLine, fmt.Sprintf("invalid package name %q in [[package]]", curPkg.Name))
		}
		if prevLine, dup := pkgNamesSeen[curPkg.Name]; dup {
			return NewErrorAt(CodeManifestSyntax, path, curLine, fmt.Sprintf("duplicate [[package]] entry %q (first on line %d)", curPkg.Name, prevLine))
		}
		pkgNamesSeen[curPkg.Name] = curLine

		if curPkg.Source != "git" {
			return NewErrorAt(CodeManifestSyntax, path, curLine, fmt.Sprintf("invalid [[package]].source %q for %q (expected \"git\")", curPkg.Source, curPkg.Name))
		}
		canonURL, _, _, err := ValidateGitURL(curPkg.URL)
		if err != nil {
			return NewErrorAt(CodePkgURL, path, curLine, fmt.Sprintf("invalid [[package]].url %q for %q: %v", curPkg.URL, curPkg.Name, err))
		}
		curPkg.URL = canonURL

		if curPkg.Subdir != "" {
			if err := ValidateSubdir(curPkg.Subdir); err != nil {
				return NewErrorAt(CodeManifestSyntax, path, curLine, fmt.Sprintf("invalid [[package]].subdir %q for %q: %v", curPkg.Subdir, curPkg.Name, err))
			}
		}
		if err := ValidateGitRev(curPkg.Rev); err != nil {
			return NewErrorAt(CodeManifestSyntax, path, curLine, fmt.Sprintf("invalid [[package]].rev %q for %q", curPkg.Rev, curPkg.Name))
		}
		if !isValidContentHash(curPkg.ContentHash) {
			return NewErrorAt(CodeManifestSyntax, path, curLine, fmt.Sprintf("invalid [[package]].content_hash %q for %q (expected sha256:<64-hex>)", curPkg.ContentHash, curPkg.Name))
		}
		if (curPkg.ViaParent == "") != (curPkg.ViaPath == "") {
			return NewErrorAt(CodeManifestSyntax, path, curLine, fmt.Sprintf("[[package]] %q must set both `via_parent` and `via_path` together", curPkg.Name))
		}
		if curPkg.ViaParent != "" {
			if !isValidCanonicalIdent(curPkg.ViaParent) {
				return NewErrorAt(CodeManifestSyntax, path, curLine, fmt.Sprintf("invalid `via_parent` %q in [[package]] %q", curPkg.ViaParent, curPkg.Name))
			}
			if err := ValidateRelativePath(curPkg.ViaPath); err != nil {
				return NewErrorAt(CodeManifestSyntax, path, curLine, fmt.Sprintf("invalid `via_path` %q in [[package]] %q: %v", curPkg.ViaPath, curPkg.Name, err))
			}
		}
		if len(curPkg.RequestedRefs) == 0 && curPkg.ViaParent == "" {
			return NewErrorAt(CodeManifestSyntax, path, curLine, fmt.Sprintf("[[package]] %q must specify `requested_refs` or `via_parent`/`via_path`", curPkg.Name))
		}
		for _, dep := range curPkg.Dependencies {
			if !isValidCanonicalIdent(dep) {
				return NewErrorAt(CodeManifestSyntax, path, curLine, fmt.Sprintf("invalid dependency %q in [[package]] %q", dep, curPkg.Name))
			}
		}

		curPkg.RequestedRefs = dedupSortedStrings(curPkg.RequestedRefs)
		curPkg.Dependencies = dedupSortedStrings(curPkg.Dependencies)
		lf.Packages = append(lf.Packages, *curPkg)
		curPkg = nil
		curSeen = nil
		return nil
	}

	for !p.eof() {
		p.skipWSAndComments()
		if p.eof() {
			break
		}
		line := p.line
		if p.src[p.pos] == '[' {
			if p.pos+1 < len(p.src) && p.src[p.pos+1] == '[' {
				// Array-of-tables header `[[package]]`.
				p.pos += 2
				start := p.pos
				for !p.eof() && p.src[p.pos] != ']' && p.src[p.pos] != '\n' {
					p.pos++
				}
				if p.pos+1 >= len(p.src) || p.src[p.pos] != ']' || p.src[p.pos+1] != ']' {
					return nil, NewErrorAt(CodeManifestSyntax, path, line, "unterminated `[[...]]` header in sheer.lock")
				}
				header := strings.TrimSpace(p.src[start:p.pos])
				p.pos += 2
				if err := p.expectEOL(line); err != nil {
					return nil, err
				}
				if header != "package" {
					return nil, NewErrorAt(CodeManifestSyntax, path, line, fmt.Sprintf("unknown table `[[%s]]` in sheer.lock (only `[[package]]` is allowed)", header))
				}
				if err := finalizePkg(); err != nil {
					return nil, err
				}
				inPackage = true
				curPkg = &LockedPackage{}
				curSeen = make(map[string]bool)
				curLine = line
				continue
			}
			return nil, NewErrorAt(CodeManifestSyntax, path, line, "unexpected `[table]` header in sheer.lock (only `[[package]]` is allowed)")
		}

		key, err := p.parseBareKey(line)
		if err != nil {
			return nil, err
		}
		p.skipHorizWS()
		if !p.eof() && p.src[p.pos] == '.' {
			return nil, NewErrorAt(CodeManifestSyntax, path, line, "dotted keys are forbidden in sheer.lock")
		}
		if p.eof() || p.src[p.pos] != '=' {
			return nil, NewErrorAt(CodeManifestSyntax, path, line, fmt.Sprintf("expected '=' after key %q in sheer.lock", key))
		}
		p.pos++
		p.skipHorizWS()

		if !inPackage {
			if key != "version" {
				return nil, NewErrorAt(CodeManifestSyntax, path, line, fmt.Sprintf("unknown top-level key %q in sheer.lock", key))
			}
			if hasVersion {
				return nil, NewErrorAt(CodeManifestSyntax, path, line, "duplicate `version` key in sheer.lock")
			}
			ver, err := p.parseInt(line)
			if err != nil {
				return nil, err
			}
			if err := p.expectEOL(line); err != nil {
				return nil, err
			}
			if ver != LockFileVersion {
				return nil, NewErrorAt(CodeManifestSyntax, path, line, fmt.Sprintf("unsupported sheer.lock version %d (expected %d)", ver, LockFileVersion))
			}
			lf.Version = ver
			hasVersion = true
			continue
		}

		if curSeen[key] {
			return nil, NewErrorAt(CodeManifestSyntax, path, line, fmt.Sprintf("duplicate key %q in [[package]]", key))
		}
		curSeen[key] = true

		switch key {
		case "name", "source", "url", "subdir", "via_parent", "via_path", "rev", "content_hash":
			val, err := p.parseBasicString(line)
			if err != nil {
				return nil, err
			}
			if err := p.expectEOL(line); err != nil {
				return nil, err
			}
			switch key {
			case "name":
				curPkg.Name = val
			case "source":
				curPkg.Source = val
			case "url":
				curPkg.URL = val
			case "subdir":
				curPkg.Subdir = val
			case "via_parent":
				curPkg.ViaParent = val
			case "via_path":
				curPkg.ViaPath = val
			case "rev":
				curPkg.Rev = val
			case "content_hash":
				curPkg.ContentHash = val
			}
		case "requested_refs", "dependencies":
			arr, err := p.parseStringArray(line)
			if err != nil {
				return nil, err
			}
			if err := p.expectEOL(line); err != nil {
				return nil, err
			}
			if key == "requested_refs" {
				curPkg.RequestedRefs = arr
			} else {
				curPkg.Dependencies = arr
			}
		default:
			return nil, NewErrorAt(CodeManifestSyntax, path, line, fmt.Sprintf("unknown key %q in [[package]] of sheer.lock", key))
		}
	}

	if err := finalizePkg(); err != nil {
		return nil, err
	}
	if !hasVersion {
		return nil, NewErrorAt(CodeManifestSyntax, path, 1, "missing required `version = 1` in sheer.lock")
	}

	slices.SortFunc(lf.Packages, func(a, b LockedPackage) int {
		return cmp.Compare(a.Name, b.Name)
	})
	return lf, nil
}
