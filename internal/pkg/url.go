package pkg

import (
	"fmt"
	"path/filepath"
	"runtime"
	"strconv"
	"strings"
)

// ValidateGitURL strictly validates and canonicalizes an external Git URL
// according to Sheer's transport whitelist (P0-4):
//   - https://<host>[:<port>]/<path> (zero userinfo)
//   - ssh://[<user>@]<host>[:<port>]/<path> (optional user, no password)
//   - <user>@<host>:<path> (SCP form, no leading '/' or '-' on path)
//   - file:///<abs-path> (empty host required; file://host/... rejected)
//
// Returns (canonicalURL, scheme, errCode, err) where scheme is one of
// "https", "ssh", "scp", or "file".
func ValidateGitURL(raw string) (canonical string, scheme string, errCode string, err error) {
	if raw == "" {
		return "", "", CodePkgURL, NewError(CodePkgURL, "", "git URL must not be empty")
	}
	if strings.HasPrefix(raw, "-") {
		return "", "", CodePkgURL, NewError(CodePkgURL, "", fmt.Sprintf("git URL %q must not start with '-'", raw))
	}
	if err := rejectControlWhitespaceQueryFrag(raw); err != nil {
		return "", "", CodePkgURL, err
	}

	// Check for scheme:// prefix (case-insensitive ASCII).
	if idx := strings.Index(raw, "://"); idx >= 0 {
		rawScheme := strings.ToLower(raw[:idx])
		rest := raw[idx+3:]
		switch rawScheme {
		case "https":
			canon, verr := validateHTTPSURL(raw, rest)
			if verr != nil {
				return "", "", CodePkgURL, verr
			}
			return canon, "https", "", nil
		case "ssh":
			canon, verr := validateSSHURL(raw, rest)
			if verr != nil {
				return "", "", CodePkgURL, verr
			}
			return canon, "ssh", "", nil
		case "file":
			canon, verr := validateFileURL(raw, rest)
			if verr != nil {
				return "", "", CodePkgURL, verr
			}
			return canon, "file", "", nil
		default:
			return "", "", CodePkgURL, NewError(CodePkgURL, "",
				fmt.Sprintf("unsupported git URL scheme %q in %q (allowed: https://, ssh://, SCP user@host:path, file:///)", rawScheme, raw))
		}
	}

	// Reject Git remote helpers / exotic pseudo-schemes such as ext::, fd::, etc.
	if strings.Contains(raw, "::") {
		return "", "", CodePkgURL, NewError(CodePkgURL, "",
			fmt.Sprintf("forbidden git remote helper or pseudo-scheme in URL %q", raw))
	}

	// Check SCP syntax: <user>@<host>:<path>.
	canon, verr := validateSCPURL(raw)
	if verr != nil {
		return "", "", CodePkgURL, verr
	}
	return canon, "scp", "", nil
}

func rejectControlWhitespaceQueryFrag(raw string) error {
	for i := 0; i < len(raw); i++ {
		c := raw[i]
		if c <= 0x1F || c == 0x7F {
			return NewError(CodePkgURL, "", fmt.Sprintf("git URL %q contains forbidden control character 0x%02X", raw, c))
		}
		if c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\v' || c == '\f' {
			return NewError(CodePkgURL, "", fmt.Sprintf("git URL %q must not contain whitespace", raw))
		}
		if c == '?' || c == '#' {
			return NewError(CodePkgURL, "", fmt.Sprintf("git URL %q must not contain query or fragment character %q", raw, c))
		}
		if c == '%' {
			if i+2 < len(raw) {
				hi, ok1 := fromHexNibble(raw[i+1])
				lo, ok2 := fromHexNibble(raw[i+2])
				if ok1 && ok2 {
					val := (hi << 4) | lo
					if val <= 0x1F || val == 0x7F {
						return NewError(CodePkgURL, "",
							fmt.Sprintf("git URL %q contains forbidden percent-encoded control byte %%%02X", raw, val))
					}
				}
			}
		}
	}
	return nil
}

func fromHexNibble(c byte) (byte, bool) {
	switch {
	case c >= '0' && c <= '9':
		return c - '0', true
	case c >= 'a' && c <= 'f':
		return c - 'a' + 10, true
	case c >= 'A' && c <= 'F':
		return c - 'A' + 10, true
	default:
		return 0, false
	}
}

func isValidHost(host string) bool {
	if host == "" {
		return false
	}
	if !isASCIIAlphaNum(host[0]) || !isASCIIAlphaNum(host[len(host)-1]) {
		return false
	}
	prevDot := false
	for i := 0; i < len(host); i++ {
		c := host[i]
		if isASCIIAlphaNum(c) || c == '-' {
			prevDot = false
			continue
		}
		if c == '.' {
			if prevDot {
				return false
			}
			prevDot = true
			continue
		}
		return false
	}
	return true
}

func isValidPort(portStr string) bool {
	if portStr == "" || len(portStr) > 5 {
		return false
	}
	if portStr[0] == '0' {
		return false
	}
	for i := 0; i < len(portStr); i++ {
		if portStr[i] < '0' || portStr[i] > '9' {
			return false
		}
	}
	n, err := strconv.Atoi(portStr)
	return err == nil && n >= 1 && n <= 65535
}

func isValidSSHUser(user string) bool {
	if user == "" {
		return false
	}
	c0 := user[0]
	if !(isASCIIAlphaNum(c0) || c0 == '.' || c0 == '_') {
		return false
	}
	for i := 1; i < len(user); i++ {
		c := user[i]
		if !(isASCIIAlphaNum(c) || c == '.' || c == '_' || c == '-') {
			return false
		}
	}
	return true
}

func isValidRemotePathSegment(seg string) bool {
	if seg == "" || seg == "." || seg == ".." || seg[0] == '-' {
		return false
	}
	for i := 0; i < len(seg); i++ {
		c := seg[i]
		if !(isASCIIAlphaNum(c) || c == '.' || c == '_' || c == '-') {
			return false
		}
	}
	return true
}

func isASCIIAlphaNum(c byte) bool {
	return (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9')
}

func parseHostPort(raw, hostPort string) (hostLower string, port string, err error) {
	if hostPort == "" {
		return "", "", NewError(CodePkgURL, "", fmt.Sprintf("missing host in git URL %q", raw))
	}
	if strings.Count(hostPort, ":") > 1 {
		return "", "", NewError(CodePkgURL, "", fmt.Sprintf("invalid host/port %q in git URL %q", hostPort, raw))
	}
	host := hostPort
	if colon := strings.IndexByte(hostPort, ':'); colon >= 0 {
		host = hostPort[:colon]
		port = hostPort[colon+1:]
		if !isValidPort(port) {
			return "", "", NewError(CodePkgURL, "", fmt.Sprintf("invalid port %q in git URL %q", port, raw))
		}
	}
	if !isValidHost(host) {
		return "", "", NewError(CodePkgURL, "", fmt.Sprintf("invalid host %q in git URL %q", host, raw))
	}
	return strings.ToLower(host), port, nil
}

func validateAndCleanRemotePath(raw, rawPath string) (string, error) {
	if rawPath == "" {
		return "", NewError(CodePkgURL, "", fmt.Sprintf("missing repository path in git URL %q", raw))
	}
	trimmed := rawPath
	if strings.HasSuffix(trimmed, "/") {
		trimmed = trimmed[:len(trimmed)-1]
	}
	if trimmed == "" || strings.HasSuffix(trimmed, "/") {
		return "", NewError(CodePkgURL, "", fmt.Sprintf("invalid repository path %q in git URL %q", rawPath, raw))
	}
	segs := strings.Split(trimmed, "/")
	for _, seg := range segs {
		if !isValidRemotePathSegment(seg) {
			return "", NewError(CodePkgURL, "", fmt.Sprintf("invalid path segment %q in git URL %q", seg, raw))
		}
	}
	return trimmed, nil
}

func validateHTTPSURL(raw, rest string) (string, error) {
	slash := strings.IndexByte(rest, '/')
	if slash <= 0 {
		return "", NewError(CodePkgURL, "", fmt.Sprintf("https git URL %q must include host and repository path", raw))
	}
	authority := rest[:slash]
	pathPart := rest[slash+1:]
	if strings.ContainsRune(authority, '@') {
		return "", NewError(CodePkgURL, "", fmt.Sprintf("userinfo ('@') is forbidden in https git URL %q", raw))
	}
	host, port, err := parseHostPort(raw, authority)
	if err != nil {
		return "", err
	}
	cleanPath, err := validateAndCleanRemotePath(raw, pathPart)
	if err != nil {
		return "", err
	}
	if port != "" {
		return fmt.Sprintf("https://%s:%s/%s", host, port, cleanPath), nil
	}
	return fmt.Sprintf("https://%s/%s", host, cleanPath), nil
}

func validateSSHURL(raw, rest string) (string, error) {
	slash := strings.IndexByte(rest, '/')
	if slash <= 0 {
		return "", NewError(CodePkgURL, "", fmt.Sprintf("ssh git URL %q must include host and repository path", raw))
	}
	authority := rest[:slash]
	pathPart := rest[slash+1:]

	var user string
	hostPort := authority
	if strings.Count(authority, "@") > 1 {
		return "", NewError(CodePkgURL, "", fmt.Sprintf("invalid userinfo in ssh git URL %q", raw))
	}
	if at := strings.IndexByte(authority, '@'); at >= 0 {
		user = authority[:at]
		hostPort = authority[at+1:]
		if strings.ContainsRune(user, ':') || !isValidSSHUser(user) {
			return "", NewError(CodePkgURL, "", fmt.Sprintf("invalid ssh user %q in git URL %q (passwords and leading '-' are forbidden)", user, raw))
		}
	}

	host, port, err := parseHostPort(raw, hostPort)
	if err != nil {
		return "", err
	}
	cleanPath, err := validateAndCleanRemotePath(raw, pathPart)
	if err != nil {
		return "", err
	}

	var b strings.Builder
	b.WriteString("ssh://")
	if user != "" {
		b.WriteString(user)
		b.WriteByte('@')
	}
	b.WriteString(host)
	if port != "" {
		b.WriteByte(':')
		b.WriteString(port)
	}
	b.WriteByte('/')
	b.WriteString(cleanPath)
	return b.String(), nil
}

func validateSCPURL(raw string) (string, error) {
	if strings.Count(raw, "@") != 1 {
		return "", NewError(CodePkgURL, "", fmt.Sprintf("invalid git URL %q", raw))
	}
	at := strings.IndexByte(raw, '@')
	user := raw[:at]
	afterAt := raw[at+1:]
	colon := strings.IndexByte(afterAt, ':')
	if colon <= 0 {
		return "", NewError(CodePkgURL, "", fmt.Sprintf("invalid SCP git URL %q", raw))
	}
	host := afterAt[:colon]
	pathPart := afterAt[colon+1:]

	if strings.ContainsRune(user, ':') || !isValidSSHUser(user) {
		return "", NewError(CodePkgURL, "", fmt.Sprintf("invalid SCP user %q in git URL %q", user, raw))
	}
	if !isValidHost(host) {
		return "", NewError(CodePkgURL, "", fmt.Sprintf("invalid SCP host %q in git URL %q", host, raw))
	}
	if strings.HasPrefix(pathPart, "/") || strings.HasPrefix(pathPart, "-") {
		return "", NewError(CodePkgURL, "", fmt.Sprintf("SCP repository path %q in %q must not start with '/' or '-'", pathPart, raw))
	}
	cleanPath, err := validateAndCleanRemotePath(raw, pathPart)
	if err != nil {
		return "", err
	}
	return fmt.Sprintf("%s@%s:%s", user, strings.ToLower(host), cleanPath), nil
}

func validateFileURL(raw, rest string) (string, error) {
	// Empty host is strictly required: must start with '/' (i.e. file:///...),
	// and must NOT start with '//' (UNC share or empty-host confusion).
	if !strings.HasPrefix(rest, "/") {
		return "", NewError(CodePkgURL, "",
			fmt.Sprintf("file:// git URL %q must have an empty host (use file:///...; file://host/... and file://localhost/... are forbidden)", raw))
	}
	absPath := rest[1:] // path after file:///
	if absPath == "" || strings.HasPrefix(absPath, "/") {
		return "", NewError(CodePkgURL, "", fmt.Sprintf("invalid file:/// git URL %q", raw))
	}
	if strings.ContainsRune(absPath, '\\') {
		return "", NewError(CodePkgURL, "", fmt.Sprintf("file:/// git URL %q must use forward slashes", raw))
	}

	trimmed := absPath
	if strings.HasSuffix(trimmed, "/") {
		trimmed = trimmed[:len(trimmed)-1]
	}
	if trimmed == "" || strings.HasSuffix(trimmed, "/") {
		return "", NewError(CodePkgURL, "", fmt.Sprintf("invalid file:/// git URL %q", raw))
	}

	segs := strings.Split(trimmed, "/")
	for i, seg := range segs {
		if seg == "" || seg == "." || seg == ".." {
			return "", NewError(CodePkgURL, "", fmt.Sprintf("invalid path segment %q in file:/// git URL %q", seg, raw))
		}
		if i == 0 && len(seg) == 2 && isASCIIAlpha(seg[0]) && seg[1] == ':' {
			// Windows drive segment (e.g. C:); require at least one path segment after the drive.
			if len(segs) < 2 {
				return "", NewError(CodePkgURL, "", fmt.Sprintf("file:/// git URL %q must point to a repository path, not a bare drive root", raw))
			}
			continue
		}
		if seg[0] == '-' {
			return "", NewError(CodePkgURL, "", fmt.Sprintf("path segment %q in file:/// git URL %q must not start with '-'", seg, raw))
		}
		if strings.ContainsAny(seg, `:*?"<>|`) {
			return "", NewError(CodePkgURL, "", fmt.Sprintf("forbidden character in segment %q of file:/// git URL %q", seg, raw))
		}
	}

	return "file:///" + trimmed, nil
}

func isASCIIAlpha(c byte) bool {
	return (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z')
}

// CheckURLScope enforces that file:/// URLs are only permitted when declared
// in root or reached via a 100% path-only dependency chain (and not in
// --as-dependency mode).
func CheckURLScope(scheme string, allowFile bool, rawURL, file string) error {
	if scheme == "file" && !allowFile {
		return NewError(CodePkgURL, file,
			fmt.Sprintf("file:/// git URL %q is forbidden inside a git dependency or in --as-dependency mode", rawURL))
	}
	return nil
}

// FileURLFromDir converts an absolute or relative local directory path into a
// canonical file:/// Git URL on both Windows (file:///C:/...) and Unix (file:///...).
func FileURLFromDir(dir string) (string, error) {
	abs, err := filepath.Abs(dir)
	if err != nil {
		return "", WrapError(CodePkgURL, "", fmt.Sprintf("failed to resolve directory %q", dir), err)
	}
	slashed := filepath.ToSlash(filepath.Clean(abs))
	var candidate string
	if runtime.GOOS == "windows" || (len(slashed) >= 2 && isASCIIAlpha(slashed[0]) && slashed[1] == ':') {
		slashed = strings.TrimPrefix(slashed, "/")
		candidate = "file:///" + slashed
	} else {
		candidate = "file://" + slashed
	}
	canonical, _, _, err := ValidateGitURL(candidate)
	if err != nil {
		return "", err
	}
	return canonical, nil
}

// ValidateGitTag validates a Git tag name according to strict Git ref-format
// rules and rejects option injection (leading '-') and control characters.
func ValidateGitTag(tag string) error {
	if tag == "" {
		return NewError(CodePkgURL, "", "git tag must not be empty")
	}
	if strings.HasPrefix(tag, "-") || strings.HasPrefix(tag, "/") || strings.HasSuffix(tag, "/") || strings.HasSuffix(tag, ".") {
		return NewError(CodePkgURL, "", fmt.Sprintf("invalid git tag %q", tag))
	}
	if strings.Contains(tag, "..") || strings.Contains(tag, "@{") || strings.Contains(tag, "//") {
		return NewError(CodePkgURL, "", fmt.Sprintf("invalid git tag %q", tag))
	}
	if tag == "@" {
		return NewError(CodePkgURL, "", fmt.Sprintf("invalid git tag %q", tag))
	}
	for i := 0; i < len(tag); i++ {
		c := tag[i]
		if c <= 0x20 || c == 0x7F {
			return NewError(CodePkgURL, "", fmt.Sprintf("git tag %q contains whitespace or control character", tag))
		}
		switch c {
		case '~', '^', ':', '?', '*', '[', '\\':
			return NewError(CodePkgURL, "", fmt.Sprintf("git tag %q contains forbidden character %q", tag, c))
		}
	}
	for _, seg := range strings.Split(tag, "/") {
		if seg == "" || strings.HasPrefix(seg, ".") || strings.HasSuffix(seg, ".lock") {
			return NewError(CodePkgURL, "", fmt.Sprintf("invalid component %q in git tag %q", seg, tag))
		}
	}
	return nil
}

// ValidateGitRev validates a 40-character lowercase hexadecimal Git commit SHA.
func ValidateGitRev(rev string) error {
	if len(rev) != 40 {
		return NewError(CodeManifestDep, "", fmt.Sprintf("invalid git rev %q: must be a 40-character lowercase hex commit SHA", rev))
	}
	for i := 0; i < 40; i++ {
		c := rev[i]
		if !((c >= '0' && c <= '9') || (c >= 'a' && c <= 'f')) {
			return NewError(CodeManifestDep, "", fmt.Sprintf("invalid git rev %q: must be a 40-character lowercase hex commit SHA", rev))
		}
	}
	return nil
}

// ValidateRelativePath validates a manifest relative path dependency value.
// Relative `..` segments are permitted here (repo-escape checks happen in the
// caller when resolving inside a git repo or --git-base), while empty paths,
// backslashes, absolute paths, Windows drive letters, UNC paths, and control
// characters are rejected.
func ValidateRelativePath(rel string) error {
	if rel == "" {
		return NewError(CodePkgURL, "", "relative path must not be empty")
	}
	if strings.ContainsRune(rel, '\\') {
		return NewError(CodePkgURL, "", fmt.Sprintf("relative path %q must use forward slashes ('/')", rel))
	}
	if strings.HasPrefix(rel, "/") {
		return NewError(CodePkgURL, "", fmt.Sprintf("path %q must be relative (must not start with '/')", rel))
	}
	if len(rel) >= 2 && rel[1] == ':' {
		return NewError(CodePkgURL, "", fmt.Sprintf("path %q must be relative (Windows drive letter forbidden)", rel))
	}
	for i := 0; i < len(rel); i++ {
		c := rel[i]
		if c <= 0x1F || c == 0x7F {
			return NewError(CodePkgURL, "", fmt.Sprintf("relative path %q contains control character 0x%02X", rel, c))
		}
		if c == ':' {
			return NewError(CodePkgURL, "", fmt.Sprintf("relative path %q contains forbidden character ':'", rel))
		}
	}
	trimmed := strings.TrimSuffix(rel, "/")
	if trimmed == "" || strings.HasSuffix(trimmed, "/") {
		return NewError(CodePkgURL, "", fmt.Sprintf("invalid relative path %q", rel))
	}
	for _, seg := range strings.Split(trimmed, "/") {
		if seg == "" {
			return NewError(CodePkgURL, "", fmt.Sprintf("relative path %q contains empty segment", rel))
		}
	}
	return nil
}

// ValidateSubdir validates a non-empty Git repository subdir (cross-OS local
// slash path, no '.', '..', empty segments, backslashes, or unsafe names).
func ValidateSubdir(sub string) error {
	if sub == "" {
		return NewError(CodeManifestDep, "", "subdir must not be empty")
	}
	if strings.ContainsRune(sub, '\\') || strings.HasPrefix(sub, "/") || strings.HasSuffix(sub, "/") {
		return NewError(CodeManifestDep, "", fmt.Sprintf("invalid subdir %q: must be a clean relative slash path", sub))
	}
	if len(sub) >= 2 && sub[1] == ':' {
		return NewError(CodeManifestDep, "", fmt.Sprintf("invalid subdir %q: drive letters are forbidden", sub))
	}
	if !filepath.IsLocal(filepath.FromSlash(sub)) {
		return NewError(CodeManifestDep, "", fmt.Sprintf("invalid subdir %q: must be a local relative path", sub))
	}
	for _, seg := range strings.Split(sub, "/") {
		if seg == "" || seg == "." || seg == ".." {
			return NewError(CodeManifestDep, "", fmt.Sprintf("invalid subdir %q: '.' and '..' segments are forbidden", sub))
		}
	}
	if err := ValidatePackageRelPath(sub); err != nil {
		return NewError(CodeManifestDep, "", fmt.Sprintf("invalid subdir %q: %v", sub, err))
	}
	return nil
}

// NormalizeRelativeSlashPath cleans a validated relative path into canonical
// slash form (without trailing '/').
func NormalizeRelativeSlashPath(rel string) string {
	trimmed := strings.TrimSuffix(rel, "/")
	segs := strings.Split(trimmed, "/")
	var stack []string
	for _, seg := range segs {
		switch seg {
		case "", ".":
			continue
		case "..":
			if len(stack) > 0 && stack[len(stack)-1] != ".." {
				stack = stack[:len(stack)-1]
			} else {
				stack = append(stack, "..")
			}
		default:
			stack = append(stack, seg)
		}
	}
	if len(stack) == 0 {
		return "."
	}
	return strings.Join(stack, "/")
}

// JoinContainedSubdir resolves a relative path `rel` from `baseSubdir` inside
// a repository root. Returns ok=false if any `..` escapes above the repo root.
func JoinContainedSubdir(baseSubdir, rel string) (string, bool) {
	var segs []string
	if baseSubdir != "" {
		segs = append(segs, strings.Split(baseSubdir, "/")...)
	}
	trimmed := strings.TrimSuffix(rel, "/")
	for _, part := range strings.Split(trimmed, "/") {
		switch part {
		case "", ".":
			continue
		case "..":
			if len(segs) == 0 {
				return "", false
			}
			segs = segs[:len(segs)-1]
		default:
			segs = append(segs, part)
		}
	}
	return strings.Join(segs, "/"), true
}
