package pkg

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"sync"
)

const (
	minGitMajor = 2
	minGitMinor = 30
)

var (
	gitVersionMu    sync.Mutex
	gitVersionCache = make(map[string]error)
)

// GitCmdOptions configures a hardened git subprocess invocation.
type GitCmdOptions struct {
	WorkDir   string
	HooksDir  string
	Online    bool
	AllowFile bool
}

func isAllowedGitEnvKey(upperKey string) bool {
	switch upperKey {
	case "PATH",
		"HOME",
		"USERPROFILE",
		"HOMEDRIVE",
		"HOMEPATH",
		"SSH_AUTH_SOCK",
		"SSH_AGENT_PID",
		"SYSTEMROOT",
		"WINDIR",
		"TEMP",
		"TMP",
		"TMPDIR",
		"SSL_CERT_FILE",
		"SSL_CERT_DIR":
		return true
	default:
		return false
	}
}

func isAllowedProxyEnvKey(upperKey string) bool {
	switch upperKey {
	case "HTTP_PROXY",
		"HTTPS_PROXY",
		"NO_PROXY",
		"ALL_PROXY":
		return true
	default:
		return false
	}
}

// CleanGitEnv strips ALL inherited GIT_* variables (case-insensitively) and
// retains only the safe OS allowlist (plus standard proxy variables when online
// protocols are enabled), then sets deterministic non-interactive Git
// configuration and GIT_ALLOW_PROTOCOL.
func CleanGitEnv(allowProtocol string) []string {
	raw := os.Environ()
	allowProxy := allowProtocol != ""
	env := make([]string, 0, len(raw)+8)
	for _, entry := range raw {
		eq := strings.IndexByte(entry, '=')
		if eq <= 0 {
			continue
		}
		upperKey := strings.ToUpper(entry[:eq])
		if strings.HasPrefix(upperKey, "GIT_") {
			continue
		}
		if isAllowedGitEnvKey(upperKey) || (allowProxy && isAllowedProxyEnvKey(upperKey)) {
			env = append(env, entry)
		}
	}
	env = append(env,
		"LC_ALL=C",
		"GIT_TERMINAL_PROMPT=0",
		"GCM_INTERACTIVE=never",
		"GIT_ASKPASS=",
		"SSH_ASKPASS=",
		"GIT_CONFIG_NOSYSTEM=1",
		"GIT_ALLOW_PROTOCOL="+allowProtocol,
	)
	return env
}

func parseGitVersion(out string) (int, int, bool) {
	out = strings.TrimSpace(out)
	idx := strings.Index(out, "git version ")
	if idx < 0 {
		return 0, 0, false
	}
	rest := strings.TrimSpace(out[idx+len("git version "):])
	if rest == "" {
		return 0, 0, false
	}
	if sp := strings.IndexAny(rest, " \t\r\n"); sp >= 0 {
		rest = rest[:sp]
	}
	parts := strings.Split(rest, ".")
	if len(parts) < 2 {
		return 0, 0, false
	}
	major, err1 := strconv.Atoi(parts[0])
	minor, err2 := strconv.Atoi(parts[1])
	if err1 != nil || err2 != nil || major < 0 || minor < 0 {
		return 0, 0, false
	}
	return major, minor, true
}

func lookPathGit() (string, error) {
	gitBin, err := exec.LookPath("git")
	if err != nil {
		return "", WrapError(CodePkgGit, "", "git binary not found in PATH", err)
	}
	return gitBin, nil
}

// CheckMinGitVersion verifies once per git binary path that Git >= 2.30
// (required for --end-of-options), failing closed otherwise.
func CheckMinGitVersion(ctx context.Context) error {
	gitBin, err := lookPathGit()
	if err != nil {
		return err
	}
	return checkMinGitVersionForBin(ctx, gitBin)
}

func checkMinGitVersionForBin(ctx context.Context, gitBin string) error {
	gitVersionMu.Lock()
	if cachedErr, ok := gitVersionCache[gitBin]; ok {
		gitVersionMu.Unlock()
		return cachedErr
	}
	gitVersionMu.Unlock()

	if ctx == nil {
		ctx = context.Background()
	}
	cmd := exec.CommandContext(ctx, gitBin, "--version")
	cmd.Env = CleanGitEnv("")
	var stdoutBuf, stderrBuf bytes.Buffer
	cmd.Stdout = &stdoutBuf
	cmd.Stderr = &stderrBuf

	var checkErr error
	if err := cmd.Run(); err != nil {
		msg := strings.TrimSpace(stderrBuf.String())
		if msg != "" {
			checkErr = WrapError(CodePkgGit, "", fmt.Sprintf("git --version failed: %s", msg), err)
		} else {
			checkErr = WrapError(CodePkgGit, "", "git --version failed", err)
		}
	} else {
		rawOut := strings.TrimSpace(stdoutBuf.String())
		major, minor, ok := parseGitVersion(rawOut)
		if !ok {
			checkErr = NewError(CodePkgGit, "",
				fmt.Sprintf("unable to parse git version from %q (minimum required: %d.%d)", rawOut, minGitMajor, minGitMinor))
		} else if major < minGitMajor || (major == minGitMajor && minor < minGitMinor) {
			checkErr = NewError(CodePkgGit, "",
				fmt.Sprintf("git version %d.%d is below minimum supported %d.%d (required for --end-of-options)", major, minor, minGitMajor, minGitMinor))
		}
	}

	gitVersionMu.Lock()
	gitVersionCache[gitBin] = checkErr
	gitVersionMu.Unlock()
	return checkErr
}

// EnsureEmptyHooksDir ensures dir exists as a real non-symlink directory and
// verifies it contains zero entries (M2: core.hooksPath must point to a real
// Sheer-owned empty directory, never "").
func EnsureEmptyHooksDir(dir string) (string, error) {
	if strings.TrimSpace(dir) == "" {
		return "", NewError(CodePkgGit, "", "empty hooks directory path must not be blank")
	}
	if err := os.MkdirAll(dir, 0o700); err != nil {
		return "", WrapError(CodePkgGit, dir, "failed to create empty git hooks directory", err)
	}
	linfo, err := os.Lstat(dir)
	if err != nil {
		return "", WrapError(CodePkgGit, dir, "failed to stat empty git hooks directory", err)
	}
	if linfo.Mode()&os.ModeSymlink != 0 || !linfo.IsDir() {
		return "", NewError(CodePkgUnsafeFile, dir, "git hooks directory must be a regular directory, not a symlink")
	}
	entries, err := os.ReadDir(dir)
	if err != nil {
		return "", WrapError(CodePkgGit, dir, "failed to read empty git hooks directory", err)
	}
	if len(entries) != 0 {
		return "", NewError(CodePkgUnsafeFile, dir, fmt.Sprintf("Sheer-owned empty hooks directory %q is not empty (%d entries)", dir, len(entries)))
	}
	abs, err := filepath.Abs(dir)
	if err != nil {
		return dir, nil
	}
	return abs, nil
}

func withTempEmptyHooksDir(fn func(hooksDir string) error) error {
	tmp, err := os.MkdirTemp("", "sheer-empty-hooks-*")
	if err != nil {
		return WrapError(CodePkgGit, "", "failed to create temporary empty hooks directory", err)
	}
	defer func() {
		_ = os.RemoveAll(tmp)
	}()
	verified, err := EnsureEmptyHooksDir(tmp)
	if err != nil {
		return err
	}
	return fn(verified)
}

func newHardenedGitCmd(ctx context.Context, opts GitCmdOptions, args ...string) (*exec.Cmd, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	gitBin, err := lookPathGit()
	if err != nil {
		return nil, err
	}
	if err := checkMinGitVersionForBin(ctx, gitBin); err != nil {
		return nil, err
	}
	hooksDir, err := EnsureEmptyHooksDir(opts.HooksDir)
	if err != nil {
		return nil, err
	}

	allowProto := ""
	fullArgs := make([]string, 0, 24+len(args))
	fullArgs = append(fullArgs,
		"--no-replace-objects",
		"-c", "protocol.allow=never",
	)
	if opts.Online {
		fullArgs = append(fullArgs,
			"-c", "protocol.https.allow=always",
			"-c", "protocol.ssh.allow=always",
		)
		allowProto = "https:ssh"
		if opts.AllowFile {
			fullArgs = append(fullArgs, "-c", "protocol.file.allow=always")
			allowProto = "https:ssh:file"
		}
	}
	fullArgs = append(fullArgs,
		"-c", "core.sshCommand=ssh -o BatchMode=yes",
		"-c", "core.hooksPath="+hooksDir,
		"-c", "core.fsmonitor=false",
		"-c", "submodule.recurse=false",
		"-c", "transfer.fsckObjects=true",
		"-c", "fetch.fsckObjects=true",
	)
	if opts.WorkDir != "" {
		fullArgs = append(fullArgs, "-C", opts.WorkDir)
	}
	fullArgs = append(fullArgs, args...)

	cmd := exec.CommandContext(ctx, gitBin, fullArgs...)
	cmd.Env = CleanGitEnv(allowProto)
	return cmd, nil
}

var errLimitedBufferOverflow = errors.New("output exceeds maximum size limit")

type limitedBuffer struct {
	buf      bytes.Buffer
	limit    int64
	overflow bool
}

func (lb *limitedBuffer) Write(p []byte) (int, error) {
	if int64(lb.buf.Len())+int64(len(p)) > lb.limit {
		lb.overflow = true
		return 0, errLimitedBufferOverflow
	}
	return lb.buf.Write(p)
}

func runGitCommand(ctx context.Context, opts GitCmdOptions, args ...string) ([]byte, error) {
	cmd, err := newHardenedGitCmd(ctx, opts, args...)
	if err != nil {
		return nil, err
	}
	var stdoutBuf, stderrBuf bytes.Buffer
	cmd.Stdout = &stdoutBuf
	cmd.Stderr = &stderrBuf
	if err := cmd.Run(); err != nil {
		msg := strings.TrimSpace(stderrBuf.String())
		if msg != "" {
			return nil, WrapError(CodePkgGit, opts.WorkDir, fmt.Sprintf("git command failed: %s", msg), err)
		}
		return nil, WrapError(CodePkgGit, opts.WorkDir, "git command failed", err)
	}
	return stdoutBuf.Bytes(), nil
}

func runGitCommandLimited(ctx context.Context, opts GitCmdOptions, maxStdoutBytes int64, args ...string) ([]byte, error) {
	cmd, err := newHardenedGitCmd(ctx, opts, args...)
	if err != nil {
		return nil, err
	}
	stdoutBuf := &limitedBuffer{limit: maxStdoutBytes}
	var stderrBuf bytes.Buffer
	cmd.Stdout = stdoutBuf
	cmd.Stderr = &stderrBuf
	if err := cmd.Run(); err != nil {
		if stdoutBuf.overflow {
			return nil, NewError(CodePkgLimit, opts.WorkDir,
				fmt.Sprintf("git command stdout exceeds maximum cap (%d bytes)", maxStdoutBytes))
		}
		msg := strings.TrimSpace(stderrBuf.String())
		if msg != "" {
			return nil, WrapError(CodePkgGit, opts.WorkDir, fmt.Sprintf("git command failed: %s", msg), err)
		}
		return nil, WrapError(CodePkgGit, opts.WorkDir, "git command failed", err)
	}
	return stdoutBuf.buf.Bytes(), nil
}

// ParseLsRemoteTagOutput parses `git ls-remote` output using exact refname
// equality only (P0-4), preferring peeled `refs/tags/<tag>^{}` over direct
// `refs/tags/<tag>` and ignoring any suffix/prefix decoys.
func ParseLsRemoteTagOutput(raw []byte, tag string) (string, bool) {
	wantDirect := "refs/tags/" + tag
	wantPeeled := "refs/tags/" + tag + "^{}"

	var directOID, peeledOID string
	lines := strings.Split(strings.ReplaceAll(string(raw), "\r\n", "\n"), "\n")
	for _, line := range lines {
		line = strings.TrimSpace(line)
		if line == "" {
			continue
		}
		tab := strings.IndexByte(line, '\t')
		if tab <= 0 {
			continue
		}
		oid := line[:tab]
		refName := line[tab+1:]
		if ValidateGitRev(oid) != nil {
			continue
		}
		if refName == wantPeeled {
			peeledOID = oid
		} else if refName == wantDirect {
			directOID = oid
		}
	}
	if peeledOID != "" {
		return peeledOID, true
	}
	if directOID != "" {
		return directOID, true
	}
	return "", false
}

// ResolveRemoteTag queries the remote repository via hardened `git ls-remote`
// and resolves the exact commit SHA for `refs/tags/<tag>` (preferring the
// peeled `^{}` target for annotated tags).
func ResolveRemoteTag(ctx context.Context, rawURL, tag string, allowFile bool, hooksDir string) (string, error) {
	canonicalURL, scheme, _, err := ValidateGitURL(rawURL)
	if err != nil {
		return "", err
	}
	if err := CheckURLScope(scheme, allowFile, rawURL, ""); err != nil {
		return "", err
	}
	if err := ValidateGitTag(tag); err != nil {
		return "", err
	}

	out, err := runGitCommand(ctx, GitCmdOptions{
		HooksDir:  hooksDir,
		Online:    true,
		AllowFile: allowFile && scheme == "file",
	}, "ls-remote", "--tags", "--end-of-options", canonicalURL, "refs/tags/"+tag, "refs/tags/"+tag+"^{}")
	if err != nil {
		return "", WrapError(CodePkgGit, "", fmt.Sprintf("failed to resolve tag %q from %q", tag, canonicalURL), err)
	}

	oid, ok := ParseLsRemoteTagOutput(out, tag)
	if !ok {
		return "", NewError(CodePkgUnreachableRev, "",
			fmt.Sprintf("tag %q was not found via exact ref match on %q", tag, canonicalURL))
	}
	return oid, nil
}

// EnsureBareMirror initializes a bare mirror repository with `--template=` (M2)
// if it does not already exist.
func EnsureBareMirror(ctx context.Context, mirrorDir, hooksDir string) error {
	headPath := filepath.Join(mirrorDir, "HEAD")
	if st, err := os.Stat(headPath); err == nil && st.Mode().IsRegular() {
		return nil
	}
	if err := os.MkdirAll(filepath.Dir(mirrorDir), 0o755); err != nil {
		return WrapError(CodePkgGit, mirrorDir, "failed to create mirrors directory", err)
	}
	_, err := runGitCommand(ctx, GitCmdOptions{
		HooksDir: hooksDir,
		Online:   false,
	}, "init", "--bare", "--template=", mirrorDir)
	if err != nil {
		return WrapError(CodePkgGit, mirrorDir, fmt.Sprintf("failed to initialize bare mirror %q", mirrorDir), err)
	}
	return nil
}

// FetchMirrorAndVerifyRev fetches only upstream branches and tags with `--prune`
// (excluding PR/hidden refs), then verifies that rev is a real commit reachable
// from at least one upstream branch or tag (M1, P1-5). Fails closed with
// SHR-PKG-UNREACHABLE-REV if the commit is unreachable or an imposter.
func FetchMirrorAndVerifyRev(ctx context.Context, mirrorDir, rawURL, rev string, allowFile bool, hooksDir string) error {
	canonicalURL, scheme, _, err := ValidateGitURL(rawURL)
	if err != nil {
		return err
	}
	if err := CheckURLScope(scheme, allowFile, rawURL, ""); err != nil {
		return err
	}
	if err := ValidateGitRev(rev); err != nil {
		return err
	}
	if err := EnsureBareMirror(ctx, mirrorDir, hooksDir); err != nil {
		return err
	}

	_, err = runGitCommand(ctx, GitCmdOptions{
		WorkDir:   mirrorDir,
		HooksDir:  hooksDir,
		Online:    true,
		AllowFile: allowFile && scheme == "file",
	}, "fetch", "--prune", "--no-tags", "--no-recurse-submodules", "--end-of-options",
		canonicalURL, "+refs/heads/*:refs/heads/*", "+refs/tags/*:refs/tags/*")
	if err != nil {
		return WrapError(CodePkgGit, mirrorDir, fmt.Sprintf("failed to fetch %q", canonicalURL), err)
	}

	// Verify rev resolves to an exact commit object in the mirror.
	revOut, err := runGitCommand(ctx, GitCmdOptions{
		WorkDir:  mirrorDir,
		HooksDir: hooksDir,
		Online:   false,
	}, "rev-parse", "--verify", "--quiet", "--end-of-options", rev+"^{commit}")
	if err != nil {
		return NewError(CodePkgUnreachableRev, "",
			fmt.Sprintf("commit %s is not reachable in %q", rev, canonicalURL))
	}
	if strings.TrimSpace(string(revOut)) != rev {
		return NewError(CodePkgUnreachableRev, "",
			fmt.Sprintf("commit %s did not resolve to an exact commit object in %q", rev, canonicalURL))
	}

	// Verify rev is contained in at least one upstream branch or tag (imposter guard).
	containOut, err := runGitCommand(ctx, GitCmdOptions{
		WorkDir:  mirrorDir,
		HooksDir: hooksDir,
		Online:   false,
	}, "for-each-ref", "--contains="+rev, "--count=1", "--format=%(refname)", "refs/heads", "refs/tags")
	if err != nil || strings.TrimSpace(string(containOut)) == "" {
		return NewError(CodePkgUnreachableRev, "",
			fmt.Sprintf("commit %s is not reachable from any branch or tag of %q", rev, canonicalURL))
	}
	return nil
}
