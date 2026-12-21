package verify

import (
	"bufio"
	"bytes"
	"cmp"
	"errors"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strconv"
	"strings"
	"sync"

	"github.com/sheerlang/sheer/internal/sir"
)

const (
	// CodePkgUnsafeFile marks forbidden Git tree entries (symlinks, gitlinks/submodules,
	// non-regular modes, or escaping/malformed paths) rejected during snapshot extraction.
	CodePkgUnsafeFile = "SHR-PKG-UNSAFE-FILE"

	minGitMajor = 2
	minGitMinor = 30

	maxGitFileBytes  int64 = 16 * 1024 * 1024 // 16 MiB per file
	maxGitTotalBytes int64 = 64 * 1024 * 1024 // 64 MiB per snapshot
	maxGitFiles            = 4096
)

var (
	gitVersionMu    sync.Mutex
	gitVersionCache = make(map[string]error)
)

// LoadedPackage represents a type-checked Sheer package loaded from either a
// filesystem path (directory or single `.sheer` file) or a Git ref snapshot.
type LoadedPackage struct {
	Program     *sir.Program
	Dir         string
	ManifestRaw string
	Cleanup     func()
}

// Close invokes Cleanup if present. Safe to call multiple times or on nil.
func (lp *LoadedPackage) Close() {
	if lp != nil && lp.Cleanup != nil {
		fn := lp.Cleanup
		lp.Cleanup = nil
		fn()
	}
}

const singleFileManifestTemplate = `[package]
name = "sheer-single"
version = "0.0.1"
edition = "2026"

[layers]
domain = []
workflow = []
service = ["*.sheer"]
`

// LoadProgramFromPath loads and type-checks a Sheer package from either:
//   - a directory containing `sheer.toml` (via `sir.CheckDir`), OR
//   - a single `.sheer` source file (staged into a temporary directory with a
//     minimal `sheer.toml`, requiring zero `git` binary or `.git` directory).
func LoadProgramFromPath(path string) (*LoadedPackage, error) {
	if strings.TrimSpace(path) == "" {
		return nil, errors.New("load program: empty path")
	}
	absPath, err := filepath.Abs(path)
	if err != nil {
		return nil, fmt.Errorf("load program %q: %w", path, err)
	}
	info, err := os.Stat(absPath)
	if err != nil {
		return nil, fmt.Errorf("load program %q: %w", path, err)
	}

	if info.IsDir() {
		manifestRaw := readNormalizedManifest(filepath.Join(absPath, "sheer.toml"))
		prog, checkErr := sir.CheckDir(absPath, sir.CheckOptions{})
		if checkErr != nil {
			return nil, fmt.Errorf("check directory %q: %w", absPath, checkErr)
		}
		return &LoadedPackage{
			Program:     prog,
			Dir:         absPath,
			ManifestRaw: manifestRaw,
			Cleanup:     func() {},
		}, nil
	}

	// Single `.sheer` file path: stage into a temporary package directory.
	srcBytes, err := os.ReadFile(absPath)
	if err != nil {
		return nil, fmt.Errorf("read file %q: %w", absPath, err)
	}
	baseName := filepath.Base(absPath)
	if !strings.HasSuffix(baseName, ".sheer") {
		return nil, fmt.Errorf("load program %q: expected a directory or `.sheer` file", path)
	}

	tmpDir, err := os.MkdirTemp("", "sheer-single-*")
	if err != nil {
		return nil, fmt.Errorf("create temp staging directory for %q: %w", path, err)
	}
	cleanup := func() {
		_ = os.RemoveAll(tmpDir)
	}

	if err := os.WriteFile(filepath.Join(tmpDir, "sheer.toml"), []byte(singleFileManifestTemplate), 0o600); err != nil {
		cleanup()
		return nil, fmt.Errorf("write staging sheer.toml: %w", err)
	}
	if err := os.WriteFile(filepath.Join(tmpDir, baseName), srcBytes, 0o600); err != nil {
		cleanup()
		return nil, fmt.Errorf("write staged source %q: %w", baseName, err)
	}

	prog, checkErr := sir.CheckDir(tmpDir, sir.CheckOptions{})
	if checkErr != nil {
		cleanup()
		return nil, fmt.Errorf("check single file %q: %w", absPath, checkErr)
	}
	return &LoadedPackage{
		Program:     prog,
		Dir:         tmpDir,
		ManifestRaw: singleFileManifestTemplate,
		Cleanup:     cleanup,
	}, nil
}

// -----------------------------------------------------------------------------
// Hardened Raw Git Object Reader (P0-3, C2, M2, M3)
// -----------------------------------------------------------------------------

func isAllowedGitEnvKey(upperKey string) bool {
	switch upperKey {
	case "PATH",
		"HOME",
		"USERPROFILE",
		"HOMEDRIVE",
		"HOMEPATH",
		"SYSTEMROOT",
		"WINDIR",
		"TEMP",
		"TMP",
		"TMPDIR":
		return true
	default:
		return false
	}
}

// cleanGitEnv strips all inherited GIT_* and non-allowlisted environment variables
// and injects deterministic, non-interactive, zero-network Git settings.
func cleanGitEnv() []string {
	raw := os.Environ()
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
		if isAllowedGitEnvKey(upperKey) {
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
		"GIT_ALLOW_PROTOCOL=",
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

// ensureMinGitVersion checks once per git binary path that Git is >= 2.30
// (required for `--end-of-options`) and fails closed otherwise.
func ensureMinGitVersion(gitBin string) error {
	gitVersionMu.Lock()
	if cachedErr, ok := gitVersionCache[gitBin]; ok {
		gitVersionMu.Unlock()
		return cachedErr
	}
	gitVersionMu.Unlock()

	cmd := exec.Command(gitBin, "--version")
	cmd.Env = cleanGitEnv()
	var stdoutBuf, stderrBuf bytes.Buffer
	cmd.Stdout = &stdoutBuf
	cmd.Stderr = &stderrBuf

	var checkErr error
	if err := cmd.Run(); err != nil {
		msg := strings.TrimSpace(stderrBuf.String())
		if msg != "" {
			checkErr = fmt.Errorf("git --version failed: %s: %w", msg, err)
		} else {
			checkErr = fmt.Errorf("git --version failed: %w", err)
		}
	} else {
		rawOut := strings.TrimSpace(stdoutBuf.String())
		major, minor, ok := parseGitVersion(rawOut)
		if !ok {
			checkErr = fmt.Errorf("unable to parse git version from %q (minimum required: %d.%d)", rawOut, minGitMajor, minGitMinor)
		} else if major < minGitMajor || (major == minGitMajor && minor < minGitMinor) {
			checkErr = fmt.Errorf("git version %d.%d is below minimum supported %d.%d (required for --end-of-options)", major, minor, minGitMajor, minGitMinor)
		}
	}

	gitVersionMu.Lock()
	gitVersionCache[gitBin] = checkErr
	gitVersionMu.Unlock()
	return checkErr
}

func withEmptyHooksDir(fn func(hooksDir string) error) error {
	hooksDir, err := os.MkdirTemp("", "sheer-empty-hooks-*")
	if err != nil {
		return fmt.Errorf("create empty git hooks dir: %w", err)
	}
	defer func() {
		_ = os.RemoveAll(hooksDir)
	}()
	return fn(hooksDir)
}

func newHardenedGitCmd(gitBin, hooksDir, workDir string, args ...string) *exec.Cmd {
	fullArgs := make([]string, 0, 12+len(args))
	fullArgs = append(fullArgs,
		"--no-replace-objects",
		"-c", "protocol.allow=never",
		"-c", "core.fsmonitor=false",
		"-c", "submodule.recurse=false",
		"-c", "core.hooksPath="+hooksDir,
	)
	if workDir != "" {
		fullArgs = append(fullArgs, "-C", workDir)
	}
	fullArgs = append(fullArgs, args...)
	cmd := exec.Command(gitBin, fullArgs...)
	cmd.Env = cleanGitEnv()
	return cmd
}

func isValidSHA1Hex(s string) bool {
	if len(s) != 40 {
		return false
	}
	for i := 0; i < len(s); i++ {
		c := s[i]
		isDigit := c >= '0' && c <= '9'
		isLowerHex := c >= 'a' && c <= 'f'
		if !isDigit && !isLowerHex {
			return false
		}
	}
	return true
}

func resolveCommitOID(gitBin, hooksDir, absRepo, gitRef string) (string, error) {
	if strings.TrimSpace(gitRef) == "" {
		return "", errors.New("load git ref: empty git ref")
	}
	if strings.HasPrefix(gitRef, "-") {
		return "", fmt.Errorf("invalid git ref %q: ref must not start with '-'", gitRef)
	}
	cmd := newHardenedGitCmd(gitBin, hooksDir, absRepo,
		"rev-parse", "--verify", "--quiet", "--end-of-options", gitRef+"^{commit}")
	var stdoutBuf, stderrBuf bytes.Buffer
	cmd.Stdout = &stdoutBuf
	cmd.Stderr = &stderrBuf
	if err := cmd.Run(); err != nil {
		errMsg := strings.TrimSpace(stderrBuf.String())
		if errMsg != "" {
			return "", fmt.Errorf("git rev-parse %q failed: %s: %w", gitRef, errMsg, err)
		}
		return "", fmt.Errorf("git rev-parse %q failed: %w", gitRef, err)
	}
	oid := strings.TrimSpace(stdoutBuf.String())
	if !isValidSHA1Hex(oid) {
		return "", fmt.Errorf("git rev-parse %q returned invalid commit OID %q", gitRef, oid)
	}
	return oid, nil
}

func resolveRepoPrefix(gitBin, hooksDir, absRepo string) (string, error) {
	cmd := newHardenedGitCmd(gitBin, hooksDir, absRepo, "rev-parse", "--show-prefix")
	var stdoutBuf, stderrBuf bytes.Buffer
	cmd.Stdout = &stdoutBuf
	cmd.Stderr = &stderrBuf
	if err := cmd.Run(); err != nil {
		errMsg := strings.TrimSpace(stderrBuf.String())
		if errMsg != "" {
			return "", fmt.Errorf("git rev-parse --show-prefix in %q failed: %s: %w", absRepo, errMsg, err)
		}
		return "", fmt.Errorf("git rev-parse --show-prefix in %q failed: %w", absRepo, err)
	}
	prefix := strings.TrimRight(stdoutBuf.String(), "\r\n")
	if prefix == "" {
		return "", nil
	}
	prefix = strings.ReplaceAll(prefix, "\\", "/")
	if strings.HasPrefix(prefix, "/") {
		return "", fmt.Errorf("%s: invalid git prefix %q", CodePkgUnsafeFile, prefix)
	}
	for _, seg := range strings.Split(strings.TrimSuffix(prefix, "/"), "/") {
		if seg == "" || seg == "." || seg == ".." {
			return "", fmt.Errorf("%s: invalid git prefix %q", CodePkgUnsafeFile, prefix)
		}
	}
	if !strings.HasSuffix(prefix, "/") {
		prefix += "/"
	}
	return prefix, nil
}

type gitTreeEntry struct {
	mode    string
	objType string
	oid     string
	rawPath string
}

func parseLsTreeZ(data []byte) ([]gitTreeEntry, error) {
	if len(data) == 0 {
		return nil, nil
	}
	var entries []gitTreeEntry
	for len(data) > 0 {
		nulIdx := bytes.IndexByte(data, 0)
		var rec []byte
		if nulIdx < 0 {
			rec = data
			data = nil
		} else {
			rec = data[:nulIdx]
			data = data[nulIdx+1:]
		}
		if len(rec) == 0 {
			continue
		}
		tabIdx := bytes.IndexByte(rec, '\t')
		if tabIdx < 0 {
			return nil, fmt.Errorf("malformed git ls-tree record %q: missing tab", string(rec))
		}
		meta := string(rec[:tabIdx])
		rawPath := string(rec[tabIdx+1:])
		fields := strings.Split(meta, " ")
		if len(fields) != 3 {
			return nil, fmt.Errorf("malformed git ls-tree metadata %q for %q", meta, rawPath)
		}
		if !isValidSHA1Hex(fields[2]) {
			return nil, fmt.Errorf("malformed git ls-tree OID %q for %q", fields[2], rawPath)
		}
		entries = append(entries, gitTreeEntry{
			mode:    fields[0],
			objType: fields[1],
			oid:     fields[2],
			rawPath: rawPath,
		})
	}
	return entries, nil
}

func shouldSkipGitRelPath(relPath string) bool {
	segs := strings.Split(relPath, "/")
	if len(segs) == 0 {
		return true
	}
	if segs[0] == "vendor" || segs[0] == "testdata" {
		return true
	}
	for _, seg := range segs {
		if seg == ".git" {
			return true
		}
	}
	return false
}

func validateSafeRelSlashPath(relPath string) error {
	if relPath == "" || strings.HasPrefix(relPath, "/") || strings.ContainsRune(relPath, '\\') || strings.ContainsRune(relPath, 0) {
		return fmt.Errorf("%s: unsafe git path %q", CodePkgUnsafeFile, relPath)
	}
	for _, seg := range strings.Split(relPath, "/") {
		if seg == "" || seg == "." || seg == ".." {
			return fmt.Errorf("%s: unsafe git path segment in %q", CodePkgUnsafeFile, relPath)
		}
	}
	if !filepath.IsLocal(filepath.FromSlash(relPath)) {
		return fmt.Errorf("%s: non-local git path %q", CodePkgUnsafeFile, relPath)
	}
	return nil
}

func validateGitTreeEntry(entry gitTreeEntry, relPath string) error {
	if err := validateSafeRelSlashPath(relPath); err != nil {
		return err
	}
	switch entry.mode {
	case "120000":
		return fmt.Errorf("%s: symlink %q is not permitted in git snapshot", CodePkgUnsafeFile, relPath)
	case "160000":
		return fmt.Errorf("%s: gitlink/submodule %q is not permitted in git snapshot", CodePkgUnsafeFile, relPath)
	case "100644", "100755":
		// Allowed regular file modes.
	default:
		return fmt.Errorf("%s: unsupported git entry mode %q for %q", CodePkgUnsafeFile, entry.mode, relPath)
	}
	if entry.objType != "blob" {
		return fmt.Errorf("%s: expected blob object for %q, got %q", CodePkgUnsafeFile, relPath, entry.objType)
	}
	return nil
}

type selectedGitBlob struct {
	relPath string
	oid     string
}

func fetchGitBlobsBatch(
	gitBin, hooksDir, absRepo string,
	blobs []selectedGitBlob,
	maxFileBytes, maxTotalBytes int64,
) ([][]byte, error) {
	if len(blobs) == 0 {
		return nil, nil
	}

	cmd := newHardenedGitCmd(gitBin, hooksDir, absRepo, "cat-file", "--batch")
	stdinPipe, err := cmd.StdinPipe()
	if err != nil {
		return nil, fmt.Errorf("git cat-file --batch stdin pipe: %w", err)
	}
	stdoutPipe, err := cmd.StdoutPipe()
	if err != nil {
		_ = stdinPipe.Close()
		return nil, fmt.Errorf("git cat-file --batch stdout pipe: %w", err)
	}
	var stderrBuf bytes.Buffer
	cmd.Stderr = &stderrBuf

	if err := cmd.Start(); err != nil {
		return nil, fmt.Errorf("start git cat-file --batch: %w", err)
	}

	writeErrCh := make(chan error, 1)
	go func() {
		bw := bufio.NewWriter(stdinPipe)
		var wErr error
		for _, b := range blobs {
			if _, err := bw.WriteString(b.oid); err != nil {
				wErr = err
				break
			}
			if err := bw.WriteByte('\n'); err != nil {
				wErr = err
				break
			}
		}
		if wErr == nil {
			wErr = bw.Flush()
		}
		if closeErr := stdinPipe.Close(); wErr == nil && closeErr != nil {
			wErr = closeErr
		}
		writeErrCh <- wErr
	}()

	abort := func(cause error) ([][]byte, error) {
		if cmd.Process != nil {
			_ = cmd.Process.Kill()
		}
		_ = stdoutPipe.Close()
		<-writeErrCh
		_ = cmd.Wait()
		return nil, cause
	}

	br := bufio.NewReader(stdoutPipe)
	contents := make([][]byte, len(blobs))
	var totalBytes int64

	for i, b := range blobs {
		headerLine, err := br.ReadString('\n')
		if err != nil {
			return abort(fmt.Errorf("git cat-file --batch header read for %q (%s): %w", b.relPath, b.oid, err))
		}
		headerLine = strings.TrimSuffix(headerLine, "\n")
		parts := strings.Split(headerLine, " ")
		if len(parts) == 2 && parts[1] == "missing" {
			return abort(fmt.Errorf("git cat-file --batch: missing blob object %s for %q", b.oid, b.relPath))
		}
		if len(parts) != 3 {
			return abort(fmt.Errorf("git cat-file --batch: unexpected header %q for %q", headerLine, b.relPath))
		}
		if parts[0] != b.oid {
			return abort(fmt.Errorf("git cat-file --batch: OID mismatch for %q (want %s, got %s)", b.relPath, b.oid, parts[0]))
		}
		if parts[1] != "blob" {
			return abort(fmt.Errorf("%s: expected blob object for %q, got %q", CodePkgUnsafeFile, b.relPath, parts[1]))
		}
		size, err := strconv.ParseInt(parts[2], 10, 64)
		if err != nil || size < 0 {
			return abort(fmt.Errorf("git cat-file --batch: invalid blob size %q for %q", parts[2], b.relPath))
		}
		if size > maxFileBytes {
			return abort(fmt.Errorf("%s: file %q exceeds max git blob size (%d > %d bytes)", CodePkgUnsafeFile, b.relPath, size, maxFileBytes))
		}
		if totalBytes+size > maxTotalBytes {
			return abort(fmt.Errorf("%s: git snapshot exceeds max total size (%d > %d bytes)", CodePkgUnsafeFile, totalBytes+size, maxTotalBytes))
		}

		buf := make([]byte, size)
		if _, err := io.ReadFull(br, buf); err != nil {
			return abort(fmt.Errorf("git cat-file --batch body read for %q (%s): %w", b.relPath, b.oid, err))
		}
		termByte, err := br.ReadByte()
		if err != nil || termByte != '\n' {
			return abort(fmt.Errorf("git cat-file --batch: missing trailing LF after blob %q (%s)", b.relPath, b.oid))
		}

		totalBytes += size
		contents[i] = buf
	}

	writeErr := <-writeErrCh
	waitErr := cmd.Wait()
	if waitErr != nil {
		errMsg := strings.TrimSpace(stderrBuf.String())
		if errMsg != "" {
			return nil, fmt.Errorf("git cat-file --batch failed: %s: %w", errMsg, waitErr)
		}
		return nil, fmt.Errorf("git cat-file --batch failed: %w", waitErr)
	}
	if writeErr != nil {
		return nil, fmt.Errorf("git cat-file --batch stdin write failed: %w", writeErr)
	}
	return contents, nil
}

// LoadProgramFromGitRef reads a clean raw Git object snapshot of gitRef scoped
// to repoDir (using `--no-replace-objects`, `ls-tree -r -z --full-tree`, and
// `cat-file --batch`), materializes `sheer.toml` and `*.sheer` files into a
// temporary directory, loads it via LoadProgramFromPath, and returns a
// LoadedPackage whose Cleanup removes the temporary directory.
func LoadProgramFromGitRef(repoDir, gitRef string) (*LoadedPackage, error) {
	if strings.TrimSpace(gitRef) == "" {
		return nil, errors.New("load git ref: empty git ref")
	}
	if strings.HasPrefix(gitRef, "-") {
		return nil, fmt.Errorf("invalid git ref %q: ref must not start with '-'", gitRef)
	}
	if strings.TrimSpace(repoDir) == "" {
		repoDir = "."
	}
	absRepo := canonicalFSPath(repoDir)

	gitBin, err := exec.LookPath("git")
	if err != nil {
		return nil, fmt.Errorf("git binary not found in PATH (required only for --git-base): %w", err)
	}
	if err := ensureMinGitVersion(gitBin); err != nil {
		return nil, err
	}

	tmpDir, err := os.MkdirTemp("", "sheer-git-ref-*")
	if err != nil {
		return nil, fmt.Errorf("create temp dir for git ref %q: %w", gitRef, err)
	}
	cleanup := func() {
		_ = os.RemoveAll(tmpDir)
	}

	extractErr := withEmptyHooksDir(func(hooksDir string) error {
		commitOID, err := resolveCommitOID(gitBin, hooksDir, absRepo, gitRef)
		if err != nil {
			return err
		}
		pkgPrefix, err := resolveRepoPrefix(gitBin, hooksDir, absRepo)
		if err != nil {
			return err
		}

		lsCmd := newHardenedGitCmd(gitBin, hooksDir, absRepo, "ls-tree", "-r", "-z", "--full-tree", commitOID)
		var stdoutBuf, stderrBuf bytes.Buffer
		lsCmd.Stdout = &stdoutBuf
		lsCmd.Stderr = &stderrBuf
		if err := lsCmd.Run(); err != nil {
			errMsg := strings.TrimSpace(stderrBuf.String())
			if errMsg != "" {
				return fmt.Errorf("git ls-tree %q failed: %s: %w", commitOID, errMsg, err)
			}
			return fmt.Errorf("git ls-tree %q failed: %w", commitOID, err)
		}

		entries, err := parseLsTreeZ(stdoutBuf.Bytes())
		if err != nil {
			return err
		}

		var selected []selectedGitBlob
		for _, entry := range entries {
			var relPath string
			if pkgPrefix != "" {
				if !strings.HasPrefix(entry.rawPath, pkgPrefix) {
					// Outside the scoped package subtree in a monorepo: ignore completely.
					continue
				}
				relPath = strings.TrimPrefix(entry.rawPath, pkgPrefix)
			} else {
				relPath = entry.rawPath
			}
			if shouldSkipGitRelPath(relPath) {
				continue
			}
			if err := validateGitTreeEntry(entry, relPath); err != nil {
				return err
			}
			if relPath == "sheer.toml" || strings.HasSuffix(relPath, ".sheer") {
				selected = append(selected, selectedGitBlob{
					relPath: relPath,
					oid:     entry.oid,
				})
			}
		}

		if len(selected) > maxGitFiles {
			return fmt.Errorf("%s: git snapshot contains %d files (max %d)", CodePkgUnsafeFile, len(selected), maxGitFiles)
		}

		slices.SortFunc(selected, func(a, b selectedGitBlob) int {
			return cmp.Compare(a.relPath, b.relPath)
		})

		contents, err := fetchGitBlobsBatch(gitBin, hooksDir, absRepo, selected, maxGitFileBytes, maxGitTotalBytes)
		if err != nil {
			return err
		}

		cleanDst := filepath.Clean(tmpDir)
		for i, item := range selected {
			relOS := filepath.FromSlash(item.relPath)
			target := filepath.Join(cleanDst, relOS)
			if !strings.HasPrefix(target, cleanDst+string(filepath.Separator)) {
				return fmt.Errorf("%s: git entry %q escapes temp directory", CodePkgUnsafeFile, item.relPath)
			}
			if err := os.MkdirAll(filepath.Dir(target), 0o755); err != nil {
				return err
			}
			if err := os.WriteFile(target, contents[i], 0o600); err != nil {
				return err
			}
		}
		return nil
	})
	if extractErr != nil {
		cleanup()
		return nil, extractErr
	}

	pkg, err := LoadProgramFromPath(tmpDir)
	if err != nil {
		cleanup()
		return nil, err
	}
	innerCleanup := pkg.Cleanup
	pkg.Cleanup = func() {
		if innerCleanup != nil {
			innerCleanup()
		}
		cleanup()
	}
	return pkg, nil
}

func readNormalizedManifest(manifestPath string) string {
	data, err := os.ReadFile(manifestPath)
	if err != nil {
		return ""
	}
	s := strings.ReplaceAll(string(data), "\r\n", "\n")
	s = strings.ReplaceAll(s, "\r", "\n")
	return s
}

func canonicalFSPath(p string) string {
	abs, err := filepath.Abs(p)
	if err != nil {
		return filepath.Clean(p)
	}
	if resolved, err := filepath.EvalSymlinks(abs); err == nil {
		abs = resolved
	}
	clean := filepath.Clean(abs)
	if runtime.GOOS == "windows" && len(clean) >= 2 && clean[1] == ':' {
		clean = strings.ToUpper(clean[:1]) + clean[1:]
	}
	return clean
}

func sameFSPath(a, b string) bool {
	ca := canonicalFSPath(a)
	cb := canonicalFSPath(b)
	if runtime.GOOS == "windows" {
		return strings.EqualFold(ca, cb)
	}
	return ca == cb
}

// FindGitRepoRoot resolves the enclosing Git repository root for dir via
// hardened `git rev-parse --show-toplevel`.
func FindGitRepoRoot(dir string) (string, error) {
	if strings.TrimSpace(dir) == "" {
		dir = "."
	}
	absDir := canonicalFSPath(dir)
	gitBin, err := exec.LookPath("git")
	if err != nil {
		return "", fmt.Errorf("git binary not found in PATH (required only for --git-base): %w", err)
	}
	if err := ensureMinGitVersion(gitBin); err != nil {
		return "", err
	}
	var rawRoot string
	runErr := withEmptyHooksDir(func(hooksDir string) error {
		cmd := newHardenedGitCmd(gitBin, hooksDir, absDir, "rev-parse", "--show-toplevel")
		var stdoutBuf, stderrBuf bytes.Buffer
		cmd.Stdout = &stdoutBuf
		cmd.Stderr = &stderrBuf
		if err := cmd.Run(); err != nil {
			errMsg := strings.TrimSpace(stderrBuf.String())
			if errMsg != "" {
				return fmt.Errorf("git rev-parse --show-toplevel in %q failed: %s: %w", absDir, errMsg, err)
			}
			return fmt.Errorf("git rev-parse --show-toplevel in %q failed: %w", absDir, err)
		}
		rawRoot = strings.TrimSpace(stdoutBuf.String())
		return nil
	})
	if runErr != nil {
		return "", runErr
	}
	if rawRoot == "" {
		return "", fmt.Errorf("git rev-parse --show-toplevel returned empty path for %q", absDir)
	}
	return canonicalFSPath(filepath.FromSlash(rawRoot)), nil
}

// FindPackageRoot locates the nearest ancestor directory of startDir (stopping at
// and including stopDir if non-empty) that contains a `sheer.toml` manifest file.
func FindPackageRoot(startDir, stopDir string) (string, bool) {
	cur := canonicalFSPath(startDir)
	var stop string
	if stopDir != "" {
		stop = canonicalFSPath(stopDir)
	}
	for {
		manifestPath := filepath.Join(cur, "sheer.toml")
		if info, err := os.Stat(manifestPath); err == nil && !info.IsDir() {
			return cur, true
		}
		if stop != "" && sameFSPath(cur, stop) {
			return "", false
		}
		parent := filepath.Dir(cur)
		if parent == cur {
			return "", false
		}
		cur = parent
	}
}

// LoadSingleFileFromGitRef reads a single `.sheer` file from raw Git objects
// at `<gitRef>:<relSlashPath>` using `rev-parse`, `ls-tree -z --full-tree`, and
// `cat-file --batch`, writes it to a temporary file, and loads it as a
// standalone Sheer package.
func LoadSingleFileFromGitRef(gitRoot, gitRef, relSlashPath string) (*LoadedPackage, error) {
	if strings.TrimSpace(gitRef) == "" {
		return nil, errors.New("load git file: empty git ref")
	}
	if strings.HasPrefix(gitRef, "-") {
		return nil, fmt.Errorf("invalid git ref %q: ref must not start with '-'", gitRef)
	}
	cleanRel := strings.TrimPrefix(relSlashPath, "./")
	if err := validateSafeRelSlashPath(cleanRel); err != nil {
		return nil, err
	}

	gitBin, err := exec.LookPath("git")
	if err != nil {
		return nil, fmt.Errorf("git binary not found in PATH (required only for --git-base): %w", err)
	}
	if err := ensureMinGitVersion(gitBin); err != nil {
		return nil, err
	}
	absRoot := canonicalFSPath(gitRoot)

	var blobContent []byte
	extractErr := withEmptyHooksDir(func(hooksDir string) error {
		commitOID, err := resolveCommitOID(gitBin, hooksDir, absRoot, gitRef)
		if err != nil {
			return err
		}
		prefix, err := resolveRepoPrefix(gitBin, hooksDir, absRoot)
		if err != nil {
			return err
		}
		treePath := prefix + cleanRel

		lsCmd := newHardenedGitCmd(gitBin, hooksDir, absRoot, "ls-tree", "-z", "--full-tree", commitOID, "--", treePath)
		var stdoutBuf, stderrBuf bytes.Buffer
		lsCmd.Stdout = &stdoutBuf
		lsCmd.Stderr = &stderrBuf
		if err := lsCmd.Run(); err != nil {
			errMsg := strings.TrimSpace(stderrBuf.String())
			if errMsg != "" {
				return fmt.Errorf("git ls-tree %q -- %q failed: %s: %w", commitOID, treePath, errMsg, err)
			}
			return fmt.Errorf("git ls-tree %q -- %q failed: %w", commitOID, treePath, err)
		}

		entries, err := parseLsTreeZ(stdoutBuf.Bytes())
		if err != nil {
			return err
		}
		var matched *gitTreeEntry
		for i := range entries {
			if entries[i].rawPath == treePath {
				matched = &entries[i]
				break
			}
		}
		if matched == nil {
			return fmt.Errorf("git ref %q does not contain file %q", gitRef, cleanRel)
		}
		if err := validateGitTreeEntry(*matched, cleanRel); err != nil {
			return err
		}

		contents, err := fetchGitBlobsBatch(gitBin, hooksDir, absRoot, []selectedGitBlob{
			{relPath: cleanRel, oid: matched.oid},
		}, maxGitFileBytes, maxGitFileBytes)
		if err != nil {
			return err
		}
		blobContent = contents[0]
		return nil
	})
	if extractErr != nil {
		return nil, extractErr
	}

	tmpDir, err := os.MkdirTemp("", "sheer-git-file-*")
	if err != nil {
		return nil, fmt.Errorf("create temp dir for git file %q: %w", cleanRel, err)
	}
	cleanup := func() {
		_ = os.RemoveAll(tmpDir)
	}

	baseName := filepath.Base(filepath.FromSlash(cleanRel))
	if !strings.HasSuffix(baseName, ".sheer") {
		baseName = "base.sheer"
	}
	tmpFile := filepath.Join(tmpDir, baseName)
	if err := os.WriteFile(tmpFile, blobContent, 0o600); err != nil {
		cleanup()
		return nil, fmt.Errorf("write temp git file %q: %w", tmpFile, err)
	}

	pkg, err := LoadProgramFromPath(tmpFile)
	if err != nil {
		cleanup()
		return nil, err
	}
	innerCleanup := pkg.Cleanup
	pkg.Cleanup = func() {
		if innerCleanup != nil {
			innerCleanup()
		}
		cleanup()
	}
	return pkg, nil
}
