package verify

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"

	"github.com/sheerlang/sheer/internal/pkg"
	"github.com/sheerlang/sheer/internal/sir"
)

// CodePkgUnsafeFile marks forbidden Git tree entries (symlinks, gitlinks/submodules,
// non-regular modes, or escaping/malformed paths) rejected during snapshot extraction.
const CodePkgUnsafeFile = pkg.CodePkgUnsafeFile

// LoadedPackage represents a type-checked Sheer package loaded from either a
// filesystem path (directory or single `.sheer` file) or a Git ref snapshot.
type LoadedPackage struct {
	Program      *sir.Program
	Workspace    *pkg.LoadedWorkspace
	Dir          string
	ManifestRaw  string
	TargetModule string
	TargetFile   string
	Cleanup      func()
}

// Close invokes Cleanup if present. Safe to call multiple times or on nil.
func (lp *LoadedPackage) Close() {
	if lp != nil && lp.Cleanup != nil {
		fn := lp.Cleanup
		lp.Cleanup = nil
		fn()
	}
}

func loadedPackageFromWorkspace(prog *sir.Program, ws *pkg.LoadedWorkspace) *LoadedPackage {
	lp := &LoadedPackage{
		Program:   prog,
		Workspace: ws,
		Cleanup:   func() {},
	}
	if ws != nil {
		lp.Dir = ws.RootDir
		lp.TargetModule = ws.TargetModule
		lp.TargetFile = ws.TargetFile
		if ws.Root != nil && ws.Root.Raw != nil {
			lp.ManifestRaw = string(ws.Root.Raw.ManifestBytes)
		}
	}
	return lp
}

// LoadProgramFromPath loads and type-checks a Sheer package or single `.sheer`
// file offline via internal/pkg.
func LoadProgramFromPath(path string) (*LoadedPackage, error) {
	return LoadProgramFromPathWithOptions(path, pkg.LoadOptions{})
}

// LoadProgramFromPathWithOptions loads and type-checks a Sheer package or single
// `.sheer` file offline via internal/pkg with explicit LoadOptions (e.g. Locked).
func LoadProgramFromPathWithOptions(path string, opts pkg.LoadOptions) (*LoadedPackage, error) {
	if strings.TrimSpace(path) == "" {
		return nil, errors.New("load program: empty path")
	}
	absPath, err := filepath.Abs(path)
	if err != nil {
		return nil, fmt.Errorf("load program %q: %w", path, err)
	}
	prog, ws, err := pkg.CheckTarget(absPath, opts)
	if err != nil {
		return nil, fmt.Errorf("load program %q: %w", path, err)
	}
	return loadedPackageFromWorkspace(prog, ws), nil
}

// LoadProgramFromGitRef loads a historical Git commit snapshot of repoDir at
// gitRef completely offline via internal/pkg (C2, C3).
func LoadProgramFromGitRef(repoDir, gitRef string) (*LoadedPackage, error) {
	return LoadProgramFromGitRefWithOptions(repoDir, gitRef, pkg.LoadOptions{})
}

// LoadProgramFromGitRefWithOptions loads a historical Git commit snapshot of
// repoDir at gitRef completely offline via internal/pkg with explicit LoadOptions.
func LoadProgramFromGitRefWithOptions(repoDir, gitRef string, opts pkg.LoadOptions) (*LoadedPackage, error) {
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
	prog, ws, err := pkg.CheckGitRef(absRepo, gitRef, opts)
	if err != nil {
		return nil, err
	}
	return loadedPackageFromWorkspace(prog, ws), nil
}

// LoadSingleFileFromGitRef reads a single `.sheer` file from raw Git objects
// at `<gitRef>:<relSlashPath>` via internal/pkg.
func LoadSingleFileFromGitRef(gitRoot, gitRef, relSlashPath string) (*LoadedPackage, error) {
	if strings.TrimSpace(gitRef) == "" {
		return nil, errors.New("load git file: empty git ref")
	}
	if strings.HasPrefix(gitRef, "-") {
		return nil, fmt.Errorf("invalid git ref %q: ref must not start with '-'", gitRef)
	}
	normRel := strings.ReplaceAll(strings.TrimSpace(relSlashPath), "\\", "/")
	for strings.HasPrefix(normRel, "./") {
		normRel = normRel[2:]
	}
	if strings.TrimSpace(gitRoot) == "" {
		gitRoot = "."
	}
	absRoot := canonicalFSPath(gitRoot)

	// Even when a caller targets a non-.sheer path (such as a committed symlink
	// entry), inspect the raw tree first so symlinks/submodules always fail closed
	// with SHR-PKG-UNSAFE-FILE.
	if !strings.HasSuffix(normRel, ".sheer") && pkg.ValidatePackageRelPath(normRel) == nil {
		if unsafeErr := checkGitTargetNotUnsafe(absRoot, gitRef, normRel); unsafeErr != nil {
			return nil, unsafeErr
		}
	}

	prog, ws, err := pkg.CheckSingleFileFromGitRef(absRoot, gitRef, normRel)
	if err != nil {
		return nil, err
	}
	return loadedPackageFromWorkspace(prog, ws), nil
}

func checkGitTargetNotUnsafe(absRepo, gitRef, normRel string) error {
	tmpHooks, err := os.MkdirTemp("", "sheer-empty-hooks-*")
	if err != nil {
		return nil
	}
	defer func() {
		_ = os.RemoveAll(tmpHooks)
	}()
	hooksDir, err := pkg.EnsureEmptyHooksDir(tmpHooks)
	if err != nil {
		return nil
	}
	ctx := context.Background()
	commitOID, err := pkg.ResolveGitCommitOID(ctx, absRepo, gitRef, hooksDir)
	if err != nil {
		return nil
	}
	entries, err := pkg.ReadGitTreeEntries(ctx, absRepo, commitOID, hooksDir)
	if err != nil {
		return nil
	}
	return pkg.CheckGitPathNoUnsafePrefix(entries, normRel)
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
// hardened `git rev-parse --show-toplevel` reusing internal/pkg's Git hardening.
func FindGitRepoRoot(dir string) (string, error) {
	if strings.TrimSpace(dir) == "" {
		dir = "."
	}
	absDir := canonicalFSPath(dir)
	ctx := context.Background()
	if err := pkg.CheckMinGitVersion(ctx); err != nil {
		return "", err
	}
	gitBin, err := exec.LookPath("git")
	if err != nil {
		return "", fmt.Errorf("git binary not found in PATH (required only for --git-base): %w", err)
	}

	tmpHooks, err := os.MkdirTemp("", "sheer-empty-hooks-*")
	if err != nil {
		return "", fmt.Errorf("create empty git hooks dir: %w", err)
	}
	defer func() {
		_ = os.RemoveAll(tmpHooks)
	}()
	hooksDir, err := pkg.EnsureEmptyHooksDir(tmpHooks)
	if err != nil {
		return "", err
	}

	cmd := exec.CommandContext(ctx, gitBin,
		"--no-replace-objects",
		"-c", "protocol.allow=never",
		"-c", "core.fsmonitor=false",
		"-c", "submodule.recurse=false",
		"-c", "core.hooksPath="+hooksDir,
		"-C", absDir,
		"rev-parse", "--show-toplevel",
	)
	cmd.Env = pkg.CleanGitEnv("")
	var stdoutBuf, stderrBuf bytes.Buffer
	cmd.Stdout = &stdoutBuf
	cmd.Stderr = &stderrBuf
	if err := cmd.Run(); err != nil {
		errMsg := strings.TrimSpace(stderrBuf.String())
		if errMsg != "" {
			return "", fmt.Errorf("git rev-parse --show-toplevel in %q failed: %s: %w", absDir, errMsg, err)
		}
		return "", fmt.Errorf("git rev-parse --show-toplevel in %q failed: %w", absDir, err)
	}
	rawRoot := strings.TrimSpace(stdoutBuf.String())
	if rawRoot == "" {
		return "", fmt.Errorf("git rev-parse --show-toplevel returned empty path for %q", absDir)
	}
	return canonicalFSPath(filepath.FromSlash(rawRoot)), nil
}

// FindPackageRoot locates the nearest ancestor directory of startDir (stopping at
// and including stopDir if non-empty) that contains a regular `sheer.toml` manifest file.
func FindPackageRoot(startDir, stopDir string) (string, bool) {
	cur := canonicalFSPath(startDir)
	var stop string
	if stopDir != "" {
		stop = canonicalFSPath(stopDir)
	}
	for {
		manifestPath := filepath.Join(cur, "sheer.toml")
		if info, err := os.Lstat(manifestPath); err == nil && info.Mode().IsRegular() {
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
