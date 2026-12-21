package verify

import (
	"archive/tar"
	"bytes"
	"errors"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"

	"github.com/sheerlang/sheer/internal/sir"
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

// LoadProgramFromGitRef exports a clean snapshot of gitRef from repoDir using
// `git archive --format=tar <gitRef>` and pure-Go `archive/tar` extraction into
// a temporary directory, loads it via LoadProgramFromPath, and returns a
// LoadedPackage whose Cleanup removes the temporary directory.
func LoadProgramFromGitRef(repoDir, gitRef string) (*LoadedPackage, error) {
	if strings.TrimSpace(gitRef) == "" {
		return nil, errors.New("load git ref: empty git ref")
	}
	if strings.TrimSpace(repoDir) == "" {
		repoDir = "."
	}
	absRepo, err := filepath.Abs(repoDir)
	if err != nil {
		return nil, fmt.Errorf("resolve git repo dir %q: %w", repoDir, err)
	}

	gitBin, err := exec.LookPath("git")
	if err != nil {
		return nil, fmt.Errorf("git binary not found in PATH (required only for --git-base): %w", err)
	}

	// Reject option-like refs to prevent argument injection into `git archive`.
	if strings.HasPrefix(gitRef, "-") {
		return nil, fmt.Errorf("invalid git ref %q: ref must not start with '-'", gitRef)
	}

	tmpDir, err := os.MkdirTemp("", "sheer-git-ref-*")
	if err != nil {
		return nil, fmt.Errorf("create temp dir for git ref %q: %w", gitRef, err)
	}
	cleanup := func() {
		_ = os.RemoveAll(tmpDir)
	}

	cmd := exec.Command(gitBin, "-C", absRepo, "archive", "--format=tar", gitRef)
	var stdoutBuf, stderrBuf bytes.Buffer
	cmd.Stdout = &stdoutBuf
	cmd.Stderr = &stderrBuf
	if err := cmd.Run(); err != nil {
		cleanup()
		errMsg := strings.TrimSpace(stderrBuf.String())
		if errMsg != "" {
			return nil, fmt.Errorf("git archive %q failed: %s: %w", gitRef, errMsg, err)
		}
		return nil, fmt.Errorf("git archive %q failed: %w", gitRef, err)
	}

	if err := extractTarArchive(bytes.NewReader(stdoutBuf.Bytes()), tmpDir); err != nil {
		cleanup()
		return nil, fmt.Errorf("extract git archive for %q: %w", gitRef, err)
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

func extractTarArchive(r io.Reader, dstDir string) error {
	cleanDst := filepath.Clean(dstDir)
	tr := tar.NewReader(r)
	for {
		hdr, err := tr.Next()
		if errors.Is(err, io.EOF) {
			return nil
		}
		if err != nil {
			return err
		}
		if hdr == nil {
			continue
		}
		// Skip PAX global/extended headers and symlinks/special entries.
		if hdr.Typeflag == tar.TypeXGlobalHeader || hdr.Typeflag == tar.TypeXHeader {
			continue
		}
		rel := filepath.Clean(filepath.FromSlash(hdr.Name))
		if rel == "." || rel == "" {
			continue
		}
		if filepath.IsAbs(rel) || strings.HasPrefix(rel, ".."+string(filepath.Separator)) || rel == ".." {
			return fmt.Errorf("unsafe tar entry path %q", hdr.Name)
		}
		target := filepath.Join(cleanDst, rel)
		if !strings.HasPrefix(target, cleanDst+string(filepath.Separator)) {
			return fmt.Errorf("tar entry %q escapes destination directory", hdr.Name)
		}

		switch hdr.Typeflag {
		case tar.TypeDir:
			if err := os.MkdirAll(target, 0o755); err != nil {
				return err
			}
		case tar.TypeReg:
			if err := os.MkdirAll(filepath.Dir(target), 0o755); err != nil {
				return err
			}
			f, err := os.OpenFile(target, os.O_CREATE|os.O_WRONLY|os.O_TRUNC, 0o644)
			if err != nil {
				return err
			}
			_, copyErr := io.Copy(f, tr)
			closeErr := f.Close()
			if copyErr != nil {
				return copyErr
			}
			if closeErr != nil {
				return closeErr
			}
		}
	}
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
// `git rev-parse --show-toplevel`.
func FindGitRepoRoot(dir string) (string, error) {
	if strings.TrimSpace(dir) == "" {
		dir = "."
	}
	absDir := canonicalFSPath(dir)
	gitBin, err := exec.LookPath("git")
	if err != nil {
		return "", fmt.Errorf("git binary not found in PATH (required only for --git-base): %w", err)
	}
	cmd := exec.Command(gitBin, "-C", absDir, "rev-parse", "--show-toplevel")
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

// LoadSingleFileFromGitRef extracts a single `.sheer` file at `<gitRef>:<relSlashPath>`
// using `git show` into a temporary file and loads it as a standalone Sheer package.
func LoadSingleFileFromGitRef(gitRoot, gitRef, relSlashPath string) (*LoadedPackage, error) {
	if strings.TrimSpace(gitRef) == "" {
		return nil, errors.New("load git file: empty git ref")
	}
	if strings.HasPrefix(gitRef, "-") {
		return nil, fmt.Errorf("invalid git ref %q: ref must not start with '-'", gitRef)
	}
	gitBin, err := exec.LookPath("git")
	if err != nil {
		return nil, fmt.Errorf("git binary not found in PATH (required only for --git-base): %w", err)
	}
	absRoot := canonicalFSPath(gitRoot)
	spec := gitRef + ":" + strings.TrimPrefix(relSlashPath, "./")

	cmd := exec.Command(gitBin, "-C", absRoot, "show", spec)
	var stdoutBuf, stderrBuf bytes.Buffer
	cmd.Stdout = &stdoutBuf
	cmd.Stderr = &stderrBuf
	if err := cmd.Run(); err != nil {
		errMsg := strings.TrimSpace(stderrBuf.String())
		if errMsg != "" {
			return nil, fmt.Errorf("git show %q failed: %s: %w", spec, errMsg, err)
		}
		return nil, fmt.Errorf("git show %q failed: %w", spec, err)
	}

	tmpDir, err := os.MkdirTemp("", "sheer-git-file-*")
	if err != nil {
		return nil, fmt.Errorf("create temp dir for git file %q: %w", spec, err)
	}
	cleanup := func() {
		_ = os.RemoveAll(tmpDir)
	}

	baseName := filepath.Base(filepath.FromSlash(relSlashPath))
	if !strings.HasSuffix(baseName, ".sheer") {
		baseName = "base.sheer"
	}
	tmpFile := filepath.Join(tmpDir, baseName)
	if err := os.WriteFile(tmpFile, stdoutBuf.Bytes(), 0o600); err != nil {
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
