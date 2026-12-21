package pkg

import (
	"context"
	"fmt"
	"os"
	"path/filepath"
	"strings"

	"github.com/sheerlang/sheer/internal/sir"
)

const singleFileSyntheticManifest = `[package]
name = "sheer-single"
version = "0.0.1"
edition = "2026"
`

func newResolver(ctx context.Context, mode resolveMode, asDep, locked bool, cacheDir string) *resolver {
	if ctx == nil {
		ctx = context.Background()
	}
	return &resolver{
		ctx:           ctx,
		mode:          mode,
		asDependency:  asDep,
		lockedFlag:    locked,
		cacheRoot:     cacheDir,
		usedOverrides: make(map[string]bool),
		nodesByNS:     make(map[string]*resolvedNode),
		visitState:    make(map[string]int),
		tagCache:      make(map[string]string),
		fetchedCache:  make(map[string]bool),
	}
}

// LoadWorkspace loads and verifies a local Sheer workspace completely offline.
//   - Zero git dependencies + no sheer.lock: succeeds with zero ceremony.
//   - Zero git dependencies + stale sheer.lock with entries: fails closed (SHR-PKG-LOCK-OUTDATED).
//   - >= 1 git dependency: requires sheer.lock (SHR-PKG-LOCK-MISSING), verifies exact
//     manifest-graph consistency (SHR-PKG-LOCK-OUTDATED), and loads single-read verified
//     checkouts from cache (SHR-PKG-CACHE-MISS / SHR-PKG-HASH-MISMATCH).
func LoadWorkspace(rootDir string, opts LoadOptions) (*LoadedWorkspace, error) {
	if strings.TrimSpace(rootDir) == "" {
		rootDir = "."
	}
	absRoot := canonicalFSPath(rootDir)
	r := newResolver(context.Background(), modeOffline, opts.AsDependency, opts.Locked, opts.CacheDir)
	r.localRootDir = absRoot
	return r.resolve()
}

// LoadTarget loads either a workspace directory (containing sheer.toml) or a
// single `.sheer` source file completely offline with zero temporary files.
func LoadTarget(targetPath string, opts LoadOptions) (*LoadedWorkspace, error) {
	if strings.TrimSpace(targetPath) == "" {
		return nil, NewError(CodeManifestSyntax, "", "target path must not be empty")
	}
	absPath, err := filepath.Abs(targetPath)
	if err != nil {
		return nil, WrapError(CodeManifestSyntax, targetPath, "failed to resolve target path", err)
	}
	info, err := os.Stat(absPath)
	if err != nil {
		return nil, WrapError(CodeManifestSyntax, absPath, "failed to stat target path", err)
	}
	if info.IsDir() {
		return LoadWorkspace(absPath, opts)
	}

	base := filepath.Base(absPath)
	if !strings.HasSuffix(base, ".sheer") {
		return nil, NewError(CodeManifestSyntax, absPath,
			fmt.Sprintf("target %q must be a workspace directory or a `.sheer` file", targetPath))
	}
	if err := ValidatePackageRelPath(base); err != nil {
		return nil, err
	}

	var totalBytes int64
	rawBytes, err := readBoundedRegularFile(absPath, base, &totalBytes)
	if err != nil {
		return nil, err
	}
	normSrc, err := NormalizeSourceBytes(base, rawBytes)
	if err != nil {
		return nil, err
	}

	normManifest := []byte(singleFileSyntheticManifest)
	manifest, err := parseManifestStrict("sheer.toml", normManifest)
	if err != nil {
		return nil, err
	}

	srcFile := RawSourceFile{
		RelPath:    base,
		Bytes:      normSrc,
		IsTestFile: sir.IsTestFilePath(base),
	}
	rawPkg := &RawPackageFiles{
		Dir:           filepath.Dir(absPath),
		ManifestBytes: normManifest,
		SourceFiles:   []RawSourceFile{srcFile},
		ContentHash:   ComputePackageHash(normManifest, []RawSourceFile{srcFile}),
	}
	rootPkg := &LoadedPackage{
		CanonicalName: manifest.CanonicalName,
		PackageName:   manifest.PackageName,
		Dir:           filepath.Dir(absPath),
		IsRoot:        true,
		Source:        SourceRoot,
		Manifest:      manifest,
		Raw:           rawPkg,
		DepTargets:    make(map[string]string),
	}
	return &LoadedWorkspace{
		RootDir:     filepath.Dir(absPath),
		Root:        rootPkg,
		Packages:    []*LoadedPackage{rootPkg},
		PackageByNS: map[string]*LoadedPackage{rootPkg.CanonicalName: rootPkg},
	}, nil
}

// LoadGitRefWorkspace loads a historical Git commit snapshot of repoDir at
// gitRef completely offline (C2):
//   - Resolves commitOID and repo prefix via hardened `--no-replace-objects` git.
//   - Reads root manifest, root sources, root sheer.lock, AND all intra-repo
//     relative path dependencies directly from commitOID's Git tree via
//     `ls-tree -r -z --full-tree` + `cat-file --batch` (never worktree fallback).
//   - Rejects repo-escaping path deps with SHR-DIFF-GITBASE-OUTSIDE-REPO and
//     symlinks/submodules with SHR-PKG-UNSAFE-FILE.
//   - Loads locked git dependencies offline from cache (missing cache entries
//     explicitly name `sheer fetch --git-base <ref>` per C3).
func LoadGitRefWorkspace(repoDir, gitRef string, opts LoadOptions) (*LoadedWorkspace, error) {
	if strings.TrimSpace(repoDir) == "" {
		repoDir = "."
	}
	absRepo := canonicalFSPath(repoDir)
	ctx := context.Background()

	var ws *LoadedWorkspace
	runErr := withTempEmptyHooksDir(func(hooksDir string) error {
		commitOID, err := ResolveGitCommitOID(ctx, absRepo, gitRef, hooksDir)
		if err != nil {
			return err
		}
		pkgPrefix, err := ResolveGitRepoPrefix(ctx, absRepo, hooksDir)
		if err != nil {
			return err
		}
		entries, err := ReadGitTreeEntries(ctx, absRepo, commitOID, hooksDir)
		if err != nil {
			return err
		}

		r := newResolver(ctx, modeOffline, opts.AsDependency, opts.Locked, opts.CacheDir)
		r.gitRefSrc = &gitRefSource{
			repoDir:   absRepo,
			gitRef:    gitRef,
			commitOID: commitOID,
			pkgPrefix: pkgPrefix,
			entries:   entries,
			hooksDir:  hooksDir,
		}
		loaded, err := r.resolve()
		if err != nil {
			return err
		}
		ws = loaded
		return nil
	})
	if runErr != nil {
		return nil, runErr
	}
	return ws, nil
}

// LockWorkspace resolves and fetches all transitive git dependencies online,
// enforces imposter-commit reachability (M1), materializes verified cache
// checkouts, and writes canonical LF-only sheer.lock (or removes stale
// sheer.lock if zero git dependencies remain).
func LockWorkspace(ctx context.Context, rootDir string, opts LockOptions) (*LoadedWorkspace, error) {
	if strings.TrimSpace(rootDir) == "" {
		rootDir = "."
	}
	absRoot := canonicalFSPath(rootDir)
	r := newResolver(ctx, modeLock, opts.AsDependency, false, opts.CacheDir)
	r.localRootDir = absRoot
	ws, err := r.resolve()
	if err != nil {
		return nil, err
	}

	lockPath := filepath.Join(absRoot, "sheer.lock")
	if ws.LockFile == nil || len(ws.LockFile.Packages) == 0 {
		// Remove stale sheer.lock if present when zero git deps remain.
		if _, statErr := os.Lstat(lockPath); statErr == nil {
			if rmErr := os.Remove(lockPath); rmErr != nil {
				return nil, WrapError(CodePkgGit, lockPath, "failed to remove stale sheer.lock", rmErr)
			}
		}
		return ws, nil
	}

	formatted := FormatLockFile(ws.LockFile)
	if err := writeFileAtomic(lockPath, formatted); err != nil {
		return nil, WrapError(CodePkgGit, lockPath, "failed to write sheer.lock", err)
	}
	return ws, nil
}

// FetchWorkspace fetches and materializes all locked git dependencies into
// `<CACHE_ROOT>` without mutating sheer.lock:
//   - When opts.Locked is true, re-verifies upstream `ls-remote` tag peels match
//     locked revs (SHR-PKG-LOCK-OUTDATED on drift).
//   - Repairs corrupt cached checkouts atomically (P1-9).
//   - When opts.GitBase is non-empty (C3), reads sheer.lock and manifests from
//     `<opts.GitBase>`'s Git commit tree and populates the cache for that commit.
func FetchWorkspace(ctx context.Context, rootDir string, opts FetchOptions) (*LoadedWorkspace, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	if strings.TrimSpace(rootDir) == "" {
		rootDir = "."
	}
	absRoot := canonicalFSPath(rootDir)

	if opts.GitBase != "" {
		var ws *LoadedWorkspace
		runErr := withTempEmptyHooksDir(func(hooksDir string) error {
			commitOID, err := ResolveGitCommitOID(ctx, absRoot, opts.GitBase, hooksDir)
			if err != nil {
				return err
			}
			pkgPrefix, err := ResolveGitRepoPrefix(ctx, absRoot, hooksDir)
			if err != nil {
				return err
			}
			entries, err := ReadGitTreeEntries(ctx, absRoot, commitOID, hooksDir)
			if err != nil {
				return err
			}

			r := newResolver(ctx, modeFetch, opts.AsDependency, opts.Locked, opts.CacheDir)
			r.gitRefSrc = &gitRefSource{
				repoDir:   absRoot,
				gitRef:    opts.GitBase,
				commitOID: commitOID,
				pkgPrefix: pkgPrefix,
				entries:   entries,
				hooksDir:  hooksDir,
			}
			loaded, err := r.resolve()
			if err != nil {
				return err
			}
			ws = loaded
			return nil
		})
		if runErr != nil {
			return nil, runErr
		}
		return ws, nil
	}

	r := newResolver(ctx, modeFetch, opts.AsDependency, opts.Locked, opts.CacheDir)
	r.localRootDir = absRoot
	return r.resolve()
}

func writeFileAtomic(dst string, data []byte) error {
	dir := filepath.Dir(dst)
	tmp, err := os.CreateTemp(dir, ".sheer-lock-*")
	if err != nil {
		return err
	}
	tmpName := tmp.Name()
	cleanup := true
	defer func() {
		if cleanup {
			_ = os.Remove(tmpName)
		}
	}()

	if _, err := tmp.Write(data); err != nil {
		_ = tmp.Close()
		return err
	}
	if err := tmp.Close(); err != nil {
		return err
	}
	if err := os.Rename(tmpName, dst); err != nil {
		return err
	}
	cleanup = false
	return nil
}
