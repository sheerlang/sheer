package pkg

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"strings"
)

// ResolveCacheRoot returns the root directory for Sheer's local package cache:
// $SHEER_CACHE_DIR if set and non-empty, otherwise os.UserCacheDir()/sheer.
func ResolveCacheRoot() (string, error) {
	if envDir := strings.TrimSpace(os.Getenv("SHEER_CACHE_DIR")); envDir != "" {
		abs, err := filepath.Abs(envDir)
		if err != nil {
			return "", WrapError(CodePkgGit, envDir, "failed to resolve SHEER_CACHE_DIR", err)
		}
		return filepath.Clean(abs), nil
	}
	userCache, err := os.UserCacheDir()
	if err != nil {
		return "", WrapError(CodePkgGit, "", "failed to determine OS user cache directory (set SHEER_CACHE_DIR)", err)
	}
	return filepath.Join(userCache, "sheer"), nil
}

func resolveEffectiveCacheRoot(override string) (string, error) {
	if strings.TrimSpace(override) != "" {
		abs, err := filepath.Abs(override)
		if err != nil {
			return "", WrapError(CodePkgGit, override, "failed to resolve cache directory", err)
		}
		return filepath.Clean(abs), nil
	}
	return ResolveCacheRoot()
}

// CacheURLHash computes the deterministic 64-char hex SHA-256 of canonicalURL.
func CacheURLHash(canonicalURL string) string {
	sum := sha256.Sum256([]byte(canonicalURL))
	return hex.EncodeToString(sum[:])
}

// CacheLockPath returns `<cacheRoot>/git/locks/<sha256(url)>.lock`.
func CacheLockPath(cacheRoot, canonicalURL string) string {
	return filepath.Join(cacheRoot, "git", "locks", CacheURLHash(canonicalURL)+".lock")
}

// CacheMirrorDir returns `<cacheRoot>/git/mirrors/<sha256(url)>.git`.
func CacheMirrorDir(cacheRoot, canonicalURL string) string {
	return filepath.Join(cacheRoot, "git", "mirrors", CacheURLHash(canonicalURL)+".git")
}

// CacheCheckoutDir returns `<cacheRoot>/git/checkouts/<ns>-<rev12>-<hash12>`.
func CacheCheckoutDir(cacheRoot, ns, rev, contentHash string) string {
	rev12 := rev
	if len(rev12) > 12 {
		rev12 = rev12[:12]
	}
	hashHex := strings.TrimPrefix(contentHash, "sha256:")
	hash12 := hashHex
	if len(hash12) > 12 {
		hash12 = hash12[:12]
	}
	return filepath.Join(cacheRoot, "git", "checkouts", fmt.Sprintf("%s-%s-%s", ns, rev12, hash12))
}

// CacheEmptyHooksDir ensures and verifies `<cacheRoot>/git/empty-hooks/`.
func CacheEmptyHooksDir(cacheRoot string) (string, error) {
	return EnsureEmptyHooksDir(filepath.Join(cacheRoot, "git", "empty-hooks"))
}

// makeTreeWritable ensures read-only 0o444 cache files can be removed cleanly
// on Windows before os.RemoveAll.
func makeTreeWritable(root string) {
	_ = filepath.WalkDir(root, func(p string, d fs.DirEntry, err error) error {
		if err != nil {
			return nil
		}
		if d.IsDir() {
			_ = os.Chmod(p, 0o700)
		} else {
			_ = os.Chmod(p, 0o600)
		}
		return nil
	})
}

func removeTreeForce(root string) error {
	makeTreeWritable(root)
	return os.RemoveAll(root)
}

// MaterializeCheckout writes a verified read-only (0o444) checkout of raw into
// `<cacheRoot>/git/checkouts/<ns>-<rev12>-<hash12>`.
//
// Callers should hold the per-URL kernel lock (AcquireFileLock). If the target
// checkout already exists and passes ReadLocalPackageFiles with matching
// ContentHash, MaterializeCheckout returns idempotently (Windows-safe). If the
// existing checkout is corrupt, it is removed and replaced atomically from a
// sibling temp staging directory.
func MaterializeCheckout(cacheRoot, ns, rev string, raw *RawPackageFiles) (string, error) {
	if raw == nil {
		return "", NewError(CodePkgGit, "", "cannot materialize nil package files")
	}
	checkoutsRoot := filepath.Join(cacheRoot, "git", "checkouts")
	if err := os.MkdirAll(checkoutsRoot, 0o755); err != nil {
		return "", WrapError(CodePkgGit, checkoutsRoot, "failed to create checkouts directory", err)
	}

	targetDir := CacheCheckoutDir(cacheRoot, ns, rev, raw.ContentHash)

	// Fast idempotent check: if targetDir already exists and matches expected hash, return it.
	if _, statErr := os.Stat(targetDir); statErr == nil {
		existing, readErr := ReadLocalPackageFiles(targetDir, true)
		if readErr == nil && existing.ContentHash == raw.ContentHash {
			return targetDir, nil
		}
		// Corrupt or partial checkout: remove and re-materialize cleanly.
		if rmErr := removeTreeForce(targetDir); rmErr != nil {
			return "", WrapError(CodePkgGit, targetDir, "failed to remove corrupt cache checkout", rmErr)
		}
	}

	stageDir, err := os.MkdirTemp(checkoutsRoot, ".tmp-"+ns+"-*")
	if err != nil {
		return "", WrapError(CodePkgGit, checkoutsRoot, "failed to create temp staging directory", err)
	}
	cleanupStage := true
	defer func() {
		if cleanupStage {
			_ = removeTreeForce(stageDir)
		}
	}()

	writeReadOnlyFile := func(rel string, data []byte) error {
		dst := filepath.Join(stageDir, filepath.FromSlash(rel))
		if err := os.MkdirAll(filepath.Dir(dst), 0o755); err != nil {
			return WrapError(CodePkgGit, dst, "failed to create parent directory in staging checkout", err)
		}
		if err := os.WriteFile(dst, data, 0o600); err != nil {
			return WrapError(CodePkgGit, dst, fmt.Sprintf("failed to write %q in staging checkout", rel), err)
		}
		if err := os.Chmod(dst, 0o444); err != nil {
			return WrapError(CodePkgGit, dst, fmt.Sprintf("failed to mark %q read-only", rel), err)
		}
		return nil
	}

	if err := writeReadOnlyFile("sheer.toml", raw.ManifestBytes); err != nil {
		return "", err
	}
	for _, sf := range raw.SourceFiles {
		if sf.IsTestFile {
			continue
		}
		if err := writeReadOnlyFile(sf.RelPath, sf.Bytes); err != nil {
			return "", err
		}
	}

	// Verify staging hash before publishing.
	stagedCheck, err := ReadLocalPackageFiles(stageDir, true)
	if err != nil {
		return "", WrapError(CodePkgHashMismatch, stageDir, "staged checkout failed verification", err)
	}
	if stagedCheck.ContentHash != raw.ContentHash {
		return "", NewError(CodePkgHashMismatch, stageDir,
			fmt.Sprintf("staged checkout hash mismatch for %q: expected %s, got %s", ns, raw.ContentHash, stagedCheck.ContentHash))
	}

	if err := os.Rename(stageDir, targetDir); err != nil {
		// Handle benign concurrent publication race on Windows/Unix: if targetDir
		// now exists and passes full hash verification, treat as success.
		if existing, readErr := ReadLocalPackageFiles(targetDir, true); readErr == nil && existing.ContentHash == raw.ContentHash {
			return targetDir, nil
		}
		return "", WrapError(CodePkgGit, targetDir, "failed to publish checkout into cache", err)
	}
	cleanupStage = false
	return targetDir, nil
}

// VerifyCachedCheckout loads a locked git package offline from `<cacheRoot>`
// via a single-read buffer and verifies its ContentHash matches expectedHash.
// Fails closed with SHR-PKG-CACHE-MISS if missing (naming `sheer fetch` or
// `sheer fetch --git-base <ref>` per C3) or SHR-PKG-HASH-MISMATCH if corrupt.
func VerifyCachedCheckout(cacheRoot, ns, rev, expectedHash, gitBaseRef string) (*RawPackageFiles, error) {
	targetDir := CacheCheckoutDir(cacheRoot, ns, rev, expectedHash)
	if _, err := os.Stat(targetDir); err != nil {
		if os.IsNotExist(err) {
			hint := "sheer fetch"
			if gitBaseRef != "" {
				hint = fmt.Sprintf("sheer fetch --git-base %s", gitBaseRef)
			}
			return nil, NewError(CodePkgCacheMiss, targetDir,
				fmt.Sprintf("cached checkout for package %q (%s) is missing; run `%s` to populate the cache", ns, rev[:min(12, len(rev))], hint))
		}
		return nil, WrapError(CodePkgHashMismatch, targetDir, fmt.Sprintf("failed to stat cached checkout for %q", ns), err)
	}

	raw, err := ReadLocalPackageFiles(targetDir, true)
	if err != nil {
		return nil, WrapError(CodePkgHashMismatch, targetDir,
			fmt.Sprintf("cached checkout for %q is corrupt (run `sheer fetch` to repair)", ns), err)
	}
	if raw.ContentHash != expectedHash {
		return nil, NewError(CodePkgHashMismatch, targetDir,
			fmt.Sprintf("cached checkout hash mismatch for %q: expected %s, got %s (run `sheer fetch` to repair)", ns, expectedHash, raw.ContentHash))
	}
	return raw, nil
}
