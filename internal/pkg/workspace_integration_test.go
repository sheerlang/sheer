package pkg

import (
	"bytes"
	"context"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/sheerlang/sheer/internal/cst"
)

// -----------------------------------------------------------------------------
// Offline Local Git Test Harness
// -----------------------------------------------------------------------------

func runTestGit(t *testing.T, dir string, args ...string) string {
	t.Helper()
	cmd := exec.Command("git", args...)
	cmd.Dir = dir
	cmd.Env = append(CleanGitEnv("file"),
		"GIT_AUTHOR_NAME=Sheer Test",
		"GIT_AUTHOR_EMAIL=test@sheer.local",
		"GIT_COMMITTER_NAME=Sheer Test",
		"GIT_COMMITTER_EMAIL=test@sheer.local",
	)
	var out, errBuf bytes.Buffer
	cmd.Stdout = &out
	cmd.Stderr = &errBuf
	if err := cmd.Run(); err != nil {
		t.Fatalf("git %v in %s failed: %v\nstderr: %s", args, dir, err, errBuf.String())
	}
	return strings.TrimSpace(out.String())
}

func initTestRepo(t *testing.T, dir string) {
	t.Helper()
	if err := os.MkdirAll(dir, 0o755); err != nil {
		t.Fatalf("mkdir %s: %v", dir, err)
	}
	runTestGit(t, dir, "init", "-b", "main")
	runTestGit(t, dir, "config", "core.autocrlf", "false")
	runTestGit(t, dir, "config", "user.name", "Sheer Test")
	runTestGit(t, dir, "config", "user.email", "test@sheer.local")
}

func writeTestFiles(t *testing.T, root string, files map[string]string) {
	t.Helper()
	for rel, content := range files {
		full := filepath.Join(root, filepath.FromSlash(rel))
		if err := os.MkdirAll(filepath.Dir(full), 0o755); err != nil {
			t.Fatalf("mkdir for %s: %v", full, err)
		}
		if err := os.WriteFile(full, []byte(content), 0o600); err != nil {
			t.Fatalf("write %s: %v", full, err)
		}
	}
}

func commitAll(t *testing.T, dir, msg string) string {
	t.Helper()
	runTestGit(t, dir, "add", "-A")
	runTestGit(t, dir, "commit", "-m", msg)
	return runTestGit(t, dir, "rev-parse", "HEAD")
}

func mustFileURL(t *testing.T, dir string) string {
	t.Helper()
	u, err := FileURLFromDir(dir)
	if err != nil {
		t.Fatalf("FileURLFromDir(%s): %v", dir, err)
	}
	return u
}

func makeMinimalManifest(name string, extra string) string {
	return fmt.Sprintf("[package]\nname = %q\nversion = \"0.1.0\"\nedition = \"2026\"\n%s", name, extra)
}

// -----------------------------------------------------------------------------
// C4: LF Git Base vs CRLF Worktree Identical Hash, Bare \r Rejected, CRLF Lock
// -----------------------------------------------------------------------------

func TestC4LFGitBaseVsCRLFWorktreeAndLock(t *testing.T) {
	tmp := t.TempDir()
	cacheDir := filepath.Join(tmp, "cache")

	// Create a local git repo with LF files.
	repoDir := filepath.Join(tmp, "repo")
	initTestRepo(t, repoDir)
	manifestLF := makeMinimalManifest("app", "\n[dependencies]\nlib = { path = \"lib\" }\n")
	libManifestLF := makeMinimalManifest("lib", "")
	appSrcLF := "module app\n\npub fn main() -> Int64 { 1 }\n"
	libSrcLF := "module lib\n\npub fn val() -> Int64 { 42 }\n"
	writeTestFiles(t, repoDir, map[string]string{
		"sheer.toml":     manifestLF,
		"src/app.sheer":  appSrcLF,
		"lib/sheer.toml": libManifestLF,
		"lib/lib.sheer":  libSrcLF,
	})
	commitAll(t, repoDir, "initial LF")

	// Load base commit (LF).
	baseWS, err := LoadGitRefWorkspace(repoDir, "HEAD", LoadOptions{CacheDir: cacheDir})
	if err != nil {
		t.Fatalf("LoadGitRefWorkspace failed: %v", err)
	}

	// Overwrite worktree files with CRLF.
	writeTestFiles(t, repoDir, map[string]string{
		"sheer.toml":     strings.ReplaceAll(manifestLF, "\n", "\r\n"),
		"src/app.sheer":  strings.ReplaceAll(appSrcLF, "\n", "\r\n"),
		"lib/sheer.toml": strings.ReplaceAll(libManifestLF, "\n", "\r\n"),
		"lib/lib.sheer":  strings.ReplaceAll(libSrcLF, "\n", "\r\n"),
	})

	wtWS, err := LoadWorkspace(repoDir, LoadOptions{CacheDir: cacheDir})
	if err != nil {
		t.Fatalf("LoadWorkspace CRLF failed: %v", err)
	}

	if baseWS.Root.Raw.ContentHash != wtWS.Root.Raw.ContentHash {
		t.Fatalf("C4 root hash mismatch between LF git base (%s) and CRLF worktree (%s)",
			baseWS.Root.Raw.ContentHash, wtWS.Root.Raw.ContentHash)
	}
	if baseWS.PackageByNS["lib"].Raw.ContentHash != wtWS.PackageByNS["lib"].Raw.ContentHash {
		t.Fatalf("C4 path dep hash mismatch between LF git base (%s) and CRLF worktree (%s)",
			baseWS.PackageByNS["lib"].Raw.ContentHash, wtWS.PackageByNS["lib"].Raw.ContentHash)
	}

	// Bare \r in sheer.toml fails closed with SHR-MANIFEST-SYNTAX.
	badDir := filepath.Join(tmp, "bad_cr")
	writeTestFiles(t, badDir, map[string]string{
		"sheer.toml": "[package]\rname = \"bad\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
		"a.sheer":    "module bad\n",
	})
	if _, err := LoadWorkspace(badDir, LoadOptions{CacheDir: cacheDir}); ErrorCode(err) != CodeManifestSyntax {
		t.Fatalf("expected %s for bare \\r in sheer.toml, got %v", CodeManifestSyntax, err)
	}

	// Test CRLF sheer.lock acceptance with a real git dep.
	depRepo := filepath.Join(tmp, "dep_repo")
	initTestRepo(t, depRepo)
	writeTestFiles(t, depRepo, map[string]string{
		"sheer.toml": makeMinimalManifest("dep-a", ""),
		"lib.sheer":  "module dep_a\n",
	})
	commitAll(t, depRepo, "v1")
	runTestGit(t, depRepo, "tag", "v1.0")
	depURL := mustFileURL(t, depRepo)

	appDir := filepath.Join(tmp, "app_crlf_lock")
	writeTestFiles(t, appDir, map[string]string{
		"sheer.toml": makeMinimalManifest("app", fmt.Sprintf("\n[dependencies]\ndep_a = { git = %q, tag = \"v1.0\" }\n", depURL)),
		"main.sheer": "module app\n",
	})
	if _, err := LockWorkspace(context.Background(), appDir, LockOptions{CacheDir: cacheDir}); err != nil {
		t.Fatalf("LockWorkspace failed: %v", err)
	}
	lockPath := filepath.Join(appDir, "sheer.lock")
	lfBytes, err := os.ReadFile(lockPath)
	if err != nil {
		t.Fatalf("read sheer.lock: %v", err)
	}
	// Rewrite sheer.lock with CRLF.
	if err := os.WriteFile(lockPath, bytes.ReplaceAll(lfBytes, []byte("\n"), []byte("\r\n")), 0o600); err != nil {
		t.Fatalf("write CRLF sheer.lock: %v", err)
	}
	if _, err := LoadWorkspace(appDir, LoadOptions{CacheDir: cacheDir, Locked: true}); err != nil {
		t.Fatalf("LoadWorkspace with CRLF sheer.lock failed: %v", err)
	}
}

// -----------------------------------------------------------------------------
// C5: Monorepo path-in-git Merged Across Two Routes, Repo Escape Rejected,
//     Dependency sheer.lock Ignored
// -----------------------------------------------------------------------------

func TestC5MonorepoPathInGitAndDepLockIgnored(t *testing.T) {
	tmp := t.TempDir()
	cacheDir := filepath.Join(tmp, "cache")

	monoRepo := filepath.Join(tmp, "mono")
	initTestRepo(t, monoRepo)
	writeTestFiles(t, monoRepo, map[string]string{
		"pkg_a/sheer.toml": makeMinimalManifest("pkg-a", "\n[dependencies]\nshared = { path = \"../shared\" }\n"),
		"pkg_a/a.sheer":    "module pkg_a\n",
		// Put a bogus/garbage sheer.lock inside pkg_a to verify dependency sheer.lock is IGNORED!
		"pkg_a/sheer.lock": "THIS IS NOT EVEN VALID TOML {{{{{\n",

		"pkg_b/sheer.toml": makeMinimalManifest("pkg-b", "\n[dependencies]\nshared = { path = \"../shared\" }\n"),
		"pkg_b/b.sheer":    "module pkg_b\n",

		"shared/sheer.toml":     makeMinimalManifest("shared", ""),
		"shared/s.sheer":        "module shared\n",
		"shared/s_test.sheer":   "module shared\n// test file must be excluded for deps (P2)\n",

		// Package whose relative path escapes the monorepo root.
		"esc/sheer.toml": makeMinimalManifest("esc", "\n[dependencies]\nevil = { path = \"../../outside\" }\n"),
		"esc/e.sheer":    "module esc\n",
	})
	commitAll(t, monoRepo, "monorepo init")
	runTestGit(t, monoRepo, "tag", "v1.0")
	monoURL := mustFileURL(t, monoRepo)

	rootDir := filepath.Join(tmp, "root")
	writeTestFiles(t, rootDir, map[string]string{
		"sheer.toml": makeMinimalManifest("root-app", fmt.Sprintf(`
[dependencies]
pkg_a = { git = %q, tag = "v1.0", subdir = "pkg_a" }
pkg_b = { git = %q, tag = "v1.0", subdir = "pkg_b" }
`, monoURL, monoURL)),
		"main.sheer": "module root_app\n",
	})

	ws, err := LockWorkspace(context.Background(), rootDir, LockOptions{CacheDir: cacheDir})
	if err != nil {
		t.Fatalf("LockWorkspace monorepo failed: %v", err)
	}
	if ws.PackageByNS["shared"] == nil || ws.PackageByNS["pkg_a"] == nil || ws.PackageByNS["pkg_b"] == nil {
		t.Fatalf("expected pkg_a, pkg_b, shared in workspace, got %d packages", len(ws.Packages))
	}
	// Verify P2: shared/s_test.sheer excluded from SourceFiles for dependency!
	for _, sf := range ws.PackageByNS["shared"].Raw.SourceFiles {
		if sf.IsTestFile || strings.HasSuffix(sf.RelPath, "_test.sheer") {
			t.Fatalf("P2 violation: test file %q included in dependency SourceFiles", sf.RelPath)
		}
	}
	// Verify lockfile has shared with deterministic ViaParent = "pkg_a", ViaPath = "../shared".
	var sharedLocked *LockedPackage
	for i := range ws.LockFile.Packages {
		if ws.LockFile.Packages[i].Name == "shared" {
			sharedLocked = &ws.LockFile.Packages[i]
		}
	}
	if sharedLocked == nil {
		t.Fatalf("shared missing from LockFile")
	}
	if sharedLocked.ViaParent != "pkg_a" || sharedLocked.ViaPath != "../shared" {
		t.Fatalf("expected ViaParent=pkg_a ViaPath=../shared, got %+v", *sharedLocked)
	}

	// Verify offline LoadWorkspace succeeds cleanly with merged path-in-git!
	offWS, err := LoadWorkspace(rootDir, LoadOptions{CacheDir: cacheDir, Locked: true})
	if err != nil {
		t.Fatalf("offline LoadWorkspace monorepo failed: %v", err)
	}
	if offWS.PackageByNS["shared"] == nil {
		t.Fatalf("expected shared in offline workspace")
	}

	// Verify repo-escaping path inside git dep fails with SHR-PKG-URL.
	escRoot := filepath.Join(tmp, "esc_root")
	writeTestFiles(t, escRoot, map[string]string{
		"sheer.toml": makeMinimalManifest("esc-app", fmt.Sprintf(`
[dependencies]
esc = { git = %q, tag = "v1.0", subdir = "esc" }
`, monoURL)),
		"main.sheer": "module esc_app\n",
	})
	if _, err := LockWorkspace(context.Background(), escRoot, LockOptions{CacheDir: cacheDir}); ErrorCode(err) != CodePkgURL {
		t.Fatalf("expected %s for repo-escaping path in git dep, got %v", CodePkgURL, err)
	}
}

// -----------------------------------------------------------------------------
// M1: Deleted Upstream Branch -> fetch --prune -> SHR-PKG-UNREACHABLE-REV
// -----------------------------------------------------------------------------

func TestM1DeletedUpstreamBranchUnreachableRev(t *testing.T) {
	tmp := t.TempDir()
	cacheDir := filepath.Join(tmp, "cache")

	depRepo := filepath.Join(tmp, "dep_repo")
	initTestRepo(t, depRepo)
	writeTestFiles(t, depRepo, map[string]string{
		"sheer.toml": makeMinimalManifest("dep-m1", ""),
		"lib.sheer":  "module dep_m1\n",
	})
	commitAll(t, depRepo, "main commit")

	// Create a feature branch with a commit and pin that commit by rev.
	runTestGit(t, depRepo, "checkout", "-b", "temp-branch")
	writeTestFiles(t, depRepo, map[string]string{
		"lib.sheer": "module dep_m1\npub fn x() -> Int64 { 2 }\n",
	})
	branchSHA := commitAll(t, depRepo, "temp branch commit")
	runTestGit(t, depRepo, "checkout", "main")
	depURL := mustFileURL(t, depRepo)

	appDir := filepath.Join(tmp, "app")
	writeTestFiles(t, appDir, map[string]string{
		"sheer.toml": makeMinimalManifest("app", fmt.Sprintf(`
[dependencies]
dep_m1 = { git = %q, rev = %q }
`, depURL, branchSHA)),
		"main.sheer": "module app\n",
	})

	// While temp-branch exists upstream, LockWorkspace succeeds and populates mirror.
	if _, err := LockWorkspace(context.Background(), appDir, LockOptions{CacheDir: cacheDir}); err != nil {
		t.Fatalf("LockWorkspace while branch exists failed: %v", err)
	}

	// Delete temp-branch upstream! Now branchSHA is orphaned upstream (imposter / dangling).
	runTestGit(t, depRepo, "branch", "-D", "temp-branch")

	// Re-fetching with FetchWorkspace MUST prune mirror refs and fail with SHR-PKG-UNREACHABLE-REV!
	_, err := FetchWorkspace(context.Background(), appDir, FetchOptions{CacheDir: cacheDir})
	if ErrorCode(err) != CodePkgUnreachableRev {
		t.Fatalf("expected %s after upstream branch deletion + prune, got %v", CodePkgUnreachableRev, err)
	}
}

// -----------------------------------------------------------------------------
// P0-4: file:/// Inside git Dep Rejected, file://host Rejected, GIT_DIR Stripped,
//       ls-remote Suffix Decoy Ignored
// -----------------------------------------------------------------------------

func TestP04TransportSecurityAndDecoyTag(t *testing.T) {
	tmp := t.TempDir()
	cacheDir := filepath.Join(tmp, "cache")

	// Set hostile inherited GIT_DIR to prove CleanGitEnv strips it during real git calls.
	t.Setenv("GIT_DIR", filepath.Join(tmp, "nonexistent-hostile-git-dir"))

	innerRepo := filepath.Join(tmp, "inner")
	initTestRepo(t, innerRepo)
	writeTestFiles(t, innerRepo, map[string]string{
		"sheer.toml": makeMinimalManifest("inner-pkg", ""),
		"lib.sheer":  "module inner_pkg\n",
	})
	commitAll(t, innerRepo, "inner")
	runTestGit(t, innerRepo, "tag", "v1.0")
	innerURL := mustFileURL(t, innerRepo)

	// Outer git repo declares a file:/// git dependency -> MUST be rejected with SHR-PKG-URL!
	outerRepo := filepath.Join(tmp, "outer")
	initTestRepo(t, outerRepo)
	writeTestFiles(t, outerRepo, map[string]string{
		"sheer.toml": makeMinimalManifest("outer-pkg", fmt.Sprintf(`
[dependencies]
inner_pkg = { git = %q, tag = "v1.0" }
`, innerURL)),
		"lib.sheer": "module outer_pkg\n",
	})
	commitAll(t, outerRepo, "outer")
	runTestGit(t, outerRepo, "tag", "v1.0")
	outerURL := mustFileURL(t, outerRepo)

	appDir := filepath.Join(tmp, "app")
	writeTestFiles(t, appDir, map[string]string{
		"sheer.toml": makeMinimalManifest("app", fmt.Sprintf(`
[dependencies]
outer_pkg = { git = %q, tag = "v1.0" }
`, outerURL)),
		"main.sheer": "module app\n",
	})
	if _, err := LockWorkspace(context.Background(), appDir, LockOptions{CacheDir: cacheDir}); ErrorCode(err) != CodePkgURL {
		t.Fatalf("expected %s for file:/// inside git dep, got %v", CodePkgURL, err)
	}

	// Root --as-dependency must also reject file:/// URLs with SHR-PKG-URL.
	asDepApp := filepath.Join(tmp, "as_dep_app")
	writeTestFiles(t, asDepApp, map[string]string{
		"sheer.toml": makeMinimalManifest("as-dep", fmt.Sprintf(`
[dependencies]
inner_pkg = { git = %q, tag = "v1.0" }
`, innerURL)),
		"lib.sheer": "module as_dep\n",
	})
	if _, err := LockWorkspace(context.Background(), asDepApp, LockOptions{AsDependency: true, CacheDir: cacheDir}); ErrorCode(err) != CodePkgURL {
		t.Fatalf("expected %s for file:/// with AsDependency=true, got %v", CodePkgURL, err)
	}

	// Real ls-remote suffix decoy test: create decoy tag refs/tags/foo/refs/tags/v1.0
	// on a DIFFERENT commit than exact refs/tags/v1.0 (annotated tag).
	decoyRepo := filepath.Join(tmp, "decoy_repo")
	initTestRepo(t, decoyRepo)
	writeTestFiles(t, decoyRepo, map[string]string{
		"sheer.toml": makeMinimalManifest("decoy-pkg", ""),
		"lib.sheer":  "module decoy_pkg\n",
	})
	sha1 := commitAll(t, decoyRepo, "decoy commit")
	runTestGit(t, decoyRepo, "tag", "foo/refs/tags/v1.0", sha1)

	writeTestFiles(t, decoyRepo, map[string]string{
		"lib.sheer": "module decoy_pkg\npub fn real() -> Int64 { 1 }\n",
	})
	sha2 := commitAll(t, decoyRepo, "real v1.0 commit")
	runTestGit(t, decoyRepo, "tag", "-a", "v1.0", "-m", "annotated v1.0", sha2)

	hooksDir, err := CacheEmptyHooksDir(cacheDir)
	if err != nil {
		t.Fatalf("CacheEmptyHooksDir: %v", err)
	}
	gotSHA, err := ResolveRemoteTag(context.Background(), mustFileURL(t, decoyRepo), "v1.0", true, hooksDir)
	if err != nil {
		t.Fatalf("ResolveRemoteTag failed: %v", err)
	}
	if gotSHA != sha2 {
		t.Fatalf("ResolveRemoteTag returned %s, want peeled exact tag commit %s (decoy was %s)", gotSHA, sha2, sha1)
	}
}

// -----------------------------------------------------------------------------
// P1-4: Diamond Conflict, Root [overrides], Dead Override, Dep [overrides],
//       Identity Mismatch, Cycle Detection
// -----------------------------------------------------------------------------

func TestP14DiamondOverridesIdentityAndCycles(t *testing.T) {
	tmp := t.TempDir()
	cacheDir := filepath.Join(tmp, "cache")

	// Shared repo with two different commits/tags v1.0 and v2.0.
	sharedRepo := filepath.Join(tmp, "shared_repo")
	initTestRepo(t, sharedRepo)
	writeTestFiles(t, sharedRepo, map[string]string{
		"sheer.toml": makeMinimalManifest("shared-lib", ""),
		"lib.sheer":  "module shared_lib\npub fn v() -> Int64 { 1 }\n",
	})
	commitAll(t, sharedRepo, "v1")
	runTestGit(t, sharedRepo, "tag", "v1.0")

	writeTestFiles(t, sharedRepo, map[string]string{
		"lib.sheer": "module shared_lib\npub fn v() -> Int64 { 2 }\n",
	})
	shaV2 := commitAll(t, sharedRepo, "v2")
	runTestGit(t, sharedRepo, "tag", "v2.0")
	sharedURL := mustFileURL(t, sharedRepo)

	// Two path deps A (wants v1.0) and B (wants v2.0) -> diamond conflict!
	rootDir := filepath.Join(tmp, "diamond_root")
	writeTestFiles(t, rootDir, map[string]string{
		"a/sheer.toml": makeMinimalManifest("pkg-a", fmt.Sprintf("\n[dependencies]\nshared_lib = { git = %q, tag = \"v1.0\" }\n", sharedURL)),
		"a/a.sheer":    "module pkg_a\n",
		"b/sheer.toml": makeMinimalManifest("pkg-b", fmt.Sprintf("\n[dependencies]\nshared_lib = { git = %q, tag = \"v2.0\" }\n", sharedURL)),
		"b/b.sheer":    "module pkg_b\n",
		"sheer.toml": makeMinimalManifest("diamond-app", `
[dependencies]
pkg_a = { path = "a" }
pkg_b = { path = "b" }
`),
		"main.sheer": "module diamond_app\n",
	})

	if _, err := LockWorkspace(context.Background(), rootDir, LockOptions{CacheDir: cacheDir}); ErrorCode(err) != CodePkgConflict {
		t.Fatalf("expected %s on diamond conflict, got %v", CodePkgConflict, err)
	}

	// Add root [overrides] to unify shared_lib to v2.0 -> succeeds!
	writeTestFiles(t, rootDir, map[string]string{
		"sheer.toml": makeMinimalManifest("diamond-app", fmt.Sprintf(`
[dependencies]
pkg_a = { path = "a" }
pkg_b = { path = "b" }

[overrides]
shared_lib = { git = %q, tag = "v2.0" }
`, sharedURL)),
	})
	ws, err := LockWorkspace(context.Background(), rootDir, LockOptions{CacheDir: cacheDir})
	if err != nil {
		t.Fatalf("LockWorkspace with root [overrides] failed: %v", err)
	}
	if ws.PackageByNS["shared_lib"].GitRev != shaV2 {
		t.Fatalf("expected overridden rev %s, got %s", shaV2, ws.PackageByNS["shared_lib"].GitRev)
	}
	if len(ws.LockFile.Packages) != 1 || len(ws.LockFile.Packages[0].RequestedRefs) != 1 || ws.LockFile.Packages[0].RequestedRefs[0] != "override:tag:v2.0" {
		t.Fatalf("expected override:tag:v2.0 in lockfile, got %+v", ws.LockFile.Packages)
	}

	// Offline LoadWorkspace also succeeds with the override!
	if _, err := LoadWorkspace(rootDir, LoadOptions{CacheDir: cacheDir, Locked: true}); err != nil {
		t.Fatalf("offline LoadWorkspace with root [overrides] failed: %v", err)
	}

	// Dead/unused override must fail with SHR-MANIFEST-DEP.
	deadDir := filepath.Join(tmp, "dead_override")
	writeTestFiles(t, deadDir, map[string]string{
		"sheer.toml": makeMinimalManifest("dead-app", fmt.Sprintf(`
[overrides]
unused_pkg = { git = %q, tag = "v2.0" }
`, sharedURL)),
		"main.sheer": "module dead_app\n",
	})
	if _, err := LoadWorkspace(deadDir, LoadOptions{CacheDir: cacheDir}); ErrorCode(err) != CodeManifestDep {
		t.Fatalf("expected %s for dead override, got %v", CodeManifestDep, err)
	}

	// [overrides] inside a dependency must fail with SHR-MANIFEST-DEP.
	depOvDir := filepath.Join(tmp, "dep_override_root")
	writeTestFiles(t, depOvDir, map[string]string{
		"child/sheer.toml": makeMinimalManifest("child", fmt.Sprintf("\n[overrides]\nx = { git = %q, tag = \"v1.0\" }\n", sharedURL)),
		"child/c.sheer":    "module child\n",
		"sheer.toml":       makeMinimalManifest("parent", "\n[dependencies]\nchild = { path = \"child\" }\n"),
		"main.sheer":       "module parent\n",
	})
	if _, err := LoadWorkspace(depOvDir, LoadOptions{CacheDir: cacheDir}); ErrorCode(err) != CodeManifestDep {
		t.Fatalf("expected %s for [overrides] in dependency, got %v", CodeManifestDep, err)
	}

	// Identity mismatch: alias expects `foo`, target declares `bar` -> SHR-PKG-IDENTITY.
	idDir := filepath.Join(tmp, "identity_mismatch")
	writeTestFiles(t, idDir, map[string]string{
		"dep/sheer.toml": makeMinimalManifest("bar", ""),
		"dep/b.sheer":    "module bar\n",
		"sheer.toml":     makeMinimalManifest("root", "\n[dependencies]\nfoo = { path = \"dep\" }\n"),
		"main.sheer":     "module root\n",
	})
	if _, err := LoadWorkspace(idDir, LoadOptions{CacheDir: cacheDir}); ErrorCode(err) != CodePkgIdentity {
		t.Fatalf("expected %s for identity mismatch, got %v", CodePkgIdentity, err)
	}

	// Cycle detection: root -> a -> b -> a -> SHR-PKG-CYCLE.
	cycDir := filepath.Join(tmp, "cycle_root")
	writeTestFiles(t, cycDir, map[string]string{
		"a/sheer.toml": makeMinimalManifest("pkg-a", "\n[dependencies]\npkg_b = { path = \"../b\" }\n"),
		"a/a.sheer":    "module pkg_a\n",
		"b/sheer.toml": makeMinimalManifest("pkg-b", "\n[dependencies]\npkg_a = { path = \"../a\" }\n"),
		"b/b.sheer":    "module pkg_b\n",
		"sheer.toml":   makeMinimalManifest("root", "\n[dependencies]\npkg_a = { path = \"a\" }\n"),
		"main.sheer":   "module root\n",
	})
	if _, err := LoadWorkspace(cycDir, LoadOptions{CacheDir: cacheDir}); ErrorCode(err) != CodePkgCycle {
		t.Fatalf("expected %s for dependency cycle, got %v", CodePkgCycle, err)
	}
}

// -----------------------------------------------------------------------------
// P1-6: FetchWorkspace(Locked: true) Catches Moved Tag; Stale Lock on Path-Only
// -----------------------------------------------------------------------------

func TestP16MovedTagAndStaleLockfile(t *testing.T) {
	tmp := t.TempDir()
	cacheDir := filepath.Join(tmp, "cache")

	depRepo := filepath.Join(tmp, "dep_repo")
	initTestRepo(t, depRepo)
	writeTestFiles(t, depRepo, map[string]string{
		"sheer.toml": makeMinimalManifest("dep-tag", ""),
		"lib.sheer":  "module dep_tag\npub fn n() -> Int64 { 1 }\n",
	})
	commitAll(t, depRepo, "v1 initial")
	runTestGit(t, depRepo, "tag", "v1.0")
	depURL := mustFileURL(t, depRepo)

	appDir := filepath.Join(tmp, "app")
	writeTestFiles(t, appDir, map[string]string{
		"sheer.toml": makeMinimalManifest("app", fmt.Sprintf("\n[dependencies]\ndep_tag = { git = %q, tag = \"v1.0\" }\n", depURL)),
		"main.sheer": "module app\n",
	})

	// Missing sheer.lock fails closed with SHR-PKG-LOCK-MISSING.
	if _, err := LoadWorkspace(appDir, LoadOptions{CacheDir: cacheDir}); ErrorCode(err) != CodePkgLockMissing {
		t.Fatalf("expected %s when sheer.lock missing, got %v", CodePkgLockMissing, err)
	}

	if _, err := LockWorkspace(context.Background(), appDir, LockOptions{CacheDir: cacheDir}); err != nil {
		t.Fatalf("LockWorkspace failed: %v", err)
	}
	origLockBytes, err := os.ReadFile(filepath.Join(appDir, "sheer.lock"))
	if err != nil {
		t.Fatalf("read sheer.lock: %v", err)
	}

	// Force-move upstream tag v1.0 to a new commit!
	writeTestFiles(t, depRepo, map[string]string{
		"lib.sheer": "module dep_tag\npub fn n() -> Int64 { 999 }\n",
	})
	commitAll(t, depRepo, "v1 moved")
	runTestGit(t, depRepo, "tag", "-f", "v1.0")

	// FetchWorkspace(Locked: true) MUST catch moved upstream tag with SHR-PKG-LOCK-OUTDATED
	// and MUST NOT mutate sheer.lock!
	_, err = FetchWorkspace(context.Background(), appDir, FetchOptions{Locked: true, CacheDir: cacheDir})
	if ErrorCode(err) != CodePkgLockOutdated {
		t.Fatalf("expected %s for moved upstream tag under Locked:true, got %v", CodePkgLockOutdated, err)
	}
	afterLockBytes, err := os.ReadFile(filepath.Join(appDir, "sheer.lock"))
	if err != nil || !bytes.Equal(origLockBytes, afterLockBytes) {
		t.Fatalf("FetchWorkspace(Locked: true) must never mutate sheer.lock")
	}

	// Remove git dependency -> now path-only workspace, but stale sheer.lock still exists -> SHR-PKG-LOCK-OUTDATED!
	writeTestFiles(t, appDir, map[string]string{
		"sheer.toml": makeMinimalManifest("app", ""),
	})
	if _, err := LoadWorkspace(appDir, LoadOptions{CacheDir: cacheDir}); ErrorCode(err) != CodePkgLockOutdated {
		t.Fatalf("expected %s for stale sheer.lock on 0-git workspace, got %v", CodePkgLockOutdated, err)
	}

	// LockWorkspace cleans up stale sheer.lock when 0 git deps remain.
	if _, err := LockWorkspace(context.Background(), appDir, LockOptions{CacheDir: cacheDir}); err != nil {
		t.Fatalf("LockWorkspace cleanup failed: %v", err)
	}
	if _, statErr := os.Stat(filepath.Join(appDir, "sheer.lock")); !os.IsNotExist(statErr) {
		t.Fatalf("expected LockWorkspace to remove stale sheer.lock")
	}
	if _, err := LoadWorkspace(appDir, LoadOptions{CacheDir: cacheDir}); err != nil {
		t.Fatalf("LoadWorkspace after stale lock cleanup failed: %v", err)
	}
}

// -----------------------------------------------------------------------------
// P1-7: Unsafe Files in Git Tree (aux.sheer, Case Collision, Sheer.toml, Symlink)
// -----------------------------------------------------------------------------

func createSyntheticGitCommit(t *testing.T, repoDir string, treeLines []string) string {
	t.Helper()
	cmd := exec.Command("git", "mktree")
	cmd.Dir = repoDir
	cmd.Env = CleanGitEnv("")
	cmd.Stdin = strings.NewReader(strings.Join(treeLines, "\n") + "\n")
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("git mktree failed: %v\n%s", err, string(out))
	}
	treeOID := strings.TrimSpace(string(out))

	commitCmd := exec.Command("git", "commit-tree", treeOID, "-m", "synthetic")
	commitCmd.Dir = repoDir
	commitCmd.Env = append(CleanGitEnv(""),
		"GIT_AUTHOR_NAME=Sheer Test",
		"GIT_AUTHOR_EMAIL=test@sheer.local",
		"GIT_COMMITTER_NAME=Sheer Test",
		"GIT_COMMITTER_EMAIL=test@sheer.local",
	)
	cOut, err := commitCmd.CombinedOutput()
	if err != nil {
		t.Fatalf("git commit-tree failed: %v\n%s", err, string(cOut))
	}
	commitOID := strings.TrimSpace(string(cOut))
	runTestGit(t, repoDir, "update-ref", "refs/heads/main", commitOID)
	return commitOID
}

func hashBlob(t *testing.T, repoDir, content string) string {
	t.Helper()
	cmd := exec.Command("git", "hash-object", "-w", "--stdin")
	cmd.Dir = repoDir
	cmd.Env = CleanGitEnv("")
	cmd.Stdin = strings.NewReader(content)
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("git hash-object failed: %v\n%s", err, string(out))
	}
	return strings.TrimSpace(string(out))
}

func TestP17UnsafeFilesInGitTreeRejected(t *testing.T) {
	cases := []struct {
		name      string
		treeSpecs func(manifestOID, srcOID, linkOID string) []string
	}{
		{
			name: "windows-reserved-aux",
			treeSpecs: func(m, s, _ string) []string {
				return []string{
					fmt.Sprintf("100644 blob %s\tsheer.toml", m),
					fmt.Sprintf("100644 blob %s\taux.sheer", s),
				}
			},
		},
		{
			name: "case-fold-collision",
			treeSpecs: func(m, s, _ string) []string {
				return []string{
					fmt.Sprintf("100644 blob %s\tsheer.toml", m),
					fmt.Sprintf("100644 blob %s\tFoo.sheer", s),
					fmt.Sprintf("100644 blob %s\tfoo.sheer", s),
				}
			},
		},
		{
			name: "uppercase-Sheer-toml",
			treeSpecs: func(m, s, _ string) []string {
				return []string{
					fmt.Sprintf("100644 blob %s\tSheer.toml", m),
					fmt.Sprintf("100644 blob %s\tlib.sheer", s),
				}
			},
		},
		{
			name: "symlink-120000",
			treeSpecs: func(m, s, l string) []string {
				return []string{
					fmt.Sprintf("100644 blob %s\tsheer.toml", m),
					fmt.Sprintf("100644 blob %s\tlib.sheer", s),
					fmt.Sprintf("120000 blob %s\tevil.sheer", l),
				}
			},
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			tmp := t.TempDir()
			repo := filepath.Join(tmp, "repo")
			if err := os.MkdirAll(repo, 0o755); err != nil {
				t.Fatal(err)
			}
			runTestGit(t, repo, "init", "--bare")

			mOID := hashBlob(t, repo, makeMinimalManifest("unsafe-pkg", ""))
			sOID := hashBlob(t, repo, "module unsafe_pkg\n")
			lOID := hashBlob(t, repo, "/etc/passwd")
			commitOID := createSyntheticGitCommit(t, repo, tc.treeSpecs(mOID, sOID, lOID))

			hooksDir, err := EnsureEmptyHooksDir(filepath.Join(tmp, "empty-hooks"))
			if err != nil {
				t.Fatal(err)
			}
			_, err = ReadGitPackageFiles(context.Background(), repo, commitOID, "", true, hooksDir)
			if ErrorCode(err) != CodePkgUnsafeFile {
				t.Fatalf("case %s: expected %s, got %v", tc.name, CodePkgUnsafeFile, err)
			}
		})
	}
}

// -----------------------------------------------------------------------------
// P1-9: Idempotent Cache Hit, Corrupt Cache Offline Detection & Fetch Repair
// -----------------------------------------------------------------------------

func TestP19CacheIdempotentAndCorruptRepair(t *testing.T) {
	tmp := t.TempDir()
	cacheDir := filepath.Join(tmp, "cache")

	depRepo := filepath.Join(tmp, "dep_repo")
	initTestRepo(t, depRepo)
	writeTestFiles(t, depRepo, map[string]string{
		"sheer.toml": makeMinimalManifest("dep-cache", ""),
		"lib.sheer":  "module dep_cache\npub fn x() -> Int64 { 7 }\n",
	})
	commitAll(t, depRepo, "v1")
	runTestGit(t, depRepo, "tag", "v1.0")
	depURL := mustFileURL(t, depRepo)

	appDir := filepath.Join(tmp, "app")
	writeTestFiles(t, appDir, map[string]string{
		"sheer.toml": makeMinimalManifest("app", fmt.Sprintf("\n[dependencies]\ndep_cache = { git = %q, tag = \"v1.0\" }\n", depURL)),
		"main.sheer": "module app\n",
	})

	ws, err := LockWorkspace(context.Background(), appDir, LockOptions{CacheDir: cacheDir})
	if err != nil {
		t.Fatalf("LockWorkspace failed: %v", err)
	}

	// Idempotent second FetchWorkspace succeeds without error.
	if _, err := FetchWorkspace(context.Background(), appDir, FetchOptions{Locked: true, CacheDir: cacheDir}); err != nil {
		t.Fatalf("idempotent FetchWorkspace failed: %v", err)
	}

	// Tamper with the cached checkout on disk!
	checkoutDir := ws.PackageByNS["dep_cache"].Dir
	tamperedFile := filepath.Join(checkoutDir, "lib.sheer")
	_ = os.Chmod(tamperedFile, 0o600)
	if err := os.WriteFile(tamperedFile, []byte("module dep_cache\npub fn x() -> Int64 { 666 }\n"), 0o600); err != nil {
		t.Fatalf("tamper write failed: %v", err)
	}

	// Offline LoadWorkspace MUST fail closed with SHR-PKG-HASH-MISMATCH!
	if _, err := LoadWorkspace(appDir, LoadOptions{CacheDir: cacheDir}); ErrorCode(err) != CodePkgHashMismatch {
		t.Fatalf("expected %s on tampered cache checkout, got %v", CodePkgHashMismatch, err)
	}

	// FetchWorkspace repairs corrupt checkout atomically!
	if _, err := FetchWorkspace(context.Background(), appDir, FetchOptions{Locked: true, CacheDir: cacheDir}); err != nil {
		t.Fatalf("FetchWorkspace repair failed: %v", err)
	}

	// Offline LoadWorkspace succeeds again after repair!
	repairedWS, err := LoadWorkspace(appDir, LoadOptions{CacheDir: cacheDir, Locked: true})
	if err != nil {
		t.Fatalf("LoadWorkspace after repair failed: %v", err)
	}
	if !strings.Contains(string(repairedWS.PackageByNS["dep_cache"].Raw.SourceFiles[0].Bytes), "{ 7 }") {
		t.Fatalf("expected repaired content, got %q", string(repairedWS.PackageByNS["dep_cache"].Raw.SourceFiles[0].Bytes))
	}
}

// -----------------------------------------------------------------------------
// C2 & C3: LoadGitRefWorkspace Reads Intra-Repo Path Dep From Base Commit,
//          Rejects Escaping Path (SHR-DIFF-GITBASE-OUTSIDE-REPO), Ignores
//          git replace, and FetchWorkspace(GitBase) Populates Cold Cache!
// -----------------------------------------------------------------------------

func TestC2AndC3GitBaseSnapshotAndFetchGitBase(t *testing.T) {
	tmp := t.TempDir()
	cache1 := filepath.Join(tmp, "cache1")
	coldCache := filepath.Join(tmp, "cold_cache")

	// External git dependency with v1.0 and v2.0.
	extRepo := filepath.Join(tmp, "ext_repo")
	initTestRepo(t, extRepo)
	writeTestFiles(t, extRepo, map[string]string{
		"sheer.toml": makeMinimalManifest("ext-lib", ""),
		"lib.sheer":  "module ext_lib\npub fn ver() -> Int64 { 1 }\n",
	})
	commitAll(t, extRepo, "ext v1")
	runTestGit(t, extRepo, "tag", "v1.0")

	writeTestFiles(t, extRepo, map[string]string{
		"lib.sheer": "module ext_lib\npub fn ver() -> Int64 { 2 }\n",
	})
	commitAll(t, extRepo, "ext v2")
	runTestGit(t, extRepo, "tag", "v2.0")
	extURL := mustFileURL(t, extRepo)

	// Main workspace repo with an intra-repo path dep AND ext_lib @ v1.0.
	repoDir := filepath.Join(tmp, "workspace")
	initTestRepo(t, repoDir)
	writeTestFiles(t, repoDir, map[string]string{
		"local_dep/sheer.toml": makeMinimalManifest("local-dep", ""),
		"local_dep/l.sheer":    "module local_dep\npub fn base_val() -> Int64 { 100 }\n",
		"sheer.toml": makeMinimalManifest("ws-app", fmt.Sprintf(`
[dependencies]
local_dep = { path = "local_dep" }
ext_lib = { git = %q, tag = "v1.0" }
`, extURL)),
		"main.sheer": "module ws_app\npub fn app_val() -> Int64 { 10 }\n",
	})
	if _, err := LockWorkspace(context.Background(), repoDir, LockOptions{CacheDir: cache1}); err != nil {
		t.Fatalf("LockWorkspace base failed: %v", err)
	}
	baseSHA := commitAll(t, repoDir, "base commit with ext v1.0")
	runTestGit(t, repoDir, "tag", "base-v1")

	// Add a `git replace` object attempting to tamper with baseSHA -> must be IGNORED!
	writeTestFiles(t, repoDir, map[string]string{
		"main.sheer": "module ws_app\npub fn app_val() -> Int64 { 9999 }\n",
	})
	tamperSHA := commitAll(t, repoDir, "tamper commit")
	runTestGit(t, repoDir, "replace", baseSHA, tamperSHA)

	// Bump worktree to ext_lib v2.0 AND mutate intra-repo local_dep in worktree!
	writeTestFiles(t, repoDir, map[string]string{
		"local_dep/l.sheer": "module local_dep\npub fn base_val() -> Int64 { 200 }\n",
		"sheer.toml": makeMinimalManifest("ws-app", fmt.Sprintf(`
[dependencies]
local_dep = { path = "local_dep" }
ext_lib = { git = %q, tag = "v2.0" }
`, extURL)),
		"main.sheer": "module ws_app\npub fn app_val() -> Int64 { 20 }\n",
	})
	if _, err := LockWorkspace(context.Background(), repoDir, LockOptions{CacheDir: cache1}); err != nil {
		t.Fatalf("LockWorkspace head failed: %v", err)
	}
	commitAll(t, repoDir, "head commit with ext v2.0")

	// C3: On coldCache, LoadGitRefWorkspace(base-v1) MUST fail with SHR-PKG-CACHE-MISS
	// explicitly naming `sheer fetch --git-base base-v1`!
	_, err := LoadGitRefWorkspace(repoDir, "base-v1", LoadOptions{CacheDir: coldCache})
	if ErrorCode(err) != CodePkgCacheMiss {
		t.Fatalf("expected %s on cold cache, got %v", CodePkgCacheMiss, err)
	}
	if !strings.Contains(err.Error(), "sheer fetch --git-base base-v1") {
		t.Fatalf("expected error message to name `sheer fetch --git-base base-v1`, got: %s", err.Error())
	}

	// C3: FetchWorkspace(GitBase: "base-v1") populates coldCache for base-v1!
	if _, err := FetchWorkspace(context.Background(), repoDir, FetchOptions{GitBase: "base-v1", Locked: true, CacheDir: coldCache}); err != nil {
		t.Fatalf("FetchWorkspace(--git-base base-v1) failed: %v", err)
	}

	// C2: Now offline LoadGitRefWorkspace(base-v1) succeeds!
	baseWS, err := LoadGitRefWorkspace(repoDir, "base-v1", LoadOptions{CacheDir: coldCache})
	if err != nil {
		t.Fatalf("LoadGitRefWorkspace(base-v1) after fetch failed: %v", err)
	}
	// Verify git replace was ignored (app_val is 10, NOT 9999 or 20)!
	if !strings.Contains(string(baseWS.Root.Raw.SourceFiles[0].Bytes), "{ 10 }") {
		t.Fatalf("expected base commit main.sheer ({ 10 }), got %q", string(baseWS.Root.Raw.SourceFiles[0].Bytes))
	}
	// Verify intra-repo path dep came from base commit ({ 100 }), NOT mutated worktree ({ 200 })!
	if !strings.Contains(string(baseWS.PackageByNS["local_dep"].Raw.SourceFiles[0].Bytes), "{ 100 }") {
		t.Fatalf("expected base commit local_dep ({ 100 }), got %q", string(baseWS.PackageByNS["local_dep"].Raw.SourceFiles[0].Bytes))
	}
	// Verify ext_lib came from base commit's v1.0 ({ 1 }), NOT head's v2.0 ({ 2 })!
	if !strings.Contains(string(baseWS.PackageByNS["ext_lib"].Raw.SourceFiles[0].Bytes), "{ 1 }") {
		t.Fatalf("expected base commit ext_lib ({ 1 }), got %q", string(baseWS.PackageByNS["ext_lib"].Raw.SourceFiles[0].Bytes))
	}

	// C2: Repo-escaping path dep under --git-base MUST fail with SHR-DIFF-GITBASE-OUTSIDE-REPO!
	escRepo := filepath.Join(tmp, "esc_gitbase")
	initTestRepo(t, escRepo)
	writeTestFiles(t, escRepo, map[string]string{
		"sheer.toml": makeMinimalManifest("esc-app", "\n[dependencies]\nout = { path = \"../outside\" }\n"),
		"main.sheer": "module esc_app\n",
	})
	commitAll(t, escRepo, "escaping path dep")
	if _, err := LoadGitRefWorkspace(escRepo, "HEAD", LoadOptions{CacheDir: coldCache}); ErrorCode(err) != CodeDiffGitBaseOutsideRepo {
		t.Fatalf("expected %s for repo-escaping path dep under --git-base, got %v", CodeDiffGitBaseOutsideRepo, err)
	}
}

// -----------------------------------------------------------------------------
// P2: SHR-PKG-UNREFERENCED-NESTED Warning + LoadTarget Single File
// -----------------------------------------------------------------------------

func TestP2UnreferencedNestedWarningAndLoadTarget(t *testing.T) {
	tmp := t.TempDir()
	wsDir := filepath.Join(tmp, "ws")
	writeTestFiles(t, wsDir, map[string]string{
		"sheer.toml":            makeMinimalManifest("ws", "\n[dependencies]\nused = { path = \"packages/used\" }\n"),
		"main.sheer":            "module ws\n",
		"packages/used/sheer.toml":   makeMinimalManifest("used", ""),
		"packages/used/u.sheer":      "module used\n",
		"packages/orphan/sheer.toml": makeMinimalManifest("orphan", ""),
		"packages/orphan/o.sheer":    "module orphan\n",
		// Nested dir with sheer.toml but zero .sheer files -> no warning.
		"packages/empty/sheer.toml": makeMinimalManifest("empty", ""),
	})

	ws, err := LoadWorkspace(wsDir, LoadOptions{})
	if err != nil {
		t.Fatalf("LoadWorkspace failed: %v", err)
	}
	if len(ws.Diagnostics) != 1 {
		t.Fatalf("expected exactly 1 warning diagnostic, got %+v", ws.Diagnostics)
	}
	d := ws.Diagnostics[0]
	if d.Code != CodePkgUnreferencedNested || d.Severity != cst.SeverityWarning || d.File != "packages/orphan/sheer.toml" {
		t.Fatalf("unexpected diagnostic: %+v", d)
	}

	// Single-file LoadTarget works offline with zero sheer.toml or git.
	singlePath := filepath.Join(tmp, "solo.sheer")
	if err := os.WriteFile(singlePath, []byte("module solo\r\npub fn f() -> Int64 { 1 }\r\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	singleWS, err := LoadTarget(singlePath, LoadOptions{})
	if err != nil {
		t.Fatalf("LoadTarget single file failed: %v", err)
	}
	if singleWS.Root == nil || len(singleWS.Root.Raw.SourceFiles) != 1 || strings.Contains(string(singleWS.Root.Raw.SourceFiles[0].Bytes), "\r") {
		t.Fatalf("unexpected single-file LoadTarget result: %+v", singleWS.Root)
	}
}
