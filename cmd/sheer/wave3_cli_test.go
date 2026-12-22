package main

import (
	"bytes"
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/sheerlang/sheer/internal/pkg"
	"github.com/sheerlang/sheer/internal/spec"
	"github.com/sheerlang/sheer/internal/verify"
)

func requireGitBinary(t *testing.T) string {
	t.Helper()
	gitBin, err := exec.LookPath("git")
	if err != nil {
		t.Skip("git binary not in PATH; skipping git CLI test")
	}
	return gitBin
}

func runCLIGit(t *testing.T, dir string, args ...string) string {
	t.Helper()
	gitBin := requireGitBinary(t)
	cmd := exec.Command(gitBin, args...)
	cmd.Dir = dir
	cmd.Env = append(pkg.CleanGitEnv("file"),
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

func initCLIGitRepo(t *testing.T, dir string) {
	t.Helper()
	if err := os.MkdirAll(dir, 0o755); err != nil {
		t.Fatalf("mkdir %s: %v", dir, err)
	}
	runCLIGit(t, dir, "init", "-b", "main")
	runCLIGit(t, dir, "config", "core.autocrlf", "false")
	runCLIGit(t, dir, "config", "commit.gpgsign", "false")
	runCLIGit(t, dir, "config", "user.name", "Sheer Test")
	runCLIGit(t, dir, "config", "user.email", "test@sheer.local")
}

func writeCLIFiles(t *testing.T, root string, files map[string]string) {
	t.Helper()
	for rel, content := range files {
		full := filepath.Join(root, filepath.FromSlash(rel))
		if err := os.MkdirAll(filepath.Dir(full), 0o755); err != nil {
			t.Fatalf("mkdir %s: %v", filepath.Dir(full), err)
		}
		if err := os.WriteFile(full, []byte(content), 0o600); err != nil {
			t.Fatalf("write %s: %v", full, err)
		}
	}
}

func commitCLIGitAll(t *testing.T, dir, msg string) string {
	t.Helper()
	runCLIGit(t, dir, "add", "-A")
	runCLIGit(t, dir, "-c", "commit.gpgsign=false", "commit", "-m", msg)
	return runCLIGit(t, dir, "rev-parse", "HEAD")
}

func mustCLIFileURL(t *testing.T, dir string) string {
	t.Helper()
	u, err := pkg.FileURLFromDir(dir)
	if err != nil {
		t.Fatalf("FileURLFromDir(%s): %v", dir, err)
	}
	return u
}

func TestWave3LockAndFetchUsageAndHelp(t *testing.T) {
	code, out, errOut := execCLI([]string{"help"}, "")
	if code != 0 || errOut != "" {
		t.Fatalf("help: expected exit 0, empty stderr; got code=%d stderr=%q", code, errOut)
	}
	for _, cmd := range []string{"lock", "fetch"} {
		if !strings.Contains(out, cmd) {
			t.Errorf("help output missing subcommand %q:\n%s", cmd, out)
		}
	}

	for _, cmd := range []string{"lock", "fetch"} {
		code, _, _ := execCLI([]string{cmd, "--help"}, "")
		if code != 0 {
			t.Errorf("%s --help: expected exit 0, got %d", cmd, code)
		}
	}

	usageCases := []struct {
		name string
		args []string
	}{
		{"lock unknown flag", []string{"lock", "--bogus"}},
		{"lock zero fetch-timeout", []string{"lock", "--fetch-timeout", "0s"}},
		{"lock negative fetch-timeout", []string{"lock", "--fetch-timeout", "-1s"}},
		{"lock too many args", []string{"lock", "a", "b"}},
		{"fetch unknown flag", []string{"fetch", "--bogus"}},
		{"fetch zero fetch-timeout", []string{"fetch", "--fetch-timeout", "0s"}},
		{"fetch empty git-base", []string{"fetch", "--git-base", ""}},
		{"fetch too many args", []string{"fetch", "a", "b"}},
	}
	for _, tc := range usageCases {
		t.Run(tc.name, func(t *testing.T) {
			code, _, errOut := execCLI(tc.args, "")
			if code != 2 {
				t.Fatalf("args %v: expected exit 2, got %d (stderr=%q)", tc.args, code, errOut)
			}
			if strings.TrimSpace(errOut) == "" {
				t.Fatalf("args %v: expected error message on stderr", tc.args)
			}
		})
	}
}

func TestWave3LockCheckAndRunWithGitDep(t *testing.T) {
	tmp := t.TempDir()
	cacheDir := filepath.Join(tmp, "cache")
	t.Setenv("SHEER_CACHE_DIR", cacheDir)

	// 1. Create a local file:/// git dependency repo tagged v1.0.0.
	depRepo := filepath.Join(tmp, "acme-math")
	initCLIGitRepo(t, depRepo)
	writeCLIFiles(t, depRepo, map[string]string{
		"sheer.toml": `[package]
name = "acme-math"
version = "0.1.0"
edition = "2026"
`,
		"src/lib.sheer": `module acme_math

pub fn triple(x: Int32) -> Int32
    requires x >= 0 && x <= 1000
    ensures result == x * 3
{
    return x * 3
}
`,
	})
	depSHA := commitCLIGitAll(t, depRepo, "v1.0.0")
	runCLIGit(t, depRepo, "tag", "v1.0.0")
	depURL := mustCLIFileURL(t, depRepo)

	// 2. Create root workspace depending on acme-math via git + tag.
	wsDir := filepath.Join(tmp, "app")
	writeCLIFiles(t, wsDir, map[string]string{
		"sheer.toml": fmt.Sprintf(`[package]
name = "demo-app"
version = "0.1.0"
edition = "2026"

[dependencies]
math = { git = %q, tag = "v1.0.0", package = "acme-math" }
`, depURL),
		"src/main.sheer": `module demo_app.main

import std.os.io.{Stdio}
import math.{triple}

pub fn main() effects { Stdio } {
    let v = triple(14)
    Stdio.println("val=${v}")
}
`,
	})

	// Before `sheer lock`, offline `sheer check --locked` fails closed with SHR-PKG-LOCK-MISSING.
	code, _, errOut := execCLI([]string{"check", "--locked", wsDir}, "")
	if code != 1 || !strings.Contains(errOut, pkg.CodePkgLockMissing) {
		t.Fatalf("expected %s before lock, got code=%d stderr=%q", pkg.CodePkgLockMissing, code, errOut)
	}

	// Run `sheer lock`.
	code, out, errOut := execCLI([]string{"lock", wsDir}, "")
	if code != 0 || errOut != "" {
		t.Fatalf("sheer lock failed: code=%d stdout=%q stderr=%q", code, out, errOut)
	}
	if !strings.Contains(out, "acme_math") || !strings.Contains(out, depSHA[:12]) || !strings.Contains(out, "wrote sheer.lock") {
		t.Fatalf("unexpected sheer lock output:\n%s", out)
	}
	if _, err := os.Stat(filepath.Join(wsDir, "sheer.lock")); err != nil {
		t.Fatalf("expected sheer.lock to be created: %v", err)
	}

	// Offline `sheer check --locked` passes silently.
	code, out, errOut = execCLI([]string{"check", "--locked", wsDir}, "")
	if code != 0 || out != "" || errOut != "" {
		t.Fatalf("sheer check --locked failed: code=%d stdout=%q stderr=%q", code, out, errOut)
	}

	// Offline `sheer run --locked` executes main() using the locked git dependency.
	code, out, errOut = execCLI([]string{"run", "--locked", wsDir}, "")
	if code != 0 || errOut != "" {
		t.Fatalf("sheer run --locked failed: code=%d stdout=%q stderr=%q", code, out, errOut)
	}
	if out != "val=42\n" {
		t.Fatalf("unexpected sheer run --locked stdout: got %q, want %q", out, "val=42\n")
	}

	// Also verify `sheer lock` on a 0-git-dep workspace prints the zero-dep summary cleanly.
	zeroDir := filepath.Join(tmp, "zero-deps")
	writeCLIFiles(t, zeroDir, map[string]string{
		"sheer.toml": `[package]
name = "zero-deps"
version = "0.1.0"
edition = "2026"
`,
		"src/lib.sheer": "module zero_deps\npub fn ok() -> Int32 { return 1 }\n",
	})
	code, out, errOut = execCLI([]string{"lock", zeroDir}, "")
	if code != 0 || errOut != "" {
		t.Fatalf("sheer lock on 0-git-dep workspace failed: code=%d stdout=%q stderr=%q", code, out, errOut)
	}
	if !strings.Contains(out, "sheer lock: 0 git dependencies (no sheer.lock needed)") {
		t.Fatalf("unexpected 0-git-dep lock output: %q", out)
	}
}

func TestWave3FetchLockedDetectsMovedTag(t *testing.T) {
	tmp := t.TempDir()
	cacheDir := filepath.Join(tmp, "cache")
	t.Setenv("SHEER_CACHE_DIR", cacheDir)

	depRepo := filepath.Join(tmp, "tag-lib")
	initCLIGitRepo(t, depRepo)
	writeCLIFiles(t, depRepo, map[string]string{
		"sheer.toml": `[package]
name = "tag-lib"
version = "0.1.0"
edition = "2026"
`,
		"src/lib.sheer": "module tag_lib\npub fn num() -> Int32 { return 1 }\n",
	})
	commitCLIGitAll(t, depRepo, "v1")
	runCLIGit(t, depRepo, "tag", "v1.0.0")
	depURL := mustCLIFileURL(t, depRepo)

	wsDir := filepath.Join(tmp, "ws")
	writeCLIFiles(t, wsDir, map[string]string{
		"sheer.toml": fmt.Sprintf(`[package]
name = "tag-app"
version = "0.1.0"
edition = "2026"

[dependencies]
tag_lib = { git = %q, tag = "v1.0.0", package = "tag-lib" }
`, depURL),
		"src/main.sheer": `module tag_app.main
import tag_lib.{num}
pub fn val() -> Int32 { return num() }
`,
	})

	if code, out, errOut := execCLI([]string{"lock", wsDir}, ""); code != 0 {
		t.Fatalf("sheer lock failed: code=%d out=%q err=%q", code, out, errOut)
	}

	// Unchanged tag: `sheer fetch --locked` succeeds cleanly.
	code, out, errOut := execCLI([]string{"fetch", "--locked", wsDir}, "")
	if code != 0 || errOut != "" {
		t.Fatalf("sheer fetch --locked on unchanged tag failed: code=%d out=%q err=%q", code, out, errOut)
	}
	if !strings.Contains(out, "tag_lib") || !strings.Contains(out, "verified 1 git package") {
		t.Fatalf("unexpected sheer fetch --locked output:\n%s", out)
	}

	// Force-move upstream tag v1.0.0 to a new commit.
	writeCLIFiles(t, depRepo, map[string]string{
		"src/lib.sheer": "module tag_lib\npub fn num() -> Int32 { return 2 }\n",
	})
	commitCLIGitAll(t, depRepo, "v1-moved")
	runCLIGit(t, depRepo, "tag", "-f", "v1.0.0")

	// `sheer fetch --locked` must fail closed with SHR-PKG-LOCK-OUTDATED.
	code, _, errOut = execCLI([]string{"fetch", "--locked", wsDir}, "")
	if code != 1 {
		t.Fatalf("expected exit 1 when upstream tag moved, got %d (stderr=%q)", code, errOut)
	}
	if !strings.Contains(errOut, pkg.CodePkgLockOutdated) {
		t.Fatalf("expected %s on moved tag, got stderr=%q", pkg.CodePkgLockOutdated, errOut)
	}
}

func TestWave3FetchGitBaseColdCacheForDiff(t *testing.T) {
	tmp := t.TempDir()
	warmCache := filepath.Join(tmp, "warm-cache")
	t.Setenv("SHEER_CACHE_DIR", warmCache)

	// Upstream git dependency with v1.0.0 and v2.0.0.
	depRepo := filepath.Join(tmp, "pricing-lib")
	initCLIGitRepo(t, depRepo)
	writeCLIFiles(t, depRepo, map[string]string{
		"sheer.toml": `[package]
name = "pricing-lib"
version = "0.1.0"
edition = "2026"
`,
		"src/lib.sheer": `module pricing_lib

pub fn baseFee(x: Int32) -> Int32
    requires x >= 0 && x <= 100
    ensures result == x + 10
{
    return x + 10
}
`,
	})
	commitCLIGitAll(t, depRepo, "pricing v1")
	runCLIGit(t, depRepo, "tag", "v1.0.0")
	depURL := mustCLIFileURL(t, depRepo)

	// Main workspace repo with commit 1 (HEAD~1) using v1.0.0 and strong postcondition.
	wsDir := filepath.Join(tmp, "service-repo")
	initCLIGitRepo(t, wsDir)
	writeCLIFiles(t, wsDir, map[string]string{
		"sheer.toml": fmt.Sprintf(`[package]
name = "fee-svc"
version = "0.1.0"
edition = "2026"

[dependencies]
pricing = { git = %q, tag = "v1.0.0", package = "pricing-lib" }
`, depURL),
		"src/fee.sheer": `module fee_svc.fee

import pricing.{baseFee}

pub fn computeFee(x: Int32) -> Int32
    requires x >= 0 && x <= 100
    ensures result >= 10
{
    return baseFee(x)
}
`,
	})
	if code, out, errOut := execCLI([]string{"lock", wsDir}, ""); code != 0 {
		t.Fatalf("initial sheer lock failed: code=%d out=%q err=%q", code, out, errOut)
	}
	commitCLIGitAll(t, wsDir, "commit 1: v1.0.0")

	// Update upstream dependency to v2.0.0 and weaken service contract in commit 2 (HEAD).
	writeCLIFiles(t, depRepo, map[string]string{
		"src/lib.sheer": `module pricing_lib

pub fn baseFee(x: Int32) -> Int32
    requires x >= 0 && x <= 100
    ensures result == x
{
    return x
}
`,
	})
	commitCLIGitAll(t, depRepo, "pricing v2")
	runCLIGit(t, depRepo, "tag", "v2.0.0")

	writeCLIFiles(t, wsDir, map[string]string{
		"sheer.toml": fmt.Sprintf(`[package]
name = "fee-svc"
version = "0.1.0"
edition = "2026"

[dependencies]
pricing = { git = %q, tag = "v2.0.0", package = "pricing-lib" }
`, depURL),
		"src/fee.sheer": `module fee_svc.fee

import pricing.{baseFee}

pub fn computeFee(x: Int32) -> Int32
    requires x >= 0 && x <= 100
    ensures result >= 0
{
    return baseFee(x)
}
`,
	})
	if code, out, errOut := execCLI([]string{"lock", wsDir}, ""); code != 0 {
		t.Fatalf("second sheer lock failed: code=%d out=%q err=%q", code, out, errOut)
	}
	commitCLIGitAll(t, wsDir, "commit 2: v2.0.0 + weakened contract")

	// Switch to a brand new COLD cache directory (neither v1.0.0 nor v2.0.0 cached yet).
	coldCache := filepath.Join(tmp, "cold-cache")
	t.Setenv("SHEER_CACHE_DIR", coldCache)

	// Populate ONLY HEAD (v2.0.0) in the cold cache; HEAD~1 (v1.0.0) is still missing.
	if code, out, errOut := execCLI([]string{"fetch", wsDir}, ""); code != 0 {
		t.Fatalf("sheer fetch on HEAD failed: code=%d out=%q err=%q", code, out, errOut)
	}

	// `sheer diff --git-base HEAD~1` must fail closed with SHR-PKG-CACHE-MISS naming `sheer fetch --git-base HEAD~1`.
	code, _, errOut := execCLI([]string{"diff", "--git-base", "HEAD~1", "--fail-on-weaken", wsDir}, "")
	if code != 1 {
		t.Fatalf("expected exit 1 on cold cache miss, got %d (stderr=%q)", code, errOut)
	}
	if !strings.Contains(errOut, pkg.CodePkgCacheMiss) || !strings.Contains(errOut, "sheer fetch --git-base HEAD~1") {
		t.Fatalf("expected %s mentioning `sheer fetch --git-base HEAD~1`, got stderr=%q", pkg.CodePkgCacheMiss, errOut)
	}

	// C3: `sheer fetch --git-base HEAD~1` populates the cold cache for HEAD~1.
	code, out, errOut := execCLI([]string{"fetch", "--git-base", "HEAD~1", wsDir}, "")
	if code != 0 || errOut != "" {
		t.Fatalf("sheer fetch --git-base HEAD~1 failed: code=%d out=%q err=%q", code, out, errOut)
	}
	if !strings.Contains(out, "pricing_lib") {
		t.Fatalf("expected pricing_lib in fetch --git-base output:\n%s", out)
	}

	// Now `sheer diff --git-base HEAD~1 --fail-on-weaken --json` runs completely offline and reports P0 findings.
	code, out, errOut = execCLI([]string{"diff", "--git-base", "HEAD~1", "--fail-on-weaken", "--json", wsDir}, "")
	if code != 1 {
		t.Fatalf("expected exit 1 for P0 weakening diff, got %d (stdout=%q stderr=%q)", code, out, errOut)
	}
	if errOut != "" {
		t.Fatalf("expected empty stderr after cold cache populated, got %q", errOut)
	}
	var rep verify.DiffReport
	if err := json.Unmarshal([]byte(out), &rep); err != nil {
		t.Fatalf("invalid JSON from sheer diff: %v\nraw:\n%s", err, out)
	}
	if rep.P0Count == 0 {
		t.Fatalf("expected P0Count > 0 on weakened contract & dependency update, got %+v", rep)
	}
}

func TestWave3CheckAsDependency(t *testing.T) {
	t.Run("fails on non-<ns> root module", func(t *testing.T) {
		dir := t.TempDir()
		writeCLIFiles(t, dir, map[string]string{
			"sheer.toml": `[package]
name = "acme-util"
version = "0.1.0"
edition = "2026"
`,
			"src/lib.sheer": "module wrong_prefix.lib\npub fn ok() -> Int32 { return 1 }\n",
		})
		code, _, errOut := execCLI([]string{"check", "--as-dependency", dir}, "")
		if code != 1 {
			t.Fatalf("expected exit 1 for non-<ns> module, got %d (stderr=%q)", code, errOut)
		}
		if !strings.Contains(errOut, pkg.CodePkgNamespace) {
			t.Fatalf("expected %s in stderr, got %q", pkg.CodePkgNamespace, errOut)
		}
	})

	t.Run("fails on root [overrides]", func(t *testing.T) {
		dir := t.TempDir()
		writeCLIFiles(t, dir, map[string]string{
			"sheer.toml": `[package]
name = "acme-util"
version = "0.1.0"
edition = "2026"

[overrides]
other = { path = "../other" }
`,
			"src/lib.sheer": "module acme_util\npub fn ok() -> Int32 { return 1 }\n",
		})
		code, _, errOut := execCLI([]string{"check", "--as-dependency", dir}, "")
		if code != 1 {
			t.Fatalf("expected exit 1 for [overrides] under --as-dependency, got %d (stderr=%q)", code, errOut)
		}
		if !strings.Contains(errOut, pkg.CodeManifestDep) {
			t.Fatalf("expected %s in stderr, got %q", pkg.CodeManifestDep, errOut)
		}
	})

	t.Run("passes on valid library package", func(t *testing.T) {
		dir := t.TempDir()
		writeCLIFiles(t, dir, map[string]string{
			"sheer.toml": `[package]
name = "acme-util"
version = "0.1.0"
edition = "2026"
`,
			"src/lib.sheer": "module acme_util\npub fn double(x: Int32) -> Int32 { return x + x }\n",
		})
		code, out, errOut := execCLI([]string{"check", "--as-dependency", dir}, "")
		if code != 0 || out != "" || errOut != "" {
			t.Fatalf("expected clean exit 0 for valid library package, got code=%d out=%q err=%q", code, out, errOut)
		}
	})
}

func TestWave3VerifyDepsAndL3Strict(t *testing.T) {
	wsDir := t.TempDir()
	writeCLIFiles(t, wsDir, map[string]string{
		"sheer.toml": `[package]
name = "actor-app"
version = "0.1.0"
edition = "2026"

[dependencies]
dep_actor = { path = "deps/dep-actor", package = "dep-actor" }
`,
		"src/main.sheer": `module actor_app.main

import dep_actor.{MiniCounter}

pub fn runOnce() -> Int32
    effects { stateful }
{
    let c = MiniCounter(2)
    return c.inc()
}
`,
		"deps/dep-actor/sheer.toml": `[package]
name = "dep-actor"
version = "0.1.0"
edition = "2026"
`,
		"deps/dep-actor/src/lib.sheer": `module dep_actor

pub actor MiniCounter(limit: Int32)
    requires limit >= 1 && limit <= 3
{
    state count: Int32 = 0

    invariant self.count >= 0 && self.count <= limit

    @exclusive
    pub fn inc(self) -> Int32
        ensures result >= 0 && result <= limit
    {
        if self.count < limit {
            self.count += 1
        }
        return self.count
    }
}
`,
	})

	// 1. Default `sheer verify --l3-strict` fails closed because dependency actor L3 is skipped (`l3_skipped_dependency`).
	code, out, errOut := execCLI([]string{"verify", "--json", "--l3-strict", wsDir}, "")
	if code != 1 {
		t.Fatalf("expected exit 1 for `sheer verify --l3-strict` with skipped dep actor, got %d:\nstdout:\n%s\nstderr:\n%s", code, out, errOut)
	}
	var strictRep verify.VerifyReport
	if err := json.Unmarshal([]byte(out), &strictRep); err != nil {
		t.Fatalf("invalid JSON from verify --l3-strict: %v\nraw:\n%s", err, out)
	}
	if strictRep.Passed {
		t.Fatalf("expected Passed=false under --l3-strict with skipped dep actor")
	}
	foundSkipped := false
	for _, ar := range strictRep.L3Results {
		if ar.Actor == "MiniCounter" && string(ar.Status) == "l3_skipped_dependency" {
			foundSkipped = true
			break
		}
	}
	if !foundSkipped {
		t.Fatalf("expected MiniCounter with status l3_skipped_dependency in L3Results, got %+v", strictRep.L3Results)
	}

	// 2. `sheer verify --verify-deps --l3-strict` runs L3 on the dependency actor and passes cleanly.
	code, out, errOut = execCLI([]string{"verify", "--json", "--verify-deps", "--l3-strict", wsDir}, "")
	if code != 0 {
		t.Fatalf("expected exit 0 for `sheer verify --verify-deps --l3-strict`, got %d:\nstdout:\n%s\nstderr:\n%s", code, out, errOut)
	}
	var depRep verify.VerifyReport
	if err := json.Unmarshal([]byte(out), &depRep); err != nil {
		t.Fatalf("invalid JSON from verify --verify-deps --l3-strict: %v\nraw:\n%s", err, out)
	}
	if !depRep.Passed {
		t.Fatalf("expected Passed=true under --verify-deps --l3-strict, got %+v", depRep)
	}
	foundVerified := false
	for _, ar := range depRep.L3Results {
		if ar.Actor == "MiniCounter" && ar.Status == verify.L3Verified {
			foundVerified = true
			break
		}
	}
	if !foundVerified {
		t.Fatalf("expected MiniCounter with status verified under --verify-deps, got %+v", depRep.L3Results)
	}
}

func TestWave3SpecIncludeDeps(t *testing.T) {
	tmp := t.TempDir()
	cacheDir := filepath.Join(tmp, "cache")
	t.Setenv("SHEER_CACHE_DIR", cacheDir)

	depRepo := filepath.Join(tmp, "spec-dep")
	initCLIGitRepo(t, depRepo)
	writeCLIFiles(t, depRepo, map[string]string{
		"sheer.toml": `[package]
name = "spec-dep"
version = "0.2.0"
edition = "2026"
`,
		"src/lib.sheer": `module spec_dep

@doc("Adds one to an integer.")
pub fn inc(x: Int32) -> Int32
    requires x >= 0 && x <= 100
    ensures result == x + 1
{
    return x + 1
}
`,
	})
	depSHA := commitCLIGitAll(t, depRepo, "spec-dep v0.2.0")
	runCLIGit(t, depRepo, "tag", "v0.2.0")
	depURL := mustCLIFileURL(t, depRepo)

	wsDir := filepath.Join(tmp, "spec-root")
	writeCLIFiles(t, wsDir, map[string]string{
		"sheer.toml": fmt.Sprintf(`[package]
name = "spec-root"
version = "0.1.0"
edition = "2026"

[dependencies]
helper = { git = %q, tag = "v0.2.0", package = "spec-dep" }
`, depURL),
		"src/app.sheer": `module spec_root.app

import helper.{inc}

pub fn next(x: Int32) -> Int32
    requires x >= 0 && x <= 100
{
    return inc(x)
}
`,
	})

	if code, out, errOut := execCLI([]string{"lock", wsDir}, ""); code != 0 {
		t.Fatalf("sheer lock failed: code=%d out=%q err=%q", code, out, errOut)
	}

	// Default `sheer spec` excludes dependency modules.
	code, defaultJSON, errOut := execCLI([]string{"spec", "--locked", wsDir}, "")
	if code != 0 || errOut != "" {
		t.Fatalf("sheer spec --locked failed: code=%d stderr=%q", code, errOut)
	}
	var defaultGraph spec.SpecGraph
	if err := json.Unmarshal([]byte(defaultJSON), &defaultGraph); err != nil {
		t.Fatalf("invalid default SpecGraph JSON: %v", err)
	}
	for _, m := range defaultGraph.Modules {
		if m.Path == "spec_dep" {
			t.Fatalf("default `sheer spec` should exclude external dependency module spec_dep")
		}
	}

	// `sheer spec --include-deps` includes dependency modules and populated rev/contentHash.
	code, withDepsJSON, errOut := execCLI([]string{"spec", "--include-deps", "--locked", wsDir}, "")
	if code != 0 || errOut != "" {
		t.Fatalf("sheer spec --include-deps --locked failed: code=%d stderr=%q", code, errOut)
	}
	var depGraph spec.SpecGraph
	if err := json.Unmarshal([]byte(withDepsJSON), &depGraph); err != nil {
		t.Fatalf("invalid --include-deps SpecGraph JSON: %v\nraw:\n%s", err, withDepsJSON)
	}
	foundDepMod := false
	for _, m := range depGraph.Modules {
		if m.Path == "spec_dep" && m.Package == "spec_dep" {
			foundDepMod = true
			break
		}
	}
	if !foundDepMod {
		t.Fatalf("expected spec_dep module in `sheer spec --include-deps`, got modules=%+v", depGraph.Modules)
	}

	foundDepMeta := false
	for _, d := range depGraph.Package.Dependencies {
		if d.Alias == "helper" && d.CanonicalName == "spec_dep" {
			foundDepMeta = true
			if d.Rev != depSHA {
				t.Errorf("expected dependency rev %q, got %q", depSHA, d.Rev)
			}
			if !strings.HasPrefix(d.ContentHash, "sha256:") || len(d.ContentHash) != len("sha256:")+64 {
				t.Errorf("expected populated sha256 contentHash, got %q", d.ContentHash)
			}
		}
	}
	if !foundDepMeta {
		t.Fatalf("expected helper/spec_dep in Package.Dependencies, got %+v", depGraph.Package.Dependencies)
	}
}
