package verify

import (
	"bytes"
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/sir"
	"github.com/sheerlang/sheer/internal/vir"
)

func runTestGit(t *testing.T, gitBin, repoDir string, stdin []byte, args ...string) string {
	t.Helper()
	cmd := exec.Command(gitBin, append([]string{"-C", repoDir}, args...)...)
	cmd.Env = append(os.Environ(),
		"GIT_AUTHOR_NAME=Sheer Test",
		"GIT_AUTHOR_EMAIL=test@sheer.invalid",
		"GIT_COMMITTER_NAME=Sheer Test",
		"GIT_COMMITTER_EMAIL=test@sheer.invalid",
	)
	if stdin != nil {
		cmd.Stdin = bytes.NewReader(stdin)
	}
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("git %v failed: %v\n%s", args, err, string(out))
	}
	return strings.TrimSpace(string(out))
}

const wave0TestManifest = `[package]
name = "wave0-git-test"
version = "0.0.1"
edition = "2026"

[layers.domain]
paths = ["src/domain/**"]

[layers.workflow]
paths = ["src/workflow/**"]
depends_on = ["domain"]
allow_effects = ["suspends", "stateful", "self.*"]
allow_actors = true

[layers.service]
paths = ["src/service/**"]
depends_on = ["domain", "workflow"]
allow_std = ["*"]
allow_effects = ["*"]
allow_actors = true
allow_main = true
public_boundary = true
`

// P0-3: `.gitattributes` `export-ignore` (and `export-subst`) MUST NOT hide files
// from `RunDiffGitBase` because Sheer reads raw Git objects directly (`ls-tree` + `cat-file --batch`).
func TestWave0_P03_GitBaseExportIgnoreBypassClosed(t *testing.T) {
	gitBin, err := exec.LookPath("git")
	if err != nil {
		t.Skip("git binary not in PATH")
	}
	ctx := context.Background()
	cfg := requireZ3Config(t, 10*time.Second)

	repoDir := t.TempDir()
	runTestGit(t, gitBin, repoDir, nil, "init")

	if err := os.MkdirAll(filepath.Join(repoDir, "src", "domain"), 0o755); err != nil {
		t.Fatalf("mkdir: %v", err)
	}
	if err := os.WriteFile(filepath.Join(repoDir, "sheer.toml"), []byte(wave0TestManifest), 0o600); err != nil {
		t.Fatalf("write sheer.toml: %v", err)
	}
	gitattrs := "src/domain/rules.sheer export-ignore export-subst\n"
	if err := os.WriteFile(filepath.Join(repoDir, ".gitattributes"), []byte(gitattrs), 0o600); err != nil {
		t.Fatalf("write .gitattributes: %v", err)
	}

	rulesStrong := `module app.domain.rules

pub fn score(x: Int32) -> Int32
    requires x >= 0 && x <= 100
    ensures result >= 0
{
    return x
}
`
	rulesWeak := `module app.domain.rules

pub fn score(x: Int32) -> Int32
    requires x >= 0 && x <= 100
{
    return x
}
`
	rulesPath := filepath.Join(repoDir, "src", "domain", "rules.sheer")
	if err := os.WriteFile(rulesPath, []byte(rulesStrong), 0o600); err != nil {
		t.Fatalf("write strong rules: %v", err)
	}
	runTestGit(t, gitBin, repoDir, nil, "add", ".")
	runTestGit(t, gitBin, repoDir, nil, "commit", "-m", "v1 strong")

	// Weaken ensures in working tree!
	if err := os.WriteFile(rulesPath, []byte(rulesWeak), 0o600); err != nil {
		t.Fatalf("write weak rules: %v", err)
	}

	rep, diffErr := RunDiffGitBase(ctx, repoDir, "HEAD", repoDir, DiffOptions{Solver: cfg, FailOnP0: true})
	if diffErr != nil {
		t.Fatalf("RunDiffGitBase failed: %v", diffErr)
	}
	if len(findFindingsByCode(rep, CodeDiffP0ContractWeaken)) == 0 {
		t.Fatalf("expected P0 %s despite .gitattributes export-ignore; got:\n%s", CodeDiffP0ContractWeaken, FormatDiffReportText(rep))
	}
}

// C2: `git replace` swapping the base commit with a weakened commit MUST be ignored
// via `--no-replace-objects`, so `RunDiffGitBase` still detects `SHR-DIFF-P0-CONTRACT-WEAKEN`.
func TestWave0_C2_GitReplaceBypassClosed(t *testing.T) {
	gitBin, err := exec.LookPath("git")
	if err != nil {
		t.Skip("git binary not in PATH")
	}
	ctx := context.Background()
	cfg := requireZ3Config(t, 10*time.Second)

	repoDir := t.TempDir()
	runTestGit(t, gitBin, repoDir, nil, "init")

	if err := os.MkdirAll(filepath.Join(repoDir, "src", "domain"), 0o755); err != nil {
		t.Fatalf("mkdir: %v", err)
	}
	if err := os.WriteFile(filepath.Join(repoDir, "sheer.toml"), []byte(wave0TestManifest), 0o600); err != nil {
		t.Fatalf("write sheer.toml: %v", err)
	}

	rulesStrong := `module app.domain.rules

pub fn score(x: Int32) -> Int32
    requires x >= 0 && x <= 100
    ensures result >= 0
{
    return x
}
`
	rulesWeak := `module app.domain.rules

pub fn score(x: Int32) -> Int32
    requires x >= 0 && x <= 100
    ensures result >= -10
{
    return x
}
`
	rulesPath := filepath.Join(repoDir, "src", "domain", "rules.sheer")
	if err := os.WriteFile(rulesPath, []byte(rulesStrong), 0o600); err != nil {
		t.Fatalf("write strong rules: %v", err)
	}
	runTestGit(t, gitBin, repoDir, nil, "add", ".")
	runTestGit(t, gitBin, repoDir, nil, "commit", "-m", "v1 strong")
	strongCommit := runTestGit(t, gitBin, repoDir, nil, "rev-parse", "HEAD")

	// Craft a spoofed commit containing the weakened contract and install a git replace ref!
	if err := os.WriteFile(rulesPath, []byte(rulesWeak), 0o600); err != nil {
		t.Fatalf("write weak rules: %v", err)
	}
	runTestGit(t, gitBin, repoDir, nil, "add", "src/domain/rules.sheer")
	weakTree := runTestGit(t, gitBin, repoDir, nil, "write-tree")
	weakCommit := runTestGit(t, gitBin, repoDir, []byte("spoofed weak commit\n"), "commit-tree", weakTree)
	// Restore index to HEAD while keeping working tree weakened.
	runTestGit(t, gitBin, repoDir, nil, "reset", "--mixed", strongCommit)
	// Install replace ref mapping strongCommit -> weakCommit.
	runTestGit(t, gitBin, repoDir, nil, "replace", strongCommit, weakCommit)

	rep, diffErr := RunDiffGitBase(ctx, repoDir, "HEAD", repoDir, DiffOptions{Solver: cfg, FailOnP0: true})
	if diffErr != nil {
		t.Fatalf("RunDiffGitBase failed: %v", diffErr)
	}
	if len(findFindingsByCode(rep, CodeDiffP0ContractWeaken)) == 0 {
		t.Fatalf("expected P0 %s despite git replace ref; got:\n%s", CodeDiffP0ContractWeaken, FormatDiffReportText(rep))
	}
}

// C2: Symlinks (`120000`) inside the scoped package subtree MUST be rejected with
// `SHR-PKG-UNSAFE-FILE`, while symlinks outside the package in a monorepo MUST be ignored.
func TestWave0_C2_GitSymlinkScopedRejection(t *testing.T) {
	gitBin, err := exec.LookPath("git")
	if err != nil {
		t.Skip("git binary not in PATH")
	}
	ctx := context.Background()
	cfg := requireZ3Config(t, 10*time.Second)

	repoDir := t.TempDir()
	runTestGit(t, gitBin, repoDir, nil, "init")

	pkgDir := filepath.Join(repoDir, "pkgs", "app")
	if err := os.MkdirAll(filepath.Join(pkgDir, "src", "domain"), 0o755); err != nil {
		t.Fatalf("mkdir: %v", err)
	}
	if err := os.WriteFile(filepath.Join(pkgDir, "sheer.toml"), []byte(wave0TestManifest), 0o600); err != nil {
		t.Fatalf("write sheer.toml: %v", err)
	}
	strongSrc := `module app.domain.calc

pub fn positive(x: Int32) -> Int32
    requires x >= 0 && x <= 100
    ensures result >= 0
{
    return x
}
`
	weakSrc := `module app.domain.calc

pub fn positive(x: Int32) -> Int32
    requires x >= 0 && x <= 100
{
    return x
}
`
	calcPath := filepath.Join(pkgDir, "src", "domain", "calc.sheer")
	if err := os.WriteFile(calcPath, []byte(strongSrc), 0o600); err != nil {
		t.Fatalf("write calc.sheer: %v", err)
	}
	runTestGit(t, gitBin, repoDir, nil, "add", ".")

	// Commit a 120000 symlink OUTSIDE pkgs/app/ (in other/evil_link).
	linkOID := runTestGit(t, gitBin, repoDir, []byte("/etc/passwd"), "hash-object", "-w", "--stdin")
	runTestGit(t, gitBin, repoDir, nil, "update-index", "--add", "--cacheinfo", "120000,"+linkOID+",other/evil_link")
	runTestGit(t, gitBin, repoDir, nil, "commit", "-m", "v1 monorepo with external symlink")

	// Weaken pkgs/app/src/domain/calc.sheer in working tree and diff pkgs/app against HEAD.
	if err := os.WriteFile(calcPath, []byte(weakSrc), 0o600); err != nil {
		t.Fatalf("write weak calc.sheer: %v", err)
	}

	// Subcase A: Symlink outside pkgs/app/ MUST be ignored; diff succeeds and catches weakening!
	rep, diffErr := RunDiffGitBase(ctx, pkgDir, "HEAD", pkgDir, DiffOptions{Solver: cfg, FailOnP0: true})
	if diffErr != nil {
		t.Fatalf("expected monorepo symlink outside package to be ignored, got error: %v", diffErr)
	}
	if len(findFindingsByCode(rep, CodeDiffP0ContractWeaken)) == 0 {
		t.Fatalf("expected P0 %s for monorepo subdir package; got:\n%s", CodeDiffP0ContractWeaken, FormatDiffReportText(rep))
	}

	// Subcase B: Single-file load of a 120000 symlink MUST be rejected with SHR-PKG-UNSAFE-FILE.
	if _, singleErr := LoadSingleFileFromGitRef(repoDir, "HEAD", "other/evil_link"); singleErr == nil || !strings.Contains(singleErr.Error(), CodePkgUnsafeFile) {
		t.Fatalf("expected %s for single-file symlink load, got: %v", CodePkgUnsafeFile, singleErr)
	}

	// Subcase C: Commit a 120000 symlink INSIDE pkgs/app/ -> MUST be rejected with SHR-PKG-UNSAFE-FILE!
	runTestGit(t, gitBin, repoDir, nil, "update-index", "--add", "--cacheinfo", "120000,"+linkOID+",pkgs/app/src/domain/evil.sheer")
	runTestGit(t, gitBin, repoDir, nil, "commit", "-m", "v2 symlink inside package")

	if _, loadErr := LoadProgramFromGitRef(pkgDir, "HEAD"); loadErr == nil || !strings.Contains(loadErr.Error(), CodePkgUnsafeFile) {
		t.Fatalf("expected %s for symlink inside package subtree, got: %v", CodePkgUnsafeFile, loadErr)
	}
}

func TestWave0_GitLoaderHardeningHelpers(t *testing.T) {
	// 1. parseGitVersion checks (M3 minimum 2.30).
	cases := []struct {
		raw   string
		maj   int
		min   int
		ok    bool
		allow bool
	}{
		{"git version 2.30.0", 2, 30, true, true},
		{"git version 2.40.0.windows.1", 2, 40, true, true},
		{"git version 2.39.3 (Apple Git-146)", 2, 39, true, true},
		{"git version 3.0.1", 3, 0, true, true},
		{"git version 2.29.2", 2, 29, true, false},
		{"git version 1.9.5", 1, 9, true, false},
		{"not git", 0, 0, false, false},
	}
	for _, tc := range cases {
		maj, min, ok := parseGitVersion(tc.raw)
		if ok != tc.ok || maj != tc.maj || min != tc.min {
			t.Errorf("parseGitVersion(%q) = (%d, %d, %v), want (%d, %d, %v)", tc.raw, maj, min, ok, tc.maj, tc.min, tc.ok)
		}
		allowed := ok && (maj > minGitMajor || (maj == minGitMajor && min >= minGitMinor))
		if allowed != tc.allow {
			t.Errorf("version %q allowed=%v, want %v", tc.raw, allowed, tc.allow)
		}
	}

	// 2. cleanGitEnv strips inherited GIT_* (case-insensitive) and sets hardened defaults.
	t.Run("cleanGitEnv", func(t *testing.T) {
		t.Setenv("GIT_DIR", "/evil/gitdir")
		t.Setenv("Git_Config_Parameters", "'core.sshCommand=evil'")
		env := cleanGitEnv()
		seenAllowProtoEmpty := false
		seenNoSystem := false
		for _, kv := range env {
			if strings.HasPrefix(strings.ToUpper(kv), "GIT_DIR=") {
				t.Fatalf("cleanGitEnv leaked GIT_DIR: %q", kv)
			}
			if strings.HasPrefix(strings.ToUpper(kv), "GIT_CONFIG_PARAMETERS=") {
				t.Fatalf("cleanGitEnv leaked GIT_CONFIG_PARAMETERS: %q", kv)
			}
			if kv == "GIT_ALLOW_PROTOCOL=" {
				seenAllowProtoEmpty = true
			}
			if kv == "GIT_CONFIG_NOSYSTEM=1" {
				seenNoSystem = true
			}
		}
		if !seenAllowProtoEmpty || !seenNoSystem {
			t.Fatalf("cleanGitEnv missing required hardened vars: allowProto=%v noSystem=%v", seenAllowProtoEmpty, seenNoSystem)
		}
	})

	// 3. fetchGitBlobsBatch fails closed on `<oid> missing` (even though git exits 0).
	gitBin, err := exec.LookPath("git")
	if err == nil {
		repoDir := t.TempDir()
		runTestGit(t, gitBin, repoDir, nil, "init")
		err = withEmptyHooksDir(func(hooksDir string) error {
			_, batchErr := fetchGitBlobsBatch(gitBin, hooksDir, repoDir, []selectedGitBlob{
				{relPath: "missing.sheer", oid: "0123456789abcdef0123456789abcdef01234567"},
			}, maxGitFileBytes, maxGitTotalBytes)
			return batchErr
		})
		if err == nil || !strings.Contains(err.Error(), "missing") {
			t.Fatalf("expected missing blob error from fetchGitBlobsBatch, got: %v", err)
		}
	}
}

// P0-2 End-to-End L2 Verification: Reachable external module with `pub const BOOM = 1 / 0`
// MUST be refuted by RunL2; unreachable external module with `pub const BOOM = 1 / 0` MUST emit 0 VCs.
func TestWave0_P02_RunL2LinkedExternalClosure(t *testing.T) {
	ctx := context.Background()
	cfg := requireZ3Config(t, 10*time.Second)

	t.Run("reachable external BOOM refuted by L2", func(t *testing.T) {
		rootSrc := `module app.service.main

import ext.bad.{BOOM}

pub fn useBoom() -> Int32 {
    return BOOM
}
`
		badExtSrc := `module ext.bad

pub const BOOM: Int32 = 1 / 0
`
		prog := sir.CheckFiles(nil, []*sir.FileInput{
			{RelPath: "src/service/main.sheer", Source: rootSrc, Layer: ""},
		}, sir.CheckOptions{
			ExternalInputs: []*sir.FileInput{
				{RelPath: "packages/ext/bad.sheer", Source: badExtSrc, Package: "ext.bad", IsExternal: true},
			},
		})
		if cst.HasErrors(prog.Diagnostics) {
			t.Fatalf("unexpected SIR errors: %v", prog.Diagnostics)
		}
		vprog := vir.Lower(prog, vir.LowerOptions{})
		if cst.HasErrors(vprog.Diagnostics) {
			t.Fatalf("unexpected VIR errors: %v", vprog.Diagnostics)
		}
		results, err := RunL2(ctx, prog, vprog, L2Options{Solver: cfg})
		if err != nil {
			t.Fatalf("RunL2 failed: %v", err)
		}
		refuted := false
		for _, r := range results {
			if r.Module == "ext.bad" && r.Status == StatusRefuted {
				refuted = true
			}
		}
		if !refuted {
			t.Fatalf("expected reachable external ext.bad.BOOM to be StatusRefuted by RunL2, got: %+v", results)
		}
	})

	t.Run("unreachable external BOOM produces 0 VCs and passes L2", func(t *testing.T) {
		rootSrc := `module app.service.main

pub fn ok(x: Int32) -> Int32
    requires x >= 0 && x <= 10
    ensures result >= 0
{
    return x
}
`
		badExtSrc := `module ext.unused

pub const BOOM: Int32 = 1 / 0
`
		prog := sir.CheckFiles(nil, []*sir.FileInput{
			{RelPath: "src/service/main.sheer", Source: rootSrc, Layer: ""},
		}, sir.CheckOptions{
			ExternalInputs: []*sir.FileInput{
				{RelPath: "packages/ext/unused.sheer", Source: badExtSrc, Package: "ext.unused", IsExternal: true},
			},
		})
		if cst.HasErrors(prog.Diagnostics) {
			t.Fatalf("unexpected SIR errors: %v", prog.Diagnostics)
		}
		vprog := vir.Lower(prog, vir.LowerOptions{})
		for _, vc := range vprog.VCs {
			if vc.Module == "ext.unused" {
				t.Fatalf("expected 0 VCs for unreachable external module ext.unused, got %s", vc.ID)
			}
		}
		results, err := RunL2(ctx, prog, vprog, L2Options{Solver: cfg})
		if err != nil {
			t.Fatalf("RunL2 failed: %v", err)
		}
		for _, r := range results {
			if r.Status != StatusVerified {
				t.Fatalf("expected all root VCs verified, got %s: %s (%s)", r.ID, r.Status, r.Detail)
			}
		}
	})
}
