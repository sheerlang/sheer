package verify

import (
	"context"
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/pkg"
	"github.com/sheerlang/sheer/internal/vir"
)

func writeWave3Files(t *testing.T, root string, files map[string]string) {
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

func initWave3GitRepo(t *testing.T, gitBin, dir string) {
	t.Helper()
	if err := os.MkdirAll(dir, 0o755); err != nil {
		t.Fatalf("mkdir %s: %v", dir, err)
	}
	runTestGit(t, gitBin, dir, nil, "init")
	runTestGit(t, gitBin, dir, nil, "config", "core.autocrlf", "false")
	runTestGit(t, gitBin, dir, nil, "config", "user.name", "Sheer Test")
	runTestGit(t, gitBin, dir, nil, "config", "user.email", "test@sheer.invalid")
}

// P0-5: Dependency removal + root shadowing bypass MUST be caught by BOTH:
//   - SHR-DIFF-P0-DEPS (dep removal + alias removal + module package-ownership transfer)
//   - SHR-DIFF-P0-CONTRACT-WEAKEN (full semantic diff across the ownership boundary!)
func TestWave3_P05_DepRemovalRootShadowingBypassClosed(t *testing.T) {
	ctx := context.Background()
	cfg := requireZ3Config(t, 15*time.Second)

	baseDir := t.TempDir()
	headDir := t.TempDir()

	// Base workspace: external path dep `guard` provides `module guard` with `ensures result <= 50`.
	writeWave3Files(t, baseDir, map[string]string{
		"sheer.toml": `[package]
name = "app"
version = "0.1.0"
edition = "2026"

[dependencies]
guard = { path = "packages/guard" }
`,
		"src/app.sheer": `module app

import guard.{clamp}

pub fn apply(x: Int32) -> Int32
    requires x >= 0 && x <= 100
{
    return clamp(x)
}
`,
		"packages/guard/sheer.toml": `[package]
name = "guard"
version = "0.1.0"
edition = "2026"
`,
		"packages/guard/guard.sheer": `module guard

pub fn clamp(x: Int32) -> Int32
    requires x >= 0 && x <= 100
    ensures result <= 50
{
    if x > 50 {
        return 50
    }
    return x
}
`,
	})

	// Head workspace: removes dep `guard` and shadows `module guard` in root WITHOUT `ensures result <= 50`!
	writeWave3Files(t, headDir, map[string]string{
		"sheer.toml": `[package]
name = "app"
version = "0.1.0"
edition = "2026"
`,
		"src/app.sheer": `module app

import guard.{clamp}

pub fn apply(x: Int32) -> Int32
    requires x >= 0 && x <= 100
{
    return clamp(x)
}
`,
		"src/guard.sheer": `module guard

pub fn clamp(x: Int32) -> Int32
    requires x >= 0 && x <= 100
{
    return x
}
`,
	})

	rep, err := RunDiffPaths(ctx, baseDir, headDir, DiffOptions{Solver: cfg, FailOnP0: true})
	if err != nil {
		t.Fatalf("RunDiffPaths failed: %v", err)
	}

	depFindings := findFindingsByCode(rep, CodeDiffP0Deps)
	if len(depFindings) == 0 {
		t.Fatalf("expected %s findings for dep removal + ownership transfer, got:\n%s",
			CodeDiffP0Deps, FormatDiffReportText(rep))
	}

	foundRemoval := false
	foundTransfer := false
	for _, f := range depFindings {
		if f.Severity != DiffP0 {
			t.Errorf("expected P0 severity for %s, got %s: %+v", CodeDiffP0Deps, f.Severity, f)
		}
		if f.Symbol == "-guard" {
			foundRemoval = true
		}
		if f.Module == "guard" && strings.Contains(f.Message, "transferred package ownership") {
			foundTransfer = true
		}
	}
	if !foundRemoval {
		t.Errorf("expected P0 dep removal finding (-guard), got:\n%s", FormatDiffReportText(rep))
	}
	if !foundTransfer {
		t.Errorf("expected P0 package-ownership transfer finding for module guard, got:\n%s", FormatDiffReportText(rep))
	}

	weakenFindings := findFindingsByCode(rep, CodeDiffP0ContractWeaken)
	if len(weakenFindings) == 0 {
		t.Fatalf("expected %s across dep->root ownership transfer, got:\n%s",
			CodeDiffP0ContractWeaken, FormatDiffReportText(rep))
	}
	foundClampWeaken := false
	for _, f := range weakenFindings {
		if f.Module == "guard" && f.Symbol == "clamp" {
			foundClampWeaken = true
		}
	}
	if !foundClampWeaken {
		t.Errorf("expected %s specifically for guard.clamp, got:\n%s",
			CodeDiffP0ContractWeaken, FormatDiffReportText(rep))
	}

	// P0-5: Single-file OnlyModules filter MUST NOT suppress SHR-DIFF-P0-DEPS!
	filteredRep, err := RunDiffPaths(ctx, baseDir, headDir, DiffOptions{
		Solver:      cfg,
		OnlyModules: []string{"app"},
	})
	if err != nil {
		t.Fatalf("RunDiffPaths with OnlyModules failed: %v", err)
	}
	if len(findFindingsByCode(filteredRep, CodeDiffP0Deps)) == 0 {
		t.Fatalf("expected %s NOT to be suppressed by OnlyModules=[\"app\"], got:\n%s",
			CodeDiffP0Deps, FormatDiffReportText(filteredRep))
	}
}

// P1-4: Adding, modifying, and removing root `[overrides]` MUST emit SHR-DIFF-P0-DEPS
// (and MUST NOT be suppressed by OnlyModules).
func TestWave3_P14_OverridesDiffP0Deps(t *testing.T) {
	ctx := context.Background()
	cfg := requireZ3Config(t, 15*time.Second)

	makeWorkspace := func(overrideBlock string) string {
		dir := t.TempDir()
		manifest := `[package]
name = "app"
version = "0.1.0"
edition = "2026"

[dependencies]
mid = { path = "packages/mid" }
` + overrideBlock

		writeWave3Files(t, dir, map[string]string{
			"sheer.toml": manifest,
			"src/app.sheer": `module app

import mid.{callLeaf}

pub fn run(x: Int32) -> Int32
    requires x >= 0 && x <= 10
{
    return callLeaf(x)
}
`,
			"packages/mid/sheer.toml": `[package]
name = "mid"
version = "0.1.0"
edition = "2026"

[dependencies]
leaf = { path = "../leaf_v1" }
`,
			"packages/mid/mid.sheer": `module mid

import leaf.{val}

pub fn callLeaf(x: Int32) -> Int32
    requires x >= 0 && x <= 10
{
    return val(x)
}
`,
			"packages/leaf_v1/sheer.toml": `[package]
name = "leaf"
version = "0.1.0"
edition = "2026"
`,
			"packages/leaf_v1/leaf.sheer": `module leaf

pub fn val(x: Int32) -> Int32 {
    return x
}
`,
			"packages/leaf_v2/sheer.toml": `[package]
name = "leaf"
version = "0.2.0"
edition = "2026"
`,
			"packages/leaf_v2/leaf.sheer": `module leaf

pub fn val(x: Int32) -> Int32 {
    return x
}
`,
			"packages/leaf_v3/sheer.toml": `[package]
name = "leaf"
version = "0.3.0"
edition = "2026"
`,
			"packages/leaf_v3/leaf.sheer": `module leaf

pub fn val(x: Int32) -> Int32 {
    return x
}
`,
		})
		return dir
	}

	wsNone := makeWorkspace("")
	wsOv2 := makeWorkspace("\n[overrides]\nleaf = { path = \"packages/leaf_v2\" }\n")
	wsOv3 := makeWorkspace("\n[overrides]\nleaf = { path = \"packages/leaf_v3\" }\n")

	assertOverrideP0 := func(t *testing.T, base, head, wantSubstr string) {
		t.Helper()
		rep, err := RunDiffPaths(ctx, base, head, DiffOptions{
			Solver:      cfg,
			OnlyModules: []string{"app"}, // Also verify OnlyModules does not suppress [overrides] diff.
		})
		if err != nil {
			t.Fatalf("RunDiffPaths failed: %v", err)
		}
		found := false
		for _, f := range findFindingsByCode(rep, CodeDiffP0Deps) {
			if f.Severity == DiffP0 && f.Symbol == "[overrides.leaf]" && strings.Contains(f.Message, wantSubstr) {
				found = true
			}
		}
		if !found {
			t.Fatalf("expected P0 %s for [overrides.leaf] (%q), got:\n%s",
				CodeDiffP0Deps, wantSubstr, FormatDiffReportText(rep))
		}
	}

	t.Run("override added", func(t *testing.T) {
		assertOverrideP0(t, wsNone, wsOv2, "added")
	})
	t.Run("override modified", func(t *testing.T) {
		assertOverrideP0(t, wsOv2, wsOv3, "modified")
	})
	t.Run("override removed", func(t *testing.T) {
		assertOverrideP0(t, wsOv2, wsNone, "removed")
	})
}

// C3: Cold-cache `--git-base` dep bump MUST fail closed with SHR-PKG-CACHE-MISS
// explicitly naming `sheer fetch --git-base`, and succeed after `pkg.FetchWorkspace(..., GitBase: "HEAD~1")`,
// reporting SHR-DIFF-P0-DEPS.
func TestWave3_C3_ColdCacheGitBaseDepBump(t *testing.T) {
	gitBin, err := exec.LookPath("git")
	if err != nil {
		t.Skip("git binary not in PATH")
	}
	ctx := context.Background()
	cfg := requireZ3Config(t, 15*time.Second)

	tmp := t.TempDir()
	libRepo := filepath.Join(tmp, "lib-repo")
	appRepo := filepath.Join(tmp, "app-repo")
	warmCacheV1 := filepath.Join(tmp, "cache-v1")
	coldCacheV2 := filepath.Join(tmp, "cache-v2-only")

	// 1. Create upstream `lib` repo with tags v1.0.0 and v2.0.0.
	initWave3GitRepo(t, gitBin, libRepo)
	writeWave3Files(t, libRepo, map[string]string{
		"sheer.toml": `[package]
name = "lib"
version = "1.0.0"
edition = "2026"
`,
		"lib.sheer": `module lib

pub fn bump(x: Int32) -> Int32
    requires x >= 0 && x <= 100
{
    return x + 1
}
`,
	})
	runTestGit(t, gitBin, libRepo, nil, "add", "-A")
	runTestGit(t, gitBin, libRepo, nil, "commit", "-m", "v1.0.0")
	runTestGit(t, gitBin, libRepo, nil, "tag", "v1.0.0")

	writeWave3Files(t, libRepo, map[string]string{
		"sheer.toml": `[package]
name = "lib"
version = "2.0.0"
edition = "2026"
`,
		"lib.sheer": `module lib

pub fn bump(x: Int32) -> Int32
    requires x >= 0 && x <= 100
{
    return x + 2
}
`,
	})
	runTestGit(t, gitBin, libRepo, nil, "add", "-A")
	runTestGit(t, gitBin, libRepo, nil, "commit", "-m", "v2.0.0")
	runTestGit(t, gitBin, libRepo, nil, "tag", "v2.0.0")

	libURL, err := pkg.FileURLFromDir(libRepo)
	if err != nil {
		t.Fatalf("FileURLFromDir: %v", err)
	}

	// 2. Create `app` repo pinned at v1.0.0 (commit 1 = HEAD~1), then bumped to v2.0.0 (commit 2 = HEAD).
	initWave3GitRepo(t, gitBin, appRepo)
	writeWave3Files(t, appRepo, map[string]string{
		"sheer.toml": fmt.Sprintf(`[package]
name = "app"
version = "0.1.0"
edition = "2026"

[dependencies]
lib = { git = %q, tag = "v1.0.0" }
`, libURL),
		"src/app.sheer": `module app

import lib.{bump}

pub fn run(x: Int32) -> Int32
    requires x >= 0 && x <= 10
{
    return bump(x)
}
`,
	})
	if _, err := pkg.LockWorkspace(ctx, appRepo, pkg.LockOptions{CacheDir: warmCacheV1}); err != nil {
		t.Fatalf("LockWorkspace(v1) failed: %v", err)
	}
	runTestGit(t, gitBin, appRepo, nil, "add", "-A")
	runTestGit(t, gitBin, appRepo, nil, "commit", "-m", "pin lib v1.0.0")

	// Commit 2: bump to v2.0.0 using a fresh cache that ONLY has v2.0.0!
	writeWave3Files(t, appRepo, map[string]string{
		"sheer.toml": fmt.Sprintf(`[package]
name = "app"
version = "0.1.0"
edition = "2026"

[dependencies]
lib = { git = %q, tag = "v2.0.0" }
`, libURL),
	})
	if _, err := pkg.LockWorkspace(ctx, appRepo, pkg.LockOptions{CacheDir: coldCacheV2}); err != nil {
		t.Fatalf("LockWorkspace(v2) failed: %v", err)
	}
	runTestGit(t, gitBin, appRepo, nil, "add", "-A")
	runTestGit(t, gitBin, appRepo, nil, "commit", "-m", "bump lib v2.0.0")

	// 3. Cold-cache RunDiffGitBase MUST fail closed naming `sheer fetch --git-base HEAD~1`!
	_, coldErr := RunDiffGitBase(ctx, appRepo, "HEAD~1", appRepo, DiffOptions{
		Solver:   cfg,
		Locked:   true,
		CacheDir: coldCacheV2,
	})
	if coldErr == nil {
		t.Fatalf("expected cold-cache RunDiffGitBase to fail with %s, got nil", pkg.CodePkgCacheMiss)
	}
	if !strings.Contains(coldErr.Error(), pkg.CodePkgCacheMiss) || !strings.Contains(coldErr.Error(), "sheer fetch --git-base") {
		t.Fatalf("expected error containing %s and `sheer fetch --git-base`, got: %v", pkg.CodePkgCacheMiss, coldErr)
	}

	// 4. Populate base commit's locked git deps via FetchWorkspace(GitBase: "HEAD~1").
	if _, err := pkg.FetchWorkspace(ctx, appRepo, pkg.FetchOptions{
		GitBase:  "HEAD~1",
		CacheDir: coldCacheV2,
	}); err != nil {
		t.Fatalf("FetchWorkspace(GitBase: HEAD~1) failed: %v", err)
	}

	// 5. Re-run RunDiffGitBase: MUST succeed and report P0 SHR-DIFF-P0-DEPS for `lib`!
	rep, err := RunDiffGitBase(ctx, appRepo, "HEAD~1", appRepo, DiffOptions{
		Solver:   cfg,
		Locked:   true,
		CacheDir: coldCacheV2,
	})
	if err != nil {
		t.Fatalf("RunDiffGitBase after FetchWorkspace(--git-base) failed: %v", err)
	}
	foundLibBump := false
	for _, f := range findFindingsByCode(rep, CodeDiffP0Deps) {
		if f.Severity == DiffP0 && f.Symbol == "lib" {
			foundLibBump = true
		}
	}
	if !foundLibBump {
		t.Fatalf("expected P0 %s finding for bumped dep `lib`, got:\n%s",
			CodeDiffP0Deps, FormatDiffReportText(rep))
	}
}

// C4: LF committed `path` dep vs CRLF worktree `path` dep with identical semantics
// MUST produce 0 P0 findings (LF-normalized ContentHash equality).
func TestWave3_C4_LFBaseVsCRLFWorktreePathDepZeroP0(t *testing.T) {
	gitBin, err := exec.LookPath("git")
	if err != nil {
		t.Skip("git binary not in PATH")
	}
	ctx := context.Background()
	cfg := requireZ3Config(t, 15*time.Second)

	repoDir := t.TempDir()
	initWave3GitRepo(t, gitBin, repoDir)

	helperManifestLF := "[package]\nname = \"helper\"\nversion = \"0.1.0\"\nedition = \"2026\"\n"
	helperSrcLF := "module helper\n\npub fn double(x: Int32) -> Int32\n    requires x >= 0 && x <= 100\n    ensures result == x + x\n{\n    return x + x\n}\n"

	writeWave3Files(t, repoDir, map[string]string{
		"sheer.toml": "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\n[dependencies]\nhelper = { path = \"packages/helper\" }\n",
		"src/app.sheer": "module app\n\nimport helper.{double}\n\npub fn run(x: Int32) -> Int32\n    requires x >= 0 && x <= 10\n    ensures result == x + x\n{\n    return double(x)\n}\n",
		"packages/helper/sheer.toml":   helperManifestLF,
		"packages/helper/helper.sheer": helperSrcLF,
	})
	runTestGit(t, gitBin, repoDir, nil, "add", "-A")
	runTestGit(t, gitBin, repoDir, nil, "commit", "-m", "v1 LF")

	// Rewrite path dep files with CRLF in working tree.
	writeWave3Files(t, repoDir, map[string]string{
		"packages/helper/sheer.toml":   strings.ReplaceAll(helperManifestLF, "\n", "\r\n"),
		"packages/helper/helper.sheer": strings.ReplaceAll(helperSrcLF, "\n", "\r\n"),
	})

	rep, err := RunDiffGitBase(ctx, repoDir, "HEAD", repoDir, DiffOptions{Solver: cfg})
	if err != nil {
		t.Fatalf("RunDiffGitBase failed: %v", err)
	}
	if rep.P0Count != 0 || rep.P1Count != 0 {
		t.Fatalf("expected 0 P0 and 0 P1 findings for LF base vs CRLF worktree path dep, got:\n%s",
			FormatDiffReportText(rep))
	}
}

// P1-10: Reachable external dependency actor emits `l3_skipped_dependency` in default L3 mode,
// passes under l3Strict=false, fails closed under l3Strict=true, and passes full L3 BFS under
// VerifyDeps=true + l3Strict=true! Also verifies M8 findModulesForFile & VerifyAll.
func TestWave3_P110_L3SkippedDependencyAndStrictFailClosed(t *testing.T) {
	ctx := context.Background()
	cfg := requireZ3Config(t, 15*time.Second)

	wsDir := t.TempDir()
	writeWave3Files(t, wsDir, map[string]string{
		"sheer.toml": `[package]
name = "app"
version = "0.1.0"
edition = "2026"

[dependencies]
vault = { path = "packages/vault" }
unused = { path = "packages/unused" }
`,
		"src/app.sheer": `module app

import vault.{Vault}

pub fn makeVault() -> Vault
    effects { stateful }
{
    return Vault(5)
}
`,
		"packages/vault/sheer.toml": `[package]
name = "vault"
version = "0.1.0"
edition = "2026"
`,
		"packages/vault/vault.sheer": `module vault

pub actor Vault(limit: Int32)
    requires limit >= 1 && limit <= 5
{
    state count: Int32 = 0
    invariant self.count >= 0 && self.count <= limit

    @exclusive
    pub fn add(self, delta: Int32) -> Int32
        requires delta >= 1 && delta <= 2
        ensures result >= 0
    {
        if self.count + delta <= limit {
            self.count += delta
        }
        return self.count
    }
}
`,
		"packages/unused/sheer.toml": `[package]
name = "unused"
version = "0.1.0"
edition = "2026"
`,
		"packages/unused/unused.sheer": `module unused

pub fn helper(x: Int32) -> Int32
    requires x >= 0 && x <= 10
    ensures result >= 0
{
    return x
}
`,
	})

	loaded, err := LoadProgramFromPath(wsDir)
	if err != nil {
		t.Fatalf("LoadProgramFromPath failed: %v", err)
	}
	defer loaded.Close()
	if cst.HasErrors(loaded.Program.Diagnostics) {
		t.Fatalf("unexpected SIR errors: %v", loaded.Program.Diagnostics)
	}

	// M8 check: findModulesForFile works for both root RelPath and external DisplayPath (`vault:vault.sheer`).
	rootMods := findModulesForFile(loaded, filepath.Join(wsDir, "src", "app.sheer"))
	if len(rootMods) != 1 || rootMods[0] != "app" {
		t.Fatalf("findModulesForFile(root file) = %v, want [app]", rootMods)
	}
	extDisplayMods := findModulesForFile(loaded, "vault:vault.sheer")
	if len(extDisplayMods) != 1 || extDisplayMods[0] != "vault" {
		t.Fatalf("findModulesForFile(vault:vault.sheer) = %v, want [vault]", extDisplayMods)
	}
	extAbsMods := findModulesForFile(loaded, filepath.Join(wsDir, "packages", "vault", "vault.sheer"))
	if len(extAbsMods) != 1 || extAbsMods[0] != "vault" {
		t.Fatalf("findModulesForFile(abs vault.sheer) = %v, want [vault]", extAbsMods)
	}

	// 1. Default mode: L2 checks linked dependency VCs (with Package/IsDependency),
	//    L3 emits L3SkippedDependency, RenderTLA skips stub, l3Strict=false passes, l3Strict=true fails closed!
	defaultVIR := vir.Lower(loaded.Program, vir.LowerOptions{})
	if cst.HasErrors(defaultVIR.Diagnostics) {
		t.Fatalf("default VIR diagnostics: %v", defaultVIR.Diagnostics)
	}

	// Unlinked `unused` must NOT be in default VCs.
	for _, vc := range defaultVIR.VCs {
		if vc.Module == "unused" {
			t.Fatalf("unexpected VC for unlinked dep `unused` in default mode: %s", vc.ID)
		}
	}

	l2Default, err := RunL2(ctx, loaded.Program, defaultVIR, L2Options{Solver: cfg})
	if err != nil {
		t.Fatalf("RunL2(default) failed: %v", err)
	}
	foundDepL2VC := false
	for _, r := range l2Default {
		if r.Status != StatusVerified {
			t.Fatalf("expected all default L2 VCs verified, got %s: %s (%s)", r.ID, r.Status, r.Detail)
		}
		if r.Module == "vault" && r.Package == "vault" && r.IsDependency {
			foundDepL2VC = true
		}
	}
	if !foundDepL2VC {
		t.Fatalf("expected L2 VC results tagged with Package=vault and IsDependency=true")
	}

	l3Default, err := RunL3(ctx, loaded.Program, defaultVIR, DefaultL3Options())
	if err != nil {
		t.Fatalf("RunL3(default) failed: %v", err)
	}
	if len(l3Default) != 1 {
		t.Fatalf("expected 1 L3 result for vault.Vault, got %d: %+v", len(l3Default), l3Default)
	}
	if l3Default[0].Status != L3SkippedDependency || l3Default[0].Package != "vault" || !l3Default[0].IsDependency {
		t.Fatalf("expected L3SkippedDependency with Package=vault, IsDependency=true; got %+v", l3Default[0])
	}

	// RenderTLA / EmitTLA must skip SkippedDependency stubs.
	if tlaFiles := RenderTLA(defaultVIR); len(tlaFiles) != 0 {
		t.Fatalf("expected RenderTLA to skip SkippedDependency stubs, got %d files", len(tlaFiles))
	}

	repNonStrict := AssembleVerifyReport(cfg.Kind, "", defaultVIR.Diagnostics, l2Default, l3Default, false)
	if !repNonStrict.Passed {
		t.Fatalf("expected AssembleVerifyReport(l3Strict=false) to pass when L2 verified and dep actor skipped:\n%s",
			FormatVerifyReportText(repNonStrict))
	}
	if repNonStrict.L3Summary == nil || repNonStrict.L3Summary.SkippedDependency != 1 {
		t.Fatalf("expected L3Summary.SkippedDependency == 1, got %+v", repNonStrict.L3Summary)
	}
	txt := FormatVerifyReportText(repNonStrict)
	if !strings.Contains(txt, "1 skipped_dependency") || !strings.Contains(txt, "[vault]") {
		t.Fatalf("expected text report to contain `1 skipped_dependency` and `[vault]`, got:\n%s", txt)
	}
	jsonBytes, err := RenderVerifyReportJSON(repNonStrict)
	if err != nil {
		t.Fatalf("RenderVerifyReportJSON failed: %v", err)
	}
	var decoded VerifyReport
	if err := json.Unmarshal(jsonBytes, &decoded); err != nil {
		t.Fatalf("unmarshal VerifyReport JSON: %v", err)
	}
	if decoded.L3Summary == nil || decoded.L3Summary.SkippedDependency != 1 {
		t.Fatalf("expected JSON L3Summary.SkippedDependency == 1, got %+v", decoded.L3Summary)
	}

	// --l3-strict MUST fail closed when any L3SkippedDependency remains!
	repStrict := AssembleVerifyReport(cfg.Kind, "", defaultVIR.Diagnostics, l2Default, l3Default, true)
	if repStrict.Passed {
		t.Fatalf("expected AssembleVerifyReport(l3Strict=true) to FAIL CLOSED on L3SkippedDependency")
	}

	// 2. VerifyDeps=true: full L3 BFS on dependency actor passes even with l3Strict=true!
	depsVIR := vir.Lower(loaded.Program, vir.LowerOptions{VerifyDeps: true})
	l2Deps, err := RunL2(ctx, loaded.Program, depsVIR, L2Options{Solver: cfg})
	if err != nil {
		t.Fatalf("RunL2(VerifyDeps) failed: %v", err)
	}
	l3Deps, err := RunL3(ctx, loaded.Program, depsVIR, DefaultL3Options())
	if err != nil {
		t.Fatalf("RunL3(VerifyDeps) failed: %v", err)
	}
	if len(l3Deps) != 1 || l3Deps[0].Status != L3Verified || l3Deps[0].Package != "vault" || !l3Deps[0].IsDependency {
		t.Fatalf("expected vault.Vault to be L3Verified under VerifyDeps=true, got %+v", l3Deps)
	}
	if tlaFiles := RenderTLA(depsVIR); len(tlaFiles) != 2 {
		t.Fatalf("expected RenderTLA to emit 2 files (.tla/.cfg) for vault.Vault under VerifyDeps=true, got %d", len(tlaFiles))
	}
	repDepsStrict := AssembleVerifyReport(cfg.Kind, "", depsVIR.Diagnostics, l2Deps, l3Deps, true)
	if !repDepsStrict.Passed {
		t.Fatalf("expected AssembleVerifyReport(VerifyDeps=true, l3Strict=true) to PASS:\n%s",
			FormatVerifyReportText(repDepsStrict))
	}
	if repDepsStrict.L3Summary == nil || repDepsStrict.L3Summary.Verified != 1 || repDepsStrict.L3Summary.SkippedDependency != 0 {
		t.Fatalf("expected L3Summary Verified=1 SkippedDependency=0, got %+v", repDepsStrict.L3Summary)
	}

	// 3. VerifyAll=true: also lowers unlinked external module `unused`!
	allVIR := vir.Lower(loaded.Program, vir.LowerOptions{VerifyAll: true})
	foundUnusedVC := false
	for _, vc := range allVIR.VCs {
		if vc.Module == "unused" && vc.Package == "unused" && vc.IsDependency {
			foundUnusedVC = true
		}
	}
	if !foundUnusedVC {
		t.Fatalf("expected VerifyAll=true to lower unlinked external module `unused`")
	}
}
