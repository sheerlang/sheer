package pkg

import (
	"bytes"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/sir"
)

func runTestGitWithStdin(t *testing.T, dir, stdin string, args ...string) string {
	t.Helper()
	cmd := exec.Command("git", args...)
	cmd.Dir = dir
	cmd.Stdin = strings.NewReader(stdin)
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

func hasErrorDiags(diags []cst.Diagnostic) bool {
	for _, d := range diags {
		if d.Severity == cst.SeverityError {
			return true
		}
	}
	return false
}

func hasDiagCode(diags []cst.Diagnostic, code string) bool {
	for _, d := range diags {
		if d.Code == code {
			return true
		}
	}
	return false
}

// -----------------------------------------------------------------------------
// Repo Smoke Test: All 15 Examples + First-Class path Dependency `packages/ext`
// -----------------------------------------------------------------------------

func TestCheckDirRepoExamplesSmoke(t *testing.T) {
	repoRoot, err := filepath.Abs("../..")
	if err != nil {
		t.Fatalf("resolve repo root: %v", err)
	}

	prog, ws, err := CheckDir(repoRoot, LoadOptions{})
	if err != nil {
		t.Fatalf("pkg.CheckDir(%s) failed: %v", repoRoot, err)
	}
	if ws == nil || prog == nil {
		t.Fatalf("expected non-nil prog and ws")
	}
	if hasErrorDiags(prog.Diagnostics) {
		for _, d := range prog.Diagnostics {
			t.Errorf("diagnostic: %s", d.String())
		}
		t.Fatalf("expected 0 error diagnostics across all 15 examples + packages/ext")
	}
	if len(prog.Modules) != 16 {
		t.Fatalf("expected 16 modules (15 examples + ext.postgres), got %d", len(prog.Modules))
	}
	if len(prog.Packages) != 2 {
		t.Fatalf("expected 2 PackageRecords (ext, sheer_examples), got %d", len(prog.Packages))
	}
	if prog.Packages[0].CanonicalName != "ext" || prog.Packages[1].CanonicalName != "sheer_examples" {
		t.Fatalf("unexpected sorted Packages: %q, %q", prog.Packages[0].CanonicalName, prog.Packages[1].CanonicalName)
	}

	extMod := prog.CanonicalModule("ext.postgres")
	if extMod == nil {
		t.Fatalf("expected ext.postgres module")
	}
	if extMod.FilePath != "ext:postgres.sheer" {
		t.Errorf("expected M8 DisplayPath %q, got %q", "ext:postgres.sheer", extMod.FilePath)
	}
	if extMod.SourceRelPath != "postgres.sheer" {
		t.Errorf("expected SourceRelPath %q, got %q", "postgres.sheer", extMod.SourceRelPath)
	}
}

// -----------------------------------------------------------------------------
// End-to-End Multi-Package Integration Tests (Attack A, M6, M8, P1-13, CheckTarget)
// -----------------------------------------------------------------------------

func TestCheckDirMultiPackageAttackAAndM8(t *testing.T) {
	wsDir := t.TempDir()
	writeTestFiles(t, wsDir, map[string]string{
		"sheer.toml": `[package]
name = "root-app"
version = "0.1.0"
edition = "2026"

[dependencies]
cfg = { path = "deps/conf-v2", package = "conf-v2" }
mid = { path = "deps/mid" }
`,
		"src/lib.sheer": `module root_app.lib

pub fn value() -> Int32 {
    return cfg.LIMIT + mid.from_trans()
}
`,
		"deps/conf-v2/sheer.toml": `[package]
name = "conf-v2"
version = "0.1.0"
edition = "2026"
`,
		"deps/conf-v2/src/lib.sheer": `module conf_v2

pub const LIMIT: Int32 = 42
`,
		"deps/mid/sheer.toml": `[package]
name = "mid"
version = "0.1.0"
edition = "2026"

[dependencies]
cfg = { path = "../cfg" }
`,
		"deps/mid/src/lib.sheer": `module mid

pub fn from_trans() -> Int32 {
    return cfg.LIMIT
}
`,
		"deps/cfg/sheer.toml": `[package]
name = "cfg"
version = "0.1.0"
edition = "2026"
`,
		"deps/cfg/src/lib.sheer": `module cfg

pub const LIMIT: Int32 = 999
`,
	})

	prog, ws, err := CheckDir(wsDir, LoadOptions{})
	if err != nil {
		t.Fatalf("CheckDir failed: %v", err)
	}
	if hasErrorDiags(prog.Diagnostics) {
		t.Fatalf("unexpected diagnostics: %v", prog.Diagnostics)
	}
	if len(ws.Packages) != 4 {
		t.Fatalf("expected 4 packages, got %d", len(ws.Packages))
	}

	// M8: Distinct package-qualified FilePaths despite identical `src/lib.sheer` relPaths.
	rootMod := prog.CanonicalModule("root_app.lib")
	confMod := prog.CanonicalModule("conf_v2")
	midMod := prog.CanonicalModule("mid")
	cfgMod := prog.CanonicalModule("cfg")
	if rootMod.FilePath != "src/lib.sheer" ||
		confMod.FilePath != "conf_v2:src/lib.sheer" ||
		midMod.FilePath != "mid:src/lib.sheer" ||
		cfgMod.FilePath != "cfg:src/lib.sheer" {
		t.Fatalf("unexpected M8 FilePaths: root=%q conf=%q mid=%q cfg=%q",
			rootMod.FilePath, confMod.FilePath, midMod.FilePath, cfgMod.FilePath)
	}

	// P0-1 Attack A: `cfg.LIMIT` in root_app.lib resolves to `conf_v2`, while in `mid` it resolves to `cfg`.
	foundConfRef := false
	foundTransRef := false
	for _, ref := range prog.ResolvedRefs {
		if ref != nil && ref.Kind == sir.RefConst && ref.Name == "LIMIT" {
			if ref.Module == "conf_v2" {
				foundConfRef = true
			}
			if ref.Module == "cfg" {
				foundTransRef = true
			}
		}
	}
	if !foundConfRef || !foundTransRef {
		t.Fatalf("expected distinct canonical LIMIT refs (conf_v2=%v, cfg=%v)", foundConfRef, foundTransRef)
	}
}

func TestCheckDirM6DependencyLayersAndSensitive(t *testing.T) {
	wsDir := t.TempDir()
	writeTestFiles(t, wsDir, map[string]string{
		"sheer.toml": `[package]
name = "root-cli"
version = "0.1.0"
edition = "2026"

[dependencies]
dep = { path = "deps/dep" }
`,
		"src/main.sheer": `module root_cli.main
pub fn main() -> Int32 { return 0 }
`,
		"deps/dep/sheer.toml": `[package]
name = "dep"
version = "0.1.0"
edition = "2026"

[layers.pure]
paths = ["src/pure/**"]
allow_effects = []

[layers.api]
paths = ["src/api/**"]
depends_on = ["pure"]
allow_effects = ["*"]
public_boundary = true
`,
		"deps/dep/src/pure/bad.sheer": `module dep.pure.bad
pub effect Forbidden {}
`,
		"deps/dep/src/api/leak.sheer": `module dep.api.leak
@sensitive
pub type Token = String
pub fn echo(t: Token) -> Int32 {
    let _ = t
    return 1
}
`,
	})

	prog, _, err := CheckDir(wsDir, LoadOptions{})
	if err != nil {
		t.Fatalf("CheckDir failed: %v", err)
	}
	if !hasDiagCode(prog.Diagnostics, "SHR-LAYER-VIOLATION") {
		t.Errorf("expected SHR-LAYER-VIOLATION from dependency's own [layers.pure], got %v", prog.Diagnostics)
	}
	if !hasDiagCode(prog.Diagnostics, sir.DiagCodeSensitiveLeak) {
		t.Errorf("expected %s from dependency's own public_boundary, got %v", sir.DiagCodeSensitiveLeak, prog.Diagnostics)
	}
}

func TestCheckDirP113AsDependency(t *testing.T) {
	t.Run("rejects_bad_root_module_prefix", func(t *testing.T) {
		wsDir := t.TempDir()
		writeTestFiles(t, wsDir, map[string]string{
			"sheer.toml":    "[package]\nname = \"acme-pkg\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
			"src/lib.sheer": "module not_acme.lib\npub fn ok() -> Int32 { return 1 }\n",
		})
		prog, _, err := CheckDir(wsDir, LoadOptions{AsDependency: true})
		if err != nil {
			t.Fatalf("unexpected load error: %v", err)
		}
		if !hasDiagCode(prog.Diagnostics, CodePkgNamespace) {
			t.Fatalf("expected %s, got %v", CodePkgNamespace, prog.Diagnostics)
		}
	})

	t.Run("rejects_root_overrides", func(t *testing.T) {
		wsDir := t.TempDir()
		writeTestFiles(t, wsDir, map[string]string{
			"sheer.toml": `[package]
name = "acme-pkg"
version = "0.1.0"
edition = "2026"

[overrides]
other = { path = "../other" }
`,
			"src/lib.sheer": "module acme_pkg\npub fn ok() -> Int32 { return 1 }\n",
		})
		_, _, err := CheckDir(wsDir, LoadOptions{AsDependency: true})
		if ErrorCode(err) != CodeManifestDep {
			t.Fatalf("expected %s error, got %v", CodeManifestDep, err)
		}
	})

	t.Run("rejects_file_url_dep", func(t *testing.T) {
		wsDir := t.TempDir()
		writeTestFiles(t, wsDir, map[string]string{
			"sheer.toml": `[package]
name = "acme-pkg"
version = "0.1.0"
edition = "2026"

[dependencies]
other = { git = "file:///tmp/other", rev = "0123456789abcdef0123456789abcdef01234567" }
`,
			"src/lib.sheer": "module acme_pkg\npub fn ok() -> Int32 { return 1 }\n",
		})
		_, _, err := CheckDir(wsDir, LoadOptions{AsDependency: true})
		if ErrorCode(err) != CodePkgURL {
			t.Fatalf("expected %s error for file:/// dep under AsDependency, got %v", CodePkgURL, err)
		}
	})
}

func TestCheckTargetSingleFileInWorkspaceAndStandalone(t *testing.T) {
	t.Run("single_file_inside_workspace_resolves_deps_and_layers", func(t *testing.T) {
		repoRoot, err := filepath.Abs("../..")
		if err != nil {
			t.Fatalf("resolve repo root: %v", err)
		}
		targetFile := filepath.Join(repoRoot, "examples", "service", "15_http_order_service.sheer")
		prog, ws, err := CheckTarget(targetFile, LoadOptions{})
		if err != nil {
			t.Fatalf("CheckTarget(%s) failed: %v", targetFile, err)
		}
		if hasErrorDiags(prog.Diagnostics) {
			t.Fatalf("unexpected diagnostics: %v", prog.Diagnostics)
		}
		if ws.TargetModule != "examples.service.http_order_service" {
			t.Errorf("TargetModule = %q, want %q", ws.TargetModule, "examples.service.http_order_service")
		}
		if ws.TargetFile != "examples/service/15_http_order_service.sheer" {
			t.Errorf("TargetFile = %q", ws.TargetFile)
		}
	})

	t.Run("standalone_single_file_unlayered", func(t *testing.T) {
		tmp := t.TempDir()
		filePath := filepath.Join(tmp, "hello.sheer")
		if err := os.WriteFile(filePath, []byte("module standalone.hello\npub fn main() -> Int32 { return 0 }\n"), 0o644); err != nil {
			t.Fatalf("write standalone file: %v", err)
		}
		prog, ws, err := CheckTarget(filePath, LoadOptions{})
		if err != nil {
			t.Fatalf("CheckTarget standalone failed: %v", err)
		}
		if hasErrorDiags(prog.Diagnostics) {
			t.Fatalf("unexpected diagnostics: %v", prog.Diagnostics)
		}
		if ws.TargetModule != "standalone.hello" {
			t.Errorf("TargetModule = %q, want %q", ws.TargetModule, "standalone.hello")
		}
	})
}

func TestCheckGitRefAndSingleFileFromGitRef(t *testing.T) {
	repoDir := t.TempDir()
	initTestRepo(t, repoDir)

	writeTestFiles(t, repoDir, map[string]string{
		"sheer.toml": `[package]
name = "git-ws"
version = "0.1.0"
edition = "2026"

[dependencies]
helper = { path = "deps/helper" }
`,
		"src/main.sheer": `module git_ws.main
import helper.{answer}
pub fn run() -> Int32 { return answer() }
`,
		"deps/helper/sheer.toml": `[package]
name = "helper"
version = "0.1.0"
edition = "2026"
`,
		"deps/helper/src/lib.sheer": `module helper
pub fn answer() -> Int32 { return 42 }
`,
		"standalone.sheer": `module solo.one
pub fn ok() -> Int32 { return 7 }
`,
	})
	commitAll(t, repoDir, "initial")

	prog, ws, err := CheckGitRef(repoDir, "HEAD", LoadOptions{})
	if err != nil {
		t.Fatalf("CheckGitRef failed: %v", err)
	}
	if hasErrorDiags(prog.Diagnostics) {
		t.Fatalf("CheckGitRef diagnostics: %v", prog.Diagnostics)
	}
	if ws.GitRef != "HEAD" || ws.GitCommitOID == "" {
		t.Errorf("expected GitRef/GitCommitOID populated, got %+v", ws)
	}

	singleProg, singleWS, err := CheckSingleFileFromGitRef(repoDir, "HEAD", "standalone.sheer")
	if err != nil {
		t.Fatalf("CheckSingleFileFromGitRef failed: %v", err)
	}
	if hasErrorDiags(singleProg.Diagnostics) {
		t.Fatalf("CheckSingleFileFromGitRef diagnostics: %v", singleProg.Diagnostics)
	}
	if singleWS.TargetModule != "solo.one" {
		t.Errorf("TargetModule = %q, want %q", singleWS.TargetModule, "solo.one")
	}

	// Reject symlink (mode 120000) inside git tree via update-index --cacheinfo (works cross-OS without symlink privileges).
	symOID := runTestGitWithStdin(t, repoDir, "standalone.sheer", "hash-object", "-w", "--stdin")
	runTestGit(t, repoDir, "update-index", "--add", "--cacheinfo", "120000", symOID, "link.sheer")
	runTestGit(t, repoDir, "commit", "-m", "add symlink")

	_, _, symErr := CheckSingleFileFromGitRef(repoDir, "HEAD", "link.sheer")
	if ErrorCode(symErr) != CodePkgUnsafeFile {
		t.Fatalf("expected %s for git symlink 120000, got %v", CodePkgUnsafeFile, symErr)
	}
}
