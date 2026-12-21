package verify

import (
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

func writePkgFiles(t *testing.T, manifest string, files map[string]string) string {
	t.Helper()
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "sheer.toml"), []byte(manifest), 0o600); err != nil {
		t.Fatalf("write sheer.toml: %v", err)
	}
	for rel, src := range files {
		full := filepath.Join(dir, filepath.FromSlash(rel))
		if err := os.MkdirAll(filepath.Dir(full), 0o755); err != nil {
			t.Fatalf("mkdir %s: %v", full, err)
		}
		if err := os.WriteFile(full, []byte(src), 0o600); err != nil {
			t.Fatalf("write %s: %v", full, err)
		}
	}
	return dir
}

func hasLayerFinding(rep *DiffReport, module, symbol, detailSubstr string) bool {
	for _, f := range rep.Findings {
		if f.Code != CodeDiffP0Layers || f.Severity != DiffP0 {
			continue
		}
		if module != "" && f.Module != module {
			continue
		}
		if symbol != "" && f.Symbol != symbol {
			continue
		}
		if detailSubstr != "" && !strings.Contains(f.Detail, detailSubstr) && !strings.Contains(f.Message, detailSubstr) {
			continue
		}
		return true
	}
	return false
}

// Wave 1 (P0-5, P1-12): Disabling [layers.<name>] (layered -> unlayered) MUST trigger SHR-DIFF-P0-LAYERS.
func TestWave1_DiffLayers_DisableLayeredMode(t *testing.T) {
	ctx := context.Background()
	cfg := requireZ3Config(t, 10*time.Second)

	src := `module app.dom

pub fn double(x: Int32) -> Int32
    requires x >= 0 && x <= 100
    ensures result == x + x
{
    return x + x
}
`
	baseManifest := `[package]
name = "layer-toggle"
version = "0.0.1"
edition = "2026"

[layers.core]
paths = ["src/core/**"]
`
	headManifest := `[package]
name = "layer-toggle"
version = "0.0.1"
edition = "2026"
`
	oldDir := writePkgFiles(t, baseManifest, map[string]string{"src/core/dom.sheer": src})
	newDir := writePkgFiles(t, headManifest, map[string]string{"src/core/dom.sheer": src})

	rep, err := RunDiffPaths(ctx, oldDir, newDir, DiffOptions{Solver: cfg, FailOnP0: true})
	if err != nil {
		t.Fatalf("RunDiffPaths failed: %v (diags=%v)", err, rep.Diagnostics)
	}
	if !hasLayerFinding(rep, "sheer.toml", "[layers]", "layered -> unlayered") {
		t.Fatalf("expected P0 %s for disabling layered mode; got:\n%s", CodeDiffP0Layers, FormatDiffReportText(rep))
	}
	if !hasLayerFinding(rep, "sheer.toml", "[layers.core]", "removed") {
		t.Fatalf("expected P0 %s for removed layer [layers.core]; got:\n%s", CodeDiffP0Layers, FormatDiffReportText(rep))
	}
	if !hasLayerFinding(rep, "app.dom", "app.dom", "core` -> `<unlayered>") {
		t.Fatalf("expected P0 %s for module layer core -> <unlayered>; got:\n%s", CodeDiffP0Layers, FormatDiffReportText(rep))
	}
}

// Wave 1 (P0-5, P1-12): Enabling [layers.<name>] (unlayered -> layered) MUST trigger SHR-DIFF-P0-LAYERS.
func TestWave1_DiffLayers_EnableLayeredMode(t *testing.T) {
	ctx := context.Background()
	cfg := requireZ3Config(t, 10*time.Second)

	src := `module app.dom

pub fn inc(x: Int32) -> Int32
    requires x >= 0 && x <= 100
    ensures result == x + 1
{
    return x + 1
}
`
	baseManifest := `[package]
name = "layer-toggle"
version = "0.0.1"
edition = "2026"
`
	headManifest := `[package]
name = "layer-toggle"
version = "0.0.1"
edition = "2026"

[layers.core]
paths = ["src/core/**"]
`
	oldDir := writePkgFiles(t, baseManifest, map[string]string{"src/core/dom.sheer": src})
	newDir := writePkgFiles(t, headManifest, map[string]string{"src/core/dom.sheer": src})

	rep, err := RunDiffPaths(ctx, oldDir, newDir, DiffOptions{Solver: cfg, FailOnP0: true})
	if err != nil {
		t.Fatalf("RunDiffPaths failed: %v (diags=%v)", err, rep.Diagnostics)
	}
	if !hasLayerFinding(rep, "sheer.toml", "[layers]", "unlayered -> layered") {
		t.Fatalf("expected P0 %s for enabling layered mode; got:\n%s", CodeDiffP0Layers, FormatDiffReportText(rep))
	}
	if !hasLayerFinding(rep, "sheer.toml", "[layers.core]", "added") {
		t.Fatalf("expected P0 %s for added layer [layers.core]; got:\n%s", CodeDiffP0Layers, FormatDiffReportText(rep))
	}
	if !hasLayerFinding(rep, "app.dom", "app.dom", "<unlayered>` -> `core") {
		t.Fatalf("expected P0 %s for module layer <unlayered> -> core; got:\n%s", CodeDiffP0Layers, FormatDiffReportText(rep))
	}
}

// Wave 1 (P1-12): Adding/removing layers and relaxing any layer rule field MUST trigger SHR-DIFF-P0-LAYERS,
// while reordering set-typed fields MUST NOT produce false positives.
func TestWave1_DiffLayers_FieldMutationsAndSetInvariance(t *testing.T) {
	ctx := context.Background()
	cfg := requireZ3Config(t, 10*time.Second)

	domSrc := `module app.dom

pub fn id(x: Int32) -> Int32 {
    return x
}
`
	appSrc := `module app.svc

pub fn ping() -> Int32 {
    return 1
}
`
	files := map[string]string{
		"src/core/dom.sheer": domSrc,
		"src/app/svc.sheer":  appSrc,
	}

	baseManifest := `[package]
name = "layer-fields"
version = "0.0.1"
edition = "2026"

[layers.core]
paths = ["src/core/**"]
allow_std = ["std.text.*", "std.encoding.*"]
allow_effects = []

[layers.app]
paths = ["src/app/**"]
depends_on = []
allow_std = ["std.text.*"]
allow_deps = []
allow_effects = ["self.*"]
allow_effect_decls = false
allow_actors = false
allow_main = false
public_boundary = true
`

	cases := []struct {
		name         string
		headManifest string
		wantSymbol   string
		wantDetail   string
	}{
		{
			name: "add_layer",
			headManifest: baseManifest + `
[layers.extra]
paths = ["src/extra/**"]
`,
			wantSymbol: "[layers.extra]",
			wantDetail: "added",
		},
		{
			name: "remove_layer",
			headManifest: `[package]
name = "layer-fields"
version = "0.0.1"
edition = "2026"

[layers.core]
paths = ["src/core/**", "src/app/**"]
allow_std = ["std.text.*", "std.encoding.*"]
allow_effects = []
`,
			wantSymbol: "[layers.app]",
			wantDetail: "removed",
		},
		{
			name:         "relax_depends_on",
			headManifest: strings.Replace(baseManifest, `depends_on = []`, `depends_on = ["core"]`, 1),
			wantSymbol:   "[layers.app]",
			wantDetail:   "depends_on:",
		},
		{
			name:         "relax_allow_std",
			headManifest: strings.Replace(baseManifest, `allow_std = ["std.text.*"]`, `allow_std = ["std.text.*", "std.time.clock.*"]`, 1),
			wantSymbol:   "[layers.app]",
			wantDetail:   "allow_std:",
		},
		{
			name:         "relax_allow_deps",
			headManifest: strings.Replace(baseManifest, `allow_deps = []`, `allow_deps = ["*"]`, 1),
			wantSymbol:   "[layers.app]",
			wantDetail:   "allow_deps:",
		},
		{
			name:         "relax_allow_effects",
			headManifest: strings.Replace(baseManifest, `allow_effects = ["self.*"]`, `allow_effects = ["self.*", "suspends"]`, 1),
			wantSymbol:   "[layers.app]",
			wantDetail:   "allow_effects:",
		},
		{
			name:         "relax_allow_effect_decls",
			headManifest: strings.Replace(baseManifest, `allow_effect_decls = false`, `allow_effect_decls = true`, 1),
			wantSymbol:   "[layers.app]",
			wantDetail:   "allow_effect_decls: false -> true",
		},
		{
			name:         "relax_allow_actors",
			headManifest: strings.Replace(baseManifest, `allow_actors = false`, `allow_actors = true`, 1),
			wantSymbol:   "[layers.app]",
			wantDetail:   "allow_actors: false -> true",
		},
		{
			name:         "relax_allow_main",
			headManifest: strings.Replace(baseManifest, `allow_main = false`, `allow_main = true`, 1),
			wantSymbol:   "[layers.app]",
			wantDetail:   "allow_main: false -> true",
		},
		{
			name:         "relax_public_boundary",
			headManifest: strings.Replace(baseManifest, `public_boundary = true`, `public_boundary = false`, 1),
			wantSymbol:   "[layers.app]",
			wantDetail:   "public_boundary: true -> false",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			oldDir := writePkgFiles(t, baseManifest, files)
			newDir := writePkgFiles(t, tc.headManifest, files)

			rep, err := RunDiffPaths(ctx, oldDir, newDir, DiffOptions{Solver: cfg, FailOnP0: true})
			if err != nil {
				t.Fatalf("RunDiffPaths failed: %v (diags=%v)", err, rep.Diagnostics)
			}
			if !hasLayerFinding(rep, "sheer.toml", tc.wantSymbol, tc.wantDetail) {
				t.Fatalf("expected P0 %s for %s (%s); got:\n%s",
					CodeDiffP0Layers, tc.wantSymbol, tc.wantDetail, FormatDiffReportText(rep))
			}
		})
	}

	t.Run("reordered_set_fields_no_false_positive", func(t *testing.T) {
		reordered := strings.Replace(
			baseManifest,
			`allow_std = ["std.text.*", "std.encoding.*"]`,
			`allow_std = ["std.encoding.*", "std.text.*"]`,
			1,
		)
		oldDir := writePkgFiles(t, baseManifest, files)
		newDir := writePkgFiles(t, reordered, files)

		rep, err := RunDiffPaths(ctx, oldDir, newDir, DiffOptions{Solver: cfg, FailOnP0: true})
		if err != nil {
			t.Fatalf("RunDiffPaths failed: %v (diags=%v)", err, rep.Diagnostics)
		}
		if got := findFindingsByCode(rep, CodeDiffP0Layers); len(got) != 0 {
			t.Fatalf("expected 0 %s findings when only set element order changed; got:\n%s",
				CodeDiffP0Layers, FormatDiffReportText(rep))
		}
	})
}

// Wave 1 (P1-12): Moving a module from one named layer to another MUST trigger SHR-DIFF-P0-LAYERS.
func TestWave1_DiffLayers_ModuleMovedBetweenLayers(t *testing.T) {
	ctx := context.Background()
	cfg := requireZ3Config(t, 10*time.Second)

	manifest := `[package]
name = "layer-move"
version = "0.0.1"
edition = "2026"

[layers.core]
paths = ["src/core/**"]

[layers.adapter]
paths = ["src/adapter/**"]
depends_on = ["core"]
allow_effects = ["*"]
`
	src := `module app.pricing

pub fn fee(x: Int32) -> Int32
    requires x >= 0 && x <= 100
    ensures result >= 0
{
    return x
}
`
	oldDir := writePkgFiles(t, manifest, map[string]string{"src/core/pricing.sheer": src})
	newDir := writePkgFiles(t, manifest, map[string]string{"src/adapter/pricing.sheer": src})

	rep, err := RunDiffPaths(ctx, oldDir, newDir, DiffOptions{Solver: cfg, FailOnP0: true})
	if err != nil {
		t.Fatalf("RunDiffPaths failed: %v (diags=%v)", err, rep.Diagnostics)
	}
	if !hasLayerFinding(rep, "app.pricing", "app.pricing", "core` -> `adapter") {
		t.Fatalf("expected P0 %s for module app.pricing moving core -> adapter; got:\n%s",
			CodeDiffP0Layers, FormatDiffReportText(rep))
	}
}

// Wave 1 (CRITICAL P0-5): Even with OnlyModules set (single-file diff), manifest-level
// [layers.<name>] changes in sheer.toml MUST NEVER be suppressed!
func TestWave1_P05_ManifestLayersNotSuppressedByOnlyModules(t *testing.T) {
	ctx := context.Background()
	cfg := requireZ3Config(t, 10*time.Second)

	domSrc := `module app.dom

pub fn ok(x: Int32) -> Int32
    requires x >= 0 && x <= 100
    ensures result == x
{
    return x
}
`
	svcSrc := `module app.svc

pub fn serve() -> Int32 {
    return 0
}
`
	baseManifest := `[package]
name = "p05-onlymods"
version = "0.0.1"
edition = "2026"

[layers.domain]
paths = ["src/domain/**"]
allow_effects = []

[layers.service]
paths = ["src/service/**"]
depends_on = ["domain"]
allow_effects = ["*"]
allow_main = true
public_boundary = true
`
	headManifest := `[package]
name = "p05-onlymods"
version = "0.0.1"
edition = "2026"

[layers.domain]
paths = ["src/domain/**"]
allow_effects = ["*"]

[layers.service]
paths = ["src/service/**"]
depends_on = ["domain"]
allow_effects = ["*"]
allow_main = true
public_boundary = false
`
	files := map[string]string{
		"src/domain/dom.sheer":  domSrc,
		"src/service/svc.sheer": svcSrc,
	}
	oldDir := writePkgFiles(t, baseManifest, files)
	newDir := writePkgFiles(t, headManifest, files)

	rep, err := RunDiffPaths(ctx, oldDir, newDir, DiffOptions{
		Solver:      cfg,
		FailOnP0:    true,
		OnlyModules: []string{"app.dom"},
	})
	if err != nil {
		t.Fatalf("RunDiffPaths failed: %v (diags=%v)", err, rep.Diagnostics)
	}
	if !hasLayerFinding(rep, "sheer.toml", "[layers.domain]", "allow_effects:") {
		t.Fatalf("P0-5 violation: expected P0 %s for [layers.domain] even with OnlyModules=[app.dom]; got:\n%s",
			CodeDiffP0Layers, FormatDiffReportText(rep))
	}
	if !hasLayerFinding(rep, "sheer.toml", "[layers.service]", "public_boundary: true -> false") {
		t.Fatalf("P0-5 violation: expected P0 %s for [layers.service] even with OnlyModules=[app.dom]; got:\n%s",
			CodeDiffP0Layers, FormatDiffReportText(rep))
	}
}

// Wave 1: Legacy flat `[layers]` in either base or head MUST fail closed with SHR-MANIFEST-LAYER.
func TestWave1_DiffLayers_LegacyFlatLayersFailsClosed(t *testing.T) {
	ctx := context.Background()
	cfg := requireZ3Config(t, 10*time.Second)

	src := `module app.dom

pub fn ok(x: Int32) -> Int32 {
    return x
}
`
	legacyManifest := `[package]
name = "legacy-flat"
version = "0.0.1"
edition = "2026"

[layers]
domain = ["src/domain/**"]
`
	modernManifest := `[package]
name = "legacy-flat"
version = "0.0.1"
edition = "2026"

[layers.domain]
paths = ["src/domain/**"]
`
	files := map[string]string{"src/domain/dom.sheer": src}

	t.Run("legacy_in_base", func(t *testing.T) {
		oldDir := writePkgFiles(t, legacyManifest, files)
		newDir := writePkgFiles(t, modernManifest, files)

		rep, err := RunDiffPaths(ctx, oldDir, newDir, DiffOptions{Solver: cfg, FailOnP0: true})
		if err == nil {
			t.Fatalf("expected fail-closed error on legacy flat [layers] in base, got nil")
		}
		foundDiag := false
		for _, d := range rep.Diagnostics {
			if d.Code == "SHR-MANIFEST-LAYER" {
				foundDiag = true
				break
			}
		}
		if !foundDiag {
			t.Fatalf("expected SHR-MANIFEST-LAYER diagnostic for legacy base manifest, got: %v (err=%v)", rep.Diagnostics, err)
		}
	})

	t.Run("legacy_in_head", func(t *testing.T) {
		oldDir := writePkgFiles(t, modernManifest, files)
		newDir := writePkgFiles(t, legacyManifest, files)

		rep, err := RunDiffPaths(ctx, oldDir, newDir, DiffOptions{Solver: cfg, FailOnP0: true})
		if err == nil {
			t.Fatalf("expected fail-closed error on legacy flat [layers] in head, got nil")
		}
		foundDiag := false
		for _, d := range rep.Diagnostics {
			if d.Code == "SHR-MANIFEST-LAYER" {
				foundDiag = true
				break
			}
		}
		if !foundDiag {
			t.Fatalf("expected SHR-MANIFEST-LAYER diagnostic for legacy head manifest, got: %v (err=%v)", rep.Diagnostics, err)
		}
	})
}

// Wave 1 (Opus M7): Standalone single-file loader (LoadProgramFromPath & LoadSingleFileFromGitRef)
// stages an unlayered manifest (`Layered == false`, `mod.Layer == ""`, `mod.PublicBoundary == false`).
func TestWave1_M7_StandaloneSingleFileIsUnlayered(t *testing.T) {
	// Under unlayered mode (`public_boundary = false`), accepting `@sensitive` as a
	// `pub fn` input parameter is allowed (unlike `public_boundary = true` service layers),
	// while outward leakage remains forbidden.
	src := `module standalone.secret

@sensitive
pub struct Token {
    pub raw: String,
}

pub fn isNonEmpty(tok: Token) -> Bool {
    return tok.raw != ""
}
`
	dir := t.TempDir()
	filePath := filepath.Join(dir, "secret.sheer")
	if err := os.WriteFile(filePath, []byte(src), 0o600); err != nil {
		t.Fatalf("write secret.sheer: %v", err)
	}

	pkg, err := LoadProgramFromPath(filePath)
	if err != nil {
		t.Fatalf("LoadProgramFromPath(single file) failed: %v", err)
	}
	defer pkg.Close()

	if pkg.Program.Manifest == nil || pkg.Program.Manifest.Layered {
		t.Fatalf("expected standalone single-file manifest to be unlayered, got Manifest=%+v", pkg.Program.Manifest)
	}
	if len(pkg.Program.Diagnostics) != 0 {
		t.Fatalf("expected 0 diagnostics in unlayered single-file mode (public_boundary=false), got: %v", pkg.Program.Diagnostics)
	}
	mod := pkg.Program.CanonicalModule("standalone.secret")
	if mod == nil {
		t.Fatalf("expected module standalone.secret")
	}
	if mod.Layer != "" || mod.PublicBoundary {
		t.Fatalf("expected Layer==\"\" and PublicBoundary==false, got Layer=%q PublicBoundary=%v", mod.Layer, mod.PublicBoundary)
	}

	gitBin, err := exec.LookPath("git")
	if err != nil {
		t.Skip("git binary not in PATH; skipping LoadSingleFileFromGitRef check")
	}
	repoDir := t.TempDir()
	runTestGit(t, gitBin, repoDir, nil, "init")
	gitFile := filepath.Join(repoDir, "secret.sheer")
	if err := os.WriteFile(gitFile, []byte(src), 0o600); err != nil {
		t.Fatalf("write git secret.sheer: %v", err)
	}
	runTestGit(t, gitBin, repoDir, nil, "add", "secret.sheer")
	runTestGit(t, gitBin, repoDir, nil, "commit", "-m", "standalone")

	gitPkg, err := LoadSingleFileFromGitRef(repoDir, "HEAD", "secret.sheer")
	if err != nil {
		t.Fatalf("LoadSingleFileFromGitRef failed: %v", err)
	}
	defer gitPkg.Close()

	if gitPkg.Program.Manifest == nil || gitPkg.Program.Manifest.Layered {
		t.Fatalf("expected LoadSingleFileFromGitRef manifest to be unlayered, got %+v", gitPkg.Program.Manifest)
	}
	if len(gitPkg.Program.Diagnostics) != 0 {
		t.Fatalf("expected 0 diagnostics from LoadSingleFileFromGitRef, got: %v", gitPkg.Program.Diagnostics)
	}
}
