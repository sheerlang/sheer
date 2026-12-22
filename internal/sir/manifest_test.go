package sir

import (
	"io/fs"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

func TestLoadRepoManifestAndClassifyAllExamples(t *testing.T) {
	repoRoot := filepath.Join("..", "..")
	m, diags := LoadManifest(repoRoot)
	if len(diags) > 0 {
		t.Fatalf("LoadManifest(%q) returned diagnostics: %v", repoRoot, diags)
	}
	if m.PackageName != "sheer-examples" {
		t.Errorf("PackageName = %q, want %q", m.PackageName, "sheer-examples")
	}
	if m.CanonicalName != "sheer_examples" {
		t.Errorf("CanonicalName = %q, want %q", m.CanonicalName, "sheer_examples")
	}
	if m.Version != "0.0.3" {
		t.Errorf("Version = %q, want %q", m.Version, "0.0.3")
	}
	if m.Edition != "2026" {
		t.Errorf("Edition = %q, want %q", m.Edition, "2026")
	}
	if !m.Layered {
		t.Fatalf("expected repo manifest to be layered")
	}
	// Verify canonical topological dependency-first order: domain -> workflow -> service.
	gotOrder := make([]string, len(m.Layers))
	for i, l := range m.Layers {
		gotOrder[i] = l.Name
	}
	wantOrder := []string{"domain", "workflow", "service"}
	if !slices.Equal(gotOrder, wantOrder) {
		t.Fatalf("Layers order = %v, want %v", gotOrder, wantOrder)
	}

	examplesRoot := filepath.Join(repoRoot, "examples")
	var found []string
	err := filepath.WalkDir(examplesRoot, func(path string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if !d.IsDir() && strings.HasSuffix(d.Name(), ".sheer") {
			rel, relErr := filepath.Rel(repoRoot, path)
			if relErr != nil {
				return relErr
			}
			found = append(found, filepath.ToSlash(rel))
		}
		return nil
	})
	if err != nil {
		t.Fatalf("walk examples: %v", err)
	}
	slices.Sort(found)
	if len(found) != 15 {
		t.Fatalf("expected 15 example .sheer files, found %d: %v", len(found), found)
	}

	counts := map[string]int{}
	for _, rel := range found {
		var want string
		switch {
		case strings.HasPrefix(rel, "examples/domain/"):
			want = "domain"
		case strings.HasPrefix(rel, "examples/workflow/"):
			want = "workflow"
		case strings.HasPrefix(rel, "examples/service/"):
			want = "service"
		default:
			t.Fatalf("unexpected example path %q", rel)
		}

		got, cdiags := m.ClassifyFile(rel)
		if len(cdiags) > 0 {
			t.Errorf("ClassifyFile(%q) returned diagnostics: %v", rel, cdiags)
			continue
		}
		if got != want {
			t.Errorf("ClassifyFile(%q) = %q, want %q", rel, got, want)
		}
		counts[got]++

		// Also verify Windows-style backslash paths classify identically.
		winRel := strings.ReplaceAll(rel, "/", `\`)
		gotWin, wdiags := m.ClassifyFile(winRel)
		if len(wdiags) > 0 || gotWin != want {
			t.Errorf("ClassifyFile(%q) = (%q, %v), want (%q, nil)", winRel, gotWin, wdiags, want)
		}

		wantTest := strings.HasSuffix(rel, "_test.sheer")
		if IsTestFilePath(rel) != wantTest || IsTestFilePath(winRel) != wantTest {
			t.Errorf("IsTestFilePath(%q) mismatch, want %v", rel, wantTest)
		}
	}

	if counts["domain"] != 6 || counts["workflow"] != 7 || counts["service"] != 2 {
		t.Errorf("unexpected example layer counts: domain=%d workflow=%d service=%d",
			counts["domain"], counts["workflow"], counts["service"])
	}
}

func TestParseManifestGenericLayersAndMultiline(t *testing.T) {
	tomlSrc := `
# Package metadata comment
[package]
name = "acme-order-api" # inline comment
version = "0.1.0"
edition = "2026"

[layers.domain]
paths = [
    "core/domain/**", # nested comment
    "shared/value/*.sheer",
]
allow_std = ["std.text.*", "std.collections.*"]
allow_effects = []
`
	m, diags := ParseManifest("sheer.toml", tomlSrc)
	if len(diags) > 0 {
		t.Fatalf("unexpected diagnostics: %v", diags)
	}
	if m.PackageName != "acme-order-api" || m.CanonicalName != "acme_order_api" || m.Version != "0.1.0" || m.Edition != "2026" {
		t.Fatalf("unexpected package metadata: %+v", m)
	}
	if !m.Layered || len(m.Layers) != 1 {
		t.Fatalf("expected 1 layer, got layered=%v len=%d", m.Layered, len(m.Layers))
	}
	dom := m.LayerByName["domain"]
	wantDomain := []string{"core/domain/**", "shared/value/*.sheer"}
	if dom == nil || !slices.Equal(dom.Paths, wantDomain) {
		t.Errorf("domain.Paths = %v, want %v", dom, wantDomain)
	}
	if dom.AllowEffectDecls || dom.AllowActors || dom.AllowMain || dom.PublicBoundary {
		t.Errorf("expected default false flags on pure domain layer, got %+v", dom)
	}
}

func TestParseManifestNoLayersSectionIsUnlayered(t *testing.T) {
	m, diags := ParseManifest("sheer.toml", `[package]
name = "minimal"
`)
	if len(diags) > 0 {
		t.Fatalf("unexpected diagnostics: %v", diags)
	}
	if m.Layered || len(m.Layers) != 0 {
		t.Fatalf("expected unlayered manifest, got layered=%v layers=%v", m.Layered, m.Layers)
	}
	layer, cdiags := m.ClassifyFile("anywhere/main.sheer")
	if layer != "" || len(cdiags) != 0 {
		t.Fatalf("unlayered ClassifyFile = (%q, %v), want (\"\", nil)", layer, cdiags)
	}
}

func TestMatchGlobEdgeCases(t *testing.T) {
	cases := []struct {
		pattern string
		path    string
		want    bool
	}{
		{"src/domain/**", "src/domain/order.sheer", true},
		{"src/domain/**", "src/domain/a/b/c/order.sheer", true},
		{"src/domain/**", "src/workflow/order.sheer", false},
		{"src/**/order.sheer", "src/order.sheer", true},
		{"src/**/order.sheer", "src/a/order.sheer", true},
		{"src/**/order.sheer", "src/a/b/order.sheer", true},
		{"src/**/order.sheer", "src/a/b/other.sheer", false},
		{"**/*_test.sheer", "unit_test.sheer", true},
		{"**/*_test.sheer", "a/b/unit_test.sheer", true},
		{"**/*_test.sheer", "a/b/unit.sheer", false},
		{"src/domain/*.sheer", "src/domain/a.sheer", true},
		{"src/domain/*.sheer", "src/domain/sub/a.sheer", false},
		{"src/v?/app.sheer", "src/v1/app.sheer", true},
		{"src/v?/app.sheer", "src/v12/app.sheer", false},
		{"src/v?/app.sheer", "src/v/app.sheer", false},
		{`.\src\domain\**`, `./src/domain/sub/file.sheer`, true},
		{`src/domain/**`, `.\src\domain\file.sheer`, true},
		{`././src/domain/*.sheer`, `src\domain\file.sheer`, true},
		{"main.sheer", "main.sheer", true},
		{"main.sheer", "other.sheer", false},
	}

	for _, tc := range cases {
		if got := MatchGlob(tc.pattern, tc.path); got != tc.want {
			t.Errorf("MatchGlob(%q, %q) = %v, want %v", tc.pattern, tc.path, got, tc.want)
		}
	}
}

func TestClassifyFileAndTestFileZeroAndMultipleMatches(t *testing.T) {
	m, diags := ParseManifest("sheer.toml", `[package]
name = "demo"

[layers.domain]
paths = ["src/domain/**", "src/shared/**"]

[layers.workflow]
paths = ["src/workflow/**", "src/shared/**"]
depends_on = ["domain"]

[layers.service]
paths = ["src/service/**"]
depends_on = ["domain", "workflow"]
`)
	if len(diags) > 0 {
		t.Fatalf("unexpected parse diagnostics: %v", diags)
	}

	// Production file: 0 matches -> SHR-MANIFEST-LAYER.
	layer, cdiags := m.ClassifyFile("other/unclassified.sheer")
	if layer != "" || len(cdiags) != 1 || cdiags[0].Code != "SHR-MANIFEST-LAYER" {
		t.Fatalf("expected (\"\", 1 SHR-MANIFEST-LAYER) for 0 matches, got (%q, %v)", layer, cdiags)
	}

	// Production file: multiple matches -> SHR-MANIFEST-LAYER.
	layer, cdiags = m.ClassifyFile("src/shared/ambiguous.sheer")
	if layer != "" || len(cdiags) != 1 || cdiags[0].Code != "SHR-MANIFEST-LAYER" {
		t.Fatalf("expected (\"\", 1 SHR-MANIFEST-LAYER) for multi-match, got (%q, %v)", layer, cdiags)
	}

	// Test file: 0 matches -> ("", nil) allowed!
	tlayer, tdiags := m.ClassifyTestFile("tests/integration_test.sheer")
	if tlayer != "" || len(tdiags) != 0 {
		t.Fatalf("expected (\"\", nil) for unclassified test file, got (%q, %v)", tlayer, tdiags)
	}

	// Test file: 1 match -> ("workflow", nil).
	tlayer, tdiags = m.ClassifyTestFile("src/workflow/flow_test.sheer")
	if tlayer != "workflow" || len(tdiags) != 0 {
		t.Fatalf("expected (\"workflow\", nil) for single-match test file, got (%q, %v)", tlayer, tdiags)
	}

	// Test file: >1 matches -> SHR-MANIFEST-LAYER.
	tlayer, tdiags = m.ClassifyTestFile("src/shared/ambiguous_test.sheer")
	if tlayer != "" || len(tdiags) != 1 || tdiags[0].Code != "SHR-MANIFEST-LAYER" {
		t.Fatalf("expected (\"\", 1 SHR-MANIFEST-LAYER) for multi-match test file, got (%q, %v)", tlayer, tdiags)
	}
}

func TestParseManifestMalformedTOML(t *testing.T) {
	cases := []struct {
		name string
		src  string
	}{
		{"unterminated section", "[package\nname = \"a\"\n"},
		{"empty section", "[]\n"},
		{"missing equals", "[package]\nname \"a\"\n"},
		{"duplicate key", "[package]\nname = \"a\"\nname = \"b\"\n"},
		{"duplicate table", "[package]\nname = \"a\"\n[package]\nversion = \"1\"\n"},
		{"unterminated string", "[package]\nname = \"unterminated\n"},
		{"unterminated array", "[package]\nname = \"a\"\n[layers.domain]\npaths = [\"src/domain/**\"\n"},
		{"non-string array element", "[package]\nname = \"a\"\n[layers.domain]\npaths = [123]\n"},
		{"missing comma in array", "[package]\nname = \"a\"\n[layers.domain]\npaths = [\"a\" \"b\"]\n"},
		{"wrong type for package name", "[package]\nname = [\"a\"]\n"},
		{"wrong type for layer paths", "[package]\nname = \"a\"\n[layers.domain]\npaths = \"src/domain/**\"\n"},
		{"unsupported value", "[package]\nname = \"a\"\nversion = 123\n"},
		{"invalid go escape \\x41", "[package]\nname = \"\\x61\"\n"},
		{"invalid surrogate \\uD800", "[package]\nname = \"\\uD800\"\n"},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			m, diags := ParseManifest("sheer.toml", tc.src)
			if m != nil {
				t.Errorf("expected nil manifest on malformed input, got %+v", m)
			}
			if len(diags) == 0 {
				t.Fatalf("expected SHR-MANIFEST-SYNTAX diagnostic, got none")
			}
			for _, d := range diags {
				if d.Code != "SHR-MANIFEST-SYNTAX" {
					t.Errorf("got code %q, want SHR-MANIFEST-SYNTAX: %s", d.Code, d.Message)
				}
			}
		})
	}
}

func TestParseManifestLegacyFlatLayersRejectedWithMigrationDiag(t *testing.T) {
	src := `
[package]
name = "acme"

[layers]
domain = ["src/domain/**"]
workflow = ["src/workflow/**"]
service = ["src/service/**"]
`
	m, diags := ParseManifest("sheer.toml", src)
	if m != nil {
		t.Fatalf("expected nil manifest for legacy [layers], got %+v", m)
	}
	if !hasDiagCode(diags, "SHR-MANIFEST-LAYER") {
		t.Fatalf("expected SHR-MANIFEST-LAYER migration diagnostic, got %v", diags)
	}
}
