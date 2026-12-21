package sir

import (
	"io/fs"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

func TestLayerOrderingAndString(t *testing.T) {
	if !(LayerUnknown < LayerDomain && LayerDomain < LayerWorkflow && LayerWorkflow < LayerService) {
		t.Fatalf("expected strict ordering unknown < domain < workflow < service")
	}
	cases := []struct {
		layer Layer
		want  string
	}{
		{LayerUnknown, "unknown"},
		{LayerDomain, "domain"},
		{LayerWorkflow, "workflow"},
		{LayerService, "service"},
	}
	for _, tc := range cases {
		if got := tc.layer.String(); got != tc.want {
			t.Errorf("Layer(%d).String() = %q, want %q", tc.layer, got, tc.want)
		}
	}
}

func TestLoadRepoManifestAndClassifyAllExamples(t *testing.T) {
	repoRoot := filepath.Join("..", "..")
	m, diags := LoadManifest(repoRoot)
	if len(diags) > 0 {
		t.Fatalf("LoadManifest(%q) returned diagnostics: %v", repoRoot, diags)
	}
	if m.PackageName != "sheer-examples" {
		t.Errorf("PackageName = %q, want %q", m.PackageName, "sheer-examples")
	}
	if m.Version != "0.0.1" {
		t.Errorf("Version = %q, want %q", m.Version, "0.0.1")
	}
	if m.Edition != "2026" {
		t.Errorf("Edition = %q, want %q", m.Edition, "2026")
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

	counts := map[Layer]int{}
	for _, rel := range found {
		var want Layer
		switch {
		case strings.HasPrefix(rel, "examples/domain/"):
			want = LayerDomain
		case strings.HasPrefix(rel, "examples/workflow/"):
			want = LayerWorkflow
		case strings.HasPrefix(rel, "examples/service/"):
			want = LayerService
		default:
			t.Fatalf("unexpected example path %q", rel)
		}

		got, cdiags := m.ClassifyFile(rel)
		if len(cdiags) > 0 {
			t.Errorf("ClassifyFile(%q) returned diagnostics: %v", rel, cdiags)
			continue
		}
		if got != want {
			t.Errorf("ClassifyFile(%q) = %s, want %s", rel, got, want)
		}
		counts[got]++

		// Also verify Windows-style backslash paths classify identically.
		winRel := strings.ReplaceAll(rel, "/", `\`)
		gotWin, wdiags := m.ClassifyFile(winRel)
		if len(wdiags) > 0 || gotWin != want {
			t.Errorf("ClassifyFile(%q) = (%s, %v), want (%s, nil)", winRel, gotWin, wdiags, want)
		}

		wantTest := strings.HasSuffix(rel, "_test.sheer")
		if IsTestFilePath(rel) != wantTest || IsTestFilePath(winRel) != wantTest {
			t.Errorf("IsTestFilePath(%q) mismatch, want %v", rel, wantTest)
		}
	}

	if counts[LayerDomain] != 6 || counts[LayerWorkflow] != 7 || counts[LayerService] != 2 {
		t.Errorf("unexpected example layer counts: domain=%d workflow=%d service=%d",
			counts[LayerDomain], counts[LayerWorkflow], counts[LayerService])
	}
}

func TestParseManifestDefaultsAndMultiline(t *testing.T) {
	tomlSrc := `
# Package metadata comment
[package]
name = "acme-order-api" # inline comment
version = "0.1.0"
edition = "2026"

[layers]
domain = [
    "core/domain/**", # nested comment
    "shared/value/*.sheer",
]
# workflow and service omitted -> should use defaults
`
	m, diags := ParseManifest("sheer.toml", tomlSrc)
	if len(diags) > 0 {
		t.Fatalf("unexpected diagnostics: %v", diags)
	}
	if m.PackageName != "acme-order-api" || m.Version != "0.1.0" || m.Edition != "2026" {
		t.Fatalf("unexpected package metadata: %+v", m)
	}
	wantDomain := []string{"core/domain/**", "shared/value/*.sheer"}
	if !slices.Equal(m.Layers.Domain, wantDomain) {
		t.Errorf("Domain = %v, want %v", m.Layers.Domain, wantDomain)
	}
	def := DefaultLayerConfig()
	if !slices.Equal(m.Layers.Workflow, def.Workflow) {
		t.Errorf("Workflow = %v, want default %v", m.Layers.Workflow, def.Workflow)
	}
	if !slices.Equal(m.Layers.Service, def.Service) {
		t.Errorf("Service = %v, want default %v", m.Layers.Service, def.Service)
	}
}

func TestParseManifestNoLayersSectionUsesAllDefaults(t *testing.T) {
	m, diags := ParseManifest("sheer.toml", `[package]
name = "minimal"
`)
	if len(diags) > 0 {
		t.Fatalf("unexpected diagnostics: %v", diags)
	}
	def := DefaultLayerConfig()
	if !slices.Equal(m.Layers.Domain, def.Domain) ||
		!slices.Equal(m.Layers.Workflow, def.Workflow) ||
		!slices.Equal(m.Layers.Service, def.Service) {
		t.Fatalf("expected default layers %+v, got %+v", def, m.Layers)
	}
}

func TestMatchGlobEdgeCases(t *testing.T) {
	cases := []struct {
		pattern string
		path    string
		want    bool
	}{
		// Basic **
		{"src/domain/**", "src/domain/order.sheer", true},
		{"src/domain/**", "src/domain/a/b/c/order.sheer", true},
		{"src/domain/**", "src/workflow/order.sheer", false},
		// ** matching zero segments in the middle
		{"src/**/order.sheer", "src/order.sheer", true},
		{"src/**/order.sheer", "src/a/order.sheer", true},
		{"src/**/order.sheer", "src/a/b/order.sheer", true},
		{"src/**/order.sheer", "src/a/b/other.sheer", false},
		// Leading **
		{"**/*_test.sheer", "unit_test.sheer", true},
		{"**/*_test.sheer", "a/b/unit_test.sheer", true},
		{"**/*_test.sheer", "a/b/unit.sheer", false},
		// Single-segment * does not cross /
		{"src/domain/*.sheer", "src/domain/a.sheer", true},
		{"src/domain/*.sheer", "src/domain/sub/a.sheer", false},
		// Single-char ?
		{"src/v?/app.sheer", "src/v1/app.sheer", true},
		{"src/v?/app.sheer", "src/v12/app.sheer", false},
		{"src/v?/app.sheer", "src/v/app.sheer", false},
		// Backslash & ./ normalization
		{`.\src\domain\**`, `./src/domain/sub/file.sheer`, true},
		{`src/domain/**`, `.\src\domain\file.sheer`, true},
		{`././src/domain/*.sheer`, `src\domain\file.sheer`, true},
		// Exact match
		{"main.sheer", "main.sheer", true},
		{"main.sheer", "other.sheer", false},
	}

	for _, tc := range cases {
		if got := MatchGlob(tc.pattern, tc.path); got != tc.want {
			t.Errorf("MatchGlob(%q, %q) = %v, want %v", tc.pattern, tc.path, got, tc.want)
		}
	}
}

func TestClassifyFileZeroAndMultipleMatches(t *testing.T) {
	m := &Manifest{
		Path: "sheer.toml",
		Layers: LayerConfig{
			Domain:   []string{"src/domain/**", "src/shared/**"},
			Workflow: []string{"src/workflow/**", "src/shared/**"},
			Service:  []string{"src/service/**"},
		},
	}

	// 0 matches
	layer, diags := m.ClassifyFile("other/unclassified.sheer")
	if layer != LayerUnknown {
		t.Errorf("expected LayerUnknown for 0 matches, got %s", layer)
	}
	if len(diags) != 1 || diags[0].Code != "SHR-MANIFEST-LAYER" {
		t.Fatalf("expected 1 SHR-MANIFEST-LAYER diagnostic, got %v", diags)
	}
	if !strings.Contains(diags[0].Message, "does not match any [layers] pattern") {
		t.Errorf("unexpected message: %q", diags[0].Message)
	}

	// Multiple matches
	layer, diags = m.ClassifyFile("src/shared/ambiguous.sheer")
	if layer != LayerUnknown {
		t.Errorf("expected LayerUnknown for multi-match, got %s", layer)
	}
	if len(diags) != 1 || diags[0].Code != "SHR-MANIFEST-LAYER" {
		t.Fatalf("expected 1 SHR-MANIFEST-LAYER diagnostic, got %v", diags)
	}
	if !strings.Contains(diags[0].Message, "matches multiple [layers] patterns") {
		t.Errorf("unexpected message: %q", diags[0].Message)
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
		{"unterminated string", "[package]\nname = \"unterminated\n"},
		{"unterminated array", "[layers]\ndomain = [\"src/domain/**\"\n"},
		{"non-string array element", "[layers]\ndomain = [123]\n"},
		{"missing comma in array", "[layers]\ndomain = [\"a\" \"b\"]\n"},
		{"wrong type for package name", "[package]\nname = [\"a\"]\n"},
		{"wrong type for layers domain", "[layers]\ndomain = \"src/domain/**\"\n"},
		{"unsupported value", "[package]\nversion = 123\n"},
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
					t.Errorf("got code %q, want SHR-MANIFEST-SYNTAX", d.Code)
				}
			}
		})
	}
}

func TestParseManifestUnknownLayersKey(t *testing.T) {
	src := `
[package]
name = "acme"

[layers]
domian = ["src/domain/**"]
workflow = ["src/workflow/**"]
service = ["src/service/**"]
`
	m, diags := ParseManifest("sheer.toml", src)
	if m != nil {
		t.Fatalf("expected nil manifest for unknown [layers] key, got %+v", m)
	}
	if len(diags) != 1 || diags[0].Code != "SHR-MANIFEST-LAYER" {
		t.Fatalf("expected 1 SHR-MANIFEST-LAYER diagnostic, got %v", diags)
	}
	if !strings.Contains(diags[0].Message, `unknown key "domian"`) {
		t.Errorf("unexpected diagnostic message: %q", diags[0].Message)
	}
}
