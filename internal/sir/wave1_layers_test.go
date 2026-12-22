package sir

import (
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

// -----------------------------------------------------------------------------
// P0-6: Strict TOML v1.0 Subset & Closed Table/Key Whitelist
// -----------------------------------------------------------------------------

func TestWave1_P06_StrictTOMLAndClosedWhitelist(t *testing.T) {
	syntaxReject := []struct {
		name string
		raw  []byte
	}{
		{"unknown_table_layer", []byte("[package]\nname = \"a\"\n[layer]\n")},
		{"unknown_table_layer_domain", []byte("[package]\nname = \"a\"\n[layer.domain]\npaths = [\"src/**\"]\n")},
		{"unknown_table_dependency", []byte("[package]\nname = \"a\"\n[dependency]\n")},
		{"unknown_table_dev_dependencies", []byte("[package]\nname = \"a\"\n[dev-dependencies]\n")},
		{"unknown_table_nested_layers", []byte("[package]\nname = \"a\"\n[layers.a.b]\npaths = [\"src/**\"]\n")},
		{"unknown_table_package_sub", []byte("[package]\nname = \"a\"\n[package.sub]\n")},
		{"top_level_key_outside_table", []byte("name = \"a\"\n[package]\nname = \"a\"\n")},
		{"unknown_key_in_package", []byte("[package]\nname = \"a\"\nauthor = \"bob\"\n")},
		{"unknown_key_in_dep", []byte("[package]\nname = \"a\"\n[dependencies]\nfoo = { path = \"p\", extra = \"x\" }\n")},
		{"package_key_forbidden_in_overrides", []byte("[package]\nname = \"a\"\n[overrides]\nfoo = { path = \"p\", package = \"bar\" }\n")},
		{"unknown_key_in_layer", []byte("[package]\nname = \"a\"\n[layers.core]\npaths = [\"src/**\"]\nunknown_flag = true\n")},
		{"utf8_bom_rejected", append([]byte{0xEF, 0xBB, 0xBF}, []byte("[package]\nname = \"a\"\n")...)},
		{"invalid_utf8_rejected", []byte("[package]\nname = \"a\xff\"\n")},
		{"nul_byte_rejected", []byte("[package]\nname = \"a\"\x00\n")},
		{"bare_cr_rejected", []byte("[package]\rname = \"a\"\n")},
		{"ascii_control_char_rejected", []byte("[package]\nname = \"a\"\x07\n")},
		{"dotted_key_rejected", []byte("[package]\na.b = \"x\"\n")},
		{"quoted_key_rejected", []byte("[package]\n\"name\" = \"a\"\n")},
		{"inline_table_newline_rejected", []byte("[package]\nname = \"a\"\n[dependencies]\nfoo = {\npath = \"p\"\n}\n")},
		{"inline_table_trailing_comma_rejected", []byte("[package]\nname = \"a\"\n[dependencies]\nfoo = { path = \"p\", }\n")},
		{"dep_inline_and_subtable_collision", []byte("[package]\nname = \"a\"\n[dependencies]\nfoo = { path = \"p\" }\n[dependencies.foo]\npath = \"q\"\n")},
		{"override_inline_and_subtable_collision", []byte("[package]\nname = \"a\"\n[overrides]\nfoo = { path = \"p\" }\n[overrides.foo]\npath = \"q\"\n")},
		{"array_of_tables_rejected", []byte("[package]\nname = \"a\"\n[[layers]]\n")},
		{"invalid_escape_hex", []byte("[package]\nname = \"\\x61\"\n")},
		{"invalid_escape_octal", []byte("[package]\nname = \"\\0\"\n")},
	}

	for _, tc := range syntaxReject {
		t.Run(tc.name, func(t *testing.T) {
			m, diags := ParseManifestBytes("sheer.toml", tc.raw)
			if m != nil {
				t.Fatalf("expected nil manifest, got %+v", m)
			}
			if !hasDiagCode(diags, "SHR-MANIFEST-SYNTAX") {
				t.Fatalf("expected SHR-MANIFEST-SYNTAX, got:\n%s", diagSummary(diags))
			}
		})
	}

	// Valid CRLF line endings + valid TOML v1.0 unicode escape should succeed.
	t.Run("valid_crlf_and_toml_escapes", func(t *testing.T) {
		raw := []byte("[package]\r\nname = \"ac\\u006de-app\"\r\nversion = \"0.1.0\"\r\nedition = \"2026\"\r\n")
		m, diags := ParseManifestBytes("sheer.toml", raw)
		if len(diags) > 0 || m == nil {
			t.Fatalf("expected valid manifest, got m=%v diags=\n%s", m, diagSummary(diags))
		}
		if m.PackageName != "acme-app" || m.CanonicalName != "acme_app" {
			t.Fatalf("unexpected names: pkg=%q canonical=%q", m.PackageName, m.CanonicalName)
		}
	})

	// P1-12: Legacy flat [layers] (empty or populated) emits SHR-MANIFEST-LAYER.
	for _, tc := range []struct {
		name string
		src  string
	}{
		{"empty_legacy_layers", "[package]\nname = \"a\"\n[layers]\n"},
		{"populated_legacy_layers", "[package]\nname = \"a\"\n[layers]\ndomain = [\"src/**\"]\n"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			m, diags := ParseManifest("sheer.toml", tc.src)
			if m != nil || !hasDiagCode(diags, "SHR-MANIFEST-LAYER") {
				t.Fatalf("expected nil manifest + SHR-MANIFEST-LAYER, got m=%v diags=\n%s", m, diagSummary(diags))
			}
		})
	}
}

func TestWave1_ManifestDepsOverridesAndNamespaces(t *testing.T) {
	t.Run("valid_deps_and_overrides", func(t *testing.T) {
		src := `[package]
name = "acme-order-api"
version = "0.1.0"
edition = "2026"

[dependencies]
ext = { path = "packages/ext" }
money = { git = "https://github.com/acme/sheer-money", tag = "v0.2.0", package = "acme-money" }

[dependencies.pg]
git = "https://github.com/acme/drivers"
rev = "0123456789abcdef0123456789abcdef01234567"
subdir = "postgres"
package = "acme-pg"

[overrides]
acme_json = { git = "https://github.com/acme/json", tag = "v1.0.1" }
`
		m, diags := ParseManifest("sheer.toml", src)
		if len(diags) > 0 || m == nil {
			t.Fatalf("unexpected diagnostics:\n%s", diagSummary(diags))
		}
		if len(m.Deps) != 3 || m.Deps[0].Alias != "ext" || m.Deps[1].Alias != "money" || m.Deps[2].Alias != "pg" {
			t.Fatalf("expected sorted deps [ext, money, pg], got %+v", m.Deps)
		}
		if m.DepByAlias["ext"].ExpectedCanonicalName() != "ext" {
			t.Errorf("ext expected canonical = %q", m.DepByAlias["ext"].ExpectedCanonicalName())
		}
		if m.DepByAlias["money"].ExpectedCanonicalName() != "acme_money" {
			t.Errorf("money expected canonical = %q", m.DepByAlias["money"].ExpectedCanonicalName())
		}
		if m.DepByAlias["pg"].Subdir != "postgres" || m.DepByAlias["pg"].ExpectedCanonicalName() != "acme_pg" {
			t.Errorf("unexpected pg dep: %+v", m.DepByAlias["pg"])
		}
		if len(m.Overrides) != 1 || m.OverrideByName["acme_json"] == nil {
			t.Fatalf("unexpected overrides: %+v", m.Overrides)
		}
	})

	rejectCases := []struct {
		name string
		src  string
		code string
	}{
		{"branch_rejected", "[package]\nname = \"a\"\n[dependencies]\nd = { git = \"https://example.com/r\", branch = \"main\" }\n", "SHR-MANIFEST-DEP"},
		{"path_and_git_both", "[package]\nname = \"a\"\n[dependencies]\nd = { path = \"p\", git = \"https://example.com/r\", tag = \"v1\" }\n", "SHR-MANIFEST-DEP"},
		{"neither_path_nor_git", "[package]\nname = \"a\"\n[dependencies]\nd = {}\n", "SHR-MANIFEST-DEP"},
		{"git_both_tag_and_rev", "[package]\nname = \"a\"\n[dependencies]\nd = { git = \"https://example.com/r\", tag = \"v1\", rev = \"0123456789abcdef0123456789abcdef01234567\" }\n", "SHR-MANIFEST-DEP"},
		{"git_bad_rev_uppercase", "[package]\nname = \"a\"\n[dependencies]\nd = { git = \"https://example.com/r\", rev = \"0123456789ABCDEF0123456789abcdef01234567\" }\n", "SHR-MANIFEST-DEP"},
		{"subdir_on_path_dep", "[package]\nname = \"a\"\n[dependencies]\nd = { path = \"p\", subdir = \"sub\" }\n", "SHR-MANIFEST-DEP"},
		{"forbidden_pkg_std", "[package]\nname = \"std\"\n", "SHR-PKG-NAMESPACE"},
		{"forbidden_pkg_await", "[package]\nname = \"await\"\n", "SHR-PKG-NAMESPACE"},
		{"forbidden_pkg_hard_kw", "[package]\nname = \"match\"\n", "SHR-PKG-NAMESPACE"},
		{"forbidden_pkg_retired", "[package]\nname = \"unsafe\"\n", "SHR-PKG-NAMESPACE"},
		{"forbidden_dep_alias", "[package]\nname = \"app\"\n[dependencies]\nfn = { path = \"p\" }\n", "SHR-PKG-NAMESPACE"},
		{"invalid_pkg_edition", "[package]\nname = \"app\"\nedition = \"2025\"\n", "SHR-MANIFEST-PKG"},
		{"invalid_pkg_name_double_dash", "[package]\nname = \"bad--name\"\n", "SHR-MANIFEST-PKG"},
	}

	for _, tc := range rejectCases {
		t.Run(tc.name, func(t *testing.T) {
			m, diags := ParseManifest("sheer.toml", tc.src)
			if m != nil || !hasDiagCode(diags, tc.code) {
				t.Fatalf("expected nil + %s, got m=%v diags=\n%s", tc.code, m, diagSummary(diags))
			}
		})
	}
}

// -----------------------------------------------------------------------------
// Unlayered Mode (M7, P1-3)
// -----------------------------------------------------------------------------

func TestWave1_UnlayeredModeAndSensitiveBoundaries(t *testing.T) {
	m, diags := ParseManifest("sheer.toml", `[package]
name = "unlayered-cli"
version = "0.1.0"
edition = "2026"
`)
	if len(diags) > 0 || m == nil {
		t.Fatalf("unexpected manifest diags: %s", diagSummary(diags))
	}
	if m.Layered {
		t.Fatalf("expected Layered == false")
	}

	// Unlayered package allows effects, actors, std.os.*, and pub fn main() freely,
	// AND allows @sensitive constructors because public_boundary = false (M7).
	prog := CheckFiles(m, []*FileInput{
		{
			RelPath: "src/app.sheer",
			Source: `module cli.app
import std.os.io.{Stdio}

@sensitive
pub type ApiKey(String) where value.len() >= 8

pub fn ApiKey.make(raw: String) -> Result<ApiKey, String> {
    return ApiKey.from(raw)
}

pub effect Logger {
    fn log(msg: String)
}

pub actor Counter() {
    state n: Int32 = 0
    @exclusive
    pub fn inc(self) -> Int32 {
        self.n += 1
        return self.n
    }
}

struct StdLogger {}
impl Logger for StdLogger
    effects { Stdio }
{
    fn log(self, msg: String) effects { Stdio } {
        Stdio.println(msg)
    }
}

pub fn main() effects { Stdio, stateful } {
    let c = Counter()
    let _ = c.inc()
    with { Logger: StdLogger {} } {
        Logger.log("ok")
    }
}
`,
		},
	}, CheckOptions{})
	requireNoErrors(t, prog)
	if mod := prog.CanonicalModule("cli.app"); mod == nil || mod.PublicBoundary {
		t.Fatalf("expected cli.app PublicBoundary == false in unlayered mode, got %+v", mod)
	}

	// Unlayered mode STILL enforces @sensitive outward leaks (SHR-DOC-SENS-001).
	t.Run("unlayered_still_blocks_sensitive_leak", func(t *testing.T) {
		p := CheckFiles(m, []*FileInput{{
			RelPath: "src/leak.sheer",
			Source: `module cli.leak
@sensitive
pub type Secret(String) where value.len() >= 4
pub fn expose(s: Secret) -> String {
    return s.value()
}
`,
		}}, CheckOptions{})
		requireHasDiagCode(t, p, DiagCodeSensitiveLeak)
	})

	// Unlayered mode STILL enforces @sealed, SHR-TEST-CALL, SHR-LAYER-TEST-IMPORT, and no main() in *_test.sheer.
	t.Run("unlayered_still_blocks_test_main_and_prod_test_import", func(t *testing.T) {
		p := CheckFiles(m, []*FileInput{
			{
				RelPath: "src/helper_test.sheer",
				Source: `module cli.helper_test
pub fn main() {}
pub fn helper() -> Int32 { return 1 }
`,
			},
			{
				RelPath: "src/prod.sheer",
				Source: `module cli.prod
import cli.helper_test.{helper}
pub fn run() -> Int32 { return helper() }
`,
			},
		}, CheckOptions{})
		requireHasDiagCode(t, p, "SHR-LAYER-VIOLATION")
		requireHasDiagCode(t, p, "SHR-LAYER-TEST-IMPORT")
	})

	// PublicBoundary = true blocks BOTH accepting and returning @sensitive (no constructor exemption).
	t.Run("public_boundary_true_blocks_constructor_and_inward_sensitive", func(t *testing.T) {
		pubManifest, mDiags := ParseManifest("sheer.toml", `[package]
name = "api-edge"

[layers.edge]
paths = ["src/**"]
allow_main = true
public_boundary = true
`)
		if len(mDiags) > 0 {
			t.Fatalf("parse failed: %s", diagSummary(mDiags))
		}
		p := CheckFiles(pubManifest, []*FileInput{{
			RelPath: "src/edge.sheer",
			Source: `module api.edge
@sensitive
pub type Token(String) where value.len() >= 4
pub fn Token.make(raw: String) -> Result<Token, String> {
    return Token.from(raw)
}
pub fn check(t: Token) -> Bool {
    return true
}
`,
		}}, CheckOptions{})
		requireHasDiagCode(t, p, DiagCodeSensitiveLeak)
		// Both Token.make (outward constructor) and check (inward param) must fail.
		count := 0
		for _, d := range p.Diagnostics {
			if d.Code == DiagCodeSensitiveLeak {
				count++
			}
		}
		if count < 2 {
			t.Fatalf("expected >= 2 SHR-DOC-SENS-001 on public_boundary=true, got %d:\n%s", count, diagSummary(p.Diagnostics))
		}
	})
}

// -----------------------------------------------------------------------------
// Generic Free-Named Layers, DAG Validation, P1-2 & P1-3
// -----------------------------------------------------------------------------

func TestWave1_GenericFreeNamedLayersAndDAGValidation(t *testing.T) {
	t.Run("four_layer_mvc_kahn_order_and_rules", func(t *testing.T) {
		src := `[package]
name = "acme-desktop-editor"
version = "0.1.0"
edition = "2026"

[dependencies]
ui = { path = "packages/ui" }

[layers.controller]
paths = ["src/controller/**"]
depends_on = ["model", "state", "view"]
allow_std = ["*"]
allow_deps = ["*"]
allow_effects = ["*"]
allow_actors = true
allow_main = true
public_boundary = true

[layers.view]
paths = ["src/view/**"]
depends_on = ["model", "state"]
allow_std = ["std.text.*", "std.collections.*"]
allow_deps = ["ui"]
allow_effects = ["stateful", "ui.*"]
allow_actors = true

[layers.state]
paths = ["src/state/**"]
depends_on = ["model"]
allow_std = ["std.text.*", "std.collections.*"]
allow_effects = ["stateful"]
allow_actors = true

[layers.model]
paths = ["src/model/**"]
allow_std = ["std.text.*", "std.collections.*", "std.encoding.*"]
allow_effects = []
`
		m, diags := ParseManifest("sheer.toml", src)
		if len(diags) > 0 || m == nil {
			t.Fatalf("unexpected diagnostics:\n%s", diagSummary(diags))
		}
		gotOrder := make([]string, len(m.Layers))
		for i, l := range m.Layers {
			gotOrder[i] = l.Name
		}
		wantOrder := []string{"model", "state", "view", "controller"}
		if !slices.Equal(gotOrder, wantOrder) {
			t.Fatalf("Kahn topological order = %v, want %v", gotOrder, wantOrder)
		}
		if m.LayerByName["state"].AllowEffectDecls {
			t.Errorf("state layer should default allow_effect_decls = false")
		}
		if !m.LayerByName["controller"].AllowEffectDecls {
			t.Errorf("controller layer (allow_effects=['*']) should default allow_effect_decls = true")
		}
	})

	layerErrors := []struct {
		name string
		src  string
	}{
		{
			name: "dag_cycle",
			src: `[package]
name = "cyc"
[layers.a]
paths = ["a/**"]
depends_on = ["b"]
[layers.b]
paths = ["b/**"]
depends_on = ["a"]
`,
		},
		{
			name: "self_loop",
			src: `[package]
name = "selfcyc"
[layers.a]
paths = ["a/**"]
depends_on = ["a"]
`,
		},
		{
			name: "undefined_depends_on",
			src: `[package]
name = "undef"
[layers.a]
paths = ["a/**"]
depends_on = ["missing"]
`,
		},
		{
			name: "allow_effect_decls_true_without_named_effect",
			src: `[package]
name = "effdecl"
[layers.a]
paths = ["a/**"]
allow_effects = ["suspends", "stateful"]
allow_effect_decls = true
`,
		},
		{
			name: "allow_main_true_requires_explicit_public_boundary",
			src: `[package]
name = "mainpub"
[layers.a]
paths = ["a/**"]
allow_main = true
`,
		},
		{
			name: "undeclared_dep_in_allow_deps",
			src: `[package]
name = "baddep"
[layers.a]
paths = ["a/**"]
allow_deps = ["ghost"]
`,
		},
		{
			name: "undeclared_dep_in_allow_effects",
			src: `[package]
name = "badeffdep"
[layers.a]
paths = ["a/**"]
allow_effects = ["ghost.Db"]
`,
		},
		{
			name: "unknown_std_in_allow_std",
			src: `[package]
name = "badstd"
[layers.a]
paths = ["a/**"]
allow_std = ["std.bogus.*"]
`,
		},
		{
			name: "unknown_std_effect_in_allow_effects",
			src: `[package]
name = "badstdeff"
[layers.a]
paths = ["a/**"]
allow_effects = ["std.text.*"]
`,
		},
		{
			name: "empty_paths",
			src: `[package]
name = "emptypaths"
[layers.a]
paths = []
`,
		},
		{
			name: "path_with_dotdot",
			src: `[package]
name = "dotdot"
[layers.a]
paths = ["../escape/**"]
`,
		},
	}

	for _, tc := range layerErrors {
		t.Run(tc.name, func(t *testing.T) {
			m, diags := ParseManifest("sheer.toml", tc.src)
			if m != nil || !hasDiagCode(diags, "SHR-MANIFEST-LAYER") {
				t.Fatalf("expected nil + SHR-MANIFEST-LAYER, got m=%v diags=\n%s", m, diagSummary(diags))
			}
		})
	}
}

// -----------------------------------------------------------------------------
// P0-7: Use-Based Layer Bypass Closure & M4 WiringEdges
// -----------------------------------------------------------------------------

func TestWave1_P07_UseBasedLayerBypassesClosed(t *testing.T) {
	t.Run("opaque_passthrough_allowed_but_method_and_field_use_rejected", func(t *testing.T) {
		m, diags := ParseManifest("sheer.toml", `[package]
name = "layered-app"

[layers.store]
paths = ["src/store/**"]

[layers.app]
paths = ["src/app/**"]
depends_on = ["store"]

[layers.api]
paths = ["src/api/**"]
depends_on = ["app"]
`)
		if len(diags) > 0 {
			t.Fatalf("parse failed: %s", diagSummary(diags))
		}

		storeFile := &FileInput{
			RelPath: "src/store/handle.sheer",
			Source: `module demo.store
pub struct Handle {
    pub secretField: Int32,
}
pub fn purge(self: Handle) -> Int32 {
    return self.secretField
}
`,
		}
		appFile := &FileInput{
			RelPath: "src/app/service.sheer",
			Source: `module demo.app
import demo.store.{Handle}
pub fn getHandle() -> Handle {
    return Handle { secretField: 42 }
}
pub fn consume(h: Handle) -> Int32 {
    return h.purge()
}
`,
		}

		// 1. Opaque pass-through in `api` MUST be allowed!
		okProg := CheckFiles(m, []*FileInput{
			storeFile,
			appFile,
			{
				RelPath: "src/api/ok.sheer",
				Source: `module demo.api
import demo.app.{getHandle, consume}
pub fn passThrough() -> Int32 {
    let h = getHandle()
    return consume(h)
}
`,
			},
		}, CheckOptions{})
		requireNoErrors(t, okProg)

		// 2. Calling h.purge() in `api` MUST be rejected (SHR-LAYER-VIOLATION)!
		badMethodProg := CheckFiles(m, []*FileInput{
			storeFile,
			appFile,
			{
				RelPath: "src/api/bad_method.sheer",
				Source: `module demo.api
import demo.app.{getHandle}
pub fn bypassMethod() -> Int32 {
    let h = getHandle()
    return h.purge()
}
`,
			},
		}, CheckOptions{})
		requireHasDiagCode(t, badMethodProg, "SHR-LAYER-VIOLATION")

		// 3. Reading h.secretField in `api` MUST be rejected (SHR-LAYER-VIOLATION)!
		badFieldProg := CheckFiles(m, []*FileInput{
			storeFile,
			appFile,
			{
				RelPath: "src/api/bad_field.sheer",
				Source: `module demo.api
import demo.app.{getHandle}
pub fn bypassField() -> Int32 {
    let h = getHandle()
    return h.secretField
}
`,
			},
		}, CheckOptions{})
		requireHasDiagCode(t, badFieldProg, "SHR-LAYER-VIOLATION")
	})

	t.Run("pure_layer_fn_value_laundering_in_struct_lit_caught", func(t *testing.T) {
		m, diags := ParseManifest("sheer.toml", `[package]
name = "fn-launder"

[layers.adapters]
paths = ["src/adapters/**"]
allow_std = ["std.os.net"]
allow_effects = ["std.os.net.Net", "suspends"]

[layers.pure]
paths = ["src/pure/**"]
depends_on = ["adapters"]
allow_effects = []
`)
		if len(diags) > 0 {
			t.Fatalf("parse failed: %s", diagSummary(diags))
		}

		prog := CheckFiles(m, []*FileInput{
			{
				RelPath: "src/adapters/net.sheer",
				Source: `module app.adapters
import std.os.net.{Net}
pub fn fetch() -> Unit effects { Net, suspends } {
    let _ = Net.connect("127.0.0.1").await
}
`,
			},
			{
				RelPath: "src/pure/job.sheer",
				Source: `module app.pure
import app.adapters.{fetch}
pub struct Box<T> {
    pub run: T,
}
pub fn smuggle() {
    let _ = Box { run: fetch }
}
`,
			},
		}, CheckOptions{})
		requireHasDiagCode(t, prog, "SHR-LAYER-VIOLATION")
	})

	t.Run("uses_provenance_in_expr_effects_enforced_per_module_C1", func(t *testing.T) {
		m, diags := ParseManifest("sheer.toml", `[package]
name = "uses-check"

[layers.ports]
paths = ["src/ports/**"]
allow_effects = ["self.*"]

[layers.restricted]
paths = ["src/restricted/**"]
depends_on = ["ports"]
allow_effects = ["self.Allowed"]
`)
		if len(diags) > 0 {
			t.Fatalf("parse failed: %s", diagSummary(diags))
		}

		portsFile := &FileInput{
			RelPath: "src/ports/effs.sheer",
			Source: `module app.ports
pub effect Allowed {
    fn ok() -> Int32
}
pub effect Secret {
    fn leak() -> Int32
}
`,
		}

		// Using Allowed via Mode B handle -> allowed!
		okProg := CheckFiles(m, []*FileInput{
			portsFile,
			{
				RelPath: "src/restricted/ok.sheer",
				Source: `module app.restricted
import app.ports.{Allowed}
pub fn run(h: Allowed) -> Int32 effects { uses(h) } {
    return h.ok()
}
`,
			},
		}, CheckOptions{})
		requireNoErrors(t, okProg)

		// Using Secret via Mode B handle -> rejected via uses(h) + UsesTargets!
		badProg := CheckFiles(m, []*FileInput{
			portsFile,
			{
				RelPath: "src/restricted/bad.sheer",
				Source: `module app.restricted
import app.ports.{Secret}
pub fn run(h: Secret) -> Int32 effects { uses(h) } {
    return h.leak()
}
`,
			},
		}, CheckOptions{})
		requireHasDiagCode(t, badProg, "SHR-LAYER-VIOLATION")
	})

	t.Run("M4_with_binding_on_derived_and_modeB_handle_no_panic_and_enforced", func(t *testing.T) {
		m, diags := ParseManifest("sheer.toml", `[package]
name = "m4-check"

[layers.ports]
paths = ["src/ports/**"]
allow_effects = ["self.*", "suspends"]

[layers.restricted]
paths = ["src/restricted/**"]
depends_on = ["ports"]
allow_effects = ["suspends"]
`)
		if len(diags) > 0 {
			t.Fatalf("parse failed: %s", diagSummary(diags))
		}

		prog := CheckFiles(m, []*FileInput{
			{
				RelPath: "src/ports/db.sheer",
				Source: `module app.ports
pub effect Db {
    fn beginTx() -> Result<Db, String> effects { suspends }
    fn query() -> Int32
}
`,
			},
			{
				RelPath: "src/restricted/use.sheer",
				Source: `module app.restricted
import app.ports.{Db}
pub fn run(h: Db) -> Result<Int32, String> effects { uses(h), suspends } {
    let tx = h.beginTx().await?
    return with { Db: tx } {
        Ok(Db.query())
    }
}
`,
			},
		}, CheckOptions{})
		// Must NOT panic when WithBindingImpls[wb] is nil, and must emit SHR-LAYER-VIOLATION!
		requireHasDiagCode(t, prog, "SHR-LAYER-VIOLATION")
	})
}

// -----------------------------------------------------------------------------
// P1-1: Non-Transitive Pure std.* Implementation Details
// -----------------------------------------------------------------------------

func TestWave1_P11_PureLayerCallsHelperUsingDifferentStd(t *testing.T) {
	m, diags := ParseManifest("sheer.toml", `[package]
name = "p11-demo"

[dependencies]
util = { path = "packages/util" }

[layers.pure]
paths = ["src/pure/**"]
allow_std = ["std.text.*"]
allow_deps = ["util"]
allow_effects = []
`)
	if len(diags) > 0 {
		t.Fatalf("parse failed: %s", diagSummary(diags))
	}

	utilExt := &FileInput{
		RelPath:    "packages/util/epoch.sheer",
		Package:    "util",
		IsExternal: true,
		Source: `module util.epoch
import std.time.clock.{Clock}

struct FixedClock {}
impl Clock for FixedClock {
    fn nowMillis(self) -> Int64 {
        return 1700000000
    }
}

pub fn fixedEpoch() -> Int64 {
    return with { Clock: FixedClock {} } {
        Clock.nowMillis()
    }
}
`,
	}

	// Pure layer with allow_std = ["std.text.*"] calling util.epoch.fixedEpoch (which
	// internally uses std.time.clock) -> ALLOWED! (P1-1: allow_std checks direct use only.)
	okProg := CheckFiles(m, []*FileInput{{
		RelPath: "src/pure/main.sheer",
		Source: `module demo.pure
import util.epoch.{fixedEpoch}
pub fn f() -> Int64 {
    return fixedEpoch()
}
`,
	}}, CheckOptions{ExternalInputs: []*FileInput{utilExt}})
	requireNoErrors(t, okProg)

	// Direct std.time.clock import in pure layer -> REJECTED!
	badProg := CheckFiles(m, []*FileInput{{
		RelPath: "src/pure/bad.sheer",
		Source: `module demo.pure
import std.time.clock.{Clock}
pub fn f() -> Int32 {
    return 1
}
`,
	}}, CheckOptions{ExternalInputs: []*FileInput{utilExt}})
	requireHasDiagCode(t, badProg, "SHR-LAYER-VIOLATION")
}

// -----------------------------------------------------------------------------
// P2: Row Variables Allowed in Pure Layer & Inline @test Exemption
// -----------------------------------------------------------------------------

func TestWave1_P2_RowVarAndInlineTestExemption(t *testing.T) {
	m, diags := ParseManifest("sheer.toml", `[package]
name = "p2-demo"

[layers.pure]
paths = ["src/pure/**"]
allow_effects = []
`)
	if len(diags) > 0 {
		t.Fatalf("parse failed: %s", diagSummary(diags))
	}

	// AtomRowVar <effects E> is allowed in pure layer, AND inline @test fn with suspends/task scope is exempt!
	okProg := CheckFiles(m, []*FileInput{{
		RelPath: "src/pure/lib.sheer",
		Source: `module demo.pure
pub fn apply<effects E>(f: fn() -> Int32 effects { E }) -> Int32
    effects { E }
{
    return f()
}

@test
fn inlineTestCanSuspend() {
    let x = task scope {
        let h = spawn { 42 }
        h.await
    }
    assert x == 42
}
`,
	}}, CheckOptions{})
	requireNoErrors(t, okProg)

	// Non-@test function calling inline @test fn -> SHR-TEST-CALL!
	badCallProg := CheckFiles(m, []*FileInput{{
		RelPath: "src/pure/bad_call.sheer",
		Source: `module demo.pure
@test
fn t() {
    assert true
}
pub fn prod() effects { suspends, stateful } {
    t().await
}
`,
	}}, CheckOptions{})
	requireHasDiagCode(t, badCallProg, "SHR-TEST-CALL")

	// `pub @test fn` in production file -> SHR-LAYER-VIOLATION!
	badPubTestProg := CheckFiles(m, []*FileInput{{
		RelPath: "src/pure/bad_pub.sheer",
		Source: `module demo.pure
@test
pub fn t() {
    assert true
}
`,
	}}, CheckOptions{})
	requireHasDiagCode(t, badPubTestProg, "SHR-LAYER-VIOLATION")
}

// -----------------------------------------------------------------------------
// Nested sheer.toml Directory Skip in CheckDir
// -----------------------------------------------------------------------------

func TestWave1_CheckDirSkipsNestedManifestDirectories(t *testing.T) {
	tmp := t.TempDir()
	files := map[string]string{
		"sheer.toml": `[package]
name = "root-pkg"

[layers.core]
paths = ["src/**"]
allow_effects = []
`,
		"src/ok.sheer": `module root.ok
pub fn add(a: Int32, b: Int32) -> Int32 {
    return a + b
}
`,
		// Nested sub-package with its own sheer.toml MUST be skipped by root CheckDir.
		"subpkg/sheer.toml": `[package]
name = "nested-pkg"
`,
		"subpkg/lib.sheer": `module nested.lib
pub fn broken(x: MissingType) {}
`,
	}
	for rel, content := range files {
		full := filepath.Join(tmp, filepath.FromSlash(rel))
		if err := os.MkdirAll(filepath.Dir(full), 0o755); err != nil {
			t.Fatalf("mkdir %s: %v", full, err)
		}
		if err := os.WriteFile(full, []byte(content), 0o644); err != nil {
			t.Fatalf("write %s: %v", full, err)
		}
	}

	prog, err := CheckDir(tmp, CheckOptions{})
	if err != nil {
		t.Fatalf("CheckDir failed: %v", err)
	}
	requireNoErrors(t, prog)
	if prog.CanonicalModule("nested.lib") != nil {
		t.Fatalf("expected nested.lib under subpkg/sheer.toml to be skipped")
	}
}

func TestWave1_C1_CollidingBindingIDsEndToEndLayerGate(t *testing.T) {
	// Drives the actual layer gate end-to-end when two modules both allocate
	// BindingID == 1 for Mode B parameters `h: Alpha` vs `h: Beta`.
	m, diags := ParseManifest("sheer.toml", `[package]
name = "c1-layer-gate"

[layers.ports]
paths = ["src/ports/**"]
allow_effects = ["self.*"]

[layers.alpha_only]
paths = ["src/alpha/**"]
depends_on = ["ports"]
allow_effects = ["self.app.ports.Alpha"]

[layers.beta_blocked]
paths = ["src/beta/**"]
depends_on = ["ports"]
allow_effects = ["self.app.ports.Alpha"]
`)
	if len(diags) > 0 {
		t.Fatalf("unexpected manifest errors: %s", diagSummary(diags))
	}

	portsFile := &FileInput{
		RelPath: "src/ports/effs.sheer",
		Source: `module app.ports
pub effect Alpha {
    fn ping() -> Int32
}
pub effect Beta {
    fn pong() -> Int32
}
`,
	}
	alphaFile := &FileInput{
		RelPath: "src/alpha/ok.sheer",
		Source: `module app.alpha
import app.ports.{Alpha}
pub fn useAlpha(h: Alpha) -> Int32 effects { uses(h) } {
    return h.ping()
}
`,
	}
	betaFile := &FileInput{
		RelPath: "src/beta/bad.sheer",
		Source: `module app.beta
import app.ports.{Beta}
pub fn useBeta(h: Beta) -> Int32 effects { uses(h) } {
    return h.pong()
}
`,
	}

	prog := CheckFiles(m, []*FileInput{portsFile, alphaFile, betaFile}, CheckOptions{})

	// Verify app.alpha has ZERO errors and app.beta has SHR-LAYER-VIOLATION on Beta.
	var alphaErrs, betaLayerErrs []string
	for _, d := range prog.Diagnostics {
		if d.File == "src/alpha/ok.sheer" {
			alphaErrs = append(alphaErrs, d.String())
		}
		if d.File == "src/beta/bad.sheer" && d.Code == "SHR-LAYER-VIOLATION" && strings.Contains(d.Message, "Beta") {
			betaLayerErrs = append(betaLayerErrs, d.String())
		}
	}
	if len(alphaErrs) > 0 {
		t.Fatalf("expected app.alpha (allowed Alpha) to have 0 errors, got: %v", alphaErrs)
	}
	if len(betaLayerErrs) == 0 {
		t.Fatalf("expected app.beta (disallowed Beta with colliding BindingID) to emit SHR-LAYER-VIOLATION on Beta; all diags: %s", diagSummary(prog.Diagnostics))
	}
}
