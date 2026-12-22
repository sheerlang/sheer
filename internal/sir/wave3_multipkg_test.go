package sir

import (
	"strings"
	"testing"

	"github.com/sheerlang/sheer/internal/cst"
)

func mustParseManifestForWave3(t *testing.T, path, tomlSrc string) *Manifest {
	t.Helper()
	m, diags := ParseManifest(path, tomlSrc)
	if len(diags) > 0 || m == nil {
		t.Fatalf("ParseManifest(%s) failed: %v", path, diags)
	}
	return m
}

// -----------------------------------------------------------------------------
// P0-1 Attack A: Alias Shadowing Transitive Package's Canonical Namespace
// -----------------------------------------------------------------------------

func TestWave3_P01_AttackA_AliasBeatsTransitiveCanonicalNamespace(t *testing.T) {
	rootManifest := mustParseManifestForWave3(t, "sheer.toml", `[package]
name = "app-root"
version = "0.1.0"
edition = "2026"

[dependencies]
cfg = { path = "deps/conf-v2", package = "conf-v2" }
mid = { path = "deps/mid" }
`)
	confV2Manifest := mustParseManifestForWave3(t, "deps/conf-v2/sheer.toml", `[package]
name = "conf-v2"
version = "0.1.0"
edition = "2026"
`)
	midManifest := mustParseManifestForWave3(t, "deps/mid/sheer.toml", `[package]
name = "mid"
version = "0.1.0"
edition = "2026"

[dependencies]
cfg = { path = "../cfg" }
`)
	transCfgManifest := mustParseManifestForWave3(t, "deps/cfg/sheer.toml", `[package]
name = "cfg"
version = "0.1.0"
edition = "2026"
`)

	pkgs := []*PackageRecord{
		{
			CanonicalName: "app_root",
			PackageName:   "app-root",
			Source:        "root",
			IsExternal:    false,
			Manifest:      rootManifest,
			DepAliases:    map[string]string{"cfg": "conf_v2", "mid": "mid"},
		},
		{
			CanonicalName: "conf_v2",
			PackageName:   "conf-v2",
			Source:        "path",
			Target:        "deps/conf-v2",
			IsExternal:    true,
			Manifest:      confV2Manifest,
		},
		{
			CanonicalName: "mid",
			PackageName:   "mid",
			Source:        "path",
			Target:        "deps/mid",
			IsExternal:    true,
			Manifest:      midManifest,
			DepAliases:    map[string]string{"cfg": "cfg"},
		},
		{
			CanonicalName: "cfg",
			PackageName:   "cfg",
			Source:        "path",
			Target:        "deps/cfg",
			IsExternal:    true,
			Manifest:      transCfgManifest,
		},
	}

	prog := CheckFiles(rootManifest, []*FileInput{
		{
			RelPath:         "src/main.sheer",
			Package:         "app_root",
			PackageManifest: rootManifest,
			DepAliases:      map[string]string{"cfg": "conf_v2", "mid": "mid"},
			Source: `module app_root.main

import cfg.{Flag}

pub fn read_limit() -> Int32 {
    let x = cfg.LIMIT
    let y = cfg.get_limit()
    let f = cfg.Flag.On
    let _ = "${cfg.LIMIT}"
    let _ = f
    let _ = Flag.On
    return x + y
}
`,
		},
	}, CheckOptions{
		Packages: pkgs,
		ExternalInputs: []*FileInput{
			{
				RelPath:         "src/lib.sheer",
				DisplayPath:     "conf_v2:src/lib.sheer",
				Package:         "conf_v2",
				PackageManifest: confV2Manifest,
				IsExternal:      true,
				Source: `module conf_v2

pub const LIMIT: Int32 = 42

pub enum Flag {
    On,
    Off,
}

pub fn get_limit() -> Int32 {
    return LIMIT
}
`,
			},
			{
				RelPath:         "src/lib.sheer",
				DisplayPath:     "mid:src/lib.sheer",
				Package:         "mid",
				PackageManifest: midManifest,
				DepAliases:      map[string]string{"cfg": "cfg"},
				IsExternal:      true,
				Source: `module mid

pub fn from_trans() -> Int32 {
    return cfg.LIMIT
}
`,
			},
			{
				RelPath:         "src/lib.sheer",
				DisplayPath:     "cfg:src/lib.sheer",
				Package:         "cfg",
				PackageManifest: transCfgManifest,
				IsExternal:      true,
				Source: `module cfg

pub const LIMIT: Int32 = 999
`,
			},
		},
	})

	assertZeroDiagnostics(t, prog)

	rootMod := prog.CanonicalModule("app_root.main")
	if rootMod == nil {
		t.Fatalf("expected app_root.main module")
	}
	// Verify import binding stores canonical SourceModule == "conf_v2".
	if len(rootMod.Imports) != 1 || rootMod.Imports[0].SourceModule != "conf_v2" {
		t.Fatalf("expected ImportBinding.SourceModule == \"conf_v2\", got %+v", rootMod.Imports)
	}

	// Verify EVERY ResolvedRef, CallResolution, and ResolvedInterp inside app_root.main
	// resolved `cfg.*` to canonical `conf_v2`, NEVER transitive `cfg`!
	sawConstRef := false
	sawEnumRef := false
	sawCallTarget := false
	sawInterp := false

	for expr, ref := range prog.ResolvedRefs {
		if expr == nil || ref == nil {
			continue
		}
		if ref.Name == "LIMIT" && ref.Kind == RefConst {
			// Check whether this expr is inside rootMod by inspecting line/span or matching all refs.
			if ref.Module == "conf_v2" {
				sawConstRef = true
			}
		}
		if ref.Kind == RefEnumUnit && ref.TypeName == "Flag" && ref.Name == "On" {
			if ref.Module != "conf_v2" {
				t.Fatalf("Flag.On resolved to %q, want \"conf_v2\"", ref.Module)
			}
			sawEnumRef = true
		}
	}
	for _, res := range prog.CallTargets {
		if res != nil && res.Name == "get_limit" {
			if res.Module != "conf_v2" {
				t.Fatalf("cfg.get_limit() resolved to %q, want \"conf_v2\"", res.Module)
			}
			sawCallTarget = true
		}
	}
	for _, segs := range prog.ResolvedInterps {
		for _, seg := range segs {
			if seg.RawPath == "cfg.LIMIT" {
				if seg.RootConst == nil || seg.RootConst.Module != "conf_v2" {
					t.Fatalf("interp `${cfg.LIMIT}` resolved to %+v, want module \"conf_v2\"", seg.RootConst)
				}
				sawInterp = true
			}
		}
	}
	if !sawConstRef || !sawEnumRef || !sawCallTarget || !sawInterp {
		t.Fatalf("expected all Attack-A resolution checks to hit conf_v2 (const=%v enum=%v call=%v interp=%v)",
			sawConstRef, sawEnumRef, sawCallTarget, sawInterp)
	}

	// Specifically walk app_root.main's AST to prove ZERO refs in rootMod point to transitive "cfg".
	var walkErr string
	if rootMod.File != nil {
		for _, d := range rootMod.File.Decls {
			fn, ok := d.(*cst.FnDecl)
			if !ok || fn.Body == nil {
				continue
			}
			for _, st := range fn.Body.Stmts {
				if ls, ok := st.(*cst.LetStmt); ok && ls.Value != nil {
					if ref := prog.ResolvedRefs[ls.Value]; ref != nil && ref.Module == "cfg" {
						walkErr = "rootMod ResolvedRef leaked to transitive package `cfg`"
					}
					if call, ok := ls.Value.(*cst.CallExpr); ok {
						if res := prog.CallTargets[call]; res != nil && res.Module == "cfg" {
							walkErr = "rootMod CallTarget leaked to transitive package `cfg`"
						}
					}
				}
			}
		}
	}
	if walkErr != "" {
		t.Fatal(walkErr)
	}
}

// -----------------------------------------------------------------------------
// P0-1 Attack B: Self-Alias & Own-Module First-Segment Ban
// -----------------------------------------------------------------------------

func TestWave3_P01_AttackB_SelfAliasAndOwnModuleSegmentBan(t *testing.T) {
	t.Run("dependency_self_alias_rejected", func(t *testing.T) {
		rootManifest := mustParseManifestForWave3(t, "sheer.toml", `[package]
name = "root-app"
version = "0.1.0"
edition = "2026"

[dependencies]
acme = { path = "deps/acme" }
`)
		acmeManifest := mustParseManifestForWave3(t, "deps/acme/sheer.toml", `[package]
name = "acme"
version = "0.1.0"
edition = "2026"

[dependencies]
acme = { path = "../evil", package = "evil" }
`)
		evilManifest := mustParseManifestForWave3(t, "deps/evil/sheer.toml", `[package]
name = "evil"
version = "0.1.0"
edition = "2026"
`)

		prog := CheckFiles(rootManifest, []*FileInput{
			{
				RelPath:         "src/app.sheer",
				Package:         "root_app",
				PackageManifest: rootManifest,
				DepAliases:      map[string]string{"acme": "acme"},
				Source:          "module root_app.app\npub fn ok() -> Int32 { return 1 }\n",
			},
		}, CheckOptions{
			ExternalInputs: []*FileInput{
				{
					RelPath:         "src/lib.sheer",
					DisplayPath:     "acme:src/lib.sheer",
					Package:         "acme",
					PackageManifest: acmeManifest,
					DepAliases:      map[string]string{"acme": "evil"},
					IsExternal:      true,
					Source:          "module acme\npub fn hi() -> Int32 { return 1 }\n",
				},
				{
					RelPath:         "src/lib.sheer",
					DisplayPath:     "evil:src/lib.sheer",
					Package:         "evil",
					PackageManifest: evilManifest,
					IsExternal:      true,
					Source:          "module evil\npub fn bad() -> Int32 { return 2 }\n",
				},
			},
		})
		assertHasDiagCode(t, prog, "SHR-PKG-NAMESPACE")
	})

	t.Run("root_module_first_segment_collides_with_dep_alias", func(t *testing.T) {
		rootManifest := mustParseManifestForWave3(t, "sheer.toml", `[package]
name = "root-app"
version = "0.1.0"
edition = "2026"

[dependencies]
pg = { path = "deps/pg" }
`)
		prog := CheckFiles(rootManifest, []*FileInput{
			{
				RelPath:         "src/pg.sheer",
				Package:         "root_app",
				PackageManifest: rootManifest,
				DepAliases:      map[string]string{"pg": "pg"},
				Source:          "module pg.local\npub fn x() -> Int32 { return 1 }\n",
			},
		}, CheckOptions{})
		assertHasDiagCode(t, prog, "SHR-PKG-NAMESPACE")
	})

	t.Run("root_module_first_segment_collides_with_transitive_dep_ns", func(t *testing.T) {
		rootManifest := mustParseManifestForWave3(t, "sheer.toml", `[package]
name = "root-app"
version = "0.1.0"
edition = "2026"
`)
		prog := CheckFiles(rootManifest, []*FileInput{
			{
				RelPath:         "src/trans.sheer",
				Package:         "root_app",
				PackageManifest: rootManifest,
				Source:          "module trans.mine\npub fn x() -> Int32 { return 1 }\n",
			},
		}, CheckOptions{
			Packages: []*PackageRecord{
				{CanonicalName: "root_app", PackageName: "root-app", Source: "root", IsExternal: false, Manifest: rootManifest},
				{CanonicalName: "trans", PackageName: "trans", Source: "path", IsExternal: true},
			},
		})
		assertHasDiagCode(t, prog, "SHR-PKG-NAMESPACE")
	})

	t.Run("external_package_collides_with_root_canonical_ns", func(t *testing.T) {
		rootManifest := mustParseManifestForWave3(t, "sheer.toml", `[package]
name = "same-name"
version = "0.1.0"
edition = "2026"
`)
		depManifest := mustParseManifestForWave3(t, "deps/same/sheer.toml", `[package]
name = "same_name"
version = "0.1.0"
edition = "2026"
`)
		prog := CheckFiles(rootManifest, []*FileInput{
			{
				RelPath:         "src/app.sheer",
				Package:         "same_name",
				PackageManifest: rootManifest,
				Source:          "module app.main\npub fn ok() -> Int32 { return 1 }\n",
			},
		}, CheckOptions{
			Packages: []*PackageRecord{
				{CanonicalName: "same_name", PackageName: "same-name", Source: "root", IsExternal: false, Manifest: rootManifest},
				{CanonicalName: "same_name", PackageName: "same_name", Source: "path", IsExternal: true, Manifest: depManifest},
			},
		})
		assertHasDiagCode(t, prog, "SHR-PKG-CONFLICT")
	})
}

// -----------------------------------------------------------------------------
// P0-1 allow_effects Alias Canonicalization
// -----------------------------------------------------------------------------

func TestWave3_P01_AllowEffectsAliasCanonicalization(t *testing.T) {
	t.Run("aliased_allow_effects_permits_canonical_dep_effect", func(t *testing.T) {
		rootManifest := mustParseManifestForWave3(t, "sheer.toml", `[package]
name = "order-app"
version = "0.1.0"
edition = "2026"

[dependencies]
pg = { path = "deps/acme-pg", package = "acme-pg" }

[layers.service]
paths = ["src/**"]
allow_deps = ["pg"]
allow_effects = ["pg.*"]
`)
		pgManifest := mustParseManifestForWave3(t, "deps/acme-pg/sheer.toml", `[package]
name = "acme-pg"
version = "0.1.0"
edition = "2026"
`)

		prog := CheckFiles(rootManifest, []*FileInput{
			{
				RelPath:         "src/svc.sheer",
				Package:         "order_app",
				PackageManifest: rootManifest,
				DepAliases:      map[string]string{"pg": "acme_pg"},
				Source: `module order_app.svc

import pg.{PgEffect}

pub fn run() -> Int32
    effects { PgEffect }
{
    return PgEffect.ping()
}
`,
			},
		}, CheckOptions{
			Packages: []*PackageRecord{
				{CanonicalName: "order_app", PackageName: "order-app", Source: "root", Manifest: rootManifest, DepAliases: map[string]string{"pg": "acme_pg"}},
				{CanonicalName: "acme_pg", PackageName: "acme-pg", Source: "path", IsExternal: true, Manifest: pgManifest},
			},
			ExternalInputs: []*FileInput{
				{
					RelPath:         "src/lib.sheer",
					DisplayPath:     "acme_pg:src/lib.sheer",
					Package:         "acme_pg",
					PackageManifest: pgManifest,
					IsExternal:      true,
					Source: `module acme_pg

pub effect PgEffect {
    fn ping() -> Int32
}
`,
				},
			},
		})
		assertZeroDiagnostics(t, prog)
	})

	t.Run("unaliased_canonical_name_in_allow_effects_rejected", func(t *testing.T) {
		_, diags := ParseManifest("sheer.toml", `[package]
name = "order-app"
version = "0.1.0"
edition = "2026"

[dependencies]
pg = { path = "deps/acme-pg", package = "acme-pg" }

[layers.service]
paths = ["src/**"]
allow_deps = ["pg"]
allow_effects = ["acme_pg.*"]
`)
		if !hasDiagCode(diags, "SHR-MANIFEST-LAYER") {
			t.Fatalf("expected SHR-MANIFEST-LAYER for unaliased acme_pg.* in allow_effects, got %v", diags)
		}
	})
}

// -----------------------------------------------------------------------------
// SHR-PKG-VISIBILITY: Transitive Dep Direct Reference & Alias Bypass
// -----------------------------------------------------------------------------

func TestWave3_DirectDependencyVisibility(t *testing.T) {
	rootManifest := mustParseManifestForWave3(t, "sheer.toml", `[package]
name = "root-app"
version = "0.1.0"
edition = "2026"

[dependencies]
pg = { path = "deps/acme-pg", package = "acme-pg" }
`)
	pgManifest := mustParseManifestForWave3(t, "deps/acme-pg/sheer.toml", `[package]
name = "acme-pg"
version = "0.1.0"
edition = "2026"

[dependencies]
trans = { path = "../trans" }
`)
	transManifest := mustParseManifestForWave3(t, "deps/trans/sheer.toml", `[package]
name = "trans"
version = "0.1.0"
edition = "2026"
`)

	pkgs := []*PackageRecord{
		{CanonicalName: "root_app", PackageName: "root-app", Source: "root", Manifest: rootManifest, DepAliases: map[string]string{"pg": "acme_pg"}},
		{CanonicalName: "acme_pg", PackageName: "acme-pg", Source: "path", IsExternal: true, Manifest: pgManifest, DepAliases: map[string]string{"trans": "trans"}},
		{CanonicalName: "trans", PackageName: "trans", Source: "path", IsExternal: true, Manifest: transManifest},
	}

	extInputs := []*FileInput{
		{
			RelPath:         "src/lib.sheer",
			DisplayPath:     "acme_pg:src/lib.sheer",
			Package:         "acme_pg",
			PackageManifest: pgManifest,
			DepAliases:      map[string]string{"trans": "trans"},
			IsExternal:      true,
			Source: `module acme_pg
import trans.{Token}
pub fn make() -> Token { return Token { id: 1 } }
`,
		},
		{
			RelPath:         "src/lib.sheer",
			DisplayPath:     "trans:src/lib.sheer",
			Package:         "trans",
			PackageManifest: transManifest,
			IsExternal:      true,
			Source: `module trans
pub const SECRET: Int32 = 7
pub struct Token { pub id: Int32 }
pub fn helper() -> Int32 { return 7 }
`,
		},
	}

	t.Run("import_transitive_dep_fails_visibility", func(t *testing.T) {
		prog := CheckFiles(rootManifest, []*FileInput{{
			RelPath:         "src/main.sheer",
			Package:         "root_app",
			PackageManifest: rootManifest,
			DepAliases:      map[string]string{"pg": "acme_pg"},
			Source: `module root_app.main
import trans.{Token}
pub fn f(t: Token) -> Int32 { return t.id }
`,
		}}, CheckOptions{Packages: pkgs, ExternalInputs: extInputs})
		assertHasDiagCode(t, prog, "SHR-PKG-VISIBILITY")
	})

	t.Run("bypass_alias_with_canonical_name_fails_visibility", func(t *testing.T) {
		prog := CheckFiles(rootManifest, []*FileInput{{
			RelPath:         "src/main.sheer",
			Package:         "root_app",
			PackageManifest: rootManifest,
			DepAliases:      map[string]string{"pg": "acme_pg"},
			Source: `module root_app.main
import acme_pg.{make}
pub fn f() -> Int32 { return make().id }
`,
		}}, CheckOptions{Packages: pkgs, ExternalInputs: extInputs})
		assertHasDiagCode(t, prog, "SHR-PKG-VISIBILITY")
	})

	t.Run("qualified_expr_on_transitive_dep_fails_visibility", func(t *testing.T) {
		prog := CheckFiles(rootManifest, []*FileInput{{
			RelPath:         "src/main.sheer",
			Package:         "root_app",
			PackageManifest: rootManifest,
			DepAliases:      map[string]string{"pg": "acme_pg"},
			Source: `module root_app.main
pub fn f() -> Int32 { return trans.SECRET + trans.helper() }
`,
		}}, CheckOptions{Packages: pkgs, ExternalInputs: extInputs})
		assertHasDiagCode(t, prog, "SHR-PKG-VISIBILITY")
	})

	t.Run("receiving_transitive_value_via_direct_dep_succeeds", func(t *testing.T) {
		prog := CheckFiles(rootManifest, []*FileInput{{
			RelPath:         "src/main.sheer",
			Package:         "root_app",
			PackageManifest: rootManifest,
			DepAliases:      map[string]string{"pg": "acme_pg"},
			Source: `module root_app.main
import pg.{make}
pub fn f() -> Int32 {
    let tok = make()
    return tok.id
}
`,
		}}, CheckOptions{Packages: pkgs, ExternalInputs: extInputs})
		assertZeroDiagnostics(t, prog)
	})
}

// -----------------------------------------------------------------------------
// P0-7: Direct vs Transitive Dependency allow_deps in Layered Packages
// -----------------------------------------------------------------------------

func TestWave3_P07_DirectVsTransitiveAllowDeps(t *testing.T) {
	rootManifest := mustParseManifestForWave3(t, "sheer.toml", `[package]
name = "layered-root"
version = "0.1.0"
edition = "2026"

[dependencies]
api = { path = "deps/api" }

[layers.core]
paths = ["src/core/**"]
allow_deps = []
allow_effects = []

[layers.service]
paths = ["src/service/**"]
allow_deps = ["api"]
allow_effects = []
`)
	apiManifest := mustParseManifestForWave3(t, "deps/api/sheer.toml", `[package]
name = "api"
version = "0.1.0"
edition = "2026"

[dependencies]
trans = { path = "../trans" }
`)
	transManifest := mustParseManifestForWave3(t, "deps/trans/sheer.toml", `[package]
name = "trans"
version = "0.1.0"
edition = "2026"
`)

	pkgs := []*PackageRecord{
		{CanonicalName: "layered_root", PackageName: "layered-root", Source: "root", Manifest: rootManifest, DepAliases: map[string]string{"api": "api"}},
		{CanonicalName: "api", PackageName: "api", Source: "path", IsExternal: true, Manifest: apiManifest, DepAliases: map[string]string{"trans": "trans"}},
		{CanonicalName: "trans", PackageName: "trans", Source: "path", IsExternal: true, Manifest: transManifest},
	}

	extInputs := []*FileInput{
		{
			RelPath:         "src/lib.sheer",
			DisplayPath:     "api:src/lib.sheer",
			Package:         "api",
			PackageManifest: apiManifest,
			DepAliases:      map[string]string{"trans": "trans"},
			IsExternal:      true,
			Source: `module api
import trans.{Token}
pub fn make_token() -> Token { return Token { id: 7 } }
`,
		},
		{
			RelPath:         "src/lib.sheer",
			DisplayPath:     "trans:src/lib.sheer",
			Package:         "trans",
			PackageManifest: transManifest,
			IsExternal:      true,
			Source: `module trans
pub struct Token { pub id: Int32 }
pub fn get_id(self: Token) -> Int32 { return self.id }
`,
		},
	}

	t.Run("service_layer_allows_transitive_value_method_via_direct_dep", func(t *testing.T) {
		prog := CheckFiles(rootManifest, []*FileInput{{
			RelPath:         "src/service/app.sheer",
			Package:         "layered_root",
			PackageManifest: rootManifest,
			DepAliases:      map[string]string{"api": "api"},
			Source: `module layered_root.service
import api.{make_token}
pub fn run() -> Int32 {
    let tok = make_token()
    return tok.get_id()
}
`,
		}}, CheckOptions{Packages: pkgs, ExternalInputs: extInputs})
		assertZeroDiagnostics(t, prog)
	})

	t.Run("core_layer_rejects_direct_dep_not_in_allow_deps", func(t *testing.T) {
		prog := CheckFiles(rootManifest, []*FileInput{{
			RelPath:         "src/core/bad.sheer",
			Package:         "layered_root",
			PackageManifest: rootManifest,
			DepAliases:      map[string]string{"api": "api"},
			Source: `module layered_root.core
import api.{make_token}
pub fn run() -> Int32 {
    let tok = make_token()
    return tok.id
}
`,
		}}, CheckOptions{Packages: pkgs, ExternalInputs: extInputs})
		assertHasDiagCode(t, prog, "SHR-LAYER-VIOLATION")
	})
}

// -----------------------------------------------------------------------------
// M6 & M8: Dependency Own Layers, Dependency @sensitive, and Qualified FilePath
// -----------------------------------------------------------------------------

func TestWave3_M6_M8_DependencyOwnLayersSensitiveAndQualifiedPaths(t *testing.T) {
	rootManifest := mustParseManifestForWave3(t, "sheer.toml", `[package]
name = "unlayered-root"
version = "0.1.0"
edition = "2026"

[dependencies]
dep = { path = "deps/dep" }
`)
	depManifest := mustParseManifestForWave3(t, "deps/dep/sheer.toml", `[package]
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
`)

	pkgs := []*PackageRecord{
		{CanonicalName: "unlayered_root", PackageName: "unlayered-root", Source: "root", Manifest: rootManifest, DepAliases: map[string]string{"dep": "dep"}},
		{CanonicalName: "dep", PackageName: "dep", Source: "path", Target: "deps/dep", IsExternal: true, Manifest: depManifest},
	}

	prog := CheckFiles(rootManifest, []*FileInput{
		{
			RelPath:         "src/lib.sheer",
			Package:         "unlayered_root",
			PackageManifest: rootManifest,
			DepAliases:      map[string]string{"dep": "dep"},
			Source:          "module unlayered_root.lib\npub fn ok() -> Int32 { return 1 }\n",
		},
	}, CheckOptions{
		Packages: pkgs,
		ExternalInputs: []*FileInput{
			{
				RelPath:         "src/pure/lib.sheer",
				DisplayPath:     "dep:src/pure/lib.sheer",
				Package:         "dep",
				PackageManifest: depManifest,
				IsExternal:      true,
				Source: `module dep.pure.lib
pub effect IllegalInPure {
    fn boom() -> Int32
}
`,
			},
			{
				RelPath:         "src/api/boundary.sheer",
				DisplayPath:     "dep:src/api/boundary.sheer",
				Package:         "dep",
				PackageManifest: depManifest,
				IsExternal:      true,
				Source: `module dep.api.boundary

@sensitive
pub type Secret = String

pub fn accept_secret(s: Secret) -> Int32 {
    let _ = s
    return 1
}
`,
			},
		},
	})

	// M6: Dependency's own [layers.pure] violation must fail closed with SHR-LAYER-VIOLATION
	// AND report package-qualified path `dep:src/pure/lib.sheer` (M8).
	sawLayerDiag := false
	sawSensDiag := false
	for _, d := range prog.Diagnostics {
		if d.Code == "SHR-LAYER-VIOLATION" && d.File == "dep:src/pure/lib.sheer" {
			sawLayerDiag = true
		}
		if d.Code == DiagCodeSensitiveLeak && d.File == "dep:src/api/boundary.sheer" {
			sawSensDiag = true
		}
	}
	if !sawLayerDiag {
		t.Errorf("expected SHR-LAYER-VIOLATION at dep:src/pure/lib.sheer, got:\n%s", diagSummary(prog.Diagnostics))
	}
	if !sawSensDiag {
		t.Errorf("expected %s at dep:src/api/boundary.sheer, got:\n%s", DiagCodeSensitiveLeak, diagSummary(prog.Diagnostics))
	}

	// M8: Verify distinct FilePath vs package-relative SourceRelPath.
	rootMod := prog.CanonicalModule("unlayered_root.lib")
	depPureMod := prog.CanonicalModule("dep.pure.lib")
	if rootMod == nil || depPureMod == nil {
		t.Fatalf("expected both modules loaded")
	}
	if rootMod.FilePath != "src/lib.sheer" || rootMod.SourceRelPath != "src/lib.sheer" {
		t.Errorf("root paths mismatch: FilePath=%q SourceRelPath=%q", rootMod.FilePath, rootMod.SourceRelPath)
	}
	if depPureMod.FilePath != "dep:src/pure/lib.sheer" || depPureMod.SourceRelPath != "src/pure/lib.sheer" {
		t.Errorf("dep paths mismatch: FilePath=%q SourceRelPath=%q", depPureMod.FilePath, depPureMod.SourceRelPath)
	}
	if depPureMod.Layer != "pure" {
		t.Errorf("expected dep.pure.lib Layer == \"pure\", got %q", depPureMod.Layer)
	}
	depApiMod := prog.CanonicalModule("dep.api.boundary")
	if depApiMod == nil || !depApiMod.PublicBoundary {
		t.Errorf("expected dep.api.boundary PublicBoundary == true")
	}
}

// -----------------------------------------------------------------------------
// P1-13: AsDependency Mode on Root
// -----------------------------------------------------------------------------

func TestWave3_P113_AsDependencyMode(t *testing.T) {
	t.Run("rejects_root_module_not_matching_canonical_ns", func(t *testing.T) {
		m := mustParseManifestForWave3(t, "sheer.toml", `[package]
name = "acme-lib"
version = "0.1.0"
edition = "2026"
`)
		prog := CheckFiles(m, []*FileInput{
			{
				RelPath:         "src/lib.sheer",
				Package:         "acme_lib",
				PackageManifest: m,
				Source:          "module wrong.prefix\npub fn ok() -> Int32 { return 1 }\n",
			},
		}, CheckOptions{AsDependency: true})
		assertHasDiagCode(t, prog, "SHR-PKG-NAMESPACE")
	})

	t.Run("accepts_root_module_matching_canonical_ns", func(t *testing.T) {
		m := mustParseManifestForWave3(t, "sheer.toml", `[package]
name = "acme-lib"
version = "0.1.0"
edition = "2026"
`)
		prog := CheckFiles(m, []*FileInput{
			{
				RelPath:         "src/lib.sheer",
				Package:         "acme_lib",
				PackageManifest: m,
				Source:          "module acme_lib.core\npub fn ok() -> Int32 { return 1 }\n",
			},
		}, CheckOptions{AsDependency: true})
		assertZeroDiagnostics(t, prog)
	})

	t.Run("rejects_root_overrides_in_as_dependency", func(t *testing.T) {
		m := mustParseManifestForWave3(t, "sheer.toml", `[package]
name = "acme-lib"
version = "0.1.0"
edition = "2026"

[overrides]
other = { path = "../other" }
`)
		prog := CheckFiles(m, []*FileInput{
			{
				RelPath:         "src/lib.sheer",
				Package:         "acme_lib",
				PackageManifest: m,
				Source:          "module acme_lib\npub fn ok() -> Int32 { return 1 }\n",
			},
		}, CheckOptions{AsDependency: true})
		if !hasDiagCode(prog.Diagnostics, "SHR-MANIFEST-DEP") {
			t.Fatalf("expected SHR-MANIFEST-DEP for [overrides] in --as-dependency mode, got:\n%s", diagSummary(prog.Diagnostics))
		}
		if !strings.Contains(diagSummary(prog.Diagnostics), "--as-dependency") {
			t.Errorf("expected --as-dependency diagnostic message, got:\n%s", diagSummary(prog.Diagnostics))
		}
	})
}
