package sir

import (
	"io/fs"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/sheerlang/sheer/internal/cst"
)

func hasDiagCode(diags []cst.Diagnostic, code string) bool {
	for _, d := range diags {
		if d.Code == code {
			return true
		}
	}
	return false
}

func diagSummary(diags []cst.Diagnostic) string {
	var b strings.Builder
	for _, d := range diags {
		b.WriteString(d.String())
		b.WriteByte('\n')
	}
	return b.String()
}

func newTestManifest() *Manifest {
	m, diags := ParseManifest("sheer.toml", `[package]
name = "testpkg"
version = "0.0.1"
edition = "2026"

[layers.domain]
paths = ["src/domain/**"]
allow_std = ["std.text.*", "std.collections.*", "std.encoding.*"]
allow_effects = []

[layers.workflow]
paths = ["src/workflow/**"]
depends_on = ["domain"]
allow_std = ["std.text.*", "std.collections.*", "std.encoding.*", "std.time.clock.*", "std.random.*"]
allow_effects = ["suspends", "stateful", "self.*", "std.time.clock.*", "std.random.*"]
allow_actors = true

[layers.service]
paths = ["src/service/**"]
depends_on = ["domain", "workflow"]
allow_std = ["*"]
allow_deps = ["*"]
allow_effects = ["*"]
allow_actors = true
allow_main = true
public_boundary = true
`)
	if len(diags) > 0 || m == nil {
		panic("newTestManifest failed: " + diagSummary(diags))
	}
	return m
}

// -----------------------------------------------------------------------------
// Full Repository Examples Resolution Test (All 15 examples + ext/postgres.sheer)
// -----------------------------------------------------------------------------

func TestResolveAllRepoExamplesZeroDiagnostics(t *testing.T) {
	repoRoot := filepath.Join("..", "..")
	manifest, mDiags := LoadManifest(repoRoot)
	if len(mDiags) > 0 {
		t.Fatalf("LoadManifest failed: %s", diagSummary(mDiags))
	}

	var inputs []*FileInput

	// Load external package packages/ext/postgres.sheer.
	pgPath := filepath.Join(repoRoot, "packages", "ext", "postgres.sheer")
	pgSrc, err := os.ReadFile(pgPath)
	if err != nil {
		t.Fatalf("read postgres.sheer: %v", err)
	}
	inputs = append(inputs, &FileInput{
		RelPath:    "packages/ext/postgres.sheer",
		Source:     string(pgSrc),
		Package:    "ext",
		IsExternal: true,
	})

	// Load all 15 examples/**/*.sheer.
	examplesRoot := filepath.Join(repoRoot, "examples")
	var exampleRelPaths []string
	err = filepath.WalkDir(examplesRoot, func(path string, d fs.DirEntry, walkErr error) error {
		if walkErr != nil {
			return walkErr
		}
		if !d.IsDir() && strings.HasSuffix(d.Name(), ".sheer") {
			rel, relErr := filepath.Rel(repoRoot, path)
			if relErr != nil {
				return relErr
			}
			exampleRelPaths = append(exampleRelPaths, filepath.ToSlash(rel))
		}
		return nil
	})
	if err != nil {
		t.Fatalf("walk examples: %v", err)
	}
	slices.Sort(exampleRelPaths)
	if len(exampleRelPaths) != 15 {
		t.Fatalf("expected 15 example files, got %d", len(exampleRelPaths))
	}

	for _, rel := range exampleRelPaths {
		src, readErr := os.ReadFile(filepath.Join(repoRoot, filepath.FromSlash(rel)))
		if readErr != nil {
			t.Fatalf("read %s: %v", rel, readErr)
		}
		inputs = append(inputs, &FileInput{
			RelPath: rel,
			Source:  string(src),
		})
	}

	prog := ResolveProgram(manifest, inputs)
	if len(prog.Diagnostics) > 0 {
		t.Fatalf("expected 0 diagnostics across all 15 examples + postgres.sheer, got %d:\n%s",
			len(prog.Diagnostics), diagSummary(prog.Diagnostics))
	}

	// Verify deterministic sorted module order (15 examples + 1 external = 16 modules).
	if len(prog.Modules) != 16 {
		t.Fatalf("expected 16 resolved modules, got %d", len(prog.Modules))
	}
	for i := 1; i < len(prog.Modules); i++ {
		if prog.Modules[i-1].Path >= prog.Modules[i].Path {
			t.Errorf("prog.Modules not strictly sorted at %d: %q >= %q",
				i, prog.Modules[i-1].Path, prog.Modules[i].Path)
		}
	}

	// Verify synthetic `DiscountPct.from` and `DiscountPct.value` on type wrapper.
	mod01 := prog.moduleByPath["examples.domain.types_and_methods"]
	if mod01 == nil {
		t.Fatalf("missing module examples.domain.types_and_methods")
	}
	dp := mod01.Types["DiscountPct"]
	if dp == nil || dp.Kind != SymTypeWrapper || !TypeInt32.Equal(dp.InnerType) {
		t.Fatalf("unexpected DiscountPct type info: %+v", dp)
	}
	foundFrom, foundValue, foundApply := false, false, false
	for _, m := range dp.Methods {
		switch m.Name {
		case "from":
			foundFrom = !m.HasSelf && m.IsBuiltin && len(m.Params) == 1 && TypeInt32.Equal(m.Params[0].Type)
		case "value":
			foundValue = m.HasSelf && m.IsBuiltin && TypeInt32.Equal(m.Return)
		case "applyDiscount":
			foundApply = m.HasSelf && !m.IsBuiltin && TypeInt32.Equal(m.Return)
		}
	}
	if !foundFrom || !foundValue || !foundApply {
		t.Errorf("DiscountPct methods mismatch: from=%v value=%v applyDiscount=%v", foundFrom, foundValue, foundApply)
	}

	// Verify exported lookup helpers on resolved program.
	if td := prog.LookupType("std.time.clock", "Clock"); td == nil || td.Kind != SymEffect {
		t.Errorf("LookupType(std.time.clock, Clock) failed: %+v", td)
	}
	if td := prog.LookupType("", "List"); td == nil || td.Kind != SymBuiltin {
		t.Errorf("LookupType('', List) failed: %+v", td)
	}
	if rec := prog.LookupImpl("examples.service.http_order_service", "Db", "ext.postgres", "PgPool"); rec == nil {
		t.Errorf("LookupImpl(Db, PgPool) returned nil")
	} else if !rec.BackgroundEffects.ContainsNamed("std.os.net", "Net") {
		t.Errorf("expected Db/PgPool background effects to contain std.os.net.Net, got %s", rec.BackgroundEffects)
	}
	if rec := prog.LookupImpl("std.net.http", "Http", "std.net.http", "HttpServer"); rec == nil {
		t.Errorf("LookupImpl(Http, HttpServer) builtin impl returned nil")
	}

	// Verify LookupSymbol for local, imported, and Prelude symbols.
	mod15 := prog.moduleByPath["examples.service.http_order_service"]
	if mod15 == nil {
		t.Fatalf("missing module examples.service.http_order_service")
	}
	if symMod, kind, ok := mod15.LookupSymbol("DiscountPct"); !ok || symMod != mod15 || kind != SymTypeWrapper {
		t.Errorf("LookupSymbol(DiscountPct) = (%v, %v, %v)", symMod, kind, ok)
	}
	if symMod, kind, ok := mod15.LookupSymbol("PgPool"); !ok || symMod == nil || symMod.Path != "ext.postgres" || kind != SymStruct {
		t.Errorf("LookupSymbol(PgPool) = (%v, %v, %v)", symMod, kind, ok)
	}
	if symMod, kind, ok := mod15.LookupSymbol("Clock"); !ok || symMod == nil || symMod.Path != "std.time.clock" || kind != SymEffect {
		t.Errorf("LookupSymbol(Clock) = (%v, %v, %v)", symMod, kind, ok)
	}
	if symMod, kind, ok := mod15.LookupSymbol("List"); !ok || symMod != nil || kind != SymBuiltin {
		t.Errorf("LookupSymbol(List) = (%v, %v, %v)", symMod, kind, ok)
	}

	// Verify ResolveTypeInModule & ResolveEffectClauseInModule helpers.
	teFile, parseDiags := cst.Parse("tmp.sheer", "module tmp\npub fn f(x: List<PgPool>) effects { Clock, Net } {}\n")
	if len(parseDiags) > 0 {
		t.Fatalf("parse tmp: %v", parseDiags)
	}
	fnDecl := teFile.Decls[0].(*cst.FnDecl)
	resolvedT := prog.ResolveTypeInModule(mod15, nil, fnDecl.Params[0].Type)
	wantT := &NamedType{
		Name: "List",
		Kind: SymBuiltin,
		Args: []Type{&NamedType{Module: "ext.postgres", Name: "PgPool", Kind: SymStruct}},
	}
	if !wantT.Equal(resolvedT) {
		t.Errorf("ResolveTypeInModule = %s, want %s", resolvedT, wantT)
	}
	resolvedEff := prog.ResolveEffectClauseInModule(mod15, nil, fnDecl.Effects)
	wantEff := NewEffectRow(
		NamedEffectAtom("std.time.clock", "Clock"),
		NamedEffectAtom("std.os.net", "Net"),
	)
	if !wantEff.Equal(resolvedEff) {
		t.Errorf("ResolveEffectClauseInModule = %s, want %s", resolvedEff, wantEff)
	}
}

// -----------------------------------------------------------------------------
// Layer Violation & Test-Import Negative Tests
// -----------------------------------------------------------------------------

func TestResolveLayerViolations(t *testing.T) {
	m := newTestManifest()

	cases := []struct {
		name   string
		inputs []*FileInput
		code   string
	}{
		{
			name: "domain importing workflow",
			inputs: []*FileInput{
				{
					RelPath: "src/workflow/wf.sheer",
					Source:  "module app.wf\npub struct Job { pub id: Int32 }\n",
				},
				{
					RelPath: "src/domain/dom.sheer",
					Source:  "module app.dom\nimport app.wf.{Job}\npub fn id(j: Job) -> Int32 { return j.id }\n",
				},
			},
			code: "SHR-LAYER-VIOLATION",
		},
		{
			name: "domain importing std.time.clock",
			inputs: []*FileInput{
				{
					RelPath: "src/domain/dom.sheer",
					Source:  "module app.dom\nimport std.time.clock.{Clock}\n",
				},
			},
			code: "SHR-LAYER-VIOLATION",
		},
		{
			name: "domain declaring effect",
			inputs: []*FileInput{
				{
					RelPath: "src/domain/dom.sheer",
					Source:  "module app.dom\npub effect Db { fn ping() -> Bool }\n",
				},
			},
			code: "SHR-LAYER-VIOLATION",
		},
		{
			name: "domain declaring actor",
			inputs: []*FileInput{
				{
					RelPath: "src/domain/dom.sheer",
					Source:  "module app.dom\npub actor Counter() { state n: Int32 = 0 }\n",
				},
			},
			code: "SHR-LAYER-VIOLATION",
		},
		{
			name: "domain declaring effectful fn",
			inputs: []*FileInput{
				{
					RelPath: "src/domain/dom.sheer",
					Source:  "module app.dom\npub fn f() effects { suspends } {}\n",
				},
			},
			code: "SHR-LAYER-VIOLATION",
		},
		{
			name: "workflow importing service",
			inputs: []*FileInput{
				{
					RelPath: "src/service/svc.sheer",
					Source:  "module app.svc\npub struct Cfg { pub port: Int32 }\n",
				},
				{
					RelPath: "src/workflow/wf.sheer",
					Source:  "module app.wf\nimport app.svc.{Cfg}\n",
				},
			},
			code: "SHR-LAYER-VIOLATION",
		},
		{
			name: "workflow importing std.os.env",
			inputs: []*FileInput{
				{
					RelPath: "src/workflow/wf.sheer",
					Source:  "module app.wf\nimport std.os.env.{Env}\n",
				},
			},
			code: "SHR-LAYER-VIOLATION",
		},
		{
			name: "workflow importing std.net.http",
			inputs: []*FileInput{
				{
					RelPath: "src/workflow/wf.sheer",
					Source:  "module app.wf\nimport std.net.http.{Http}\n",
				},
			},
			code: "SHR-LAYER-VIOLATION",
		},
		{
			name: "workflow importing ext.postgres",
			inputs: []*FileInput{
				{
					RelPath:    "packages/ext/postgres.sheer",
					Package:    "ext",
					IsExternal: true,
					Source:     "module ext.postgres\npub struct PgPool { dsn: String }\n",
				},
				{
					RelPath: "src/workflow/wf.sheer",
					Source:  "module app.wf\nimport ext.postgres.{PgPool}\n",
				},
			},
			code: "SHR-LAYER-VIOLATION",
		},
		{
			name: "workflow declaring pub fn main",
			inputs: []*FileInput{
				{
					RelPath: "src/workflow/wf.sheer",
					Source:  "module app.wf\npub fn main() {}\n",
				},
			},
			code: "SHR-LAYER-VIOLATION",
		},
		{
			name: "production file importing test file",
			inputs: []*FileInput{
				{
					RelPath: "src/workflow/helpers_test.sheer",
					Source:  "module app.wf.helpers_test\npub struct FakeClock { pub now: Int64 }\n",
				},
				{
					RelPath: "src/workflow/prod.sheer",
					Source:  "module app.wf.prod\nimport app.wf.helpers_test.{FakeClock}\n",
				},
			},
			code: "SHR-LAYER-TEST-IMPORT",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			prog := CheckFiles(m, tc.inputs, CheckOptions{})
			if !hasDiagCode(prog.Diagnostics, tc.code) {
				t.Fatalf("expected diagnostic %s, got:\n%s", tc.code, diagSummary(prog.Diagnostics))
			}
		})
	}
}

// -----------------------------------------------------------------------------
// Visibility & Method Ownership Negative Tests
// -----------------------------------------------------------------------------

func TestResolveVisibilityAndMethodOwner(t *testing.T) {
	m := newTestManifest()

	t.Run("importing private struct", func(t *testing.T) {
		prog := ResolveProgram(m, []*FileInput{
			{
				RelPath: "src/domain/a.sheer",
				Source:  "module app.a\nstruct Secret { val: Int32 }\n",
			},
			{
				RelPath: "src/domain/b.sheer",
				Source:  "module app.b\nimport app.a.{Secret}\n",
			},
		})
		if !hasDiagCode(prog.Diagnostics, "SHR-RES-VIS-001") {
			t.Fatalf("expected SHR-RES-VIS-001, got:\n%s", diagSummary(prog.Diagnostics))
		}
	})

	t.Run("importing private fn", func(t *testing.T) {
		prog := ResolveProgram(m, []*FileInput{
			{
				RelPath: "src/domain/a.sheer",
				Source:  "module app.a\nfn helper() -> Int32 { return 1 }\n",
			},
			{
				RelPath: "src/domain/b.sheer",
				Source:  "module app.b\nimport app.a.{helper}\n",
			},
		})
		if !hasDiagCode(prog.Diagnostics, "SHR-RES-VIS-001") {
			t.Fatalf("expected SHR-RES-VIS-001, got:\n%s", diagSummary(prog.Diagnostics))
		}
	})

	t.Run("value method outside defining module", func(t *testing.T) {
		prog := ResolveProgram(m, []*FileInput{
			{
				RelPath: "src/domain/a.sheer",
				Source:  "module app.a\npub struct Item { pub id: Int32 }\n",
			},
			{
				RelPath: "src/domain/b.sheer",
				Source:  "module app.b\nimport app.a.{Item}\npub fn tag(self: Item) -> Int32 { return self.id }\n",
			},
		})
		if !hasDiagCode(prog.Diagnostics, "SHR-RES-METHOD-OWNER") {
			t.Fatalf("expected SHR-RES-METHOD-OWNER, got:\n%s", diagSummary(prog.Diagnostics))
		}
	})

	t.Run("associated fn outside defining module", func(t *testing.T) {
		prog := ResolveProgram(m, []*FileInput{
			{
				RelPath: "src/domain/a.sheer",
				Source:  "module app.a\npub struct Item { pub id: Int32 }\n",
			},
			{
				RelPath: "src/domain/b.sheer",
				Source:  "module app.b\nimport app.a.{Item}\npub fn Item.make() -> Item { return Item { id: 1 } }\n",
			},
		})
		if !hasDiagCode(prog.Diagnostics, "SHR-RES-METHOD-OWNER") {
			t.Fatalf("expected SHR-RES-METHOD-OWNER, got:\n%s", diagSummary(prog.Diagnostics))
		}
	})

	t.Run("redeclaring synthetic from on type wrapper", func(t *testing.T) {
		prog := ResolveProgram(m, []*FileInput{
			{
				RelPath: "src/domain/a.sheer",
				Source: `module app.a
pub type Pct(Int32) where value >= 0
pub fn Pct.from(v: Int32) -> Result<Pct, String> { return Err("dup") }
`,
			},
		})
		if !hasDiagCode(prog.Diagnostics, "SHR-RES-DUP-001") {
			t.Fatalf("expected SHR-RES-DUP-001, got:\n%s", diagSummary(prog.Diagnostics))
		}
	})
}

// -----------------------------------------------------------------------------
// Impl Coherence, Orphan, Builtin Eq/Ord, @sealed, Interface Purity, Effects, @exclusive
// -----------------------------------------------------------------------------

func TestResolveImplRules(t *testing.T) {
	m := newTestManifest()

	t.Run("ban user impl Eq", func(t *testing.T) {
		prog := ResolveProgram(m, []*FileInput{
			{
				RelPath: "src/domain/a.sheer",
				Source:  "module app.a\npub struct Foo { pub x: Int32 }\nimpl Eq for Foo {}\n",
			},
		})
		if !hasDiagCode(prog.Diagnostics, "SHR-IMPL-BUILTIN-EQ") {
			t.Fatalf("expected SHR-IMPL-BUILTIN-EQ, got:\n%s", diagSummary(prog.Diagnostics))
		}
	})

	t.Run("ban user impl Ord", func(t *testing.T) {
		prog := ResolveProgram(m, []*FileInput{
			{
				RelPath: "src/domain/a.sheer",
				Source:  "module app.a\npub struct Foo { pub x: Int32 }\nimpl Ord for Foo {}\n",
			},
		})
		if !hasDiagCode(prog.Diagnostics, "SHR-IMPL-BUILTIN-EQ") {
			t.Fatalf("expected SHR-IMPL-BUILTIN-EQ, got:\n%s", diagSummary(prog.Diagnostics))
		}
	})

	t.Run("orphan impl Clock for PgPool", func(t *testing.T) {
		prog := ResolveProgram(m, []*FileInput{
			{
				RelPath:    "packages/ext/postgres.sheer",
				Package:    "ext",
				IsExternal: true,
				Source:     "module ext.postgres\npub struct PgPool { dsn: String }\n",
			},
			{
				RelPath: "src/service/s.sheer",
				Source: `module app.s
import std.time.clock.{Clock}
import ext.postgres.{PgPool}

impl Clock for PgPool {
    fn nowMillis(self) -> Int64 {
        return 0
    }
}
`,
			},
		})
		if !hasDiagCode(prog.Diagnostics, "SHR-IMPL-ORPHAN") {
			t.Fatalf("expected SHR-IMPL-ORPHAN, got:\n%s", diagSummary(prog.Diagnostics))
		}
	})

	t.Run("duplicate impl across two modules", func(t *testing.T) {
		prog := ResolveProgram(m, []*FileInput{
			{
				RelPath: "src/workflow/db.sheer",
				Source: `module app.db
pub effect Db {
    fn ping() -> Bool
}
pub struct MemDb { pub ok: Bool }
impl Db for MemDb {
    fn ping(self) -> Bool { return self.ok }
}
`,
			},
			{
				RelPath: "src/workflow/dup.sheer",
				Source: `module app.dup
import app.db.{Db, MemDb}
impl Db for MemDb {
    fn ping(self) -> Bool { return true }
}
`,
			},
		})
		if !hasDiagCode(prog.Diagnostics, "SHR-IMPL-DUPLICATE") {
			t.Fatalf("expected SHR-IMPL-DUPLICATE, got:\n%s", diagSummary(prog.Diagnostics))
		}
	})

	t.Run("duplicate impl against builtin Http for HttpServer", func(t *testing.T) {
		prog := ResolveProgram(m, []*FileInput{
			{
				RelPath: "src/service/s.sheer",
				Source: `module app.s
import std.os.net.{Net}
import std.net.http.{Http, HttpRequest, HttpResponse, HttpServer}

impl Http for HttpServer
    effects { Net }
{
    fn listen<effects E>(self, addr: String, handler: fn(HttpRequest) -> HttpResponse effects { suspends, E }) -> Result<Unit, String>
        effects { Net, suspends, E }
    {
        return Ok(())
    }
}
`,
			},
		})
		if !hasDiagCode(prog.Diagnostics, "SHR-IMPL-DUPLICATE") {
			t.Fatalf("expected SHR-IMPL-DUPLICATE, got:\n%s", diagSummary(prog.Diagnostics))
		}
	})

	t.Run("sealed effect impl rejected in another production module", func(t *testing.T) {
		prog := ResolveProgram(m, []*FileInput{
			{
				RelPath: "src/workflow/auth.sheer",
				Source: `module app.auth
@sealed
pub effect Auth {
    fn verify(token: String) -> Bool
}
`,
			},
			{
				RelPath: "src/workflow/forge.sheer",
				Source: `module app.forge
import app.auth.{Auth}
pub struct ForgedAuth {}
impl Auth for ForgedAuth {
    fn verify(self, token: String) -> Bool { return true }
}
`,
			},
		})
		if !hasDiagCode(prog.Diagnostics, "SHR-EFFECT-SEALED") {
			t.Fatalf("expected SHR-EFFECT-SEALED, got:\n%s", diagSummary(prog.Diagnostics))
		}
	})

	t.Run("sealed effect impl allowed in test file", func(t *testing.T) {
		prog := ResolveProgram(m, []*FileInput{
			{
				RelPath: "src/workflow/auth.sheer",
				Source: `module app.auth
@sealed
pub effect Auth {
    fn verify(token: String) -> Bool
}
`,
			},
			{
				RelPath: "src/workflow/auth_test.sheer",
				Source: `module app.auth_test
import app.auth.{Auth}
struct MockAuth {}
impl Auth for MockAuth {
    fn verify(self, token: String) -> Bool { return true }
}
`,
			},
		})
		if len(prog.Diagnostics) > 0 {
			t.Fatalf("expected 0 diagnostics for test mock of @sealed effect, got:\n%s", diagSummary(prog.Diagnostics))
		}
	})

	t.Run("interface op with suspends rejected", func(t *testing.T) {
		prog := ResolveProgram(m, []*FileInput{
			{
				RelPath: "src/workflow/i.sheer",
				Source: `module app.i
pub interface BadIface {
    fn run(self) -> Int32
        effects { suspends }
}
`,
			},
		})
		if !hasDiagCode(prog.Diagnostics, "SHR-IFACE-IMPURE") {
			t.Fatalf("expected SHR-IFACE-IMPURE, got:\n%s", diagSummary(prog.Diagnostics))
		}
	})

	t.Run("impl interface with background effects rejected", func(t *testing.T) {
		prog := ResolveProgram(m, []*FileInput{
			{
				RelPath: "src/service/i.sheer",
				Source: `module app.i
import std.os.net.{Net}
pub interface Show {
    fn show(self) -> String
}
pub struct Foo {}
impl Show for Foo
    effects { Net }
{
    fn show(self) -> String { return "foo" }
}
`,
			},
		})
		if !hasDiagCode(prog.Diagnostics, "SHR-IFACE-IMPURE") {
			t.Fatalf("expected SHR-IFACE-IMPURE, got:\n%s", diagSummary(prog.Diagnostics))
		}
	})

	t.Run("impl method adding suspends to non-suspending op rejected", func(t *testing.T) {
		prog := ResolveProgram(m, []*FileInput{
			{
				RelPath: "src/workflow/c.sheer",
				Source: `module app.c
import std.time.clock.{Clock}
struct SlowClock {}
impl Clock for SlowClock {
    fn nowMillis(self) -> Int64
        effects { suspends }
    {
        return 0
    }
}
`,
			},
		})
		if !hasDiagCode(prog.Diagnostics, "SHR-IMPL-EFFECT") {
			t.Fatalf("expected SHR-IMPL-EFFECT, got:\n%s", diagSummary(prog.Diagnostics))
		}
	})

	t.Run("impl missing method and signature mismatch", func(t *testing.T) {
		prog := ResolveProgram(m, []*FileInput{
			{
				RelPath: "src/workflow/e.sheer",
				Source: `module app.e
pub effect Store {
    fn get(key: String) -> Int32
    fn put(key: String, val: Int32) -> Unit
}
struct MemStore {}
impl Store for MemStore {
    fn get(self, key: Int32) -> String {
        return "bad"
    }
}
`,
			},
		})
		if !hasDiagCode(prog.Diagnostics, "SHR-IMPL-MISSING-METHOD") {
			t.Fatalf("expected SHR-IMPL-MISSING-METHOD, got:\n%s", diagSummary(prog.Diagnostics))
		}
		if !hasDiagCode(prog.Diagnostics, "SHR-IMPL-SIG") {
			t.Fatalf("expected SHR-IMPL-SIG, got:\n%s", diagSummary(prog.Diagnostics))
		}
	})

	t.Run("exclusive on impl for non-actor struct rejected", func(t *testing.T) {
		prog := ResolveProgram(m, []*FileInput{
			{
				RelPath: "src/workflow/x.sheer",
				Source: `module app.x
import std.time.clock.{Clock}
struct NotActor {}
impl Clock for NotActor
    effects { stateful }
{
    @exclusive
    fn nowMillis(self) -> Int64 { return 0 }
}
`,
			},
		})
		if !hasDiagCode(prog.Diagnostics, "SHR-ACTOR-EXCL-OWNER") {
			t.Fatalf("expected SHR-ACTOR-EXCL-OWNER, got:\n%s", diagSummary(prog.Diagnostics))
		}
	})

	t.Run("exclusive on impl for foreign actor rejected", func(t *testing.T) {
		prog := ResolveProgram(m, []*FileInput{
			{
				RelPath: "src/workflow/a.sheer",
				Source:  "module app.a\npub actor ForeignClock() { state t: Int64 = 0 }\n",
			},
			{
				RelPath: "src/workflow/b.sheer",
				Source: `module app.b
import app.a.{ForeignClock}
import std.time.clock.{Clock}
impl Clock for ForeignClock
    effects { stateful }
{
    @exclusive
    fn nowMillis(self) -> Int64 { return 0 }
}
`,
			},
		})
		if !hasDiagCode(prog.Diagnostics, "SHR-ACTOR-EXCL-OWNER") {
			t.Fatalf("expected SHR-ACTOR-EXCL-OWNER, got:\n%s", diagSummary(prog.Diagnostics))
		}
	})
}

// -----------------------------------------------------------------------------
// Effect Type Position Allowlist, Task<T> Non-Escape & Map/Set Eq Negative Tests
// -----------------------------------------------------------------------------

func TestResolveEffectTypePositions(t *testing.T) {
	m := newTestManifest()
	baseDb := "module app.e\npub effect Db { fn ping() -> Bool }\npub effect Other { fn pong() -> Bool }\n"

	cases := []struct {
		name string
		body string
		code string
	}{
		{
			name: "effect in struct field",
			body: "pub struct Holder { pub db: Db }\n",
			code: "SHR-EFFECT-TYPE-POS",
		},
		{
			name: "effect in List generic arg",
			body: "pub fn f(dbs: List<Db>) {}\n",
			code: "SHR-EFFECT-TYPE-POS",
		},
		{
			name: "effect in FnType param",
			body: "pub fn f(cb: fn(Db) -> Unit) {}\n",
			code: "SHR-EFFECT-TYPE-POS",
		},
		{
			name: "effect in general fn return type",
			body: "pub fn f() -> Db { return () }\n",
			code: "SHR-EFFECT-TYPE-POS",
		},
		{
			name: "effect in mut fn param",
			body: "pub fn f(mut db: Db) {}\n",
			code: "SHR-EFFECT-TYPE-POS",
		},
		{
			name: "effect as generic type param bound",
			body: "pub fn f<T: Db>(x: T) {}\n",
			code: "SHR-TYPE-BOUND-NOT-IFACE",
		},
		{
			name: "effect E1 op returning different effect E2",
			body: "pub effect E1 { fn bad() -> Other }\n",
			code: "SHR-EFFECT-TYPE-POS",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			prog := ResolveProgram(m, []*FileInput{
				{
					RelPath: "src/workflow/e.sheer",
					Source:  baseDb + tc.body,
				},
			})
			if !hasDiagCode(prog.Diagnostics, tc.code) {
				t.Fatalf("expected %s, got:\n%s", tc.code, diagSummary(prog.Diagnostics))
			}
			if tc.name == "effect as generic type param bound" && !hasDiagCode(prog.Diagnostics, "SHR-EFFECT-TYPE-POS") {
				t.Fatalf("expected SHR-EFFECT-TYPE-POS alongside SHR-TYPE-BOUND-NOT-IFACE, got:\n%s", diagSummary(prog.Diagnostics))
			}
		})
	}
}

func TestResolveTaskEscape(t *testing.T) {
	m := newTestManifest()

	cases := []struct {
		name string
		src  string
	}{
		{
			name: "Task in struct field",
			src:  "module app.t\npub struct Holder { pub job: Task<Int32> }\n",
		},
		{
			name: "Task in fn param",
			src:  "module app.t\npub fn consume(t: Task<Int32>) {}\n",
		},
		{
			name: "Task in fn return",
			src:  "module app.t\npub fn produce() -> Task<Int32> { return () }\n",
		},
		{
			name: "Task in actor state",
			src:  "module app.t\npub actor Runner() { state pending: Option<Task<Int32>> = None }\n",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			prog := ResolveProgram(m, []*FileInput{
				{RelPath: "src/workflow/t.sheer", Source: tc.src},
			})
			if !hasDiagCode(prog.Diagnostics, "SHR-TASK-ESCAPE") {
				t.Fatalf("expected SHR-TASK-ESCAPE, got:\n%s", diagSummary(prog.Diagnostics))
			}
		})
	}
}

func TestResolveMapSetEqConstraint(t *testing.T) {
	m := newTestManifest()

	cases := []struct {
		name string
		src  string
	}{
		{
			name: "Map with Float64 key",
			src:  "module app.eq\npub fn bad(m: Map<Float64, String>) {}\n",
		},
		{
			name: "Set with Float64 element",
			src:  "module app.eq\npub fn bad(s: Set<Float64>) {}\n",
		},
		{
			name: "Map with struct transitively containing Float64 (forward reference)",
			src: `module app.eq
pub fn bad(m: Map<PointWithFloat, Int32>) {}
pub struct PointWithFloat {
    pub x: Float64,
    pub y: Int32,
}
`,
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			prog := ResolveProgram(m, []*FileInput{
				{RelPath: "src/domain/eq.sheer", Source: tc.src},
			})
			if !hasDiagCode(prog.Diagnostics, "SHR-TYPE-EQ-001") {
				t.Fatalf("expected SHR-TYPE-EQ-001, got:\n%s", diagSummary(prog.Diagnostics))
			}
		})
	}
}

func TestResolveAdditionalEdgeCases(t *testing.T) {
	m := newTestManifest()

	t.Run("duplicate module path", func(t *testing.T) {
		prog := ResolveProgram(m, []*FileInput{
			{RelPath: "src/domain/a.sheer", Source: "module app.dup\npub struct A { pub x: Int32 }\n"},
			{RelPath: "src/domain/b.sheer", Source: "module app.dup\npub struct B { pub y: Int32 }\n"},
		})
		if !hasDiagCode(prog.Diagnostics, "SHR-RES-DUP-MOD") {
			t.Fatalf("expected SHR-RES-DUP-MOD, got:\n%s", diagSummary(prog.Diagnostics))
		}
	})

	t.Run("generic arity mismatch", func(t *testing.T) {
		prog := ResolveProgram(m, []*FileInput{
			{
				RelPath: "src/domain/arity.sheer",
				Source: `module app.arity
pub fn bad1(xs: List<Int32, String>) {}
pub fn bad2(r: Result<Int32>) {}
pub fn bad3(n: Int32<String>) {}
`,
			},
		})
		count := 0
		for _, d := range prog.Diagnostics {
			if d.Code == "SHR-TYPE-ARITY-001" {
				count++
			}
		}
		if count != 3 {
			t.Fatalf("expected 3 SHR-TYPE-ARITY-001 diagnostics, got %d:\n%s", count, diagSummary(prog.Diagnostics))
		}
	})

	t.Run("uses param and effect clause errors", func(t *testing.T) {
		prog := ResolveProgram(m, []*FileInput{
			{
				RelPath: "src/workflow/eff.sheer",
				Source: `module app.eff
pub struct Box { pub v: Int32 }
pub fn bad1(x: Int32) effects { uses(x) } {}
pub fn bad2() effects { Box } {}
pub fn bad3() effects { NoSuchEffect } {}
`,
			},
		})
		for _, code := range []string{"SHR-EFFECT-USES-PARAM", "SHR-EFFECT-NOT-EFFECT", "SHR-RES-EFFECT-001"} {
			if !hasDiagCode(prog.Diagnostics, code) {
				t.Fatalf("expected %s, got:\n%s", code, diagSummary(prog.Diagnostics))
			}
		}
	})

	t.Run("exclusive impl missing stateful in background effects and non-empty method effect", func(t *testing.T) {
		prog := ResolveProgram(m, []*FileInput{
			{
				RelPath: "src/workflow/excl.sheer",
				Source: `module app.excl
import std.time.clock.{Clock}
actor MyClock() { state t: Int64 = 0 }
impl Clock for MyClock {
    @exclusive
    fn nowMillis(self) -> Int64
        effects { stateful }
    {
        return self.t
    }
}
`,
			},
		})
		if !hasDiagCode(prog.Diagnostics, "SHR-ACTOR-EXCL-EFFECT") {
			t.Fatalf("expected SHR-ACTOR-EXCL-EFFECT, got:\n%s", diagSummary(prog.Diagnostics))
		}
		if !hasDiagCode(prog.Diagnostics, "SHR-IMPL-EFFECT") {
			t.Fatalf("expected SHR-IMPL-EFFECT, got:\n%s", diagSummary(prog.Diagnostics))
		}
	})

	t.Run("self-returning effect impl returning concrete type U and single import alias", func(t *testing.T) {
		prog := ResolveProgram(m, []*FileInput{
			{
				RelPath: "src/domain/types.sheer",
				Source:  "module app.types\npub struct Item { pub id: Int32 }\n",
			},
			{
				RelPath: "src/workflow/tx.sheer",
				Source: `module app.tx
import app.types.Item as AliasedItem

pub effect Db {
    fn beginTx() -> Result<Db, String>
        effects { suspends }
    fn save(it: AliasedItem) -> Result<Unit, String>
        effects { suspends }
}

pub struct MemTx {}
pub struct MemDb {}

impl Db for MemTx {
    fn beginTx(self) -> Result<MemTx, String> { return Ok(MemTx {}) }
    fn save(self, it: AliasedItem) -> Result<Unit, String> { return Ok(()) }
}

impl Db for MemDb {
    fn beginTx(self) -> Result<MemTx, String> { return Ok(MemTx {}) }
    fn save(self, it: AliasedItem) -> Result<Unit, String> { return Ok(()) }
}
`,
			},
		})
		if len(prog.Diagnostics) > 0 {
			t.Fatalf("expected 0 diagnostics, got:\n%s", diagSummary(prog.Diagnostics))
		}
	})
}

// -----------------------------------------------------------------------------
// Audit Wave 1 Regression Tests
// -----------------------------------------------------------------------------

func TestWave1CheckModuleAccessAndQualifiedTypePaths(t *testing.T) {
	m := newTestManifest()
	prog := ResolveProgram(m, []*FileInput{
		{
			RelPath: "src/domain/dom.sheer",
			Source:  "module app.dom\npub struct DomVal { pub x: Int32 }\n",
		},
		{
			RelPath: "src/workflow/wf.sheer",
			Source:  "module app.wf\npub struct WfVal { pub x: Int32 }\n",
		},
		{
			RelPath: "src/workflow/wf_test.sheer",
			Source:  "module app.wf_test\npub struct TestHelper { pub x: Int32 }\n",
		},
	})
	if len(prog.Diagnostics) > 0 {
		t.Fatalf("unexpected setup diagnostics:\n%s", diagSummary(prog.Diagnostics))
	}

	domMod := prog.moduleByPath["app.dom"]
	wfMod := prog.moduleByPath["app.wf"]
	span := cst.Span{Start: cst.Pos{Line: 1, Column: 1}, End: cst.Pos{Line: 1, Column: 1}}

	if target, diags := prog.CheckModuleAccess(wfMod, "app.wf_test", span); target == nil || !hasDiagCode(diags, "SHR-LAYER-TEST-IMPORT") {
		t.Errorf("prod -> test should emit SHR-LAYER-TEST-IMPORT, got target=%v diags=%v", target, diags)
	}
	if target, diags := prog.CheckModuleAccess(domMod, "does.not.exist", span); target != nil || len(diags) != 0 {
		t.Errorf("unknown module should return (nil, nil), got (%v, %v)", target, diags)
	}

	// Qualified type path bypassing import must enforce layer + visibility + test-import checks.
	t.Run("qualified type path enforces layer and private visibility", func(t *testing.T) {
		p2 := CheckFiles(m, []*FileInput{
			{
				RelPath: "src/domain/secret.sheer",
				Source:  "module app.secret\nstruct Hidden { x: Int32 }\n",
			},
			{
				RelPath: "src/workflow/wf.sheer",
				Source:  "module app.wf\npub struct Job { pub id: Int32 }\n",
			},
			{
				RelPath: "src/domain/use.sheer",
				Source: `module app.use
pub fn f(h: app.secret.Hidden, j: app.wf.Job) {}
`,
			},
		}, CheckOptions{})
		if !hasDiagCode(p2.Diagnostics, "SHR-RES-VIS-001") {
			t.Errorf("expected SHR-RES-VIS-001 for qualified private type, got:\n%s", diagSummary(p2.Diagnostics))
		}
		if !hasDiagCode(p2.Diagnostics, "SHR-LAYER-VIOLATION") {
			t.Errorf("expected SHR-LAYER-VIOLATION for qualified higher-layer type, got:\n%s", diagSummary(p2.Diagnostics))
		}
	})
}

func TestWave1LookupImplForTypeIsolationAndGenerics(t *testing.T) {
	m := newTestManifest()
	prog := ResolveProgram(m, []*FileInput{
		{
			RelPath: "src/domain/num.sheer",
			Source: `module app.num
pub interface Num {
    fn toInt(self) -> Int32
}
pub struct Box<T> {
    pub val: T,
}
impl Num for Box<Int32> {
    fn toInt(self) -> Int32 { return self.val }
}
impl Num for Box<String> {
    fn toInt(self) -> Int32 { return 0 }
}
`,
		},
		{
			RelPath: "src/domain/mock_test.sheer",
			Source: `module app.mock_test
import app.num.{Num, Box}
impl Num for Box<Bool> {
    fn toInt(self) -> Int32 { return 1 }
}
`,
		},
	})
	if len(prog.Diagnostics) > 0 {
		t.Fatalf("expected 0 diagnostics for distinct specialized impls, got:\n%s", diagSummary(prog.Diagnostics))
	}

	prodMod := prog.moduleByPath["app.num"]
	testMod := prog.moduleByPath["app.mock_test"]

	boxInt := &NamedType{Module: "app.num", Name: "Box", Kind: SymStruct, Args: []Type{TypeInt32}}
	boxStr := &NamedType{Module: "app.num", Name: "Box", Kind: SymStruct, Args: []Type{TypeString}}
	boxBool := &NamedType{Module: "app.num", Name: "Box", Kind: SymStruct, Args: []Type{TypeBool}}
	boxI64 := &NamedType{Module: "app.num", Name: "Box", Kind: SymStruct, Args: []Type{TypeInt64}}

	if rec := prog.LookupImplForType(prodMod, "app.num", "Num", boxInt); rec == nil || !rec.ForType.Equal(boxInt) {
		t.Errorf("expected Num impl for Box<Int32>, got %+v", rec)
	}
	if rec := prog.LookupImplForType(prodMod, "app.num", "Num", boxStr); rec == nil || !rec.ForType.Equal(boxStr) {
		t.Errorf("expected Num impl for Box<String>, got %+v", rec)
	}
	if rec := prog.LookupImplForType(prodMod, "app.num", "Num", boxI64); rec != nil {
		t.Errorf("expected nil for unimplemented Box<Int64>, got %+v", rec)
	}
	// Production code must NOT see test-file impl for Box<Bool>.
	if rec := prog.LookupImplForType(prodMod, "app.num", "Num", boxBool); rec != nil {
		t.Errorf("production module must not see *_test.sheer impl, got %+v", rec)
	}
	// Test code CAN see test-file impl for Box<Bool>.
	if rec := prog.LookupImplForType(testMod, "app.num", "Num", boxBool); rec == nil {
		t.Errorf("test module should see *_test.sheer impl for Box<Bool>")
	}

	// Consistent type-parameter matching on Pair<T, T>:
	pairRec := &ImplRecord{
		Module:  "app.num",
		Target:  &NamedType{Module: "app.num", Name: "Num", Kind: SymInterface},
		ForType: &NamedType{Module: "app.num", Name: "Pair", Kind: SymStruct, Args: []Type{&TypeParamType{Name: "T"}, &TypeParamType{Name: "T"}}},
	}
	prog.Impls = append(prog.Impls, pairRec)
	pairSame := &NamedType{Module: "app.num", Name: "Pair", Kind: SymStruct, Args: []Type{TypeInt32, TypeInt32}}
	pairDiff := &NamedType{Module: "app.num", Name: "Pair", Kind: SymStruct, Args: []Type{TypeInt32, TypeString}}
	if rec := prog.LookupImplForType(prodMod, "app.num", "Num", pairSame); rec != pairRec {
		t.Errorf("expected Pair<T, T> impl to match Pair<Int32, Int32>")
	}
	if rec := prog.LookupImplForType(prodMod, "app.num", "Num", pairDiff); rec != nil {
		t.Errorf("expected Pair<T, T> impl to reject Pair<Int32, String>, got %+v", rec)
	}

	// Duplicate specialized impl Box<Int32> must still emit SHR-IMPL-DUPLICATE.
	dupProg := ResolveProgram(m, []*FileInput{
		{
			RelPath: "src/domain/dup.sheer",
			Source: `module app.dup
pub interface Num { fn toInt(self) -> Int32 }
pub struct Box<T> { pub val: T }
impl Num for Box<Int32> { fn toInt(self) -> Int32 { return self.val } }
impl Num for Box<Int32> { fn toInt(self) -> Int32 { return 0 } }
`,
		},
	})
	if !hasDiagCode(dupProg.Diagnostics, "SHR-IMPL-DUPLICATE") {
		t.Errorf("expected SHR-IMPL-DUPLICATE for duplicate Box<Int32> impl, got:\n%s", diagSummary(dupProg.Diagnostics))
	}
}

func TestWave1ForbidExclusiveInInterfaceImpl(t *testing.T) {
	m := newTestManifest()
	prog := ResolveProgram(m, []*FileInput{
		{
			RelPath: "src/workflow/bump.sheer",
			Source: `module app.bump
pub interface Bump {
    fn bump(self) -> Int32
}
pub actor L() {
    state n: Int32 = 0
}
impl Bump for L {
    @exclusive
    fn bump(self) -> Int32 {
        self.n += 1
        return self.n
    }
}
`,
		},
	})
	if !hasDiagCode(prog.Diagnostics, "SHR-IFACE-IMPURE") {
		t.Fatalf("expected SHR-IFACE-IMPURE for @exclusive inside interface impl, got:\n%s", diagSummary(prog.Diagnostics))
	}
}

func TestWave1GenericStructMapInvalidEq(t *testing.T) {
	m := newTestManifest()
	prog := ResolveProgram(m, []*FileInput{
		{
			RelPath: "src/domain/box_eq.sheer",
			Source: `module app.box_eq
pub struct Box<T> {
    pub m: Map<T, Int32>,
}
pub fn g(b: Box<Float64>) -> Bool {
    return true
}
`,
		},
	})
	if !hasDiagCode(prog.Diagnostics, "SHR-TYPE-EQ-001") {
		t.Fatalf("expected SHR-TYPE-EQ-001 for Box<Float64> containing Map<T, Int32>, got:\n%s", diagSummary(prog.Diagnostics))
	}
}

func TestWave1ValueTypeAndConstCycles(t *testing.T) {
	m := newTestManifest()

	t.Run("direct struct self cycle", func(t *testing.T) {
		prog := ResolveProgram(m, []*FileInput{
			{
				RelPath: "src/domain/cyc1.sheer",
				Source:  "module app.cyc1\npub struct A { pub a: A }\n",
			},
		})
		if !hasDiagCode(prog.Diagnostics, "SHR-TYPE-CYCLE") {
			t.Fatalf("expected SHR-TYPE-CYCLE, got:\n%s", diagSummary(prog.Diagnostics))
		}
	})

	t.Run("mutual struct cycle", func(t *testing.T) {
		prog := ResolveProgram(m, []*FileInput{
			{
				RelPath: "src/domain/cyc2.sheer",
				Source: `module app.cyc2
pub struct A { pub b: B }
pub struct B { pub a: A }
`,
			},
		})
		if !hasDiagCode(prog.Diagnostics, "SHR-TYPE-CYCLE") {
			t.Fatalf("expected SHR-TYPE-CYCLE, got:\n%s", diagSummary(prog.Diagnostics))
		}
	})

	t.Run("indirect Option recursion is allowed", func(t *testing.T) {
		prog := ResolveProgram(m, []*FileInput{
			{
				RelPath: "src/domain/ok_node.sheer",
				Source:  "module app.ok_node\npub struct Node { pub val: Int32, pub next: Option<Node> }\n",
			},
		})
		if hasDiagCode(prog.Diagnostics, "SHR-TYPE-CYCLE") {
			t.Fatalf("did not expect SHR-TYPE-CYCLE for Option<Node>, got:\n%s", diagSummary(prog.Diagnostics))
		}
	})

	t.Run("mutual const cycle", func(t *testing.T) {
		prog := CheckFiles(m, []*FileInput{
			{
				RelPath: "src/domain/const_cyc.sheer",
				Source: `module app.const_cyc
pub const A: Int32 = B
pub const B: Int32 = A
`,
			},
		}, CheckOptions{})
		if !hasDiagCode(prog.Diagnostics, "SHR-CONST-CYCLE") {
			t.Fatalf("expected SHR-CONST-CYCLE, got:\n%s", diagSummary(prog.Diagnostics))
		}
	})

	t.Run("acyclic const dependency is allowed", func(t *testing.T) {
		prog := CheckFiles(m, []*FileInput{
			{
				RelPath: "src/domain/const_ok.sheer",
				Source: `module app.const_ok
pub const A: Int32 = 1
pub const B: Int32 = A + 2
`,
			},
		}, CheckOptions{})
		if hasDiagCode(prog.Diagnostics, "SHR-CONST-CYCLE") {
			t.Fatalf("did not expect SHR-CONST-CYCLE for acyclic consts, got:\n%s", diagSummary(prog.Diagnostics))
		}
	})
}

func TestWave1CheckDirNestedVendorAndPackagesScanned(t *testing.T) {
	tmp := t.TempDir()
	files := map[string]string{
		"sheer.toml": `[package]
name = "scan-test"
version = "0.0.1"
edition = "2026"

[layers.domain]
paths = ["src/domain/**"]
allow_std = ["std.text.*", "std.collections.*", "std.encoding.*"]
allow_effects = []

[layers.workflow]
paths = ["src/workflow/**"]
depends_on = ["domain"]
allow_std = ["std.text.*", "std.collections.*", "std.encoding.*", "std.time.clock.*", "std.random.*"]
allow_effects = ["suspends", "stateful", "self.*", "std.time.clock.*", "std.random.*"]
allow_actors = true

[layers.service]
paths = ["src/service/**"]
depends_on = ["domain", "workflow"]
allow_std = ["*"]
allow_deps = ["*"]
allow_effects = ["*"]
allow_actors = true
allow_main = true
public_boundary = true
`,
		// Nested vendor/ under src/domain MUST be scanned (contains illegal effect in domain!).
		"src/domain/vendor/bad.sheer": `module app.domain.vendor.bad
pub effect IllegalInDomain {
    fn boom() -> Int32
}
`,
		// Nested packages/ under src/service MUST be scanned (contains unknown type error!).
		"src/service/packages/bad.sheer": `module app.service.packages.bad
pub fn broken(x: NoSuchType) {}
`,
		// Top-level vendor/ SHOULD still be skipped.
		"vendor/ignored.sheer": `module vendor.ignored
pub fn ignored(x: AlsoMissing) {}
`,
		// Nested packages with their own sheer.toml MUST be skipped by single-package sir.CheckDir
		// (multi-package dependencies are loaded explicitly via internal/pkg).
		"packages/ext/sheer.toml":     "[package]\nname = \"ext\"\nversion = \"0.0.1\"\nedition = \"2026\"\n",
		"packages/ext/postgres.sheer": "module ext.postgres\npub struct PgPool { pub dsn: String }\n",
		"packages/other/sheer.toml":   "[package]\nname = \"other\"\nversion = \"0.0.1\"\nedition = \"2026\"\n",
		"packages/other/foo.sheer":    "module other.foo\npub struct Foo { pub n: Int32 }\n",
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

	if prog.moduleByPath["app.domain.vendor.bad"] == nil {
		t.Errorf("expected src/domain/vendor/bad.sheer to be scanned")
	}
	if prog.moduleByPath["app.service.packages.bad"] == nil {
		t.Errorf("expected src/service/packages/bad.sheer to be scanned")
	}
	if prog.moduleByPath["vendor.ignored"] != nil {
		t.Errorf("expected top-level vendor/ignored.sheer to be skipped")
	}
	if !hasDiagCode(prog.Diagnostics, "SHR-LAYER-VIOLATION") {
		t.Errorf("expected SHR-LAYER-VIOLATION from src/domain/vendor/bad.sheer, got:\n%s", diagSummary(prog.Diagnostics))
	}
	if !hasDiagCode(prog.Diagnostics, "SHR-RES-TYPE-001") {
		t.Errorf("expected SHR-RES-TYPE-001 from src/service/packages/bad.sheer, got:\n%s", diagSummary(prog.Diagnostics))
	}

	if prog.moduleByPath["ext.postgres"] != nil {
		t.Errorf("expected nested packages/ext/sheer.toml to be skipped by sir.CheckDir")
	}
	if prog.moduleByPath["other.foo"] != nil {
		t.Errorf("expected nested packages/other/sheer.toml to be skipped by sir.CheckDir")
	}
}

// -----------------------------------------------------------------------------
// Phase 2 Re-Audit Regression Tests (P1-1, P1-2, P2)
// -----------------------------------------------------------------------------

func TestPhase2ReAuditResolverFixes(t *testing.T) {
	m := newTestManifest()

	t.Run("P1-1_reject_user_module_std_and_std_subpath", func(t *testing.T) {
		prog := ResolveProgram(m, []*FileInput{
			{
				RelPath: "src/domain/evil.sheer",
				Source:  "module std.evil\npub fn boom() -> Int32 { return 1 }\n",
			},
			{
				RelPath: "src/domain/root_std.sheer",
				Source:  "module std\npub fn boom2() -> Int32 { return 2 }\n",
			},
			{
				RelPath:    "packages/evil/std_fake.sheer",
				Package:    "evil.std_fake",
				IsExternal: true,
				Source:     "module std.fake\npub struct X {}\n",
			},
		})
		if !hasDiagCode(prog.Diagnostics, "SHR-RES-STD-RESERVED") {
			t.Fatalf("expected SHR-RES-STD-RESERVED, got:\n%s", diagSummary(prog.Diagnostics))
		}
		if prog.moduleByPath["std.evil"] != nil || prog.moduleByPath["std"] != nil || prog.moduleByPath["std.fake"] != nil {
			t.Fatalf("reserved std modules must not be registered in ModuleByPath")
		}
	})

	t.Run("P1-1_check_module_access_unknown_std_fails_closed", func(t *testing.T) {
		prog := ResolveProgram(m, []*FileInput{
			{
				RelPath: "src/domain/dom.sheer",
				Source:  "module app.dom\npub fn ok() -> Int32 { return 1 }\n",
			},
		})
		domMod := prog.moduleByPath["app.dom"]
		if domMod == nil {
			t.Fatalf("missing app.dom")
		}
		target, diags := prog.CheckModuleAccess(domMod, "std.evil", cst.Span{})
		if target != nil || !hasDiagCode(diags, "SHR-LAYER-VIOLATION") {
			t.Fatalf("expected (nil, SHR-LAYER-VIOLATION) for unknown std.evil, got target=%v diags=%s", target, diagSummary(diags))
		}
	})

	t.Run("P1-2_const_cycle_via_string_interpolation", func(t *testing.T) {
		prog := CheckFiles(m, []*FileInput{
			{
				RelPath: "src/domain/interp_cyc.sheer",
				Source: `module app.interp_cyc
pub const A: String = "${B}"
pub const B: String = "${A}"
`,
			},
		}, CheckOptions{})
		if !hasDiagCode(prog.Diagnostics, "SHR-CONST-CYCLE") {
			t.Fatalf("expected SHR-CONST-CYCLE for string interpolation cycle, got:\n%s", diagSummary(prog.Diagnostics))
		}
	})

	t.Run("P1-2_const_cycle_via_function", func(t *testing.T) {
		prog := CheckFiles(m, []*FileInput{
			{
				RelPath: "src/domain/fn_cyc.sheer",
				Source: `module app.fn_cyc
pub const A: Int32 = g()
fn g() -> Int32 {
    return A
}
`,
			},
		}, CheckOptions{})
		if !hasDiagCode(prog.Diagnostics, "SHR-CONST-CYCLE") {
			t.Fatalf("expected SHR-CONST-CYCLE for function-mediated const cycle, got:\n%s", diagSummary(prog.Diagnostics))
		}
	})

	t.Run("P1-2_const_calling_recursive_fn_no_cycle", func(t *testing.T) {
		prog := CheckFiles(m, []*FileInput{
			{
				RelPath: "src/domain/fn_rec_ok.sheer",
				Source: `module app.fn_rec_ok
pub const X: Int32 = fact(5)
fn fact(n: Int32) -> Int32 {
    if n <= 1 {
        return 1
    } else {
        return n * fact(n - 1)
    }
}
`,
			},
		}, CheckOptions{})
		if len(prog.Diagnostics) != 0 {
			t.Fatalf("expected 0 diagnostics for acyclic recursive fn in const, got:\n%s", diagSummary(prog.Diagnostics))
		}
	})

	t.Run("P2_interface_mut_self_rejected", func(t *testing.T) {
		prog := ResolveProgram(m, []*FileInput{
			{
				RelPath: "src/domain/iface_mut.sheer",
				Source: `module app.iface_mut
pub interface MutBad {
    fn bump(mut self) -> Int32
}
`,
			},
		})
		if !hasDiagCode(prog.Diagnostics, "SHR-IFACE-IMPURE") {
			t.Fatalf("expected SHR-IFACE-IMPURE for mut self in interface, got:\n%s", diagSummary(prog.Diagnostics))
		}
	})

	t.Run("P2_impl_mut_self_mismatch_rejected", func(t *testing.T) {
		prog := ResolveProgram(m, []*FileInput{
			{
				RelPath: "src/domain/impl_mut.sheer",
				Source: `module app.impl_mut
pub interface Show {
    fn show(self) -> String
}
pub struct S {
    pub x: Int32,
}
impl Show for S {
    fn show(mut self) -> String {
        return "s"
    }
}
`,
			},
		})
		if !hasDiagCode(prog.Diagnostics, "SHR-IMPL-SIG") {
			t.Fatalf("expected SHR-IMPL-SIG for mut self mismatch in impl, got:\n%s", diagSummary(prog.Diagnostics))
		}
	})

	t.Run("P2_domain_fn_type_effects_rejected", func(t *testing.T) {
		for _, eff := range []string{"suspends", "stateful"} {
			prog := CheckFiles(m, []*FileInput{
				{
					RelPath: "src/domain/fn_eff.sheer",
					Source:  "module app.fn_eff\npub fn bad(g: fn() -> Unit effects { " + eff + " }) {}\n",
				},
			}, CheckOptions{})
			if !hasDiagCode(prog.Diagnostics, "SHR-LAYER-VIOLATION") {
				t.Fatalf("expected SHR-LAYER-VIOLATION for domain FnType with %s, got:\n%s", eff, diagSummary(prog.Diagnostics))
			}
		}
	})

	t.Run("P2_non_ext_external_actor_blocked_in_domain_allowed_in_workflow_with_allow_deps", func(t *testing.T) {
		extActor := &FileInput{
			RelPath:    "packages/thirdparty/counter.sheer",
			Package:    "thirdparty",
			IsExternal: true,
			Source: `module thirdparty.counter
pub actor Counter(init: Int32) {
    state n: Int32 = init
    @exclusive
    pub fn get(self) -> Int32 {
        return self.n
    }
}
`,
		}
		mWithDep, mDiags := ParseManifest("sheer.toml", `[package]
name = "testpkg"
version = "0.0.1"
edition = "2026"

[dependencies]
thirdparty = { path = "packages/thirdparty" }

[layers.domain]
paths = ["src/domain/**"]
allow_deps = ["thirdparty"]
allow_effects = []

[layers.workflow]
paths = ["src/workflow/**"]
depends_on = ["domain"]
allow_deps = ["thirdparty"]
allow_effects = ["stateful"]
allow_actors = true
`)
		if len(mDiags) > 0 {
			t.Fatalf("parse manifest failed: %s", diagSummary(mDiags))
		}
		domProg := CheckFiles(mWithDep, []*FileInput{
			extActor,
			{
				RelPath: "src/domain/use_ext_actor.sheer",
				Source: `module app.dom_actor
import thirdparty.counter.{Counter}
pub fn bad(c: Counter) {}
`,
			},
		}, CheckOptions{})
		if !hasDiagCode(domProg.Diagnostics, "SHR-LAYER-VIOLATION") {
			t.Fatalf("expected SHR-LAYER-VIOLATION when domain (allow_actors=false) imports external actor, got:\n%s", diagSummary(domProg.Diagnostics))
		}

		wfProg := CheckFiles(mWithDep, []*FileInput{
			extActor,
			{
				RelPath: "src/workflow/use_ext_actor.sheer",
				Source: `module app.wf_actor
import thirdparty.counter.{Counter}
pub fn ok(c: Counter) -> Int32
    effects { stateful }
{
    return c.get()
}
`,
			},
		}, CheckOptions{})
		if len(wfProg.Diagnostics) != 0 {
			t.Fatalf("expected 0 diagnostics when workflow (allow_actors=true, allow_deps=[thirdparty]) imports external actor, got:\n%s", diagSummary(wfProg.Diagnostics))
		}
	})

	t.Run("P1_B_const_cycle_via_value_method", func(t *testing.T) {
		prog := CheckFiles(m, []*FileInput{
			{
				RelPath: "src/domain/method_cyc.sheer",
				Source: `module app.method_cyc
pub struct Box {}
fn get(self: Box) -> Int32 {
    return A
}
pub const B0: Box = Box {}
pub const A: Int32 = B0.get()
`,
			},
		}, CheckOptions{})
		if !hasDiagCode(prog.Diagnostics, "SHR-CONST-CYCLE") {
			t.Fatalf("expected SHR-CONST-CYCLE for value-method const cycle, got:\n%s", diagSummary(prog.Diagnostics))
		}
	})

	t.Run("P1_B_const_cycle_via_interface_impl_generic_bound", func(t *testing.T) {
		prog := CheckFiles(m, []*FileInput{
			{
				RelPath: "src/domain/impl_cyc.sheer",
				Source: `module app.impl_cyc
pub interface Enc {
    fn enc(self) -> Int32
}
pub struct Box {}
impl Enc for Box {
    fn enc(self) -> Int32 {
        return A
    }
}
fn viaBound<T: Enc>(x: T) -> Int32 {
    return x.enc()
}
pub const A: Int32 = viaBound(Box {})
`,
			},
		}, CheckOptions{})
		if !hasDiagCode(prog.Diagnostics, "SHR-CONST-CYCLE") {
			t.Fatalf("expected SHR-CONST-CYCLE for interface-impl const cycle, got:\n%s", diagSummary(prog.Diagnostics))
		}
	})

	t.Run("P1_B_const_cycle_via_requires_clause", func(t *testing.T) {
		prog := CheckFiles(m, []*FileInput{
			{
				RelPath: "src/domain/req_cyc.sheer",
				Source: `module app.req_cyc
fn f() -> Int32
    requires A > 0
{
    return 1
}
pub const A: Int32 = f()
`,
			},
		}, CheckOptions{})
		if !hasDiagCode(prog.Diagnostics, "SHR-CONST-CYCLE") {
			t.Fatalf("expected SHR-CONST-CYCLE for requires-clause const cycle, got:\n%s", diagSummary(prog.Diagnostics))
		}
	})

	t.Run("P2_3_external_non_ext_wrapper_layer_propagation", func(t *testing.T) {
		extPg := &FileInput{
			RelPath:    "packages/ext/postgres.sheer",
			Package:    "ext.postgres",
			IsExternal: true,
			Source: `module ext.postgres
pub struct PgPool {}
`,
		}
		extWrap := &FileInput{
			RelPath:    "packages/thirdparty/pgwrap.sheer",
			Package:    "thirdparty.pgwrap",
			IsExternal: true,
			Source: `module thirdparty.pgwrap
import ext.postgres.{PgPool}
pub struct WrappedPool {
    pub inner: PgPool,
}
`,
		}
		extOuter := &FileInput{
			RelPath:    "packages/thirdparty/outer.sheer",
			Package:    "thirdparty.outer",
			IsExternal: true,
			Source: `module thirdparty.outer
import thirdparty.pgwrap.{WrappedPool}
pub struct OuterPool {
    pub w: WrappedPool,
}
`,
		}

		// Domain importing direct wrapper -> SHR-LAYER-VIOLATION
		domDirect := CheckFiles(m, []*FileInput{
			extPg,
			extWrap,
			{
				RelPath: "src/domain/bad_pg.sheer",
				Source: `module app.bad_pg
import thirdparty.pgwrap.{WrappedPool}
pub fn bad(p: WrappedPool) {}
`,
			},
		}, CheckOptions{})
		if !hasDiagCode(domDirect.Diagnostics, "SHR-LAYER-VIOLATION") {
			t.Fatalf("expected SHR-LAYER-VIOLATION when domain imports external wrapper over ext.postgres, got:\n%s", diagSummary(domDirect.Diagnostics))
		}

		// Domain importing transitive wrapper -> SHR-LAYER-VIOLATION
		domTrans := CheckFiles(m, []*FileInput{
			extPg,
			extWrap,
			extOuter,
			{
				RelPath: "src/domain/bad_pg2.sheer",
				Source: `module app.bad_pg2
import thirdparty.outer.{OuterPool}
pub fn bad(p: OuterPool) {}
`,
			},
		}, CheckOptions{})
		if !hasDiagCode(domTrans.Diagnostics, "SHR-LAYER-VIOLATION") {
			t.Fatalf("expected SHR-LAYER-VIOLATION when domain imports transitive external wrapper over ext.postgres, got:\n%s", diagSummary(domTrans.Diagnostics))
		}

		// Workflow importing wrapper over ext.postgres -> SHR-LAYER-VIOLATION
		wfProg := CheckFiles(m, []*FileInput{
			extPg,
			extWrap,
			{
				RelPath: "src/workflow/bad_pg.sheer",
				Source: `module app.wf_bad_pg
import thirdparty.pgwrap.{WrappedPool}
pub fn bad(p: WrappedPool) {}
`,
			},
		}, CheckOptions{})
		if !hasDiagCode(wfProg.Diagnostics, "SHR-LAYER-VIOLATION") {
			t.Fatalf("expected SHR-LAYER-VIOLATION when workflow imports external wrapper over ext.postgres, got:\n%s", diagSummary(wfProg.Diagnostics))
		}

		// Service importing wrapper over ext.postgres -> allowed (0 diagnostics)
		svcProg := CheckFiles(m, []*FileInput{
			extPg,
			extWrap,
			{
				RelPath: "src/service/ok_pg.sheer",
				Source: `module app.svc_ok_pg
import thirdparty.pgwrap.{WrappedPool}
pub fn ok(p: WrappedPool) {}
`,
			},
		}, CheckOptions{})
		if len(svcProg.Diagnostics) != 0 {
			t.Fatalf("expected 0 diagnostics when service imports external wrapper over ext.postgres, got:\n%s", diagSummary(svcProg.Diagnostics))
		}
	})
}
