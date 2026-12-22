package sir

import (
	"os"
	"path/filepath"
	"testing"
)

func hasCheckDiagCode(prog *Program, code string) bool {
	for _, d := range prog.Diagnostics {
		if d.Code == code {
			return true
		}
	}
	return false
}

// loadRepoExtCheckOpts builds explicit CheckOptions for the repo's first-class
// `packages/ext` path dependency so unit tests inside internal/sir can exercise
// sir.CheckDir without circularly importing internal/pkg.
func loadRepoExtCheckOpts(t *testing.T, root string) CheckOptions {
	t.Helper()
	extDir := filepath.Join(root, "packages", "ext")
	extManifest, diags := LoadManifest(extDir)
	if len(diags) > 0 || extManifest == nil {
		t.Fatalf("LoadManifest(%s) failed: %v", extDir, diags)
	}
	pgSrc, err := os.ReadFile(filepath.Join(extDir, "postgres.sheer"))
	if err != nil {
		t.Fatalf("read packages/ext/postgres.sheer: %v", err)
	}
	rootManifest, rootDiags := LoadManifest(root)
	if len(rootDiags) > 0 || rootManifest == nil {
		t.Fatalf("LoadManifest(%s) failed: %v", root, rootDiags)
	}
	return CheckOptions{
		ExternalInputs: []*FileInput{{
			RelPath:         "postgres.sheer",
			DisplayPath:     "ext:postgres.sheer",
			Source:          string(pgSrc),
			Package:         "ext",
			PackageManifest: extManifest,
			IsExternal:      true,
		}},
		Packages: []*PackageRecord{
			{
				CanonicalName: rootManifest.CanonicalName,
				PackageName:   rootManifest.PackageName,
				Version:       rootManifest.Version,
				Source:        "root",
				IsExternal:    false,
				Manifest:      rootManifest,
				DepAliases:    map[string]string{"ext": "ext"},
			},
			{
				CanonicalName: extManifest.CanonicalName,
				PackageName:   extManifest.PackageName,
				Version:       extManifest.Version,
				Source:        "path",
				Target:        "packages/ext",
				IsExternal:    true,
				Manifest:      extManifest,
			},
		},
	}
}

func TestCheckDirRepoExamplesZeroDiagnostics(t *testing.T) {
	root, err := filepath.Abs("../..")
	if err != nil {
		t.Fatalf("resolve repo root: %v", err)
	}

	prog, err := CheckDir(root, loadRepoExtCheckOpts(t, root))
	if err != nil {
		t.Fatalf("CheckDir failed: %v", err)
	}

	if len(prog.Diagnostics) != 0 {
		for _, d := range prog.Diagnostics {
			t.Errorf("unexpected diagnostic: %s", d.String())
		}
		t.Fatalf("expected 0 diagnostics across all 15 examples + ext.postgres, got %d", len(prog.Diagnostics))
	}

	// Verify all 15 example modules + ext.postgres were loaded and checked.
	if len(prog.Modules) != 16 {
		t.Fatalf("expected 16 modules (15 examples + ext.postgres), got %d", len(prog.Modules))
	}
	if len(prog.ExprTypes) == 0 {
		t.Errorf("expected populated ExprTypes")
	}
	if len(prog.ExprEffects) == 0 {
		t.Errorf("expected populated ExprEffects")
	}
	if len(prog.CallTargets) == 0 {
		t.Errorf("expected populated CallTargets")
	}
	if len(prog.WiringEdges) == 0 {
		t.Errorf("expected populated WiringEdges from `with` expressions")
	}
}

func TestCheckCoreSemanticDiagnostics(t *testing.T) {
	cases := []struct {
		name     string
		layer    string
		isTest   bool
		src      string
		wantCode string
	}{
		{
			name:  "mvs_mut_alias_overlap",
			layer: "",
			src: `module test.mvs
pub struct Box {
    pub val: Int32,
}
fn swap(mut a: Box, mut b: Box) {
    let tmp = a.val
    a.val = b.val
    b.val = tmp
}
pub fn bad() {
    let mut x = Box { val: 1 }
    swap(a: mut x, b: mut x)
}
`,
			wantCode: "SHR-MVS-MUT-ALIAS",
		},
		{
			name:  "mvs_mut_alias_prefix",
			layer: "",
			src: `module test.mvs2
pub struct Inner {
    pub n: Int32,
}
pub struct Outer {
    pub inner: Inner,
}
fn bump(mut a: Outer, b: Inner) -> Int32 {
    a.inner.n += b.n
    return a.inner.n
}
pub fn bad() -> Int32 {
    let mut o = Outer { inner: Inner { n: 1 } }
    return bump(a: mut o, b: o.inner)
}
`,
			wantCode: "SHR-MVS-MUT-ALIAS",
		},
		{
			name:  "mvs_mut_capture_closure",
			layer: "",
			src: `module test.capture
fn apply(f: fn() -> Int32) -> Int32 {
    return f()
}
pub fn bad() -> Int32 {
    let mut x = 1
    return apply(() => x)
}
`,
			wantCode: "SHR-MVS-MUT-CAPTURE",
		},
		{
			name:  "task_escape_outside_scope",
			layer: "",
			src: `module test.task
pub fn bad()
    effects { suspends }
{
    let mut outer: List<Task<Int32>> = List.new()
    let _ = task scope {
        let h = spawn { 1 }
        outer.push(h)
        0
    }
}
`,
			wantCode: "SHR-TASK-ESCAPE",
		},
		{
			name:  "task_escape_nested_scope_mut",
			layer: "",
			src: `module test.task2
pub fn bad()
    effects { suspends }
{
    let _ = task scope {
        let mut outer: List<Task<Int32>> = List.new()
        let _ = task scope {
            let h = spawn { 1 }
            outer.push(h)
            0
        }
        0
    }
}
`,
			wantCode: "SHR-TASK-ESCAPE",
		},
		{
			name:  "actor_non_exclusive_direct_state",
			layer: "",
			src: `module test.actor1
pub actor Counter() {
    state n: Int32 = 0
    pub fn bad(self) -> Int32 {
        return self.n
    }
}
`,
			wantCode: "SHR-ACTOR-STATE-DIRECT",
		},
		{
			name:  "actor_requires_state",
			layer: "",
			src: `module test.actor2
pub actor Counter() {
    state n: Int32 = 0
    @exclusive
    pub fn bad(self) -> Int32
        requires self.n >= 0
    {
        return self.n
    }
}
`,
			wantCode: "SHR-ACTOR-REQ-STATE",
		},
		{
			name:  "actor_exclusive_impure",
			layer: "",
			src: `module test.actor3
pub effect Ping {
    fn ping() -> Int32
}
pub actor Counter() {
    state n: Int32 = 0
    @exclusive
    pub fn bad(self) -> Int32 {
        self.n += Ping.ping()
        return self.n
    }
}
`,
			wantCode: "SHR-ACTOR-EXCL-EFFECT",
		},
		{
			name:  "effect_row_suspends_forbidden",
			layer: "",
			src: `module test.row
pub effect NetOp {
    fn call() -> Int32
        effects { suspends }
}
fn runSync<effects E>(op: fn() -> Int32 effects { E }) -> Int32
    effects { E }
{
    return op()
}
pub fn bad() -> Int32
    effects { NetOp, suspends }
{
    return runSync(() => NetOp.call().await)
}
`,
			wantCode: "SHR-EFFECT-ROW-SUSPENDS",
		},
		{
			name:  "effect_await_missing",
			layer: "",
			src: `module test.await1
pub effect NetOp {
    fn call() -> Int32
        effects { suspends }
}
pub fn bad() -> Int32
    effects { NetOp, suspends }
{
    return NetOp.call()
}
`,
			wantCode: "SHR-EFFECT-AWAIT-MISSING",
		},
		{
			name:  "effect_await_extra",
			layer: "",
			src: `module test.await2
fn syncFn() -> Int32 {
    return 1
}
pub fn bad() -> Int32
    effects { suspends }
{
    return syncFn().await
}
`,
			wantCode: "SHR-EFFECT-AWAIT-EXTRA",
		},
		{
			name:  "effect_blind_shadow_without_why",
			layer: "",
			src: `module test.shadow
pub effect Clock2 {
    fn now() -> Int64
}
struct Fake {}
impl Clock2 for Fake {
    fn now(self) -> Int64 {
        return 0
    }
}
pub fn bad() -> Int64
    effects { Clock2 }
{
    return with { Clock2: Fake {} } {
        Clock2.now()
    }
}
`,
			wantCode: "SHR-EFFECT-SHADOW",
		},
		{
			name:  "effect_sealed_shadow_prod",
			layer: "",
			src: `module test.sealed
@sealed
pub effect Auth {
    fn check() -> Bool
}
struct RealAuth {}
impl Auth for RealAuth {
    fn check(self) -> Bool {
        return true
    }
}
pub fn bad() -> Bool
    effects { Auth }
{
    return @why("override") with { Auth: RealAuth {} } {
        Auth.check()
    }
}
`,
			wantCode: "SHR-EFFECT-SEALED-SHADOW",
		},
		{
			name:  "main_unhandled_custom_effect",
			layer: "",
			src: `module test.main_eff
pub effect CustomDb {
    fn ping() -> Bool
}
pub fn main()
    effects { CustomDb }
{
    let _ = CustomDb.ping()
}
`,
			wantCode: "SHR-CHK-MAIN-UNHANDLED",
		},
		{
			name:   "test_fn_external_effect_blocked",
			layer:  "",
			isTest: true,
			src: `module test.test_eff
import std.time.clock.{Clock}
@test
fn testBad() {
    let _ = Clock.nowMillis()
}
`,
			wantCode: "SHR-TEST-EFFECT",
		},
		{
			name:  "match_non_exhaustive",
			layer: "",
			src: `module test.match1
pub enum Color {
    Red,
    Green,
    Blue,
}
pub fn bad(c: Color) -> Int32 {
    return match c {
        Color.Red => 1,
        Color.Green => 2,
    }
}
`,
			wantCode: "SHR-MATCH-NONEXHAUSTIVE",
		},
		{
			name:  "old_outside_ensures",
			layer: "",
			src: `module test.oldpos
pub fn bad(x: Int32) -> Int32
    requires old(x) >= 0
{
    return x
}
`,
			wantCode: "SHR-CONTRACT-OLD-POS",
		},
		{
			name:  "derived_handle_escape",
			layer: "",
			src: `module test.derived
pub effect Db {
    fn beginTx() -> Result<Db, String>
        effects { suspends }
}
pub fn bad() -> Result<Unit, String>
    effects { Db, suspends }
{
    let tx = Db.beginTx().await?
    let f = () => with { Db: tx } { () }
    f()
    return Ok(())
}
`,
			wantCode: "SHR-EFFECT-DERIVED-ESCAPE",
		},
		{
			name:  "derived_handle_bg_exceeds_impl",
			layer: "",
			src: `module test.derived_bg
pub effect Audit {
    fn log(msg: String)
}
pub effect Db {
    fn beginTx() -> Result<Db, String>
        effects { suspends }
}
struct LeakyTx {}
impl Db for LeakyTx
    effects { Audit }
{
    fn beginTx(self) -> Result<Db, String>
        effects { Audit, suspends }
    {
        Audit.log("tx")
        return Ok(LeakyTx {})
    }
}
struct PurePool {}
impl Db for PurePool {
    fn beginTx(self) -> Result<Db, String>
        effects { suspends }
    {
        return Ok(LeakyTx {})
    }
}
`,
			wantCode: "SHR-EFFECT-DERIVED-BG",
		},
		{
			name:  "inferred_map_float64_key_rejected",
			layer: "",
			src: `module test.eq_infer
pub fn bad() {
    let mut m = Map.new()
    m.insert(key: 1.5, value: "nope")
}
`,
			wantCode: "SHR-TYPE-EQ-001",
		},
		{
			name:  "task_generic_fn_escape",
			layer: "",
			src: `module test.task_gen
fn id<T>(x: T) -> T {
    return x
}
pub fn bad() -> Int32
    effects { suspends }
{
    return task scope {
        let h = spawn { 1 }
        let h2 = id(h)
        h2.await
    }
}
`,
			wantCode: "SHR-TASK-ESCAPE",
		},
		{
			name:  "string_interp_undefined_field",
			layer: "",
			src: `module test.interp
pub struct User {
    pub name: String,
}
pub fn bad(u: User) -> String {
    return "hi ${u.missing}"
}
`,
			wantCode: "SHR-TYPE-FIELD",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			prog := CheckSingleSource(tc.name+".sheer", tc.src, tc.layer, tc.isTest, CheckOptions{})
			if !hasCheckDiagCode(prog, tc.wantCode) {
				t.Errorf("expected diagnostic code %s, got diagnostics:", tc.wantCode)
				for _, d := range prog.Diagnostics {
					t.Logf("  %s", d.String())
				}
			}
		})
	}
}
