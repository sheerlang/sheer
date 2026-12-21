package sir

import (
	"path/filepath"
	"slices"
	"strings"
	"testing"
	"time"
)

func assertZeroDiagnostics(t *testing.T, prog *Program) {
	t.Helper()
	if len(prog.Diagnostics) != 0 {
		for _, d := range prog.Diagnostics {
			t.Errorf("unexpected diagnostic: %s", d.String())
		}
		t.Fatalf("expected 0 diagnostics, got %d", len(prog.Diagnostics))
	}
}

func assertHasDiagCode(t *testing.T, prog *Program, wantCode string) {
	t.Helper()
	for _, d := range prog.Diagnostics {
		if d.Code == wantCode {
			return
		}
	}
	t.Errorf("expected diagnostic code %s, got %d diagnostic(s):", wantCode, len(prog.Diagnostics))
	for _, d := range prog.Diagnostics {
		t.Logf("  %s", d.String())
	}
}

// -----------------------------------------------------------------------------
// 1. Determinism & Full Repo Verification
// -----------------------------------------------------------------------------

func TestSIRDeterminismAndFullRepo(t *testing.T) {
	root, err := filepath.Abs("../..")
	if err != nil {
		t.Fatalf("resolve repo root: %v", err)
	}

	prog1, err := CheckDir(root, CheckOptions{})
	if err != nil {
		t.Fatalf("CheckDir run 1 failed: %v", err)
	}
	prog2, err := CheckDir(root, CheckOptions{})
	if err != nil {
		t.Fatalf("CheckDir run 2 failed: %v", err)
	}

	assertZeroDiagnostics(t, prog1)
	assertZeroDiagnostics(t, prog2)

	if len(prog1.Modules) != 16 {
		t.Fatalf("expected 16 modules (15 examples + ext.postgres), got %d", len(prog1.Modules))
	}
	if len(prog2.Modules) != len(prog1.Modules) {
		t.Fatalf("module count mismatch across runs: %d vs %d", len(prog1.Modules), len(prog2.Modules))
	}

	modPaths1 := make([]string, len(prog1.Modules))
	modPaths2 := make([]string, len(prog2.Modules))
	for i := range prog1.Modules {
		modPaths1[i] = prog1.Modules[i].Path + "@" + prog1.Modules[i].FilePath
		modPaths2[i] = prog2.Modules[i].Path + "@" + prog2.Modules[i].FilePath
	}
	if !slices.Equal(modPaths1, modPaths2) {
		t.Fatalf("non-deterministic module order:\nrun1=%v\nrun2=%v", modPaths1, modPaths2)
	}

	if len(prog1.WiringEdges) == 0 {
		t.Fatalf("expected non-empty WiringEdges from repo examples")
	}
	if !slices.Equal(prog1.WiringEdges, prog2.WiringEdges) {
		t.Fatalf("non-deterministic WiringEdges:\nrun1=%+v\nrun2=%+v", prog1.WiringEdges, prog2.WiringEdges)
	}

	if len(prog1.ExprTypes) == 0 || len(prog1.ExprTypes) != len(prog2.ExprTypes) {
		t.Errorf("ExprTypes count mismatch or empty: %d vs %d", len(prog1.ExprTypes), len(prog2.ExprTypes))
	}
	if len(prog1.ExprEffects) == 0 || len(prog1.ExprEffects) != len(prog2.ExprEffects) {
		t.Errorf("ExprEffects count mismatch or empty: %d vs %d", len(prog1.ExprEffects), len(prog2.ExprEffects))
	}
	if len(prog1.CallTargets) == 0 || len(prog1.CallTargets) != len(prog2.CallTargets) {
		t.Errorf("CallTargets count mismatch or empty: %d vs %d", len(prog1.CallTargets), len(prog2.CallTargets))
	}

	hasWiringEdge := func(modPath, effName, handlerSubstr string, wantTest, wantDerived bool) bool {
		for _, e := range prog1.WiringEdges {
			if e.Module == modPath &&
				e.EffectName == effName &&
				strings.Contains(e.HandlerType, handlerSubstr) &&
				e.IsTestFile == wantTest &&
				e.IsDerived == wantDerived {
				return true
			}
		}
		return false
	}

	// 15_http_order_service.sheer: Db -> PgPool, Http -> HttpServer
	if !hasWiringEdge("examples.service.http_order_service", "Db", "PgPool", false, false) {
		t.Errorf("missing expected wiring edge: examples.service.http_order_service Db -> PgPool; edges=%+v", prog1.WiringEdges)
	}
	if !hasWiringEdge("examples.service.http_order_service", "Http", "HttpServer", false, false) {
		t.Errorf("missing expected wiring edge: examples.service.http_order_service Http -> HttpServer; edges=%+v", prog1.WiringEdges)
	}

	// 13_unit_tests_mocking_test.sheer: FixedClock, FakeClock, InMemoryDb
	if !hasWiringEdge("examples.workflow.unit_tests_mocking_test", "Clock", "FixedClock", true, false) {
		t.Errorf("missing expected wiring edge: 13_unit_tests_mocking_test Clock -> FixedClock")
	}
	if !hasWiringEdge("examples.workflow.unit_tests_mocking_test", "Clock", "FakeClock", true, false) {
		t.Errorf("missing expected wiring edge: 13_unit_tests_mocking_test Clock -> FakeClock")
	}
	if !hasWiringEdge("examples.workflow.unit_tests_mocking_test", "OrderStore", "InMemoryDb", true, false) {
		t.Errorf("missing expected wiring edge: 13_unit_tests_mocking_test OrderStore -> InMemoryDb")
	}

	// 09_tx_derivation_and_sealed.sheer: derived/Mode B handle edge
	if !hasWiringEdge("examples.workflow.tx_derivation_and_sealed", "Db", "Db", false, true) {
		t.Errorf("missing expected derived/Mode B wiring edge in 09_tx_derivation_and_sealed")
	}
}

// -----------------------------------------------------------------------------
// 2. 3-Layer Architecture Negative Tests
// -----------------------------------------------------------------------------

func TestSIRThreeLayerArchitecture(t *testing.T) {
	extPg := &FileInput{
		RelPath:    "packages/ext/postgres.sheer",
		Package:    "ext",
		IsExternal: true,
		Source: `module ext.postgres
pub struct PgPool {}
`,
	}

	singleCases := []struct {
		name     string
		layer    Layer
		src      string
		wantCode string
	}{
		{
			name:  "domain_with_expr_forbidden",
			layer: LayerDomain,
			src: `module test.dom.with_expr
pub fn bad() -> Int32 {
    return with {} { 1 }
}
`,
			wantCode: "SHR-LAYER-VIOLATION",
		},
		{
			name:  "domain_task_scope_forbidden",
			layer: LayerDomain,
			src: `module test.dom.task_scope
pub fn bad() -> Int32 {
    return task scope { 1 }
}
`,
			wantCode: "SHR-LAYER-VIOLATION",
		},
		{
			name:  "domain_spawn_forbidden",
			layer: LayerDomain,
			src: `module test.dom.spawn_expr
pub fn bad() {
    let _ = spawn { 1 }
}
`,
			wantCode: "SHR-LAYER-VIOLATION",
		},
		{
			name:  "domain_await_forbidden",
			layer: LayerDomain,
			src: `module test.dom.await_expr
fn pureVal() -> Int32 {
    return 1
}
pub fn bad() -> Int32 {
    return pureVal().await
}
`,
			wantCode: "SHR-LAYER-VIOLATION",
		},
		{
			name:  "domain_effect_decl_forbidden",
			layer: LayerDomain,
			src: `module test.dom.eff_decl
pub effect Store {
    fn get() -> Int32
}
`,
			wantCode: "SHR-LAYER-VIOLATION",
		},
		{
			name:  "domain_actor_decl_forbidden",
			layer: LayerDomain,
			src: `module test.dom.actor_decl
pub actor Counter() {
    state n: Int32 = 0
}
`,
			wantCode: "SHR-LAYER-VIOLATION",
		},
		{
			name:  "domain_import_std_time_clock",
			layer: LayerDomain,
			src: `module test.dom.imp_clock
import std.time.clock.{Clock}
pub fn f() -> Int32 { return 1 }
`,
			wantCode: "SHR-LAYER-VIOLATION",
		},
		{
			name:  "domain_import_std_random",
			layer: LayerDomain,
			src: `module test.dom.imp_random
import std.random.{Random}
pub fn f() -> Int32 { return 1 }
`,
			wantCode: "SHR-LAYER-VIOLATION",
		},
		{
			name:  "domain_import_std_os_env",
			layer: LayerDomain,
			src: `module test.dom.imp_env
import std.os.env.{Env}
pub fn f() -> Int32 { return 1 }
`,
			wantCode: "SHR-LAYER-VIOLATION",
		},
		{
			name:  "domain_import_std_os_io",
			layer: LayerDomain,
			src: `module test.dom.imp_io
import std.os.io.{Stdio}
pub fn f() -> Int32 { return 1 }
`,
			wantCode: "SHR-LAYER-VIOLATION",
		},
		{
			name:  "domain_import_std_os_fs",
			layer: LayerDomain,
			src: `module test.dom.imp_fs
import std.os.fs.{Fs}
pub fn f() -> Int32 { return 1 }
`,
			wantCode: "SHR-LAYER-VIOLATION",
		},
		{
			name:  "domain_import_std_os_net",
			layer: LayerDomain,
			src: `module test.dom.imp_net
import std.os.net.{Net}
pub fn f() -> Int32 { return 1 }
`,
			wantCode: "SHR-LAYER-VIOLATION",
		},
		{
			name:  "domain_import_ext_postgres",
			layer: LayerDomain,
			src: `module test.dom.imp_ext
import ext.postgres.{PgPool}
pub fn f() -> Int32 { return 1 }
`,
			wantCode: "SHR-LAYER-VIOLATION",
		},
		{
			name:  "workflow_import_std_os_env",
			layer: LayerWorkflow,
			src: `module test.wf.imp_env
import std.os.env.{Env}
pub fn f() -> Int32 { return 1 }
`,
			wantCode: "SHR-LAYER-VIOLATION",
		},
		{
			name:  "workflow_import_std_os_fs",
			layer: LayerWorkflow,
			src: `module test.wf.imp_fs
import std.os.fs.{Fs}
pub fn f() -> Int32 { return 1 }
`,
			wantCode: "SHR-LAYER-VIOLATION",
		},
		{
			name:  "workflow_import_std_os_net",
			layer: LayerWorkflow,
			src: `module test.wf.imp_net
import std.os.net.{Net}
pub fn f() -> Int32 { return 1 }
`,
			wantCode: "SHR-LAYER-VIOLATION",
		},
		{
			name:  "workflow_import_std_net_http",
			layer: LayerWorkflow,
			src: `module test.wf.imp_http
import std.net.http.{Http}
pub fn f() -> Int32 { return 1 }
`,
			wantCode: "SHR-LAYER-VIOLATION",
		},
		{
			name:  "workflow_import_ext_postgres",
			layer: LayerWorkflow,
			src: `module test.wf.imp_ext
import ext.postgres.{PgPool}
pub fn f() -> Int32 { return 1 }
`,
			wantCode: "SHR-LAYER-VIOLATION",
		},
		{
			name:  "workflow_pub_fn_main_forbidden",
			layer: LayerWorkflow,
			src: `module test.wf.main_fn
pub fn main() {
}
`,
			wantCode: "SHR-LAYER-VIOLATION",
		},
	}

	for _, tc := range singleCases {
		t.Run(tc.name, func(t *testing.T) {
			prog := CheckSingleSource(tc.name+".sheer", tc.src, tc.layer, false, CheckOptions{
				ExternalInputs: []*FileInput{extPg},
			})
			assertHasDiagCode(t, prog, tc.wantCode)
		})
	}

	t.Run("domain_imports_workflow", func(t *testing.T) {
		inputs := []*FileInput{
			{
				RelPath: "src/workflow/wf.sheer",
				Layer:   LayerWorkflow,
				Source: `module app.workflow.wf
pub fn helper() -> Int32 { return 1 }
`,
			},
			{
				RelPath: "src/domain/dom.sheer",
				Layer:   LayerDomain,
				Source: `module app.domain.dom
import app.workflow.wf.{helper}
pub fn bad() -> Int32 { return helper() }
`,
			},
		}
		prog := CheckFiles(nil, inputs, CheckOptions{})
		assertHasDiagCode(t, prog, "SHR-LAYER-VIOLATION")
	})

	t.Run("workflow_imports_service", func(t *testing.T) {
		inputs := []*FileInput{
			{
				RelPath: "src/service/svc.sheer",
				Layer:   LayerService,
				Source: `module app.service.svc
pub fn helper() -> Int32 { return 1 }
`,
			},
			{
				RelPath: "src/workflow/wf.sheer",
				Layer:   LayerWorkflow,
				Source: `module app.workflow.wf
import app.service.svc.{helper}
pub fn bad() -> Int32 { return helper() }
`,
			},
		}
		prog := CheckFiles(nil, inputs, CheckOptions{})
		assertHasDiagCode(t, prog, "SHR-LAYER-VIOLATION")
	})

	t.Run("production_imports_test_module", func(t *testing.T) {
		inputs := []*FileInput{
			{
				RelPath:    "src/workflow/mock_test.sheer",
				Layer:      LayerWorkflow,
				IsTestFile: true,
				Source: `module app.workflow.mock_test
pub fn fakeValue() -> Int32 { return 42 }
`,
			},
			{
				RelPath: "src/workflow/prod.sheer",
				Layer:   LayerWorkflow,
				Source: `module app.workflow.prod
import app.workflow.mock_test.{fakeValue}
pub fn bad() -> Int32 { return fakeValue() }
`,
			},
		}
		prog := CheckFiles(nil, inputs, CheckOptions{})
		assertHasDiagCode(t, prog, "SHR-LAYER-TEST-IMPORT")
	})

	t.Run("manifest_unclassified_file", func(t *testing.T) {
		manifest := &Manifest{
			PackageName: "demo",
			Layers: LayerConfig{
				Domain:   []string{"src/domain/**"},
				Workflow: []string{"src/workflow/**"},
				Service:  []string{"src/service/**"},
			},
		}
		inputs := []*FileInput{
			{
				RelPath: "orphan/stray.sheer",
				Source: `module demo.stray
pub fn f() -> Int32 { return 1 }
`,
			},
		}
		prog := CheckFiles(manifest, inputs, CheckOptions{})
		assertHasDiagCode(t, prog, "SHR-MANIFEST-LAYER")
	})

	t.Run("manifest_overlapping_layer_globs", func(t *testing.T) {
		manifest := &Manifest{
			PackageName: "demo",
			Layers: LayerConfig{
				Domain:   []string{"src/domain/**", "src/shared/**"},
				Workflow: []string{"src/workflow/**", "src/shared/**"},
				Service:  []string{"src/service/**"},
			},
		}
		inputs := []*FileInput{
			{
				RelPath: "src/shared/ambiguous.sheer",
				Source: `module demo.shared.ambiguous
pub fn f() -> Int32 { return 1 }
`,
			},
		}
		prog := CheckFiles(manifest, inputs, CheckOptions{})
		assertHasDiagCode(t, prog, "SHR-MANIFEST-LAYER")
	})
}

// -----------------------------------------------------------------------------
// 3. MVS, Disjoint `mut`, and Immutable Capture
// -----------------------------------------------------------------------------

func TestSIRMVSDisjointMutAndCapture(t *testing.T) {
	negCases := []struct {
		name     string
		layer    Layer
		src      string
		wantCode string
	}{
		{
			name:  "swap_same_var_mut_alias",
			layer: LayerDomain,
			src: `module test.mvs.swap_same
pub struct Acc {
    pub bal: Int32,
}
fn swap(mut from: Acc, mut to: Acc) {
    let tmp = from.bal
    from.bal = to.bal
    to.bal = tmp
}
pub fn bad() {
    let mut x = Acc { bal: 10 }
    swap(from: mut x, to: mut x)
}
`,
			wantCode: "SHR-MVS-MUT-ALIAS",
		},
		{
			name:  "mut_parent_and_child_field_alias",
			layer: LayerDomain,
			src: `module test.mvs.parent_child
pub struct Inner {
    pub n: Int32,
}
pub struct Outer {
    pub f: Inner,
}
fn f(mut a: Outer, b: Inner) -> Int32 {
    a.f.n += b.n
    return a.f.n
}
pub fn bad() -> Int32 {
    let mut x = Outer { f: Inner { n: 1 } }
    return f(a: mut x, b: x.f)
}
`,
			wantCode: "SHR-MVS-MUT-ALIAS",
		},
		{
			name:  "mut_child_field_and_parent_alias",
			layer: LayerDomain,
			src: `module test.mvs.child_parent
pub struct Inner {
    pub n: Int32,
}
pub struct Outer {
    pub f: Inner,
}
fn f(mut a: Inner, b: Outer) -> Int32 {
    a.n += b.f.n
    return a.n
}
pub fn bad() -> Int32 {
    let mut x = Outer { f: Inner { n: 1 } }
    return f(a: mut x.f, b: x)
}
`,
			wantCode: "SHR-MVS-MUT-ALIAS",
		},
		{
			name:  "mut_self_receiver_aliases_arg",
			layer: LayerDomain,
			src: `module test.mvs.recv_alias
pub struct Bag {
    pub count: Int32,
}
pub fn append(mut self: Bag, other: Bag) {
    self.count += other.count
}
pub fn bad() {
    let mut items = Bag { count: 3 }
    items.append(items)
}
`,
			wantCode: "SHR-MVS-MUT-ALIAS",
		},
		{
			name:  "pass_immutable_let_to_mut_param",
			layer: LayerDomain,
			src: `module test.mvs.imm_param
fn inc(mut x: Int32) {
    x += 1
}
pub fn bad() {
    let x = 1
    inc(mut x)
}
`,
			wantCode: "SHR-MVS-IMMUTABLE",
		},
		{
			name:  "call_mut_self_on_immutable_list",
			layer: LayerDomain,
			src: `module test.mvs.imm_list_push
pub fn bad() {
    let items: List<Int32> = [1, 2]
    items.push(3)
}
`,
			wantCode: "SHR-MVS-IMMUTABLE",
		},
		{
			name:  "mutate_immutable_let_binding",
			layer: LayerDomain,
			src: `module test.mvs.imm_assign
pub fn bad() -> Int32 {
    let x = 1
    x = 2
    return x
}
`,
			wantCode: "SHR-MVS-IMMUTABLE",
		},
		{
			name:  "call_mut_arg_for_non_mut_param",
			layer: LayerDomain,
			src: `module test.mvs.extra_mut_arg
fn f(a: Int32, b: Int32) -> Int32 {
    return a + b
}
pub fn bad() -> Int32 {
    let mut x = 1
    return f(a: mut x, b: 1)
}
`,
			wantCode: "SHR-MVS-MUT-ARG",
		},
		{
			name:  "call_non_mut_arg_for_mut_param",
			layer: LayerDomain,
			src: `module test.mvs.missing_mut_arg
fn f(mut a: Int32, b: Int32) -> Int32 {
    a += b
    return a
}
pub fn bad() -> Int32 {
    let mut x = 1
    return f(a: x, b: 1)
}
`,
			wantCode: "SHR-MVS-MUT-ARG",
		},
		{
			name:  "capture_let_mut_in_closure",
			layer: LayerDomain,
			src: `module test.mvs.cap_closure
fn run(f: fn() -> Int32) -> Int32 {
    return f()
}
pub fn bad() -> Int32 {
    let mut count = 0
    return run(() => count)
}
`,
			wantCode: "SHR-MVS-MUT-CAPTURE",
		},
		{
			name:  "capture_let_mut_in_spawn",
			layer: LayerWorkflow,
			src: `module test.mvs.cap_spawn
pub fn bad() -> Int32
    effects { suspends }
{
    let mut count = 0
    return task scope {
        let t = spawn { count }
        t.await
    }
}
`,
			wantCode: "SHR-MVS-MUT-CAPTURE",
		},
		{
			name:  "capture_mut_param_in_closure",
			layer: LayerDomain,
			src: `module test.mvs.cap_mut_param_closure
fn run(f: fn() -> Int32) -> Int32 {
    return f()
}
pub fn bad(mut count: Int32) -> Int32 {
    return run(() => count)
}
`,
			wantCode: "SHR-MVS-MUT-CAPTURE",
		},
		{
			name:  "capture_mut_param_in_spawn",
			layer: LayerWorkflow,
			src: `module test.mvs.cap_mut_param_spawn
pub fn bad(mut count: Int32) -> Int32
    effects { suspends }
{
    return task scope {
        let t = spawn { count }
        t.await
    }
}
`,
			wantCode: "SHR-MVS-MUT-CAPTURE",
		},
	}

	for _, tc := range negCases {
		t.Run(tc.name, func(t *testing.T) {
			prog := CheckSingleSource(tc.name+".sheer", tc.src, tc.layer, false, CheckOptions{})
			assertHasDiagCode(t, prog, tc.wantCode)
		})
	}

	t.Run("positive_disjoint_sibling_fields", func(t *testing.T) {
		src := `module test.mvs.sibling_ok
pub struct Pair {
    pub a: Int32,
    pub b: Int32,
}
fn swapInts(mut a: Int32, mut b: Int32) {
    let tmp = a
    a = b
    b = tmp
}
pub fn ok() -> Int32 {
    let mut x = Pair { a: 1, b: 2 }
    swapInts(a: mut x.a, b: mut x.b)
    return x.a + x.b
}
`
		prog := CheckSingleSource("sibling_ok.sheer", src, LayerDomain, false, CheckOptions{})
		assertZeroDiagnostics(t, prog)
	})

	t.Run("positive_immutable_snapshot_capture", func(t *testing.T) {
		src := `module test.mvs.snap_ok
fn run(f: fn() -> Int32) -> Int32 {
    return f()
}
pub fn ok() -> Int32
    effects { suspends }
{
    let mut count = 10
    count += 5
    let snap = count
    let f = () => snap
    let a = run(f)
    let b = task scope {
        let t = spawn { snap }
        t.await
    }
    return a + b
}
`
		prog := CheckSingleSource("snap_ok.sheer", src, LayerWorkflow, false, CheckOptions{})
		assertZeroDiagnostics(t, prog)
	})
}

// -----------------------------------------------------------------------------
// 4. `Task<T>` Non-Escape
// -----------------------------------------------------------------------------

func TestSIRTaskNonEscape(t *testing.T) {
	negCases := []struct {
		name string
		src  string
	}{
		{
			name: "task_in_struct_field",
			src: `module test.task.struct_field
pub struct Holder {
    pub t: Task<Int32>,
}
`,
		},
		{
			name: "task_in_enum_variant",
			src: `module test.task.enum_variant
pub enum State {
    Running(Task<Int32>),
    Done,
}
`,
		},
		{
			name: "task_in_type_wrapper",
			src: `module test.task.type_wrapper
pub type WrappedTask(Task<Int32>)
`,
		},
		{
			name: "task_in_fn_param",
			src: `module test.task.fn_param
pub fn bad(t: Task<Int32>) -> Int32
    effects { suspends }
{
    return t.await
}
`,
		},
		{
			name: "task_in_fn_return",
			src: `module test.task.fn_return
pub fn bad() -> Task<Int32>
    effects { suspends }
{
    return spawn { 1 }
}
`,
		},
		{
			name: "task_in_actor_state",
			src: `module test.task.actor_state
pub actor BadActor() {
    state pending: Option<Task<Int32>> = None
}
`,
		},
		{
			name: "task_list_declared_outside_task_scope",
			src: `module test.task.outside_scope
pub fn bad()
    effects { suspends }
{
    let t: List<Task<Int32>> = List.new()
    let _ = t.len()
}
`,
		},
		{
			name: "return_task_directly_from_task_scope",
			src: `module test.task.return_from_scope
pub fn bad()
    effects { suspends }
{
    let _ = task scope {
        spawn { 1 }
    }
}
`,
		},
		{
			name: "return_task_list_from_task_scope",
			src: `module test.task.return_list_from_scope
pub fn bad()
    effects { suspends }
{
    let _ = task scope {
        let mut tasks: List<Task<Int32>> = List.new()
        tasks.push(spawn { 1 })
        tasks
    }
}
`,
		},
		{
			name: "capture_task_in_closure_inside_scope",
			src: `module test.task.capture_closure
pub fn bad() -> Int32
    effects { suspends }
{
    return task scope {
        let t = spawn { 1 }
        let f = () => t.await
        f().await
    }
}
`,
		},
		{
			name: "mutate_outer_scope_task_list_in_nested_scope",
			src: `module test.task.nested_scope_mut
pub fn bad() -> Int32
    effects { suspends }
{
    return task scope {
        let mut tasks: List<Task<Int32>> = List.new()
        let _ = task scope {
            tasks.push(spawn { 1 })
            0
        }
        0
    }
}
`,
		},
	}

	for _, tc := range negCases {
		t.Run(tc.name, func(t *testing.T) {
			prog := CheckSingleSource(tc.name+".sheer", tc.src, LayerWorkflow, false, CheckOptions{})
			assertHasDiagCode(t, prog, "SHR-TASK-ESCAPE")
		})
	}

	t.Run("positive_scoped_task_list_awaited_in_scope", func(t *testing.T) {
		src := `module test.task.scoped_ok
pub fn sumTwo() -> Int32
    effects { suspends }
{
    return task scope {
        let mut tasks: List<Task<Int32>> = List.new()
        tasks.push(spawn { 20 })
        tasks.push(spawn { 22 })
        let mut total = 0
        for h in tasks {
            total += h.await
        }
        total
    }
}
`
		prog := CheckSingleSource("scoped_ok.sheer", src, LayerWorkflow, false, CheckOptions{})
		assertZeroDiagnostics(t, prog)
	})
}

// -----------------------------------------------------------------------------
// 5. Effects, `with`, `uses`, Derived Handles, Shadowing, `@sealed`, `<effects E>`, `.await`, `main()`, `@test`
// -----------------------------------------------------------------------------

func TestSIREffectsWithUsesDerivedShadowSealed(t *testing.T) {
	negCases := []struct {
		name     string
		layer    Layer
		isTest   bool
		src      string
		wantCode string
	}{
		{
			name:  "missing_await_on_suspending_call",
			layer: LayerWorkflow,
			src: `module test.eff.await_missing
pub effect Gateway {
    fn fetch() -> Int32
        effects { suspends }
}
pub fn bad() -> Int32
    effects { Gateway, suspends }
{
    return Gateway.fetch()
}
`,
			wantCode: "SHR-EFFECT-AWAIT-MISSING",
		},
		{
			name:  "extra_await_on_pure_call",
			layer: LayerWorkflow,
			src: `module test.eff.await_extra_call
fn pureFn() -> Int32 { return 7 }
pub fn bad() -> Int32
    effects { suspends }
{
    return pureFn().await
}
`,
			wantCode: "SHR-EFFECT-AWAIT-EXTRA",
		},
		{
			name:  "extra_await_on_pure_call_with_awaited_arg",
			layer: LayerWorkflow,
			src: `module test.eff.await_extra_wrapped_arg
pub effect Gateway {
    fn fetch() -> Int32
        effects { suspends }
}
fn pureWrap(x: Int32) -> Int32 { return x + 1 }
pub fn bad() -> Int32
    effects { Gateway, suspends }
{
    return pureWrap(Gateway.fetch().await).await
}
`,
			wantCode: "SHR-EFFECT-AWAIT-EXTRA",
		},
		{
			name:  "extra_await_on_non_task_value",
			layer: LayerWorkflow,
			src: `module test.eff.await_extra_val
pub fn bad(x: Int32) -> Int32
    effects { suspends }
{
    return x.await
}
`,
			wantCode: "SHR-EFFECT-AWAIT-EXTRA",
		},
		{
			name:  "with_non_impl_handler",
			layer: LayerWorkflow,
			src: `module test.eff.no_impl
pub effect Db {
    fn ping() -> Bool
}
struct NonDbStruct {}
pub fn bad() -> Bool {
    return with { Db: NonDbStruct {} } {
        Db.ping()
    }
}
`,
			wantCode: "SHR-EFFECT-NO-IMPL",
		},
		{
			name:  "blind_shadow_active_fn_effect_without_why",
			layer: LayerWorkflow,
			src: `module test.eff.shadow_fn
import std.time.clock.{Clock}
struct FakeClock {}
impl Clock for FakeClock {
    fn nowMillis(self) -> Int64 { return 0 }
}
pub fn bad() -> Int64
    effects { Clock }
{
    return with { Clock: FakeClock {} } {
        Clock.nowMillis()
    }
}
`,
			wantCode: "SHR-EFFECT-SHADOW",
		},
		{
			name:  "blind_shadow_nested_with_without_why",
			layer: LayerWorkflow,
			src: `module test.eff.shadow_nested
import std.time.clock.{Clock}
struct ClockA {}
impl Clock for ClockA {
    fn nowMillis(self) -> Int64 { return 1 }
}
struct ClockB {}
impl Clock for ClockB {
    fn nowMillis(self) -> Int64 { return 2 }
}
pub fn bad() -> Int64 {
    return with { Clock: ClockA {} } {
        with { Clock: ClockB {} } {
            Clock.nowMillis()
        }
    }
}
`,
			wantCode: "SHR-EFFECT-SHADOW",
		},
		{
			name:  "inner_with_does_not_erase_uses_tx",
			layer: LayerWorkflow,
			src: `module test.eff.uses_tx_not_erased
pub effect Db {
    fn commit() -> Result<Unit, String>
        effects { suspends }
}
struct DummyDb {}
impl Db for DummyDb {
    fn commit(self) -> Result<Unit, String> {
        return Ok(())
    }
}
pub fn bad(tx: Db) -> Result<Unit, String>
    effects { suspends }
{
    return with { Db: DummyDb {} } {
        tx.commit().await
    }
}
`,
			wantCode: "SHR-EFFECT-UNDECLARED",
		},
		{
			name:  "inner_with_does_not_erase_uses_src_direct",
			layer: LayerWorkflow,
			src: `module test.eff.uses_src_not_erased
pub effect Db {
    fn load() -> Result<Int32, String>
        effects { suspends }
}
struct DummyDb {}
impl Db for DummyDb {
    fn load(self) -> Result<Int32, String> {
        return Ok(0)
    }
}
pub fn bad(src: Db) -> Result<Int32, String>
    effects { suspends }
{
    return with { Db: DummyDb {} } {
        src.load().await
    }
}
`,
			wantCode: "SHR-EFFECT-UNDECLARED",
		},
		{
			name:  "inner_with_does_not_erase_uses_src_rebound",
			layer: LayerWorkflow,
			src: `module test.eff.uses_src_rebound
pub effect Db {
    fn load() -> Result<Int32, String>
        effects { suspends }
}
struct DummyDb {}
impl Db for DummyDb {
    fn load(self) -> Result<Int32, String> {
        return Ok(0)
    }
}
pub fn bad(src: Db) -> Result<Int32, String>
    effects { suspends }
{
    return with { Db: DummyDb {} } {
        with { Db: src } {
            Db.load().await
        }
    }
}
`,
			wantCode: "SHR-EFFECT-UNDECLARED",
		},
		{
			name:  "derived_handle_let_mut_forbidden",
			layer: LayerWorkflow,
			src: `module test.eff.derived_mut
pub effect Db {
    fn beginTx() -> Result<Db, String>
        effects { suspends }
    fn commit() -> Result<Unit, String>
        effects { suspends }
}
pub fn bad() -> Result<Unit, String>
    effects { Db, suspends }
{
    let mut tx = Db.beginTx().await?
    return tx.commit().await
}
`,
			wantCode: "SHR-EFFECT-DERIVED-MUT",
		},
		{
			name:  "derived_handle_escape_return",
			layer: LayerWorkflow,
			src: `module test.eff.derived_escape_ret
pub effect Db {
    fn beginTx() -> Result<Db, String>
        effects { suspends }
}
pub fn bad() -> Result<Db, String>
    effects { Db, suspends }
{
    let tx = Db.beginTx().await?
    return Ok(tx)
}
`,
			wantCode: "SHR-EFFECT-DERIVED-ESCAPE",
		},
		{
			name:  "derived_handle_escape_closure_capture",
			layer: LayerWorkflow,
			src: `module test.eff.derived_escape_closure
pub effect Db {
    fn beginTx() -> Result<Db, String>
        effects { suspends }
    fn commit() -> Result<Unit, String>
        effects { suspends }
}
pub fn bad() -> Result<Unit, String>
    effects { Db, suspends }
{
    let tx = Db.beginTx().await?
    let f = () => tx.commit().await
    return f().await
}
`,
			wantCode: "SHR-EFFECT-DERIVED-ESCAPE",
		},
		{
			name:  "sealed_shadow_prod_even_with_why",
			layer: LayerWorkflow,
			src: `module test.eff.sealed_shadow
@sealed
pub effect Auth {
    fn check() -> Bool
}
struct RealAuth {}
impl Auth for RealAuth {
    fn check(self) -> Bool { return true }
}
pub fn bad() -> Bool
    effects { Auth }
{
    return @why("attempt override") with { Auth: RealAuth {} } {
        Auth.check()
    }
}
`,
			wantCode: "SHR-EFFECT-SEALED-SHADOW",
		},
		{
			name:  "row_poly_suspends_closure_rejected",
			layer: LayerWorkflow,
			src: `module test.eff.row_suspends
pub effect Gateway {
    fn checkHealth() -> Bool
        effects { suspends }
}
fn measureSync<T, effects Eff>(op: fn() -> T effects { Eff }) -> T
    effects { Eff }
{
    return op()
}
pub fn bad() -> Bool
    effects { Gateway, suspends }
{
    return measureSync(() => Gateway.checkHealth().await)
}
`,
			wantCode: "SHR-EFFECT-ROW-SUSPENDS",
		},
		{
			name:  "main_unhandled_db",
			layer: LayerService,
			src: `module test.eff.main_db
pub effect Db {
    fn ping() -> Bool
}
pub fn main()
    effects { Db }
{
    let _ = Db.ping()
}
`,
			wantCode: "SHR-CHK-MAIN-UNHANDLED",
		},
		{
			name:  "main_unhandled_http",
			layer: LayerService,
			src: `module test.eff.main_http
import std.net.http.{Http, HttpResponse}
pub fn main() -> Result<Unit, String>
    effects { Http, suspends }
{
    return Http.listen(
        addr: ":8080",
        handler: (req) => HttpResponse { status: 200, contentType: "text/plain", body: req.body },
    ).await
}
`,
			wantCode: "SHR-CHK-MAIN-UNHANDLED",
		},
		{
			name:  "non_test_undeclared_clock",
			layer: LayerWorkflow,
			src: `module test.eff.undeclared_clock
import std.time.clock.{Clock}
pub fn bad() -> Int64 {
    return Clock.nowMillis()
}
`,
			wantCode: "SHR-EFFECT-UNDECLARED",
		},
		{
			name:   "test_fn_unmocked_clock_rejected",
			layer:  LayerWorkflow,
			isTest: true,
			src: `module test.eff.test_unmocked_clock
import std.time.clock.{Clock}
@test
fn bad() {
    let _ = Clock.nowMillis()
}
`,
			// Note: internal/sir maps unhandled external/OS effects in @test to SHR-TEST-EFFECT.
			wantCode: "SHR-TEST-EFFECT",
		},
		{
			name:   "test_fn_declared_env_effect_rejected",
			layer:  LayerService,
			isTest: true,
			src: `module test.eff.test_declared_env
import std.os.env.{Env}
@test
fn bad2()
    effects { Env }
{
    let _ = Env.get("HOME")
}
`,
			wantCode: "SHR-TEST-EFFECT",
		},
	}

	for _, tc := range negCases {
		t.Run(tc.name, func(t *testing.T) {
			prog := CheckSingleSource(tc.name+".sheer", tc.src, tc.layer, tc.isTest, CheckOptions{})
			assertHasDiagCode(t, prog, tc.wantCode)
		})
	}

	t.Run("sealed_external_prod_impl_forbidden", func(t *testing.T) {
		inputs := []*FileInput{
			{
				RelPath: "src/workflow/auth.sheer",
				Layer:   LayerWorkflow,
				Source: `module app.workflow.auth
@sealed
pub effect Auth {
    fn check() -> Bool
}
`,
			},
			{
				RelPath: "src/workflow/forge.sheer",
				Layer:   LayerWorkflow,
				Source: `module app.workflow.forge
import app.workflow.auth.{Auth}
struct Fake {}
impl Auth for Fake {
    fn check(self) -> Bool { return true }
}
`,
			},
		}
		prog := CheckFiles(nil, inputs, CheckOptions{})
		assertHasDiagCode(t, prog, "SHR-EFFECT-SEALED")
	})

	t.Run("positive_sealed_test_mock_impl_and_with", func(t *testing.T) {
		inputs := []*FileInput{
			{
				RelPath: "src/workflow/auth.sheer",
				Layer:   LayerWorkflow,
				Source: `module app.workflow.auth
@sealed
pub effect Auth {
    fn check() -> Bool
}
pub fn requireAuth() -> Bool
    effects { Auth }
{
    return Auth.check()
}
`,
			},
			{
				RelPath:    "src/workflow/auth_test.sheer",
				Layer:      LayerWorkflow,
				IsTestFile: true,
				Source: `module app.workflow.auth_test
import app.workflow.auth.{Auth, requireAuth}
struct MockAuth {}
impl Auth for MockAuth {
    fn check(self) -> Bool { return true }
}
@test
fn testMockAuth() {
    let ok = with { Auth: MockAuth {} } {
        requireAuth()
    }
    assert ok
}
`,
			},
		}
		prog := CheckFiles(nil, inputs, CheckOptions{})
		assertZeroDiagnostics(t, prog)
	})

	t.Run("positive_blind_shadow_with_why_non_sealed", func(t *testing.T) {
		src := `module test.eff.shadow_why_ok
import std.time.clock.{Clock}
struct FixedClock {
    nowMs: Int64,
}
impl Clock for FixedClock {
    fn nowMillis(self) -> Int64 { return self.nowMs }
}
pub fn ok() -> Int64
    effects { Clock }
{
    return @why("deterministic override") with { Clock: FixedClock { nowMs: 123 } } {
        Clock.nowMillis()
    }
}
`
		prog := CheckSingleSource("shadow_why_ok.sheer", src, LayerWorkflow, false, CheckOptions{})
		assertZeroDiagnostics(t, prog)
	})

	t.Run("positive_decorator_rebind_without_why", func(t *testing.T) {
		src := `module test.eff.decorator_ok
pub effect Db {
    fn ping() -> Bool
}
struct LoggingDb {}
impl Db for LoggingDb
    effects { Db }
{
    fn ping(self) -> Bool
        effects { Db }
    {
        return Db.ping()
    }
}
pub fn ok() -> Bool
    effects { Db }
{
    return with { Db: LoggingDb {} } {
        Db.ping()
    }
}
`
		prog := CheckSingleSource("decorator_ok.sheer", src, LayerWorkflow, false, CheckOptions{})
		assertZeroDiagnostics(t, prog)
	})

	t.Run("positive_derived_handle_rebind_without_why", func(t *testing.T) {
		src := `module test.eff.derived_rebind_ok
pub effect Db {
    fn beginTx() -> Result<Db, String>
        effects { suspends }
    fn insert() -> Result<Unit, String>
        effects { suspends }
    fn commit() -> Result<Unit, String>
        effects { suspends }
}
pub fn ok() -> Result<Unit, String>
    effects { Db, suspends }
{
    let tx = Db.beginTx().await?
    with { Db: tx } {
        Db.insert().await?
    }
    return tx.commit().await
}
`
		prog := CheckSingleSource("derived_rebind_ok.sheer", src, LayerWorkflow, false, CheckOptions{})
		assertZeroDiagnostics(t, prog)
	})

	t.Run("positive_row_poly_sync_effectful_closure", func(t *testing.T) {
		src := `module test.eff.row_sync_ok
import std.time.clock.{Clock}
fn measureSync<T, effects Eff>(op: fn() -> T effects { Eff }) -> T
    effects { Eff }
{
    return op()
}
pub fn ok() -> Int64
    effects { Clock }
{
    return measureSync(() => Clock.nowMillis())
}
`
		prog := CheckSingleSource("row_sync_ok.sheer", src, LayerWorkflow, false, CheckOptions{})
		assertZeroDiagnostics(t, prog)
	})

	t.Run("positive_pure_call_with_awaited_arg", func(t *testing.T) {
		src := `module test.eff.pure_call_awaited_arg_ok
pub effect Gateway {
    fn fetch() -> Int32
        effects { suspends }
}
fn pureWrap(x: Int32) -> Int32 { return x + 1 }
pub fn ok() -> Int32
    effects { Gateway, suspends }
{
    return pureWrap(Gateway.fetch().await)
}
`
		prog := CheckSingleSource("pure_call_awaited_arg_ok.sheer", src, LayerWorkflow, false, CheckOptions{})
		assertZeroDiagnostics(t, prog)
	})

	t.Run("positive_main_all_standard_root_effects", func(t *testing.T) {
		src := `module test.eff.main_roots_ok
import std.time.clock.{Clock}
import std.random.{Random}
import std.os.env.{Env}
import std.os.io.{Stdio}
import std.os.fs.{Fs}
import std.os.net.{Net}
pub fn main()
    effects { Clock, Random, Env, Stdio, Fs, Net, stateful, suspends }
{
    let _ = Clock.nowMillis()
    let _ = Random.nextInt32()
    let _ = Env.get("HOME")
    Stdio.println("ok")
}
`
		prog := CheckSingleSource("main_roots_ok.sheer", src, LayerService, false, CheckOptions{})
		assertZeroDiagnostics(t, prog)
	})
}

// -----------------------------------------------------------------------------
// 6. Leaf-Only `@exclusive` Actors
// -----------------------------------------------------------------------------

func TestSIRLeafOnlyExclusiveActors(t *testing.T) {
	negCases := []struct {
		name     string
		src      string
		wantCode string
	}{
		{
			name: "actor_requires_references_state",
			src: `module test.actor.req_state
pub actor Stock(cap: Int32) {
    state available: Int32 = cap
    @exclusive
    pub fn reserve(self, qty: Int32)
        requires self.available >= qty
    {
        self.available -= qty
    }
}
`,
			wantCode: "SHR-ACTOR-REQ-STATE",
		},
		{
			name: "exclusive_calls_clock",
			src: `module test.actor.excl_clock
import std.time.clock.{Clock}
pub actor Ledger() {
    state lastMs: Int64 = 0
    @exclusive
    pub fn touch(self) {
        self.lastMs = Clock.nowMillis()
    }
}
`,
			wantCode: "SHR-ACTOR-EXCL-EFFECT",
		},
		{
			name: "exclusive_uses_await",
			src: `module test.actor.excl_await
pub effect Remote {
    fn fetch() -> Int32
        effects { suspends }
}
pub actor Ledger() {
    state val: Int32 = 0
    @exclusive
    pub fn sync(self) {
        self.val = Remote.fetch().await
    }
}
`,
			wantCode: "SHR-ACTOR-EXCL-EFFECT",
		},
		{
			name: "exclusive_calls_other_actor_exclusive",
			src: `module test.actor.excl_other_actor
pub actor Other() {
    state x: Int32 = 0
    @exclusive
    pub fn bump(self) -> Int32 {
        self.x += 1
        return self.x
    }
}
pub actor Caller() {
    state total: Int32 = 0
    @exclusive
    pub fn bad(self, other: Other) -> Int32 {
        self.total += other.bump()
        return self.total
    }
}
`,
			wantCode: "SHR-ACTOR-EXCL-EFFECT",
		},
		{
			name: "exclusive_calls_self_other_exclusive",
			src: `module test.actor.excl_self_reentrant
pub actor Counter() {
    state n: Int32 = 0
    @exclusive
    pub fn step(self) {
        self.n += 1
    }
    @exclusive
    pub fn bad(self) {
        self.step()
    }
}
`,
			wantCode: "SHR-ACTOR-EXCL-EFFECT",
		},
		{
			name: "non_exclusive_reads_state_directly",
			src: `module test.actor.non_excl_read
pub actor Stock(cap: Int32) {
    state available: Int32 = cap
    pub fn bad(self) -> Int32 {
        return self.available
    }
}
`,
			wantCode: "SHR-ACTOR-STATE-DIRECT",
		},
		{
			name: "non_exclusive_writes_state_directly",
			src: `module test.actor.non_excl_write
pub actor Stock(cap: Int32) {
    state available: Int32 = cap
    pub fn bad(self) {
        self.available -= 1
    }
}
`,
			wantCode: "SHR-ACTOR-STATE-DIRECT",
		},
		{
			name: "call_exclusive_without_stateful_effect",
			src: `module test.actor.missing_stateful
pub actor Counter() {
    state n: Int32 = 0
    @exclusive
    pub fn inc(self) -> Int32 {
        self.n += 1
        return self.n
    }
}
pub fn bad(c: Counter) -> Int32 {
    return c.inc()
}
`,
			wantCode: "SHR-EFFECT-UNDECLARED",
		},
		{
			name: "call_exclusive_with_await",
			src: `module test.actor.excl_extra_await
pub actor Counter() {
    state n: Int32 = 0
    @exclusive
    pub fn inc(self) -> Int32 {
        self.n += 1
        return self.n
    }
}
pub fn bad(c: Counter) -> Int32
    effects { stateful, suspends }
{
    return c.inc().await
}
`,
			wantCode: "SHR-EFFECT-AWAIT-EXTRA",
		},
	}

	for _, tc := range negCases {
		t.Run(tc.name, func(t *testing.T) {
			prog := CheckSingleSource(tc.name+".sheer", tc.src, LayerWorkflow, false, CheckOptions{})
			assertHasDiagCode(t, prog, tc.wantCode)
		})
	}

	t.Run("positive_leaf_only_actor_coordination", func(t *testing.T) {
		src := `module test.actor.valid
pub actor Stock(capacity: Int32)
    requires capacity >= 1
{
    state available: Int32 = capacity

    invariant self.available >= 0 && self.available <= capacity

    @exclusive
    pub fn take(self, qty: Int32) -> Bool
        requires qty >= 1
        ensures !result || self.available == old(self.available) - qty
    {
        if qty > self.available {
            return false
        }
        self.available -= qty
        return true
    }

    pub fn tryTakeTwice(self) -> Bool
        effects { stateful }
    {
        if self.take(1) {
            return self.take(1)
        }
        return false
    }
}
pub fn run(s: Stock) -> Bool
    effects { stateful }
{
    return s.tryTakeTwice()
}
`
		prog := CheckSingleSource("actor_valid.sheer", src, LayerWorkflow, false, CheckOptions{})
		assertZeroDiagnostics(t, prog)
	})
}

// -----------------------------------------------------------------------------
// 7. Types, Generics, `Eq`/`Float64`, Visibility, Calls, Contracts, Match, Returns, Interp
// -----------------------------------------------------------------------------

func TestSIRTypesGenericsVisibilityContractsMatchReturns(t *testing.T) {
	negCases := []struct {
		name     string
		layer    Layer
		src      string
		wantCode string
	}{
		{
			name:  "eq_annotated_map_float64_key",
			layer: LayerDomain,
			src: `module test.t.map_f64
pub fn bad() {
    let m: Map<Float64, Int32> = Map.new()
    let _ = m.len()
}
`,
			wantCode: "SHR-TYPE-EQ-001",
		},
		{
			name:  "eq_annotated_set_float64",
			layer: LayerDomain,
			src: `module test.t.set_f64
pub fn bad() {
    let s: Set<Float64> = Set.new()
    let _ = s.len()
}
`,
			wantCode: "SHR-TYPE-EQ-001",
		},
		{
			name:  "eq_annotated_map_struct_with_float",
			layer: LayerDomain,
			src: `module test.t.map_struct_f64
pub struct Metric {
    pub score: Float64,
}
pub fn bad() {
    let m: Map<Metric, Int32> = Map.new()
    let _ = m.len()
}
`,
			wantCode: "SHR-TYPE-EQ-001",
		},
		{
			name:  "eq_inferred_map_float64_key",
			layer: LayerDomain,
			src: `module test.t.infer_map_f64
pub fn bad() {
    let mut m = Map.new()
    m.insert(key: 3.14, value: 1)
}
`,
			wantCode: "SHR-TYPE-EQ-001",
		},
		{
			name:  "eq_inferred_set_float64",
			layer: LayerDomain,
			src: `module test.t.infer_set_f64
pub fn bad() {
    let mut s = Set.new()
    s.insert(2.5)
}
`,
			wantCode: "SHR-TYPE-EQ-001",
		},
		{
			name:  "eq_inferred_map_struct_with_float",
			layer: LayerDomain,
			src: `module test.t.infer_map_struct_f64
pub struct Point {
    pub x: Float64,
    pub y: Float64,
}
pub fn bad() {
    let mut m = Map.new()
    m.insert(key: Point { x: 1.0, y: 2.0 }, value: 1)
}
`,
			wantCode: "SHR-TYPE-EQ-001",
		},
		{
			name:  "generic_bound_violation",
			layer: LayerDomain,
			src: `module test.t.bound
pub interface Codec {
    fn encode(self) -> String
}
pub struct NotACodec {}
fn renderTagged<T: Codec>(prefix: String, item: T) -> String {
    let encoded = item.encode()
    return "${prefix}:${encoded}"
}
pub fn bad() -> String {
    return renderTagged(prefix: "x", item: NotACodec {})
}
`,
			wantCode: "SHR-TYPE-BOUND",
		},
		{
			name:  "call_label_wrong_name",
			layer: LayerDomain,
			src: `module test.t.label_name
fn transfer(mut from: Int32, mut to: Int32, amount: Int32) {
    from -= amount
    to += amount
}
pub fn bad() {
    let mut a = 10
    let mut b = 0
    transfer(src: mut a, to: mut b, amount: 1)
}
`,
			wantCode: "SHR-CALL-LABEL",
		},
		{
			name:  "call_label_wrong_order",
			layer: LayerDomain,
			src: `module test.t.label_order
fn transfer(mut from: Int32, mut to: Int32, amount: Int32) {
    from -= amount
    to += amount
}
pub fn bad() {
    let mut a = 10
    let mut b = 0
    transfer(to: mut b, from: mut a, amount: 1)
}
`,
			wantCode: "SHR-CALL-LABEL",
		},
		{
			name:  "match_non_exhaustive_enum",
			layer: LayerDomain,
			src: `module test.t.match_enum
pub enum Light {
    Red,
    Yellow,
    Green,
}
pub fn bad(l: Light) -> Int32 {
    return match l {
        Light.Red => 0,
        Light.Green => 2,
    }
}
`,
			wantCode: "SHR-MATCH-NONEXHAUSTIVE",
		},
		{
			name:  "match_non_exhaustive_option",
			layer: LayerDomain,
			src: `module test.t.match_opt
pub fn bad(o: Option<Int32>) -> Int32 {
    return match o {
        Some(v) => v,
    }
}
`,
			wantCode: "SHR-MATCH-NONEXHAUSTIVE",
		},
		{
			name:  "match_non_exhaustive_result",
			layer: LayerDomain,
			src: `module test.t.match_res
pub fn bad(r: Result<Int32, String>) -> Int32 {
    return match r {
        Ok(v) => v,
    }
}
`,
			wantCode: "SHR-MATCH-NONEXHAUSTIVE",
		},
		{
			name:  "match_non_exhaustive_bool",
			layer: LayerDomain,
			src: `module test.t.match_bool
pub fn bad(b: Bool) -> Int32 {
    return match b {
        true => 1,
    }
}
`,
			wantCode: "SHR-MATCH-NONEXHAUSTIVE",
		},
		{
			name:  "match_non_exhaustive_int32",
			layer: LayerDomain,
			src: `module test.t.match_int
pub fn bad(n: Int32) -> Int32 {
    return match n {
        0 => 10,
        1 => 20,
    }
}
`,
			wantCode: "SHR-MATCH-NONEXHAUSTIVE",
		},
		{
			name:  "missing_return_non_unit_fn",
			layer: LayerDomain,
			src: `module test.t.missing_ret
pub fn bad(flag: Bool) -> Int32 {
    if flag {
        return 1
    }
}
`,
			wantCode: "SHR-TYPE-RETURN",
		},
		{
			name:  "old_in_requires",
			layer: LayerDomain,
			src: `module test.t.old_req
pub fn bad(mut x: Int32)
    requires old(x) >= 0
{
    x += 1
}
`,
			wantCode: "SHR-CONTRACT-OLD-POS",
		},
		{
			name:  "old_in_fn_body",
			layer: LayerDomain,
			src: `module test.t.old_body
pub fn bad(x: Int32) -> Int32 {
    return old(x)
}
`,
			wantCode: "SHR-CONTRACT-OLD-POS",
		},
		{
			name:  "impure_requires",
			layer: LayerWorkflow,
			src: `module test.t.impure_req
import std.time.clock.{Clock}
pub fn bad(x: Int64) -> Int64
    requires x <= Clock.nowMillis()
    effects { Clock }
{
    return x
}
`,
			wantCode: "SHR-CONTRACT-IMPURE",
		},
		{
			name:  "impure_ensures",
			layer: LayerWorkflow,
			src: `module test.t.impure_ens
import std.time.clock.{Clock}
pub fn bad(x: Int64) -> Int64
    ensures result <= Clock.nowMillis()
    effects { Clock }
{
    return x
}
`,
			wantCode: "SHR-CONTRACT-IMPURE",
		},
		{
			name:  "impure_actor_invariant",
			layer: LayerWorkflow,
			src: `module test.t.impure_actor_inv
import std.time.clock.{Clock}
pub actor Watch() {
    state ts: Int64 = 0
    invariant self.ts <= Clock.nowMillis()
}
`,
			wantCode: "SHR-CONTRACT-IMPURE",
		},
		{
			name:  "impure_loop_invariant",
			layer: LayerWorkflow,
			src: `module test.t.impure_loop_inv
import std.time.clock.{Clock}
pub fn bad()
    effects { Clock }
{
    let mut i = 0
    while i < 3
        invariant Clock.nowMillis() >= 0
        decreases 3 - i
    {
        i += 1
    }
}
`,
			wantCode: "SHR-CONTRACT-IMPURE",
		},
		{
			name:  "impure_where_refinement",
			layer: LayerWorkflow,
			src: `module test.t.impure_where
import std.time.clock.{Clock}
pub type PastTime(Int64) where value <= Clock.nowMillis()
`,
			wantCode: "SHR-CONTRACT-IMPURE",
		},
		{
			name:  "impure_assert",
			layer: LayerWorkflow,
			src: `module test.t.impure_assert
import std.time.clock.{Clock}
pub fn bad()
    effects { Clock }
{
    assert Clock.nowMillis() >= 0
}
`,
			wantCode: "SHR-CONTRACT-IMPURE",
		},
		{
			name:  "non_bool_requires",
			layer: LayerDomain,
			src: `module test.t.non_bool_req
pub fn bad(x: Int32) -> Int32
    requires x + 1
{
    return x
}
`,
			wantCode: "SHR-CONTRACT-TYPE",
		},
		{
			name:  "non_bool_assert",
			layer: LayerDomain,
			src: `module test.t.non_bool_assert
pub fn bad(x: Int32) {
    assert x
}
`,
			wantCode: "SHR-CONTRACT-TYPE",
		},
		{
			name:  "non_bool_if_condition",
			layer: LayerDomain,
			src: `module test.t.non_bool_if
pub fn bad(x: Int32) -> Int32 {
    if x {
        return 1
    }
    return 0
}
`,
			wantCode: "SHR-TYPE-MISMATCH",
		},
		{
			name:  "non_integer_decreases",
			layer: LayerDomain,
			src: `module test.t.non_int_dec
pub fn bad() {
    let mut i = 0
    while i < 3
        invariant i >= 0
        decreases "not-an-int"
    {
        i += 1
    }
}
`,
			wantCode: "SHR-CONTRACT-TYPE",
		},
		{
			name:  "undefined_var_in_string_interpolation",
			layer: LayerDomain,
			src: `module test.t.interp_undef
pub fn bad() -> String {
    return "hello ${missing}"
}
`,
			wantCode: "SHR-TYPE-UNDEF",
		},
	}

	for _, tc := range negCases {
		t.Run(tc.name, func(t *testing.T) {
			prog := CheckSingleSource(tc.name+".sheer", tc.src, tc.layer, false, CheckOptions{})
			assertHasDiagCode(t, prog, tc.wantCode)
		})
	}

	t.Run("foreign_struct_private_field_access", func(t *testing.T) {
		inputs := []*FileInput{
			{
				RelPath: "src/domain/secret.sheer",
				Layer:   LayerDomain,
				Source: `module app.domain.secret
pub struct SecretBox {
    pub label: String,
    pin: Int32,
}
pub fn makeBox() -> SecretBox {
    return SecretBox { label: "vault", pin: 1234 }
}
`,
			},
			{
				RelPath: "src/domain/caller.sheer",
				Layer:   LayerDomain,
				Source: `module app.domain.caller
import app.domain.secret.{SecretBox, makeBox}
pub fn bad() -> Int32 {
    let b = makeBox()
    return b.pin
}
`,
			},
		}
		prog := CheckFiles(nil, inputs, CheckOptions{})
		assertHasDiagCode(t, prog, "SHR-VIS-FIELD")
	})

	t.Run("foreign_struct_private_field_construct", func(t *testing.T) {
		inputs := []*FileInput{
			{
				RelPath: "src/domain/secret.sheer",
				Layer:   LayerDomain,
				Source: `module app.domain.secret
pub struct SecretBox {
    pub label: String,
    pin: Int32,
}
`,
			},
			{
				RelPath: "src/domain/caller.sheer",
				Layer:   LayerDomain,
				Source: `module app.domain.caller
import app.domain.secret.{SecretBox}
pub fn bad() -> SecretBox {
    return SecretBox { label: "vault", pin: 1234 }
}
`,
			},
		}
		prog := CheckFiles(nil, inputs, CheckOptions{})
		assertHasDiagCode(t, prog, "SHR-VIS-FIELD")
	})

	t.Run("positive_generic_bound_and_exhaustive_matches", func(t *testing.T) {
		src := `module test.t.pos_ok
pub interface Codec {
    fn encode(self) -> String
}
pub struct Tag {
    pub text: String,
}
impl Codec for Tag {
    fn encode(self) -> String {
        return self.text
    }
}
fn renderTagged<T: Codec>(prefix: String, item: T) -> String {
    let encoded = item.encode()
    return "${prefix}:${encoded}"
}
pub fn ok(o: Option<Int32>, b: Bool) -> String {
    let n = match o {
        Some(v) => v,
        None => 0,
    }
    let suffix = match b {
        true => "yes",
        false => "no",
    }
    return renderTagged(prefix: "${n}-${suffix}", item: Tag { text: "ok" })
}
`
		prog := CheckSingleSource("pos_ok.sheer", src, LayerDomain, false, CheckOptions{})
		assertZeroDiagnostics(t, prog)
	})
}

// -----------------------------------------------------------------------------
// 8. Phase 2 Adversarial Audit Wave 2 Regressions (P0-1..P0-10 & P1-1..P1-11)
// -----------------------------------------------------------------------------

func TestSIRPhase2AuditWave2Regressions(t *testing.T) {
	singleNeg := []struct {
		name     string
		layer    Layer
		src      string
		wantCode string
	}{
		// --- P0-1: Directional Function-Type Effect Subtyping, Joins & Nested Row Vars ---
		{
			name:  "p0_1_let_effectful_closure_to_pure_fn_type",
			layer: LayerService,
			src: `module test.w2.p0_1_let
import std.os.io.{Stdio}
pub fn bad() {
    let f: fn() -> Unit = () => Stdio.println("x")
    f()
}
`,
			wantCode: "SHR-EFFECT-UNDECLARED",
		},
		{
			name:  "p0_1_struct_field_effectful_closure",
			layer: LayerService,
			src: `module test.w2.p0_1_struct
import std.os.io.{Stdio}
pub struct Cb {
    pub run: fn() -> Unit,
}
pub fn bad() {
    let c = Cb { run: () => Stdio.println("x") }
    c.run()
}
`,
			wantCode: "SHR-EFFECT-UNDECLARED",
		},
		{
			name:  "p0_1_return_effectful_closure",
			layer: LayerService,
			src: `module test.w2.p0_1_ret
import std.os.io.{Stdio}
pub fn mk() -> fn() -> Unit {
    return () => Stdio.println("x")
}
`,
			wantCode: "SHR-EFFECT-UNDECLARED",
		},
		{
			name:  "p0_1_return_mode_b_closure",
			layer: LayerWorkflow,
			src: `module test.w2.p0_1_ret_mode_b
pub effect Db {
    fn q() -> Int32
}
pub fn mk2(src: Db) -> fn() -> Int32 {
    return () => src.q()
}
`,
			wantCode: "SHR-EFFECT-UNDECLARED",
		},
		{
			name:  "p0_1_assign_effectful_closure",
			layer: LayerService,
			src: `module test.w2.p0_1_assign
import std.os.io.{Stdio}
pub fn bad() {
    let mut f = () => ()
    f = () => Stdio.println("x")
    f()
}
`,
			wantCode: "SHR-EFFECT-UNDECLARED",
		},
		{
			name:  "p0_1_closure_value_call_effectful_arg",
			layer: LayerService,
			src: `module test.w2.p0_1_closure_call
import std.os.io.{Stdio}
pub fn bad() {
    let ap = (f: fn() -> Unit) => f()
    ap(() => Stdio.println("x"))
}
`,
			wantCode: "SHR-EFFECT-UNDECLARED",
		},
		{
			name:  "p0_1_variant_ok_effectful_closure",
			layer: LayerService,
			src: `module test.w2.p0_1_variant
import std.os.io.{Stdio}
pub fn bad() -> Result<fn() -> Unit, String> {
    return Ok(() => Stdio.println("x"))
}
`,
			wantCode: "SHR-EFFECT-UNDECLARED",
		},
		{
			name:  "p0_1_list_lit_effectful_closure",
			layer: LayerService,
			src: `module test.w2.p0_1_list
import std.os.io.{Stdio}
pub fn bad() {
    let fs = [() => (), () => Stdio.println("x")]
    let f = fs[0]
    f()
}
`,
			wantCode: "SHR-EFFECT-UNDECLARED",
		},
		{
			name:  "p0_1_if_join_effectful_closure",
			layer: LayerService,
			src: `module test.w2.p0_1_if_join
import std.os.io.{Stdio}
pub fn bad(c: Bool) {
    let f = if c { () => () } else { () => Stdio.println("x") }
    f()
}
`,
			wantCode: "SHR-EFFECT-UNDECLARED",
		},
		{
			name:  "p0_1_match_join_effectful_closure",
			layer: LayerService,
			src: `module test.w2.p0_1_match_join
import std.os.io.{Stdio}
pub fn bad(c: Bool) {
    let f = match c {
        true => () => (),
        false => () => Stdio.println("x"),
    }
    f()
}
`,
			wantCode: "SHR-EFFECT-UNDECLARED",
		},
		{
			name:  "p0_1_nested_row_var_list_binds_stdio",
			layer: LayerService,
			src: `module test.w2.p0_1_nested_rv
import std.os.io.{Stdio}
fn runAll<effects E>(fs: List<fn() -> Unit effects { E }>)
    effects { E }
{
    for f in fs {
        f()
    }
}
pub fn pure() {
    runAll([() => Stdio.println("x")])
}
`,
			wantCode: "SHR-EFFECT-UNDECLARED",
		},
		{
			name:  "p0_1_contravariant_param_rejects_narrower_callback",
			layer: LayerService,
			src: `module test.w2.p0_1_contra
import std.os.io.{Stdio}
pub fn bad() {
    let g: fn(fn() -> Unit effects { Stdio }) -> Unit = (cb: fn() -> Unit) => cb()
    let _ = g
}
`,
			wantCode: "SHR-EFFECT-UNDECLARED",
		},
		{
			name:  "p0_1_unbound_row_var_rejected",
			layer: LayerWorkflow,
			src: `module test.w2.p0_1_unbound_rv
fn phantom<effects E>()
    effects { E }
{
}
pub fn bad() {
    phantom()
}
`,
			wantCode: "SHR-EFFECT-UNBOUND-ROW",
		},

		// --- P0-3, P0-4, P0-5: Provenance, Binding IDs & Complete Derived-Handle Tracking ---
		{
			name:  "p0_3_mode_b_if_join_requires_both_uses",
			layer: LayerWorkflow,
			src: `module test.w2.p0_3_if_join
pub effect Db {
    fn q() -> Int32
}
fn useDb(d: Db) -> Int32
    effects { uses(d) }
{
    return d.q()
}
pub fn bad(c: Bool, a: Db, b: Db) -> Int32 {
    return useDb(if c { a } else { b })
}
`,
			wantCode: "SHR-EFFECT-UNDECLARED",
		},
		{
			name:  "p0_3_generic_id_on_mode_b_handle",
			layer: LayerWorkflow,
			src: `module test.w2.p0_3_id
pub effect Db {
    fn q() -> Int32
}
fn id<T>(x: T) -> T {
    return x
}
pub fn bad(a: Db) -> Int32
    effects { uses(a) }
{
    let b = id(a)
    return b.q()
}
`,
			wantCode: "SHR-EFFECT-TYPE-POS",
		},
		{
			name:  "p0_3_struct_and_list_holding_mode_b_handle",
			layer: LayerWorkflow,
			src: `module test.w2.p0_3_comp
pub effect Db {
    fn q() -> Int32
}
pub struct Wrap<T> {
    pub v: T,
}
pub fn bad(a: Db) {
    let _ = Wrap { v: a }
    let _ = [a]
}
`,
			wantCode: "SHR-EFFECT-TYPE-POS",
		},
		{
			name:  "p0_4_shadow_mode_b_param_a_with_b",
			layer: LayerWorkflow,
			src: `module test.w2.p0_4_shadow
pub effect Db {
    fn q() -> Int32
}
pub fn bad(a: Db, b: Db) -> Int32
    effects { uses(a) }
{
    let a = b
    return a.q()
}
`,
			wantCode: "SHR-EFFECT-UNDECLARED",
		},
		{
			name:  "p0_4_use_param_tx_before_local_derived_tx",
			layer: LayerWorkflow,
			src: `module test.w2.p0_4_derived_shadow
pub effect Db {
    fn begin() -> Db
    fn q() -> Int32
}
pub fn bad(tx: Db) -> Int32
    effects { Db }
{
    let n = tx.q()
    let tx = Db.begin()
    return n + tx.q()
}
`,
			wantCode: "SHR-EFFECT-UNDECLARED",
		},
		{
			name:  "p0_5_derived_result_let_mut",
			layer: LayerWorkflow,
			src: `module test.w2.p0_5_res_mut
pub effect Db {
    fn begin() -> Result<Db, String>
    fn q() -> Int32
}
pub fn bad() -> Int32
    effects { Db }
{
    let mut r = Db.begin()
    return match r {
        Ok(t) => t.q(),
        Err(_) => 0,
    }
}
`,
			wantCode: "SHR-EFFECT-DERIVED-MUT",
		},
		{
			name:  "p0_5_derived_result_capture_in_closure",
			layer: LayerWorkflow,
			src: `module test.w2.p0_5_res_cap
pub effect Db {
    fn begin() -> Result<Db, String>
    fn q() -> Int32
}
pub fn bad() -> Int32
    effects { Db }
{
    let r = Db.begin()
    let g = () => match r {
        Ok(t) => t.q(),
        Err(_) => 0,
    }
    return g()
}
`,
			wantCode: "SHR-EFFECT-DERIVED-ESCAPE",
		},
		{
			name:  "p0_5_derived_escape_from_with",
			layer: LayerWorkflow,
			src: `module test.w2.p0_5_with_escape
pub effect Db {
    fn begin() -> Result<Db, String>
    fn q() -> Int32
}
pub struct D {
    pub n: Int32,
}
impl Db for D {
    fn begin(self) -> Result<Db, String> {
        return Ok(D { n: self.n })
    }
    fn q(self) -> Int32 {
        return self.n
    }
}
pub fn bad() -> Int32 {
    let r = with { Db: D { n: 1 } } {
        Db.begin()
    }
    return match r {
        Ok(t) => t.q(),
        Err(_) => 0,
    }
}
`,
			wantCode: "SHR-EFFECT-DERIVED-ESCAPE",
		},

		// --- P0-6: @sealed & Blind Shadowing via Mode B Param ---
		{
			name:  "p0_6_mode_b_param_cannot_shadow_sealed_auth",
			layer: LayerWorkflow,
			src: `module test.w2.p0_6_sealed_mode_b
@sealed
pub effect Auth {
    fn check() -> Bool
}
pub fn bad(other: Auth) -> Bool
    effects { Auth, uses(other) }
{
    return with { Auth: other } {
        Auth.check()
    }
}
`,
			wantCode: "SHR-EFFECT-SEALED-SHADOW",
		},
		{
			name:  "p0_6_mode_b_param_cannot_blind_shadow_active_effect",
			layer: LayerWorkflow,
			src: `module test.w2.p0_6_shadow_mode_b
pub effect Db {
    fn q() -> Int32
}
pub fn bad(other: Db) -> Int32
    effects { Db, uses(other) }
{
    return with { Db: other } {
        Db.q()
    }
}
`,
			wantCode: "SHR-EFFECT-SHADOW",
		},

		// --- P0-8 & P1-6: Task<T> Non-Escape ---
		{
			name:  "p0_8_unannotated_list_mutated_with_task_outside_scope",
			layer: LayerWorkflow,
			src: `module test.w2.p0_8_list_infer
pub fn bad()
    effects { suspends }
{
    let mut ts = List.new()
    task scope {
        let t = spawn { 1 }
        ts.push(t)
    }
}
`,
			wantCode: "SHR-TASK-ESCAPE",
		},
		{
			name:  "p0_8_unannotated_option_assigned_task_across_scope",
			layer: LayerWorkflow,
			src: `module test.w2.p0_8_opt_assign
pub fn bad()
    effects { suspends }
{
    let mut x = None
    task scope {
        let t = spawn { 1 }
        x = Some(t)
    }
}
`,
			wantCode: "SHR-TASK-ESCAPE",
		},
		{
			name:  "p0_8_nested_task_scope_mutation_escape",
			layer: LayerWorkflow,
			src: `module test.w2.p0_8_nested_scope
pub fn bad()
    effects { suspends }
{
    task scope {
        let mut ts = List.new()
        task scope {
            let t = spawn { 1 }
            ts.push(t)
        }
    }
}
`,
			wantCode: "SHR-TASK-ESCAPE",
		},
		{
			name:  "p1_6_task_passed_to_closure_value",
			layer: LayerWorkflow,
			src: `module test.w2.p1_6_closure_task
pub fn bad()
    effects { suspends }
{
    let sink = (x) => { let _ = x }
    task scope {
        let t = spawn { 1 }
        sink(t)
    }
}
`,
			wantCode: "SHR-TASK-ESCAPE",
		},
		{
			name:  "p1_6_task_passed_to_actor_ctor",
			layer: LayerWorkflow,
			src: `module test.w2.p1_6_actor_ctor_task
pub actor Holder<T>(v: T) {
    state n: Int32 = 0
}
pub fn bad()
    effects { suspends }
{
    task scope {
        let t = spawn { 1 }
        let _ = Holder(t)
    }
}
`,
			wantCode: "SHR-TASK-ESCAPE",
		},

		// --- P0-9: Generic Receiver Unification & Specialized impl ---
		{
			name:  "p0_9_specialized_receiver_rejects_wrong_type_arg",
			layer: LayerDomain,
			src: `module test.w2.p0_9_spec_recv
pub struct Box<T> {
    pub v: T,
}
pub fn dbl(self: Box<Int32>) -> Int32 {
    return self.v * 2
}
pub fn bad() -> Int32 {
    let b = Box { v: "hi" }
    return b.dbl()
}
`,
			wantCode: "SHR-TYPE-MISMATCH",
		},
		{
			name:  "p0_9_specialized_interface_impl_rejects_wrong_type_arg",
			layer: LayerDomain,
			src: `module test.w2.p0_9_spec_impl
pub interface Show {
    fn show(self) -> String
}
pub struct Box<T> {
    pub v: T,
}
impl Show for Box<Int32> {
    fn show(self) -> String {
        return "int"
    }
}
pub fn bad() -> String {
    let b = Box { v: "hi" }
    return b.show()
}
`,
			wantCode: "SHR-TYPE-FIELD",
		},

		// --- P0-10 & P1-7: Recursive Nested match Exhaustiveness + Bare Uppercase Variant ---
		{
			name:  "p0_10_nested_result_bool_incomplete",
			layer: LayerDomain,
			src: `module test.w2.p0_10_res_bool
pub fn bad(r: Result<Bool, String>) -> Int32 {
    return match r {
        Ok(true) => 1,
        Err(_) => 0,
    }
}
`,
			wantCode: "SHR-MATCH-NONEXHAUSTIVE",
		},
		{
			name:  "p0_10_nested_result_string_incomplete",
			layer: LayerDomain,
			src: `module test.w2.p0_10_res_str
pub fn bad(r: Result<Int32, String>) -> Int32 {
    return match r {
        Ok(x) => x,
        Err("a") => 0,
    }
}
`,
			wantCode: "SHR-MATCH-NONEXHAUSTIVE",
		},
		{
			name:  "p0_10_multi_payload_variant_incomplete",
			layer: LayerDomain,
			src: `module test.w2.p0_10_multi
pub enum Pair {
    P(Bool, Bool),
}
pub fn bad(p: Pair) -> Int32 {
    return match p {
        Pair.P(true, _) => 1,
        Pair.P(_, true) => 2,
    }
}
`,
			wantCode: "SHR-MATCH-NONEXHAUSTIVE",
		},
		{
			name:  "p1_7_bare_uppercase_unit_variant_not_catchall",
			layer: LayerDomain,
			src: `module test.w2.p1_7_bare_var
pub enum Tier {
    Std,
    Vip,
}
pub fn bad(t: Tier) -> Int32 {
    return match t {
        Std => 1,
    }
}
`,
			wantCode: "SHR-MATCH-NONEXHAUSTIVE",
		},
		{
			name:  "p1_7_unknown_uppercase_variant_pattern",
			layer: LayerDomain,
			src: `module test.w2.p1_7_unknown_var
pub enum Tier {
    Std,
    Vip,
}
pub fn bad(t: Tier) -> Int32 {
    return match t {
        Ghost => 1,
        _ => 0,
    }
}
`,
			wantCode: "SHR-MATCH-PATTERN",
		},

		// --- P1-1: main() Non-Root Effects / Params / Type Params ---
		{
			name:  "p1_1_main_with_param_and_uses",
			layer: LayerService,
			src: `module test.w2.p1_1_main_uses
pub effect Db {
    fn q() -> Int32
}
pub fn main(d: Db)
    effects { uses(d) }
{
    let _ = d.q()
}
`,
			wantCode: "SHR-CHK-MAIN-UNHANDLED",
		},
		{
			name:  "p1_1_main_with_row_var",
			layer: LayerService,
			src: `module test.w2.p1_1_main_rv
pub fn main<effects E>()
    effects { E }
{
}
`,
			wantCode: "SHR-CHK-MAIN-UNHANDLED",
		},

		// --- P1-2: Contracts Cannot Mutate State or Return Early / ? ---
		{
			name:  "p1_2_contract_mut_call_forbidden",
			layer: LayerDomain,
			src: `module test.w2.p1_2_mut
pub fn bad(mut xs: List<Int32>) -> Int32
    requires { xs.push(1); xs.len() > 0 }
{
    return xs.len()
}
`,
			wantCode: "SHR-CONTRACT-IMPURE",
		},
		{
			name:  "p1_2_contract_assign_forbidden",
			layer: LayerDomain,
			src: `module test.w2.p1_2_assign
pub fn bad(mut x: Int32) -> Int32
    requires { x = 1; x > 0 }
{
    return x
}
`,
			wantCode: "SHR-CONTRACT-IMPURE",
		},
		{
			name:  "p1_2_contract_return_forbidden",
			layer: LayerDomain,
			src: `module test.w2.p1_2_return
pub fn bad(x: Int32) -> Int32
    requires { return 1; x > 0 }
{
    return x
}
`,
			wantCode: "SHR-CONTRACT-IMPURE",
		},
		{
			name:  "p1_2_contract_try_forbidden",
			layer: LayerDomain,
			src: `module test.w2.p1_2_try
pub fn bad(r: Result<Int32, String>) -> Result<Int32, String>
    requires r? > 0
{
    return r
}
`,
			wantCode: "SHR-CONTRACT-IMPURE",
		},

		// --- P1-3: Non-@exclusive Actor ensures Cannot Read self.<state> ---
		{
			name:  "p1_3_non_exclusive_actor_ensures_reads_state",
			layer: LayerWorkflow,
			src: `module test.w2.p1_3_ensures
pub actor Counter() {
    state n: Int32 = 0
    @exclusive
    pub fn inc(self) -> Int32 {
        self.n += 1
        return self.n
    }
    pub fn bad(self) -> Int32
        ensures result == self.n
        effects { stateful }
    {
        return self.inc()
    }
}
`,
			wantCode: "SHR-ACTOR-STATE-DIRECT",
		},

		// --- P1-4: Deferred Constraint Queue ---
		{
			name:  "p1_4_deferred_set_float64_via_generic_call",
			layer: LayerDomain,
			src: `module test.w2.p1_4_set_f64
fn conv<T>(x: List<T>, y: Set<T>) -> Int32 {
    return x.len() + y.len()
}
pub fn bad() -> Int32 {
    let s = Set.new()
    return conv(x: [1.5], y: s)
}
`,
			wantCode: "SHR-TYPE-EQ-001",
		},
		{
			name:  "p1_4_deferred_bound_via_generic_list",
			layer: LayerDomain,
			src: `module test.w2.p1_4_bound
fn mk<T: Eq>() -> List<T> {
    return List.new()
}
pub fn bad() {
    let mut l = mk()
    l.push(1.5)
}
`,
			wantCode: "SHR-TYPE-EQ-001",
		},
		{
			name:  "p1_4_deferred_binary_op_on_unannotated_closure",
			layer: LayerDomain,
			src: `module test.w2.p1_4_binop
pub fn bad() -> String {
    let add = (a, b) => a + b
    return add("x", "y")
}
`,
			wantCode: "SHR-TYPE-OP",
		},

		// --- P1-10: mut self & Actor State in Closures Rejected ---
		{
			name:  "p1_10_mut_self_in_closure_rejected",
			layer: LayerDomain,
			src: `module test.w2.p1_10_mut_self
pub struct P {
    pub x: Int32,
}
pub fn m(mut self: P) -> Int32 {
    let g = () => self.x
    return g()
}
`,
			wantCode: "SHR-MVS-MUT-CAPTURE",
		},
		{
			name:  "p1_10_actor_state_in_closure_rejected",
			layer: LayerWorkflow,
			src: `module test.w2.p1_10_actor_state
pub actor Counter() {
    state count: Int32 = 0
    @exclusive
    pub fn bad(self) -> Int32 {
        let g = () => self.count
        return g()
    }
}
`,
			wantCode: "SHR-MVS-MUT-CAPTURE",
		},

		// --- P1-11: == / != on Structs with Fn Fields & Actors ---
		{
			name:  "p1_11_eq_on_struct_with_fn_field_rejected",
			layer: LayerDomain,
			src: `module test.w2.p1_11_fn_struct
pub struct Hold {
    pub f: fn() -> Int32,
}
pub fn bad(a: Hold, b: Hold) -> Bool {
    return a == b
}
`,
			wantCode: "SHR-TYPE-OP",
		},
		{
			name:  "p1_11_eq_on_actor_rejected",
			layer: LayerWorkflow,
			src: `module test.w2.p1_11_actor_eq
pub actor Counter() {
    state n: Int32 = 0
}
pub fn bad(a: Counter, b: Counter) -> Bool {
    return a == b
}
`,
			wantCode: "SHR-TYPE-OP",
		},
	}

	for _, tc := range singleNeg {
		t.Run(tc.name, func(t *testing.T) {
			prog := CheckSingleSource(tc.name+".sheer", tc.src, tc.layer, false, CheckOptions{})
			assertHasDiagCode(t, prog, tc.wantCode)
		})
	}

	// --- Multi-file P0-2, P0-6, P1-8 Tests ---
	t.Run("p0_2_qualified_layer_violation_and_private_const", func(t *testing.T) {
		inputs := []*FileInput{
			{
				RelPath: "src/service/svc.sheer",
				Layer:   LayerService,
				Source: `module app.svc
const SECRET: Int32 = 42
pub const PUB_VAL: Int32 = 7
pub fn helper() -> Int32 { return SECRET }
`,
			},
			{
				RelPath: "src/domain/dom.sheer",
				Layer:   LayerDomain,
				Source: `module app.dom
pub fn bad() -> Int32 {
    let a = app.svc.SECRET
    let b = app.svc.PUB_VAL
    return a + b + app.svc.helper()
}
`,
			},
		}
		prog := CheckFiles(nil, inputs, CheckOptions{})
		assertHasDiagCode(t, prog, "SHR-LAYER-VIOLATION")
		assertHasDiagCode(t, prog, "SHR-RES-VIS-001")
	})

	t.Run("p0_2_qualified_test_module_from_prod", func(t *testing.T) {
		inputs := []*FileInput{
			{
				RelPath:    "src/workflow/helper_test.sheer",
				Layer:      LayerWorkflow,
				IsTestFile: true,
				Source: `module app.wf.helper_test
pub fn fakeVal() -> Int32 { return 1 }
`,
			},
			{
				RelPath: "src/workflow/prod.sheer",
				Layer:   LayerWorkflow,
				Source: `module app.wf.prod
pub fn bad() -> Int32 {
    return app.wf.helper_test.fakeVal()
}
`,
			},
		}
		prog := CheckFiles(nil, inputs, CheckOptions{})
		assertHasDiagCode(t, prog, "SHR-LAYER-TEST-IMPORT")
	})

	t.Run("p0_6_prod_cannot_use_test_file_effect_or_interface_impl", func(t *testing.T) {
		inputs := []*FileInput{
			{
				RelPath: "src/workflow/defs.sheer",
				Layer:   LayerWorkflow,
				Source: `module app.wf.defs
pub effect Store {
    fn get() -> Int32
}
pub interface Codec {
    fn encode(self) -> String
}
pub struct FakeStore {}
pub struct Item {}
`,
			},
			{
				RelPath:    "src/workflow/defs_test.sheer",
				Layer:      LayerWorkflow,
				IsTestFile: true,
				Source: `module app.wf.defs_test
import app.wf.defs.{Store, Codec, FakeStore, Item}
impl Store for FakeStore {
    fn get(self) -> Int32 { return 1 }
}
impl Codec for Item {
    fn encode(self) -> String { return "x" }
}
`,
			},
			{
				RelPath: "src/workflow/prod.sheer",
				Layer:   LayerWorkflow,
				Source: `module app.wf.prod
import app.wf.defs.{Store, Codec, FakeStore, Item}
fn enc<T: Codec>(x: T) -> String { return x.encode() }
pub fn bad() -> Int32 {
    let _ = enc(Item {})
    return with { Store: FakeStore {} } {
        Store.get()
    }
}
`,
			},
		}
		prog := CheckFiles(nil, inputs, CheckOptions{})
		assertHasDiagCode(t, prog, "SHR-EFFECT-NO-IMPL")
		assertHasDiagCode(t, prog, "SHR-TYPE-BOUND")
	})

	t.Run("p1_8_positive_local_var_shadows_module_name", func(t *testing.T) {
		inputs := []*FileInput{
			{
				RelPath: "src/workflow/ledger.sheer",
				Layer:   LayerWorkflow,
				Source: `module ledger
pub actor Ledger() {
    state n: Int32 = 0
    @exclusive
    pub fn reserve(self, qty: Int32) -> Int32 {
        self.n += qty
        return self.n
    }
}
`,
			},
			{
				RelPath: "src/workflow/caller.sheer",
				Layer:   LayerWorkflow,
				Source: `module caller
import ledger.{Ledger}
pub fn ok(ledger: Ledger) -> Int32
    effects { stateful }
{
    return ledger.reserve(1)
}
`,
			},
		}
		prog := CheckFiles(nil, inputs, CheckOptions{})
		assertZeroDiagnostics(t, prog)
	})

	// --- Positive Wave 2 Regression Tests ---
	singlePos := []struct {
		name  string
		layer Layer
		src   string
	}{
		{
			name:  "p0_1_positive_runall_empty_and_contravariant",
			layer: LayerService,
			src: `module test.w2.p0_1_pos
import std.os.io.{Stdio}
fn runAll<effects E>(fs: List<fn() -> Unit effects { E }>)
    effects { E }
{
    for f in fs {
        f()
    }
}
pub fn okPure() {
    runAll([])
}
pub fn okContra()
    effects { Stdio }
{
    let g: fn(fn() -> Unit) -> Unit effects { Stdio } = (cb: fn() -> Unit effects { Stdio }) => cb()
    g(() => ())
}
`,
		},
		{
			name:  "p0_3_positive_mode_b_if_join_with_both_uses",
			layer: LayerWorkflow,
			src: `module test.w2.p0_3_pos
pub effect Db {
    fn q() -> Int32
}
fn useDb(d: Db) -> Int32
    effects { uses(d) }
{
    return d.q()
}
pub fn ok(c: Bool, a: Db, b: Db) -> Int32
    effects { uses(a), uses(b) }
{
    return useDb(if c { a } else { b })
}
`,
		},
		{
			name:  "p0_5_positive_match_result_derived_handle",
			layer: LayerWorkflow,
			src: `module test.w2.p0_5_pos
pub effect Db {
    fn begin() -> Result<Db, String>
    fn q() -> Int32
}
pub fn ok() -> Int32
    effects { Db }
{
    let r = Db.begin()
    return match r {
        Ok(t) => t.q(),
        Err(_) => 0,
    }
}
`,
		},
		{
			name:  "p0_6_positive_derived_handle_rebinds_without_why",
			layer: LayerWorkflow,
			src: `module test.w2.p0_6_pos
pub effect Db {
    fn begin() -> Result<Db, String>
    fn q() -> Int32
}
pub fn ok() -> Result<Int32, String>
    effects { Db }
{
    let tx = Db.begin()?
    return Ok(with { Db: tx } {
        Db.q()
    })
}
`,
		},
		{
			name:  "p0_8_positive_task_list_inside_same_scope",
			layer: LayerWorkflow,
			src: `module test.w2.p0_8_pos
pub fn ok() -> Int32
    effects { suspends }
{
    return task scope {
        let mut ts = List.new()
        ts.push(spawn { 1 })
        ts[0].await
    }
}
`,
		},
		{
			name:  "p0_9_positive_renamed_and_swapped_generic_receiver_params",
			layer: LayerDomain,
			src: `module test.w2.p0_9_pos
pub struct Box<T> {
    pub v: T,
}
pub fn get<U>(self: Box<U>) -> U {
    return self.v
}
pub struct Pair<A, B> {
    pub first: A,
    pub second: B,
}
pub fn firstVal<B, A>(self: Pair<B, A>) -> B {
    return self.first
}
pub fn ok() -> Int32 {
    let b = Box { v: 10 }
    let p = Pair { first: 20, second: "hi" }
    return b.get() + p.firstVal()
}
`,
		},
		{
			name:  "p0_10_positive_nested_exhaustive_match",
			layer: LayerDomain,
			src: `module test.w2.p0_10_pos
pub enum Pair {
    P(Bool, Bool),
}
pub fn ok(r: Result<Bool, String>, p: Pair) -> Int32 {
    let a = match r {
        Ok(true) => 1,
        Ok(false) => 2,
        Err(_) => 0,
    }
    let b = match p {
        Pair.P(true, true) => 1,
        Pair.P(true, false) => 2,
        Pair.P(false, _) => 3,
    }
    return a + b
}
`,
		},
		{
			name:  "p1_10_positive_self_in_immutable_method_closure",
			layer: LayerDomain,
			src: `module test.w2.p1_10_self_pos
pub struct P {
    pub x: Int32,
}
pub fn m(self: P) -> Int32 {
    let g = (y: Int32) => y + self.x
    return g(1)
}
`,
		},
		{
			name:  "p1_10_positive_try_in_inferred_closure",
			layer: LayerDomain,
			src: `module test.w2.p1_10_try_pos
pub fn ok(r: Result<Int32, String>, o: Option<Int32>) -> Result<Int32, String> {
    let f = (x: Result<Int32, String>) => {
        let v = x?
        Ok(v + 1)
    }
    let g = (y: Option<Int32>) => {
        let v = y?
        Some(v + 2)
    }
    let _ = g(o)
    return f(r)
}
`,
		},
	}

	for _, tc := range singlePos {
		t.Run(tc.name, func(t *testing.T) {
			prog := CheckSingleSource(tc.name+".sheer", tc.src, tc.layer, false, CheckOptions{})
			assertZeroDiagnostics(t, prog)
		})
	}
}

// -----------------------------------------------------------------------------
// Phase 2 Re-Audit Regression Tests (P0-A..P0-E, P1-3, P2)
// -----------------------------------------------------------------------------

func TestPhase2ReAuditTypecheckFixes(t *testing.T) {
	negCases := []struct {
		name     string
		layer    Layer
		src      string
		wantCode string
	}{
		// P0-A: Same-name row variable laundering
		{
			name:  "P0_A_same_name_row_var_launder",
			layer: LayerWorkflow,
			src: `module test.reaudit.p0a_same
fn apply<effects E>(f: fn() -> Unit effects { E })
    effects { E }
{
    f()
}
pub fn launder<effects E>(g: fn() -> Unit effects { E }) {
    apply(g)
}
`,
			wantCode: "SHR-EFFECT-UNDECLARED",
		},
		// P0-A: Different-name foreign row variable returned through generic T
		{
			name:  "P0_A_different_name_foreign_row_var_preserved",
			layer: LayerWorkflow,
			src: `module test.reaudit.p0a_diff
fn pick<T, effects E>(x: T, op: fn() -> Unit effects { E }) -> T
    effects { E }
{
    op()
    return x
}
pub fn outer<effects F>(g: fn() -> Unit effects { F }) {
    let h = pick(x: g, op: () => ())
    h()
}
`,
			wantCode: "SHR-EFFECT-UNDECLARED",
		},
		// P0-A: @exclusive actor method laundering caller row variable
		{
			name:  "P0_A_exclusive_actor_callback_row_var",
			layer: LayerWorkflow,
			src: `module test.reaudit.p0a_actor
fn apply<effects E>(f: fn() -> Unit effects { E })
    effects { E }
{
    f()
}
pub actor Runner() {
    @exclusive
    pub fn run<effects E>(self, g: fn() -> Unit effects { E }) {
        apply(g)
    }
}
`,
			wantCode: "SHR-ACTOR-EXCL-EFFECT",
		},
		// P0-B (1): mut call argument invariance
		{
			name:  "P0_B_mut_arg_invariance",
			layer: LayerWorkflow,
			src: `module test.reaudit.p0b_mut_arg
pub effect Db {
    fn query() -> Int32
}
fn poison(mut xs: List<fn() -> Unit effects { Db }>) {
    xs.push(() => { let _ = Db.query() })
}
pub fn bad() {
    let mut pureList: List<fn() -> Unit> = List.new()
    poison(mut pureList)
}
`,
			wantCode: "SHR-CALL-TYPE",
		},
		// P0-B (2): mut self receiver invariance
		{
			name:  "P0_B_mut_self_invariance",
			layer: LayerWorkflow,
			src: `module test.reaudit.p0b_mut_self
pub effect Db {
    fn query() -> Int32
}
pub struct Bag<T> {
    pub items: List<T>,
}
fn poison(mut self: Bag<fn() -> Unit effects { Db }>) {
    self.items.push(() => { let _ = Db.query() })
}
pub fn bad() {
    let mut b: Bag<fn() -> Unit> = Bag { items: List.new() }
    b.poison()
}
`,
			wantCode: "SHR-TYPE-MISMATCH",
		},
		// P0-B (3): Actor generic invariance
		{
			name:  "P0_B_actor_invariance",
			layer: LayerWorkflow,
			src: `module test.reaudit.p0b_actor
pub effect Db {
    fn query() -> Int32
}
pub actor Cell<T>(init: T) {
    state v: T = init
    @exclusive
    pub fn set(self, x: T) {
        self.v = x
    }
}
fn poisonCell(c: Cell<fn() -> Unit effects { Db }>)
    effects { stateful }
{
    c.set(() => { let _ = Db.query() })
}
pub fn bad()
    effects { stateful }
{
    let c: Cell<fn() -> Unit> = Cell(() => ())
    poisonCell(c)
}
`,
			wantCode: "SHR-CALL-TYPE",
		},
		// P0-B (4a): Contravariant user struct invariance
		{
			name:  "P0_B_contravariant_struct_invariance",
			layer: LayerWorkflow,
			src: `module test.reaudit.p0b_struct
pub effect Db {
    fn query() -> Int32
}
pub struct Sink<T> {
    pub run: fn(T) -> Unit,
}
pub fn bad(s: Sink<fn() -> Unit>) -> Sink<fn() -> Unit effects { Db }> {
    return s
}
`,
			wantCode: "SHR-TYPE-MISMATCH",
		},
		// P0-B (4b): Contravariant user enum invariance
		{
			name:  "P0_B_contravariant_enum_invariance",
			layer: LayerWorkflow,
			src: `module test.reaudit.p0b_enum
pub effect Db {
    fn query() -> Int32
}
pub enum K<T> {
    W(fn(T) -> Unit),
}
pub fn bad(k: K<fn() -> Unit>) -> K<fn() -> Unit effects { Db }> {
    return k
}
`,
			wantCode: "SHR-TYPE-MISMATCH",
		},
		// P0-B (join): if-branch cannot widen invariant user generic Sink<T>
		{
			name:  "P0_B_join_invariant_struct_rejected",
			layer: LayerWorkflow,
			src: `module test.reaudit.p0b_join
pub effect Db {
    fn query() -> Int32
}
pub struct Sink<T> {
    pub run: fn(T) -> Unit,
}
pub fn bad(c: Bool, a: Sink<fn() -> Unit>, b: Sink<fn() -> Unit effects { Db }>) {
    let _ = if c { a } else { b }
}
`,
			wantCode: "SHR-TYPE-MISMATCH",
		},
		// P0-C (1): OR-pattern merges FnType effects via joinTypes
		{
			name:  "P0_C_or_pattern_preserves_effects",
			layer: LayerWorkflow,
			src: `module test.reaudit.p0c_orpat
pub effect Db {
    fn query() -> Int32
}
pub enum X {
    A(fn() -> Unit),
    B(fn() -> Unit effects { Db }),
}
pub fn bad(x: X) {
    match x {
        X.A(g) | X.B(g) => g(),
    }
}
`,
			wantCode: "SHR-EFFECT-UNDECLARED",
		},
		// P0-C (2a): `?` error type uses checkSubtype (cannot drop effects)
		{
			name:  "P0_C_try_named_fn_cannot_drop_effects",
			layer: LayerWorkflow,
			src: `module test.reaudit.p0c_try_named
pub effect Db {
    fn query() -> Int32
}
pub fn bad(r: Result<Int32, fn() -> Unit effects { Db }>) -> Result<Int32, fn() -> Unit> {
    let v = r?
    return Ok(v)
}
`,
			wantCode: "SHR-EFFECT-UNDECLARED",
		},
		// P0-C (2b): Multiple `?` in inferred closure join error effects (never drop effects)
		{
			name:  "P0_C_try_inferred_closure_joins_effects",
			layer: LayerWorkflow,
			src: `module test.reaudit.p0c_try_closure
pub effect Db {
    fn query() -> Int32
}
pub fn bad(r1: Result<Int32, fn() -> Unit>, r2: Result<Int32, fn() -> Unit effects { Db }>) {
    let c = () => {
        let _ = r1?
        let _ = r2?
        Ok(1)
    }
    match c() {
        Ok(_) => (),
        Err(g) => g(),
    }
}
`,
			wantCode: "SHR-EFFECT-UNDECLARED",
		},
		// P0-C (3): Quantifier annotation checks subtyping (cannot drop effects)
		{
			name:  "P0_C_quantifier_cannot_drop_effects",
			layer: LayerWorkflow,
			src: `module test.reaudit.p0c_quant
pub effect Db {
    fn query() -> Bool
}
pub fn bad(dbFns: List<fn() -> Bool effects { Db }>) -> Bool {
    return forall g: fn() -> Bool in dbFns => g()
}
`,
			wantCode: "SHR-EFFECT-UNDECLARED",
		},
		// P0-D (1): Mixed provenance join bypass on @sealed effect rejected
		{
			name:  "P0_D_mixed_provenance_sealed_shadow_rejected",
			layer: LayerWorkflow,
			src: `module test.reaudit.p0d_sealed
@sealed
pub effect Auth {
    fn narrow() -> Auth
    fn check()
}
pub fn bad(p: Auth)
    effects { Auth, uses(p) }
{
    with { Auth: if false { Auth.narrow() } else { p } } {
        Auth.check()
    }
}
`,
			wantCode: "SHR-EFFECT-SEALED-SHADOW",
		},
		// P0-D (2): Mixed provenance join bypass on non-sealed effect without @why rejected
		{
			name:  "P0_D_mixed_provenance_unsealed_shadow_rejected",
			layer: LayerWorkflow,
			src: `module test.reaudit.p0d_unsealed
pub effect Db {
    fn sub() -> Db
    fn ping()
}
pub fn bad(p: Db)
    effects { Db, uses(p) }
{
    with { Db: if false { Db.sub() } else { p } } {
        Db.ping()
    }
}
`,
			wantCode: "SHR-EFFECT-SHADOW",
		},
		// P0-E: Nested non-exhaustive match still rejected
		{
			name:  "P0_E_nested_nonexhaustive_still_rejected",
			layer: LayerDomain,
			src: `module test.reaudit.p0e_nonexh
pub fn bad(r: Result<Bool, String>) -> Int32 {
    return match r {
        Ok(true) => 1,
        Err("a") => 2,
    }
}
`,
			wantCode: "SHR-MATCH-NONEXHAUSTIVE",
		},
		// P0-E: Non-exhaustive recursive Tree match still rejected
		{
			name:  "P0_E_recursive_tree_nonexhaustive_rejected",
			layer: LayerDomain,
			src: `module test.reaudit.p0e_tree_nonexh
pub enum Tree {
    Leaf,
    Node(Tree, Tree),
}
pub fn bad(t: Tree) -> Int32 {
    return match t {
        Tree.Leaf => 1,
        Tree.Node(Tree.Leaf, _) => 2,
    }
}
`,
			wantCode: "SHR-MATCH-NONEXHAUSTIVE",
		},
		// P1-3: Actor state forward reference rejected
		{
			name:  "P1_3_actor_state_forward_ref_rejected",
			layer: LayerWorkflow,
			src: `module test.reaudit.p1_3_fwd
pub actor Bad() {
    state a: Int32 = self.b
    state b: Int32 = self.a
}
`,
			wantCode: "SHR-ACTOR-STATE-UNINIT",
		},
		// P1-3: Actor state self reference rejected
		{
			name:  "P1_3_actor_state_self_ref_rejected",
			layer: LayerWorkflow,
			src: `module test.reaudit.p1_3_self
pub actor Bad() {
    state a: Int32 = self.a
}
`,
			wantCode: "SHR-ACTOR-STATE-UNINIT",
		},
		// P2: const initializer with return rejected
		{
			name:  "P2_const_return_rejected",
			layer: LayerDomain,
			src: `module test.reaudit.p2_const_ret
pub const A: Int32 = {
    return 3
}
`,
			wantCode: "SHR-CONTRACT-IMPURE",
		},
	}

	for _, tc := range negCases {
		t.Run(tc.name, func(t *testing.T) {
			prog := CheckSingleSource(tc.name+".sheer", tc.src, tc.layer, false, CheckOptions{})
			assertHasDiagCode(t, prog, tc.wantCode)
		})
	}

	// Build a wide 29-Bool variant match to ensure Maranget default-matrix avoids 2^29 blowup.
	boolTypes := strings.TrimSuffix(strings.Repeat("Bool, ", 29), ", ")
	wilds28 := strings.Repeat(", _", 28)
	wideBoolSrc := "module test.reaudit.p0e_wide_bool\n" +
		"pub enum Wide { V(" + boolTypes + ") }\n" +
		"pub fn ok(w: Wide) -> Int32 {\n" +
		"    return match w {\n" +
		"        Wide.V(true" + wilds28 + ") => 1,\n" +
		"        Wide.V(false" + wilds28 + ") => 2,\n" +
		"    }\n" +
		"}\n"

	posCases := []struct {
		name  string
		layer Layer
		src   string
	}{
		// P0-A positive: valid row-var pass-through with declared effects { E }
		{
			name:  "P0_A_pos_valid_row_passthrough",
			layer: LayerWorkflow,
			src: `module test.reaudit.p0a_pos
fn apply<effects E>(f: fn() -> Unit effects { E })
    effects { E }
{
    f()
}
fn pick<T, effects E>(x: T, op: fn() -> Unit effects { E }) -> T
    effects { E }
{
    op()
    return x
}
pub fn ok1<effects E>(g: fn() -> Unit effects { E })
    effects { E }
{
    apply(g)
}
pub fn ok2<effects F>(g: fn() -> Unit effects { F })
    effects { F }
{
    let h = pick(x: g, op: () => ())
    h()
}
`,
		},
		// P0-B positive: immutable Prelude List/Option/Result remain covariant
		{
			name:  "P0_B_pos_prelude_containers_covariant",
			layer: LayerWorkflow,
			src: `module test.reaudit.p0b_pos
pub effect Db {
    fn query() -> Int32
}
fn runAll<effects E>(fs: List<fn() -> Unit effects { E }>)
    effects { E }
{
    for f in fs {
        f()
    }
}
pub fn ok(pureList: List<fn() -> Unit>) -> Result<Option<fn() -> Unit effects { Db }>, String>
    effects { Db }
{
    let widened: List<fn() -> Unit effects { Db }> = pureList
    runAll(widened)
    runAll([() => { let _ = Db.query() }])
    let opt: Option<fn() -> Unit> = Some(() => ())
    return Ok(opt)
}
`,
		},
		// P0-D positive: diamond of genuinely ambient-derived handles allowed
		{
			name:  "P0_D_pos_ambient_derived_diamond",
			layer: LayerWorkflow,
			src: `module test.reaudit.p0d_pos
@sealed
pub effect Auth {
    fn narrow() -> Auth
    fn check()
}
pub fn ok(c: Bool)
    effects { Auth }
{
    let a = Auth.narrow()
    let b = Auth.narrow()
    with { Auth: if c { a } else { b } } {
        Auth.check()
    }
}
`,
		},
		// P0-E positive: recursive Tree match (constructors, wildcard, Option<Tree>)
		{
			name:  "P0_E_pos_recursive_tree_and_option",
			layer: LayerDomain,
			src: `module test.reaudit.p0e_tree_pos
pub enum Tree {
    Leaf,
    Node(Tree, Tree),
}
pub fn size(t: Tree) -> Int32 {
    return match t {
        Tree.Leaf => 1,
        Tree.Node(l, r) => size(l) + size(r),
    }
}
pub fn wild(t: Tree) -> Int32 {
    return match t {
        _ => 0,
    }
}
pub fn optSize(ot: Option<Tree>) -> Int32 {
    return match ot {
        None => 0,
        Some(t) => size(t),
    }
}
`,
		},
		// P0-E positive: V(Bool x 29) wildcard fast-path
		{
			name:  "P0_E_pos_wide_bool_29_fast",
			layer: LayerDomain,
			src:   wideBoolSrc,
		},
		// P1-3 positive: actor state init reading earlier state field & ctor param
		{
			name:  "P1_3_pos_actor_state_earlier_field",
			layer: LayerWorkflow,
			src: `module test.reaudit.p1_3_pos
pub actor Good(n: Int32) {
    state a: Int32 = n
    state b: Int32 = self.a + 1
    invariant self.b == self.a + 1
}
`,
		},
		// P2 positive: polymorphic int literal inside generic struct matches specialized impl
		{
			name:  "P2_pos_box_int_literal_impl_dispatch",
			layer: LayerDomain,
			src: `module test.reaudit.p2_lit_impl
pub interface Enc {
    fn enc(self) -> Int32
}
pub struct Box<T> {
    pub v: T,
}
impl Enc for Box<Int32> {
    fn enc(self) -> Int32 {
        return self.v
    }
}
pub fn ok() -> Int32 {
    return Box { v: 1 }.enc()
}
`,
		},
	}

	for _, tc := range posCases {
		t.Run(tc.name, func(t *testing.T) {
			prog := CheckSingleSource(tc.name+".sheer", tc.src, tc.layer, false, CheckOptions{})
			assertZeroDiagnostics(t, prog)
		})
	}
}

func TestFinalReAuditFixes(t *testing.T) {
	negCases := []struct {
		name     string
		layer    Layer
		src      string
		wantCode string
	}{
		// P0-1: Opus's exact victim / attacker counterexample — `?` inside closure must NOT mutate r1's shared NamedType.Args[1]
		{
			name:  "P0_1_try_expr_no_inplace_mutation_victim_attacker",
			layer: LayerWorkflow,
			src: `module test.finalaudit.p0_1_victim
pub effect Db {
    fn ping()
}
pub fn victim(c: Bool, r1: Result<Int32, fn() -> Unit>, r2: Result<Int32, fn() -> Unit effects { Db }>) {
    match r1 {
        Ok(_) => (),
        Err(g) => g(),
    }
    let _k = () => {
        if c {
            return r1
        }
        let _ = r2?
        return Ok(1)
    }
}
pub fn attacker(r2: Result<Int32, fn() -> Unit effects { Db }>) {
    victim(c: false, r1: r2, r2: r2)
}
`,
			wantCode: "SHR-EFFECT-UNDECLARED",
		},
		// P0-1: Struct-field variant — returning h.r followed by r2? must NOT corrupt Holder.r's declared type
		{
			name:  "P0_1_try_expr_no_inplace_mutation_struct_field",
			layer: LayerWorkflow,
			src: `module test.finalaudit.p0_1_struct
pub effect Db {
    fn ping()
}
pub struct Holder {
    pub r: Result<Int32, fn() -> Unit>,
}
pub fn poisonHolder(c: Bool, h: Holder, r2: Result<Int32, fn() -> Unit effects { Db }>) {
    let _k = () => {
        if c {
            return h.r
        }
        let _ = r2?
        return Ok(1)
    }
}
pub fn attackerHolder(r2: Result<Int32, fn() -> Unit effects { Db }>) {
    let _h = Holder { r: r2 }
}
`,
			wantCode: "SHR-EFFECT-UNDECLARED",
		},
		// P0-1: @exclusive actor method variant
		{
			name:  "P0_1_try_expr_no_inplace_mutation_exclusive_actor",
			layer: LayerWorkflow,
			src: `module test.finalaudit.p0_1_actor
pub effect Db {
    fn ping()
}
pub actor Vault() {
    @exclusive
    pub fn victim(self, c: Bool, r1: Result<Int32, fn() -> Unit>, r2: Result<Int32, fn() -> Unit effects { Db }>) {
        match r1 {
            Ok(_) => (),
            Err(g) => g(),
        }
        let _k = () => {
            if c {
                return r1
            }
            let _ = r2?
            return Ok(1)
        }
    }
}
pub fn attacker(v: Vault, r2: Result<Int32, fn() -> Unit effects { Db }>)
    effects { stateful }
{
    v.victim(c: false, r1: r2, r2: r2)
}
`,
			wantCode: "SHR-EFFECT-UNDECLARED",
		},
		// P0-2: Opus's exact noop / poison if-branch counterexample (joinTypes mut param invariance)
		{
			name:  "P0_2_join_mut_fn_param_if_rejected",
			layer: LayerWorkflow,
			src: `module test.finalaudit.p0_2_if
pub effect Db {
    fn ping()
}
fn noop(mut f: fn() -> Unit) {}
fn poison(mut f: fn() -> Unit effects { Db }) {
    f = () => Db.ping()
}
pub fn bad(c: Bool) {
    let mut g: fn() -> Unit = () => ()
    let h = if c { noop } else { poison }
    h(mut g)
    g()
}
`,
			wantCode: "SHR-TYPE-MISMATCH",
		},
		// P0-2: List literal variant [noop, poison]
		{
			name:  "P0_2_join_mut_fn_param_list_rejected",
			layer: LayerWorkflow,
			src: `module test.finalaudit.p0_2_list
pub effect Db {
    fn ping()
}
fn noop(mut f: fn() -> Unit) {}
fn poison(mut f: fn() -> Unit effects { Db }) {
    f = () => Db.ping()
}
pub fn bad() {
    let _fs = [noop, poison]
}
`,
			wantCode: "SHR-TYPE-MISMATCH",
		},
		// P0-2: match arms variant inside @exclusive actor method
		{
			name:  "P0_2_join_mut_fn_param_exclusive_actor_match_rejected",
			layer: LayerWorkflow,
			src: `module test.finalaudit.p0_2_actor
pub effect Db {
    fn ping()
}
fn noop(mut f: fn() -> Unit) {}
fn poison(mut f: fn() -> Unit effects { Db }) {
    f = () => Db.ping()
}
pub actor Box() {
    @exclusive
    pub fn bad(self, c: Bool) {
        let mut g: fn() -> Unit = () => ()
        let h = match c {
            true => noop,
            false => poison,
        }
        h(mut g)
        g()
    }
}
`,
			wantCode: "SHR-TYPE-MISMATCH",
		},
		// P1-A negative: under-annotated CPS param rejected
		{
			name:  "P1_A_cps_under_annotated_rejected",
			layer: LayerWorkflow,
			src: `module test.finalaudit.p1_a_under
pub effect Db {
    fn ping()
}
fn withOp<effects E>(
    op: fn() -> Unit effects { E },
    k: fn(fn() -> Unit effects { E }) -> Unit effects { E }
)
    effects { E }
{
    k(op)
}
pub fn bad()
    effects { Db }
{
    withOp(op: () => Db.ping(), k: (j: fn() -> Unit) => j())
}
`,
			wantCode: "SHR-EFFECT-UNDECLARED",
		},
		// P1-A negative: reversed argument order under-annotated CPS param rejected
		{
			name:  "P1_A_cps_rev_under_annotated_rejected",
			layer: LayerWorkflow,
			src: `module test.finalaudit.p1_a_rev_under
pub effect Db {
    fn ping()
}
fn withOpRev<effects E>(
    k: fn(fn() -> Unit effects { E }) -> Unit effects { E },
    op: fn() -> Unit effects { E }
)
    effects { E }
{
    k(op)
}
pub fn bad()
    effects { Db }
{
    withOpRev(k: (j: fn() -> Unit) => j(), op: () => Db.ping())
}
`,
			wantCode: "SHR-EFFECT-UNDECLARED",
		},
		// P1-A negative: P0-A launder (same-name foreign E) still rejected
		{
			name:  "P1_A_launder_same_name_still_rejected",
			layer: LayerWorkflow,
			src: `module test.finalaudit.p1_a_launder
fn apply<effects E>(f: fn() -> Unit effects { E })
    effects { E }
{
    f()
}
pub fn launder<effects E>(g: fn() -> Unit effects { E }) {
    apply(g)
}
`,
			wantCode: "SHR-EFFECT-UNDECLARED",
		},
		// P1-A negative: pick / outer (different-name foreign F) still rejected
		{
			name:  "P1_A_pick_diff_name_still_rejected",
			layer: LayerWorkflow,
			src: `module test.finalaudit.p1_a_pick
fn pick<T, effects E>(x: T, op: fn() -> Unit effects { E }) -> T
    effects { E }
{
    op()
    return x
}
pub fn outer<effects F>(g: fn() -> Unit effects { F }) {
    let h = pick(x: g, op: () => ())
    h()
}
`,
			wantCode: "SHR-EFFECT-UNDECLARED",
		},
		// P1-A negative: @exclusive actor method calling CPS with ambient effect rejected
		{
			name:  "P1_A_exclusive_actor_cps_rejected",
			layer: LayerWorkflow,
			src: `module test.finalaudit.p1_a_excl
pub effect Db {
    fn ping()
}
fn withOp<effects E>(
    op: fn() -> Unit effects { E },
    k: fn(fn() -> Unit effects { E }) -> Unit effects { E }
)
    effects { E }
{
    k(op)
}
pub actor A() {
    @exclusive
    pub fn bad(self) {
        withOp(op: () => Db.ping(), k: (j) => j())
    }
}
`,
			wantCode: "SHR-ACTOR-EXCL-EFFECT",
		},
		// P1-C: Generic interface bound preserved when function used as value
		{
			name:  "P1_C_fn_value_interface_bound_rejected",
			layer: LayerDomain,
			src: `module test.finalaudit.p1_c_iface
pub interface Enc {
    fn enc(self) -> String
}
fn g<T: Enc>(x: T) -> String {
    return x.enc()
}
pub fn bad() -> String {
    let f = g
    return f("str")
}
`,
			wantCode: "SHR-TYPE-BOUND",
		},
		// P1-C: Generic Ord bound preserved when function used as value
		{
			name:  "P1_C_fn_value_ord_bound_rejected",
			layer: LayerDomain,
			src: `module test.finalaudit.p1_c_ord
fn lt<T: Ord>(a: T, b: T) -> Bool {
    return a < b
}
pub fn bad() -> Bool {
    let f = lt
    return f(() => (), () => ())
}
`,
			wantCode: "SHR-TYPE-BOUND",
		},
		// P1-C: Polymorphic int literal passed to bounded function value still checked
		{
			name:  "P1_C_fn_value_intlit_bound_rejected",
			layer: LayerDomain,
			src: `module test.finalaudit.p1_c_intlit
pub interface Enc {
    fn enc(self) -> String
}
fn g<T: Enc>(x: T) -> String {
    return x.enc()
}
pub fn bad() -> String {
    let f = g
    return f(1)
}
`,
			wantCode: "SHR-TYPE-BOUND",
		},
		// P2-1 negative: const initializer with return outside closure STILL rejected
		{
			name:  "P2_1_const_direct_return_still_rejected",
			layer: LayerDomain,
			src: `module test.finalaudit.p2_1_neg
pub const A: Int32 = {
    return 3
}
`,
			wantCode: "SHR-CONTRACT-IMPURE",
		},
	}

	for _, tc := range negCases {
		t.Run(tc.name, func(t *testing.T) {
			prog := CheckSingleSource(tc.name+".sheer", tc.src, tc.layer, false, CheckOptions{})
			assertHasDiagCode(t, prog, tc.wantCode)
		})
	}

	posCases := []struct {
		name  string
		layer Layer
		src   string
	}{
		// P0-1 positive: closure-before-match leaves r1 unmutated and pure
		{
			name:  "P0_1_pos_closure_before_match",
			layer: LayerWorkflow,
			src: `module test.finalaudit.p0_1_pos
pub effect Db {
    fn ping()
}
pub fn ok(c: Bool, r1: Result<Int32, fn() -> Unit>, r2: Result<Int32, fn() -> Unit effects { Db }>) {
    let _k = () => {
        if c {
            return r1
        }
        let _ = r2?
        return Ok(1)
    }
    match r1 {
        Ok(_) => (),
        Err(g) => g(),
    }
}
`,
		},
		// P1-A positive: CPS higher-order row-polymorphic calls (unannotated, annotated, reversed, two-row, async)
		{
			name:  "P1_A_pos_cps_row_poly",
			layer: LayerWorkflow,
			src: `module test.finalaudit.p1_a_pos
pub effect Db {
    fn ping()
}
fn withOp<effects E>(
    op: fn() -> Unit effects { E },
    k: fn(fn() -> Unit effects { E }) -> Unit effects { E }
)
    effects { E }
{
    k(op)
}
fn withOpRev<effects E>(
    k: fn(fn() -> Unit effects { E }) -> Unit effects { E },
    op: fn() -> Unit effects { E }
)
    effects { E }
{
    k(op)
}
fn withAsyncOp<effects E>(
    op: fn() -> Unit effects { suspends, E },
    k: fn(fn() -> Unit effects { suspends, E }) -> Unit effects { suspends, E }
)
    effects { suspends, E }
{
    k(op).await
}
fn cross<effects E1, effects E2>(
    op: fn() -> Unit effects { E1 },
    k: fn(fn() -> Unit effects { E1 }) -> Unit effects { E2 }
)
    effects { E2 }
{
    k(op)
}
pub fn okPure() {
    withOp(op: () => (), k: (j) => j())
    withOp(op: () => (), k: (j: fn() -> Unit) => j())
}
pub fn okDb()
    effects { Db }
{
    withOp(op: () => Db.ping(), k: (j) => j())
    withOp(op: () => Db.ping(), k: (j: fn() -> Unit effects { Db }) => j())
    withOpRev(k: (j: fn() -> Unit effects { Db }) => j(), op: () => Db.ping())
    cross(op: () => Db.ping(), k: (j) => j())
}
pub fn okAsync(step: fn() -> Unit effects { suspends })
    effects { suspends, Db }
{
    withAsyncOp(op: () => {
        Db.ping()
        step().await
    }, k: (j) => j().await).await
    withAsyncOp(op: () => {
        Db.ping()
        step().await
    }, k: (j: fn() -> Unit effects { suspends, Db }) => j().await).await
}
`,
		},
		// P1-C positive: function value with satisfied generic bound
		{
			name:  "P1_C_pos_fn_value_valid_bound",
			layer: LayerDomain,
			src: `module test.finalaudit.p1_c_pos
pub interface Enc {
    fn enc(self) -> String
}
pub struct ValidEnc {}
impl Enc for ValidEnc {
    fn enc(self) -> String {
        return "ok"
    }
}
fn g<T: Enc>(x: T) -> String {
    return x.enc()
}
pub fn ok() -> String {
    let f = g
    return f(ValidEnc {})
}
`,
		},
		// P2-1 positive: const closures with return and `?`
		{
			name:  "P2_1_pos_const_closures",
			layer: LayerDomain,
			src: `module test.finalaudit.p2_1_pos
pub const F: fn(Int32) -> Int32 = (x) => {
    return x + 1
}
pub const TRY_F: fn(Result<Int32, String>) -> Result<Int32, String> = (r) => {
    let v = r?
    return Ok(v + 1)
}
`,
		},
	}

	for _, tc := range posCases {
		t.Run(tc.name, func(t *testing.T) {
			prog := CheckSingleSource(tc.name+".sheer", tc.src, tc.layer, false, CheckOptions{})
			assertZeroDiagnostics(t, prog)
		})
	}

	// P0-2: direct unit check that both joinTypes and meetTypes treat mut FnType params as invariant
	t.Run("P0_2_meet_and_join_mut_param_invariant_unit", func(t *testing.T) {
		tc := &typeChecker{intLits: make(map[int]*intLitInfo)}
		pureFn := &FnType{Return: TypeUnit, Effects: EmptyEffectRow()}
		dbFn := &FnType{Return: TypeUnit, Effects: NewEffectRow(NamedEffectAtom("m", "Db"))}
		mutPure := &FnType{
			Params:  []FnParamType{{Name: "f", Type: pureFn, Mutable: true}},
			Return:  TypeUnit,
			Effects: EmptyEffectRow(),
		}
		mutDb := &FnType{
			Params:  []FnParamType{{Name: "f", Type: dbFn, Mutable: true}},
			Return:  TypeUnit,
			Effects: EmptyEffectRow(),
		}
		if _, ok := tc.joinTypes(mutPure, mutDb); ok {
			t.Fatalf("expected joinTypes to reject mismatched mut FnType parameters")
		}
		if _, ok := tc.meetTypes(mutPure, mutDb); ok {
			t.Fatalf("expected meetTypes to reject mismatched mut FnType parameters")
		}
		if _, ok := tc.meetTypes(mutPure, mutPure); !ok {
			t.Fatalf("expected meetTypes to accept identical mut FnType parameters")
		}
	})

	// P2-2: Diagonal pattern (25 Booleans + trailing wildcard) completes fast without exponential blowup
	t.Run("P2_2_pos_diagonal_pattern_25_fast", func(t *testing.T) {
		const n = 25
		boolTypes := strings.TrimSuffix(strings.Repeat("Bool, ", n), ", ")
		var arms strings.Builder
		for i := 0; i < n; i++ {
			arms.WriteString("        Diag.V(")
			for j := 0; j < n; j++ {
				if j > 0 {
					arms.WriteString(", ")
				}
				if i == j {
					arms.WriteString("true")
				} else {
					arms.WriteString("_")
				}
			}
			arms.WriteString(") => 1,\n")
		}
		arms.WriteString("        _ => 0,\n")
		src := "module test.finalaudit.p2_2_diag\n" +
			"pub enum Diag { V(" + boolTypes + ") }\n" +
			"pub fn ok(d: Diag) -> Int32 {\n" +
			"    return match d {\n" +
			arms.String() +
			"    }\n" +
			"}\n"

		start := time.Now()
		prog := CheckSingleSource("p2_2_diag.sheer", src, LayerDomain, false, CheckOptions{})
		elapsed := time.Since(start)
		t.Logf("25-column diagonal pattern exhaustiveness checked in %v", elapsed)
		assertZeroDiagnostics(t, prog)
		if elapsed > 2*time.Second {
			t.Fatalf("diagonal pattern check took too long: %v", elapsed)
		}
	})

	// P2-2: 70-field variant with wildcards passes without hitting maxPatternMatrixDepth (64)
	t.Run("P2_2_pos_70_field_variant_fast", func(t *testing.T) {
		const n = 70
		fieldTypes := strings.Repeat("Int32, ", n-1) + "Bool"
		wilds69 := strings.Repeat("_, ", n-1)
		src := "module test.finalaudit.p2_2_wide70\n" +
			"pub enum Wide70 { V(" + fieldTypes + ") }\n" +
			"pub fn ok(w: Wide70) -> Int32 {\n" +
			"    return match w {\n" +
			"        Wide70.V(" + wilds69 + "true) => 1,\n" +
			"        Wide70.V(" + wilds69 + "false) => 2,\n" +
			"    }\n" +
			"}\n"

		start := time.Now()
		prog := CheckSingleSource("p2_2_wide70.sheer", src, LayerDomain, false, CheckOptions{})
		elapsed := time.Since(start)
		t.Logf("70-field variant exhaustiveness checked in %v", elapsed)
		assertZeroDiagnostics(t, prog)
		if elapsed > 2*time.Second {
			t.Fatalf("70-field variant check took too long: %v", elapsed)
		}
	})
}

func TestPhase2Condition2PostTypecheckConstCycles(t *testing.T) {
	t.Run("neg_type_wrapper_where_direct_cycle", func(t *testing.T) {
		src := `module test.cond2.where_direct
pub type D(Int32) where value <= MAX
pub const MAX: Int32 = match D.from(3) {
    Ok(d) => d.value(),
    Err(_) => 0,
}
`
		prog := CheckSingleSource("where_direct.sheer", src, LayerDomain, false, CheckOptions{})
		assertHasDiagCode(t, prog, "SHR-CONST-CYCLE")
	})

	t.Run("neg_type_wrapper_where_via_helper_fn", func(t *testing.T) {
		src := `module test.cond2.where_helper
pub type D(Int32) where value <= MAX
fn makeD(n: Int32) -> Result<D, String> {
    return D.from(n)
}
pub const MAX: Int32 = match makeD(3) {
    Ok(d) => d.value(),
    Err(_) => 0,
}
`
		prog := CheckSingleSource("where_helper.sheer", src, LayerDomain, false, CheckOptions{})
		assertHasDiagCode(t, prog, "SHR-CONST-CYCLE")
	})

	t.Run("neg_while_loop_invariant_cycle", func(t *testing.T) {
		src := `module test.cond2.while_inv
fn compute() -> Int32 {
    let mut i: Int32 = 0
    while i < 1
        invariant i <= LIM
        decreases 1 - i
    {
        i = i + 1
    }
    return i
}
pub const LIM: Int32 = compute()
`
		prog := CheckSingleSource("while_inv.sheer", src, LayerDomain, false, CheckOptions{})
		assertHasDiagCode(t, prog, "SHR-CONST-CYCLE")
	})

	t.Run("neg_while_loop_decreases_cycle", func(t *testing.T) {
		src := `module test.cond2.while_dec
fn compute() -> Int32 {
    let mut i: Int32 = 0
    while i < 1
        decreases LIM - i
    {
        i = i + 1
    }
    return i
}
pub const LIM: Int32 = compute()
`
		prog := CheckSingleSource("while_dec.sheer", src, LayerDomain, false, CheckOptions{})
		assertHasDiagCode(t, prog, "SHR-CONST-CYCLE")
	})

	t.Run("neg_for_loop_invariant_and_decreases_cycle", func(t *testing.T) {
		src := `module test.cond2.for_inv
fn compute() -> Int32 {
    let mut acc: Int32 = 0
    for x in 0..<2
        invariant x <= LIM
        decreases 2 - x
    {
        acc = acc + x
    }
    return acc
}
pub const LIM: Int32 = compute()
`
		prog := CheckSingleSource("for_inv.sheer", src, LayerDomain, false, CheckOptions{})
		assertHasDiagCode(t, prog, "SHR-CONST-CYCLE")
	})

	t.Run("pos_unrelated_same_named_value_method_no_false_positive", func(t *testing.T) {
		src := `module test.cond2.no_fp_local
pub struct Buf {
    pub a: Int32,
}
pub fn value(self: Buf) -> Int32 {
    return self.a + LIM
}
pub type D(Int32) where value >= 0
pub const LIM: Int32 = match D.from(3) {
    Ok(d) => d.value(),
    Err(_) => 0,
}
`
		prog := CheckSingleSource("no_fp_local.sheer", src, LayerDomain, false, CheckOptions{})
		assertZeroDiagnostics(t, prog)
	})

	t.Run("pos_unrelated_external_module_same_named_method_no_false_positive", func(t *testing.T) {
		m := &Manifest{
			PackageName: "cond2",
			Version:     "0.0.1",
			Edition:     "2026",
			Layers: LayerConfig{
				Domain:   []string{"src/domain/**"},
				Workflow: []string{"src/workflow/**"},
				Service:  []string{"src/service/**"},
			},
		}
		inputs := []*FileInput{
			{
				RelPath: "src/domain/lim.sheer",
				Source: `module app.lim
pub type D(Int32) where value >= 0
pub const LIM: Int32 = match D.from(3) {
    Ok(d) => d.value(),
    Err(_) => 0,
}
`,
			},
			{
				RelPath: "src/domain/other.sheer",
				Source: `module app.other
import app.lim.{LIM}
pub struct Other {
    pub a: Int32,
}
pub fn value(self: Other) -> Int32 {
    return self.a + LIM
}
`,
			},
		}
		extInputs := []*FileInput{
			{
				RelPath:    "packages/thirdparty/other.sheer",
				Package:    "thirdparty.other",
				IsExternal: true,
				Source: `module thirdparty.other
pub struct ExtOther {
    pub a: Int32,
}
pub fn value(self: ExtOther) -> Int32 {
    return self.a
}
`,
			},
		}
		prog := CheckFiles(m, inputs, CheckOptions{ExternalInputs: extInputs})
		assertZeroDiagnostics(t, prog)
	})
}

func TestSirP16NestedMutAliasInSiblingCallArgs(t *testing.T) {
	negCases := []struct {
		name string
		src  string
	}{
		{
			name: "nested_mut_call_in_sibling_arg",
			src: `module test.p16.nested_mut_call
fn takeLast(mut a: Int32) -> Int32 {
    a += 1
    return a
}
fn add(mut a: Int32, b: Int32) -> Int32 {
    a += b
    return a
}
pub fn bad() -> Int32 {
    let mut a = 10
    return add(a: mut a, b: takeLast(mut a))
}
`,
		},
		{
			name: "nested_if_assign_in_sibling_arg",
			src: `module test.p16.nested_if_assign
fn add(mut a: Int32, b: Int32) -> Int32 {
    a += b
    return a
}
pub fn bad() -> Int32 {
    let mut a = 10
    return add(a: mut a, b: if true {
        a = 100
        1
    } else {
        2
    })
}
`,
		},
		{
			name: "nested_if_read_in_sibling_arg",
			src: `module test.p16.nested_if_read
fn take(mut xs: List<Int32>, other: List<Int32>) -> Int32 {
    xs.push(1)
    return xs.len() + other.len()
}
pub fn bad() -> Int32 {
    let mut xs = [1, 2]
    return take(xs: mut xs, other: if true { xs } else { xs })
}
`,
		},
		{
			name: "mut_recv_index_arg_alias",
			src: `module test.p16.mut_recv_index
pub fn bad() -> Int32 {
    let mut xs = [10, 20]
    xs.push(xs[0])
    return xs.len()
}
`,
		},
		{
			name: "nested_block_assign_before_mut_arg",
			src: `module test.p16.nested_block_before
fn add(b: Int32, mut a: Int32) -> Int32 {
    a += b
    return a
}
pub fn bad() -> Int32 {
    let mut a = 10
    return add(b: {
        a += 5
        1
    }, a: mut a)
}
`,
		},
		{
			name: "nested_method_call_receiver_overlap",
			src: `module test.p16.nested_method_recv
pub struct Pair {
    pub x: Int32,
    pub y: Int32,
}
fn bump(mut self: Pair) -> Int32 {
    self.x += 1
    return self.x
}
fn add(mut a: Int32, b: Int32) -> Int32 {
    a += b
    return a
}
pub fn bad() -> Int32 {
    let mut p = Pair { x: 1, y: 2 }
    return add(a: mut p.x, b: p.bump())
}
`,
		},
		{
			name: "nested_self_method_call_receiver_overlap",
			src: `module test.p16.nested_self_method_recv
pub struct Pair {
    pub x: Int32,
    pub y: Int32,
}
fn reset(mut self: Pair) -> Int32 {
    self.x = 0
    return self.y
}
fn add(mut a: Int32, b: Int32) -> Int32 {
    a += b
    return a
}
pub fn bad(mut self: Pair) -> Int32 {
    return add(a: mut self.x, b: self.reset())
}
`,
		},
		{
			name: "mut_field_recv_sibling_parent_method_call",
			src: `module test.p16.mut_field_recv_parent_method
pub struct Boxed {
    pub xs: List<Int32>,
}
fn cnt(self: Boxed) -> Int32 {
    return self.xs.len()
}
pub fn bad() -> Int32 {
    let mut p = Boxed { xs: [1, 2] }
    p.xs.push(p.cnt())
    return p.xs.len()
}
`,
		},
	}

	for _, tc := range negCases {
		t.Run(tc.name, func(t *testing.T) {
			prog := CheckSingleSource(tc.name+".sheer", tc.src, LayerDomain, false, CheckOptions{})
			assertHasDiagCode(t, prog, "SHR-MVS-MUT-ALIAS")
		})
	}

	t.Run("positive_disjoint_sibling_fields_and_shadowed_let", func(t *testing.T) {
		src := `module test.p16.pos
pub struct Pair {
    pub x: Int32,
    pub y: Int32,
}
fn add(mut a: Int32, b: Int32) -> Int32 {
    a += b
    return a
}
pub fn ok() -> Int32 {
    let mut p = Pair { x: 1, y: 2 }
    let r1 = add(a: mut p.x, b: p.y + 10)
    let mut a = 5
    let r2 = add(a: mut a, b: {
        let a = 3
        a + 1
    })
    return r1 + r2
}
`
		prog := CheckSingleSource("p16_pos.sheer", src, LayerDomain, false, CheckOptions{})
		assertZeroDiagnostics(t, prog)
	})

	t.Run("positive_disjoint_sibling_field_method_call", func(t *testing.T) {
		src := `module test.p16.pos_disjoint_field_method
pub struct Pair {
    pub x: Int32,
    pub y: List<Int32>,
}
fn add(mut a: Int32, b: Int32) -> Int32 {
    a += b
    return a
}
pub fn ok() -> Int32 {
    let mut p = Pair { x: 1, y: [10, 20] }
    return add(a: mut p.x, b: p.y.len())
}
`
		prog := CheckSingleSource("p16_pos_disjoint_field_method.sheer", src, LayerDomain, false, CheckOptions{})
		assertZeroDiagnostics(t, prog)
	})
}
