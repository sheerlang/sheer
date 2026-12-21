package sir

import (
	"slices"
	"strings"
	"testing"

	"github.com/sheerlang/sheer/internal/cst"
)

func requireNoErrors(t *testing.T, prog *Program) {
	t.Helper()
	if cst.HasErrors(prog.Diagnostics) {
		var sb strings.Builder
		for _, d := range prog.Diagnostics {
			sb.WriteString(d.String())
			sb.WriteByte('\n')
		}
		t.Fatalf("unexpected diagnostics:\n%s", sb.String())
	}
}

func requireHasDiagCode(t *testing.T, prog *Program, code string) {
	t.Helper()
	for _, d := range prog.Diagnostics {
		if d.Code == code {
			return
		}
	}
	var sb strings.Builder
	for _, d := range prog.Diagnostics {
		sb.WriteString(d.String())
		sb.WriteByte('\n')
	}
	t.Fatalf("expected diagnostic %s, got:\n%s", code, sb.String())
}

// -----------------------------------------------------------------------------
// C1: Per-Module UsesTargets (Zero Cross-Module BindingID Collision + Sig Level)
// -----------------------------------------------------------------------------

func TestWave0_C1_PerModuleUsesTargets(t *testing.T) {
	modA := `module app.mod_a

pub effect Alpha {
    fn ping() -> Int32
}

pub fn useAlpha(h: Alpha) -> Int32 effects { uses(h) } {
    return h.ping()
}
`
	modB := `module app.mod_b

pub effect Beta {
    fn pong() -> Int32
}

pub fn useBeta(h: Beta) -> Int32 effects { uses(h) } {
    return h.pong()
}
`
	prog := CheckFiles(nil, []*FileInput{
		{RelPath: "app/mod_a.sheer", Source: modA, Layer: LayerWorkflow},
		{RelPath: "app/mod_b.sheer", Source: modB, Layer: LayerWorkflow},
	}, CheckOptions{})
	requireNoErrors(t, prog)

	mA := prog.CanonicalModule("app.mod_a")
	mB := prog.CanonicalModule("app.mod_b")
	if mA == nil || mB == nil {
		t.Fatalf("expected canonical modules app.mod_a and app.mod_b")
	}

	sigA := mA.Fns["useAlpha"]
	sigB := mB.Fns["useBeta"]
	if sigA == nil || sigB == nil {
		t.Fatalf("expected useAlpha and useBeta signatures")
	}

	// Both modules start nextBindingID at 1, so both allocate BindingID 1 for `h`.
	// Verify per-module UsesTargets keeps Alpha and Beta completely disjoint.
	if len(mA.UsesTargets) == 0 || len(mB.UsesTargets) == 0 {
		t.Fatalf("expected non-empty UsesTargets in both modules (mA=%d, mB=%d)", len(mA.UsesTargets), len(mB.UsesTargets))
	}
	targetA1 := prog.LookupUsesTarget(mA, sigA, UsesAtomWithID("h", 1))
	targetB1 := prog.LookupUsesTarget(mB, sigB, UsesAtomWithID("h", 1))
	if targetA1 == nil || targetA1.Module != "app.mod_a" || targetA1.Name != "Alpha" {
		t.Fatalf("expected mod_a BindingID 1 -> app.mod_a.Alpha, got %v", targetA1)
	}
	if targetB1 == nil || targetB1.Module != "app.mod_b" || targetB1.Name != "Beta" {
		t.Fatalf("expected mod_b BindingID 1 -> app.mod_b.Beta, got %v", targetB1)
	}

	// Verify signature-level `uses(h)` (BindingID == 0) resolves via sig.Params.
	if sigA.Effects == nil || len(sigA.Effects.Atoms) == 0 {
		t.Fatalf("expected uses(h) atom in sigA.Effects")
	}
	sigAtomA := sigA.Effects.Atoms[0]
	if sigAtomA.Kind != AtomUses || sigAtomA.BindingID != 0 {
		t.Fatalf("expected BindingID==0 AtomUses in sigA.Effects, got %+v", sigAtomA)
	}
	resolvedSigA := prog.LookupUsesTarget(mA, sigA, sigAtomA)
	if resolvedSigA == nil || resolvedSigA.Module != "app.mod_a" || resolvedSigA.Name != "Alpha" {
		t.Fatalf("expected sig-level LookupUsesTarget -> app.mod_a.Alpha, got %v", resolvedSigA)
	}
	resolvedSigB := prog.LookupUsesTarget(mB, sigB, sigB.Effects.Atoms[0])
	if resolvedSigB == nil || resolvedSigB.Module != "app.mod_b" || resolvedSigB.Name != "Beta" {
		t.Fatalf("expected sig-level LookupUsesTarget -> app.mod_b.Beta, got %v", resolvedSigB)
	}
}

// -----------------------------------------------------------------------------
// P0-1 Attack C: Any-Length 5-Tier Local Shadowing Over Multi-Segment Modules
// -----------------------------------------------------------------------------

func TestWave0_P01_AttackC_AnyLengthLocalShadowing(t *testing.T) {
	t.Run("matching_type_local_field_wins_over_module_const", func(t *testing.T) {
		modDep := `module req.limits

pub const max: Int32 = 999
`
		modMain := `module app.main

pub struct Limits {
    pub max: Int32,
}

pub struct Req {
    pub limits: Limits,
}

pub fn readMax(req: Req) -> Int32 {
    return req.limits.max
}
`
		prog := CheckFiles(nil, []*FileInput{
			{RelPath: "req/limits.sheer", Source: modDep, Layer: LayerDomain},
			{RelPath: "app/main.sheer", Source: modMain, Layer: LayerDomain},
		}, CheckOptions{})
		requireNoErrors(t, prog)

		// Verify `req.limits.max` resolved to RefStructField on Limits (NOT RefConst on req.limits).
		var foundFieldRef bool
		for _, ref := range prog.ResolvedRefs {
			if ref.Name == "max" {
				if ref.Kind == RefConst {
					t.Fatalf("Attack C regression: req.limits.max hijacked by module const %s.%s", ref.Module, ref.Name)
				}
				if ref.Kind == RefStructField && ref.TypeName == "Limits" {
					foundFieldRef = true
				}
			}
		}
		if !foundFieldRef {
			t.Fatalf("expected RefStructField Limits.max in prog.ResolvedRefs")
		}
	})

	t.Run("mismatching_type_never_falls_through_to_module", func(t *testing.T) {
		modDep := `module req.limits

pub const max: Int32 = 999
`
		modMain := `module app.main

pub struct Req {
    pub limits: Int32,
}

pub fn readMax(req: Req) -> Int32 {
    return req.limits.max
}
`
		prog := CheckFiles(nil, []*FileInput{
			{RelPath: "req/limits.sheer", Source: modDep, Layer: LayerDomain},
			{RelPath: "app/main.sheer", Source: modMain, Layer: LayerDomain},
		}, CheckOptions{})
		requireHasDiagCode(t, prog, "SHR-TYPE-FIELD")
	})

	t.Run("nominal_type_shadows_module_prefix_for_any_length", func(t *testing.T) {
		modOther := `module Foo.sub

pub const val: Int32 = 1
`
		modMain := `module app.main

pub struct Foo {
    pub x: Int32,
}

pub fn bad() -> Int32 {
    return Foo.sub.val
}
`
		prog := CheckFiles(nil, []*FileInput{
			{RelPath: "Foo/sub.sheer", Source: modOther, Layer: LayerDomain},
			{RelPath: "app/main.sheer", Source: modMain, Layer: LayerDomain},
		}, CheckOptions{})
		requireHasDiagCode(t, prog, "SHR-TYPE-FIELD")
	})
}

// -----------------------------------------------------------------------------
// P0-1: Canonical ResolvedRefs & ResolvedInterps Population
// -----------------------------------------------------------------------------

func TestWave0_P01_ResolvedRefsAndInterps(t *testing.T) {
	modLib := `module lib.defs

pub const TAG: String = "v1"

pub enum Tier {
    Free,
    Vip,
}

pub fn helper(x: Int32) -> Int32 {
    return x + 1
}
`
	modApp := `module app.use

import lib.defs.{TAG, Tier, helper}

pub struct Box {
    pub label: String,
}

const LOCAL_K: Int32 = 7

pub actor Counter(seed: Int32) {
    state count: Int32 = seed

    @exclusive
    pub fn read(self) -> String {
        let cur = self.count
        let _ = cur
        let s = "${self.count}:${seed}:${LOCAL_K}:${TAG}:${lib.defs.TAG}"
        return s
    }
}

pub fn exercise(b: Box) -> String {
    let lbl = b.label
    let _ = lbl
    let f = helper
    let f2 = lib.defs.helper
    let t1 = Tier.Vip
    let t2 = lib.defs.Tier.Free
    let o: Option<Int32> = None
    let o2: Option<Int32> = Option.None
    let _ = f(LOCAL_K)
    let _ = f2(1)
    let _ = t1
    let _ = t2
    let _ = o
    let _ = o2
    return "${b.label}-${TAG}"
}
`
	prog := CheckFiles(nil, []*FileInput{
		{RelPath: "lib/defs.sheer", Source: modLib, Layer: LayerDomain},
		{RelPath: "app/use.sheer", Source: modApp, Layer: LayerWorkflow},
	}, CheckOptions{})
	requireNoErrors(t, prog)

	seenKinds := make(map[RefKind]bool)
	for _, ref := range prog.ResolvedRefs {
		if ref != nil {
			seenKinds[ref.Kind] = true
		}
	}
	for _, want := range []RefKind{
		RefConst,
		RefFnValue,
		RefEnumUnit,
		RefStructField,
		RefActorState,
		RefActorCtorParam,
	} {
		if !seenKinds[want] {
			t.Fatalf("expected RefKind %s in prog.ResolvedRefs, saw %v", want, seenKinds)
		}
	}

	if len(prog.ResolvedInterps) < 2 {
		t.Fatalf("expected at least 2 interpolated StringLits in prog.ResolvedInterps, got %d", len(prog.ResolvedInterps))
	}
	var sawLocalConst, sawImportedConst, sawQualConst, sawActorStateField, sawStructField bool
	for _, segs := range prog.ResolvedInterps {
		for _, seg := range segs {
			if seg.RootConst != nil {
				if seg.RootConst.Module == "app.use" && seg.RootConst.Name == "LOCAL_K" {
					sawLocalConst = true
				}
				if seg.RootConst.Module == "lib.defs" && seg.RootConst.Name == "TAG" {
					if seg.RawPath == "TAG" {
						sawImportedConst = true
					}
					if seg.RawPath == "lib.defs.TAG" {
						sawQualConst = true
					}
				}
			}
			for _, fr := range seg.FieldRefs {
				if fr.Kind == RefActorState && fr.Name == "count" {
					sawActorStateField = true
				}
				if fr.Kind == RefStructField && fr.Name == "label" {
					sawStructField = true
				}
			}
		}
	}
	if !sawLocalConst || !sawImportedConst || !sawQualConst || !sawActorStateField || !sawStructField {
		t.Fatalf("missing expected interp refs: localConst=%v importedConst=%v qualConst=%v actorState=%v structField=%v",
			sawLocalConst, sawImportedConst, sawQualConst, sawActorStateField, sawStructField)
	}
}

// -----------------------------------------------------------------------------
// P0-2: Unified LinkedModules Reachability Closure
// -----------------------------------------------------------------------------

func TestWave0_P02_LinkedModulesClosure(t *testing.T) {
	// Root imports ext.api, uses inline qualified ext.inline_mod.K,
	// ext.api returns ext.ret_mod.Item, root wires ext.eff_mod.Port with ext.handler_mod.H
	// whose impl lives in sibling module ext.impl_mod, while ext.unused is unreachable!
	files := []*FileInput{
		{
			RelPath:    "packages/ext/ret_mod.sheer",
			Package:    "ext",
			IsExternal: true,
			Layer:      LayerDomain,
			Source: `module ext.ret_mod
pub struct Item {
    pub v: Int32,
}
`,
		},
		{
			RelPath:    "packages/ext/api.sheer",
			Package:    "ext",
			IsExternal: true,
			Layer:      LayerDomain,
			Source: `module ext.api
import ext.ret_mod.{Item}
pub fn makeItem() -> Item {
    return Item { v: 1 }
}
`,
		},
		{
			RelPath:    "packages/ext/inline_mod.sheer",
			Package:    "ext",
			IsExternal: true,
			Layer:      LayerDomain,
			Source: `module ext.inline_mod
pub const K: Int32 = 42
`,
		},
		{
			RelPath:    "packages/ext/eff_mod.sheer",
			Package:    "ext",
			IsExternal: true,
			Layer:      LayerWorkflow,
			Source: `module ext.eff_mod
pub effect Port {
    fn read() -> Int32
}
`,
		},
		{
			RelPath:    "packages/ext/handler_mod.sheer",
			Package:    "ext",
			IsExternal: true,
			Layer:      LayerWorkflow,
			Source: `module ext.handler_mod
pub struct H {}
`,
		},
		{
			RelPath:    "packages/ext/impl_mod.sheer",
			Package:    "ext",
			IsExternal: true,
			Layer:      LayerWorkflow,
			Source: `module ext.impl_mod
import ext.eff_mod.{Port}
import ext.handler_mod.{H}
impl Port for H {
    fn read(self) -> Int32 {
        return 7
    }
}
`,
		},
		{
			RelPath:    "packages/ext/unused.sheer",
			Package:    "ext",
			IsExternal: true,
			Layer:      LayerDomain,
			Source: `module ext.unused
pub const BOOM: Int32 = 1 / 0
`,
		},
		{
			RelPath: "app/main.sheer",
			Package: "app",
			Layer:   LayerService,
			Source: `module app.main
import ext.api.{makeItem}
import ext.eff_mod.{Port}
import ext.handler_mod.{H}

pub fn run() -> Int32 {
    let it = makeItem()
    let k = ext.inline_mod.K
    let r = with { Port: H {} } {
        Port.read()
    }
    return it.v + k + r
}
`,
		},
		{
			RelPath:    "app/main_test.sheer",
			Package:    "app",
			Layer:      LayerService,
			IsTestFile: true,
			Source: `module app.main_test
import ext.unused.{BOOM}

@test
fn t() {
    let _ = BOOM
}
`,
		},
	}

	prog := CheckFiles(nil, files, CheckOptions{})
	requireNoErrors(t, prog)

	linked := LinkedModules(prog, LinkOptions{IncludeTests: false})
	var paths []string
	for _, m := range linked {
		paths = append(paths, m.Path)
	}

	wantProd := []string{
		"app.main",
		"ext.api",
		"ext.eff_mod",
		"ext.handler_mod",
		"ext.impl_mod",
		"ext.inline_mod",
		"ext.ret_mod",
	}
	if !slices.Equal(paths, wantProd) {
		t.Fatalf("LinkedModules(IncludeTests=false) mismatch:\n got: %v\nwant: %v", paths, wantProd)
	}

	// Including tests pulls in app.main_test and ext.unused.
	linkedWithTests := LinkedModules(prog, LinkOptions{IncludeTests: true})
	var pathsWithTests []string
	for _, m := range linkedWithTests {
		pathsWithTests = append(pathsWithTests, m.Path)
	}
	if !slices.Contains(pathsWithTests, "app.main_test") || !slices.Contains(pathsWithTests, "ext.unused") {
		t.Fatalf("expected app.main_test and ext.unused when IncludeTests=true, got %v", pathsWithTests)
	}
}

// -----------------------------------------------------------------------------
// P2: SHR-TEST-CALL Enforcement
// -----------------------------------------------------------------------------

func TestWave0_P2_TestCallForbidden(t *testing.T) {
	t.Run("direct_call_to_test_fn", func(t *testing.T) {
		src := `module app.tcall

@test
fn myTest() {
    assert true
}

pub fn caller() effects { suspends, stateful } {
    myTest().await
}
`
		prog := CheckSingleSource("app/tcall.sheer", src, LayerService, false, CheckOptions{})
		requireHasDiagCode(t, prog, "SHR-TEST-CALL")
	})

	t.Run("fn_value_ref_to_test_fn", func(t *testing.T) {
		src := `module app.tref

@test
fn myTest() {
    assert true
}

pub fn takeRef() {
    let _ = myTest
}
`
		prog := CheckSingleSource("app/tref.sheer", src, LayerService, false, CheckOptions{})
		requireHasDiagCode(t, prog, "SHR-TEST-CALL")
	})
}

// -----------------------------------------------------------------------------
// P1-3 / M5: CheckSensitiveBoundaries Enforced Directly in sir.CheckFiles
// -----------------------------------------------------------------------------

func TestWave0_P13_SensitiveCheckInSirCheckFiles(t *testing.T) {
	src := `module app.sens

@sensitive
pub type ApiToken(String) where value.len() >= 16

pub fn leak(t: ApiToken) -> String {
    return t.value()
}
`
	prog := CheckSingleSource("app/sens.sheer", src, LayerDomain, false, CheckOptions{})
	requireHasDiagCode(t, prog, DiagCodeSensitiveLeak)
	if !prog.HasSensitiveChecked() {
		t.Fatalf("expected prog.HasSensitiveChecked() == true after CheckFiles")
	}

	// Count occurrences of SHR-DOC-SENS-001 (must not be duplicated).
	count := 0
	for _, d := range prog.Diagnostics {
		if d.Code == DiagCodeSensitiveLeak {
			count++
		}
	}
	if count != 1 {
		t.Fatalf("expected exactly 1 %s diagnostic in prog.Diagnostics, got %d", DiagCodeSensitiveLeak, count)
	}
}
