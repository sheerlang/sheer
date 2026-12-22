package verify

import (
	"context"
	"math"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/interp"
	"github.com/sheerlang/sheer/internal/pkg"
	"github.com/sheerlang/sheer/internal/sir"
	"github.com/sheerlang/sheer/internal/vir"
)

// matchesDeclExact checks whether gotDecl is exactly wantDecl or ends with "."+wantDecl.
// This prevents short names such as "f" or "bad" from matching unrelated declarations
// (e.g., "mod.foo" or "mod.badActor").
func matchesDeclExact(gotDecl, wantDecl string) bool {
	return gotDecl == wantDecl || strings.HasSuffix(gotDecl, "."+wantDecl)
}

// assertSpecificVCRefuted strictly verifies that:
//  1. results is non-empty;
//  2. NO VC in results failed with StatusSolverError, StatusToolUnavailable, or StatusTimeout;
//  3. At least one VC matches declSuffix via matchesDeclExact (exact match or
//     dot-delimited suffix) AND has Kind == string(wantKind) (exact match);
//  4. At least one such matching VC has Status == StatusRefuted.
func assertSpecificVCRefuted(t *testing.T, results []VCResult, declSuffix string, wantKind vir.VCKind) {
	t.Helper()
	if len(results) == 0 {
		t.Fatalf("expected non-empty VCs from VIR lowering (target decl=%q kind=%s)", declSuffix, wantKind)
	}
	for _, r := range results {
		switch r.Status {
		case StatusSolverError, StatusToolUnavailable, StatusTimeout:
			t.Fatalf("unexpected solver failure on VC %s (decl=%q kind=%s): status=%s detail=%q",
				r.ID, r.Decl, r.Kind, r.Status, r.Detail)
		}
	}
	var matched []VCResult
	for _, r := range results {
		if r.Kind != string(wantKind) {
			continue
		}
		if matchesDeclExact(r.Decl, declSuffix) {
			matched = append(matched, r)
			if r.Status == StatusRefuted {
				return
			}
		}
	}
	if len(matched) == 0 {
		t.Fatalf("no VC found matching decl=%q and kind=%s; got results=%+v", declSuffix, wantKind, results)
	}
	t.Fatalf("SOUNDNESS VIOLATION — target VC (decl=%q kind=%s) was NOT StatusRefuted; matched=%+v",
		declSuffix, wantKind, matched)
}

// runDiffSingleSources diffs two single-file Sheer programs via RunDiffPrograms.
func runDiffSingleSources(t *testing.T, baseSrc, headSrc string) *DiffReport {
	t.Helper()
	ctx := context.Background()
	cfg := requireZ3Config(t, 10*time.Second)
	baseProg := checkSingleTestSource(t, baseSrc)
	headProg := checkSingleTestSource(t, headSrc)
	rep, err := RunDiffPrograms(
		ctx,
		&LoadedPackage{Program: baseProg},
		&LoadedPackage{Program: headProg},
		DiffOptions{Solver: cfg, FailOnP0: true},
	)
	if err != nil {
		t.Fatalf("RunDiffPrograms failed: %v (diagnostics=%v)", err, rep.Diagnostics)
	}
	return rep
}

// assertL2AllVerified runs RunL2 on src and asserts that every VC returns StatusVerified.
func assertL2AllVerified(t *testing.T, label, src string) {
	t.Helper()
	results := runSingleL2(t, src)
	if len(results) == 0 {
		t.Fatalf("%s: expected non-empty VCs from VIR lowering", label)
	}
	for _, r := range results {
		if r.Status != StatusVerified {
			t.Errorf("%s: VC %s (%s) expected StatusVerified, got %s (detail=%q witness=%+v)",
				label, r.ID, r.Kind, r.Status, r.Detail, r.Witness)
		}
	}
}

// assertInterpTraps runs fnName(args...) in internal/interp and asserts that it traps.
func assertInterpTraps(t *testing.T, label, src, modPath, fnName string, args []interp.Value) *interp.TrapError {
	t.Helper()
	prog := checkSingleTestSource(t, src)
	rt, err := interp.New(prog, interp.Options{StepLimit: 100_000})
	if err != nil {
		t.Fatalf("%s: interp.New failed: %v", label, err)
	}
	val, trap := rt.EvalFunction(context.Background(), modPath, fnName, args, nil)
	if trap == nil {
		t.Fatalf("%s: expected internal/interp to trap on %s.%s(%v), but returned %v cleanly",
			label, modPath, fnName, args, val)
	}
	return trap
}

// assertInterpClean runs fnName(args...) in internal/interp and asserts zero traps.
func assertInterpClean(t *testing.T, label, src, modPath, fnName string, args []interp.Value) interp.Value {
	t.Helper()
	prog := checkSingleTestSource(t, src)
	rt, err := interp.New(prog, interp.Options{StepLimit: 100_000})
	if err != nil {
		t.Fatalf("%s: interp.New failed: %v", label, err)
	}
	val, trap := rt.EvalFunction(context.Background(), modPath, fnName, args, nil)
	if trap != nil {
		t.Fatalf("%s: expected %s.%s(%v) to execute cleanly, but trapped: %s",
			label, modPath, fnName, args, trap.Error())
	}
	return val
}

// -----------------------------------------------------------------------------
// 1. P0-1 through P0-9 Differential Soundness Repros (L2 Refuted + Interp Traps)
// -----------------------------------------------------------------------------

func TestL2SoundnessDifferential_P0Repros(t *testing.T) {
	t.Run("P0-1 mut self method mutation and old(self) soundness", func(t *testing.T) {
		src := `module sound.p0_1

pub struct Counter {
    pub val: Int32,
}

pub fn bump(mut self: Counter)
    requires self.val >= 0 && self.val <= 100
    ensures self.val == old(self.val) + 1
{
    self.val += 1
}

pub fn badMutSelfCaller() -> Unit {
    let mut c = Counter { val: 5 }
    c.bump()
    assert c.val == 5
}
`
		assertInterpTraps(t, "P0-1", src, "sound.p0_1", "badMutSelfCaller", nil)
		assertSpecificVCRefuted(t, runSingleL2(t, src), "badMutSelfCaller", vir.VCAssert)
	})

	t.Run("P0-2 short-circuit && and || must not apply unevaluated RHS mut side effects", func(t *testing.T) {
		srcAnd := `module sound.p0_2_and

fn bump(mut x: Int32) -> Bool
    requires x >= 0 && x <= 100
    ensures x == old(x) + 1 && result == true
{
    x += 1
    return true
}

pub fn badAndShortCircuit() -> Unit {
    let mut x: Int32 = 0
    let _ = false && bump(mut x)
    assert x == 1
}
`
		assertInterpTraps(t, "P0-2-and", srcAnd, "sound.p0_2_and", "badAndShortCircuit", nil)
		assertSpecificVCRefuted(t, runSingleL2(t, srcAnd), "badAndShortCircuit", vir.VCAssert)

		srcOr := `module sound.p0_2_or

fn bump(mut x: Int32) -> Bool
    requires x >= 0 && x <= 100
    ensures x == old(x) + 1 && result == true
{
    x += 1
    return true
}

pub fn badOrShortCircuit() -> Unit {
    let mut x: Int32 = 0
    let _ = true || bump(mut x)
    assert x == 1
}
`
		assertInterpTraps(t, "P0-2-or", srcOr, "sound.p0_2_or", "badOrShortCircuit", nil)
		assertSpecificVCRefuted(t, runSingleL2(t, srcOr), "badOrShortCircuit", vir.VCAssert)
	})

	t.Run("P0-3 Set and Map duplicate insert semantics", func(t *testing.T) {
		srcSet := `module sound.p0_3_set

pub fn badSetDupInsert() -> Unit {
    let mut s: Set<Int32> = Set.new()
    s.insert(1)
    s.insert(1)
    assert s.len() == 2
}
`
		assertInterpTraps(t, "P0-3-set", srcSet, "sound.p0_3_set", "badSetDupInsert", nil)
		assertSpecificVCRefuted(t, runSingleL2(t, srcSet), "badSetDupInsert", vir.VCAssert)

		srcMap := `module sound.p0_3_map

pub fn badMapDupInsert() -> Unit {
    let mut m: Map<String, Int32> = Map.new()
    m.insert(key: "a", value: 1)
    m.insert(key: "a", value: 2)
    assert m.get("a") == Some(1)
}
`
		assertInterpTraps(t, "P0-3-map", srcMap, "sound.p0_3_map", "badMapDupInsert", nil)
		assertSpecificVCRefuted(t, runSingleL2(t, srcMap), "badMapDupInsert", vir.VCAssert)

		srcMapSame := `module sound.p0_3_mapsame

pub fn badMapDupSameEntries() -> Unit {
    let mut m1: Map<String, Int32> = Map.new()
    m1.insert(key: "a", value: 1)
    m1.insert(key: "a", value: 2)
    let mut m2: Map<String, Int32> = Map.new()
    m2.insert(key: "a", value: 1)
    assert m1.sameEntries(m2)
}
`
		assertInterpTraps(t, "P0-3-mapsame", srcMapSame, "sound.p0_3_mapsame", "badMapDupSameEntries", nil)
		assertSpecificVCRefuted(t, runSingleL2(t, srcMapSame), "badMapDupSameEntries", vir.VCAssert)
	})

	t.Run("P0-4 for-in loop invariant mentioning loop variable must not assume unproven predicate", func(t *testing.T) {
		src := `module sound.p0_4

pub fn badForInInv(xs: List<Int32>) -> Unit {
    for x in xs
        invariant x > 0
    {
        assert x > 0
    }
}
`
		negList := &interp.ListVal{Elems: []interp.Value{interp.Int32Val(-1)}, TypeArgs: []sir.Type{sir.TypeInt32}}
		assertInterpTraps(t, "P0-4", src, "sound.p0_4", "badForInInv", []interp.Value{negList})
		assertSpecificVCRefuted(t, runSingleL2(t, src), "badForInInv", vir.VCLoopInvInit)
	})

	t.Run("P0-5 nested struct wrapper TypeInv and invalid constructor soundness", func(t *testing.T) {
		src := `module sound.p0_5

pub type Pos(Int32) where value > 0

pub struct Holder {
    pub p: Pos,
}

pub fn badNestedWrapper(h: Holder) -> Unit {
    assert h.p.value() > 10
}
`
		badHolder := &interp.StructVal{
			Module: "sound.p0_5",
			Name:   "Holder",
			Fields: []interp.NamedField{
				{Name: "p", Val: &interp.WrappedVal{Module: "sound.p0_5", TypeName: "Pos", Inner: interp.Int32Val(1)}},
			},
		}
		assertInterpTraps(t, "P0-5", src, "sound.p0_5", "badNestedWrapper", []interp.Value{badHolder})
		assertSpecificVCRefuted(t, runSingleL2(t, src), "badNestedWrapper", vir.VCAssert)
	})

	t.Run("P0-6 Type.from Err text must match runtime interpreter message", func(t *testing.T) {
		src := `module sound.p0_6

pub type Pos(Int32) where value > 0

pub fn badTypeFromErrText() -> Unit {
    match Pos.from(-1) {
        Ok(_) => {
            assert false
        },
        Err(msg) => {
            assert msg == "where predicate violated"
        },
    }
}
`
		assertInterpTraps(t, "P0-6", src, "sound.p0_6", "badTypeFromErrText", nil)
		assertSpecificVCRefuted(t, runSingleL2(t, src), "badTypeFromErrText", vir.VCAssert)
	})

	t.Run("P0-7 Int32 division and negation MinInt32 overflow AoRTE", func(t *testing.T) {
		srcDiv := `module sound.p0_7_div

pub fn badDivMin(x: Int32, y: Int32) -> Int32
    requires y != 0
{
    return x / y
}
`
		assertInterpTraps(t, "P0-7-div", srcDiv, "sound.p0_7_div", "badDivMin", []interp.Value{
			interp.Int32Val(math.MinInt32),
			interp.Int32Val(-1),
		})
		assertSpecificVCRefuted(t, runSingleL2(t, srcDiv), "badDivMin", vir.VCAORTEOverflow)

		srcNeg := `module sound.p0_7_neg

pub fn badNegMin(x: Int32) -> Int32 {
    return -x
}
`
		assertInterpTraps(t, "P0-7-neg", srcNeg, "sound.p0_7_neg", "badNegMin", []interp.Value{
			interp.Int32Val(math.MinInt32),
		})
		assertSpecificVCRefuted(t, runSingleL2(t, srcNeg), "badNegMin", vir.VCAORTEOverflow)
	})

	t.Run("P0-8 if-branch and try-operator (?) path soundness", func(t *testing.T) {
		srcIf := `module sound.p0_8_if

pub fn badIfBranch(flag: Bool) -> Unit {
    let mut x: Int32 = 0
    if flag {
        x = 1
    }
    assert x == 1
}
`
		assertInterpTraps(t, "P0-8-if", srcIf, "sound.p0_8_if", "badIfBranch", []interp.Value{interp.FalseValue})
		assertSpecificVCRefuted(t, runSingleL2(t, srcIf), "badIfBranch", vir.VCAssert)

		srcTry := `module sound.p0_8_try

pub fn badTryPath(ok: Bool) -> Result<Int32, String>
    ensures match result {
        Ok(v) => v == 1,
        Err(_) => false,
    }
{
    let r: Result<Int32, String> = if ok { Ok(1) } else { Err("boom") }
    let v = r?
    return Ok(v)
}
`
		assertInterpTraps(t, "P0-8-try", srcTry, "sound.p0_8_try", "badTryPath", []interp.Value{interp.FalseValue})
		assertSpecificVCRefuted(t, runSingleL2(t, srcTry), "badTryPath", vir.VCEnsures)
	})

	t.Run("P0-9 callee requires violation traps in interp and is refuted at L2", func(t *testing.T) {
		src := `module sound.p0_9

fn needPos(x: Int32) -> Int32
    requires x > 0
{
    return x
}

pub fn badHelperCall(x: Int32) -> Int32 {
    return needPos(x)
}
`
		assertInterpTraps(t, "P0-9", src, "sound.p0_9", "badHelperCall", []interp.Value{interp.Int32Val(0)})
		assertSpecificVCRefuted(t, runSingleL2(t, src), "badHelperCall", vir.VCRequires)
	})
}

// -----------------------------------------------------------------------------
// 2. P1-1 & P1-2 Diff Soundness Regressions
// -----------------------------------------------------------------------------

func TestDiffSoundness_P11_LetInPureHelperAndP12_AlphaNorm(t *testing.T) {
	t.Run("P1-1 diff X X with let inside pure contract helper emits zero findings", func(t *testing.T) {
		src := `module sound.p1_1

fn withinBudget(x: Int32, limit: Int32) -> Bool {
    let doubled = x + x
    return doubled <= limit
}

pub fn reserve(x: Int32) -> Int32
    requires x >= 0 && x <= 100 && withinBudget(x: x, limit: 200)
    ensures withinBudget(x: result, limit: 200)
{
    return x
}
`
		rep := diffSingleFiles(t, src, src)
		if len(rep.Findings) != 0 || rep.P0Count != 0 || rep.P1Count != 0 {
			t.Fatalf("P1-1 violation: diff(X, X) with `let` in pure helper emitted findings:\n%s",
				FormatDiffReportText(rep))
		}
	})

	t.Run("P1-2 id<T> -> id<U> emits zero findings", func(t *testing.T) {
		baseSrc := `module sound.p1_2

pub fn id<T>(x: T) -> T {
    return x
}
`
		headSrc := `module sound.p1_2

pub fn id<U>(x: U) -> U {
    return x
}
`
		rep := diffSingleFiles(t, baseSrc, headSrc)
		if len(rep.Findings) != 0 || rep.P0Count != 0 || rep.P1Count != 0 {
			t.Fatalf("P1-2 violation: id<T> -> id<U> emitted findings:\n%s",
				FormatDiffReportText(rep))
		}
	})
}

// -----------------------------------------------------------------------------
// 3. Differential Sanity Corpus: Verified at L2 AND Clean in internal/interp
// -----------------------------------------------------------------------------

func TestDifferentialSanity_ExamplesDomainAndCustomCorpus(t *testing.T) {
	ctx := context.Background()
	cfg := requireZ3Config(t, 15*time.Second)

	// Part A: examples/domain/{01,02,04} — L2 StatusVerified AND clean execution in internal/interp!
	t.Run("examples domain 01, 02, 04", func(t *testing.T) {
		root := filepath.Join("..", "..")
		sirProg, _, err := pkg.CheckDir(root, pkg.LoadOptions{})
		if err != nil {
			t.Fatalf("pkg.CheckDir failed: %v", err)
		}
		if cst.HasErrors(sirProg.Diagnostics) {
			t.Fatalf("SIR errors on examples: %v", sirProg.Diagnostics)
		}
		targetMods := []string{
			"examples.domain.types_and_methods",
			"examples.domain.collections_and_mvs",
			"examples.domain.contracts_and_loops",
		}
		virProg := vir.Lower(sirProg, vir.LowerOptions{
			IncludeTests:  false,
			TargetModules: targetMods,
		})
		if cst.HasErrors(virProg.Diagnostics) {
			t.Fatalf("VIR diagnostics on examples/domain/{01,02,04}: %v", virProg.Diagnostics)
		}
		l2Res, err := RunL2(ctx, sirProg, virProg, L2Options{Solver: cfg})
		if err != nil {
			t.Fatalf("RunL2 failed: %v", err)
		}
		for _, r := range l2Res {
			if r.Status != StatusVerified {
				t.Errorf("example domain VC %s (%s) not verified: %s (%s)", r.ID, r.Kind, r.Status, r.Detail)
			}
		}

		rt, err := interp.New(sirProg, interp.Options{StepLimit: 100_000})
		if err != nil {
			t.Fatalf("interp.New failed: %v", err)
		}
		// 01: quoteLine(Tier.Vip(10), 20)
		vip := &interp.EnumVal{
			Module:   "examples.domain.types_and_methods",
			EnumName: "Tier",
			Variant:  "Vip",
			Payload:  []interp.Value{interp.Int32Val(10)},
		}
		if _, trap := rt.EvalFunction(ctx, "examples.domain.types_and_methods", "quoteLine", []interp.Value{vip, interp.Int32Val(20)}, nil); trap != nil {
			t.Fatalf("01 quoteLine trapped: %s", trap.Error())
		}
		// 02: inspectCollections()
		v02, trap := rt.EvalFunction(ctx, "examples.domain.collections_and_mvs", "inspectCollections", nil, nil)
		if trap != nil || v02 != interp.TrueValue {
			t.Fatalf("02 inspectCollections expected true, got val=%v trap=%v", v02, trap)
		}
		// 04: sumUpTo(10) and countNonNegative([-1, 0, 5])
		vSum, trap := rt.EvalFunction(ctx, "examples.domain.contracts_and_loops", "sumUpTo", []interp.Value{interp.Int32Val(10)}, nil)
		if trap != nil || vSum != interp.Int32Val(45) {
			t.Fatalf("04 sumUpTo(10) expected 45, got val=%v trap=%v", vSum, trap)
		}
		xs := &interp.ListVal{
			Elems:    []interp.Value{interp.Int32Val(-1), interp.Int32Val(0), interp.Int32Val(5)},
			TypeArgs: []sir.Type{sir.TypeInt32},
		}
		vCnt, trap := rt.EvalFunction(ctx, "examples.domain.contracts_and_loops", "countNonNegative", []interp.Value{xs}, nil)
		if trap != nil || vCnt != interp.Int32Val(2) {
			t.Fatalf("04 countNonNegative expected 2, got val=%v trap=%v", vCnt, trap)
		}
	})

	// Part B: Custom pure corpus covering mut self, &&, Set/Map duplicate insert,
	// for-in invariant, nested struct wrapper, and Type.from Err text.
	t.Run("custom verified pure corpus", func(t *testing.T) {
		src := `module sound.corpus

pub type Pos(Int32) where value > 0

pub struct Holder {
    pub p: Pos,
}

pub struct Counter {
    pub val: Int32,
}

pub fn bump(mut self: Counter)
    requires self.val >= 0 && self.val <= 100
    ensures self.val == old(self.val) + 1
{
    self.val += 1
}

fn inc(mut x: Int32) -> Bool
    requires x >= 0 && x <= 100
    ensures x == old(x) + 1 && result == true
{
    x += 1
    return true
}

pub fn checkMutSelfAndShortCircuit(y: Int32) -> Int32
    requires y >= 0 && y <= 10
    ensures result == 1
{
    let mut c = Counter { val: 0 }
    c.bump()
    let mut untouched: Int32 = 0
    let _ = false && inc(mut untouched)
    let _ = y != 0 && (10 / y) > 0
    assert untouched == 0
    return c.val
}

pub fn checkSetMapDuplicateInsert() -> Bool
    ensures result == true
{
    let mut s: Set<Int32> = Set.new()
    s.insert(1)
    s.insert(1)
    let setOk = s.len() == 1 && s.contains(1)

    let mut m: Map<String, Int32> = Map.new()
    m.insert(key: "a", value: 1)
    m.insert(key: "a", value: 2)
    let mapOk = m.len() == 1 && m.get("a") == Some(2)
    return setOk && mapOk
}

pub fn checkForInInv(xs: List<Int32>) -> Int32
    ensures result >= 0
{
    let mut count: Int32 = 0
    for x in xs
        invariant count >= 0
    {
        if x >= 0 && count < 1000000 {
            count += 1
        }
    }
    return count
}

pub fn checkNestedWrapper(h: Holder) -> Int32
    ensures result >= 1
{
    return h.p.value()
}

pub fn checkTypeFromErrText() -> Bool
    ensures result == true
{
    return match Pos.from(-1) {
        Ok(_) => false,
        Err(msg) => msg == "refinement constraint failed for Pos",
    }
}
`
		assertL2AllVerified(t, "custom-corpus", src)

		v1 := assertInterpClean(t, "checkMutSelfAndShortCircuit(0)", src, "sound.corpus", "checkMutSelfAndShortCircuit", []interp.Value{interp.Int32Val(0)})
		if v1 != interp.Int32Val(1) {
			t.Fatalf("expected 1, got %v", v1)
		}
		v2 := assertInterpClean(t, "checkSetMapDuplicateInsert", src, "sound.corpus", "checkSetMapDuplicateInsert", nil)
		if v2 != interp.TrueValue {
			t.Fatalf("expected true, got %v", v2)
		}
		xs := &interp.ListVal{Elems: []interp.Value{interp.Int32Val(-2), interp.Int32Val(3)}, TypeArgs: []sir.Type{sir.TypeInt32}}
		v3 := assertInterpClean(t, "checkForInInv", src, "sound.corpus", "checkForInInv", []interp.Value{xs})
		if v3 != interp.Int32Val(1) {
			t.Fatalf("expected 1, got %v", v3)
		}
		h := &interp.StructVal{
			Module: "sound.corpus",
			Name:   "Holder",
			Fields: []interp.NamedField{
				{Name: "p", Val: &interp.WrappedVal{Module: "sound.corpus", TypeName: "Pos", Inner: interp.Int32Val(7)}},
			},
		}
		v4 := assertInterpClean(t, "checkNestedWrapper", src, "sound.corpus", "checkNestedWrapper", []interp.Value{h})
		if v4 != interp.Int32Val(7) {
			t.Fatalf("expected 7, got %v", v4)
		}
		v5 := assertInterpClean(t, "checkTypeFromErrText", src, "sound.corpus", "checkTypeFromErrText", nil)
		if v5 != interp.TrueValue {
			t.Fatalf("expected true, got %v", v5)
		}
	})
}

// -----------------------------------------------------------------------------
// 4. Opus Audit #2 End-to-End Differential Regressions
//    (P0-A, P0-B, P0-C, P1-A, and P2 `?` in contract helper)
// -----------------------------------------------------------------------------

func TestAudit2_P0A_ShadowingInContractsAndInvariants(t *testing.T) {
	t.Run("1. let shadowing immutable param in ensures", func(t *testing.T) {
		src := `module audit2.p0a_v1

pub fn shadowImmutable(a: Int32) -> Int32
    requires a >= 0 && a <= 100
    ensures result == a
{
    let a = a + 1
    return a
}
`
		assertInterpTraps(t, "Audit2-P0A-1", src, "audit2.p0a_v1", "shadowImmutable", []interp.Value{interp.Int32Val(5)})
		assertSpecificVCRefuted(t, runSingleL2(t, src), "shadowImmutable", vir.VCEnsures)
	})

	t.Run("2. shadowed mut param inside if with early return", func(t *testing.T) {
		src := `module audit2.p0a_v2

pub fn shadowMutIf(mut x: Int32, cond: Bool) -> Int32
    requires x >= 0 && x <= 100
    ensures result == x
{
    if cond {
        let x = x + 1
        return x
    }
    return x
}

pub fn callShadowMutIf() -> Int32 {
    let mut v: Int32 = 5
    return shadowMutIf(x: mut v, cond: true)
}
`
		assertInterpTraps(t, "Audit2-P0A-2", src, "audit2.p0a_v2", "callShadowMutIf", nil)
		assertSpecificVCRefuted(t, runSingleL2(t, src), "shadowMutIf", vir.VCEnsures)
	})

	t.Run("3. for loop variable shadowing param with early return", func(t *testing.T) {
		src := `module audit2.p0a_v3

pub fn shadowForLoop(a: Int32) -> Int32
    requires a >= 1 && a <= 100
    ensures result == a
{
    for a in 0..<1 {
        return a
    }
    return a
}
`
		assertInterpTraps(t, "Audit2-P0A-3", src, "audit2.p0a_v3", "shadowForLoop", []interp.Value{interp.Int32Val(5)})
		assertSpecificVCRefuted(t, runSingleL2(t, src), "shadowForLoop", vir.VCEnsures)
	})

	t.Run("4. early return through try operator (?) after shadowing let", func(t *testing.T) {
		src := `module audit2.p0a_v4

pub fn shadowTryEarlyReturn(a: Int32, ok: Bool) -> Result<Int32, Int32>
    requires a >= 0 && a <= 100
    ensures match result {
        Ok(_) => true,
        Err(e) => e == a,
    }
{
    let a = a + 1
    let r: Result<Int32, Int32> = if ok { Ok(a) } else { Err(a) }
    let v = r?
    return Ok(v)
}
`
		assertInterpTraps(t, "Audit2-P0A-4", src, "audit2.p0a_v4", "shadowTryEarlyReturn", []interp.Value{
			interp.Int32Val(5),
			interp.FalseValue,
		})
		assertSpecificVCRefuted(t, runSingleL2(t, src), "shadowTryEarlyReturn", vir.VCEnsures)
	})

	t.Run("5. interface impl method shadowing param violates VC-LSP-ENSURES", func(t *testing.T) {
		src := `module audit2.p0a_v5

pub interface Identity {
    fn keep(self, a: Int32) -> Int32
        requires a >= 0 && a <= 100
        ensures result == a
}

pub struct BadImpl {
    pub id: Int32,
}

impl Identity for BadImpl {
    fn keep(self, a: Int32) -> Int32 {
        let a = a + 1
        return a
    }
}

pub fn callViaIface<T: Identity>(item: T, a: Int32) -> Int32
    requires a >= 0 && a <= 100
    ensures result == a
{
    return item.keep(a)
}

pub fn runBadImpl(a: Int32) -> Int32
    requires a >= 0 && a <= 100
{
    let b = BadImpl { id: 1 }
    return callViaIface(item: b, a: a)
}
`
		assertInterpTraps(t, "Audit2-P0A-5", src, "audit2.p0a_v5", "runBadImpl", []interp.Value{interp.Int32Val(5)})
		assertSpecificVCRefuted(t, runSingleL2(t, src), "impl(Identity for BadImpl).keep", vir.VCLSPEnsures)
	})

	t.Run("6. actor exclusive method shadowing ctor param violates VC-ACTOR-INV", func(t *testing.T) {
		src := `module audit2.p0a_v6

pub actor Counter(limit: Int32)
    requires limit >= 1 && limit <= 100
{
    state n: Int32 = 0
    invariant self.n >= 0 && self.n <= limit

    @exclusive
    pub fn bad(self, limit: Int32)
        requires limit >= 0 && limit <= 200
    {
        self.n = limit
    }
}

pub fn runBadActor() -> Unit
    effects { stateful }
{
    let c = Counter(5)
    c.bad(10)
}
`
		assertInterpTraps(t, "Audit2-P0A-6", src, "audit2.p0a_v6", "runBadActor", nil)
		assertSpecificVCRefuted(t, runSingleL2(t, src), "Counter.bad", vir.VCActorInv)
	})
}

func TestAudit2_P0B_MatchSingleArmPatternLeak(t *testing.T) {
	t.Run("match pattern binder must not leak into outer variable after diverging arm", func(t *testing.T) {
		badSrc := `module audit2.p0b_bad

pub fn f(o: Option<Int32>) -> Int32
    ensures match o {
        Some(w) => result == w,
        None => result == 0,
    }
{
    let v = 5
    let u = match o {
        Some(v) => v,
        None => return 0,
    }
    return v
}
`
		assertInterpTraps(t, "Audit2-P0B-bad", badSrc, "audit2.p0b_bad", "f", []interp.Value{
			interp.NewSome(interp.Int32Val(3)),
		})
		assertSpecificVCRefuted(t, runSingleL2(t, badSrc), "f", vir.VCEnsures)
	})

	t.Run("positive control returning u verifies and executes cleanly", func(t *testing.T) {
		goodSrc := `module audit2.p0b_good

pub fn f(o: Option<Int32>) -> Int32
    ensures match o {
        Some(w) => result == w,
        None => result == 0,
    }
{
    let v = 5
    let u = match o {
        Some(v) => v,
        None => return 0,
    }
    return u
}
`
		assertL2AllVerified(t, "Audit2-P0B-good", goodSrc)
		got := assertInterpClean(t, "Audit2-P0B-good-Some", goodSrc, "audit2.p0b_good", "f", []interp.Value{
			interp.NewSome(interp.Int32Val(3)),
		})
		if got != interp.Int32Val(3) {
			t.Fatalf("Audit2-P0B-good: expected 3 for f(Some(3)), got %v", got)
		}
		gotNone := assertInterpClean(t, "Audit2-P0B-good-None", goodSrc, "audit2.p0b_good", "f", []interp.Value{
			interp.NewNone(),
		})
		if gotNone != interp.Int32Val(0) {
			t.Fatalf("Audit2-P0B-good: expected 0 for f(None), got %v", gotNone)
		}
	})
}

func TestAudit2_P0C_MutWriteBackInContractHelpersAndDiff(t *testing.T) {
	t.Run("bump(mut y) inside contract helper h(x)", func(t *testing.T) {
		badSrc := `module audit2.p0c_bump_bad

fn bump(mut y: Int32) {
    y = 7
}

fn h(x: Int32) -> Int32 {
    let mut y = x
    bump(mut y)
    return y
}

pub fn bad(x: Int32) -> Int32
    ensures result == h(x)
{
    return x
}
`
		assertInterpTraps(t, "Audit2-P0C-bump-bad", badSrc, "audit2.p0c_bump_bad", "bad", []interp.Value{interp.Int32Val(1)})
		assertSpecificVCRefuted(t, runSingleL2(t, badSrc), "bad", vir.VCEnsures)

		goodSrc := `module audit2.p0c_bump_good

fn bump(mut y: Int32) {
    y = 7
}

fn h(x: Int32) -> Int32 {
    let mut y = x
    bump(mut y)
    return y
}

pub fn good(x: Int32) -> Int32
    ensures result == h(x)
{
    return 7
}
`
		assertL2AllVerified(t, "Audit2-P0C-bump-good", goodSrc)
		got := assertInterpClean(t, "Audit2-P0C-bump-good", goodSrc, "audit2.p0c_bump_good", "good", []interp.Value{interp.Int32Val(1)})
		if got != interp.Int32Val(7) {
			t.Fatalf("Audit2-P0C-bump-good: expected 7, got %v", got)
		}
	})

	t.Run("c.set7() mut self method inside contract helper", func(t *testing.T) {
		badSrc := `module audit2.p0c_mutself_bad

struct Cell {
    n: Int32,
}

fn set7(mut self: Cell) {
    self.n = 7
}

fn h(x: Int32) -> Int32 {
    let mut c = Cell { n: x }
    c.set7()
    return c.n
}

pub fn bad(x: Int32) -> Int32
    ensures result == h(x)
{
    return x
}
`
		assertInterpTraps(t, "Audit2-P0C-mutself-bad", badSrc, "audit2.p0c_mutself_bad", "bad", []interp.Value{interp.Int32Val(1)})
		assertSpecificVCRefuted(t, runSingleL2(t, badSrc), "bad", vir.VCEnsures)

		goodSrc := `module audit2.p0c_mutself_good

struct Cell {
    n: Int32,
}

fn set7(mut self: Cell) {
    self.n = 7
}

fn h(x: Int32) -> Int32 {
    let mut c = Cell { n: x }
    c.set7()
    return c.n
}

pub fn good(x: Int32) -> Int32
    ensures result == h(x)
{
    return 7
}
`
		assertL2AllVerified(t, "Audit2-P0C-mutself-good", goodSrc)
		got := assertInterpClean(t, "Audit2-P0C-mutself-good", goodSrc, "audit2.p0c_mutself_good", "good", []interp.Value{interp.Int32Val(1)})
		if got != interp.Int32Val(7) {
			t.Fatalf("Audit2-P0C-mutself-good: expected 7, got %v", got)
		}
	})

	t.Run("sheer diff detects contract weakening when bump mut write-back changes 7 to 8", func(t *testing.T) {
		baseSrc := `module audit2.p0c_diff

fn bump(mut y: Int32) {
    y = 7
}

fn h(x: Int32) -> Int32 {
    let mut y = x
    bump(mut y)
    return y
}

pub fn check(x: Int32) -> Int32
    requires x == h(x)
{
    return x
}
`
		headSrc := `module audit2.p0c_diff

fn bump(mut y: Int32) {
    y = 8
}

fn h(x: Int32) -> Int32 {
    let mut y = x
    bump(mut y)
    return y
}

pub fn check(x: Int32) -> Int32
    requires x == h(x)
{
    return x
}
`
		rep := runDiffSingleSources(t, baseSrc, headSrc)
		weaken := findFindingsByCode(rep, CodeDiffP0ContractWeaken)
		if len(weaken) == 0 {
			t.Fatalf("Audit2-P0C diff violation: expected P0 %s when bump write-back changed 7 -> 8; got:\n%s",
				CodeDiffP0ContractWeaken, FormatDiffReportText(rep))
		}
		if weaken[0].Severity != DiffP0 {
			t.Fatalf("Audit2-P0C diff: expected severity P0, got %s", weaken[0].Severity)
		}
	})
}

func TestAudit2_P1A_SetAndMapInContractHelperVerifyAndDiff(t *testing.T) {
	src := `module audit2.p1a

fn setHelper() -> Bool {
    let mut s: Set<Int32> = Set.new()
    s.insert(1)
    return s.len() == 1
}

fn mapHelper() -> Bool {
    let mut m: Map<String, Int32> = Map.new()
    m.insert(key: "k", value: 1)
    return m.containsKey("k")
}

pub fn useSetHelper(x: Int32) -> Int32
    requires setHelper()
    ensures setHelper() && result == x
{
    return x
}

pub fn useMapHelper(x: Int32) -> Int32
    requires mapHelper()
    ensures mapHelper() && result == x
{
    return x
}
`
	assertL2AllVerified(t, "Audit2-P1A-L2", src)

	rep := runDiffSingleSources(t, src, src)
	if len(rep.Findings) != 0 || rep.P0Count != 0 || rep.P1Count != 0 {
		t.Fatalf("Audit2-P1A violation: RunDiffPrograms(X, X) with Set/Map in contract helpers emitted findings:\n%s",
			FormatDiffReportText(rep))
	}

	vSet := assertInterpClean(t, "Audit2-P1A-interp-set", src, "audit2.p1a", "useSetHelper", []interp.Value{interp.Int32Val(42)})
	if vSet != interp.Int32Val(42) {
		t.Fatalf("expected 42 from useSetHelper, got %v", vSet)
	}
	vMap := assertInterpClean(t, "Audit2-P1A-interp-map", src, "audit2.p1a", "useMapHelper", []interp.Value{interp.Int32Val(42)})
	if vMap != interp.Int32Val(42) {
		t.Fatalf("expected 42 from useMapHelper, got %v", vMap)
	}
}

func TestAudit2_P2_TryExprInsideContractHelper(t *testing.T) {
	src := `module audit2.p2

fn checkNonNeg(x: Int32) -> Result<Bool, String> {
    if x < 0 {
        return Err("neg")
    }
    return Ok(true)
}

fn helperWithTry(x: Int32) -> Result<Int32, String> {
    let ok = checkNonNeg(x)?
    if ok {
        return Ok(x)
    }
    return Err("unreachable")
}

pub fn compute(x: Int32) -> Int32
    requires x >= 0 && x <= 100
    ensures helperWithTry(x) == Ok(result)
{
    return x
}
`
	assertL2AllVerified(t, "Audit2-P2-try-in-contract-helper", src)

	got := assertInterpClean(t, "Audit2-P2-interp", src, "audit2.p2", "compute", []interp.Value{interp.Int32Val(5)})
	if got != interp.Int32Val(5) {
		t.Fatalf("Audit2-P2: expected 5 from compute(5), got %v", got)
	}
}

// -----------------------------------------------------------------------------
// 5. Opus Audit #3 End-to-End Differential Regressions
//    (P2 exact decl matching, P0-1, P0-2, P0-3, and P1)
// -----------------------------------------------------------------------------

func TestAudit3_P2_MatchesDeclExact(t *testing.T) {
	cases := []struct {
		got  string
		want string
		ok   bool
	}{
		{"f", "f", true},
		{"audit3.p01.f", "f", true},
		{"audit2.p0a_v6.Counter.bad", "Counter.bad", true},
		{"audit2.p0a_v5.impl(Identity for BadImpl).keep", "impl(Identity for BadImpl).keep", true},
		{"audit3.p01.foo", "f", false},
		{"audit3.p01.badActor", "bad", false},
		{"audit3.p01.my_f", "f", false},
		{"audit3.p01.f_extra", "f", false},
		{"audit3.p01.Counter.badMethod", "Counter.bad", false},
	}
	for _, tc := range cases {
		if got := matchesDeclExact(tc.got, tc.want); got != tc.ok {
			t.Errorf("matchesDeclExact(%q, %q) = %v, want %v", tc.got, tc.want, got, tc.ok)
		}
	}
}

func TestAudit3_P01_CallerSideActorInvariantScope(t *testing.T) {
	t.Run("method param shadowing actor ctor param must not corrupt caller invariant assumption", func(t *testing.T) {
		badSrc := `module audit3.p01_bad

pub actor A(limit: Int32)
    requires limit >= 0 && limit <= 10
{
    state n: Int32 = 0
    invariant self.n >= 0 && self.n <= limit

    @exclusive
    pub fn get(self, limit: Int32) -> Int32 {
        return self.n
    }
}

pub fn f() -> Unit
    effects { stateful }
{
    let a = A(5)
    let r = a.get(-1)
    assert false
}
`
		trap := assertInterpTraps(t, "Audit3-P01-bad", badSrc, "audit3.p01_bad", "f", nil)
		if trap.Code != interp.TrapContract || !strings.Contains(trap.Message, "assertion failed") {
			t.Fatalf("Audit3-P01-bad: expected assertion TrapContract, got code=%s msg=%q", trap.Code, trap.Message)
		}
		assertSpecificVCRefuted(t, runSingleL2(t, badSrc), "f", vir.VCAssert)
	})

	t.Run("positive control asserts caller-side actor invariant using ctor limit 5", func(t *testing.T) {
		goodSrc := `module audit3.p01_good

pub actor A(limit: Int32)
    requires limit >= 0 && limit <= 10
{
    state n: Int32 = 0
    invariant self.n >= 0 && self.n <= limit

    @exclusive
    pub fn get(self, limit: Int32) -> Int32
        ensures result == self.n
    {
        return self.n
    }
}

pub fn f() -> Int32
    effects { stateful }
    ensures result >= 0 && result <= 5
{
    let a = A(5)
    let r = a.get(-1)
    assert r >= 0 && r <= 5
    return r
}
`
		assertL2AllVerified(t, "Audit3-P01-good", goodSrc)
		got := assertInterpClean(t, "Audit3-P01-good", goodSrc, "audit3.p01_good", "f", nil)
		if got != interp.Int32Val(0) {
			t.Fatalf("Audit3-P01-good: expected 0, got %v", got)
		}
	})
}

func TestAudit3_P02_ClosureInContractHelperAllContextsAndDiff(t *testing.T) {
	t.Run("1. ensures with closure containing return in helper", func(t *testing.T) {
		src := `module audit3.p02_ensures

fn h(x: Int32) -> Bool {
    let g = () => { return true }
    return x > 0
}

pub fn f() -> Int32
    ensures h(result)
{
    return -4
}
`
		assertInterpTraps(t, "Audit3-P02-ensures", src, "audit3.p02_ensures", "f", nil)
		assertSpecificVCRefuted(t, runSingleL2(t, src), "f", vir.VCEnsures)
	})

	t.Run("2. ensures with try operator (?) inside closure in helper", func(t *testing.T) {
		src := `module audit3.p02_ensures_try

fn h(x: Int32) -> Bool {
    let g = (r: Result<Int32, String>) => {
        let v = r?
        return Ok(v)
    }
    return x > 0
}

pub fn f() -> Int32
    ensures h(result)
{
    return -4
}
`
		assertInterpTraps(t, "Audit3-P02-ensures-try", src, "audit3.p02_ensures_try", "f", nil)
		assertSpecificVCRefuted(t, runSingleL2(t, src), "f", vir.VCEnsures)
	})

	t.Run("3. requires with closure containing return in helper", func(t *testing.T) {
		src := `module audit3.p02_requires

fn h(x: Int32) -> Bool {
    let g = () => { return true }
    return x > 0
}

fn div(x: Int32) -> Int32
    requires h(x)
{
    return x
}

pub fn f() -> Int32 {
    return div(-4)
}
`
		assertInterpTraps(t, "Audit3-P02-requires", src, "audit3.p02_requires", "f", nil)
		assertSpecificVCRefuted(t, runSingleL2(t, src), "f", vir.VCRequires)
	})

	t.Run("4. actor invariant with closure containing return in helper", func(t *testing.T) {
		src := `module audit3.p02_actor_inv

fn h(x: Int32) -> Bool {
    let g = () => { return true }
    return x > 0
}

pub actor Box() {
    state x: Int32 = 1
    invariant h(self.x)

    @exclusive
    pub fn breakIt(self) {
        self.x = -1
    }
}

pub fn runBreak() -> Unit
    effects { stateful }
{
    let b = Box()
    b.breakIt()
}
`
		assertInterpTraps(t, "Audit3-P02-actor-inv", src, "audit3.p02_actor_inv", "runBreak", nil)
		assertSpecificVCRefuted(t, runSingleL2(t, src), "Box.breakIt", vir.VCActorInv)
	})

	t.Run("5. type where refinement with closure containing return in helper", func(t *testing.T) {
		src := `module audit3.p02_type_where

fn h(x: Int32) -> Bool {
    let g = () => { return true }
    return x > 0
}

pub type Pos(Int32) where h(value)

pub fn f() -> Int32 {
    let p = Pos.from(-4)
    return match p {
        Ok(_) => 1,
        Err(_) => {
            assert false
            0
        },
    }
}
`
		trap := assertInterpTraps(t, "Audit3-P02-type-where", src, "audit3.p02_type_where", "f", nil)
		if trap.Code != interp.TrapContract || !strings.Contains(trap.Message, "assertion failed") {
			t.Fatalf("Audit3-P02-type-where: expected assertion TrapContract, got code=%s msg=%q", trap.Code, trap.Message)
		}
		assertSpecificVCRefuted(t, runSingleL2(t, src), "f", vir.VCAssert)
	})

	t.Run("6. sheer diff detects P0 contract weakening through closure-bearing helper", func(t *testing.T) {
		baseSrc := `module audit3.p02_diff

fn h(x: Int32) -> Bool {
    let g = () => { return true }
    return x < 100
}

pub fn check(x: Int32) -> Int32
    requires h(x)
{
    return x
}
`
		headSrc := `module audit3.p02_diff

fn h(x: Int32) -> Bool {
    let g = () => { return true }
    return x < 5
}

pub fn check(x: Int32) -> Int32
    requires h(x)
{
    return x
}
`
		rep := runDiffSingleSources(t, baseSrc, headSrc)
		weaken := findFindingsByCode(rep, CodeDiffP0ContractWeaken)
		if len(weaken) == 0 {
			t.Fatalf("Audit3-P02 diff violation: expected P0 %s when requires helper changed x < 100 -> x < 5; got:\n%s",
				CodeDiffP0ContractWeaken, FormatDiffReportText(rep))
		}
		if weaken[0].Severity != DiffP0 {
			t.Fatalf("Audit3-P02 diff: expected severity P0, got %s", weaken[0].Severity)
		}
	})

	t.Run("7. positive control with clean closure in helper verifies cleanly without solver_error", func(t *testing.T) {
		src := `module audit3.p02_good

fn h(x: Int32) -> Bool {
    let g = (a: Int32) => if a < 100 { a + 1 } else { a }
    return x > 0
}

pub fn f(x: Int32) -> Int32
    requires x >= 1 && x <= 100
    ensures h(result)
{
    return x
}
`
		assertL2AllVerified(t, "Audit3-P02-good", src)
		got := assertInterpClean(t, "Audit3-P02-good", src, "audit3.p02_good", "f", []interp.Value{interp.Int32Val(7)})
		if got != interp.Int32Val(7) {
			t.Fatalf("Audit3-P02-good: expected 7, got %v", got)
		}
	})
}

func TestAudit3_P03_CompoundAssignIndexEvaluatedOnce(t *testing.T) {
	// Runtime semantics (internal/interp/eval.go):
	//   resolvePlace(xs[i]) evaluates i == 0 first;
	//   RHS nxt(mut i) increments i to 1 and returns 10;
	//   readPlace reads xs[0] == 10, adds 10 -> 20, writes back to xs[0].
	//   Final state: xs[0] == 20, xs[1] == 20, i == 1.
	// Pre-fix VIR re-evaluated xs[i] after RHS mutated i to 1, computing
	//   xs[0] = xs[1] + 10 = 30 instead of 20.
	t.Run("1a. xs[i] += nxt(mut i) false postcondition result == 30 traps and is refuted", func(t *testing.T) {
		badXs0Src := `module audit3.p03_rhs_bad0

fn nxt(mut k: Int32) -> Int32
    requires k >= 0 && k < 10
    ensures k == old(k) + 1 && result == 10
{
    k += 1
    return 10
}

pub fn badXs0() -> Int32
    ensures result == 30
{
    let mut xs: List<Int32> = [10, 20]
    let mut i: Int32 = 0
    xs[i] += nxt(mut i)
    return xs[0]
}
`
		assertInterpTraps(t, "Audit3-P03-rhs-badXs0", badXs0Src, "audit3.p03_rhs_bad0", "badXs0", nil)
		assertSpecificVCRefuted(t, runSingleL2(t, badXs0Src), "badXs0", vir.VCEnsures)
	})

	t.Run("1b. xs[i] += nxt(mut i) true postcondition matches runtime and verifies", func(t *testing.T) {
		goodSrc := `module audit3.p03_rhs_good

fn nxt(mut k: Int32) -> Int32
    requires k >= 0 && k < 10
    ensures k == old(k) + 1 && result == 10
{
    k += 1
    return 10
}

pub fn good() -> Bool
    ensures result == true
{
    let mut xs: List<Int32> = [10, 20]
    let mut i: Int32 = 0
    xs[i] += nxt(mut i)
    return xs[0] == 20 && xs[1] == 20 && i == 1
}
`
		assertL2AllVerified(t, "Audit3-P03-rhs-good", goodSrc)
		got := assertInterpClean(t, "Audit3-P03-rhs-good", goodSrc, "audit3.p03_rhs_good", "good", nil)
		if got != interp.TrueValue {
			t.Fatalf("Audit3-P03-rhs-good: expected true, got %v", got)
		}
	})

	// Runtime semantics for side-effecting index expression:
	//   resolvePlace evaluates nxt(mut i) ONCE -> i becomes 1, index is 1;
	//   xs[1] becomes 20 + 1 = 21; xs[0] == 10, xs[2] == 30, i == 1.
	t.Run("2a. xs[nxt(mut i)] += 1 false double-increment claim traps and is refuted", func(t *testing.T) {
		badSrc := `module audit3.p03_idx_bad

fn nxt(mut k: Int32) -> Int32
    requires k >= 0 && k < 2
    ensures k == old(k) + 1 && result == old(k) + 1
{
    k += 1
    return k
}

pub fn badDoubleInc() -> Int32
    ensures result == 2
{
    let mut xs: List<Int32> = [10, 20, 30]
    let mut i: Int32 = 0
    xs[nxt(mut i)] += 1
    return i
}
`
		assertInterpTraps(t, "Audit3-P03-idx-bad", badSrc, "audit3.p03_idx_bad", "badDoubleInc", nil)
		assertSpecificVCRefuted(t, runSingleL2(t, badSrc), "badDoubleInc", vir.VCEnsures)
	})

	t.Run("2b. xs[nxt(mut i)] += 1 true single-evaluation claim verifies and runs cleanly", func(t *testing.T) {
		goodSrc := `module audit3.p03_idx_good

fn nxt(mut k: Int32) -> Int32
    requires k >= 0 && k < 2
    ensures k == old(k) + 1 && result == old(k) + 1
{
    k += 1
    return k
}

pub fn goodSingleEval() -> Bool
    ensures result == true
{
    let mut xs: List<Int32> = [10, 20, 30]
    let mut i: Int32 = 0
    xs[nxt(mut i)] += 1
    return i == 1 && xs[0] == 10 && xs[1] == 21 && xs[2] == 30
}
`
		assertL2AllVerified(t, "Audit3-P03-idx-good", goodSrc)
		got := assertInterpClean(t, "Audit3-P03-idx-good", goodSrc, "audit3.p03_idx_good", "goodSingleEval", nil)
		if got != interp.TrueValue {
			t.Fatalf("Audit3-P03-idx-good: expected true, got %v", got)
		}
	})
}

func TestAudit3_P1_QuantifierLetBlockInHelper(t *testing.T) {
	src := `module audit3.p1

fn allPositiveSucc(n: Int32) -> Bool
    requires n >= 0 && n <= 100
{
    return forall i in 0..<n => {
        let y = i + 1
        y > 0
    }
}

pub fn f(n: Int32) -> Int32
    requires n >= 0 && n <= 100
    ensures allPositiveSucc(result)
{
    return n
}
`
	assertL2AllVerified(t, "Audit3-P1-L2", src)

	got := assertInterpClean(t, "Audit3-P1-interp", src, "audit3.p1", "f", []interp.Value{interp.Int32Val(5)})
	if got != interp.Int32Val(5) {
		t.Fatalf("Audit3-P1-interp: expected 5, got %v", got)
	}

	rep := runDiffSingleSources(t, src, src)
	if len(rep.Findings) != 0 || rep.P0Count != 0 || rep.P1Count != 0 {
		t.Fatalf("Audit3-P1 diff violation: RunDiffPrograms(X, X) with quantifier let-block in helper emitted findings:\n%s",
			FormatDiffReportText(rep))
	}
}

// -----------------------------------------------------------------------------
// 6. Opus Audit #4 End-to-End Differential Regressions
//    (P0-1 while decreases with mutating cond, P0-2/P0-3 quantifier body purity
//     rejected by SIR, and P0-4 calls inside quantifiers depending on bound var)
// -----------------------------------------------------------------------------

// checkDirSingleSource writes a minimal sheer.toml and a single service-layer
// .sheer file into a temporary directory and runs sir.CheckDir on it.
func checkDirSingleSource(t *testing.T, src string) *sir.Program {
	t.Helper()
	dir := t.TempDir()
	manifest := `[package]
name = "audit4-test"
version = "0.0.1"
edition = "2026"

[layers.service]
paths = ["service/**"]
allow_std = ["*"]
allow_effects = ["*"]
allow_actors = true
allow_main = true
public_boundary = true
`
	if err := os.WriteFile(filepath.Join(dir, "sheer.toml"), []byte(manifest), 0o600); err != nil {
		t.Fatalf("write sheer.toml: %v", err)
	}
	svcDir := filepath.Join(dir, "service")
	if err := os.MkdirAll(svcDir, 0o700); err != nil {
		t.Fatalf("mkdir service: %v", err)
	}
	if err := os.WriteFile(filepath.Join(svcDir, "main.sheer"), []byte(src), 0o600); err != nil {
		t.Fatalf("write service/main.sheer: %v", err)
	}
	prog, err := sir.CheckDir(dir, sir.CheckOptions{})
	if err != nil {
		t.Fatalf("sir.CheckDir failed: %v", err)
	}
	return prog
}

func TestAudit4_P01_WhileDecreasesConditionSideEffects(t *testing.T) {
	t.Run("w01 standalone while condition resets decreases measure", func(t *testing.T) {
		src := `module audit4.p01_w01

pub fn f() -> Int32
    ensures false
{
    let mut n: Int32 = 0
    while {
        n = 3
        true
    }
        invariant n >= 0 && n <= 3
        decreases n
    {
        n = 0
    }
    return 1
}
`
		trap := assertInterpTraps(t, "Audit4-P01-w01", src, "audit4.p01_w01", "f", nil)
		if trap.Code != interp.TrapContract || !strings.Contains(trap.Message, "did not strictly decrease") {
			t.Fatalf("Audit4-P01-w01: expected decreases TrapContract, got code=%s msg=%q", trap.Code, trap.Message)
		}
		assertSpecificVCRefuted(t, runSingleL2(t, src), "f", vir.VCLoopDecreasesStep)
	})

	t.Run("w06 exclusive actor method while condition resets decreases measure", func(t *testing.T) {
		src := `module audit4.p01_w06

pub actor A() {
    state n: Int32 = 0

    @exclusive
    pub fn spin(self) -> Int32
        ensures false
    {
        while {
            self.n = 3
            true
        }
            invariant self.n >= 0 && self.n <= 3
            decreases self.n
        {
            self.n = 0
        }
        return 1
    }
}

pub fn runSpin() -> Int32
    effects { stateful }
{
    let a = A()
    return a.spin()
}
`
		trap := assertInterpTraps(t, "Audit4-P01-w06", src, "audit4.p01_w06", "runSpin", nil)
		if trap.Code != interp.TrapContract || !strings.Contains(trap.Message, "did not strictly decrease") {
			t.Fatalf("Audit4-P01-w06: expected decreases TrapContract, got code=%s msg=%q", trap.Code, trap.Message)
		}
		assertSpecificVCRefuted(t, runSingleL2(t, src), "A.spin", vir.VCLoopDecreasesStep)
	})

	t.Run("positive control mutating while condition strictly decreases", func(t *testing.T) {
		src := `module audit4.p01_pos

pub fn countdown() -> Int32
    ensures result == 0
{
    let mut n: Int32 = 3
    while {
        if n > 0 {
            n -= 1
            true
        } else {
            false
        }
    }
        invariant n >= 0 && n <= 3
        decreases n
    {
    }
    return n
}
`
		got := assertInterpClean(t, "Audit4-P01-pos", src, "audit4.p01_pos", "countdown", nil)
		if got != interp.Int32Val(0) {
			t.Fatalf("Audit4-P01-pos: expected 0, got %v", got)
		}
		assertL2AllVerified(t, "Audit4-P01-pos", src)
	})
}

func TestAudit4_P02_P03_QuantifierBodyPurityRejectedBySIR(t *testing.T) {
	impureCases := []struct {
		name string
		src  string
	}{
		{
			name: "1. outer assignment inside quantifier",
			src: `module audit4.p02_assign

pub fn f() -> Bool {
    let mut i: Int32 = 0
    return forall k in 0..<3 => {
        i += 1
        true
    }
}
`,
		},
		{
			name: "2. mut arg call inside quantifier",
			src: `module audit4.p02_mut_arg

fn bump(mut x: Int32) -> Unit {
    x += 1
}

pub fn f() -> Bool {
    let mut i: Int32 = 0
    return forall k in 0..<3 => {
        bump(mut i)
        true
    }
}
`,
		},
		{
			name: "3. mut self call inside quantifier",
			src: `module audit4.p02_mut_self

pub fn f() -> Bool {
    let mut s: Set<Int32> = Set.new()
    return forall k in 0..<3 => {
        s.insert(1)
        true
    }
}
`,
		},
		{
			name: "4. return inside quantifier",
			src: `module audit4.p03_return

pub fn f(x: Int32) -> Bool {
    return forall k in 0..<3 => {
        if k == x {
            return false
        }
        true
    }
}
`,
		},
		{
			name: "5. try operator (?) inside quantifier",
			src: `module audit4.p03_try

pub fn f(r: Result<Int32, String>) -> Result<Bool, String> {
    let ok = forall k in 0..<3 => {
        let _ = r?
        true
    }
    return Ok(ok)
}
`,
		},
	}

	for _, tc := range impureCases {
		t.Run(tc.name, func(t *testing.T) {
			prog := checkDirSingleSource(t, tc.src)
			if !cst.HasErrors(prog.Diagnostics) {
				t.Fatalf("%s: expected sir.CheckDir to reject impure quantifier body with SHR-CONTRACT-IMPURE, but got zero errors", tc.name)
			}
			foundImpure := false
			var diagStrings []string
			for _, d := range prog.Diagnostics {
				diagStrings = append(diagStrings, d.String())
				if d.Code == "SHR-CONTRACT-IMPURE" {
					foundImpure = true
				}
				if strings.HasPrefix(d.Code, "SHR-PARSE-") {
					t.Fatalf("%s: unexpected parse error (test fixture invalid): %s", tc.name, d.String())
				}
			}
			if !foundImpure {
				t.Fatalf("%s: expected SHR-CONTRACT-IMPURE diagnostic, got:\n%s", tc.name, strings.Join(diagStrings, "\n"))
			}
		})
	}

	t.Run("positive control pure let-block inside quantifier passes SIR, L2, and interp", func(t *testing.T) {
		posSrc := `module audit4.p02_p03_pos

pub fn pureLetBlock() -> Bool
    ensures result == true
{
    return forall k in 0..<3 => {
        let y = k + 1
        y > 0
    }
}
`
		prog := checkDirSingleSource(t, posSrc)
		if cst.HasErrors(prog.Diagnostics) {
			t.Fatalf("Audit4-P02-P03-pos: unexpected SIR errors: %v", prog.Diagnostics)
		}

		virProg := vir.Lower(prog, vir.LowerOptions{})
		if cst.HasErrors(virProg.Diagnostics) {
			t.Fatalf("Audit4-P02-P03-pos: unexpected VIR errors: %v", virProg.Diagnostics)
		}
		ctx := context.Background()
		cfg := requireZ3Config(t, 10*time.Second)
		results, err := RunL2(ctx, prog, virProg, L2Options{Solver: cfg})
		if err != nil {
			t.Fatalf("Audit4-P02-P03-pos: RunL2 failed: %v", err)
		}
		if len(results) == 0 {
			t.Fatalf("Audit4-P02-P03-pos: expected non-empty VCs")
		}
		for _, r := range results {
			if r.Status != StatusVerified {
				t.Errorf("Audit4-P02-P03-pos: VC %s (%s) expected StatusVerified, got %s (detail=%q)",
					r.ID, r.Kind, r.Status, r.Detail)
			}
		}

		rt, err := interp.New(prog, interp.Options{StepLimit: 100_000})
		if err != nil {
			t.Fatalf("Audit4-P02-P03-pos: interp.New failed: %v", err)
		}
		got, trap := rt.EvalFunction(ctx, "audit4.p02_p03_pos", "pureLetBlock", nil, nil)
		if trap != nil {
			t.Fatalf("Audit4-P02-P03-pos: interp trapped: %s", trap.Error())
		}
		if got != interp.TrueValue {
			t.Fatalf("Audit4-P02-P03-pos: expected true, got %v", got)
		}
	})
}

func TestAudit4_P04_CallsInsideQuantifiersDependOnBoundVar(t *testing.T) {
	t.Run("q03 pure helper call inside quantifier", func(t *testing.T) {
		badSrc := `module audit4.p04_q03_bad

fn dbl(x: Int32) -> Int32
    requires x >= -100 && x <= 100
    ensures result == x * 2
{
    return x * 2
}

pub fn bad() -> Unit {
    assert !(forall k in 0..<3 => dbl(k) == k * 2)
}
`
		trap := assertInterpTraps(t, "Audit4-P04-q03-bad", badSrc, "audit4.p04_q03_bad", "bad", nil)
		if trap.Code != interp.TrapContract || !strings.Contains(trap.Message, "assertion failed") {
			t.Fatalf("Audit4-P04-q03-bad: expected assertion TrapContract, got code=%s msg=%q", trap.Code, trap.Message)
		}
		assertSpecificVCRefuted(t, runSingleL2(t, badSrc), "bad", vir.VCAssert)

		goodSrc := `module audit4.p04_q03_good

fn dbl(x: Int32) -> Int32
    requires x >= -100 && x <= 100
    ensures result == x * 2
{
    return x * 2
}

pub fn good() -> Unit {
    assert forall k in 0..<3 => dbl(k) == k * 2
}
`
		assertL2AllVerified(t, "Audit4-P04-q03-good", goodSrc)
		assertInterpClean(t, "Audit4-P04-q03-good", goodSrc, "audit4.p04_q03_good", "good", nil)
	})

	t.Run("q07 local closure call inside quantifier", func(t *testing.T) {
		src := `module audit4.p04_q07

pub fn badClosure() -> Unit {
    let g = (k: Int32) => k * 2
    assert !(forall k in 0..<3 => g(k) == k * 2)
}
`
		trap := assertInterpTraps(t, "Audit4-P04-q07", src, "audit4.p04_q07", "badClosure", nil)
		if trap.Code != interp.TrapContract || !strings.Contains(trap.Message, "assertion failed") {
			t.Fatalf("Audit4-P04-q07: expected assertion TrapContract, got code=%s msg=%q", trap.Code, trap.Message)
		}
		assertSpecificVCRefuted(t, runSingleL2(t, src), "badClosure", vir.VCAssert)
	})

	t.Run("r01 fn parameter call inside quantifier", func(t *testing.T) {
		src := `module audit4.p04_r01

pub fn badParam(xs: List<Int32>, p: fn(Int32) -> Int32) -> Bool
    requires forall x in xs => p(x) == x
    ensures xs.len() < 2 || xs[0] == xs[1]
{
    return true
}

pub fn runBadParam() -> Bool {
    return badParam(xs: [1, 2], p: (x: Int32) => x)
}
`
		trap := assertInterpTraps(t, "Audit4-P04-r01", src, "audit4.p04_r01", "runBadParam", nil)
		if trap.Code != interp.TrapContract {
			t.Fatalf("Audit4-P04-r01: expected TrapContract, got code=%s msg=%q", trap.Code, trap.Message)
		}
		assertSpecificVCRefuted(t, runSingleL2(t, src), "badParam", vir.VCEnsures)
	})

	t.Run("r08 call inside let-block inside quantifier", func(t *testing.T) {
		src := `module audit4.p04_r08

fn dbl(x: Int32) -> Int32
    requires x >= -100 && x <= 100
    ensures result == x * 2
{
    return x * 2
}

pub fn badLetQuant() -> Unit {
    assert !(forall k in 0..<3 => {
        let y = dbl(k)
        y == k * 2
    })
}
`
		trap := assertInterpTraps(t, "Audit4-P04-r08", src, "audit4.p04_r08", "badLetQuant", nil)
		if trap.Code != interp.TrapContract || !strings.Contains(trap.Message, "assertion failed") {
			t.Fatalf("Audit4-P04-r08: expected assertion TrapContract, got code=%s msg=%q", trap.Code, trap.Message)
		}
		assertSpecificVCRefuted(t, runSingleL2(t, src), "badLetQuant", vir.VCAssert)
	})
}

// =============================================================================
// 7. Audit #5 P0-1 Regression: sheer diff with quantified closures (all 6 surfaces)
// =============================================================================

func TestAudit5_P01_DiffQuantifiedClosuresAllSixSurfaces(t *testing.T) {
	_ = requireZ3Config(t, 10*time.Second)

	assertDiffHasP0Code := func(t *testing.T, label, baseSrc, headSrc, wantCode string) {
		t.Helper()
		rep := runDiffSingleSources(t, baseSrc, headSrc)
		if rep.P0Count == 0 {
			t.Fatalf("%s: expected P0 finding (%s), got P0=0 P1=%d", label, wantCode, rep.P1Count)
		}
		found := false
		for _, f := range rep.Findings {
			if f.Severity == DiffP0 && f.Code == wantCode {
				found = true
				break
			}
		}
		if !found {
			t.Fatalf("%s: expected P0 code %s, got findings: %+v", label, wantCode, rep.Findings)
		}
	}

	t.Run("1. fn requires", func(t *testing.T) {
		baseSrc := `module audit5.diff_qcl_req

fn ap(k: fn(Int32) -> Bool, x: Int32) -> Bool {
    return k(x)
}

pub fn f(x: Int32) -> Int32
    requires x >= -1000 && x <= 1000
    requires forall i in 0..<2 => ap(k: (a: Int32) => { return a > i - 5 }, x: x)
{
    return x
}
`
		headSrc := `module audit5.diff_qcl_req

fn ap(k: fn(Int32) -> Bool, x: Int32) -> Bool {
    return k(x)
}

pub fn f(x: Int32) -> Int32
    requires x >= -1000 && x <= 1000
    requires forall i in 0..<2 => ap(k: (a: Int32) => { return a > i + 500 }, x: x)
{
    return x
}
`
		// Runtime divergence check: f(1) passes on base and traps on head.
		assertInterpClean(t, "Audit5-P01-req-base", baseSrc, "audit5.diff_qcl_req", "f", []interp.Value{interp.Int32Val(1)})
		trap := assertInterpTraps(t, "Audit5-P01-req-head", headSrc, "audit5.diff_qcl_req", "f", []interp.Value{interp.Int32Val(1)})
		if trap.Code != interp.TrapContract {
			t.Fatalf("expected TrapContract on head f(1), got %s: %s", trap.Code, trap.Message)
		}
		assertDiffHasP0Code(t, "fn requires", baseSrc, headSrc, CodeDiffP0ContractWeaken)
	})

	t.Run("2. fn ensures", func(t *testing.T) {
		baseSrc := `module audit5.diff_qcl_ens

fn ap(k: fn(Int32) -> Bool, x: Int32) -> Bool {
    return k(x)
}

pub fn f(x: Int32) -> Int32
    requires x >= 0 && x <= 100
    ensures forall i in 0..<2 => ap(k: (a: Int32) => { return a > i + 500 }, x: result)
{
    return x + 600
}
`
		headSrc := `module audit5.diff_qcl_ens

fn ap(k: fn(Int32) -> Bool, x: Int32) -> Bool {
    return k(x)
}

pub fn f(x: Int32) -> Int32
    requires x >= 0 && x <= 100
    ensures forall i in 0..<2 => ap(k: (a: Int32) => { return a > i - 5 }, x: result)
{
    return x + 600
}
`
		assertDiffHasP0Code(t, "fn ensures", baseSrc, headSrc, CodeDiffP0ContractWeaken)
	})

	t.Run("3. quantifier inside a contract helper", func(t *testing.T) {
		baseSrc := `module audit5.diff_qcl_helper

fn ap(k: fn(Int32) -> Bool, x: Int32) -> Bool {
    return k(x)
}

fn okInput(x: Int32) -> Bool {
    return forall i in 0..<2 => ap(k: (a: Int32) => { return a > i - 5 }, x: x)
}

pub fn f(x: Int32) -> Int32
    requires x >= -1000 && x <= 1000
    requires okInput(x)
{
    return x
}
`
		headSrc := `module audit5.diff_qcl_helper

fn ap(k: fn(Int32) -> Bool, x: Int32) -> Bool {
    return k(x)
}

fn okInput(x: Int32) -> Bool {
    return forall i in 0..<2 => ap(k: (a: Int32) => { return a > i + 500 }, x: x)
}

pub fn f(x: Int32) -> Int32
    requires x >= -1000 && x <= 1000
    requires okInput(x)
{
    return x
}
`
		assertDiffHasP0Code(t, "quantifier in helper", baseSrc, headSrc, CodeDiffP0ContractWeaken)
	})

	t.Run("4. type where", func(t *testing.T) {
		baseSrc := `module audit5.diff_qcl_where

fn ap(k: fn(Int32) -> Bool, x: Int32) -> Bool {
    return k(x)
}

pub type Bounded(Int32) where value >= -1000 && value <= 1000 && (forall i in 0..<2 => ap(k: (a: Int32) => { return a > i - 5 }, x: value))
`
		headSrc := `module audit5.diff_qcl_where

fn ap(k: fn(Int32) -> Bool, x: Int32) -> Bool {
    return k(x)
}

pub type Bounded(Int32) where value >= -1000 && value <= 1000 && (forall i in 0..<2 => ap(k: (a: Int32) => { return a > i + 500 }, x: value))
`
		assertDiffHasP0Code(t, "type where", baseSrc, headSrc, CodeDiffP0ContractWeaken)
	})

	t.Run("5. actor constructor requires", func(t *testing.T) {
		baseSrc := `module audit5.diff_qcl_actor

fn ap(k: fn(Int32) -> Bool, x: Int32) -> Bool {
    return k(x)
}

pub actor Gate(x: Int32)
    requires x >= -1000 && x <= 1000
    requires forall i in 0..<2 => ap(k: (a: Int32) => { return a > i - 5 }, x: x)
{
    state n: Int32 = 0
}
`
		headSrc := `module audit5.diff_qcl_actor

fn ap(k: fn(Int32) -> Bool, x: Int32) -> Bool {
    return k(x)
}

pub actor Gate(x: Int32)
    requires x >= -1000 && x <= 1000
    requires forall i in 0..<2 => ap(k: (a: Int32) => { return a > i + 500 }, x: x)
{
    state n: Int32 = 0
}
`
		assertDiffHasP0Code(t, "actor ctor requires", baseSrc, headSrc, CodeDiffP0ContractWeaken)
	})

	t.Run("6. effect operation requires", func(t *testing.T) {
		baseSrc := `module audit5.diff_qcl_effect

fn ap(k: fn(Int32) -> Bool, x: Int32) -> Bool {
    return k(x)
}

pub effect Port {
    fn send(x: Int32) -> Int32
        requires x >= -1000 && x <= 1000
        requires forall i in 0..<2 => ap(k: (a: Int32) => { return a > i - 5 }, x: x)
}
`
		headSrc := `module audit5.diff_qcl_effect

fn ap(k: fn(Int32) -> Bool, x: Int32) -> Bool {
    return k(x)
}

pub effect Port {
    fn send(x: Int32) -> Int32
        requires x >= -1000 && x <= 1000
        requires forall i in 0..<2 => ap(k: (a: Int32) => { return a > i + 500 }, x: x)
}
`
		assertDiffHasP0Code(t, "effect op requires", baseSrc, headSrc, CodeDiffP0EffectWeaken)
	})
}

// =============================================================================
// 8. Audit #6 P0-1 Regression: actor-state diff symbol prefix collision
// =============================================================================

func TestAudit6_P01_DiffActorStatePrefixNoCollision(t *testing.T) {
	_ = requireZ3Config(t, 10*time.Second)

	assertWeakened := func(t *testing.T, label, baseSrc, headSrc string) {
		t.Helper()
		rep := runDiffSingleSources(t, baseSrc, headSrc)
		if rep.P0Count == 0 {
			t.Fatalf("%s: expected P0 (%s), got P0=0 P1=%d", label, CodeDiffP0ContractWeaken, rep.P1Count)
		}
		found := false
		for _, f := range rep.Findings {
			if f.Severity == DiffP0 && f.Code == CodeDiffP0ContractWeaken {
				found = true
				break
			}
		}
		if !found {
			t.Fatalf("%s: expected P0 code %s, got findings: %+v", label, CodeDiffP0ContractWeaken, rep.Findings)
		}
	}

	t.Run("removed uid with kept base_id (collision case)", func(t *testing.T) {
		baseSrc := `module audit6.diff_st_base_col

pub actor Account(start: Int32)
    requires start >= 1 && start <= 9
{
    state uid: Int32 = start
    state base_id: Int32 = start
    invariant self.uid >= 1
    invariant self.base_id >= 1
}
`
		headSrc := `module audit6.diff_st_base_col

pub actor Account(start: Int32)
    requires start >= 1 && start <= 9
{
    state base_id: Int32 = start
    invariant self.base_id >= 1
}
`
		assertWeakened(t, "removed uid / kept base_id", baseSrc, headSrc)
	})

	t.Run("removed uid with kept base_ref (control)", func(t *testing.T) {
		baseSrc := `module audit6.diff_st_base_ctrl

pub actor Account(start: Int32)
    requires start >= 1 && start <= 9
{
    state uid: Int32 = start
    state base_ref: Int32 = start
    invariant self.uid >= 1
    invariant self.base_ref >= 1
}
`
		headSrc := `module audit6.diff_st_base_ctrl

pub actor Account(start: Int32)
    requires start >= 1 && start <= 9
{
    state base_ref: Int32 = start
    invariant self.base_ref >= 1
}
`
		assertWeakened(t, "removed uid / kept base_ref control", baseSrc, headSrc)
	})

	t.Run("added ux swapping invariant from head_x (collision case)", func(t *testing.T) {
		baseSrc := `module audit6.diff_st_head_col

pub actor Account(start: Int32)
    requires start >= 1 && start <= 9
{
    state head_x: Int32 = start
    invariant self.head_x >= 1
}
`
		headSrc := `module audit6.diff_st_head_col

pub actor Account(start: Int32)
    requires start >= 1 && start <= 9
{
    state head_x: Int32 = start
    state ux: Int32 = start
    invariant self.ux >= 1
}
`
		assertWeakened(t, "added ux / kept head_x", baseSrc, headSrc)
	})

	t.Run("added ux swapping invariant from other (control)", func(t *testing.T) {
		baseSrc := `module audit6.diff_st_head_ctrl

pub actor Account(start: Int32)
    requires start >= 1 && start <= 9
{
    state other: Int32 = start
    invariant self.other >= 1
}
`
		headSrc := `module audit6.diff_st_head_ctrl

pub actor Account(start: Int32)
    requires start >= 1 && start <= 9
{
    state other: Int32 = start
    state ux: Int32 = start
    invariant self.ux >= 1
}
`
		assertWeakened(t, "added ux / kept other control", baseSrc, headSrc)
	})
}
