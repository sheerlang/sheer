package verify

import (
	"bytes"
	"context"
	"encoding/json"
	"os"
	"os/exec"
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

func checkSingleTestSource(t *testing.T, src string) *sir.Program {
	t.Helper()
	prog := sir.CheckSingleSource("test.sheer", src, "", false, sir.CheckOptions{})
	if cst.HasErrors(prog.Diagnostics) {
		var msgs []string
		for _, d := range prog.Diagnostics {
			msgs = append(msgs, d.String())
		}
		t.Fatalf("SIR check errors:\n%s", strings.Join(msgs, "\n"))
	}
	return prog
}

func runSingleL2(t *testing.T, src string) []VCResult {
	t.Helper()
	ctx := context.Background()
	cfg := requireZ3Config(t, 10*time.Second)
	prog := checkSingleTestSource(t, src)
	virProg := vir.Lower(prog, vir.LowerOptions{})
	if cst.HasErrors(virProg.Diagnostics) {
		t.Fatalf("unexpected VIR diagnostics: %v", virProg.Diagnostics)
	}
	results, err := RunL2(ctx, prog, virProg, L2Options{Solver: cfg})
	if err != nil {
		t.Fatalf("RunL2 failed: %v", err)
	}
	return results
}

func diffSingleFiles(t *testing.T, baseSrc, headSrc string) *DiffReport {
	t.Helper()
	ctx := context.Background()
	cfg := requireZ3Config(t, 10*time.Second)
	dir := t.TempDir()
	oldFile := filepath.Join(dir, "old.sheer")
	newFile := filepath.Join(dir, "new.sheer")
	if err := os.WriteFile(oldFile, []byte(baseSrc), 0o600); err != nil {
		t.Fatalf("write old.sheer: %v", err)
	}
	if err := os.WriteFile(newFile, []byte(headSrc), 0o600); err != nil {
		t.Fatalf("write new.sheer: %v", err)
	}
	report, err := RunDiffPaths(ctx, oldFile, newFile, DiffOptions{Solver: cfg, FailOnP0: true})
	if err != nil {
		t.Fatalf("RunDiffPaths failed: %v (diagnostics=%v)", err, report.Diagnostics)
	}
	return report
}

func findFindingsByCode(r *DiffReport, code string) []DiffFinding {
	var out []DiffFinding
	for _, f := range r.Findings {
		if f.Code == code {
			out = append(out, f)
		}
	}
	return out
}

// -----------------------------------------------------------------------------
// 1. Full `examples/` L2 Verification via RunL2 (skipping *_test.sheer)
// -----------------------------------------------------------------------------

func TestRunL2AllExamplesVerified(t *testing.T) {
	ctx := context.Background()
	cfg := requireZ3Config(t, 15*time.Second)
	root := filepath.Join("..", "..")

	sirProg, _, err := pkg.CheckDir(root, pkg.LoadOptions{})
	if err != nil {
		t.Fatalf("pkg.CheckDir failed: %v", err)
	}
	if cst.HasErrors(sirProg.Diagnostics) {
		t.Fatalf("examples have SIR errors: %v", sirProg.Diagnostics)
	}

	virProg := vir.Lower(sirProg, vir.LowerOptions{IncludeTests: false})
	if cst.HasErrors(virProg.Diagnostics) {
		t.Fatalf("examples have VIR diagnostics: %v", virProg.Diagnostics)
	}
	if len(virProg.VCs) == 0 {
		t.Fatalf("expected non-empty VCs on examples")
	}

	results, err := RunL2(ctx, sirProg, virProg, L2Options{Solver: cfg})
	if err != nil {
		t.Fatalf("RunL2 failed: %v", err)
	}
	if len(results) != len(virProg.VCs) {
		t.Fatalf("expected %d VC results, got %d", len(virProg.VCs), len(results))
	}

	for _, res := range results {
		if strings.Contains(res.Module, "_test") {
			t.Fatalf("expected *_test.sheer to be skipped, got VC %s", res.ID)
		}
		if res.Status != StatusVerified {
			t.Errorf("example VC %s (%s) not verified: status=%s detail=%q witness=%+v",
				res.ID, res.Kind, res.Status, res.Detail, res.Witness)
		}
	}
}

// -----------------------------------------------------------------------------
// 2. M1 Regression: `fn half(x: Int32) requires x >= 0` passed as FnRef
// -----------------------------------------------------------------------------

func TestRunL2_M1_FnValueRequiresRefuted(t *testing.T) {
	src := `module m1.reg

fn half(x: Int32) -> Int32
    requires x >= 0
{
    return x / 2
}

fn apply(f: fn(Int32) -> Int32, x: Int32) -> Int32 {
    return f(x)
}

pub fn bad() -> Int32 {
    return apply(f: half, x: -4)
}
`
	results := runSingleL2(t, src)
	foundRefuted := false
	for _, r := range results {
		if r.Kind == string(vir.VCRequires) && r.Status == StatusRefuted {
			foundRefuted = true
		}
	}
	if !foundRefuted {
		t.Fatalf("M1 violation: expected VC-REQUIRES to be StatusRefuted for passing constrained `half` as fn value; got %+v", results)
	}
}

// -----------------------------------------------------------------------------
// 3. M2 Regression: `Map<String, Float64>` `assert m.sameEntries(m)` -> Refuted
// -----------------------------------------------------------------------------

func TestRunL2_M2_MapFloat64SameEntriesRefuted(t *testing.T) {
	src := `module m2.reg

pub fn checkReflexive(m: Map<String, Float64>) -> Unit {
    assert m.sameEntries(m)
}
`
	results := runSingleL2(t, src)
	foundRefuted := false
	for _, r := range results {
		if r.Kind == string(vir.VCAssert) && r.Status == StatusRefuted {
			foundRefuted = true
		}
	}
	if !foundRefuted {
		t.Fatalf("M2 violation: expected `assert m.sameEntries(m)` on Map<String, Float64> to be StatusRefuted (NaN counterexample); got %+v", results)
	}
}

// -----------------------------------------------------------------------------
// 4. M3 Regression: All 3 Contradictory Vacuity Cases MUST NOT Verify +
//    1 Valid Satisfiable Set<Int32> Vacuity Case DOES Verify
// -----------------------------------------------------------------------------

func TestRunL2_M3_VacuitySoundnessGate(t *testing.T) {
	// Case 1: List<DiscountPct> len >= 3, all elements > 100 (contradictory!).
	src1 := `module m3.case1

pub type DiscountPct(Int32) where value >= 0 && value <= 50

pub fn bad1(xs: List<DiscountPct>) -> Int32
    requires xs.len() >= 3
    requires forall x in xs => x.value() > 100
{
    return xs.len()
}
`
	res1 := runSingleL2(t, src1)
	checked1 := false
	for _, r := range res1 {
		if r.Kind == string(vir.VCVacuity) && r.Decl == "bad1" {
			checked1 = true
			if r.Status == StatusVerified {
				t.Fatalf("M3 Case 1 violation: contradictory List<DiscountPct> vacuity returned StatusVerified!")
			}
		}
	}
	if !checked1 {
		t.Fatalf("M3 Case 1: expected VC-VACUITY for bad1, got %+v", res1)
	}

	// Case 2: type Big(Set<Bool>) where value.len() >= 3 (contradictory: |Bool| = 2!).
	src2 := `module m3.case2

pub type Big(Set<Bool>) where value.len() >= 3
`
	res2 := runSingleL2(t, src2)
	checked2 := false
	for _, r := range res2 {
		if r.Kind == string(vir.VCVacuity) && r.Decl == "Big" {
			checked2 = true
			if r.Status == StatusVerified {
				t.Fatalf("M3 Case 2 violation: contradictory Set<Bool> len>=3 vacuity returned StatusVerified!")
			}
		}
	}
	if !checked2 {
		t.Fatalf("M3 Case 2: expected VC-VACUITY for Big, got %+v", res2)
	}

	// Case 3: "${x}" == "abc" with x: Float64 (contradictory: Float64 never formats as "abc"!).
	src3 := `module m3.case3

pub fn bad3(x: Float64) -> Int32
    requires "${x}" == "abc"
{
    return 1
}
`
	res3 := runSingleL2(t, src3)
	checked3 := false
	for _, r := range res3 {
		if r.Kind == string(vir.VCVacuity) && r.Decl == "bad3" {
			checked3 = true
			if r.Status == StatusVerified {
				t.Fatalf("M3 Case 3 violation: contradictory Float64 interpolation vacuity returned StatusVerified!")
			}
		}
	}
	if !checked3 {
		t.Fatalf("M3 Case 3: expected VC-VACUITY for bad3, got %+v", res3)
	}

	// Case 4 (Positive): Valid satisfiable Set<Int32> vacuity DOES verify via M3!
	src4 := `module m3.case4

pub fn validSet(s: Set<Int32>) -> Int32
    requires s.len() >= 1 && s.len() <= 10
{
    return s.len()
}
`
	res4 := runSingleL2(t, src4)
	checked4 := false
	for _, r := range res4 {
		if r.Kind == string(vir.VCVacuity) && r.Decl == "validSet" {
			checked4 = true
			if r.Status != StatusVerified {
				t.Fatalf("M3 positive Set<Int32> vacuity expected StatusVerified, got %s (%s)", r.Status, r.Detail)
			}
		}
	}
	if !checked4 {
		t.Fatalf("M3 Case 4: expected VC-VACUITY for validSet, got %+v", res4)
	}
}

// -----------------------------------------------------------------------------
// 5. M5 Quantifier Skolemization + Z3 Map.insert Frame Regression
// -----------------------------------------------------------------------------

func TestRunL2_M5_QuantifierAndMapInsertFrame(t *testing.T) {
	src := `module m5.reg

pub type DiscountPct(Int32) where value >= 0 && value <= 50

pub fn allDiscountsBounded(xs: List<DiscountPct>) -> Bool
    ensures forall x in xs => x.value() <= 50
{
    return true
}

pub fn mapFramePreserved(m1: Map<String, Int32>, k1: String, v1: Int32, k2: String) -> Int32 {
    let mut m2 = m1
    m2.insert(key: k1, value: v1)
    assert k1 != k2 implies m2.get(k2) == m1.get(k2)
    return 0
}
`
	results := runSingleL2(t, src)
	if len(results) == 0 {
		t.Fatalf("expected non-empty VCs")
	}
	for _, r := range results {
		if r.Status != StatusVerified {
			t.Errorf("M5/Map.insert VC %s (%s) expected StatusVerified, got %s (detail=%q, witness=%+v)",
				r.ID, r.Kind, r.Status, r.Detail, r.Witness)
		}
	}
}

// -----------------------------------------------------------------------------
// 6. M4 Mandatory Test: `sheer diff X X` on full `examples/` -> ZERO findings!
// -----------------------------------------------------------------------------

func TestDiffSelfExamplesZeroFindings(t *testing.T) {
	ctx := context.Background()
	cfg := requireZ3Config(t, 15*time.Second)
	root := filepath.Join("..", "..")

	report, err := RunDiffPaths(ctx, root, root, DiffOptions{
		Solver:   cfg,
		FailOnP0: true,
		FailOnP1: true,
	})
	if err != nil {
		t.Fatalf("RunDiffPaths(examples, examples) failed: %v", err)
	}
	if len(report.Findings) != 0 || report.P0Count != 0 || report.P1Count != 0 {
		t.Fatalf("M4 violation: expected ZERO findings on diff(examples, examples), got P0=%d P1=%d:\n%s",
			report.P0Count, report.P1Count, FormatDiffReportText(report))
	}
}

// -----------------------------------------------------------------------------
// 7. P0-5 / M6 Diff Regressions (Single `.sheer` Files Without Any `.git`)
// -----------------------------------------------------------------------------

func TestDiffPrivateHelperAndConstWeakeningConfirmed(t *testing.T) {
	baseSrc := `module app.pricing

const MIN_PRICE: Int32 = 100

fn minAllowed(x: Int32) -> Bool {
    return x >= MIN_PRICE
}

pub fn quote(x: Int32) -> Int32
    requires x >= 0 && x <= 1000
    ensures minAllowed(result)
{
    if x < 100 {
        return 100
    }
    return x
}
`
	headSrc := `module app.pricing

const MIN_PRICE: Int32 = 10

fn minAllowed(x: Int32) -> Bool {
    return x >= MIN_PRICE
}

pub fn quote(x: Int32) -> Int32
    requires x >= 0 && x <= 1000
    ensures minAllowed(result)
{
    if x < 10 {
        return 10
    }
    return x
}
`
	report := diffSingleFiles(t, baseSrc, headSrc)
	weaken := findFindingsByCode(report, CodeDiffP0ContractWeaken)
	if len(weaken) == 0 {
		t.Fatalf("expected P0 %s when private const/helper weakened unchanged pub contract; got:\n%s",
			CodeDiffP0ContractWeaken, FormatDiffReportText(report))
	}
	confirmed := false
	for _, f := range weaken {
		if f.Severity != DiffP0 {
			t.Errorf("expected DiffP0, got %s", f.Severity)
		}
		if f.WitnessStatus == WitnessConfirmed || f.WitnessStatus == WitnessConfirmedRuntimeRegression {
			confirmed = true
		}
	}
	if !confirmed {
		t.Fatalf("expected interpreter witness confirmation (confirmed or confirmed_runtime_regression), got %+v", weaken)
	}
}

func TestDiffActorInvariantWeakeningAndCtorEquivalence(t *testing.T) {
	// 1. Actor invariant weakening -> P0 (SHR-DIFF-P0-CONTRACT-WEAKEN)
	baseInv := `module app.inv

pub actor Counter(limit: Int32)
    requires limit >= 1 && limit <= 100
{
    state count: Int32 = 0
    invariant self.count >= 0 && self.count <= limit

    @exclusive
    pub fn get(self) -> Int32 {
        return self.count
    }
}
`
	headInv := `module app.inv

pub actor Counter(limit: Int32)
    requires limit >= 1 && limit <= 100
{
    state count: Int32 = 0
    invariant self.count >= 0

    @exclusive
    pub fn get(self) -> Int32 {
        return self.count
    }
}
`
	repInv := diffSingleFiles(t, baseInv, headInv)
	invFindings := findFindingsByCode(repInv, CodeDiffP0ContractWeaken)
	if len(invFindings) == 0 {
		t.Fatalf("M6 violation: expected P0 %s on actor invariant weakening; got:\n%s",
			CodeDiffP0ContractWeaken, FormatDiffReportText(repInv))
	}
	if invFindings[0].WitnessStatus != WitnessConfirmed {
		t.Fatalf("P2 witness regression: expected WitnessConfirmed for actor invariant weakening, got %s (base=%q head=%q detail=%q)",
			invFindings[0].WitnessStatus, invFindings[0].BaseOutcome, invFindings[0].HeadOutcome, invFindings[0].Detail)
	}
	if strings.Contains(invFindings[0].HeadOutcome, "not in scope") || strings.Contains(invFindings[0].BaseOutcome, "not in scope") {
		t.Fatalf("P2 witness regression: unexpected `self is not in scope` error: base=%q head=%q",
			invFindings[0].BaseOutcome, invFindings[0].HeadOutcome)
	}

	// 2. Actor ctor requires strengthening -> P0
	headCtorStrong := strings.Replace(baseInv, "limit >= 1 && limit <= 100", "limit >= 10 && limit <= 100", 1)
	repStrong := diffSingleFiles(t, baseInv, headCtorStrong)
	if len(findFindingsByCode(repStrong, CodeDiffP0ContractWeaken)) == 0 {
		t.Fatalf("P0-5 violation: expected P0 on actor ctor requires strengthening; got:\n%s", FormatDiffReportText(repStrong))
	}

	// 3. Actor ctor requires weakening -> P0 (equivalence <=>!)
	headCtorWeak := strings.Replace(baseInv, "limit >= 1 && limit <= 100", "limit >= 0 && limit <= 100", 1)
	repWeak := diffSingleFiles(t, baseInv, headCtorWeak)
	if len(findFindingsByCode(repWeak, CodeDiffP0ContractWeaken)) == 0 {
		t.Fatalf("P0-5 violation: expected P0 on actor ctor requires weakening (<=>); got:\n%s", FormatDiffReportText(repWeak))
	}
}

func TestDiffIdempotentRemoval(t *testing.T) {
	baseSrc := `module app.idem

@idempotent
pub fn normalize(x: Int32) -> Int32 {
    return x
}
`
	headSrc := `module app.idem

pub fn normalize(x: Int32) -> Int32 {
    return x
}
`
	rep := diffSingleFiles(t, baseSrc, headSrc)
	if len(findFindingsByCode(rep, CodeDiffP0ContractWeaken)) == 0 {
		t.Fatalf("M6 violation: expected P0 %s on @idempotent removal; got:\n%s",
			CodeDiffP0ContractWeaken, FormatDiffReportText(rep))
	}
}

func TestDiffTypeWhereEquivalenceBothDirections(t *testing.T) {
	baseSrc := `module app.wrap

pub type Pct(Int32) where value >= 0 && value <= 50
`
	headStrong := `module app.wrap

pub type Pct(Int32) where value >= 0 && value <= 40
`
	headWeak := `module app.wrap

pub type Pct(Int32) where value >= 0 && value <= 60
`
	repStrong := diffSingleFiles(t, baseSrc, headStrong)
	if len(findFindingsByCode(repStrong, CodeDiffP0ContractWeaken)) == 0 {
		t.Fatalf("expected P0 on type where strengthening; got:\n%s", FormatDiffReportText(repStrong))
	}
	repWeak := diffSingleFiles(t, baseSrc, headWeak)
	if len(findFindingsByCode(repWeak, CodeDiffP0ContractWeaken)) == 0 {
		t.Fatalf("expected P0 on type where weakening; got:\n%s", FormatDiffReportText(repWeak))
	}
}

func TestDiffEffectOpRequiresEquivalenceBothDirections(t *testing.T) {
	baseSrc := `module app.eff

pub effect Store {
    fn put(amount: Int32) -> Int32
        requires amount >= 1 && amount <= 100
        ensures result >= 0
}
`
	headStrong := strings.Replace(baseSrc, "amount >= 1 && amount <= 100", "amount >= 10 && amount <= 100", 1)
	headWeak := strings.Replace(baseSrc, "amount >= 1 && amount <= 100", "amount >= 0 && amount <= 100", 1)

	repStrong := diffSingleFiles(t, baseSrc, headStrong)
	if len(findFindingsByCode(repStrong, CodeDiffP0EffectWeaken)) == 0 {
		t.Fatalf("expected P0 %s on effect op requires strengthening; got:\n%s",
			CodeDiffP0EffectWeaken, FormatDiffReportText(repStrong))
	}
	repWeak := diffSingleFiles(t, baseSrc, headWeak)
	if len(findFindingsByCode(repWeak, CodeDiffP0EffectWeaken)) == 0 {
		t.Fatalf("expected P0 %s on effect op requires weakening (<=>); got:\n%s",
			CodeDiffP0EffectWeaken, FormatDiffReportText(repWeak))
	}
}

func TestDiffParamLabelRenameAndRowVarAlphaEquiv(t *testing.T) {
	// 1. 2-arg param label rename -> P0 (SHR-DIFF-P0-SIGNATURE-BREAK)
	baseTwo := `module app.lbl

pub fn addPair(left: Int32, right: Int32) -> Int32
    requires left >= 0 && left <= 100 && right >= 0 && right <= 100
{
    return left + right
}
`
	headTwoRenamed := `module app.lbl

pub fn addPair(a: Int32, right: Int32) -> Int32
    requires a >= 0 && a <= 100 && right >= 0 && right <= 100
{
    return a + right
}
`
	repTwo := diffSingleFiles(t, baseTwo, headTwoRenamed)
	if len(findFindingsByCode(repTwo, CodeDiffP0SignatureBreak)) == 0 {
		t.Fatalf("expected P0 %s on 2-arg param label rename; got:\n%s",
			CodeDiffP0SignatureBreak, FormatDiffReportText(repTwo))
	}

	// 2. 1-arg param rename -> ZERO findings!
	baseOne := `module app.one

pub fn doubleVal(x: Int32) -> Int32
    requires x >= 0 && x <= 100
    ensures result == x + x
{
    return x + x
}
`
	headOneRenamed := `module app.one

pub fn doubleVal(amount: Int32) -> Int32
    requires amount >= 0 && amount <= 100
    ensures result == amount + amount
{
    return amount + amount
}
`
	repOne := diffSingleFiles(t, baseOne, headOneRenamed)
	if len(repOne.Findings) != 0 {
		t.Fatalf("expected ZERO findings on 1-arg param rename; got:\n%s", FormatDiffReportText(repOne))
	}

	// 3. Row var rename (`<effects E>` -> `<effects Eff>`) -> ZERO findings!
	baseRow := `module app.row

pub fn runAction<T, effects E>(f: fn() -> T effects { E }) -> T
    effects { E }
{
    return f()
}
`
	headRow := `module app.row

pub fn runAction<T, effects Eff>(f: fn() -> T effects { Eff }) -> T
    effects { Eff }
{
    return f()
}
`
	repRow := diffSingleFiles(t, baseRow, headRow)
	if len(repRow.Findings) != 0 {
		t.Fatalf("expected ZERO findings on row var rename (<effects E> -> <effects Eff>); got:\n%s", FormatDiffReportText(repRow))
	}
}

func TestDiffSealedExternalPackageTransitiveHelperEdit(t *testing.T) {
	ctx := context.Background()
	cfg := requireZ3Config(t, 10*time.Second)

	makePkg := func(extHelperBody string) string {
		dir := t.TempDir()
		manifest := `[package]
name = "sealed-ext-test"
version = "0.0.1"
edition = "2026"

[dependencies]
ext = { path = "packages/ext" }

[layers.domain]
paths = ["src/domain/**"]

[layers.workflow]
paths = ["src/workflow/**"]
depends_on = ["domain"]
allow_effects = ["suspends", "stateful", "self.*"]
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
`
		writeF := func(rel, body string) {
			p := filepath.Join(dir, filepath.FromSlash(rel))
			if err := os.MkdirAll(filepath.Dir(p), 0o755); err != nil {
				t.Fatalf("mkdir %s: %v", p, err)
			}
			if err := os.WriteFile(p, []byte(body), 0o600); err != nil {
				t.Fatalf("write %s: %v", p, err)
			}
		}
		writeF("sheer.toml", manifest)
		writeF("packages/ext/sheer.toml", `[package]
name = "ext"
version = "0.0.1"
edition = "2026"
`)
		writeF("packages/ext/pg_helper.sheer", `module ext.pg_helper

pub fn formatQuery(sql: String) -> String {
    `+extHelperBody+`
}
`)
		writeF("src/service/db.sheer", `module app.service.db

import ext.pg_helper.{formatQuery}

@sealed
pub effect Db {
    fn query(sql: String) -> String
}

pub struct PgDriver {
    pub id: Int32,
}

impl Db for PgDriver {
    fn query(self, sql: String) -> String {
        return formatQuery(sql)
    }
}
`)
		return dir
	}

	oldDir := makePkg(`return sql`)
	newDir := makePkg(`return "/* audited */ ${sql}"`)

	rep, err := RunDiffPaths(ctx, oldDir, newDir, DiffOptions{Solver: cfg, FailOnP0: true})
	if err != nil {
		t.Fatalf("RunDiffPaths failed: %v (diags=%v)", err, rep.Diagnostics)
	}
	sealedFindings := findFindingsByCode(rep, CodeDiffP0Sealed)
	if len(sealedFindings) == 0 {
		t.Fatalf("Opus Review #2 Patch #4 violation: expected P0 %s when transitive helper in packages/ext changed; got:\n%s",
			CodeDiffP0Sealed, FormatDiffReportText(rep))
	}
}

func TestDiffUnconfirmedWitnessStaysP0(t *testing.T) {
	// Function taking a non-reifiable FnType callback whose requires is strengthened:
	// witness cannot be concretely re-executed in interpreter (FnType -> unconfirmed),
	// yet finding MUST stay P0 and NEVER be suppressed!
	baseSrc := `module app.unconf

pub fn run(cb: fn(Int32) -> Int32, x: Int32) -> Int32
    requires x >= 0
{
    return cb(x)
}
`
	headSrc := `module app.unconf

pub fn run(cb: fn(Int32) -> Int32, x: Int32) -> Int32
    requires x >= 10
{
    return cb(x)
}
`
	rep := diffSingleFiles(t, baseSrc, headSrc)
	weaken := findFindingsByCode(rep, CodeDiffP0ContractWeaken)
	if len(weaken) == 0 {
		t.Fatalf("P0-5 violation: expected P0 %s even when witness is unconfirmed; got:\n%s",
			CodeDiffP0ContractWeaken, FormatDiffReportText(rep))
	}
	if weaken[0].Severity != DiffP0 {
		t.Fatalf("expected DiffP0, got %s", weaken[0].Severity)
	}
	if weaken[0].WitnessStatus != WitnessUnconfirmed {
		t.Fatalf("expected WitnessUnconfirmed for FnType parameter witness, got %s", weaken[0].WitnessStatus)
	}
}

func TestDiffP1NewEffectfulEffectShrinkWiringAndP0Layers(t *testing.T) {
	ctx := context.Background()
	cfg := requireZ3Config(t, 10*time.Second)

	makeDir := func(layersBlock, svcBody string) string {
		dir := t.TempDir()
		manifest := `[package]
name = "p1-test"
version = "0.0.1"
edition = "2026"

` + layersBlock + "\n"
		if err := os.MkdirAll(filepath.Join(dir, "src", "service"), 0o755); err != nil {
			t.Fatalf("mkdir: %v", err)
		}
		if err := os.WriteFile(filepath.Join(dir, "sheer.toml"), []byte(manifest), 0o600); err != nil {
			t.Fatalf("write sheer.toml: %v", err)
		}
		if err := os.WriteFile(filepath.Join(dir, "src", "service", "app.sheer"), []byte(svcBody), 0o600); err != nil {
			t.Fatalf("write app.sheer: %v", err)
		}
		return dir
	}

	baseSvc := `module app.service.main

pub effect Audit {
    fn writeLog(msg: String) -> Int32
}

pub effect Mail {
    fn send(msg: String) -> Int32
}

pub struct AuditImpl {
    pub id: Int32,
}

impl Audit for AuditImpl {
    fn writeLog(self, msg: String) -> Int32 {
        return self.id
    }
}

pub fn process(x: Int32) -> Int32
    effects { Audit, Mail }
{
    let _ = Audit.writeLog("ok")
    let _ = Mail.send("ok")
    return x
}

pub fn runApp() -> Int32
    effects { Mail }
{
    let a = AuditImpl { id: 1 }
    let r = with { Audit: a } {
        process(1)
    }
    return r
}
`
	headSvc := `module app.service.main

pub effect Audit {
    fn writeLog(msg: String) -> Int32
}

pub effect Mail {
    fn send(msg: String) -> Int32
}

pub struct AuditImpl {
    pub id: Int32,
}

impl Audit for AuditImpl {
    fn writeLog(self, msg: String) -> Int32 {
        return self.id
    }
}

pub struct AltAudit {
    pub id: Int32,
}

impl Audit for AltAudit {
    fn writeLog(self, msg: String) -> Int32 {
        return self.id
    }
}

pub fn process(x: Int32) -> Int32
    effects { Audit }
{
    let _ = Audit.writeLog("ok")
    return x
}

pub fn runApp() -> Int32
    effects { Mail }
{
    let a = AltAudit { id: 2 }
    let r = with { Audit: a } {
        process(1)
    }
    return r
}

pub fn newEffectful(msg: String) -> Int32
    effects { Mail }
{
    return Mail.send(msg)
}
`
	baseLayers := `[layers.domain]
paths = ["src/domain/**"]

[layers.workflow]
paths = ["src/workflow/**"]
depends_on = ["domain"]

[layers.service]
paths = ["src/service/**"]
depends_on = ["domain", "workflow"]
allow_std = ["*"]
allow_effects = ["*"]
allow_actors = true
allow_main = true
public_boundary = true`
	headLayers := `[layers.domain]
paths = ["src/domain/**"]

[layers.workflow]
paths = ["src/workflow/**"]
depends_on = ["domain"]

[layers.service]
paths = ["src/service/**", "src/extra/**"]
depends_on = ["domain", "workflow"]
allow_std = ["*"]
allow_effects = ["*"]
allow_actors = true
allow_main = true
public_boundary = true`

	oldDir := makeDir(baseLayers, baseSvc)
	newDir := makeDir(headLayers, headSvc)

	rep, err := RunDiffPaths(ctx, oldDir, newDir, DiffOptions{Solver: cfg})
	if err != nil {
		t.Fatalf("RunDiffPaths failed: %v (diags=%v)", err, rep.Diagnostics)
	}
	if len(findFindingsByCode(rep, CodeDiffP0Layers)) == 0 {
		t.Errorf("expected P0 %s on [layers] edit", CodeDiffP0Layers)
	}
	if len(findFindingsByCode(rep, CodeDiffP1EffectShrink)) == 0 {
		t.Errorf("expected P1 %s on narrowed effect row", CodeDiffP1EffectShrink)
	}
	if len(findFindingsByCode(rep, CodeDiffP1NewEffectfulPb)) == 0 {
		t.Errorf("expected P1 %s on new effectful pub fn", CodeDiffP1NewEffectfulPb)
	}
	if len(findFindingsByCode(rep, CodeDiffP1Wiring)) == 0 {
		t.Errorf("expected P1 %s on production with wiring change", CodeDiffP1Wiring)
	}
}

// -----------------------------------------------------------------------------
// 8. Optional Git Ref Loader (`RunDiffGitBase`) End-to-End Test
// -----------------------------------------------------------------------------

func TestRunDiffGitBase(t *testing.T) {
	gitBin, err := exec.LookPath("git")
	if err != nil {
		t.Skip("git binary not in PATH; skipping git loader test")
	}
	ctx := context.Background()
	cfg := requireZ3Config(t, 10*time.Second)

	repoDir := t.TempDir()
	runGit := func(args ...string) {
		t.Helper()
		cmd := exec.Command(gitBin, append([]string{"-C", repoDir}, args...)...)
		cmd.Env = append(os.Environ(),
			"GIT_AUTHOR_NAME=Sheer Test",
			"GIT_AUTHOR_EMAIL=test@sheer.invalid",
			"GIT_COMMITTER_NAME=Sheer Test",
			"GIT_COMMITTER_EMAIL=test@sheer.invalid",
		)
		if out, runErr := cmd.CombinedOutput(); runErr != nil {
			t.Fatalf("git %v failed: %v\n%s", args, runErr, string(out))
		}
	}

	runGit("init")
	manifest := `[package]
name = "git-diff-test"
version = "0.0.1"
edition = "2026"

[layers.domain]
paths = ["src/domain/**"]

[layers.workflow]
paths = ["src/workflow/**"]
depends_on = ["domain"]

[layers.service]
paths = ["src/service/**"]
depends_on = ["domain", "workflow"]
allow_std = ["*"]
allow_effects = ["*"]
allow_actors = true
allow_main = true
public_boundary = true
`
	if err := os.MkdirAll(filepath.Join(repoDir, "src", "domain"), 0o755); err != nil {
		t.Fatalf("mkdir: %v", err)
	}
	if err := os.WriteFile(filepath.Join(repoDir, "sheer.toml"), []byte(manifest), 0o600); err != nil {
		t.Fatalf("write sheer.toml: %v", err)
	}
	srcV1 := `module app.domain.calc

pub fn positive(x: Int32) -> Int32
    requires x >= 0 && x <= 100
    ensures result >= 0
{
    return x
}
`
	srcV2 := `module app.domain.calc

pub fn positive(x: Int32) -> Int32
    requires x >= 10 && x <= 100
    ensures result >= 0
{
    return x
}
`
	calcPath := filepath.Join(repoDir, "src", "domain", "calc.sheer")
	if err := os.WriteFile(calcPath, []byte(srcV1), 0o600); err != nil {
		t.Fatalf("write v1: %v", err)
	}
	runGit("add", ".")
	runGit("commit", "-m", "v1")

	// Modify working tree without committing and diff against HEAD!
	if err := os.WriteFile(calcPath, []byte(srcV2), 0o600); err != nil {
		t.Fatalf("write v2: %v", err)
	}

	rep, diffErr := RunDiffGitBase(ctx, repoDir, "HEAD", repoDir, DiffOptions{Solver: cfg, FailOnP0: true})
	if diffErr != nil {
		t.Fatalf("RunDiffGitBase failed: %v", diffErr)
	}
	if len(findFindingsByCode(rep, CodeDiffP0ContractWeaken)) == 0 {
		t.Fatalf("expected P0 %s from RunDiffGitBase; got:\n%s", CodeDiffP0ContractWeaken, FormatDiffReportText(rep))
	}
}

// -----------------------------------------------------------------------------
// 9. Reporters: Fail-Closed AssembleVerifyReport & Deterministic LF-Only Output
// -----------------------------------------------------------------------------

func TestAssembleVerifyReportFailClosedRulesAndReporters(t *testing.T) {
	passVC := []VCResult{{ID: "m.f#1:VC-ENSURES", Kind: "VC-ENSURES", Status: StatusVerified}}
	failVC := []VCResult{{ID: "m.f#1:VC-ENSURES", Kind: "VC-ENSURES", Status: StatusUnknown}}
	errDiag := []cst.Diagnostic{{Code: "SHR-VERIFY-UNBOUNDED-QUANTIFIER", Severity: cst.SeverityError, Message: "unbounded"}}

	// 1. All L2 verified + L3 verified -> Passed == true
	r1 := AssembleVerifyReport(SolverZ3, "z3", nil, passVC, []L3ActorResult{{Module: "m", Actor: "A", Status: L3Verified}}, true)
	if !r1.Passed {
		t.Fatalf("expected Passed=true for clean L2+L3")
	}

	// 2. Degraded (non-cancelled) with l3Strict=false & L2 verified -> Passed == true
	r2 := AssembleVerifyReport(SolverZ3, "z3", nil, passVC, []L3ActorResult{{Module: "m", Actor: "A", Status: L3DegradedBoundCap}}, false)
	if !r2.Passed {
		t.Fatalf("expected Passed=true for non-cancelled degraded L3 with l3Strict=false and all L2 verified")
	}

	// 3. Degraded (non-cancelled) with l3Strict=true -> Passed == false
	r3 := AssembleVerifyReport(SolverZ3, "z3", nil, passVC, []L3ActorResult{{Module: "m", Actor: "A", Status: L3DegradedBoundCap}}, true)
	if r3.Passed {
		t.Fatalf("expected Passed=false for degraded L3 with l3Strict=true")
	}

	// 4. L3DegradedCancelled MUST ALWAYS fail even when l3Strict=false (Opus Review #2 Patch #3)!
	r4 := AssembleVerifyReport(SolverZ3, "z3", nil, passVC, []L3ActorResult{{Module: "m", Actor: "A", Status: L3DegradedCancelled}}, false)
	if r4.Passed {
		t.Fatalf("expected Passed=false for L3DegradedCancelled even when l3Strict=false")
	}

	// 5. L3Refuted -> Passed == false
	r5 := AssembleVerifyReport(SolverZ3, "z3", nil, passVC, []L3ActorResult{{Module: "m", Actor: "A", Status: L3Refuted}}, false)
	if r5.Passed {
		t.Fatalf("expected Passed=false for L3Refuted")
	}

	// 6. L2 unknown -> Passed == false (even if L3 verified)
	r6 := AssembleVerifyReport(SolverZ3, "z3", nil, failVC, []L3ActorResult{{Module: "m", Actor: "A", Status: L3Verified}}, false)
	if r6.Passed {
		t.Fatalf("expected Passed=false when L2 has StatusUnknown")
	}

	// 7. VIR error diagnostic -> Passed == false
	r7 := AssembleVerifyReport(SolverZ3, "z3", errDiag, passVC, nil, false)
	if r7.Passed {
		t.Fatalf("expected Passed=false when VIR error diagnostic present")
	}

	// Deterministic LF-only JSON & text rendering checks.
	text1 := FormatVerifyReportText(r5)
	text2 := FormatVerifyReportText(r5)
	if text1 != text2 || strings.Contains(text1, "\r") {
		t.Fatalf("FormatVerifyReportText must be deterministic and LF-only")
	}
	j1, err := RenderVerifyReportJSON(r5)
	if err != nil {
		t.Fatalf("RenderVerifyReportJSON failed: %v", err)
	}
	j2, _ := RenderVerifyReportJSON(r5)
	if !bytes.Equal(j1, j2) || bytes.Contains(j1, []byte("\r")) {
		t.Fatalf("RenderVerifyReportJSON must be deterministic and LF-only")
	}
	var parsed VerifyReport
	if err := json.Unmarshal(j1, &parsed); err != nil {
		t.Fatalf("RenderVerifyReportJSON produced invalid JSON: %v", err)
	}

	diffRep := &DiffReport{
		BaseRef: "old.sheer",
		HeadRef: "new.sheer",
		Solver:  SolverZ3,
		Findings: []DiffFinding{{
			Severity:      DiffP0,
			Code:          CodeDiffP0ContractWeaken,
			Module:        "m",
			Symbol:        "f",
			Message:       "weakened",
			WitnessStatus: WitnessConfirmed,
			Witness:       []WitnessBinding{{Name: "x", SMTSym: "p_x", Display: "5"}},
		}},
		P0Count: 1,
	}
	dt := FormatDiffReportText(diffRep)
	if strings.Contains(dt, "\r") || !strings.Contains(dt, CodeDiffP0ContractWeaken) {
		t.Fatalf("unexpected FormatDiffReportText output:\n%s", dt)
	}
	dj1, err := RenderDiffReportJSON(diffRep)
	if err != nil {
		t.Fatalf("RenderDiffReportJSON failed: %v", err)
	}
	dj2, _ := RenderDiffReportJSON(diffRep)
	if !bytes.Equal(dj1, dj2) || bytes.Contains(dj1, []byte("\r")) {
		t.Fatalf("RenderDiffReportJSON must be deterministic and LF-only")
	}
}

// -----------------------------------------------------------------------------
// 10. Audit #1 Regressions: P1-5 Breaking Triggers, P1-2 Alpha-Norm, P2 Wiring & Nested Map Witness
// -----------------------------------------------------------------------------

func TestDiffAudit1_P15_BreakingTriggersAndAlphaNorm(t *testing.T) {
	t.Run("added pub field on pub struct is P0 signature break", func(t *testing.T) {
		baseSrc := `module app.p15_struct

pub struct User {
    pub id: Int32,
}
`
		headSrc := `module app.p15_struct

pub struct User {
    pub id: Int32,
    pub email: String,
}
`
		rep := diffSingleFiles(t, baseSrc, headSrc)
		breaks := findFindingsByCode(rep, CodeDiffP0SignatureBreak)
		if len(breaks) == 0 {
			t.Fatalf("P1-5 violation: expected P0 %s when adding pub field on pub struct; got:\n%s",
				CodeDiffP0SignatureBreak, FormatDiffReportText(rep))
		}
		if breaks[0].Severity != DiffP0 {
			t.Fatalf("expected DiffP0, got %s", breaks[0].Severity)
		}
	})

	t.Run("changed pub const value is P0 signature break", func(t *testing.T) {
		baseSrc := `module app.p15_const

const BASE: Int32 = 10
pub const MAX_ITEMS: Int32 = 100
pub const DERIVED: Int32 = BASE + 5
pub const LABEL: String = "v1"
`
		headSrc := `module app.p15_const

const BASE: Int32 = 20
pub const MAX_ITEMS: Int32 = 200
pub const DERIVED: Int32 = BASE + 5
pub const LABEL: String = "v2"
`
		rep := diffSingleFiles(t, baseSrc, headSrc)
		breaks := findFindingsByCode(rep, CodeDiffP0SignatureBreak)
		if len(breaks) != 3 {
			t.Fatalf("P1-5 violation: expected 3 P0 %s findings (MAX_ITEMS, DERIVED, LABEL), got %d:\n%s",
				CodeDiffP0SignatureBreak, len(breaks), FormatDiffReportText(rep))
		}
	})

	t.Run("added operation on pub effect is P0 signature break", func(t *testing.T) {
		baseSrc := `module app.p15_eff

pub effect Storage {
    fn get(key: String) -> Option<String>
}
`
		headSrc := `module app.p15_eff

pub effect Storage {
    fn get(key: String) -> Option<String>
    fn delete(key: String) -> Bool
}
`
		rep := diffSingleFiles(t, baseSrc, headSrc)
		breaks := findFindingsByCode(rep, CodeDiffP0SignatureBreak)
		if len(breaks) == 0 {
			t.Fatalf("P1-5 violation: expected P0 %s when adding operation to pub effect; got:\n%s",
				CodeDiffP0SignatureBreak, FormatDiffReportText(rep))
		}
	})

	t.Run("added operation on pub interface is P0 signature break", func(t *testing.T) {
		baseSrc := `module app.p15_iface

pub interface Encoder {
    fn encode(self) -> String
}
`
		headSrc := `module app.p15_iface

pub interface Encoder {
    fn encode(self) -> String
    fn sizeHint(self) -> Int32
}
`
		rep := diffSingleFiles(t, baseSrc, headSrc)
		breaks := findFindingsByCode(rep, CodeDiffP0SignatureBreak)
		if len(breaks) == 0 {
			t.Fatalf("P1-5 violation: expected P0 %s when adding operation to pub interface; got:\n%s",
				CodeDiffP0SignatureBreak, FormatDiffReportText(rep))
		}
	})

	t.Run("alpha-renaming type parameter id<T> -> id<U> emits ZERO findings", func(t *testing.T) {
		baseSrc := `module app.p12_alpha

pub fn id<T>(x: T) -> T {
    return x
}
`
		headSrc := `module app.p12_alpha

pub fn id<U>(x: U) -> U {
    return x
}
`
		rep := diffSingleFiles(t, baseSrc, headSrc)
		if len(rep.Findings) != 0 || rep.P0Count != 0 || rep.P1Count != 0 {
			t.Fatalf("P1-2 violation: expected ZERO findings for id<T> -> id<U>, got:\n%s",
				FormatDiffReportText(rep))
		}
	})
}

func TestDiffAudit1_P2_TestFnInProdFileSkipsWiring(t *testing.T) {
	baseSrc := `module app.p2_wiring

pub effect Audit {
    fn log(msg: String) -> Int32
}

pub struct MockA {
    pub id: Int32,
}

impl Audit for MockA {
    fn log(self, msg: String) -> Int32 {
        return self.id
    }
}

pub fn runAudit(msg: String) -> Int32
    effects { Audit }
{
    return Audit.log(msg)
}

@test
fn testAudit() {
    let m = MockA { id: 1 }
    let r = with { Audit: m } {
        runAudit("hi")
    }
    assert r == 1
}
`
	headSrc := `module app.p2_wiring

pub effect Audit {
    fn log(msg: String) -> Int32
}

pub struct MockA {
    pub id: Int32,
}

impl Audit for MockA {
    fn log(self, msg: String) -> Int32 {
        return self.id
    }
}

pub struct MockB {
    pub id: Int32,
}

impl Audit for MockB {
    fn log(self, msg: String) -> Int32 {
        return self.id
    }
}

pub fn runAudit(msg: String) -> Int32
    effects { Audit }
{
    return Audit.log(msg)
}

@test
fn testAudit() {
    let m = MockB { id: 2 }
    let r = with { Audit: m } {
        runAudit("hi")
    }
    assert r == 2
}
`
	rep := diffSingleFiles(t, baseSrc, headSrc)
	wiring := findFindingsByCode(rep, CodeDiffP1Wiring)
	if len(wiring) != 0 {
		t.Fatalf("P2 wiring regression: `@test` fn inside non-test .sheer file must NOT emit %s; got:\n%s",
			CodeDiffP1Wiring, FormatDiffReportText(rep))
	}
}

func TestDecodeNestedMapValuesAndWitnessDisplay(t *testing.T) {
	prog := makeDecodeTestProgram()

	// 1. Unit decode of Map<String, Map<String, Int32>>
	innerMapType := &sir.NamedType{Name: "Map", Args: []sir.Type{sir.TypeString, sir.TypeInt32}}
	outerMapType := &sir.NamedType{Name: "Map", Args: []sir.Type{sir.TypeString, innerMapType}}
	nestedExpr := mustParseSExpr(t, `(mk_map_2 (seq.unit "outer") (seq.unit (mk_map_1 (seq.unit "inner") (seq.unit 42))))`)
	v, ok := DecodeSMTValue(nestedExpr, outerMapType, prog)
	if !ok {
		t.Fatalf("failed to decode Map<String, Map<String, Int32>>")
	}
	om, ok := v.(*interp.MapVal)
	if !ok || len(om.Entries) != 1 || om.Entries[0].Key != interp.StringVal("outer") {
		t.Fatalf("unexpected outer MapVal: %#v", v)
	}
	im, ok := om.Entries[0].Val.(*interp.MapVal)
	if !ok || len(im.Entries) != 1 || im.Entries[0].Key != interp.StringVal("inner") || im.Entries[0].Val != interp.Int32Val(42) {
		t.Fatalf("unexpected inner MapVal: %#v", om.Entries[0].Val)
	}

	// 2. Unit decode of Map<String, Set<Int32>>, Map<String, List<Int32>>, Map<String, Point>, and seq.update
	setMapType := &sir.NamedType{Name: "Map", Args: []sir.Type{sir.TypeString, &sir.NamedType{Name: "Set", Args: []sir.Type{sir.TypeInt32}}}}
	sv, ok := DecodeSMTValue(mustParseSExpr(t, `(mk_map_3 (seq.unit "s") (seq.unit (mk_set_1 (seq.++ (seq.unit 1) (seq.unit 2)))))`), setMapType, prog)
	if !ok {
		t.Fatalf("failed to decode Map<String, Set<Int32>>")
	}
	if !strings.Contains(sv.String(), "Set{1, 2}") {
		t.Fatalf("unexpected Map<String, Set<Int32>> display: %s", sv.String())
	}

	listMapType := &sir.NamedType{Name: "Map", Args: []sir.Type{sir.TypeString, &sir.NamedType{Name: "List", Args: []sir.Type{sir.TypeInt32}}}}
	lv, ok := DecodeSMTValue(mustParseSExpr(t, `(mk_map_4 (seq.unit "l") (seq.unit (seq.update (seq.++ (seq.unit 1) (seq.unit 2)) 1 (seq.unit 9))))`), listMapType, prog)
	if !ok {
		t.Fatalf("failed to decode Map<String, List<Int32>> with seq.update")
	}
	if !strings.Contains(lv.String(), "[1, 9]") {
		t.Fatalf("unexpected Map<String, List<Int32>> display: %s", lv.String())
	}

	structMapType := &sir.NamedType{Name: "Map", Args: []sir.Type{sir.TypeString, &sir.NamedType{Module: "app", Name: "Point"}}}
	stv, ok := DecodeSMTValue(mustParseSExpr(t, `(mk_map_5 (seq.unit "pt") (seq.unit (mk_struct_8 7 (fp #b0 #b01111111111 #b0000000000000000000000000000000000000000000000000000))))`), structMapType, prog)
	if !ok {
		t.Fatalf("failed to decode Map<String, Point>")
	}
	if !strings.Contains(stv.String(), "Point") {
		t.Fatalf("unexpected Map<String, Point> display: %s", stv.String())
	}

	// 3. End-to-end Z3 L2 counterexample witness on Map<String, Map<String, Int32>>
	// and Map<String, List<Int32>>.
	src := `module app.nested_map_witness

pub fn failNestedMap(m: Map<String, Map<String, Int32>>) -> Unit {
    assert m.len() == 0
}

pub fn failNestedListMap(m: Map<String, List<Int32>>) -> Unit {
    assert m.len() == 0
}
`
	res := runSingleL2(t, src)
	foundNestedMap := false
	foundNestedList := false
	for _, r := range res {
		if r.Kind != string(vir.VCAssert) || r.Status != StatusRefuted {
			continue
		}
		if r.Decl == "failNestedMap" {
			foundNestedMap = true
			if len(r.Witness) == 0 || !strings.Contains(r.Witness[0].Display, "Map{") {
				t.Fatalf("expected decoded nested Map witness display containing `Map{`, got %+v", r.Witness)
			}
		}
		if r.Decl == "failNestedListMap" {
			foundNestedList = true
			if len(r.Witness) == 0 || !strings.Contains(r.Witness[0].Display, "Map{") || !strings.Contains(r.Witness[0].Display, "[") {
				t.Fatalf("expected decoded Map<String, List<Int32>> witness display, got %+v", r.Witness)
			}
		}
	}
	if !foundNestedMap || !foundNestedList {
		t.Fatalf("expected refuted assert VCs for failNestedMap and failNestedListMap, got %+v", res)
	}
}

func TestRunDiffGitBaseStandaloneSingleFile(t *testing.T) {
	gitBin, err := exec.LookPath("git")
	if err != nil {
		t.Skip("git binary not in PATH; skipping git loader test")
	}
	ctx := context.Background()
	cfg := requireZ3Config(t, 10*time.Second)

	repoDir := t.TempDir()
	runGit := func(args ...string) {
		t.Helper()
		cmd := exec.Command(gitBin, append([]string{"-C", repoDir}, args...)...)
		cmd.Env = append(os.Environ(),
			"GIT_AUTHOR_NAME=Sheer Test",
			"GIT_AUTHOR_EMAIL=test@sheer.invalid",
			"GIT_COMMITTER_NAME=Sheer Test",
			"GIT_COMMITTER_EMAIL=test@sheer.invalid",
		)
		if out, runErr := cmd.CombinedOutput(); runErr != nil {
			t.Fatalf("git %v failed: %v\n%s", args, runErr, string(out))
		}
	}

	runGit("init")
	aPath := filepath.Join(repoDir, "a.sheer")
	bPath := filepath.Join(repoDir, "b.sheer")
	aSrc := `module standalone.a

pub fn f(x: Int32) -> Int32
    requires x >= 0
    ensures result >= 0
{
    return x
}
`
	bSrc := `module standalone.b

pub fn g(y: Int32) -> Int32 {
    return y
}
`
	if err := os.WriteFile(aPath, []byte(aSrc), 0o600); err != nil {
		t.Fatalf("write a.sheer: %v", err)
	}
	if err := os.WriteFile(bPath, []byte(bSrc), 0o600); err != nil {
		t.Fatalf("write b.sheer: %v", err)
	}
	runGit("add", ".")
	runGit("commit", "-m", "initial")

	// Unchanged single standalone file MUST produce 0 findings (NOT report b.sheer as deleted!).
	repClean, err := RunDiffGitBase(ctx, repoDir, "HEAD", aPath, DiffOptions{Solver: cfg, FailOnP0: true})
	if err != nil {
		t.Fatalf("RunDiffGitBase(standalone clean) failed: %v", err)
	}
	if len(repClean.Findings) != 0 {
		t.Fatalf("P1-6 regression: expected 0 findings on unchanged standalone file, got:\n%s", FormatDiffReportText(repClean))
	}
}
