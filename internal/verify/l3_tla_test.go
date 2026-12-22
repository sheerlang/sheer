package verify_test

import (
	"context"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/interp"
	"github.com/sheerlang/sheer/internal/pkg"
	"github.com/sheerlang/sheer/internal/sir"
	"github.com/sheerlang/sheer/internal/verify"
	"github.com/sheerlang/sheer/internal/vir"
)

func compileSingleForL3(t *testing.T, src string) (*sir.Program, *vir.Program) {
	t.Helper()
	dir := t.TempDir()
	manifest := "[package]\nname = \"l3test\"\nversion = \"0.0.1\"\n\n[layers.workflow]\npaths = [\"src/**\"]\nallow_std = [\"*\"]\nallow_effects = [\"*\"]\nallow_actors = true\n"
	if err := os.WriteFile(filepath.Join(dir, "sheer.toml"), []byte(manifest), 0o644); err != nil {
		t.Fatalf("write sheer.toml: %v", err)
	}
	srcDir := filepath.Join(dir, "src")
	if err := os.MkdirAll(srcDir, 0o755); err != nil {
		t.Fatalf("mkdir src: %v", err)
	}
	if err := os.WriteFile(filepath.Join(srcDir, "actor.sheer"), []byte(src), 0o644); err != nil {
		t.Fatalf("write actor.sheer: %v", err)
	}
	prog, err := sir.CheckDir(dir, sir.CheckOptions{})
	if err != nil {
		t.Fatalf("sir.CheckDir failed: %v", err)
	}
	if cst.HasErrors(prog.Diagnostics) {
		for _, d := range prog.Diagnostics {
			t.Logf("SIR diag: %s", d.String())
		}
		t.Fatalf("unexpected SIR errors")
	}
	virProg := vir.Lower(prog, vir.LowerOptions{})
	if cst.HasErrors(virProg.Diagnostics) {
		for _, d := range virProg.Diagnostics {
			t.Logf("VIR diag: %s", d.String())
		}
		t.Fatalf("unexpected VIR errors")
	}
	return prog, virProg
}

func loadExamplesForL3(t *testing.T) (*sir.Program, *vir.Program) {
	t.Helper()
	root := filepath.Join("..", "..")
	prog, _, err := pkg.CheckDir(root, pkg.LoadOptions{})
	if err != nil {
		t.Fatalf("pkg.CheckDir(examples) failed: %v", err)
	}
	if cst.HasErrors(prog.Diagnostics) {
		for _, d := range prog.Diagnostics {
			t.Logf("SIR diag: %s", d.String())
		}
		t.Fatalf("unexpected SIR errors on examples")
	}
	virProg := vir.Lower(prog, vir.LowerOptions{})
	if cst.HasErrors(virProg.Diagnostics) {
		for _, d := range virProg.Diagnostics {
			t.Logf("VIR diag: %s", d.String())
		}
		t.Fatalf("unexpected VIR errors on examples")
	}
	return prog, virProg
}

func findActorResult(t *testing.T, results []verify.L3ActorResult, modSuffix, actorName string) verify.L3ActorResult {
	t.Helper()
	for _, r := range results {
		if strings.HasSuffix(r.Module, modSuffix) && r.Actor == actorName {
			return r
		}
	}
	t.Fatalf("actor result (%s, %s) not found in %+v", modSuffix, actorName, results)
	return verify.L3ActorResult{}
}

// 1. Full examples/ L3 run: zero L3Refuted, double-run determinism, reserveAndCharge skipped honestly.
func TestL3_ExamplesStockLedgerDeterminismAndSkippedMethods(t *testing.T) {
	prog, virProg := loadExamplesForL3(t)
	opts := verify.L3Options{
		MaxStates:                500,
		MaxDepth:                 16,
		MaxDomainPerParam:        16,
		MaxCombinationsPerAction: 256,
		StepLimitPerTransition:   100000,
	}

	run1, err := verify.RunL3(context.Background(), prog, virProg, opts)
	if err != nil {
		t.Fatalf("RunL3 run1 failed: %v", err)
	}
	run2, err := verify.RunL3(context.Background(), prog, virProg, opts)
	if err != nil {
		t.Fatalf("RunL3 run2 failed: %v", err)
	}
	if len(run1) < 2 || len(run1) != len(run2) {
		t.Fatalf("expected >= 2 actors and identical result counts, got %d vs %d", len(run1), len(run2))
	}

	for i := range run1 {
		r1, r2 := run1[i], run2[i]
		if r1.Status == verify.L3Refuted {
			t.Fatalf("unexpected L3Refuted on example actor %s.%s: %s\n%s",
				r1.Module, r1.Actor, r1.Detail, verify.FormatL3Trace(r1.Actor, r1.InitCtorArgs, r1.Trace))
		}
		if r1.Module != r2.Module || r1.Actor != r2.Actor || r1.Status != r2.Status ||
			r1.StatesExplored != r2.StatesExplored || r1.MaxDepthSeen != r2.MaxDepthSeen {
			t.Fatalf("non-deterministic L3 result for %s.%s:\nrun1=%+v\nrun2=%+v", r1.Module, r1.Actor, r1, r2)
		}
		if r1.StatesExplored <= 0 {
			t.Fatalf("expected positive StatesExplored for %s.%s, got %d", r1.Module, r1.Actor, r1.StatesExplored)
		}
	}

	ledger11 := findActorResult(t, run1, "actor_stock_ledger", "StockLedger")
	foundSkipped := false
	for _, sm := range ledger11.SkippedMethods {
		if sm.Method == "reserveAndCharge" {
			foundSkipped = true
			if sm.Reason != verify.L3DegradedUnboundedEffectDomain {
				t.Fatalf("expected reserveAndCharge reason %q, got %q",
					verify.L3DegradedUnboundedEffectDomain, sm.Reason)
			}
		}
	}
	if !foundSkipped {
		t.Fatalf("expected reserveAndCharge in SkippedMethods of 11_actor_stock_ledger.StockLedger, got %+v",
			ledger11.SkippedMethods)
	}

	ledger15 := findActorResult(t, run1, "http_order_service", "StockLedger")
	if ledger15.Status == verify.L3Refuted {
		t.Fatalf("unexpected L3Refuted on 15_http_order_service.StockLedger: %s", ledger15.Detail)
	}
}

// 2. Clean closed @exclusive-only actor -> L3Verified with exact state count.
func TestL3_CleanExclusiveActorVerifiedExactCounts(t *testing.T) {
	src := `module l3test.clean

pub type SmallStep(Int32) where value >= 1 && value <= 2

pub enum Mode {
    Up,
    Down,
}

pub actor Counter(limit: Int32)
    requires limit >= 2 && limit <= 3
{
    state count: Int32 = 0

    invariant self.count >= 0 && self.count <= limit

    @exclusive
    pub fn step(self, mode: Mode, delta: SmallStep) -> Int32
        ensures result == self.count
    {
        match mode {
            Mode.Up => {
                if self.count + delta.value() <= limit {
                    self.count += delta.value()
                }
            },
            Mode.Down => {
                if self.count - delta.value() >= 0 {
                    self.count -= delta.value()
                }
            },
        }
        return self.count
    }

    @exclusive
    pub fn resetIf(self, flag: Bool)
    {
        if flag {
            self.count = 0
        }
    }
}
`
	prog, virProg := compileSingleForL3(t, src)
	results, err := verify.RunL3(context.Background(), prog, virProg, verify.DefaultL3Options())
	if err != nil {
		t.Fatalf("RunL3 failed: %v", err)
	}
	if len(results) != 1 {
		t.Fatalf("expected 1 actor result, got %d", len(results))
	}
	r := results[0]
	if r.Status != verify.L3Verified {
		t.Fatalf("expected L3Verified, got %s (%s)", r.Status, r.Detail)
	}
	// cap=2 has states {0,1,2} (3 states); cap=3 has states {0,1,2,3} (4 states) => 7 total states!
	if r.StatesExplored != 7 {
		t.Fatalf("expected exactly 7 states explored, got %d", r.StatesExplored)
	}
	// Shortest path to count=3 from 0 with step in {1,2} is depth 2 (0 -> 2 -> 3 or 0 -> 1 -> 3).
	if r.MaxDepthSeen != 2 {
		t.Fatalf("expected MaxDepthSeen == 2, got %d", r.MaxDepthSeen)
	}
}

// 3. Buggy actor violating invariant on step 2 -> L3Refuted with shortest 2-step Sheer trace & UncommittedState.
func TestL3_BuggyActorInvariantViolationStep2ShortestTrace(t *testing.T) {
	src := `module l3test.buggy

pub actor TwoStepBug(limit: Int32)
    requires limit == 2
{
    state count: Int32 = 0

    invariant self.count >= 0 && self.count <= limit

    @exclusive
    pub fn inc(self, amt: Int32) -> Int32
        requires amt >= 1 && amt <= 2
    {
        self.count += amt
        return self.count
    }
}
`
	prog, virProg := compileSingleForL3(t, src)
	results, err := verify.RunL3(context.Background(), prog, virProg, verify.DefaultL3Options())
	if err != nil {
		t.Fatalf("RunL3 failed: %v", err)
	}
	if len(results) != 1 {
		t.Fatalf("expected 1 actor result, got %d", len(results))
	}
	r := results[0]
	if r.Status != verify.L3Refuted {
		t.Fatalf("expected L3Refuted, got %s (%s)", r.Status, r.Detail)
	}
	// Shortest path: init(count=0) -> step 1: inc(1) [count=1] or inc(2) [count=2] -> step 2: inc(2) [count=3 > 2]!
	if len(r.Trace) != 2 {
		t.Fatalf("expected shortest 2-step trace, got %d steps:\n%s",
			len(r.Trace), verify.FormatL3Trace(r.Actor, r.InitCtorArgs, r.Trace))
	}
	last := r.Trace[1]
	if last.TrapCode != interp.TrapContract {
		t.Fatalf("expected trap code %q, got %q", interp.TrapContract, last.TrapCode)
	}
	if len(last.UncommittedState) == 0 {
		t.Fatalf("expected non-empty UncommittedState on invariant violation, got %+v", last)
	}
	if !strings.Contains(strings.Join(last.UncommittedState, ","), "count: 3") {
		t.Fatalf("expected uncommitted count: 3, got %v", last.UncommittedState)
	}
	rendered := verify.FormatL3Trace(r.Actor, r.InitCtorArgs, r.Trace)
	if !strings.Contains(rendered, "L3 COUNTEREXAMPLE: actor TwoStepBug (2 steps)") ||
		!strings.Contains(rendered, "uncommitted { count: 3 }") ||
		!strings.Contains(rendered, "VIOLATION [SHR-TRAP-CONTRACT]") {
		t.Fatalf("unexpected formatted trace:\n%s", rendered)
	}
}

// 4. P0-6 regression: action `requires` passes, then body calls pure helper whose `requires` fails -> L3Refuted!
func TestL3_P06BodyHelperRequiresTrapIsRefuted(t *testing.T) {
	src := `module l3test.p06_helper

fn mustBePositive(x: Int32) -> Int32
    requires x > 0
{
    return x
}

pub actor HelperTrapActor()
{
    state v: Int32 = 0

    invariant self.v >= 0

    @exclusive
    pub fn callHelper(self, n: Int32) -> Int32
        requires n >= 0 && n <= 1
    {
        let y = mustBePositive(n)
        self.v = y
        return self.v
    }
}
`
	prog, virProg := compileSingleForL3(t, src)
	results, err := verify.RunL3(context.Background(), prog, virProg, verify.DefaultL3Options())
	if err != nil {
		t.Fatalf("RunL3 failed: %v", err)
	}
	r := results[0]
	if r.Status != verify.L3Refuted {
		t.Fatalf("P0-6 regression: expected L3Refuted when body helper requires fails, got %s (%s)", r.Status, r.Detail)
	}
	if len(r.Trace) != 1 || r.Trace[0].TrapCode != interp.TrapContract {
		t.Fatalf("expected 1-step SHR-TRAP-CONTRACT trace, got %+v", r.Trace)
	}
}

// 5. P0-6 regression: action exceeding StepLimitPerTransition -> L3DegradedStepLimit (never Verified, never Refuted).
func TestL3_P06StepLimitDegradesNeverVerifiedOrRefuted(t *testing.T) {
	src := `module l3test.p06_steplimit

pub actor BusyActor()
{
    state total: Int32 = 0

    invariant self.total >= 0

    @exclusive
    pub fn spin(self) -> Int32
    {
        let mut i: Int32 = 0
        while i < 1000
            invariant i >= 0
        {
            i += 1
        }
        self.total = 1
        return self.total
    }
}
`
	prog, virProg := compileSingleForL3(t, src)
	opts := verify.DefaultL3Options()
	opts.StepLimitPerTransition = 25
	results, err := verify.RunL3(context.Background(), prog, virProg, opts)
	if err != nil {
		t.Fatalf("RunL3 failed: %v", err)
	}
	r := results[0]
	if r.Status != verify.L3DegradedStepLimit {
		t.Fatalf("P0-6 regression: expected L3DegradedStepLimit, got %s (%s)", r.Status, r.Detail)
	}
	if len(r.Trace) != 0 {
		t.Fatalf("expected no counterexample trace on step limit degradation, got %+v", r.Trace)
	}
}

// 6. Opus Review #2 cancellation regression: cancelled context -> L3DegradedCancelled, empty trace!
func TestL3_CancelledContextDegradesWithNoCounterexample(t *testing.T) {
	src := `module l3test.cancelled

pub actor SimpleToggle()
{
    state on: Bool = false

    @exclusive
    pub fn toggle(self)
    {
        self.on = !self.on
    }
}
`
	prog, virProg := compileSingleForL3(t, src)
	ctx, cancel := context.WithCancel(context.Background())
	cancel()

	results, err := verify.RunL3(ctx, prog, virProg, verify.DefaultL3Options())
	if err != nil {
		t.Fatalf("RunL3 with cancelled context returned unexpected error: %v", err)
	}
	if len(results) != 1 {
		t.Fatalf("expected 1 actor result, got %d", len(results))
	}
	r := results[0]
	if r.Status != verify.L3DegradedCancelled {
		t.Fatalf("cancellation regression: expected L3DegradedCancelled, got %s (%s)", r.Status, r.Detail)
	}
	if len(r.Trace) != 0 {
		t.Fatalf("cancellation regression: expected empty trace, got %+v", r.Trace)
	}
}

// 7. P1-11 Float64 state keying: +0.0 vs -0.0 are 2 distinct states; distinct NaN bit patterns collapse to 1 state.
func TestL3_P111Float64SignedZeroDistinctAndNaNCollapses(t *testing.T) {
	src := `module l3test.float_key

pub actor FloatState()
{
    state x: Float64 = 0.0

    @exclusive
    pub fn flipZero(self)
    {
        self.x = -self.x
    }

    @exclusive
    pub fn makeNaN(self, neg: Bool)
    {
        if neg {
            self.x = -(0.0 / 0.0)
        } else {
            self.x = 0.0 / 0.0
        }
    }
}
`
	prog, virProg := compileSingleForL3(t, src)
	results, err := verify.RunL3(context.Background(), prog, virProg, verify.DefaultL3Options())
	if err != nil {
		t.Fatalf("RunL3 failed: %v", err)
	}
	r := results[0]
	if r.Status != verify.L3Verified {
		t.Fatalf("expected L3Verified, got %s (%s)", r.Status, r.Detail)
	}
	// States must be exactly 3: +0.0, -0.0, and canonical NaN (pos NaN and neg NaN collapse to 1!).
	if r.StatesExplored != 3 {
		t.Fatalf("P1-11 regression: expected exactly 3 states (+0.0, -0.0, canonical NaN), got %d", r.StatesExplored)
	}
}

// 8. P1-11 unsupported actor shape: generic actor `actor Box<T>` and actor with FnType field -> L3DegradedUnsupportedActorShape.
func TestL3_P111UnsupportedActorShapes(t *testing.T) {
	src := `module l3test.unsupported_shape

pub actor Box<T>(initial: T)
{
    state item: T = initial

    @exclusive
    pub fn set(self, next: T)
    {
        self.item = next
    }
}

pub actor CallbackHolder(cb: fn(Int32) -> Int32)
{
    state handler: fn(Int32) -> Int32 = cb

    @exclusive
    pub fn run(self, x: Int32) -> Int32
        requires x >= 0 && x <= 1
    {
        let f = self.handler
        return f(x)
    }
}
`
	prog, virProg := compileSingleForL3(t, src)
	results, err := verify.RunL3(context.Background(), prog, virProg, verify.DefaultL3Options())
	if err != nil {
		t.Fatalf("RunL3 failed: %v", err)
	}
	if len(results) != 2 {
		t.Fatalf("expected 2 actor results, got %d", len(results))
	}
	boxRes := findActorResult(t, results, "unsupported_shape", "Box")
	if boxRes.Status != verify.L3DegradedUnsupportedActorShape {
		t.Fatalf("expected Box<T> status %q, got %q", verify.L3DegradedUnsupportedActorShape, boxRes.Status)
	}
	cbRes := findActorResult(t, results, "unsupported_shape", "CallbackHolder")
	if cbRes.Status != verify.L3DegradedUnsupportedActorShape {
		t.Fatalf("expected CallbackHolder status %q, got %q", verify.L3DegradedUnsupportedActorShape, cbRes.Status)
	}
}

// 9. Bound cap (MaxStates: 2) -> L3DegradedBoundCap, and unbounded String param -> L3DegradedUnboundedDomain.
func TestL3_BoundCapAndUnboundedDomainDegradation(t *testing.T) {
	src := `module l3test.caps

pub actor FiveStates()
{
    state n: Int32 = 0

    invariant self.n >= 0 && self.n <= 4

    @exclusive
    pub fn bump(self)
    {
        if self.n < 4 {
            self.n += 1
        }
    }
}

pub actor UnboundedStringParam()
{
    state count: Int32 = 0

    @exclusive
    pub fn tag(self, label: String)
    {
        if label == "go" && self.count < 2 {
            self.count += 1
        }
    }
}
`
	prog, virProg := compileSingleForL3(t, src)
	opts := verify.DefaultL3Options()
	opts.MaxStates = 2
	results, err := verify.RunL3(context.Background(), prog, virProg, opts)
	if err != nil {
		t.Fatalf("RunL3 failed: %v", err)
	}

	five := findActorResult(t, results, "caps", "FiveStates")
	if five.Status != verify.L3DegradedBoundCap {
		t.Fatalf("expected FiveStates with MaxStates=2 to degrade to L3DegradedBoundCap, got %s (%s)",
			five.Status, five.Detail)
	}
	if five.StatesExplored != 2 {
		t.Fatalf("expected StatesExplored == 2 under MaxStates=2, got %d", five.StatesExplored)
	}

	unb := findActorResult(t, results, "caps", "UnboundedStringParam")
	if unb.Status != verify.L3DegradedUnboundedDomain {
		t.Fatalf("expected UnboundedStringParam to degrade to L3DegradedUnboundedDomain, got %s (%s)",
			unb.Status, unb.Detail)
	}
}

// 10. TLA+ export: determinism on examples/, LF-only, non-authoritative header, ShrAbs/ShrDiv/ShrMod,
// CHECK_DEADLOCK FALSE, and WF_/SF_ collision-free mangling.
func TestRenderTLA_DeterminismHeadersAndMangling(t *testing.T) {
	_, virProg := loadExamplesForL3(t)

	files1 := verify.RenderTLA(virProg)
	files2 := verify.RenderTLA(virProg)
	if len(files1) < 4 || len(files1) != len(files2) {
		t.Fatalf("expected >= 4 TLA/CFG files and equal counts, got %d vs %d", len(files1), len(files2))
	}

	outDir := t.TempDir()
	emitted, err := verify.EmitTLA(virProg, outDir)
	if err != nil {
		t.Fatalf("EmitTLA failed: %v", err)
	}
	if len(emitted) != len(files1) {
		t.Fatalf("EmitTLA count mismatch: %d vs %d", len(emitted), len(files1))
	}

	for i := range files1 {
		f1, f2 := files1[i], files2[i]
		if f1.FileName != f2.FileName || f1.Content != f2.Content {
			t.Fatalf("non-deterministic TLA export at index %d (%s vs %s)", i, f1.FileName, f2.FileName)
		}
		if strings.Contains(f1.Content, "\r") {
			t.Fatalf("file %s contains CRLF; must be LF-only", f1.FileName)
		}
		diskBytes, err := os.ReadFile(filepath.Join(outDir, f1.FileName))
		if err != nil {
			t.Fatalf("read emitted file %s: %v", f1.FileName, err)
		}
		if string(diskBytes) != f1.Content {
			t.Fatalf("disk content mismatch for %s", f1.FileName)
		}

		if strings.HasSuffix(f1.FileName, ".tla") {
			if !strings.HasPrefix(f1.Content,
				"\\* NON-AUTHORITATIVE TLA+ EXPORT generated by 'sheer verify --emit-tla'.\n"+
					"\\* Authoritative L2/L3 verification is performed by 'sheer verify'.\n") {
				t.Fatalf("missing required non-authoritative header in %s:\n%s", f1.FileName, f1.Content)
			}
			for _, op := range []string{"ShrAbs(x) ==", "ShrDiv(a, b) ==", "ShrAbs(a) \\div ShrAbs(b)", "ShrMod(a, b) =="} {
				if !strings.Contains(f1.Content, op) {
					t.Fatalf("missing required TLA operator %q in %s", op, f1.FileName)
				}
			}
		} else if strings.HasSuffix(f1.FileName, ".cfg") {
			for _, line := range []string{
				"SPECIFICATION Spec",
				"CHECK_DEADLOCK FALSE",
				"INVARIANT TypeOK",
				"INVARIANT ActorInvariant",
				"INVARIANT NoTrap",
			} {
				if !strings.Contains(f1.Content, line) {
					t.Fatalf("missing required .cfg directive %q in %s:\n%s", line, f1.FileName, f1.Content)
				}
			}
		}
	}

	// Verify WF_x / SF_y collision-free mangling.
	mangleSrc := `module l3test.fairness_names

pub actor FairnessCollision(WF_cap: Int32)
    requires WF_cap >= 1 && WF_cap <= 4
{
    state WF_x: Int32 = 0
    state SF_y: Int32 = 0

    invariant self.WF_x >= 0 && self.SF_y >= 0

    @exclusive
    pub fn WF_step(self, SF_arg: Int32)
        requires SF_arg >= 1 && SF_arg <= WF_cap
    {
        self.WF_x = (self.WF_x + SF_arg) / 2
    }

    @exclusive
    pub fn SF_step(self, WF_arg: Int32)
        requires WF_arg >= 1 && WF_arg <= WF_cap
    {
        self.SF_y = (self.SF_y + WF_arg) % 3
    }
}
`
	_, mangleVIR := compileSingleForL3(t, mangleSrc)
	mangleFiles := verify.RenderTLA(mangleVIR)
	if len(mangleFiles) != 2 {
		t.Fatalf("expected 2 files (.tla + .cfg), got %d", len(mangleFiles))
	}
	tla := mangleFiles[0].Content
	for _, want := range []string{
		"c_WF__cap",
		"s_WF__x",
		"s_SF__y",
		"p_SF__arg",
		"p_WF__arg",
		"Act_WF__step",
		"Act_SF__step",
		"ShrDiv(",
		"ShrMod(",
	} {
		if !strings.Contains(tla, want) {
			t.Fatalf("expected safely mangled identifier/operator %q in TLA output:\n%s", want, tla)
		}
	}
	// Ensure no unmangled bare WF_x / SF_y token appears as a TLA+ identifier outside comments.
	for _, line := range strings.Split(tla, "\n") {
		if strings.HasPrefix(strings.TrimSpace(line), "\\*") {
			continue
		}
		for _, bad := range []string{" WF_x", " SF_y", " WF_step", " SF_step", " WF_cap", " SF_arg", " WF_arg"} {
			if strings.Contains(line, bad) {
				t.Fatalf("found unmangled fairness-colliding token %q on line %q", bad, line)
			}
		}
	}
}

func TestL3_RequiresClauseTrapAndCtorInitTrap(t *testing.T) {
	src := `module l3test.traps

fn positiveOnly(x: Int32) -> Int32
    requires x > 0
{
    return x
}

pub actor RequiresTrapActor()
{
    state v: Int32 = 0

    @exclusive
    pub fn badReq(self, x: Int32) -> Int32
        requires x >= 0 && x <= 1
        requires positiveOnly(x) > 0
    {
        return self.v
    }
}

pub actor BadInitActor(start: Int32)
    requires start >= 0 && start <= 1
{
    state v: Int32 = start - 1

    invariant self.v >= 0

    @exclusive
    pub fn noop(self)
    {
    }
}
`
	prog, virProg := compileSingleForL3(t, src)
	results, err := verify.RunL3(context.Background(), prog, virProg, verify.DefaultL3Options())
	if err != nil {
		t.Fatalf("RunL3 failed: %v", err)
	}

	reqTrap := findActorResult(t, results, "traps", "RequiresTrapActor")
	if reqTrap.Status != verify.L3Refuted {
		t.Fatalf("expected RequiresTrapActor to be L3Refuted, got %s (%s)", reqTrap.Status, reqTrap.Detail)
	}
	if len(reqTrap.Trace) != 1 || reqTrap.Trace[0].TrapCode != interp.TrapContract {
		t.Fatalf("expected 1-step SHR-TRAP-CONTRACT trace on requires trap, got %+v", reqTrap.Trace)
	}

	initTrap := findActorResult(t, results, "traps", "BadInitActor")
	if initTrap.Status != verify.L3Refuted {
		t.Fatalf("expected BadInitActor to be L3Refuted, got %s (%s)", initTrap.Status, initTrap.Detail)
	}
	if len(initTrap.Trace) != 1 || initTrap.Trace[0].Step != 0 || initTrap.Trace[0].TrapCode != interp.TrapContract {
		t.Fatalf("expected 0-step SHR-TRAP-CONTRACT trace on init violation, got %+v", initTrap.Trace)
	}
	rendered := verify.FormatL3Trace(initTrap.Actor, initTrap.InitCtorArgs, initTrap.Trace)
	if !strings.Contains(rendered, "L3 COUNTEREXAMPLE: actor BadInitActor (0 steps)") ||
		!strings.Contains(rendered, "VIOLATION [SHR-TRAP-CONTRACT]") {
		t.Fatalf("unexpected 0-step trace rendering:\n%s", rendered)
	}
}

func TestL3_StructOptionResultAndNonExclusiveOrchestration(t *testing.T) {
	src := `module l3test.composite_orch

pub struct ToggleCmd {
    pub enable: Bool,
    pub force: Bool,
}

pub actor CompositeActor()
{
    state active: Bool = false

    @exclusive
    pub fn apply(self, cmd: ToggleCmd, opt: Option<Bool>, res: Result<Bool, Unit>)
    {
        if cmd.force {
            self.active = cmd.enable
        } else {
            match opt {
                Some(b) => {
                    self.active = b
                },
                None => {
                    match res {
                        Ok(v) => {
                            self.active = v
                        },
                        Err(_) => {},
                    }
                },
            }
        }
    }

    pub fn orchestrate(self)
        effects { stateful }
    {
        let cmd = ToggleCmd { enable: true, force: true }
        self.apply(cmd: cmd, opt: None, res: Err(()))
    }
}
`
	prog, virProg := compileSingleForL3(t, src)
	results, err := verify.RunL3(context.Background(), prog, virProg, verify.DefaultL3Options())
	if err != nil {
		t.Fatalf("RunL3 failed: %v", err)
	}
	r := findActorResult(t, results, "composite_orch", "CompositeActor")
	if r.Status != verify.L3DegradedNonExclusiveOrchestration {
		t.Fatalf("expected L3DegradedNonExclusiveOrchestration, got %s (%s)", r.Status, r.Detail)
	}
	if r.StatesExplored != 2 {
		t.Fatalf("expected exactly 2 reachable states (false, true), got %d", r.StatesExplored)
	}
	if len(r.SkippedMethods) != 1 || r.SkippedMethods[0].Method != "orchestrate" ||
		r.SkippedMethods[0].Reason != verify.L3DegradedNonExclusiveOrchestration {
		t.Fatalf("unexpected SkippedMethods: %+v", r.SkippedMethods)
	}
}

func TestL3_BoundCapMaxDepthAndMaxCombinations(t *testing.T) {
	src := `module l3test.more_caps

pub actor LinearFour()
{
    state n: Int32 = 0

    invariant self.n >= 0 && self.n <= 3

    @exclusive
    pub fn next(self)
    {
        if self.n < 3 {
            self.n += 1
        }
    }
}

pub actor TwoBools()
{
    state a: Bool = false
    state b: Bool = false

    @exclusive
    pub fn set(self, x: Bool, y: Bool)
    {
        self.a = x
        self.b = y
    }
}
`
	prog, virProg := compileSingleForL3(t, src)

	depthOpts := verify.DefaultL3Options()
	depthOpts.MaxDepth = 1
	depthRes, err := verify.RunL3(context.Background(), prog, virProg, depthOpts)
	if err != nil {
		t.Fatalf("RunL3(MaxDepth=1) failed: %v", err)
	}
	lin := findActorResult(t, depthRes, "more_caps", "LinearFour")
	if lin.Status != verify.L3DegradedBoundCap {
		t.Fatalf("expected LinearFour with MaxDepth=1 to degrade to L3DegradedBoundCap, got %s", lin.Status)
	}

	comboOpts := verify.DefaultL3Options()
	comboOpts.MaxCombinationsPerAction = 2
	comboRes, err := verify.RunL3(context.Background(), prog, virProg, comboOpts)
	if err != nil {
		t.Fatalf("RunL3(MaxCombinations=2) failed: %v", err)
	}
	tb := findActorResult(t, comboRes, "more_caps", "TwoBools")
	if tb.Status != verify.L3DegradedBoundCap {
		t.Fatalf("expected TwoBools with MaxCombinationsPerAction=2 to degrade to L3DegradedBoundCap, got %s", tb.Status)
	}
}

// 11. P2 regression: TLA+ export MUST NOT fabricate `s_v' = TRUE` for unsupported user calls
// or silently drop `while`/`for` loops; it must mark them UNSUPPORTED_ACTION and exclude them from Next.
func TestRenderTLA_UnsupportedCallAndLoopNotFabricated(t *testing.T) {
	src := `module l3test.tla_unsupported

fn helper(x: Int32) -> Int32
    requires x >= 0 && x <= 10
{
    return x + 1
}

pub actor UnsupportedOps()
{
    state v: Int32 = 0

    invariant self.v >= 0

    @exclusive
    pub fn withCall(self, x: Int32)
        requires x >= 0 && x <= 10
    {
        self.v = helper(x)
    }

    @exclusive
    pub fn withLoop(self, n: Int32)
        requires n >= 0 && n <= 3
    {
        let mut i: Int32 = 0
        while i < n
            invariant i >= 0 && i <= n
            decreases n - i
        {
            i += 1
        }
        self.v = i
    }

    @exclusive
    pub fn reset(self)
    {
        self.v = 0
    }
}
`
	_, virProg := compileSingleForL3(t, src)
	files := verify.RenderTLA(virProg)
	if len(files) != 2 {
		t.Fatalf("expected 2 TLA files, got %d", len(files))
	}
	tla := files[0].Content
	if strings.Contains(tla, "s_v' = TRUE") {
		t.Fatalf("P2 TLA+ regression: fabricated `s_v' = TRUE` for unsupported call:\n%s", tla)
	}
	if !strings.Contains(tla, "UNSUPPORTED_ACTION: `withCall`") {
		t.Fatalf("expected UNSUPPORTED_ACTION comment for withCall:\n%s", tla)
	}
	if !strings.Contains(tla, "UNSUPPORTED_ACTION: `withLoop`") {
		t.Fatalf("expected UNSUPPORTED_ACTION comment for withLoop:\n%s", tla)
	}
	// Neither Act_withCall nor Act_withLoop may appear as a disjunct in Next.
	if strings.Contains(tla, "\\/ Act_withCall") || strings.Contains(tla, "\\/ Act_withLoop") {
		t.Fatalf("unsupported actions must be excluded from Next:\n%s", tla)
	}
	// Supported action Act_reset must still be emitted and included in Next.
	if !strings.Contains(tla, "\\/ Act_reset") {
		t.Fatalf("expected supported action Act_reset in Next:\n%s", tla)
	}
}

// 12. P2 regression: L3 vacuous actor constructor (0 valid initial states after complete finite exploration)
// MUST report L3Refuted, NEVER L3Verified!
func TestL3_VacuousActorCtorIsRefuted(t *testing.T) {
	src := `module l3test.vacuous_ctor

pub actor ContradictoryRange(limit: Int32)
    requires limit >= 5 && limit <= 2
{
    state v: Int32 = 0

    @exclusive
    pub fn noop(self)
    {
    }
}

pub actor UnsatisfiablePredicate(x: Int32)
    requires x >= 0 && x <= 5 && x * x == 3
{
    state v: Int32 = 0

    @exclusive
    pub fn noop(self)
    {
    }
}
`
	prog, virProg := compileSingleForL3(t, src)
	results, err := verify.RunL3(context.Background(), prog, virProg, verify.DefaultL3Options())
	if err != nil {
		t.Fatalf("RunL3 failed: %v", err)
	}

	for _, name := range []string{"ContradictoryRange", "UnsatisfiablePredicate"} {
		r := findActorResult(t, results, "vacuous_ctor", name)
		if r.Status != verify.L3Refuted {
			t.Fatalf("P2 vacuous ctor regression: actor %s expected L3Refuted, got %s (%s)", name, r.Status, r.Detail)
		}
		if !strings.Contains(r.Detail, "unsatisfiable") || !strings.Contains(r.Detail, "0 valid initial states") {
			t.Fatalf("expected clear vacuous ctor detail for %s, got %q", name, r.Detail)
		}
	}
}
