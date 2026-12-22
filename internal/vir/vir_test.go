package vir_test

import (
	"bytes"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/pkg"
	"github.com/sheerlang/sheer/internal/sir"
	"github.com/sheerlang/sheer/internal/vir"
)

func checkZ3(t *testing.T) (string, bool) {
	t.Helper()
	p, err := exec.LookPath("z3")
	if err != nil {
		return "", false
	}
	cmd := exec.Command(p, "--version")
	cmd.Dir = filepath.Join("..", "..")
	if out, err := cmd.CombinedOutput(); err != nil || !strings.Contains(string(out), "Z3") {
		return "", false
	}
	return p, true
}

// runZ3Query executes a single SMT-LIB2 preamble + script through Z3 and returns
// the bare status ("sat", "unsat", "unknown"), failing the test on any `(error ...)` or stderr.
func runZ3Query(t *testing.T, z3Bin string, preamble []string, script string) string {
	t.Helper()
	var input strings.Builder
	input.WriteString("(set-option :print-success false)\n")
	input.WriteString("(set-logic ALL)\n")
	for _, line := range preamble {
		input.WriteString(line)
		input.WriteByte('\n')
	}
	input.WriteString("(push 1)\n")
	input.WriteString(script)
	input.WriteString("(check-sat)\n")
	input.WriteString("(pop 1)\n")

	cmd := exec.Command(z3Bin, "-in", "-smt2", "-t:5000")
	cmd.Dir = filepath.Join("..", "..")
	cmd.Stdin = strings.NewReader(input.String())
	var stdout, stderr bytes.Buffer
	cmd.Stdout = &stdout
	cmd.Stderr = &stderr
	err := cmd.Run()
	outStr := strings.TrimSpace(stdout.String())
	errStr := strings.TrimSpace(stderr.String())
	if err != nil || errStr != "" || strings.Contains(outStr, "(error") {
		t.Fatalf("Z3 error (err=%v, stderr=%q, stdout=%q)\n--- SCRIPT ---\n%s", err, errStr, outStr, input.String())
	}
	lines := strings.Split(outStr, "\n")
	return strings.TrimSpace(lines[len(lines)-1])
}

// runZ3Batch executes all VCs in a single persistent incremental Z3 session for speed.
func runZ3Batch(t *testing.T, z3Bin string, preamble []string, scripts []string) []string {
	t.Helper()
	var input strings.Builder
	input.WriteString("(set-option :print-success false)\n")
	input.WriteString("(set-logic ALL)\n")
	for _, line := range preamble {
		input.WriteString(line)
		input.WriteByte('\n')
	}
	for _, sc := range scripts {
		input.WriteString("(push 1)\n")
		input.WriteString(sc)
		input.WriteString("(check-sat)\n")
		input.WriteString("(pop 1)\n")
	}

	cmd := exec.Command(z3Bin, "-in", "-smt2", "-t:5000")
	cmd.Dir = filepath.Join("..", "..")
	cmd.Stdin = strings.NewReader(input.String())
	var stdout, stderr bytes.Buffer
	cmd.Stdout = &stdout
	cmd.Stderr = &stderr
	err := cmd.Run()
	outStr := strings.TrimSpace(stdout.String())
	errStr := strings.TrimSpace(stderr.String())
	if err != nil || errStr != "" || strings.Contains(outStr, "(error") {
		t.Fatalf("Z3 batch error (err=%v, stderr=%q)\nstdout:\n%s", err, errStr, outStr)
	}
	rawLines := strings.Split(outStr, "\n")
	results := make([]string, 0, len(rawLines))
	for _, ln := range rawLines {
		ln = strings.TrimSpace(ln)
		if ln != "" {
			results = append(results, ln)
		}
	}
	if len(results) != len(scripts) {
		t.Fatalf("expected %d Z3 results, got %d:\n%s", len(scripts), len(results), outStr)
	}
	return results
}

func checkSingle(t *testing.T, src string) *sir.Program {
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

func hasDiagCode(diags []cst.Diagnostic, code string) bool {
	for _, d := range diags {
		if d.Code == code {
			return true
		}
	}
	return false
}

// -----------------------------------------------------------------------------
// 1. Double-Run Byte-for-Byte Determinism & Z3 Verification on ALL 15 Examples
// -----------------------------------------------------------------------------

func TestExamplesDeterminismAndZ3(t *testing.T) {
	root := filepath.Join("..", "..")
	sirProg, _, err := pkg.CheckDir(root, pkg.LoadOptions{})
	if err != nil {
		t.Fatalf("pkg.CheckDir failed: %v", err)
	}
	if cst.HasErrors(sirProg.Diagnostics) {
		t.Fatalf("examples have SIR errors: %v", sirProg.Diagnostics)
	}

	// Default IncludeTests=false must skip *_test.sheer (M6).
	run1 := vir.Lower(sirProg, vir.LowerOptions{})
	run2 := vir.Lower(sirProg, vir.LowerOptions{})

	if len(run1.Diagnostics) != 0 {
		t.Fatalf("unexpected VIR diagnostics on examples: %v", run1.Diagnostics)
	}
	if len(run1.VCs) == 0 {
		t.Fatalf("expected non-empty VCs on examples")
	}
	if len(run1.Actors) < 2 {
		t.Fatalf("expected at least 2 actors (StockLedger in 11 & 15), got %d", len(run1.Actors))
	}

	// Verify *_test.sheer was skipped by default.
	for _, vc := range run1.VCs {
		if strings.Contains(vc.Module, "unit_tests_mocking_test") {
			t.Fatalf("expected *_test.sheer to be skipped when IncludeTests==false, found VC %s", vc.ID)
		}
	}

	// Byte-for-byte determinism check on Preamble, VCs, Actors.
	if strings.Join(run1.Preamble, "\n") != strings.Join(run2.Preamble, "\n") {
		t.Fatalf("non-deterministic Preamble across runs")
	}
	if len(run1.VCs) != len(run2.VCs) {
		t.Fatalf("non-deterministic VC count: %d vs %d", len(run1.VCs), len(run2.VCs))
	}
	for i := range run1.VCs {
		a, b := run1.VCs[i], run2.VCs[i]
		if a.ID != b.ID || a.Script != b.Script || a.CappedRetryScript != b.CappedRetryScript ||
			a.ExactForSat != b.ExactForSat || a.ExactUnderCap != b.ExactUnderCap {
			t.Fatalf("non-deterministic VC at %d: %s vs %s", i, a.ID, b.ID)
		}
	}
	if len(run1.Actors) != len(run2.Actors) {
		t.Fatalf("non-deterministic Actor count: %d vs %d", len(run1.Actors), len(run2.Actors))
	}
	for i := range run1.Actors {
		if run1.Actors[i].Module != run2.Actors[i].Module || run1.Actors[i].Name != run2.Actors[i].Name ||
			len(run1.Actors[i].ExclusiveActions) != len(run2.Actors[i].ExclusiveActions) ||
			len(run1.Actors[i].SkippedMethods) != len(run2.Actors[i].SkippedMethods) {
			t.Fatalf("non-deterministic ActorMachine at %d", i)
		}
	}

	// Also verify IncludeTests=true is deterministic and lowers 13_unit_tests_mocking_test.sheer with zero errors.
	all1 := vir.Lower(sirProg, vir.LowerOptions{IncludeTests: true})
	all2 := vir.Lower(sirProg, vir.LowerOptions{IncludeTests: true})
	if len(all1.Diagnostics) != 0 {
		t.Fatalf("unexpected VIR diagnostics with IncludeTests=true: %v", all1.Diagnostics)
	}
	if strings.Join(all1.Preamble, "\n") != strings.Join(all2.Preamble, "\n") || len(all1.VCs) != len(all2.VCs) {
		t.Fatalf("non-deterministic lowering with IncludeTests=true")
	}

	// Run ALL non-test example VCs through Z3 if available!
	z3Bin, ok := checkZ3(t)
	if !ok {
		t.Log("z3 not available on PATH; skipping Z3 smoke check on examples")
		return
	}
	scripts := make([]string, len(run1.VCs))
	for i, vc := range run1.VCs {
		if vc.Polarity == vir.VCPolaritySat && !vc.ExactForSat && vc.ExactUnderCap && vc.CappedRetryScript != "" {
			scripts[i] = vc.CappedRetryScript
		} else {
			scripts[i] = vc.Script
		}
	}
	results := runZ3Batch(t, z3Bin, run1.Preamble, scripts)
	for i, vc := range run1.VCs {
		got := results[i]
		if vc.Polarity == vir.VCPolarityUnsat && got != "unsat" {
			t.Errorf("VC %s (%s: %s) expected unsat, got %s\nScript:\n%s", vc.ID, vc.File, vc.Message, got, scripts[i])
		}
		if vc.Polarity == vir.VCPolaritySat && got != "sat" {
			t.Errorf("VC %s (%s: %s) expected sat, got %s\nScript:\n%s", vc.ID, vc.File, vc.Message, got, scripts[i])
		}
	}
	t.Logf("Z3 verified all %d VCs across all non-test examples cleanly!", len(run1.VCs))
}

// -----------------------------------------------------------------------------
// 2. M1: FnRef Named Function Precondition
// -----------------------------------------------------------------------------

func TestM1FnRefPrecondition(t *testing.T) {
	src := `module test.m1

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
	prog := checkSingle(t, src)
	vprog := vir.Lower(prog, vir.LowerOptions{})
	if len(vprog.Diagnostics) != 0 {
		t.Fatalf("unexpected diagnostics: %v", vprog.Diagnostics)
	}

	var fnRefVC *vir.VC
	for _, vc := range vprog.VCs {
		if vc.DeclName == "bad" && vc.Kind == vir.VCRequires {
			fnRefVC = vc
			break
		}
	}
	if fnRefVC == nil {
		t.Fatalf("M1 violated: expected VC-REQUIRES for FnRef `half` inside `bad`")
	}

	if z3Bin, ok := checkZ3(t); ok {
		res := runZ3Query(t, z3Bin, vprog.Preamble, fnRefVC.Script)
		if res != "sat" {
			t.Fatalf("M1 violated: expected `half` FnRef VC to be refuted (sat), got %s\nScript:\n%s", res, fnRefVC.Script)
		}
	}
}

// -----------------------------------------------------------------------------
// 3. M2: sameEntries Reflexivity & Float64 Equality (fp.eq)
// -----------------------------------------------------------------------------

func TestM2SameEntriesFloat64(t *testing.T) {
	src := `module test.m2

pub fn badFloatMap(m: Map<String, Float64>) {
    assert m.sameEntries(m)
}

pub fn okIntMap(m: Map<String, Int32>) {
    assert m.sameEntries(m)
}
`
	prog := checkSingle(t, src)
	vprog := vir.Lower(prog, vir.LowerOptions{})
	if len(vprog.Diagnostics) != 0 {
		t.Fatalf("unexpected diagnostics: %v", vprog.Diagnostics)
	}

	var floatVC, intVC *vir.VC
	for _, vc := range vprog.VCs {
		if vc.Kind == vir.VCAssert && vc.DeclName == "badFloatMap" {
			floatVC = vc
		}
		if vc.Kind == vir.VCAssert && vc.DeclName == "okIntMap" {
			intVC = vc
		}
	}
	if floatVC == nil || intVC == nil {
		t.Fatalf("expected assert VCs for badFloatMap and okIntMap")
	}
	if !strings.Contains(floatVC.Script, "fp.eq") {
		t.Fatalf("M2 violated: Float64 Map.sameEntries VC must use fp.eq, got:\n%s", floatVC.Script)
	}

	if z3Bin, ok := checkZ3(t); ok {
		resFloat := runZ3Query(t, z3Bin, vprog.Preamble, floatVC.Script)
		if resFloat != "sat" {
			t.Fatalf("M2 violated: expected `m.sameEntries(m)` on Map<String, Float64> to be REFUTED (sat), got %s\nScript:\n%s", resFloat, floatVC.Script)
		}
		resInt := runZ3Query(t, z3Bin, vprog.Preamble, intVC.Script)
		if resInt != "unsat" {
			t.Fatalf("expected `m.sameEntries(m)` on Map<String, Int32> to be VERIFIED (unsat), got %s", resInt)
		}
	}
}

// -----------------------------------------------------------------------------
// 4. M3: Sound VC-VACUITY Contradictory Probes
// -----------------------------------------------------------------------------

func TestM3VacuityContradictoryProbes(t *testing.T) {
	src := `module test.m3

pub type DiscountPct(Int32) where value >= 0 && value <= 50

pub fn badListVacuity(xs: List<DiscountPct>)
    requires xs.len() >= 3 && (forall x in xs => x.value() > 100)
{
    return
}

pub type Big(Set<Bool>) where value.len() >= 3

pub fn badFmtVacuity(x: Float64)
    requires "${x}" == "abc"
{
    return
}

pub type SmallSet(Set<Bool>) where value.len() >= 1
`
	prog := checkSingle(t, src)
	vprog := vir.Lower(prog, vir.LowerOptions{})
	if len(vprog.Diagnostics) != 0 {
		t.Fatalf("unexpected diagnostics: %v", vprog.Diagnostics)
	}

	findVac := func(decl string) *vir.VC {
		for _, vc := range vprog.VCs {
			if vc.Kind == vir.VCVacuity && vc.DeclName == decl {
				return vc
			}
		}
		t.Fatalf("missing VC-VACUITY for %s", decl)
		return nil
	}

	vcList := findVac("badListVacuity")
	if vcList.ExactForSat {
		t.Fatalf("M3 probe 1 violated: List<DiscountPct> vacuity MUST have ExactForSat==false")
	}
	if !vcList.ExactUnderCap || vcList.CappedRetryScript == "" {
		t.Fatalf("M3 probe 1: expected capped retry script with ExactUnderCap==true")
	}
	if strings.Contains(vcList.CappedRetryScript, "forall") || strings.Contains(vcList.CappedRetryScript, "exists") {
		t.Fatalf("M3 probe 1: CappedRetryScript must have ZERO quantifiers:\n%s", vcList.CappedRetryScript)
	}

	vcBig := findVac("Big")
	if vcBig.ExactForSat {
		t.Fatalf("M3 probe 2 violated: Set<Bool> vacuity MUST have ExactForSat==false")
	}
	if !vcBig.ExactUnderCap || vcBig.CappedRetryScript == "" {
		t.Fatalf("M3 probe 2: expected capped retry script for Set<Bool>")
	}

	vcFmt := findVac("badFmtVacuity")
	if vcFmt.ExactForSat || vcFmt.ExactUnderCap || vcFmt.CappedRetryScript != "" {
		t.Fatalf("M3 probe 3 violated: Float64 interpolation vacuity MUST have ExactForSat==false && ExactUnderCap==false")
	}

	vcSmall := findVac("SmallSet")
	if vcSmall.ExactForSat || !vcSmall.ExactUnderCap {
		t.Fatalf("expected SmallSet vacuity to have ExactForSat==false && ExactUnderCap==true")
	}

	if z3Bin, ok := checkZ3(t); ok {
		if res := runZ3Query(t, z3Bin, vprog.Preamble, vcList.CappedRetryScript); res != "unsat" {
			t.Fatalf("M3 probe 1 capped retry expected unsat, got %s", res)
		}
		if res := runZ3Query(t, z3Bin, vprog.Preamble, vcBig.CappedRetryScript); res != "unsat" {
			t.Fatalf("M3 probe 2 capped retry expected unsat, got %s", res)
		}
		if res := runZ3Query(t, z3Bin, vprog.Preamble, vcSmall.CappedRetryScript); res != "sat" {
			t.Fatalf("SmallSet capped retry expected sat, got %s", res)
		}
	}
}

// -----------------------------------------------------------------------------
// 5. M4: Shared Type Table in Diff + Private-Field Bridge + Const/Helper Unfold
// -----------------------------------------------------------------------------

func TestM4DiffSharedTypeTableAndBridge(t *testing.T) {
	// Part A: `diff X X` on ALL 15 examples must share sorts and prove UNSAT!
	root := filepath.Join("..", "..")
	sirProg, _, err := pkg.CheckDir(root, pkg.LoadOptions{})
	if err != nil {
		t.Fatalf("pkg.CheckDir failed: %v", err)
	}
	dctx := vir.BuildDiffContext(sirProg, sirProg)

	var diffVCs []*vir.VC
	for _, mod := range sirProg.Modules {
		if mod == nil || mod.Package == "std" || mod.IsExternal || mod.IsTestFile {
			continue
		}
		for _, tname := range mod.TypeOrder {
			td := mod.Types[tname]
			if td == nil {
				continue
			}
			switch td.Kind {
			case sir.SymTypeWrapper:
				a, b := dctx.DiffTypeWhereVCs(mod.Path, tname)
				if a != nil {
					if a.Unbridgeable {
						t.Fatalf("self-diff unbridgeable on type %s: %s", tname, a.Reason)
					}
					diffVCs = append(diffVCs, a.VC)
				}
				if b != nil {
					diffVCs = append(diffVCs, b.VC)
				}
			case sir.SymActor:
				a, b := dctx.DiffActorCtorRequiresVCs(mod.Path, tname)
				if a != nil {
					diffVCs = append(diffVCs, a.VC)
				}
				if b != nil {
					diffVCs = append(diffVCs, b.VC)
				}
				if inv := dctx.DiffActorInvariantVC(mod.Path, tname); inv != nil {
					if inv.Unbridgeable {
						t.Fatalf("self-diff unbridgeable on actor %s invariant: %s", tname, inv.Reason)
					}
					diffVCs = append(diffVCs, inv.VC)
				}
			case sir.SymEffect, sir.SymInterface:
				ops := td.Ops
				if td.Kind == sir.SymInterface {
					ops = td.Methods
				}
				for _, op := range ops {
					r1, r2, e1 := dctx.DiffEffectOpVCs(mod.Path, tname, op.Name, op, op)
					diffVCs = append(diffVCs, r1.VC, r2.VC, e1.VC)
				}
			}
			for _, m := range td.Methods {
				if m == nil || m.IsBuiltin {
					continue
				}
				r := dctx.DiffFnRequiresVC(mod.Path, tname+"."+m.Name, m, mod.Path, tname+"."+m.Name, m)
				e := dctx.DiffFnEnsuresVC(mod.Path, tname+"."+m.Name, m, mod.Path, tname+"."+m.Name, m)
				if r.Unbridgeable || e.Unbridgeable {
					t.Fatalf("self-diff unbridgeable on %s.%s", tname, m.Name)
				}
				diffVCs = append(diffVCs, r.VC, e.VC)
			}
		}
		for _, fname := range mod.FnOrder {
			sig := mod.Fns[fname]
			if sig == nil || sig.IsBuiltin {
				continue
			}
			r := dctx.DiffFnRequiresVC(mod.Path, fname, sig, mod.Path, fname, sig)
			e := dctx.DiffFnEnsuresVC(mod.Path, fname, sig, mod.Path, fname, sig)
			if r.Unbridgeable || e.Unbridgeable {
				t.Fatalf("self-diff unbridgeable on %s", fname)
			}
			diffVCs = append(diffVCs, r.VC, e.VC)
		}
	}

	preamble := dctx.Preamble()
	if z3Bin, ok := checkZ3(t); ok {
		scripts := make([]string, len(diffVCs))
		for i, vc := range diffVCs {
			scripts[i] = vc.Script
		}
		results := runZ3Batch(t, z3Bin, preamble, scripts)
		for i, res := range results {
			if res != "unsat" {
				t.Errorf("M4 self-diff VC %s expected unsat, got %s\nScript:\n%s", diffVCs[i].ID, res, diffVCs[i].Script)
			}
		}
	}

	// Part B: Private field change bridging AND unbridgeable collection detection AND private const change!
	baseSrc := `module test.m4diff

const LIMIT: Int32 = 10

pub struct Box {
    pub x: Int32,
    privOld: Int32,
}

pub fn checkBox(b: Box) -> Int32
    requires b.x >= 0
{
    return b.x
}

pub fn checkList(bs: List<Box>) -> Int32
    requires bs.len() >= 0
{
    return bs.len()
}

pub fn checkConst(v: Int32) -> Int32
    requires v <= LIMIT
{
    return v
}
`
	headSrc := `module test.m4diff

const LIMIT: Int32 = 5

pub struct Box {
    pub x: Int32,
    privNew: String,
}

pub fn checkBox(b: Box) -> Int32
    requires b.x >= 0
{
    return b.x
}

pub fn checkList(bs: List<Box>) -> Int32
    requires bs.len() >= 0
{
    return bs.len()
}

pub fn checkConst(v: Int32) -> Int32
    requires v <= LIMIT
{
    return v
}
`
	pBase := checkSingle(t, baseSrc)
	pHead := checkSingle(t, headSrc)
	dc2 := vir.BuildDiffContext(pBase, pHead)

	bMod := pBase.CanonicalModule("test.m4diff")
	hMod := pHead.CanonicalModule("test.m4diff")

	boxRes := dc2.DiffFnRequiresVC("test.m4diff", "checkBox", bMod.Fns["checkBox"], "test.m4diff", "checkBox", hMod.Fns["checkBox"])
	if boxRes.Unbridgeable {
		t.Fatalf("expected private-field struct change on Box to be bridgeable, got unbridgeable: %s", boxRes.Reason)
	}

	listRes := dc2.DiffFnRequiresVC("test.m4diff", "checkList", bMod.Fns["checkList"], "test.m4diff", "checkList", hMod.Fns["checkList"])
	if !listRes.Unbridgeable {
		t.Fatalf("expected changed-shape struct inside List<Box> to be marked Unbridgeable=true")
	}

	constRes := dc2.DiffFnRequiresVC("test.m4diff", "checkConst", bMod.Fns["checkConst"], "test.m4diff", "checkConst", hMod.Fns["checkConst"])
	if constRes.Unbridgeable {
		t.Fatalf("expected checkConst to be bridgeable")
	}

	if z3Bin, ok := checkZ3(t); ok {
		pre2 := dc2.Preamble()
		if res := runZ3Query(t, z3Bin, pre2, boxRes.VC.Script); res != "unsat" {
			t.Fatalf("expected bridged Box diff to prove unsat, got %s", res)
		}
		if res := runZ3Query(t, z3Bin, pre2, constRes.VC.Script); res != "sat" {
			t.Fatalf("expected private const LIMIT 10 -> 5 strengthening to be REFUTED (sat), got %s", res)
		}
	}
}

// -----------------------------------------------------------------------------
// 6. M5: Quantifier Skolemization & Recursive ParamInv
// -----------------------------------------------------------------------------

func TestM5QuantifierSkolemizationAndRecursiveParamInv(t *testing.T) {
	src := `module test.m5

pub type DiscountPct(Int32) where value >= 0 && value <= 50

pub fn checkAllDiscounts(xs: List<DiscountPct>) -> Bool
    ensures forall x in xs => x.value() <= 50
{
    return true
}

pub struct Env {
    pub items: List<String>,
}

pub fn nestedLens(e: Env, xss: List<List<Int32>>) -> Int32 {
    let a = e.items.len()
    if xss.len() > 0 {
        let b = xss[0].len()
        return b
    }
    return a
}

pub actor LogActor() {
    state log: List<String> = []

    @exclusive
    pub fn count(self) -> Int32
        ensures result >= 0
    {
        return self.log.len()
    }
}
`
	prog := checkSingle(t, src)
	vprog := vir.Lower(prog, vir.LowerOptions{})
	if len(vprog.Diagnostics) != 0 {
		t.Fatalf("unexpected diagnostics: %v", vprog.Diagnostics)
	}

	if z3Bin, ok := checkZ3(t); ok {
		for _, vc := range vprog.VCs {
			sc := vc.Script
			if vc.Polarity == vir.VCPolaritySat && !vc.ExactForSat && vc.ExactUnderCap && vc.CappedRetryScript != "" {
				sc = vc.CappedRetryScript
			}
			got := runZ3Query(t, z3Bin, vprog.Preamble, sc)
			if vc.Polarity == vir.VCPolarityUnsat && got != "unsat" {
				t.Errorf("M5 VC %s (%s) expected unsat, got %s\nScript:\n%s", vc.ID, vc.Message, got, sc)
			}
			if vc.Polarity == vir.VCPolaritySat && got != "sat" {
				t.Errorf("M5 VC %s (%s) expected sat, got %s", vc.ID, vc.Message, got)
			}
		}
	}
}

// -----------------------------------------------------------------------------
// 7. P0-1 & P1-7: Contract Recursion, Loop, Abstract Call, Const & Where AoRTE
// -----------------------------------------------------------------------------

func TestP01ContractUnfoldingAndConstWhereAoRTE(t *testing.T) {
	// Recursion in contract helper.
	recSrc := `module test.p01rec

fn recHelper(n: Int32) -> Int32 {
    if n <= 0 {
        return 0
    }
    return recHelper(n - 1)
}

pub fn f(x: Int32) -> Int32
    requires recHelper(x) >= 0
{
    return x
}
`
	vRec := vir.Lower(checkSingle(t, recSrc), vir.LowerOptions{})
	if !hasDiagCode(vRec.Diagnostics, "SHR-VERIFY-CONTRACT-RECURSION") {
		t.Fatalf("expected SHR-VERIFY-CONTRACT-RECURSION, got %v", vRec.Diagnostics)
	}

	// Loop in contract helper.
	loopSrc := `module test.p01loop

fn loopHelper(n: Int32) -> Int32 {
    let mut i = 0
    while i < n {
        i += 1
    }
    return i
}

pub fn f(x: Int32) -> Int32
    requires loopHelper(x) >= 0
{
    return x
}
`
	vLoop := vir.Lower(checkSingle(t, loopSrc), vir.LowerOptions{})
	if !hasDiagCode(vLoop.Diagnostics, "SHR-VERIFY-CONTRACT-LOOP") {
		t.Fatalf("expected SHR-VERIFY-CONTRACT-LOOP, got %v", vLoop.Diagnostics)
	}

	// Abstract interface call inside contract.
	absSrc := `module test.p01abs

pub interface Scorer<T> {
    fn score(self) -> Int32
}

pub fn f<T: Scorer<T>>(x: T) -> Int32
    requires x.score() >= 0
{
    return x.score()
}
`
	vAbs := vir.Lower(checkSingle(t, absSrc), vir.LowerOptions{})
	if !hasDiagCode(vAbs.Diagnostics, "SHR-VERIFY-CONTRACT-ABSTRACT-CALL") {
		t.Fatalf("expected SHR-VERIFY-CONTRACT-ABSTRACT-CALL, got %v", vAbs.Diagnostics)
	}

	// Top-level const AoRTE & `where` AoRTE (P1-7).
	aorteSrc := `module test.p17

pub const BAD: Int32 = 1 / 0

pub type BadDiv(Int32) where 100 / value > 3
pub type SafeDiv(Int32) where value != 0 && 100 / value > 3
`
	vAorte := vir.Lower(checkSingle(t, aorteSrc), vir.LowerOptions{})
	if len(vAorte.Diagnostics) != 0 {
		t.Fatalf("unexpected diagnostics: %v", vAorte.Diagnostics)
	}

	if z3Bin, ok := checkZ3(t); ok {
		var sawConstDivZero, sawBadDivZero, sawSafeDivZero bool
		for _, vc := range vAorte.VCs {
			if vc.Kind == vir.VCAORTEDivZero {
				res := runZ3Query(t, z3Bin, vAorte.Preamble, vc.Script)
				switch vc.DeclName {
				case "const.BAD":
					sawConstDivZero = true
					if res != "sat" {
						t.Errorf("expected const BAD div-by-zero to be REFUTED (sat), got %s", res)
					}
				case "BadDiv":
					sawBadDivZero = true
					if res != "sat" {
						t.Errorf("expected BadDiv where div-by-zero to be REFUTED (sat), got %s", res)
					}
				case "SafeDiv":
					sawSafeDivZero = true
					if res != "unsat" {
						t.Errorf("expected SafeDiv where div-by-zero to be VERIFIED (unsat), got %s", res)
					}
				}
			}
		}
		if !sawConstDivZero || !sawBadDivZero || !sawSafeDivZero {
			t.Fatalf("missing expected div-by-zero VCs: const=%v bad=%v safe=%v", sawConstDivZero, sawBadDivZero, sawSafeDivZero)
		}
	}
}

// -----------------------------------------------------------------------------
// 8. P0-3: Nested-Recursive Datatype (`struct Tree { v: Int32, kids: List<Tree> }`)
// -----------------------------------------------------------------------------

func TestP03NestedRecursiveTreeBottom(t *testing.T) {
	src := `module test.p03

pub struct Tree {
    pub v: Int32,
    pub kids: List<Tree>,
}

pub fn rootVal(t: Tree) -> Int32
    requires t.v >= 0
    ensures result >= 0
{
    return t.v
}
`
	vprog := vir.Lower(checkSingle(t, src), vir.LowerOptions{})
	if len(vprog.Diagnostics) != 0 {
		t.Fatalf("unexpected diagnostics: %v", vprog.Diagnostics)
	}
	preambleText := strings.Join(vprog.Preamble, "\n")
	if !strings.Contains(preambleText, "mk_bottom_") {
		t.Fatalf("P0-3 violated: expected mk_bottom_<TypeID> in Preamble for Tree:\n%s", preambleText)
	}

	if z3Bin, ok := checkZ3(t); ok {
		for _, vc := range vprog.VCs {
			sc := vc.Script
			if vc.Polarity == vir.VCPolaritySat && !vc.ExactForSat && vc.ExactUnderCap && vc.CappedRetryScript != "" {
				sc = vc.CappedRetryScript
			}
			got := runZ3Query(t, z3Bin, vprog.Preamble, sc)
			if vc.Polarity == vir.VCPolarityUnsat && got != "unsat" {
				t.Errorf("Tree VC %s expected unsat, got %s\nScript:\n%s", vc.ID, got, sc)
			}
			if vc.Polarity == vir.VCPolaritySat && got != "sat" {
				t.Errorf("Tree VC %s expected sat, got %s", vc.ID, got)
			}
		}
	}
}

// -----------------------------------------------------------------------------
// 9. P1-4: Reject Domainless Quantifiers
// -----------------------------------------------------------------------------

func TestP14UnboundedQuantifierRejected(t *testing.T) {
	src := `module test.p14

pub fn f() -> Bool
    requires forall y: Int32 => y == y
{
    return true
}
`
	vprog := vir.Lower(checkSingle(t, src), vir.LowerOptions{})
	if !hasDiagCode(vprog.Diagnostics, "SHR-VERIFY-UNBOUNDED-QUANTIFIER") {
		t.Fatalf("expected SHR-VERIFY-UNBOUNDED-QUANTIFIER, got %v", vprog.Diagnostics)
	}
}

// -----------------------------------------------------------------------------
// 10. Z3 Map.insert Frame Completeness & Set.remove Uniqueness
// -----------------------------------------------------------------------------

func TestZ3MapInsertFrameAndSetRemove(t *testing.T) {
	src := `module test.mapset

pub fn mapFrame(mut m: Map<String, Int32>, k1: String, k2: String) {
    let before = m.get(k2)
    m.insert(key: k1, value: 42)
    assert m.get(k1) == Some(42)
    if k1 != k2 {
        assert m.get(k2) == before
    }
}

pub fn setRemoveUnique(mut s: Set<String>, k: String) {
    let _ = s.remove(k)
    assert !s.contains(k)
}
`
	vprog := vir.Lower(checkSingle(t, src), vir.LowerOptions{})
	if len(vprog.Diagnostics) != 0 {
		t.Fatalf("unexpected diagnostics: %v", vprog.Diagnostics)
	}

	if z3Bin, ok := checkZ3(t); ok {
		assertCount := 0
		for _, vc := range vprog.VCs {
			if vc.Kind != vir.VCAssert {
				continue
			}
			assertCount++
			got := runZ3Query(t, z3Bin, vprog.Preamble, vc.Script)
			if got != "unsat" {
				t.Errorf("VC %s (%s) expected unsat, got %s\nScript:\n%s", vc.ID, vc.DeclName, got, vc.Script)
			}
		}
		if assertCount != 3 {
			t.Fatalf("expected 3 assert VCs, got %d", assertCount)
		}
	}
}

// -----------------------------------------------------------------------------
// 11. P1-8: List.push Has No Overflow VC, While .len() After push Catches Overflow
// -----------------------------------------------------------------------------

func TestP18PushThenLenOverflow(t *testing.T) {
	src := `module test.p18

pub fn pushAndLen(mut xs: List<Int32>) -> Int32 {
    xs.push(1)
    return xs.len()
}
`
	vprog := vir.Lower(checkSingle(t, src), vir.LowerOptions{})
	var lenVC *vir.VC
	for _, vc := range vprog.VCs {
		if vc.Kind == vir.VCAORTEOverflow {
			lenVC = vc
		}
	}
	if lenVC == nil {
		t.Fatalf("P1-8 violated: expected VC-AORTE-OVERFLOW on xs.len()")
	}
	if z3Bin, ok := checkZ3(t); ok {
		got := runZ3Query(t, z3Bin, vprog.Preamble, lenVC.Script)
		if got != "sat" {
			t.Fatalf("P1-8 violated: expected xs.len() after push on unbounded List to be REFUTED (sat), got %s\nScript:\n%s", got, lenVC.Script)
		}
	}
}

// -----------------------------------------------------------------------------
// 12. P1-5: VC-LSP Positional Parameter Alpha-Renaming
// -----------------------------------------------------------------------------

func TestP15LSPPositionalAlphaRenaming(t *testing.T) {
	src := `module test.p15

pub interface Adder {
    fn addOne(self, input: Int32) -> Int32
        requires input >= 0 && input <= 100
        ensures result == input + 1
}

pub struct MyAdder {}

impl Adder for MyAdder {
    fn addOne(self, renamed: Int32) -> Int32
        requires renamed >= 0 && renamed <= 100
    {
        return renamed + 1
    }
}
`
	vprog := vir.Lower(checkSingle(t, src), vir.LowerOptions{})
	if len(vprog.Diagnostics) != 0 {
		t.Fatalf("unexpected diagnostics: %v", vprog.Diagnostics)
	}
	var sawLSPReq, sawLSPEns bool
	for _, vc := range vprog.VCs {
		if vc.Kind == vir.VCLSPRequires {
			sawLSPReq = true
		}
		if vc.Kind == vir.VCLSPEnsures {
			sawLSPEns = true
		}
	}
	if !sawLSPReq || !sawLSPEns {
		t.Fatalf("expected both VC-LSP-REQUIRES and VC-LSP-ENSURES, got req=%v ens=%v", sawLSPReq, sawLSPEns)
	}
	if z3Bin, ok := checkZ3(t); ok {
		for _, vc := range vprog.VCs {
			sc := vc.Script
			if vc.Polarity == vir.VCPolaritySat && !vc.ExactForSat && vc.ExactUnderCap && vc.CappedRetryScript != "" {
				sc = vc.CappedRetryScript
			}
			got := runZ3Query(t, z3Bin, vprog.Preamble, sc)
			if vc.Polarity == vir.VCPolarityUnsat && got != "unsat" {
				t.Errorf("P1-5 VC %s expected unsat, got %s\nScript:\n%s", vc.ID, got, sc)
			}
			if vc.Polarity == vir.VCPolaritySat && got != "sat" {
				t.Errorf("P1-5 VC %s expected sat, got %s", vc.ID, got)
			}
		}
	}
}
