package vir_test

import (
	"testing"

	"github.com/sheerlang/sheer/internal/vir"
)

// -----------------------------------------------------------------------------
// Audit #1 P0-1: `mut self` stale reads synchronized with `selfVal`
// -----------------------------------------------------------------------------

func TestAudit1P01MutSelfReadsAndOld(t *testing.T) {
	src := `module test.audit1.p01

pub struct C {
    pub n: Int32,
}

pub fn incBad(mut self: C)
    requires self.n == 0
    ensures self.n == 0
{
    self.n += 1
}

pub fn incGood(mut self: C)
    requires self.n == 0
    ensures self.n == old(self.n) + 1
{
    self.n += 1
}

pub fn incBranchBad(mut self: C, b: Bool)
    requires self.n == 0
    ensures self.n == 0
{
    if b {
        self.n += 1
    }
}
`
	vprog := vir.Lower(checkSingle(t, src), vir.LowerOptions{})
	if len(vprog.Diagnostics) != 0 {
		t.Fatalf("unexpected diagnostics: %v", vprog.Diagnostics)
	}
	z3Bin, ok := checkZ3(t)
	if !ok {
		t.Skip("z3 not available")
	}

	var sawBad, sawGood, sawBranchBad bool
	for _, vc := range vprog.VCs {
		if vc.Kind != vir.VCEnsures {
			continue
		}
		got := runZ3Query(t, z3Bin, vprog.Preamble, vc.Script)
		switch vc.DeclName {
		case "C.incBad":
			sawBad = true
			if got != "sat" {
				t.Errorf("P0-1 violated: C.incBad ensures self.n == 0 must be REFUTED (sat), got %s\nScript:\n%s", got, vc.Script)
			}
		case "C.incGood":
			sawGood = true
			if got != "unsat" {
				t.Errorf("P0-1 violated: C.incGood ensures self.n == old(self.n) + 1 must be VERIFIED (unsat), got %s\nScript:\n%s", got, vc.Script)
			}
		case "C.incBranchBad":
			sawBranchBad = true
			if got != "sat" {
				t.Errorf("P0-1 violated: C.incBranchBad ensures self.n == 0 must be REFUTED (sat), got %s\nScript:\n%s", got, vc.Script)
			}
		}
	}
	if !sawBad || !sawGood || !sawBranchBad {
		t.Fatalf("missing ensures VCs: bad=%v good=%v branchBad=%v", sawBad, sawGood, sawBranchBad)
	}
}

// -----------------------------------------------------------------------------
// Audit #1 P0-2: Complete loop havoc set (cond, user mut self, struct/list lit, mut self value method)
// -----------------------------------------------------------------------------

func TestAudit1P02IncompleteLoopHavoc(t *testing.T) {
	src := `module test.audit1.p02

pub struct C {
    pub n: Int32,
}

pub fn inc(mut self: C) {
    if self.n < 1000 {
        self.n += 1
    }
}

pub struct Box {
    pub removed: Bool,
}

pub actor BadActor() {
    state c: C = C { n: 0 }
    invariant self.c.n == 0

    @exclusive
    pub fn loopMutSelfMethod(self, flag: Bool) {
        let mut i = 0
        while flag && i < 1 {
            self.c.inc()
            i += 1
        }
    }
}

pub fn loopCondMut() -> Int32
    ensures result == 0
{
    let mut s: Set<Int32> = Set.new()
    s.insert(1)
    let mut n = 0
    while s.remove(1) {
        n = 1
    }
    return n
}

pub fn loopStructLitMut(flag: Bool) -> Bool
    ensures result
{
    let mut s: Set<Int32> = Set.new()
    s.insert(1)
    let mut i = 0
    while flag && i < 1 {
        let _ = Box { removed: s.remove(1) }
        i += 1
    }
    return s.contains(1)
}

pub fn loopListLitMut(flag: Bool) -> Bool
    ensures result
{
    let mut s: Set<Int32> = Set.new()
    s.insert(1)
    let mut i = 0
    while flag && i < 1 {
        let _ = [s.remove(1)]
        i += 1
    }
    return s.contains(1)
}

pub fn valueMethodLoopMutSelf(mut self: C, flag: Bool)
    requires self.n == 0
    ensures self.n == 0
{
    let mut i = 0
    while flag && i < 1 {
        self.n = 1
        i += 1
    }
}
`
	vprog := vir.Lower(checkSingle(t, src), vir.LowerOptions{})
	if len(vprog.Diagnostics) != 0 {
		t.Fatalf("unexpected diagnostics: %v", vprog.Diagnostics)
	}
	z3Bin, ok := checkZ3(t)
	if !ok {
		t.Skip("z3 not available")
	}

	wanted := []string{
		"BadActor.loopMutSelfMethod",
		"loopCondMut",
		"loopStructLitMut",
		"loopListLitMut",
		"C.valueMethodLoopMutSelf",
	}
	seen := make(map[string]bool, len(wanted))
	for _, vc := range vprog.VCs {
		if vc.Kind != vir.VCEnsures && vc.Kind != vir.VCActorInv {
			continue
		}
		isWanted := false
		for _, w := range wanted {
			if vc.DeclName == w {
				isWanted = true
				break
			}
		}
		if !isWanted {
			continue
		}
		got := runZ3Query(t, z3Bin, vprog.Preamble, vc.Script)
		if got != "sat" {
			t.Errorf("P0-2 violated: %s (%s) MUST be REFUTED (sat), got %s\nScript:\n%s", vc.DeclName, vc.Kind, got, vc.Script)
		}
		seen[vc.DeclName] = true
	}
	for _, name := range wanted {
		if !seen[name] {
			t.Errorf("P0-2: missing expected VC for %s", name)
		}
	}
}

// -----------------------------------------------------------------------------
// Audit #1 P0-3: Mutations on RHS of &&, ||, implies merged conditionally
// -----------------------------------------------------------------------------

func TestAudit1P03ShortCircuitMutations(t *testing.T) {
	src := `module test.audit1.p03

pub struct C {
    pub n: Int32,
}

pub fn upd(mut self: C) -> Bool {
    self.n = 1
    return true
}

pub fn andMut(flag: Bool, mut s: Set<Int32>) -> Bool
    requires s.contains(1)
    ensures s.contains(1)
{
    let r = flag && s.remove(1)
    return r
}

pub fn orMut(flag: Bool, mut s: Set<Int32>) -> Bool
    requires s.contains(1)
    ensures s.contains(1)
{
    let r = flag || s.remove(1)
    return r
}

pub actor ShortActor() {
    state c: C = C { n: 0 }
    invariant self.c.n == 0

    @exclusive
    pub fn badAndActor(self, b: Bool) -> Bool {
        return b && self.c.upd()
    }
}
`
	vprog := vir.Lower(checkSingle(t, src), vir.LowerOptions{})
	if len(vprog.Diagnostics) != 0 {
		t.Fatalf("unexpected diagnostics: %v", vprog.Diagnostics)
	}
	z3Bin, ok := checkZ3(t)
	if !ok {
		t.Skip("z3 not available")
	}

	wanted := []string{
		"andMut",
		"orMut",
		"ShortActor.badAndActor",
	}
	seen := make(map[string]bool, len(wanted))
	for _, vc := range vprog.VCs {
		if vc.Kind != vir.VCEnsures && vc.Kind != vir.VCActorInv {
			continue
		}
		isWanted := false
		for _, w := range wanted {
			if vc.DeclName == w {
				isWanted = true
				break
			}
		}
		if !isWanted {
			continue
		}
		got := runZ3Query(t, z3Bin, vprog.Preamble, vc.Script)
		if got != "sat" {
			t.Errorf("P0-3 violated: %s (%s) MUST be REFUTED (sat), got %s\nScript:\n%s", vc.DeclName, vc.Kind, got, vc.Script)
		}
		seen[vc.DeclName] = true
	}
	for _, name := range wanted {
		if !seen[name] {
			t.Errorf("P0-3: missing expected VC for %s", name)
		}
	}
}

// -----------------------------------------------------------------------------
// Audit #1 P0-4: Duplicate Set/Map insert must NOT make path contradictory
// -----------------------------------------------------------------------------

func TestAudit1P04DuplicateSetMapInsert(t *testing.T) {
	src := `module test.audit1.p04

pub fn dupSetAssertFalse() {
    let mut s: Set<Int32> = Set.new()
    s.insert(1)
    s.insert(1)
    assert false
}

pub fn dupMapAssertFalse() {
    let mut m: Map<Int32, Int32> = Map.new()
    m.insert(key: 1, value: 10)
    m.insert(key: 1, value: 20)
    assert false
}

pub fn dupSetValid() {
    let mut s: Set<Int32> = Set.new()
    s.insert(1)
    s.insert(1)
    assert s.len() == 1
}

pub fn dupMapValid() {
    let mut m: Map<Int32, Int32> = Map.new()
    m.insert(key: 1, value: 10)
    m.insert(key: 1, value: 20)
    assert m.len() == 1 && m.get(1) == Some(20)
}
`
	vprog := vir.Lower(checkSingle(t, src), vir.LowerOptions{})
	if len(vprog.Diagnostics) != 0 {
		t.Fatalf("unexpected diagnostics: %v", vprog.Diagnostics)
	}
	z3Bin, ok := checkZ3(t)
	if !ok {
		t.Skip("z3 not available")
	}

	expected := []struct {
		name string
		want string
	}{
		{"dupSetAssertFalse", "sat"},
		{"dupMapAssertFalse", "sat"},
		{"dupSetValid", "unsat"},
		{"dupMapValid", "unsat"},
	}
	seen := map[string]bool{}
	for _, vc := range vprog.VCs {
		if vc.Kind != vir.VCAssert {
			continue
		}
		want := ""
		for _, ex := range expected {
			if vc.DeclName == ex.name {
				want = ex.want
				break
			}
		}
		if want == "" {
			continue
		}
		seen[vc.DeclName] = true
		got := runZ3Query(t, z3Bin, vprog.Preamble, vc.Script)
		if got != want {
			t.Errorf("P0-4 violated: %s expected %s, got %s\nScript:\n%s", vc.DeclName, want, got, vc.Script)
		}
	}
	for _, ex := range expected {
		if !seen[ex.name] {
			t.Errorf("P0-4: missing VCAssert for %s", ex.name)
		}
	}
}

// -----------------------------------------------------------------------------
// Audit #1 P0-5: for-in loop invariants mentioning loop variable MUST be checked
// -----------------------------------------------------------------------------

func TestAudit1P05ForInLoopVarInvariant(t *testing.T) {
	src := `module test.audit1.p05

pub type DiscountPct(Int32) where value >= 0 && value <= 50

pub fn badForInvGt(xs: List<Int32>) {
    for x in xs
        invariant x > 1000
    {
        assert x > 1000
    }
}

pub fn badForInvDiv(xs: List<Int32>) {
    for x in xs
        invariant x != 0
    {
        let _ = 10 / x
    }
}

pub fn goodForInvRefined(pcts: List<DiscountPct>) {
    for x in pcts
        invariant x.value() <= 50
    {
        assert x.value() <= 50
    }
}
`
	vprog := vir.Lower(checkSingle(t, src), vir.LowerOptions{})
	if len(vprog.Diagnostics) != 0 {
		t.Fatalf("unexpected diagnostics: %v", vprog.Diagnostics)
	}
	z3Bin, ok := checkZ3(t)
	if !ok {
		t.Skip("z3 not available")
	}

	var badGtInit, badGtStep, badDivInit, badDivStep, goodInit, goodStep, goodAssert bool
	for _, vc := range vprog.VCs {
		if vc.Polarity != vir.VCPolarityUnsat {
			continue
		}
		got := runZ3Query(t, z3Bin, vprog.Preamble, vc.Script)
		switch vc.DeclName {
		case "badForInvGt":
			if vc.Kind == vir.VCLoopInvInit {
				badGtInit = true
				if got != "sat" {
					t.Errorf("P0-5 violated: badForInvGt VCLoopInvInit must be REFUTED (sat), got %s", got)
				}
			}
			if vc.Kind == vir.VCLoopInvStep {
				badGtStep = true
				if got != "sat" {
					t.Errorf("P0-5 violated: badForInvGt VCLoopInvStep must be REFUTED (sat), got %s", got)
				}
			}
		case "badForInvDiv":
			if vc.Kind == vir.VCLoopInvInit {
				badDivInit = true
				if got != "sat" {
					t.Errorf("P0-5 violated: badForInvDiv VCLoopInvInit must be REFUTED (sat), got %s", got)
				}
			}
			if vc.Kind == vir.VCLoopInvStep {
				badDivStep = true
				if got != "sat" {
					t.Errorf("P0-5 violated: badForInvDiv VCLoopInvStep must be REFUTED (sat), got %s", got)
				}
			}
		case "goodForInvRefined":
			if vc.Kind == vir.VCLoopInvInit {
				goodInit = true
			}
			if vc.Kind == vir.VCLoopInvStep {
				goodStep = true
			}
			if vc.Kind == vir.VCAssert {
				goodAssert = true
			}
			if got != "unsat" {
				t.Errorf("P0-5 violated: goodForInvRefined %s must be VERIFIED (unsat), got %s\nScript:\n%s", vc.Kind, got, vc.Script)
			}
		}
	}
	if !badGtInit || !badGtStep || !badDivInit || !badDivStep || !goodInit || !goodStep || !goodAssert {
		t.Fatalf("missing expected P0-5 VCs: gt=(%v,%v) div=(%v,%v) good=(%v,%v,%v)",
			badGtInit, badGtStep, badDivInit, badDivStep, goodInit, goodStep, goodAssert)
	}
}

// -----------------------------------------------------------------------------
// Audit #1 P0-6 & P1-1: `let` definitions in pure contract helpers preserved
// -----------------------------------------------------------------------------

func TestAudit1P06AndP11PureHelperLetBindings(t *testing.T) {
	src := `module test.audit1.p06

fn h(x: Int32) -> Bool {
    let y = x
    return y != x
}

pub type BadWhere(Int32) where h(value)

pub fn badReq(x: Int32) -> Int32
    requires h(x)
{
    return x
}

fn dbl(x: Int32) -> Int32 {
    let y = x + x
    return y
}

pub fn doubled(x: Int32) -> Int32
    requires x >= -1000 && x <= 1000
    ensures result == dbl(x)
{
    return x + x
}
`
	prog := checkSingle(t, src)
	vprog := vir.Lower(prog, vir.LowerOptions{})
	if len(vprog.Diagnostics) != 0 {
		t.Fatalf("unexpected diagnostics: %v", vprog.Diagnostics)
	}
	z3Bin, ok := checkZ3(t)
	if !ok {
		t.Skip("z3 not available")
	}

	var sawBadWhere, sawBadReq, sawDoubledEns bool
	for _, vc := range vprog.VCs {
		got := runZ3Query(t, z3Bin, vprog.Preamble, vc.Script)
		if vc.Kind == vir.VCVacuity && vc.DeclName == "BadWhere" {
			sawBadWhere = true
			if got != "unsat" {
				t.Errorf("P0-6 violated: BadWhere VC-VACUITY must be REFUTED (unsat), got %s\nScript:\n%s", got, vc.Script)
			}
		}
		if vc.Kind == vir.VCVacuity && vc.DeclName == "badReq" {
			sawBadReq = true
			if got != "unsat" {
				t.Errorf("P0-6 violated: badReq VC-VACUITY must be REFUTED (unsat), got %s\nScript:\n%s", got, vc.Script)
			}
		}
		if vc.Kind == vir.VCEnsures && vc.DeclName == "doubled" {
			sawDoubledEns = true
			if got != "unsat" {
				t.Errorf("P0-6: doubled ensures must be VERIFIED (unsat), got %s\nScript:\n%s", got, vc.Script)
			}
		}
	}
	if !sawBadWhere || !sawBadReq || !sawDoubledEns {
		t.Fatalf("missing P0-6 VCs: where=%v req=%v doubled=%v", sawBadWhere, sawBadReq, sawDoubledEns)
	}

	// P1-1: `diff X X` on `doubled` (which uses `dbl(x)` containing `let y = x + x`) MUST prove unsat!
	dctx := vir.BuildDiffContext(prog, prog)
	mod := prog.CanonicalModule("test.audit1.p06")
	sig := mod.Fns["doubled"]
	reqRes := dctx.DiffFnRequiresVC("test.audit1.p06", "doubled", sig, "test.audit1.p06", "doubled", sig)
	ensRes := dctx.DiffFnEnsuresVC("test.audit1.p06", "doubled", sig, "test.audit1.p06", "doubled", sig)
	if reqRes.Unbridgeable || ensRes.Unbridgeable {
		t.Fatalf("P1-1: unexpected unbridgeable self-diff")
	}
	pre := dctx.Preamble()
	if got := runZ3Query(t, z3Bin, pre, reqRes.VC.Script); got != "unsat" {
		t.Errorf("P1-1 violated: self-diff requires for doubled expected unsat, got %s\nScript:\n%s", got, reqRes.VC.Script)
	}
	if got := runZ3Query(t, z3Bin, pre, ensRes.VC.Script); got != "unsat" {
		t.Errorf("P1-1 violated: self-diff ensures for doubled expected unsat, got %s\nScript:\n%s", got, ensRes.VC.Script)
	}
}

// -----------------------------------------------------------------------------
// Audit #1 P0-7: Deep type invariants (5 structs deep) + recursive cycle ExactForSat=false
// -----------------------------------------------------------------------------

func TestAudit1P07DeepTypeInvariants(t *testing.T) {
	src := `module test.audit1.p07

pub type DiscountPct(Int32) where value >= 0 && value <= 50

pub struct S5 { pub p: DiscountPct }
pub struct S4 { pub d: S5 }
pub struct S3 { pub c: S4 }
pub struct S2 { pub b: S3 }
pub struct S1 { pub a: S2 }

pub fn impossibleDeep(s: S1) -> Int32
    requires s.a.b.c.d.p.value() > 100
{
    return s.a.b.c.d.p.value()
}

pub enum Chain {
    End,
    Next(Chain),
}

pub fn recEnum(c: Chain) -> Bool
    requires true
{
    return true
}
`
	vprog := vir.Lower(checkSingle(t, src), vir.LowerOptions{})
	if len(vprog.Diagnostics) != 0 {
		t.Fatalf("unexpected diagnostics: %v", vprog.Diagnostics)
	}
	z3Bin, ok := checkZ3(t)
	if !ok {
		t.Skip("z3 not available")
	}

	var sawDeep, sawRec bool
	for _, vc := range vprog.VCs {
		if vc.Kind != vir.VCVacuity {
			continue
		}
		if vc.DeclName == "impossibleDeep" {
			sawDeep = true
			if !vc.ExactForSat {
				t.Errorf("P0-7: non-recursive 5-deep struct VC-VACUITY should have ExactForSat==true")
			}
			got := runZ3Query(t, z3Bin, vprog.Preamble, vc.Script)
			if got != "unsat" {
				t.Errorf("P0-7 violated: 5-deep struct DiscountPct > 100 VC-VACUITY MUST be REFUTED (unsat), got %s\nScript:\n%s", got, vc.Script)
			}
		}
		if vc.DeclName == "recEnum" {
			sawRec = true
			if vc.ExactForSat {
				t.Errorf("P0-7 violated: recursive enum VC-VACUITY MUST set ExactForSat==false when truncated")
			}
		}
	}
	if !sawDeep || !sawRec {
		t.Fatalf("missing P0-7 vacuity VCs: deep=%v rec=%v", sawDeep, sawRec)
	}
}

// -----------------------------------------------------------------------------
// Audit #1 P0-8: Effect `ensures` `old(a)` resolves to pre-call value
// -----------------------------------------------------------------------------

func TestAudit1P08EffectEnsuresOldParam(t *testing.T) {
	src := `module test.audit1.p08

pub effect E {
    fn op(mut a: Int32) -> Unit
        ensures a == old(a)
}

pub struct BadS {}
pub struct GoodS {}

impl E for BadS {
    fn op(self, mut a: Int32) -> Unit {
        a = 5
    }
}

impl E for GoodS {
    fn op(self, mut a: Int32) -> Unit {
        return
    }
}
`
	vprog := vir.Lower(checkSingle(t, src), vir.LowerOptions{})
	if len(vprog.Diagnostics) != 0 {
		t.Fatalf("unexpected diagnostics: %v", vprog.Diagnostics)
	}
	z3Bin, ok := checkZ3(t)
	if !ok {
		t.Skip("z3 not available")
	}

	var sawBad, sawGood bool
	for _, vc := range vprog.VCs {
		if vc.Kind != vir.VCLSPEnsures {
			continue
		}
		got := runZ3Query(t, z3Bin, vprog.Preamble, vc.Script)
		switch vc.DeclName {
		case "impl(E for BadS).op":
			sawBad = true
			if got != "sat" {
				t.Errorf("P0-8 violated: BadS op mutating a=5 MUST refute `ensures a == old(a)` (sat), got %s\nScript:\n%s", got, vc.Script)
			}
		case "impl(E for GoodS).op":
			sawGood = true
			if got != "unsat" {
				t.Errorf("P0-8: GoodS op leaving a unchanged MUST verify `ensures a == old(a)` (unsat), got %s\nScript:\n%s", got, vc.Script)
			}
		}
	}
	if !sawBad || !sawGood {
		t.Fatalf("missing P0-8 VC-LSP-ENSURES: bad=%v good=%v", sawBad, sawGood)
	}
}

// -----------------------------------------------------------------------------
// Audit #1 P0-9: Refinement error message matches interp/codegen
// -----------------------------------------------------------------------------

func TestAudit1P09RefinementErrorText(t *testing.T) {
	src := `module test.audit1.p09

pub type P(Int32) where value > 0

pub fn badErrMsg(x: Int32) -> Bool
    ensures match P.from(x) {
        Ok(_) => true,
        Err(m) => m == "where predicate violated",
    }
{
    return true
}

pub fn goodErrMsg(x: Int32) -> Bool
    ensures match P.from(x) {
        Ok(_) => true,
        Err(m) => m == "refinement constraint failed for P",
    }
{
    return true
}
`
	vprog := vir.Lower(checkSingle(t, src), vir.LowerOptions{})
	if len(vprog.Diagnostics) != 0 {
		t.Fatalf("unexpected diagnostics: %v", vprog.Diagnostics)
	}
	z3Bin, ok := checkZ3(t)
	if !ok {
		t.Skip("z3 not available")
	}

	var sawBad, sawGood bool
	for _, vc := range vprog.VCs {
		if vc.Kind != vir.VCEnsures {
			continue
		}
		got := runZ3Query(t, z3Bin, vprog.Preamble, vc.Script)
		switch vc.DeclName {
		case "badErrMsg":
			sawBad = true
			if got != "sat" {
				t.Errorf("P0-9 violated: old error text MUST be REFUTED (sat), got %s\nScript:\n%s", got, vc.Script)
			}
		case "goodErrMsg":
			sawGood = true
			if got != "unsat" {
				t.Errorf("P0-9 violated: exact error text MUST be VERIFIED (unsat), got %s\nScript:\n%s", got, vc.Script)
			}
		}
	}
	if !sawBad || !sawGood {
		t.Fatalf("missing P0-9 VCs: bad=%v good=%v", sawBad, sawGood)
	}
}

// -----------------------------------------------------------------------------
// Audit #1 P1-2: Type parameter alpha-normalization in diff_lower.go
// -----------------------------------------------------------------------------

func TestAudit1P12DiffTypeParamAlphaNormalization(t *testing.T) {
	baseSrc := `module test.audit1.p12

pub struct Wrap<T> {
    pub v: T,
}

pub fn id<T: Eq>(x: T) -> T
    ensures result == x
{
    return x
}

pub fn unwrap<T: Eq>(w: Wrap<T>) -> T
    ensures result == w.v
{
    return w.v
}

pub fn plainId<T>(x: T) -> T {
    return x
}
`
	headSrc := `module test.audit1.p12

pub struct Wrap<U> {
    pub v: U,
}

pub fn id<U: Eq>(x: U) -> U
    ensures result == x
{
    return x
}

pub fn unwrap<U: Eq>(w: Wrap<U>) -> U
    ensures result == w.v
{
    return w.v
}

pub fn plainId<U>(x: U) -> U {
    return x
}
`
	pBase := checkSingle(t, baseSrc)
	pHead := checkSingle(t, headSrc)
	dctx := vir.BuildDiffContext(pBase, pHead)
	bMod := pBase.CanonicalModule("test.audit1.p12")
	hMod := pHead.CanonicalModule("test.audit1.p12")

	idReq := dctx.DiffFnRequiresVC("test.audit1.p12", "id", bMod.Fns["id"], "test.audit1.p12", "id", hMod.Fns["id"])
	idEns := dctx.DiffFnEnsuresVC("test.audit1.p12", "id", bMod.Fns["id"], "test.audit1.p12", "id", hMod.Fns["id"])
	unReq := dctx.DiffFnRequiresVC("test.audit1.p12", "unwrap", bMod.Fns["unwrap"], "test.audit1.p12", "unwrap", hMod.Fns["unwrap"])
	unEns := dctx.DiffFnEnsuresVC("test.audit1.p12", "unwrap", bMod.Fns["unwrap"], "test.audit1.p12", "unwrap", hMod.Fns["unwrap"])
	plReq := dctx.DiffFnRequiresVC("test.audit1.p12", "plainId", bMod.Fns["plainId"], "test.audit1.p12", "plainId", hMod.Fns["plainId"])
	plEns := dctx.DiffFnEnsuresVC("test.audit1.p12", "plainId", bMod.Fns["plainId"], "test.audit1.p12", "plainId", hMod.Fns["plainId"])

	cases := []struct {
		name string
		res  *vir.DiffVCResult
	}{
		{"id.req", idReq},
		{"id.ens", idEns},
		{"unwrap.req", unReq},
		{"unwrap.ens", unEns},
		{"plainId.req", plReq},
		{"plainId.ens", plEns},
	}
	for _, tc := range cases {
		if tc.res.Unbridgeable {
			t.Fatalf("P1-2 violated: %s should be bridgeable after type-param alpha-normalization, got: %s", tc.name, tc.res.Reason)
		}
	}

	if z3Bin, ok := checkZ3(t); ok {
		pre := dctx.Preamble()
		for _, tc := range cases {
			if got := runZ3Query(t, z3Bin, pre, tc.res.VC.Script); got != "unsat" {
				t.Errorf("P1-2 violated: %s expected unsat, got %s\nScript:\n%s", tc.name, got, tc.res.VC.Script)
			}
		}
	}
}
