package vir_test

import (
	"strings"
	"testing"

	"github.com/sheerlang/sheer/internal/vir"
)

// -----------------------------------------------------------------------------
// Audit #2 P0-A: Contracts & actor invariants evaluated strictly in outer/ctor scope
// -----------------------------------------------------------------------------

func TestAudit2P0AContractAndActorInvariantScoping(t *testing.T) {
	src := `module test.audit2.p0a

pub fn shadowLet(a: Int32) -> Int32
    requires a >= 0 && a <= 10
    ensures result == a
{
    let a = a + 1
    return a
}

pub fn shadowMutIf(mut a: Int32, flag: Bool) -> Int32
    requires a >= 0 && a <= 10
    ensures result == a
{
    if flag {
        let a = a + 1
        return a
    }
    return a
}

pub fn shadowMutAssignIf(mut a: Int32, flag: Bool)
    requires a >= 0 && a <= 10
    ensures a == old(a) + 1
{
    if flag {
        let mut a = a
        a = a + 1
        return
    }
    a = a + 1
}

pub fn shadowForLoop(a: Int32) -> Int32
    requires a >= 1 && a <= 10
    ensures result == a
{
    for a in 0..<1 {
        return a
    }
    return a
}

pub fn shadowTryEarlyReturn(a: Int32, r: Result<Int32, String>) -> Result<Int32, String>
    ensures match result {
        Ok(v) => v == a,
        Err(_) => a == 999,
    }
{
    let a = 999
    let v = r?
    return Ok(v)
}

pub interface Calc {
    fn id(self, x: Int32) -> Int32
        requires x >= 0 && x <= 10
        ensures result == x
}

pub struct BadCalc {}

impl Calc for BadCalc {
    fn id(self, x: Int32) -> Int32 {
        let x = x + 1
        return x
    }
}

pub actor LimitActor(limit: Int32)
    requires limit >= 0 && limit <= 100
{
    state n: Int32 = 0
    invariant self.n <= limit

    @exclusive
    pub fn bad(self, limit: Int32)
        requires limit >= 500
    {
        self.n = 500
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

	type target struct {
		decl string
		kind vir.VCKind
	}
	targets := []target{
		{"shadowLet", vir.VCEnsures},
		{"shadowMutIf", vir.VCEnsures},
		{"shadowMutAssignIf", vir.VCEnsures},
		{"shadowForLoop", vir.VCEnsures},
		{"shadowTryEarlyReturn", vir.VCEnsures},
		{"impl(Calc for BadCalc).id", vir.VCLSPEnsures},
		{"LimitActor.bad", vir.VCActorInv},
	}

	refuted := make([]bool, len(targets))
	seen := make([]bool, len(targets))
	for _, vc := range vprog.VCs {
		for idx, tg := range targets {
			if vc.DeclName == tg.decl && vc.Kind == tg.kind {
				seen[idx] = true
				got := runZ3Query(t, z3Bin, vprog.Preamble, vc.Script)
				if got == "sat" {
					refuted[idx] = true
				}
			}
		}
	}
	for idx, tg := range targets {
		if !seen[idx] {
			t.Errorf("P0-A: missing expected VC (%s, %s)", tg.decl, tg.kind)
		} else if !refuted[idx] {
			t.Errorf("P0-A violated: (%s, %s) MUST be REFUTED (at least one VC sat)", tg.decl, tg.kind)
		}
	}
}

// -----------------------------------------------------------------------------
// Audit #2 P0-B: `match` pattern bindings must NOT leak on single-reachable-arm path
// -----------------------------------------------------------------------------

func TestAudit2P0BMatchPatternBindingNoLeak(t *testing.T) {
	src := `module test.audit2.p0b

pub fn matchLeakBad(o: Option<Int32>) -> Int32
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

pub fn matchLeakGood(o: Option<Int32>) -> Int32
    ensures match o {
        Some(_) => result == 5,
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

pub fn ifSingleBranchNoLeak(b: Bool) -> Int32
    ensures result == 99
{
    let v = 5
    let _ = if b {
        let v = 99
        v
    } else {
        return 99
    }
    return v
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

	var sawBad, refutedBad, sawGood, sawIfBad, refutedIfBad bool
	for _, vc := range vprog.VCs {
		if vc.Kind != vir.VCEnsures {
			continue
		}
		got := runZ3Query(t, z3Bin, vprog.Preamble, vc.Script)
		switch vc.DeclName {
		case "matchLeakBad":
			sawBad = true
			if got == "sat" {
				refutedBad = true
			}
		case "matchLeakGood":
			sawGood = true
			if got != "unsat" {
				t.Errorf("P0-B: matchLeakGood MUST verify (unsat), got %s\nScript:\n%s", got, vc.Script)
			}
		case "ifSingleBranchNoLeak":
			sawIfBad = true
			if got == "sat" {
				refutedIfBad = true
			}
		}
	}
	if !sawBad || !refutedBad {
		t.Errorf("P0-B violated: matchLeakBad VC-ENSURES must be REFUTED (saw=%v refuted=%v)", sawBad, refutedBad)
	}
	if !sawGood {
		t.Errorf("P0-B: missing matchLeakGood VC-ENSURES")
	}
	if !sawIfBad || !refutedIfBad {
		t.Errorf("P0-B violated: ifSingleBranchNoLeak VC-ENSURES must be REFUTED (saw=%v refuted=%v)", sawIfBad, refutedIfBad)
	}
}

// -----------------------------------------------------------------------------
// Audit #2 P0-C: Contract helpers MUST write back `mut` args and `mut self`
// -----------------------------------------------------------------------------

func TestAudit2P0CContractHelperMutWriteBack(t *testing.T) {
	src := `module test.audit2.p0c

pub struct Counter {
    pub n: Int32,
}

fn bump(mut x: Int32) {
    x = 7
}

fn bumpBranch(mut x: Int32, flag: Bool) {
    if flag {
        x = 7
        return
    }
    x = 9
}

fn set7(mut self: Counter) {
    self.n = 7
}

fn hArg(x: Int32) -> Int32 {
    let mut y = x
    bump(mut y)
    return y
}

fn hSelf(x: Int32) -> Int32 {
    let mut c = Counter { n: x }
    c.set7()
    return c.n
}

fn hBranch(x: Int32, flag: Bool) -> Int32 {
    let mut y = x
    bumpBranch(x: mut y, flag: flag)
    return y
}

pub fn fArgBad(x: Int32) -> Int32
    ensures result == hArg(x)
{
    return x
}

pub fn fArgGood(x: Int32) -> Int32
    ensures result == hArg(x)
{
    return 7
}

pub fn fSelfBad(x: Int32) -> Int32
    ensures result == hSelf(x)
{
    return x
}

pub fn fSelfGood(x: Int32) -> Int32
    ensures result == hSelf(x)
{
    return 7
}

pub fn fBranchBad(x: Int32, flag: Bool) -> Int32
    ensures result == hBranch(x: x, flag: flag)
{
    return 7
}

pub fn fBranchGood(x: Int32, flag: Bool) -> Int32
    ensures result == hBranch(x: x, flag: flag)
{
    if flag {
        return 7
    }
    return 9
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

	type expectation struct {
		decl string
		want string // "sat" (refuted) or "unsat" (verified)
	}
	cases := []expectation{
		{"fArgBad", "sat"},
		{"fArgGood", "unsat"},
		{"fSelfBad", "sat"},
		{"fSelfGood", "unsat"},
		{"fBranchBad", "sat"},
		{"fBranchGood", "unsat"},
	}
	seen := make([]bool, len(cases))
	refuted := make([]bool, len(cases))
	for _, vc := range vprog.VCs {
		if vc.Kind != vir.VCEnsures {
			continue
		}
		got := runZ3Query(t, z3Bin, vprog.Preamble, vc.Script)
		for idx, c := range cases {
			if vc.DeclName != c.decl {
				continue
			}
			seen[idx] = true
			if c.want == "unsat" && got != "unsat" {
				t.Errorf("P0-C violated: %s expected unsat, got %s\nScript:\n%s", c.decl, got, vc.Script)
			}
			if c.want == "sat" && got == "sat" {
				refuted[idx] = true
			}
		}
	}
	for idx, c := range cases {
		if !seen[idx] {
			t.Errorf("P0-C: missing VCEnsures for %s", c.decl)
		} else if c.want == "sat" && !refuted[idx] {
			t.Errorf("P0-C violated: %s MUST be REFUTED (sat)", c.decl)
		}
	}
}

func TestAudit2P0CDiffMutHelperChangeDetected(t *testing.T) {
	baseSrc := `module test.audit2.p0cdiff

fn bump(mut x: Int32) {
    x = 7
}

fn h(x: Int32) -> Int32 {
    let mut y = x
    bump(mut y)
    return y
}

pub fn f(x: Int32) -> Int32
    requires x == h(x)
{
    return x
}
`
	headSrc := `module test.audit2.p0cdiff

fn bump(mut x: Int32) {
    x = 8
}

fn h(x: Int32) -> Int32 {
    let mut y = x
    bump(mut y)
    return y
}

pub fn f(x: Int32) -> Int32
    requires x == h(x)
{
    return x
}
`
	pBase := checkSingle(t, baseSrc)
	pHead := checkSingle(t, headSrc)
	dctx := vir.BuildDiffContext(pBase, pHead)
	bMod := pBase.CanonicalModule("test.audit2.p0cdiff")
	hMod := pHead.CanonicalModule("test.audit2.p0cdiff")
	res := dctx.DiffFnRequiresVC("test.audit2.p0cdiff", "f", bMod.Fns["f"], "test.audit2.p0cdiff", "f", hMod.Fns["f"])
	if res.Unbridgeable {
		t.Fatalf("P0-C diff: unexpected unbridgeable: %s", res.Reason)
	}
	z3Bin, ok := checkZ3(t)
	if !ok {
		t.Skip("z3 not available")
	}
	got := runZ3Query(t, z3Bin, dctx.Preamble(), res.VC.Script)
	if got != "sat" {
		t.Errorf("P0-C diff violated: changing bump from 7 to 8 MUST refute DiffFnRequiresVC (sat), got %s\nScript:\n%s", got, res.VC.Script)
	}
}

// -----------------------------------------------------------------------------
// Audit #2 P1-A: Contract helpers building Set / Map must NOT leak `__ul_*` out of let scope
// -----------------------------------------------------------------------------

func TestAudit2P1AContractHelperSetAndMapNoScopeLeak(t *testing.T) {
	src := `module test.audit2.p1a

fn addOne(mut s: Set<Int32>) {
    s.insert(1)
}

fn makeSetOk() -> Bool {
    let mut s: Set<Int32> = Set.new()
    s.insert(1)
    return s.len() == 1
}

fn makeSetViaMutHelper() -> Bool {
    let mut s: Set<Int32> = Set.new()
    addOne(mut s)
    return s.len() == 1
}

fn makeMapOk() -> Bool {
    let mut m: Map<String, Int32> = Map.new()
    m.insert(key: "a", value: 1)
    return m.containsKey("a")
}

pub fn setGood(x: Int32) -> Int32
    requires makeSetOk()
    ensures makeSetOk() && makeSetViaMutHelper()
{
    return x
}

pub fn setBad(x: Int32) -> Int32
    ensures !makeSetOk()
{
    return x
}

pub fn mapGood(x: Int32) -> Int32
    requires makeMapOk()
    ensures makeMapOk()
{
    return x
}

pub fn mapBad(x: Int32) -> Int32
    ensures !makeMapOk()
{
    return x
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

	var sawSetGood, sawSetBad, sawMapGood, sawMapBad, sawSetVac, sawMapVac bool
	for _, vc := range vprog.VCs {
		// runZ3Query fails immediately on ANY `(error ...)` (such as `unknown constant __ul_*`)!
		got := runZ3Query(t, z3Bin, vprog.Preamble, vc.Script)
		if vc.Polarity == vir.VCPolaritySat && vc.CappedRetryScript != "" {
			_ = runZ3Query(t, z3Bin, vprog.Preamble, vc.CappedRetryScript)
		}
		switch {
		case vc.DeclName == "setGood" && vc.Kind == vir.VCEnsures:
			sawSetGood = true
			if got != "unsat" {
				t.Errorf("P1-A: setGood ensures expected unsat, got %s\nScript:\n%s", got, vc.Script)
			}
		case vc.DeclName == "setGood" && vc.Kind == vir.VCVacuity:
			sawSetVac = true
			if got != "sat" {
				t.Errorf("P1-A: setGood vacuity expected sat, got %s\nScript:\n%s", got, vc.Script)
			}
		case vc.DeclName == "setBad" && vc.Kind == vir.VCEnsures:
			sawSetBad = true
			if got != "sat" {
				t.Errorf("P1-A: setBad ensures expected sat, got %s\nScript:\n%s", got, vc.Script)
			}
		case vc.DeclName == "mapGood" && vc.Kind == vir.VCEnsures:
			sawMapGood = true
			if got != "unsat" {
				t.Errorf("P1-A: mapGood ensures expected unsat, got %s\nScript:\n%s", got, vc.Script)
			}
		case vc.DeclName == "mapGood" && vc.Kind == vir.VCVacuity:
			sawMapVac = true
			if got != "sat" {
				t.Errorf("P1-A: mapGood vacuity expected sat, got %s\nScript:\n%s", got, vc.Script)
			}
		case vc.DeclName == "mapBad" && vc.Kind == vir.VCEnsures:
			sawMapBad = true
			if got != "sat" {
				t.Errorf("P1-A: mapBad ensures expected sat, got %s\nScript:\n%s", got, vc.Script)
			}
		}
	}
	if !sawSetGood || !sawSetBad || !sawMapGood || !sawMapBad || !sawSetVac || !sawMapVac {
		t.Fatalf("P1-A: missing VCs set=(%v,%v,%v) map=(%v,%v,%v)",
			sawSetGood, sawSetBad, sawSetVac, sawMapGood, sawMapBad, sawMapVac)
	}

	// Self-diff (`diff X X`) on BOTH setGood and mapGood MUST return unsat with ZERO Z3 errors!
	dctx := vir.BuildDiffContext(prog, prog)
	mod := prog.CanonicalModule("test.audit2.p1a")
	for _, fnName := range []string{"setGood", "mapGood"} {
		sig := mod.Fns[fnName]
		reqRes := dctx.DiffFnRequiresVC("test.audit2.p1a", fnName, sig, "test.audit2.p1a", fnName, sig)
		ensRes := dctx.DiffFnEnsuresVC("test.audit2.p1a", fnName, sig, "test.audit2.p1a", fnName, sig)
		if reqRes.Unbridgeable || ensRes.Unbridgeable {
			t.Fatalf("P1-A diff: unexpected unbridgeable for %s", fnName)
		}
		pre := dctx.Preamble()
		if got := runZ3Query(t, z3Bin, pre, reqRes.VC.Script); got != "unsat" {
			t.Errorf("P1-A diff: %s self-diff requires expected unsat, got %s\nScript:\n%s", fnName, got, reqRes.VC.Script)
		}
		if got := runZ3Query(t, z3Bin, pre, ensRes.VC.Script); got != "unsat" {
			t.Errorf("P1-A diff: %s self-diff ensures expected unsat, got %s\nScript:\n%s", fnName, got, ensRes.VC.Script)
		}
		if strings.Contains(reqRes.VC.Script, "unknown constant") {
			t.Errorf("P1-A diff: unexpected error token in script")
		}
	}
}

// -----------------------------------------------------------------------------
// Audit #2 P2: `?` inside contract helper uses helper's own return type (not outer fn's)
// -----------------------------------------------------------------------------

func TestAudit2P2TryOperatorInsideContractHelper(t *testing.T) {
	src := `module test.audit2.p2

fn tryAdd(r: Result<Int32, String>) -> Result<Int32, String>
    requires match r { Ok(x) => x >= 0 && x <= 100, Err(_) => true }
{
    let v = r?
    return Ok(v + 1)
}

fn tryIsPositive(r: Result<Int32, String>) -> Result<Bool, String> {
    let v = r?
    return Ok(v > 0)
}

fn tryOptAdd(o: Option<Int32>) -> Option<Int32>
    requires match o { Some(x) => x >= 0 && x <= 100, None => true }
{
    let v = o?
    return Some(v + 1)
}

pub fn gResult(r: Result<Int32, String>) -> Int32
    requires match r { Ok(x) => x >= 0 && x <= 100, Err(_) => true }
    ensures match tryAdd(r) {
        Ok(y) => result == y,
        Err(_) => result == 0,
    }
{
    match r {
        Ok(x) => return x + 1,
        Err(_) => return 0,
    }
}

pub fn gResultDiffOkType(r: Result<Int32, String>) -> Int32
    ensures match tryIsPositive(r) {
        Ok(b) => (b && result == 1) || (!b && result == 0),
        Err(_) => result == -1,
    }
{
    match r {
        Ok(x) => {
            if x > 0 {
                return 1
            }
            return 0
        },
        Err(_) => return -1,
    }
}

pub fn gOption(o: Option<Int32>) -> Int32
    requires match o { Some(x) => x >= 0 && x <= 100, None => true }
    ensures match tryOptAdd(o) {
        Some(y) => result == y,
        None => result == 0,
    }
{
    match o {
        Some(x) => return x + 1,
        None => return 0,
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

	var sawGResult, sawGDiffOk, sawGOption bool
	for _, vc := range vprog.VCs {
		// runZ3Query fails on ANY Z3 sort error!
		got := runZ3Query(t, z3Bin, vprog.Preamble, vc.Script)
		if vc.Polarity == vir.VCPolarityUnsat && got != "unsat" {
			t.Errorf("P2: %s (%s) expected unsat, got %s\nScript:\n%s", vc.DeclName, vc.Kind, got, vc.Script)
		}
		if vc.Polarity == vir.VCPolaritySat && got != "sat" {
			t.Logf("P2 note: %s (%s) vacuity returned %s", vc.DeclName, vc.Kind, got)
		}
		if vc.Kind == vir.VCEnsures {
			switch vc.DeclName {
			case "gResult":
				sawGResult = true
			case "gResultDiffOkType":
				sawGDiffOk = true
			case "gOption":
				sawGOption = true
			}
		}
	}
	if !sawGResult || !sawGDiffOk || !sawGOption {
		t.Fatalf("P2: missing ensures VCs: gResult=%v gResultDiffOkType=%v gOption=%v",
			sawGResult, sawGDiffOk, sawGOption)
	}
}
