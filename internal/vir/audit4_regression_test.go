package vir_test

import (
	"strings"
	"testing"

	"github.com/sheerlang/sheer/internal/sir"
	"github.com/sheerlang/sheer/internal/vir"
)

// -----------------------------------------------------------------------------
// Audit #4 P0-1: `while ... decreases` MUST reflect condition side effects in
// `decAfter` (matching evalWhileStmt in internal/interp/eval.go)!
// -----------------------------------------------------------------------------

func TestAudit4P01WhileDecreasesConditionSideEffects(t *testing.T) {
	src := `module test.audit4.p01

pub fn w01() -> Int32
    ensures false
{
    let mut n = 3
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

pub actor ResetActor() {
    state n: Int32 = 3
    invariant self.n >= 0 && self.n <= 3

    @exclusive
    pub fn w06(self) -> Int32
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

pub fn goodCondDecreases() -> Int32
    ensures result == 0
{
    let mut n = 5
    while {
        n = n - 1
        n > 0
    }
        invariant n >= 1 && n <= 5
        decreases n
    {
    }
    return n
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

	w01DecRefuted := false
	w06DecRefuted := false
	goodDecVerified := false
	goodEnsVerified := false

	for _, vc := range vprog.VCs {
		got := runZ3Query(t, z3Bin, vprog.Preamble, vc.Script)
		switch {
		case vc.DeclName == "w01" && vc.Kind == vir.VCLoopDecreasesStep:
			if got == "sat" {
				w01DecRefuted = true
			} else {
				t.Errorf("P0-1 violated: w01 VCLoopDecreasesStep MUST be sat (REFUTED), got %s\nScript:\n%s", got, vc.Script)
			}
		case strings.HasSuffix(vc.DeclName, ".w06") && vc.Kind == vir.VCLoopDecreasesStep:
			if got == "sat" {
				w06DecRefuted = true
			} else {
				t.Errorf("P0-1 violated: w06 VCLoopDecreasesStep MUST be sat (REFUTED), got %s\nScript:\n%s", got, vc.Script)
			}
		case vc.DeclName == "goodCondDecreases" && vc.Kind == vir.VCLoopDecreasesStep:
			if got == "unsat" {
				goodDecVerified = true
			} else {
				t.Errorf("P0-1: goodCondDecreases VCLoopDecreasesStep expected unsat, got %s\nScript:\n%s", got, vc.Script)
			}
		case vc.DeclName == "goodCondDecreases" && vc.Kind == vir.VCEnsures:
			if got == "unsat" {
				goodEnsVerified = true
			} else {
				t.Errorf("P0-1: goodCondDecreases VCEnsures expected unsat, got %s\nScript:\n%s", got, vc.Script)
			}
		}
	}

	if !w01DecRefuted {
		t.Errorf("P0-1: missing or unrefuted VCLoopDecreasesStep for w01")
	}
	if !w06DecRefuted {
		t.Errorf("P0-1: missing or unrefuted VCLoopDecreasesStep for ResetActor.w06")
	}
	if !goodDecVerified {
		t.Errorf("P0-1: missing or unverified VCLoopDecreasesStep for goodCondDecreases")
	}
	if !goodEnsVerified {
		t.Errorf("P0-1: missing or unverified VCEnsures for goodCondDecreases")
	}
}

// -----------------------------------------------------------------------------
// Audit #4 P0-4: Calls inside quantifiers MUST depend on bound variables
// (concrete pure helpers unfolded inline; pure closures lowered to `shr_fnapp_*`;
// `VC-VACUITY` with `shr_fnapp_*` MUST NOT claim ExactForSat == true).
// -----------------------------------------------------------------------------

func TestAudit4P04CallsInsideQuantifiers(t *testing.T) {
	src := `module test.audit4.p04

pub fn dbl(k: Int32) -> Int32
    requires k >= -1000 && k <= 1000
{
    return k * 2
}

pub fn q03Bad() {
    assert !(forall k in 0..<3 => dbl(k) == k * 2)
}

pub fn q03Good() {
    assert forall k in 0..<3 => dbl(k) == k * 2
}

pub fn q07ClosureBad() {
    let g = (k: Int32) => if k >= -1000 && k <= 1000 { k * 2 } else { 0 }
    assert !(forall k in 0..<3 => g(k) == k * 2)
}

pub fn r01ClosureQuantRefute(xs: List<Int32>, p: fn(Int32) -> Int32) -> Bool
    requires forall x in xs => p(x) == x
    ensures xs.len() < 2 || xs[0] == xs[1]
{
    return true
}

pub fn r01ClosureCongruenceGood(xs: List<Int32>, p: fn(Int32) -> Int32) -> Int32
    requires xs.len() > 0
    requires forall x in xs => p(x) == x
    ensures result == xs[0]
{
    return p(xs[0])
}

pub fn r08LetBlockClosureBad(p: fn(Int32) -> Int32) {
    assert !(forall k in 0..<3 => {
        let y = p(k)
        y == k * 2
    })
}

pub fn r08LetBlockHelperBad() {
    assert !(forall k in 0..<3 => {
        let y = dbl(k)
        y == k * 2
    })
}

pub fn r08LetBlockHelperGood() {
    assert forall k in 0..<3 => {
        let y = dbl(k)
        y == k * 2
    }
}

pub fn closureLiteralCapturingBoundVarBad() {
    assert !(forall k in 0..<3 => {
        let f = (x: Int32) => if x >= -1000 && x <= 1000 { x + k } else { 0 }
        f(0) == k
    })
}

pub fn vacuityFnAppNoQuant(p: fn(Int32) -> Int32) -> Int32
    requires p(0) == 1
{
    return 0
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

	refuteDecls := []string{
		"q03Bad",
		"q07ClosureBad",
		"r01ClosureQuantRefute",
		"r08LetBlockClosureBad",
		"r08LetBlockHelperBad",
		"closureLiteralCapturingBoundVarBad",
	}
	verifyDecls := []string{
		"q03Good",
		"r01ClosureCongruenceGood",
		"r08LetBlockHelperGood",
	}

	refutedSeen := make(map[string]bool)
	verifiedSeen := make(map[string]bool)
	vacFnAppChecked := false
	vacR01Checked := false

	for _, vc := range vprog.VCs {
		// Check VC-VACUITY exactness for functions using `shr_fnapp_`.
		if vc.Kind == vir.VCVacuity && (vc.DeclName == "vacuityFnAppNoQuant" || vc.DeclName == "r01ClosureQuantRefute") {
			if vc.ExactForSat || vc.ExactUnderCap || vc.CappedRetryScript != "" {
				t.Errorf("P0-4 vacuity violated: %s MUST have ExactForSat==false, ExactUnderCap==false, CappedRetryScript==\"\" (got ExactForSat=%v ExactUnderCap=%v)",
					vc.DeclName, vc.ExactForSat, vc.ExactUnderCap)
			}
			if vc.DeclName == "vacuityFnAppNoQuant" {
				vacFnAppChecked = true
			} else {
				vacR01Checked = true
			}
			continue
		}

		got := runZ3Query(t, z3Bin, vprog.Preamble, vc.Script)

		switch vc.DeclName {
		case "q03Bad", "q07ClosureBad", "r08LetBlockClosureBad", "r08LetBlockHelperBad", "closureLiteralCapturingBoundVarBad":
			if vc.Kind == vir.VCAssert {
				if got == "sat" {
					refutedSeen[vc.DeclName] = true
				} else {
					t.Errorf("P0-4 violated: %s VCAssert MUST be sat (REFUTED), got %s\nScript:\n%s",
						vc.DeclName, got, vc.Script)
				}
			}
		case "r01ClosureQuantRefute":
			if vc.Kind == vir.VCEnsures {
				if got == "sat" {
					refutedSeen[vc.DeclName] = true
				} else {
					t.Errorf("P0-4 violated: %s VCEnsures MUST be sat (REFUTED), got %s\nScript:\n%s",
						vc.DeclName, got, vc.Script)
				}
			}
		case "q03Good", "r08LetBlockHelperGood":
			if vc.Polarity == vir.VCPolarityUnsat && got != "unsat" {
				t.Errorf("P0-4: %s (%s) expected unsat (VERIFIED), got %s\nScript:\n%s",
					vc.DeclName, vc.Kind, got, vc.Script)
			}
			if vc.Kind == vir.VCAssert && got == "unsat" {
				verifiedSeen[vc.DeclName] = true
			}
		case "r01ClosureCongruenceGood":
			if vc.Polarity == vir.VCPolarityUnsat && got != "unsat" {
				t.Errorf("P0-4: %s (%s) expected unsat (VERIFIED), got %s\nScript:\n%s",
					vc.DeclName, vc.Kind, got, vc.Script)
			}
			if vc.Kind == vir.VCEnsures && got == "unsat" {
				verifiedSeen[vc.DeclName] = true
			}
		}
	}

	for _, name := range refuteDecls {
		if !refutedSeen[name] {
			t.Errorf("P0-4: missing or unrefuted target VC for %s", name)
		}
	}
	for _, name := range verifyDecls {
		if !verifiedSeen[name] {
			t.Errorf("P0-4: missing or unverified target VC for %s", name)
		}
	}
	if !vacFnAppChecked {
		t.Errorf("P0-4: missing VC-VACUITY for vacuityFnAppNoQuant")
	}
	if !vacR01Checked {
		t.Errorf("P0-4: missing VC-VACUITY for r01ClosureQuantRefute")
	}
}

// -----------------------------------------------------------------------------
// Audit #4 P0-4 Fail-Closed: Recursive & looping pure helpers called inside
// quantifiers MUST fail closed with explicit VIR diagnostics!
// -----------------------------------------------------------------------------

func TestAudit4P04QuantifierHelperFailClosed(t *testing.T) {
	cases := []struct {
		name     string
		src      string
		wantCode string
	}{
		{
			name: "recursive_helper_in_quantifier",
			src: `module test.audit4.p04_rec
pub fn recSum(n: Int32) -> Int32
    requires n >= 0 && n <= 10
{
    if n == 0 {
        return 0
    }
    return n + recSum(n - 1)
}
pub fn bad() {
    assert !(forall k in 0..<3 => recSum(k) >= 0)
}
`,
			wantCode: "SHR-VERIFY-CONTRACT-RECURSION",
		},
		{
			name: "looping_helper_in_quantifier",
			src: `module test.audit4.p04_loop
pub fn loopId(n: Int32) -> Int32
    requires n >= 0 && n <= 10
{
    let mut i = 0
    while i < n
        invariant i >= 0 && i <= n
        decreases n - i
    {
        i += 1
    }
    return i
}
pub fn bad() {
    assert !(forall k in 0..<3 => loopId(k) == k)
}
`,
			wantCode: "SHR-VERIFY-CONTRACT-LOOP",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			vprog := vir.Lower(checkSingle(t, tc.src), vir.LowerOptions{})
			found := false
			for _, d := range vprog.Diagnostics {
				if d.Code == tc.wantCode {
					found = true
					break
				}
			}
			if !found {
				t.Errorf("expected diagnostic %s, got: %v", tc.wantCode, vprog.Diagnostics)
			}
		})
	}
}

// -----------------------------------------------------------------------------
// Audit #4 P0-2/P0-3 Defense-in-Depth: Even if SIR diagnostics are bypassed,
// VIR MUST emit `SHR-VERIFY-QUANT-IMPURE` on assignments, `return`, `?`, or
// mutating calls inside quantifier bodies!
// -----------------------------------------------------------------------------

func TestAudit4P02P03VIRDefenseInDepth(t *testing.T) {
	cases := []struct {
		name string
		src  string
	}{
		{
			name: "bypassed_assign",
			src: `module test.audit4.did_assign
pub fn bad() {
    let mut i = 0
    assert forall k in 0..<3 => {
        i += 1
        k >= 0
    }
}
`,
		},
		{
			name: "bypassed_return",
			src: `module test.audit4.did_return
pub fn bad() -> Bool {
    assert forall k in 0..<3 => {
        if k == 1 {
            return true
        }
        k >= 0
    }
    return true
}
`,
		},
		{
			name: "bypassed_try",
			src: `module test.audit4.did_try
pub fn bad(r: Result<Int32, String>) -> Result<Bool, String> {
    assert forall k in 0..<3 => {
        let v = r?
        v >= k
    }
    return Ok(true)
}
`,
		},
		{
			name: "bypassed_set_insert",
			src: `module test.audit4.did_set_insert
pub fn bad() {
    let mut s: Set<Int32> = Set.new()
    assert forall k in 0..<3 => {
        s.insert(1)
        k >= 0
    }
}
`,
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			// Intentionally bypass SIR error check to verify VIR defense-in-depth!
			prog := sir.CheckFiles(nil, []*sir.FileInput{{
				RelPath: "test.sheer",
				Layer:   sir.LayerDomain,
				Source:  tc.src,
			}}, sir.CheckOptions{})
			vprog := vir.Lower(prog, vir.LowerOptions{})
			found := false
			for _, d := range vprog.Diagnostics {
				if d.Code == "SHR-VERIFY-QUANT-IMPURE" {
					found = true
					break
				}
			}
			if !found {
				t.Errorf("VIR defense-in-depth: expected SHR-VERIFY-QUANT-IMPURE, got: %v", vprog.Diagnostics)
			}
		})
	}
}
