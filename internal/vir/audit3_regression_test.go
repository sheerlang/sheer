package vir_test

import (
	"strings"
	"testing"

	"github.com/sheerlang/sheer/internal/vir"
)

// -----------------------------------------------------------------------------
// Audit #3 P0-1: Caller-side actor invariants MUST evaluate in clean actor scope
// (ONLY self + actor ctorParams + actorState; ZERO method params / caller locals)
// -----------------------------------------------------------------------------

func TestAudit3P01CallerActorInvariantScope(t *testing.T) {
	src := `module test.audit3.p01

pub actor A(limit: Int32)
    requires limit >= 0 && limit <= 100
{
    state n: Int32 = 0
    invariant self.n >= 0 && self.n <= limit

    @exclusive
    pub fn get(self, limit: Int32) -> Int32
        ensures result == self.n
    {
        return self.n
    }

    @exclusive
    pub fn getClean(self, other: Int32) -> Int32
        ensures result == self.n
    {
        return self.n
    }
}

pub fn badShadowed()
    effects { stateful }
{
    let a = A(5)
    let _ = a.get(-1)
    assert false
}

pub fn badControl()
    effects { stateful }
{
    let a = A(5)
    let _ = a.getClean(-1)
    assert false
}

pub fn goodBoundsShadowed()
    effects { stateful }
{
    let a = A(5)
    let r = a.get(-1)
    assert r >= 0 && r <= 5
}

pub fn goodBoundsHighParam()
    effects { stateful }
{
    let a = A(5)
    let r = a.get(1000)
    assert r >= 0 && r <= 5
}

pub fn badCallerLocalShadow()
    effects { stateful }
{
    let limit = -10
    let a = A(5)
    let _ = a.getClean(limit)
    assert false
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

	mustRefute := map[string]bool{
		"badShadowed":          false,
		"badControl":           false,
		"badCallerLocalShadow": false,
	}
	mustVerify := map[string]bool{
		"goodBoundsShadowed":  false,
		"goodBoundsHighParam": false,
	}

	for _, vc := range vprog.VCs {
		got := runZ3Query(t, z3Bin, vprog.Preamble, vc.Script)
		if _, isBad := mustRefute[vc.DeclName]; isBad && vc.Kind == vir.VCAssert {
			if got == "sat" {
				mustRefute[vc.DeclName] = true
			} else {
				t.Errorf("P0-1 violated: %s (%s) MUST be sat (REFUTED), got %s\nScript:\n%s",
					vc.DeclName, vc.Kind, got, vc.Script)
			}
			continue
		}
		if _, isGood := mustVerify[vc.DeclName]; isGood {
			if vc.Polarity == vir.VCPolarityUnsat && got != "unsat" {
				t.Errorf("P0-1: %s (%s) expected unsat (VERIFIED), got %s\nScript:\n%s",
					vc.DeclName, vc.Kind, got, vc.Script)
			}
			if vc.Kind == vir.VCAssert && got == "unsat" {
				mustVerify[vc.DeclName] = true
			}
		}
	}
	for name, seen := range mustRefute {
		if !seen {
			t.Errorf("P0-1: missing or unrefuted VC-ASSERT for %s", name)
		}
	}
	for name, seen := range mustVerify {
		if !seen {
			t.Errorf("P0-1: missing or unverified VC-ASSERT for %s", name)
		}
	}
}

// -----------------------------------------------------------------------------
// Audit #3 P0-2 + P1: Closures inside contract helpers MUST NOT hijack helper
// returns (`return` / `?`) AND MUST NOT leak `cl_*` symbols into SMT scripts!
// -----------------------------------------------------------------------------

func TestAudit3P02ClosureInContractHelperAllContexts(t *testing.T) {
	src := `module test.audit3.p02

fn hReturn(x: Int32) -> Bool {
    let g = () => {
        return true
    }
    return x > 0
}

fn hTry(x: Int32, r: Result<Int32, Int32>) -> Bool {
    let g = () => {
        let _ = r?
        return Ok(1)
    }
    return x > 0
}

fn hTryOpt(x: Int32, o: Option<Int32>) -> Bool {
    let g = () => {
        let _ = o?
        return Some(1)
    }
    return x > 0
}

fn hClean(x: Int32) -> Bool {
    let g = (a: Int32) => if a < 100 { a + 1 } else { a }
    return x > 0
}

fn hCapturedLet(x: Int32) -> Bool
    requires x >= -50 && x <= 50
{
    let y = x + 1
    let g = (a: Int32) => if a >= -100 && a <= 100 { a + y } else { 0 }
    return y > 0
}

pub fn badEnsReturn() -> Int32
    ensures hReturn(result)
{
    return -5
}

pub fn badEnsTry(r: Result<Int32, Int32>) -> Int32
    ensures hTry(x: result, r: r)
{
    return -5
}

pub fn badEnsTryOpt(o: Option<Int32>) -> Int32
    ensures hTryOpt(x: result, o: o)
{
    return -5
}

pub fn goodEnsClean() -> Int32
    ensures hClean(result)
{
    return 7
}

pub fn goodEnsCapturedLet(x: Int32) -> Int32
    requires x >= 0 && x <= 50
    ensures hCapturedLet(result)
{
    return x
}

pub fn needPosReturn(x: Int32) -> Int32
    requires hReturn(x)
{
    return x
}

pub fn needPosTry(x: Int32, r: Result<Int32, Int32>) -> Int32
    requires hTry(x: x, r: r)
{
    return x
}

pub fn callBadReqReturn() -> Int32 {
    return needPosReturn(-5)
}

pub fn callBadReqTry(r: Result<Int32, Int32>) -> Int32 {
    return needPosTry(x: -5, r: r)
}

pub fn needPosClean(x: Int32) -> Int32
    requires hClean(x)
    ensures result > 0
{
    return x
}

pub actor BadInitActor() {
    state n: Int32 = -5
    invariant hReturn(self.n)
}

pub actor BadStepActor() {
    state n: Int32 = 1
    invariant hReturn(self.n)

    @exclusive
    pub fn breakInv(self) {
        self.n = -5
    }
}

pub type PosClosure(Int32) where hReturn(value)

pub fn badWrapperAssert() {
    let r = PosClosure.from(-5)
    assert match r {
        Ok(_) => true,
        Err(_) => false,
    }
}

pub fn goodWrapperAssert() {
    let r = PosClosure.from(-5)
    assert match r {
        Ok(_) => false,
        Err(_) => true,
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
	mustRefute := []target{
		{"badEnsReturn", vir.VCEnsures},
		{"badEnsTry", vir.VCEnsures},
		{"badEnsTryOpt", vir.VCEnsures},
		{"callBadReqReturn", vir.VCRequires},
		{"callBadReqTry", vir.VCRequires},
		{"BadInitActor.init", vir.VCActorInit},
		{"BadStepActor.breakInv", vir.VCActorInv},
		{"badWrapperAssert", vir.VCAssert},
	}
	mustVerifyDecls := map[string]bool{
		"goodEnsClean":       false,
		"goodEnsCapturedLet": false,
		"needPosClean":       false,
		"goodWrapperAssert":  false,
	}

	refuted := make([]bool, len(mustRefute))
	seenRefute := make([]bool, len(mustRefute))

	for _, vc := range vprog.VCs {
		// runZ3Query fails the test immediately on ANY Z3 solver_error / unknown constant!
		got := runZ3Query(t, z3Bin, vprog.Preamble, vc.Script)
		for i, tg := range mustRefute {
			if vc.DeclName == tg.decl && vc.Kind == tg.kind {
				seenRefute[i] = true
				if got == "sat" {
					refuted[i] = true
				}
			}
		}
		if _, isGood := mustVerifyDecls[vc.DeclName]; isGood {
			if vc.Polarity == vir.VCPolarityUnsat {
				if got != "unsat" {
					t.Errorf("P0-2/P1 clean helper: %s (%s) expected unsat, got %s\nScript:\n%s",
						vc.DeclName, vc.Kind, got, vc.Script)
				} else {
					mustVerifyDecls[vc.DeclName] = true
				}
			}
		}
	}
	for i, tg := range mustRefute {
		if !seenRefute[i] {
			t.Errorf("P0-2: missing expected VC (%s, %s)", tg.decl, tg.kind)
		} else if !refuted[i] {
			t.Errorf("P0-2 violated: (%s, %s) MUST be sat (REFUTED)", tg.decl, tg.kind)
		}
	}
	for decl, okVerified := range mustVerifyDecls {
		if !okVerified {
			t.Errorf("P0-2/P1: missing verified VC for %s", decl)
		}
	}
}

// 5. DiffContext context for P0-2 & d15 clean closure inside helper!
func TestAudit3P02ClosureInContractHelperDiffContext(t *testing.T) {
	baseSrc := `module test.audit3.p02diff

fn hReturn(x: Int32) -> Bool {
    let g = () => {
        return true
    }
    return x < 100
}

fn hTry(x: Int32, r: Result<Int32, Int32>) -> Bool {
    let g = () => {
        let _ = r?
        return Ok(1)
    }
    return x < 100
}

fn hClean(x: Int32) -> Bool {
    let g = (a: Int32) => if a < 100 { a + 1 } else { a }
    return x > 0
}

pub fn fReturn(x: Int32) -> Int32
    requires hReturn(x)
{
    return x
}

pub fn fTry(x: Int32, r: Result<Int32, Int32>) -> Int32
    requires hTry(x: x, r: r)
{
    return x
}

pub fn fClean(x: Int32) -> Int32
    requires hClean(x)
{
    return x
}
`
	headSrc := `module test.audit3.p02diff

fn hReturn(x: Int32) -> Bool {
    let g = () => {
        return true
    }
    return x < 5
}

fn hTry(x: Int32, r: Result<Int32, Int32>) -> Bool {
    let g = () => {
        let _ = r?
        return Ok(1)
    }
    return x < 5
}

fn hClean(x: Int32) -> Bool {
    let g = (a: Int32) => if a < 100 { a + 1 } else { a }
    return x > 0
}

pub fn fReturn(x: Int32) -> Int32
    requires hReturn(x)
{
    return x
}

pub fn fTry(x: Int32, r: Result<Int32, Int32>) -> Int32
    requires hTry(x: x, r: r)
{
    return x
}

pub fn fClean(x: Int32) -> Int32
    requires hClean(x)
{
    return x
}
`
	baseProg := checkSingle(t, baseSrc)
	headProg := checkSingle(t, headSrc)
	z3Bin, ok := checkZ3(t)
	if !ok {
		t.Skip("z3 not available")
	}

	dctx := vir.BuildDiffContext(baseProg, headProg)
	baseMod := baseProg.CanonicalModule("test.audit3.p02diff")
	headMod := headProg.CanonicalModule("test.audit3.p02diff")

	reqRet := dctx.DiffFnRequiresVC("test.audit3.p02diff", "fReturn", baseMod.Fns["fReturn"], "test.audit3.p02diff", "fReturn", headMod.Fns["fReturn"])
	reqTry := dctx.DiffFnRequiresVC("test.audit3.p02diff", "fTry", baseMod.Fns["fTry"], "test.audit3.p02diff", "fTry", headMod.Fns["fTry"])
	reqClean := dctx.DiffFnRequiresVC("test.audit3.p02diff", "fClean", baseMod.Fns["fClean"], "test.audit3.p02diff", "fClean", headMod.Fns["fClean"])
	pre := dctx.Preamble()

	if got := runZ3Query(t, z3Bin, pre, reqRet.VC.Script); got != "sat" {
		t.Errorf("P0-2 diff fReturn (x<100 -> x<5): expected sat (breaking), got %s\nScript:\n%s", got, reqRet.VC.Script)
	}
	if got := runZ3Query(t, z3Bin, pre, reqTry.VC.Script); got != "sat" {
		t.Errorf("P0-2 diff fTry (x<100 -> x<5): expected sat (breaking), got %s\nScript:\n%s", got, reqTry.VC.Script)
	}
	if got := runZ3Query(t, z3Bin, pre, reqClean.VC.Script); got != "unsat" {
		t.Errorf("P1 d15 diff fClean (unchanged): expected unsat, got %s\nScript:\n%s", got, reqClean.VC.Script)
	}
	if strings.Contains(reqClean.VC.Script, "cl_a") {
		t.Errorf("P1 d15: closure param symbol leaked into diff VC script:\n%s", reqClean.VC.Script)
	}
}

// -----------------------------------------------------------------------------
// Audit #3 P0-3 + Class-Wide Single-Eval: `+=` / `-=` and `mut` receiver / arg
// places MUST evaluate index expressions ONCE, matching interp/eval.go!
// -----------------------------------------------------------------------------

func TestAudit3P03CompoundAssignAndMutPlaceSingleEval(t *testing.T) {
	src := `module test.audit3.p03

pub struct Box {
    xs: List<Int32>,
}

fn bumpToOneRetFive(mut k: Int32) -> Int32
    requires k == 0
    ensures k == 1 && result == 5
{
    k = 1
    return 5
}

fn postIncZero(mut k: Int32) -> Int32
    requires k == 0
    ensures k == 1 && result == 0
{
    let oldK = k
    k = k + 1
    return oldK
}

fn addOne(mut x: Int32)
    requires x >= 0 && x <= 100
    ensures x == old(x) + 1
{
    x = x + 1
}

pub fn e01BadAssert() {
    let mut xs = [10, 15]
    let mut i = 0
    xs[i] += bumpToOneRetFive(mut i)
    assert xs[0] == 20
}

pub fn e01GoodAssert() {
    let mut xs = [10, 15]
    let mut i = 0
    xs[i] += bumpToOneRetFive(mut i)
    assert xs[0] == 15 && xs[1] == 15 && i == 1
}

pub fn c08BadAssert() {
    let mut xs = [10, 20]
    let mut i = 0
    xs[postIncZero(mut i)] += 1
    assert i == 2
}

pub fn c08GoodAssert() {
    let mut xs = [10, 20]
    let mut i = 0
    xs[postIncZero(mut i)] += 1
    assert i == 1 && xs[0] == 11 && xs[1] == 20
}

pub fn structListBadAssert() {
    let mut s = Box { xs: [10, 15] }
    let mut i = 0
    s.xs[i] += bumpToOneRetFive(mut i)
    assert s.xs[0] == 20
}

pub fn structListGoodAssert() {
    let mut s = Box { xs: [10, 15] }
    let mut i = 0
    s.xs[i] += bumpToOneRetFive(mut i)
    assert s.xs[0] == 15 && s.xs[1] == 15 && i == 1
}

pub fn subAssignBadAssert() {
    let mut xs = [10, 25]
    let mut i = 0
    xs[i] -= bumpToOneRetFive(mut i)
    assert xs[0] == 20
}

pub fn subAssignGoodAssert() {
    let mut xs = [10, 25]
    let mut i = 0
    xs[i] -= bumpToOneRetFive(mut i)
    assert xs[0] == 5 && xs[1] == 25 && i == 1
}

pub fn subAssignIdxBadAssert() {
    let mut xs = [10, 20]
    let mut i = 0
    xs[postIncZero(mut i)] -= 1
    assert i == 2
}

pub fn subAssignIdxGoodAssert() {
    let mut xs = [10, 20]
    let mut i = 0
    xs[postIncZero(mut i)] -= 1
    assert i == 1 && xs[0] == 9 && xs[1] == 20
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

	mustRefute := map[string]bool{
		"e01BadAssert":          false,
		"c08BadAssert":          false,
		"structListBadAssert":   false,
		"subAssignBadAssert":    false,
		"subAssignIdxBadAssert": false,
	}
	mustVerify := map[string]bool{
		"e01GoodAssert":          false,
		"c08GoodAssert":          false,
		"structListGoodAssert":   false,
		"subAssignGoodAssert":    false,
		"subAssignIdxGoodAssert": false,
	}

	for _, vc := range vprog.VCs {
		got := runZ3Query(t, z3Bin, vprog.Preamble, vc.Script)
		if _, isBad := mustRefute[vc.DeclName]; isBad {
			if vc.Kind == vir.VCAssert {
				if got == "sat" {
					mustRefute[vc.DeclName] = true
				} else {
					t.Errorf("P0-3 violated: %s (%s) MUST be sat (REFUTED), got %s\nScript:\n%s",
						vc.DeclName, vc.Kind, got, vc.Script)
				}
			}
			continue
		}
		if _, isGood := mustVerify[vc.DeclName]; isGood {
			if vc.Polarity == vir.VCPolarityUnsat && got != "unsat" {
				t.Errorf("P0-3: %s (%s) expected unsat (VERIFIED), got %s\nScript:\n%s",
					vc.DeclName, vc.Kind, got, vc.Script)
			}
			if vc.Kind == vir.VCAssert && got == "unsat" {
				mustVerify[vc.DeclName] = true
			}
		}
	}
	for name, seen := range mustRefute {
		if !seen {
			t.Errorf("P0-3: missing or unrefuted VC-ASSERT for %s", name)
		}
	}
	for name, seen := range mustVerify {
		if !seen {
			t.Errorf("P0-3: missing or unverified VC-ASSERT for %s", name)
		}
	}
}

// -----------------------------------------------------------------------------
// Audit #3 P1: `let`-block inside a quantifier body (both inside a contract
// helper AND directly in a contract clause) MUST close `__ul_*` inside the
// quantifier body and NEVER cause `solver_error`!
// -----------------------------------------------------------------------------

func TestAudit3P1QuantifierLetBlockNoLeak(t *testing.T) {
	src := `module test.audit3.p1

fn allShiftedPos(n: Int32) -> Bool
    requires n >= 0 && n <= 100
{
    return forall i in 0..<n => {
        let y = i + 1
        y > 0 && 100 / y > 0
    }
}

fn allElemsShiftedPos(xs: List<Int32>) -> Bool
    requires forall x in xs => x >= 0 && x <= 100
{
    return forall x in xs => {
        let y = x + 1
        y > 0
    }
}

pub fn useRangeHelper(n: Int32) -> Int32
    requires n >= 0 && n <= 100
    requires allShiftedPos(n)
    ensures allShiftedPos(result)
{
    return n
}

pub fn useCollHelper(xs: List<Int32>) -> List<Int32>
    requires forall x in xs => x >= 0 && x <= 100
    requires allElemsShiftedPos(xs)
    ensures allElemsShiftedPos(result)
{
    return xs
}

pub fn directQuantLetBlock(n: Int32) -> Int32
    requires n >= 0 && n <= 100
    requires forall i in 0..<n => {
        let y = i + 1
        y > 0
    }
    ensures forall i in 0..<result => {
        let z = i + 1
        z > 0
    }
{
    return n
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

	verifiedDecls := map[string]bool{
		"useRangeHelper":      false,
		"useCollHelper":       false,
		"directQuantLetBlock": false,
	}

	for _, vc := range vprog.VCs {
		// runZ3Query fails immediately on ANY Z3 solver_error (`unknown constant __ul_*`)!
		got := runZ3Query(t, z3Bin, vprog.Preamble, vc.Script)
		if vc.Polarity == vir.VCPolarityUnsat && got != "unsat" {
			t.Errorf("P1 quantifier let-block: %s (%s) expected unsat, got %s\nScript:\n%s",
				vc.DeclName, vc.Kind, got, vc.Script)
		}
		if vc.Kind == vir.VCEnsures && got == "unsat" {
			if _, tracked := verifiedDecls[vc.DeclName]; tracked {
				verifiedDecls[vc.DeclName] = true
			}
		}
	}
	for decl, seen := range verifiedDecls {
		if !seen {
			t.Errorf("P1 quantifier let-block: missing verified VC-ENSURES for %s", decl)
		}
	}

	// Self-diff in DiffContext MUST return unsat with ZERO solver_error!
	dctx := vir.BuildDiffContext(prog, prog)
	mod := prog.CanonicalModule("test.audit3.p1")
	for _, fnName := range []string{"useRangeHelper", "useCollHelper", "directQuantLetBlock"} {
		sig := mod.Fns[fnName]
		reqRes := dctx.DiffFnRequiresVC("test.audit3.p1", fnName, sig, "test.audit3.p1", fnName, sig)
		ensRes := dctx.DiffFnEnsuresVC("test.audit3.p1", fnName, sig, "test.audit3.p1", fnName, sig)
		pre := dctx.Preamble()
		if got := runZ3Query(t, z3Bin, pre, reqRes.VC.Script); got != "unsat" {
			t.Errorf("P1 diff %s requires: expected unsat, got %s\nScript:\n%s", fnName, got, reqRes.VC.Script)
		}
		if got := runZ3Query(t, z3Bin, pre, ensRes.VC.Script); got != "unsat" {
			t.Errorf("P1 diff %s ensures: expected unsat, got %s\nScript:\n%s", fnName, got, ensRes.VC.Script)
		}
	}
}
