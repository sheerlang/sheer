package vir_test

import (
	"strings"
	"testing"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/sir"
	"github.com/sheerlang/sheer/internal/vir"
)

// -----------------------------------------------------------------------------
// #G1 (L1): Strict Total Order Lowering via Injective Real Rank Embedding
// -----------------------------------------------------------------------------

func TestM3A_G1_GenericAndConcreteOrdTotalOrderZ3(t *testing.T) {
	z3Bin, ok := checkZ3(t)
	if !ok {
		t.Skip("z3 not found in PATH")
	}

	src := `module app.g1_ord

pub struct Pair {
    pub x: Int32,
    pub y: Int32,
}

pub enum Tag {
    Low,
    Mid,
    High,
}

pub fn minOrd<T: Ord>(a: T, b: T) -> T
    ensures result <= a && result <= b && (result == a || result == b)
{
    if a <= b {
        return a
    }
    return b
}

pub fn ordAxiomsGeneric<T: Ord>(a: T, b: T, c: T) -> Bool
    requires a <= b && b <= c
    ensures result == true
{
    assert a <= c
    assert !(a < a)
    assert a < b || a == b || a > b
    if a <= b && b <= a {
        assert a == b
    }
    return true
}

pub fn ordConcreteTypes(p1: Pair, p2: Pair, t1: Tag, t2: Tag, b1: Bool, b2: Bool) -> Pair
    ensures result == p1 || result == p2
{
    let mb = minOrd(a: b1, b: b2)
    assert mb == b1 || mb == b2
    let mt = minOrd(a: t1, b: t2)
    assert mt == t1 || mt == t2
    return minOrd(a: p1, b: p2)
}
`
	vp := assertAllVCsPassZ3(t, z3Bin, src)

	// Verify Real rank & inverse declarations appear in the preamble for BOTH
	// generic T: Ord and concrete Ord types (Bool, Tag, Pair).
	rankCount := 0
	invCount := 0
	for _, ln := range vp.Preamble {
		if strings.Contains(ln, "(declare-fun shr_ord_rank_") && strings.HasSuffix(ln, " Real)") {
			rankCount++
		}
		if strings.Contains(ln, "(declare-fun shr_ord_inv_") && strings.Contains(ln, "(Real)") {
			invCount++
		}
	}
	if rankCount < 4 || invCount < 4 {
		t.Fatalf("expected >= 4 shr_ord_rank_*/shr_ord_inv_* Real declarations (T, Bool, Tag, Pair) in preamble, got rank=%d inv=%d:\n%s",
			rankCount, invCount, strings.Join(vp.Preamble, "\n"))
	}

	// Verify L1 soundness lock-in: any VC-VACUITY containing shr_ord_rank_* has ExactForSat == false.
	foundOrdVac := false
	for _, vc := range vp.VCs {
		if vc.Kind == vir.VCVacuity && strings.Contains(vc.Script, "shr_ord_rank_") {
			foundOrdVac = true
			if vc.ExactForSat {
				t.Errorf("VC %s uses shr_ord_rank_* in VC-VACUITY but ExactForSat == true (want false)", vc.ID)
			}
		}
	}
	if !foundOrdVac {
		t.Fatalf("expected at least one VC-VACUITY mentioning shr_ord_rank_* (from ordAxiomsGeneric requires)")
	}
}

// -----------------------------------------------------------------------------
// #G2 (L2): Recursive & Mutually Recursive Float64 Equality SCCs
// -----------------------------------------------------------------------------

func TestM3A_G2_RecursiveFloat64EqualitySCCsZ3(t *testing.T) {
	z3Bin, ok := checkZ3(t)
	if !ok {
		t.Skip("z3 not found in PATH")
	}

	src := `module app.g2_rec_eq

pub enum Expr {
    Num(Float64),
    Add(Expr, Expr),
}

pub enum NodeA {
    LeafA(Float64),
    ToB(NodeB),
}

pub enum NodeB {
    LeafB(Int32),
    ToA(NodeA),
}

pub fn sameExpr(x: Float64) -> Bool
    requires !x.isNaN()
    ensures result == true
{
    let e1 = Expr.Add(Expr.Num(x), Expr.Num(1.0))
    let e2 = Expr.Add(Expr.Num(x), Expr.Num(1.0))
    return e1 == e2
}

pub fn sameMutual(x: Float64) -> Bool
    requires !x.isNaN()
    ensures result == true
{
    let a1 = NodeA.ToB(NodeB.ToA(NodeA.LeafA(x)))
    let a2 = NodeA.ToB(NodeB.ToA(NodeA.LeafA(x)))
    return a1 == a2
}

pub fn reqWithRecEq(a: Expr, b: Expr) -> Bool
    requires a == b
    ensures result == true
{
    return a == b
}
`
	vp := assertAllVCsPassZ3(t, z3Bin, src)

	hasDefFunRec := false
	hasDefFunsRec := false
	for _, ln := range vp.Preamble {
		if strings.HasPrefix(ln, "(define-fun-rec shr_eq_") {
			hasDefFunRec = true
		}
		if strings.HasPrefix(ln, "(define-funs-rec ((shr_eq_") {
			hasDefFunsRec = true
		}
	}
	if !hasDefFunRec {
		t.Errorf("expected (define-fun-rec shr_eq_...) for self-recursive Expr in preamble:\n%s", strings.Join(vp.Preamble, "\n"))
	}
	if !hasDefFunsRec {
		t.Errorf("expected (define-funs-rec ((shr_eq_...))) for mutually recursive NodeA/NodeB in preamble:\n%s", strings.Join(vp.Preamble, "\n"))
	}

	// Verify L2 lock-in: recursive shr_eq_* marks VC-VACUITY as ExactForSat == false.
	foundRecVac := false
	for _, vc := range vp.VCs {
		if vc.Kind == vir.VCVacuity && vc.DeclName == "reqWithRecEq" {
			foundRecVac = true
			if vc.ExactForSat {
				t.Errorf("VC %s uses recursive shr_eq_* in VC-VACUITY but ExactForSat == true (want false)", vc.ID)
			}
		}
	}
	if !foundRecVac {
		t.Fatalf("expected VC-VACUITY for reqWithRecEq")
	}
}

// -----------------------------------------------------------------------------
// #G5 (B5): Bytes.byteAt / Bytes.get Byte-Range (0..255) Ground Lemma
// -----------------------------------------------------------------------------

func TestM3A_G5_BytesByteAtAndGetRangeLemmaZ3(t *testing.T) {
	z3Bin, ok := checkZ3(t)
	if !ok {
		t.Skip("z3 not found in PATH")
	}

	src := `module app.g5_bytes

pub fn hiNibble(b: Bytes, i: Int32) -> Int32
    requires i >= 0 && i < b.len()
    ensures result >= 48 && result <= 63
{
    return b.byteAt(i) / 16 + 48
}

pub fn loNibbleViaGet(b: Bytes, i: Int32) -> Int32
    requires i >= 0 && i < b.len()
    ensures result >= 0 && result <= 15
{
    match b.get(i) {
        Some(v) => { return v % 16 },
        None => { return 0 },
    }
}

pub fn hiNibbleFromStringBytes(s: String, i: Int32) -> Int32
    requires i >= 0 && i < s.len()
    ensures result >= 48 && result <= 63
{
    let b = s.toBytes()
    return b.byteAt(i) / 16 + 48
}
`
	assertAllVCsPassZ3(t, z3Bin, src)
}

// -----------------------------------------------------------------------------
// #G3 (B7): LowerOptions.ContractsOnly (No Loop Unfolding, Anti-Vacuity Checked)
// -----------------------------------------------------------------------------

func TestM3A_G3_ContractsOnlyLoweringAndAntiVacuityZ3(t *testing.T) {
	z3Bin, ok := checkZ3(t)
	if !ok {
		t.Skip("z3 not found in PATH")
	}

	t.Run("zero_contracts_emits_zero_vcs", func(t *testing.T) {
		src := `module app.g3_empty

pub fn loopHelper(n: Int32) -> Int32 {
    let mut i: Int32 = 0
    let mut acc: Int32 = 0
    while i < n {
        acc = acc + 1
        i = i + 1
    }
    return acc
}
`
		prog := checkSingle(t, src)
		vp := vir.Lower(prog, vir.LowerOptions{ContractsOnly: true})
		if cst.HasErrors(vp.Diagnostics) {
			t.Fatalf("expected 0 diagnostics, got: %v", vp.Diagnostics)
		}
		if len(vp.VCs) != 0 {
			t.Fatalf("expected 0 VCs for module with 0 contracts/consts/where under ContractsOnly, got %d", len(vp.VCs))
		}
	})

	t.Run("loop_function_contracts_checked_without_body_unfolding", func(t *testing.T) {
		src := `module app.g3_loop

const LIMIT: Int32 = 100 / 2

pub type Pos(Int32) where value > 0

pub fn sumUp(n: Int32) -> Int32
    requires n >= 0 && n <= LIMIT
    ensures result >= 0
    ensures (n == 0) implies result == 0
{
    let mut i: Int32 = 0
    let mut acc: Int32 = 0
    while i < n {
        acc = acc + i
        i = i + 1
    }
    return acc
}
`
		prog := checkSingle(t, src)
		vp := vir.Lower(prog, vir.LowerOptions{ContractsOnly: true})
		if cst.HasErrors(vp.Diagnostics) {
			t.Fatalf("expected 0 diagnostics under ContractsOnly, got: %v", vp.Diagnostics)
		}
		if len(vp.VCs) == 0 {
			t.Fatalf("expected const + type where + requires/ensures vacuity VCs under ContractsOnly")
		}
		// Must NOT emit loop-body or VC-ENSURES VCs under ContractsOnly.
		for _, vc := range vp.VCs {
			if vc.Kind == vir.VCEnsures || vc.Kind == vir.VCLoopInvInit || vc.Kind == vir.VCLoopInvStep {
				t.Errorf("ContractsOnly must not unfold function/loop bodies, but emitted %s (%s)", vc.ID, vc.Kind)
			}
		}
		scripts := make([]string, len(vp.VCs))
		for i, vc := range vp.VCs {
			scripts[i] = vc.Script
		}
		res := runZ3Batch(t, z3Bin, vp.Preamble, scripts)
		for i, vc := range vp.VCs {
			want := "unsat"
			if vc.Polarity == vir.VCPolaritySat {
				want = "sat"
			}
			if res[i] != want {
				t.Errorf("VC %s (%s): got %q, want %q\n%s", vc.ID, vc.Kind, res[i], want, vc.Script)
			}
		}
	})

	t.Run("catches_vacuous_implies_false_in_ensures", func(t *testing.T) {
		src := `module app.g3_vacuous

pub fn badContract(x: Int32) -> Int32
    ensures (x >= 0) implies false
{
    let mut i: Int32 = 0
    while i < x {
        i = i + 1
    }
    return i
}
`
		prog := checkSingle(t, src)
		vp := vir.Lower(prog, vir.LowerOptions{ContractsOnly: true})
		if cst.HasErrors(vp.Diagnostics) {
			t.Fatalf("unexpected VIR diagnostics: %v", vp.Diagnostics)
		}
		scripts := make([]string, len(vp.VCs))
		for i, vc := range vp.VCs {
			scripts[i] = vc.Script
		}
		res := runZ3Batch(t, z3Bin, vp.Preamble, scripts)
		caughtVacuous := false
		for i, vc := range vp.VCs {
			if vc.Kind == vir.VCVacuity && vc.Polarity == vir.VCPolaritySat && res[i] == "unsat" {
				caughtVacuous = true
				break
			}
		}
		if !caughtVacuous {
			t.Fatalf("expected ContractsOnly anti-vacuity to catch `ensures (x >= 0) implies false` as unsat, got: %v", res)
		}
	})

	t.Run("LowerStdModule_ContractsOnly_on_std_math", func(t *testing.T) {
		prog := sir.CheckFiles(nil, nil, sir.CheckOptions{})
		if cst.HasErrors(prog.Diagnostics) {
			t.Fatalf("SIR check of embedded std failed: %v", prog.Diagnostics)
		}
		mathMod := prog.CanonicalModule("std.math")
		if mathMod == nil {
			t.Fatalf("missing embedded std.math")
		}
		vp := vir.LowerStdModule(prog, mathMod, vir.LowerOptions{ContractsOnly: true})
		if cst.HasErrors(vp.Diagnostics) {
			t.Fatalf("LowerStdModule(std.math, ContractsOnly: true) failed: %v", vp.Diagnostics)
		}
		if len(vp.VCs) == 0 {
			t.Fatalf("expected contract VCs from std.math under ContractsOnly")
		}
		for _, vc := range vp.VCs {
			if vc.Kind == vir.VCEnsures {
				t.Errorf("LowerStdModule with ContractsOnly must not emit VC-ENSURES, got %s", vc.ID)
			}
		}
	})
}

// -----------------------------------------------------------------------------
// B1: Generic Value Methods & Associated Constructors on Generic Structs in VIR
// -----------------------------------------------------------------------------

func TestM3A_B1_GenericValueMethodOnGenericStructZ3(t *testing.T) {
	z3Bin, ok := checkZ3(t)
	if !ok {
		t.Skip("z3 not found in PATH")
	}

	src := `module app.b1_generic_method

pub struct Boxed<T> {
    items: List<T>,
}

pub fn Boxed.new<T>() -> Boxed<T>
    ensures result.items.len() == 0
{
    return Boxed { items: List.new() }
}

pub fn pushItem<T>(mut self: Boxed<T>, item: T) -> Unit
    requires self.items.len() < 2147483647
    ensures self.items.len() == old(self.items.len()) + 1
{
    self.items.push(item)
    return
}

pub fn count<T>(self: Boxed<T>) -> Int32
    ensures result == self.items.len()
{
    return self.items.len()
}

pub fn useBoxed() -> Int32
    ensures result == 2
{
    let mut b: Boxed<Int32> = Boxed.new()
    b.pushItem(10)
    b.pushItem(20)
    return b.count()
}
`
	assertAllVCsPassZ3(t, z3Bin, src)
}

func TestM3A_ByteRegexVacuityCappedRetryZ3(t *testing.T) {
	z3Bin, ok := checkZ3(t)
	if !ok {
		t.Skip("z3 not found in PATH")
	}

	// Satisfiable Result<Bytes, String> contract: must have ExactForSat==true,
	// ExactUnderCap==true, non-empty CappedRetryScript, and pass via CappedRetryScript.
	satSrc := `module app.byte_regex_vacuity_sat

pub fn encodeScalarMock(cp: Int32) -> Result<Bytes, String>
    ensures ((cp >= 0 && cp <= 55295) || (cp >= 57344 && cp <= 1114111)) implies
        match result {
            Ok(b) => b.len() >= 1 && b.len() <= 4,
            Err(_) => false,
        }
    ensures !((cp >= 0 && cp <= 55295) || (cp >= 57344 && cp <= 1114111)) implies
        match result {
            Ok(_) => false,
            Err(_) => true,
        }
{
    return Err("mock")
}
`
	prog := checkSingle(t, satSrc)
	vp := vir.Lower(prog, vir.LowerOptions{ContractsOnly: true})
	if cst.HasErrors(vp.Diagnostics) {
		t.Fatalf("unexpected diagnostics: %v", vp.Diagnostics)
	}
	foundSatVac := false
	for _, vc := range vp.VCs {
		if vc.Kind == vir.VCVacuity && vc.DeclName == "encodeScalarMock" {
			foundSatVac = true
			if !vc.ExactForSat || !vc.ExactUnderCap || vc.CappedRetryScript == "" {
				t.Fatalf("expected ExactForSat=true, ExactUnderCap=true, non-empty CappedRetryScript for %s", vc.ID)
			}
			got := runZ3Query(t, z3Bin, vp.Preamble, vc.CappedRetryScript)
			if got != "sat" {
				t.Fatalf("expected CappedRetryScript sat for %s, got %q", vc.ID, got)
			}
		}
	}
	if !foundSatVac {
		t.Fatalf("expected VC-VACUITY for encodeScalarMock")
	}

	// Contradictory Result<Bytes, String> contract: unconstrained script MUST be unsat.
	unsatSrc := `module app.byte_regex_vacuity_unsat

pub fn impossibleBytes(x: Int32) -> Result<Bytes, String>
    ensures match result {
        Ok(b) => b.len() < 0,
        Err(_) => false,
    }
{
    return Err("impossible")
}
`
	uprog := checkSingle(t, unsatSrc)
	uvp := vir.Lower(uprog, vir.LowerOptions{ContractsOnly: true})
	if cst.HasErrors(uvp.Diagnostics) {
		t.Fatalf("unexpected diagnostics: %v", uvp.Diagnostics)
	}
	foundUnsatVac := false
	for _, vc := range uvp.VCs {
		if vc.Kind == vir.VCVacuity && vc.DeclName == "impossibleBytes" {
			foundUnsatVac = true
			if !vc.ExactForSat {
				t.Fatalf("expected ExactForSat=true for %s", vc.ID)
			}
			got := runZ3Query(t, z3Bin, uvp.Preamble, vc.Script)
			if got != "unsat" {
				t.Fatalf("expected unsat for contradictory %s, got %q", vc.ID, got)
			}
		}
	}
	if !foundUnsatVac {
		t.Fatalf("expected VC-VACUITY for impossibleBytes")
	}
}
