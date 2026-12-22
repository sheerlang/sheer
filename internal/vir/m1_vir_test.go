package vir_test

import (
	"math"
	"strings"
	"testing"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/sir"
	"github.com/sheerlang/sheer/internal/vir"
)

func checkSingleAllowErrs(src string) *sir.Program {
	return sir.CheckSingleSource("test.sheer", src, "", false, sir.CheckOptions{})
}

func assertAllVCsPassZ3(t *testing.T, z3Bin string, src string) *vir.Program {
	t.Helper()
	prog := checkSingle(t, src)
	vp := vir.Lower(prog, vir.LowerOptions{})
	if cst.HasErrors(vp.Diagnostics) {
		t.Fatalf("unexpected VIR diagnostics: %v", vp.Diagnostics)
	}
	if len(vp.VCs) == 0 {
		t.Fatalf("expected at least one VC")
	}
	// Opus B4 invariant: NEVER emit int2bv or fp.to_ieee_bv in preamble or VCs.
	for _, ln := range vp.Preamble {
		if strings.Contains(ln, "int2bv") || strings.Contains(ln, "fp.to_ieee_bv") {
			t.Fatalf("forbidden bitvector conversion in preamble: %s", ln)
		}
	}
	scripts := make([]string, len(vp.VCs))
	for i, vc := range vp.VCs {
		if strings.Contains(vc.Script, "int2bv") || strings.Contains(vc.Script, "fp.to_ieee_bv") {
			t.Fatalf("forbidden bitvector conversion in VC %s:\n%s", vc.ID, vc.Script)
		}
		scripts[i] = vc.Script
	}
	res := runZ3Batch(t, z3Bin, vp.Preamble, scripts)
	for i, vc := range vp.VCs {
		want := "unsat"
		if vc.Polarity == vir.VCPolaritySat {
			want = "sat"
		}
		got := res[i]
		if vc.Polarity == vir.VCPolaritySat && got == "unknown" && vc.ExactUnderCap && vc.CappedRetryScript != "" {
			got = runZ3Query(t, z3Bin, vp.Preamble, vc.CappedRetryScript)
		}
		if got != want {
			t.Errorf("VC %s (%s, %s): got %q, want %q\n--- SCRIPT ---\n%s",
				vc.ID, vc.Kind, vc.Message, got, want, vc.Script)
		}
	}
	return vp
}

func assertKindRefutedZ3(t *testing.T, z3Bin string, src string, wantKind vir.VCKind) {
	t.Helper()
	prog := checkSingle(t, src)
	vp := vir.Lower(prog, vir.LowerOptions{})
	if cst.HasErrors(vp.Diagnostics) {
		t.Fatalf("unexpected VIR diagnostics: %v", vp.Diagnostics)
	}
	scripts := make([]string, len(vp.VCs))
	for i, vc := range vp.VCs {
		scripts[i] = vc.Script
	}
	res := runZ3Batch(t, z3Bin, vp.Preamble, scripts)
	foundRefuted := false
	for i, vc := range vp.VCs {
		if vc.Kind == wantKind && vc.Polarity == vir.VCPolarityUnsat && res[i] == "sat" {
			foundRefuted = true
			break
		}
	}
	if !foundRefuted {
		var summary strings.Builder
		for i, vc := range vp.VCs {
			summary.WriteString(vc.ID + " (" + string(vc.Kind) + ") => " + res[i] + "\n")
		}
		t.Fatalf("expected VC of kind %s to be REFUTED (sat), got:\n%s", wantKind, summary.String())
	}
}

// -----------------------------------------------------------------------------
// Opus B1: Int32.truncFrom re-centered Euclidean mod + M1 literals & exact ops
// -----------------------------------------------------------------------------

func TestM1_OpusB1_TruncFromAndExactLinearOps(t *testing.T) {
	z3Bin, ok := checkZ3(t)
	if !ok {
		t.Skip("z3 not found in PATH")
	}

	src := `module app.b1

pub fn truncConstAndSym(v: Int64) -> Int32
    requires v == -1
    ensures result == -1
{
    assert Int32.truncFrom(-1) == -1
    assert Int32.truncFrom(0x8000_0000) == -2147483648
    assert Int32.truncFrom(0x7FFF_FFFF) == 2147483647
    assert Int32.truncFrom(0x1_0000_0000) == 0
    return Int32.truncFrom(v)
}

pub fn truncSignBitSym(v: Int64) -> Int32
    requires v == 0x8000_0000
    ensures result == -2147483648
{
    return Int32.truncFrom(v)
}

pub fn exactConversionsAndWrap(a: Int32, b: Int32, x64: Int64) -> Int64
    ensures result == -1
{
    assert Int64.fromInt32(-1) == -1
    assert Int64.fromInt32Unsigned(-1) == 0xFFFF_FFFF
    assert Int64.fromInt32Unsigned(-2147483648) == 0x8000_0000
    assert Int64.fromHiLo(hi: -1, lo: -1) == -1
    assert Int64.fromHiLo(hi: -2147483648, lo: 0) == -9223372036854775808
    assert a.bitNot().bitNot() == a
    assert (2147483647).wrappingAdd(1) == -2147483648
    assert (-2147483648).wrappingSub(1) == 2147483647
    assert a.wrappingAdd(0) == a
    assert a.wrappingSub(0) == a
    assert b.wrappingAdd(a) == a.wrappingAdd(b)
    assert Int32.tryFrom(0x8000_0000).isNone()
    assert Int32.tryFrom(42) == Some(42)
    assert 0b1010_0101 == 0xA5
    match x64 {
        -9223372036854775808 => { assert x64 < 0 },
        0x10 => { assert x64 == 16 },
        _ => (),
    }
    return Int64.fromHiLo(hi: -1, lo: -1)
}
`
	assertAllVCsPassZ3(t, z3Bin, src)
}

// -----------------------------------------------------------------------------
// Opus B2: Safe String.fromUtf8 (NO shr_utf8_valid leakage on Bytes!)
// -----------------------------------------------------------------------------

func TestM1_OpusB2_FromUtf8Soundness(t *testing.T) {
	z3Bin, ok := checkZ3(t)
	if !ok {
		t.Skip("z3 not found in PATH")
	}

	// 1. Valid UTF-8 round-trip for arbitrary String s MUST verify,
	//    and concrete invalid UTF-8 [0xFF] isErr() MUST verify!
	goodSrc := `module app.b2good

pub fn roundTrip(s: String) -> Result<String, String>
    ensures result == Ok(s)
{
    return String.fromUtf8(s.toBytes())
}

pub fn invalidBytesIsErr() -> Bool
    ensures result == true
{
    match Bytes.fromList([0xFF]) {
        Ok(b) => return String.fromUtf8(b).isErr(),
        Err(_) => return false,
    }
}

pub fn unicodeEscapeLen() -> Int32
    ensures result == 4
{
    let emoji = "\u{1F600}"
    assert String.fromUtf8(emoji.toBytes()) == Ok(emoji)
    return emoji.len()
}
`
	assertAllVCsPassZ3(t, z3Bin, goodSrc)

	// 2. Concrete invalid UTF-8 [0xFF]: String.fromUtf8(b).isOk() MUST BE REFUTED!
	badConcreteSrc := `module app.b2bad1

pub fn badUtf8Concrete() -> Bool
    ensures result == true
{
    match Bytes.fromList([0xFF]) {
        Ok(b) => return String.fromUtf8(b).isOk(),
        Err(_) => return false,
    }
}
`
	assertKindRefutedZ3(t, z3Bin, badConcreteSrc, vir.VCEnsures)

	// 3. Symbolic Bytes parameter: String.fromUtf8(b).isOk() MUST BE REFUTED!
	badSymSrc := `module app.b2bad2

pub fn badUtf8Symbolic(b: Bytes) -> Bool
    ensures result == true
{
    return String.fromUtf8(b).isOk()
}
`
	assertKindRefutedZ3(t, z3Bin, badSymSrc, vir.VCEnsures)
}

// -----------------------------------------------------------------------------
// Opus B3: String.split, String.replace, String.slice, endsWith, indexOf
// -----------------------------------------------------------------------------

func TestM1_OpusB3_StringMethods(t *testing.T) {
	z3Bin, ok := checkZ3(t)
	if !ok {
		t.Skip("z3 not found in PATH")
	}

	goodSrc := `module app.b3good

pub fn stringOps(s: String, sep: String) -> String
    requires s.len() < 1000000
    requires sep.len() > 0
    ensures result == "bonono"
{
    assert "hello".endsWith("lo")
    assert !"hello".endsWith("he")
    assert "hello".indexOf("ll") == Some(2)
    assert "hello".indexOf("zz").isNone()
    assert "hello".byteAt(0) == 104
    assert "hello".getByte(1) == Some(101)
    assert "hello".getByte(99).isNone()
    assert "hello".slice(1..<4) == "ell"
    assert "é".slice(0..<2) == "é"
    let parts = s.split(sep)
    assert parts.len() >= 1
    if !s.contains(sep) {
        assert parts == [s]
    }
    let r = "banana".replace(old: "a", new: "o")
    assert r == "bonono"
    return r
}
`
	assertAllVCsPassZ3(t, z3Bin, goodSrc)

	// String.split("") MUST be refuted by VC-AORTE-BOUNDS!
	badSplitSrc := `module app.b3badsplit

pub fn badSplit(s: String) -> List<String> {
    return s.split("")
}
`
	assertKindRefutedZ3(t, z3Bin, badSplitSrc, vir.VCAORTEBounds)

	// String.replace(old: "", new: "x") MUST be refuted by VC-AORTE-BOUNDS!
	badReplaceSrc := `module app.b3badreplace

pub fn badReplace(s: String) -> String {
    return s.replace(old: "", new: "x")
}
`
	assertKindRefutedZ3(t, z3Bin, badReplaceSrc, vir.VCAORTEBounds)

	// String.slice mid-UTF-8 codepoint MUST be refuted by VC-AORTE-BOUNDS!
	badSliceSrc := `module app.b3badslice

pub fn badUtf8Slice() -> String {
    return "é".slice(0..<1)
}
`
	assertKindRefutedZ3(t, z3Bin, badSliceSrc, vir.VCAORTEBounds)
}

// -----------------------------------------------------------------------------
// Opus B4: Strictly Allowlisted UFs + Guarded Ground Lemmas + Unsound Refutations
// -----------------------------------------------------------------------------

func TestM1_OpusB4_BitwiseAndNumericSoundness(t *testing.T) {
	z3Bin, ok := checkZ3(t)
	if !ok {
		t.Skip("z3 not found in PATH")
	}

	goodSrc := `module app.b4good

pub fn soundBitwise(x: Int32, y: Int32, k: Int32, a: Int64, b: Int64) -> Int32
    requires k >= 1 && k < 32
    requires a >= 0
    ensures result >= 0 && result <= 255
{
    let masked = x.bitAnd(255)
    assert masked >= 0 && masked <= 255
    assert x.shrU(1) >= 0
    assert x.shrU(k) >= 0
    assert x.bitXor(x) == 0
    assert x.bitOr(0) == x
    assert x.bitAnd(-1) == x
    assert x.wrappingMul(1) == x
    assert x.wrappingMul(0) == 0
    assert x.bitAnd(y) == y.bitAnd(x)
    let hi = a.mulHiU(b)
    assert hi >= 0 && hi <= a
    assert a.mulHiU(1) == 0
    assert Int64.fromHiLo(hi: -1, lo: -1) == -1
    assert (42).toFloat64() == 42.0
    assert x.toFloat64().isFinite()
    assert !a.toFloat64().isNaN()
    assert a.toFloat64().isFinite()
    return masked
}
`
	assertAllVCsPassZ3(t, z3Bin, goodSrc)

	// Unsound claim 1: x >= 0 => x.shl(1) >= x MUST BE REFUTED!
	unsoundShl := `module app.b4unsound1

pub fn badShl(x: Int32) -> Int32
    requires x >= 0
    ensures result >= x
{
    return x.shl(1)
}
`
	assertKindRefutedZ3(t, z3Bin, unsoundShl, vir.VCEnsures)

	// Unsound claim 2: x.bitOr(y) >= x with negative y MUST BE REFUTED!
	unsoundOr := `module app.b4unsound2

pub fn badBitOr(x: Int32, y: Int32) -> Int32
    requires x >= 0 && y < 0
    ensures result >= x
{
    return x.bitOr(y)
}
`
	assertKindRefutedZ3(t, z3Bin, unsoundOr, vir.VCEnsures)

	// Unsound claim 3: a < 0 && b < 0 => a.mulHiU(b) < 0 MUST BE REFUTED!
	unsoundMulHi := `module app.b4unsound3

pub fn badMulHi(a: Int64, b: Int64) -> Int64
    requires a < 0 && b < 0
    ensures result < 0
{
    return a.mulHiU(b)
}
`
	assertKindRefutedZ3(t, z3Bin, unsoundMulHi, vir.VCEnsures)

	// Unsound claim 4: x >= 0 => x.rotl(1) >= 0 MUST BE REFUTED (no sign lemma on rotl)!
	unsoundRotl := `module app.b4unsound4

pub fn badRotl(x: Int32) -> Int32
    requires x >= 0
    ensures result >= 0
{
    return x.rotl(1)
}
`
	assertKindRefutedZ3(t, z3Bin, unsoundRotl, vir.VCEnsures)

	// Shift count out of bounds MUST be refuted by VC-AORTE-BOUNDS!
	badShiftBounds := `module app.b4badshift

pub fn badShift(x: Int32) -> Int32 {
    return x.shl(32)
}
`
	assertKindRefutedZ3(t, z3Bin, badShiftBounds, vir.VCAORTEBounds)
}

// -----------------------------------------------------------------------------
// Opus B5: Float64.toBits / fromBits Round-Trip & NaN Canonicalization
// -----------------------------------------------------------------------------

func TestM1_OpusB5_Float64BitsAndClassification(t *testing.T) {
	z3Bin, ok := checkZ3(t)
	if !ok {
		t.Skip("z3 not found in PATH")
	}

	src := `module app.b5

pub fn checkFloatBits(x: Float64, b: Int64) -> Int64
    ensures result == 0x7FF8_0000_0000_0000
{
    if x.isNaN() {
        assert x.toBits() == 0x7FF8_0000_0000_0000
        assert !x.isFinite()
        assert !x.isInfinite()
    } else {
        assert Float64.fromBits(x.toBits()) == x
        if x.isInfinite() {
            assert !x.isFinite()
        } else {
            assert x.isFinite()
        }
    }
    assert Float64.fromBits(x.toBits()).toBits() == x.toBits()
    assert Float64.fromBits(0x7FF0_0000_0000_0001).isNaN()
    assert Float64.fromBits(0x7FF0_0000_0000_0001).toBits() == 0x7FF8_0000_0000_0000
    assert Float64.fromBits(-1).isNaN()
    assert Float64.fromBits(-1).toBits() == 0x7FF8_0000_0000_0000
    assert Float64.fromBits(0x7FF0_0000_0000_0000).isInfinite()
    assert Float64.fromBits(0) == 0.0
    if b == 0x7FF0_0000_0000_0001 {
        assert Float64.fromBits(b).toBits() == 0x7FF8_0000_0000_0000
    }
    return Float64.fromBits(0x7FF0_0000_0000_0001).toBits()
}
`
	assertAllVCsPassZ3(t, z3Bin, src)
}

// -----------------------------------------------------------------------------
// Opus L4: SIR LFP Inhabitation vs VIR FinalizeInhabitation Parity (`Rose`)
// -----------------------------------------------------------------------------

func TestM1_OpusL4_InhabitationParity(t *testing.T) {
	z3Bin, ok := checkZ3(t)
	if !ok {
		t.Skip("z3 not found in PATH")
	}

	// 1. Container-grounded recursive struct `Rose { kids: List<Rose> }` is INHABITED in SIR,
	//    gets mk_bottom_<ID> in VIR FinalizeInhabitation, and is satisfiable (non-vacuous) in Z3!
	roseSrc := `module app.l4rose

pub struct Rose {
    pub val: Int32,
    pub kids: List<Rose>,
}

pub fn makeLeaf(v: Int32) -> Rose
    requires v >= 0
    ensures result.val == v && result.kids.isEmpty()
{
    return Rose { val: v, kids: List.new() }
}

pub fn acceptRose(r: Rose) -> Int32
    requires r.val >= 0
    ensures result >= 0
{
    return r.val
}
`
	vp := assertAllVCsPassZ3(t, z3Bin, roseSrc)
	foundRoseBottom := false
	for _, e := range vp.Registry.Entries() {
		if e.Name == "Rose" && e.NeedsBottom && strings.HasPrefix(e.BottomCtor, "mk_bottom_") {
			foundRoseBottom = true
			break
		}
	}
	if !foundRoseBottom {
		t.Fatalf("expected VIR TypeRegistry.FinalizeInhabitation to mark Rose NeedsBottom=true with mk_bottom_<ID>")
	}

	// 2. Truly uninhabited enum/struct cycle is rejected by SIR with SHR-TYPE-UNINHABITED!
	uninhabSrc := `module app.l4bad

pub enum Void {
    Wrap(Void),
}
`
	badProg := checkSingleAllowErrs(uninhabSrc)
	if !hasDiagCode(badProg.Diagnostics, "SHR-TYPE-UNINHABITED") {
		t.Fatalf("expected SHR-TYPE-UNINHABITED for Void enum, got: %v", badProg.Diagnostics)
	}
}

// -----------------------------------------------------------------------------
// Opus L6 & Containers, Option/Result, Map.keys/values/entries & for/forall Map
// -----------------------------------------------------------------------------

func TestM1_ContainersOptionResultAndMapEntry(t *testing.T) {
	z3Bin, ok := checkZ3(t)
	if !ok {
		t.Skip("z3 not found in PATH")
	}

	src := `module app.containers

pub fn testBytesAndList() -> Int32
    ensures result == 3
{
    let mut b = Bytes.withCapacity(16)
    assert b.isEmpty()
    b.push(65)
    b.push(66)
    assert b.len() == 2
    assert b.byteAt(0) == 65
    assert b.get(1) == Some(66)
    assert b.get(5).isNone()
    let b2 = Bytes.new()
    b.append(b2)
    let b3 = b.concat(b2)
    assert b3.len() == 2

    let mut xs: List<Int32> = [1, 2]
    xs.append([3])
    assert xs.len() == 3
    let last = xs.pop()
    assert last == Some(3)
    assert xs.len() == 2
    let combined = xs.concat([9])
    assert combined.len() == 3
    xs.clear()
    assert xs.isEmpty()
    let emptyPop = xs.pop()
    assert emptyPop.isNone()
    return combined.len()
}

pub fn testOptionAndResult(o: Option<Int32>, r: Result<Int32, String>) -> Int32
    ensures result >= 0 || result < 0
{
    assert o.isSome() == !o.isNone()
    assert r.isOk() == !r.isErr()
    assert Some(7).unwrapOr(0) == 7
    let noneOpt: Option<Int32> = None
    assert noneOpt.unwrapOr(9) == 9
    let okRes: Result<Int32, String> = Ok(5)
    let errRes: Result<Int32, String> = Err("bad")
    assert okRes.ok() == Some(5)
    assert okRes.err().isNone()
    assert errRes.ok().isNone()
    assert errRes.err() == Some("bad")
    assert okRes.unwrapOr(0) == 5
    assert errRes.unwrapOr(42) == 42
    return r.unwrapOr(o.unwrapOr(0))
}

pub fn testMapLoopsAndQuantifiers(m: Map<String, Int32>) -> Int32
    requires forall entry in m => entry.value >= 0 && entry.value <= 100
    requires m.len() <= 100
    ensures result >= 0
{
    assert m.keys().len() == m.len()
    assert m.values().len() == m.len()
    assert m.entries().len() == m.len()
    let mut m2: Map<String, Int32> = Map.new()
    m2.insert(key: "a", value: 10)
    assert m2.entries().len() == 1
    let mut sum: Int32 = 0
    for entry in m
        invariant sum >= 0 && sum <= 10000
    {
        if sum <= 9900 {
            sum += entry.value
        }
    }
    return sum
}
`
	assertAllVCsPassZ3(t, z3Bin, src)

	// Bytes.withCapacity > 64MiB MUST be refuted by VC-AORTE-BOUNDS!
	badCapSrc := `module app.badcap

pub fn badCap() -> Bytes {
    return Bytes.withCapacity(67108865)
}
`
	assertKindRefutedZ3(t, z3Bin, badCapSrc, vir.VCAORTEBounds)

	// Bytes.push(256) MUST be refuted by VC-AORTE-BOUNDS!
	badPushSrc := `module app.badpush

pub fn badPush() -> Bytes {
    let mut b = Bytes.new()
    b.push(256)
    return b
}
`
	assertKindRefutedZ3(t, z3Bin, badPushSrc, vir.VCAORTEBounds)

	// List.concat without length bound MUST be refuted by VC-AORTE-OVERFLOW!
	badConcatSrc := `module app.badconcat

pub fn badConcat(a: List<Int32>, b: List<Int32>) -> List<Int32> {
    return a.concat(b)
}
`
	assertKindRefutedZ3(t, z3Bin, badConcatSrc, vir.VCAORTEOverflow)
}

// -----------------------------------------------------------------------------
// Unit tests for Fold on M1 UFs
// -----------------------------------------------------------------------------

func TestM1_FoldConcreteUFs(t *testing.T) {
	// shr_trunc_i64_to_i32
	if got := vir.Fold(vir.CallExpr("shr_trunc_i64_to_i32", sir.TypeInt32, vir.IntExpr(-1))); got.Kind != vir.ExprInt || got.IntVal.Int64() != -1 {
		t.Fatalf("trunc(-1) = %v, want -1", got)
	}
	if got := vir.Fold(vir.CallExpr("shr_trunc_i64_to_i32", sir.TypeInt32, vir.IntExpr(0x80000000))); got.Kind != vir.ExprInt || got.IntVal.Int64() != math.MinInt32 {
		t.Fatalf("trunc(0x80000000) = %v, want MinInt32", got)
	}
	// shr_utf8_valid
	if got := vir.Fold(vir.CallExpr("shr_utf8_valid", sir.TypeBool, vir.StringExpr("\xff"))); got.Kind != vir.ExprBool || got.BoolVal {
		t.Fatalf("utf8_valid(0xFF) = %v, want false", got)
	}
	if got := vir.Fold(vir.CallExpr("shr_utf8_valid", sir.TypeBool, vir.StringExpr("hello"))); got.Kind != vir.ExprBool || !got.BoolVal {
		t.Fatalf("utf8_valid(hello) = %v, want true", got)
	}
	// shr_f64_from_bits / shr_f64_to_bits NaN canonicalization
	nanBits := int64(0x7FF0000000000001)
	folded := vir.Fold(vir.CallExpr("shr_f64_to_bits", sir.TypeInt64, vir.CallExpr("shr_f64_from_bits", sir.TypeFloat64, vir.IntExpr(nanBits))))
	if folded.Kind != vir.ExprInt || folded.IntVal.Int64() != 0x7FF8000000000000 {
		t.Fatalf("toBits(fromBits(sNaN)) = %v, want 0x7FF8000000000000", folded)
	}
	// shr_mul_hi_u64
	hiFolded := vir.Fold(vir.CallExpr("shr_mul_hi_u64", sir.TypeInt64, vir.IntExpr(math.MinInt64), vir.IntExpr(math.MinInt64)))
	if hiFolded.Kind != vir.ExprInt || hiFolded.IntVal.Int64() != 1<<62 {
		t.Fatalf("mulHiU(MinInt64, MinInt64) = %v, want 2^62", hiFolded)
	}
}
