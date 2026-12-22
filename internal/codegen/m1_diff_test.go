package codegen_test

import (
	"bytes"
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/sheerlang/sheer/internal/codegen"
	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/interp"
)

// =============================================================================
// M1 Cross-Backend Differential Stress Suite (interp vs compiled Go binary)
//
// Every test below compiles and runs identical Sheer source on BOTH:
//   1. internal/interp (reference interpreter)
//   2. internal/codegen (standalone Go 1.24+ native binary)
// asserting 100% identical PASS/FAIL outcomes, stdout, return values, and
// exact trap codes (SHR-TRAP-BOUNDS, SHR-TRAP-OVERFLOW).
// =============================================================================

func TestM1Diff_LiteralsAndEscapes(t *testing.T) {
	src := `module app.m1_diff_literals_test

@test
fn testIntegerLiteralForms() {
    let max32: Int32 = 0x7FFF_FFFF
    let min32: Int32 = -0x8000_0000
    assert max32 == 2147483647
    assert min32 == -2147483648

    let u32High: Int64 = 0x8000_0000
    let u32Max: Int64 = 0xFFFF_FFFF
    let min64: Int64 = -0x8000_0000_0000_0000
    let max64: Int64 = 0x7FFF_FFFF_FFFF_FFFF
    assert u32High == 2147483648
    assert u32Max == 4294967295
    assert min64 == -9223372036854775808
    assert max64 == 9223372036854775807

    let bin: Int32 = 0b1010_0101
    assert bin == 165
    assert 0 == 0
    assert 10 == 10
    assert 1_000_000 == 1000000

    let hitHex = match max32 {
        0x7FFF_FFFF => true,
        _ => false
    }
    assert hitHex
    let hitMin32 = match min32 {
        -0x8000_0000 => true,
        _ => false
    }
    assert hitMin32
    let hitBin = match bin {
        0b1010_0101 => true,
        _ => false
    }
    assert hitBin
    let hitDec = match 10 {
        10 => true,
        _ => false
    }
    assert hitDec
}

@test
fn testUnicodeAndRawStringEscapes() {
    let u0 = "\u{0}"
    assert u0.len() == 1
    assert u0.byteAt(0) == 0

    let uA = "\u{41}"
    assert uA == "A"
    assert uA.len() == 1
    assert uA.byteAt(0) == 0x41

    let rocket = "\u{1F680}"
    assert rocket.len() == 4
    assert rocket.byteAt(0) == 0xF0
    assert rocket.byteAt(1) == 0x9F
    assert rocket.byteAt(2) == 0x9A
    assert rocket.byteAt(3) == 0x80

    let maxScalar = "\u{10FFFF}"
    assert maxScalar.len() == 4
    assert maxScalar.byteAt(0) == 0xF4
    assert maxScalar.byteAt(1) == 0x8F
    assert maxScalar.byteAt(2) == 0xBF
    assert maxScalar.byteAt(3) == 0xBF

    let combined = "\u{0}\u{41}\u{1F680}\u{10FFFF}"
    assert combined.len() == 10
    assert combined.slice(0..<1) == u0
    assert combined.slice(1..<2) == "A"
    assert combined.slice(2..<6) == rocket
    assert combined.slice(6..<10) == maxScalar

    let raw = """\u{41}"""
    assert raw.len() == 6
    assert raw != "A"
    assert raw.byteAt(0) == 0x5C
    assert raw.byteAt(1) == 0x75
    assert raw.byteAt(2) == 0x7B
    assert raw.byteAt(3) == 0x34
    assert raw.byteAt(4) == 0x31
    assert raw.byteAt(5) == 0x7D
}
`
	prog := checkSingleTestProg(t, src, "", true)
	assertDiffTestProgram(t, prog, nil)

	// Defense-in-depth: leading-zero "010" is rejected by the lexer (SHR-LEX-NUM-001)
	// and never parsed as octal by cst.ParseIntLitValue (decimal 10).
	if v, ok := cst.ParseIntLitValue("010", false); !ok || v.String() != "10" {
		t.Fatalf("cst.ParseIntLitValue(\"010\", false) = (%v, %v), want (10, true)", v, ok)
	}
	_, lexDiags := cst.Lex("leading_zero.sheer", "010")
	if len(lexDiags) != 1 || lexDiags[0].Code != "SHR-LEX-NUM-001" {
		t.Fatalf("Lex(\"010\") diagnostics = %+v, want single SHR-LEX-NUM-001", lexDiags)
	}
}

func TestM1Diff_NumericWrappingBitwiseAndTraps(t *testing.T) {
	src := `module app.m1_diff_numeric_test

@test
fn testWrappingArithmeticAndConversions() {
    let max32: Int32 = 0x7FFF_FFFF
    let min32: Int32 = -0x8000_0000
    assert max32.wrappingAdd(1) == min32
    assert max32.wrappingAdd(max32) == -2
    assert min32.wrappingSub(1) == max32
    assert min32.wrappingSub(max32) == 1
    assert max32.wrappingMul(2) == -2
    assert min32.wrappingMul(-1) == min32
    assert min32.wrappingMul(2) == 0

    let max64: Int64 = 0x7FFF_FFFF_FFFF_FFFF
    let min64: Int64 = -0x8000_0000_0000_0000
    assert max64.wrappingAdd(1) == min64
    assert max64.wrappingAdd(max64) == -2
    assert min64.wrappingSub(1) == max64
    assert min64.wrappingSub(max64) == 1
    assert max64.wrappingMul(2) == -2
    assert min64.wrappingMul(-1) == min64
    assert min64.wrappingMul(2) == 0

    let fnvOffset = Int64.fromHiLo(hi: -0x340D_631C, lo: -0x7BDD_DCDB)
    assert fnvOffset == -0x340D_631B_7BDD_DCDB
    assert fnvOffset.shrU(32) == 0xCBF2_9CE4
    assert fnvOffset.bitAnd(0xFFFF_FFFF) == 0x8422_2325
    let fnvPrime = Int64.fromHiLo(hi: 0x0000_0100, lo: 0x0000_01B3)
    assert fnvPrime == 0x0000_0100_0000_01B3

    let sip0 = Int64.fromHiLo(hi: 0x736F_6D65, lo: 0x7073_6575)
    let sip1 = Int64.fromHiLo(hi: 0x646F_7261, lo: 0x6E64_6F6D)
    let sip2 = Int64.fromHiLo(hi: 0x6C79_6765, lo: 0x6E65_7261)
    let sip3 = Int64.fromHiLo(hi: 0x7465_6462, lo: 0x7974_6573)
    assert sip0 == 0x736F_6D65_7073_6575
    assert sip1 == 0x646F_7261_6E64_6F6D
    assert sip2 == 0x6C79_6765_6E65_7261
    assert sip3 == 0x7465_6462_7974_6573

    let negOne64: Int64 = -1
    let zero64: Int64 = 0
    assert max64.mulHiU(-1) == 0x7FFF_FFFF_FFFF_FFFE
    assert negOne64.mulHiU(-1) == -2
    assert min64.mulHiU(min64) == 0x4000_0000_0000_0000
    assert zero64.mulHiU(-1) == 0

    assert Int64.fromInt32(-1) == -1
    assert Int64.fromInt32(min32) == -2147483648
    assert Int64.fromInt32(max32) == 2147483647
    assert Int64.fromInt32Unsigned(-1) == 0xFFFF_FFFF
    assert Int64.fromInt32Unsigned(min32) == 0x8000_0000
    assert Int64.fromInt32Unsigned(0) == 0

    assert Int32.truncFrom(0x1_0000_002A) == 42
    assert Int32.truncFrom(0x8000_0000) == min32
    assert Int32.truncFrom(0xFFFF_FFFF) == -1
    assert Int32.tryFrom(2147483647) == Some(max32)
    assert Int32.tryFrom(-2147483648) == Some(min32)
    assert Int32.tryFrom(0x8000_0000) == None
    assert Int32.tryFrom(-2147483649) == None

    assert max32.toFloat64() == 2147483647.0
    assert min32.toFloat64() == -2147483648.0
    assert (0).toFloat64() == 0.0
    let bigExact64: Int64 = 9007199254740992
    assert bigExact64.toFloat64() == 9007199254740992.0
    assert min64.toFloat64() == -9223372036854775808.0
}

@test
fn testBitwiseAndRotations() {
    let min32: Int32 = -0x8000_0000
    let max32: Int32 = 0x7FFF_FFFF
    assert (0x0F0F_0F0F).bitAnd(0x00FF_00FF) == 0x000F_000F
    assert (0x0F00_0000).bitOr(0x000F_0001) == 0x0F0F_0001
    assert (0x5555_5555).bitXor(0x00FF_00FF) == 0x55AA_55AA
    assert (0).bitNot() == -1
    assert min32.bitNot() == max32
    assert (1).shl(0) == 1
    assert (1).shl(31) == min32
    assert min32.shrU(0) == min32
    assert min32.shrU(31) == 1
    assert min32.shrS(0) == min32
    assert min32.shrS(31) == -1
    assert (0x1234_5678).rotl(0) == 0x1234_5678
    assert (0x1234_5678).rotl(8) == 0x3456_7812
    assert (0x1234_5678).rotr(8) == 0x7812_3456
    assert (0x1234_5678).rotl(13).rotr(13) == 0x1234_5678

    let min64: Int64 = -0x8000_0000_0000_0000
    let max64: Int64 = 0x7FFF_FFFF_FFFF_FFFF
    let a64: Int64 = 0x0123_4567_89AB_CDEF
    let b64: Int64 = 0x0F0F_0F0F_0F0F_0F0F
    assert a64.bitAnd(b64) == 0x0103_0507_090B_0D0F
    assert a64.bitOr(b64) == 0x0F2F_4F6F_8FAF_CFEF
    assert a64.bitXor(b64) == 0x0E2C_4A68_86A4_C2E0
    assert min64.bitNot() == max64
    let one64: Int64 = 1
    assert one64.shl(0) == 1
    assert one64.shl(63) == min64
    assert min64.shrU(63) == 1
    assert min64.shrS(63) == -1
    assert a64.rotl(0) == a64
    assert a64.rotl(17).rotr(17) == a64
    assert a64.rotr(63) == a64.rotl(1)
}

@test
fn trapI32ShlNeg() {
    let _ = (1).shl(-1)
}

@test
fn trapI32Shl32() {
    let _ = (1).shl(32)
}

@test
fn trapI64ShrU64() {
    let x: Int64 = 1
    let _ = x.shrU(64)
}

@test
fn trapI32Rotl32() {
    let _ = (1).rotl(32)
}

@test
fn trapI64RotrNeg() {
    let x: Int64 = 1
    let _ = x.rotr(-1)
}

@test
fn trapI32AddOverflow() {
    let max32: Int32 = 0x7FFF_FFFF
    let _ = max32 + 1
}

@test
fn trapI64SubOverflow() {
    let min64: Int64 = -0x8000_0000_0000_0000
    let _ = min64 - 1
}

@test
fn trapI32MulOverflow() {
    let min32: Int32 = -0x8000_0000
    let _ = min32 * -1
}
`
	prog := checkSingleTestProg(t, src, "", true)
	assertDiffTestProgram(t, prog, map[string]string{
		"trapI32ShlNeg":      "SHR-TRAP-BOUNDS",
		"trapI32Shl32":       "SHR-TRAP-BOUNDS",
		"trapI64ShrU64":      "SHR-TRAP-BOUNDS",
		"trapI32Rotl32":      "SHR-TRAP-BOUNDS",
		"trapI64RotrNeg":     "SHR-TRAP-BOUNDS",
		"trapI32AddOverflow": "SHR-TRAP-OVERFLOW",
		"trapI64SubOverflow": "SHR-TRAP-OVERFLOW",
		"trapI32MulOverflow": "SHR-TRAP-OVERFLOW",
	})
}

func TestM1Diff_Float64NaNCanonicalizationAndL1Equality(t *testing.T) {
	src := `module app.m1_diff_float_test

struct WrapFloat {
    x: Float64,
}

@test
fn testDualNaNCanonicalizationAndIEEE754() {
    let canonNaN: Int64 = 0x7FF8_0000_0000_0000

    let divNaN = 0.0 / 0.0
    let sNaN = Float64.fromBits(0x7FF0_0000_0000_0001)
    let negQNaNBits = Int64.fromHiLo(hi: -0x0008_0000, lo: 0x0000_0001)
    let negSNaNBits = Int64.fromHiLo(hi: -0x0010_0000, lo: 0x0000_0001)
    let negQNaN = Float64.fromBits(negQNaNBits)
    let negSNaN = Float64.fromBits(negSNaNBits)
    let payloadQNaN = Float64.fromBits(0x7FF8_0000_DEAD_BEEF)

    assert divNaN.toBits() == canonNaN
    assert sNaN.toBits() == canonNaN
    assert negQNaN.toBits() == canonNaN
    assert negSNaN.toBits() == canonNaN
    assert payloadQNaN.toBits() == canonNaN

    assert divNaN.isNaN() && !divNaN.isInfinite() && !divNaN.isFinite()
    assert sNaN.isNaN() && !sNaN.isInfinite() && !sNaN.isFinite()
    assert negQNaN.isNaN() && !negQNaN.isInfinite() && !negQNaN.isFinite()
    assert negSNaN.isNaN() && !negSNaN.isInfinite() && !negSNaN.isFinite()

    let posZero = 0.0
    let negZero = -0.0
    let negZeroFromBits = Float64.fromBits(Int64.fromHiLo(hi: -0x8000_0000, lo: 0))
    assert posZero == negZero
    assert posZero == negZeroFromBits
    assert posZero.toBits() == 0
    assert negZero.toBits() == -0x8000_0000_0000_0000
    assert negZeroFromBits.toBits() == -0x8000_0000_0000_0000
    assert posZero.isFinite() && negZero.isFinite()
    assert !posZero.isNaN() && !posZero.isInfinite()

    let posInf = 1.0 / 0.0
    let negInf = -1.0 / 0.0
    let negInfBits = Int64.fromHiLo(hi: -0x0010_0000, lo: 0)
    assert posInf.toBits() == 0x7FF0_0000_0000_0000
    assert negInf.toBits() == negInfBits
    assert Float64.fromBits(negInfBits) == negInf
    assert posInf.isInfinite() && !posInf.isFinite() && !posInf.isNaN()
    assert negInf.isInfinite() && !negInf.isFinite() && !negInf.isNaN()
    assert posInf != negInf
    assert posInf == posInf
    assert negInf == negInf
}

@test
fn testOpusL1ContainerNaNEquality() {
    let xs = [0.0 / 0.0]
    let ys = xs
    assert (xs == ys) == false
    assert (xs != ys) == true
    assert (xs == xs) == false

    let nested1 = [xs]
    let nested2 = nested1
    assert (nested1 == nested2) == false

    let w1 = WrapFloat { x: 0.0 / 0.0 }
    let w2 = w1
    assert (w1 == w2) == false

    let opt1: Option<Float64> = Some(0.0 / 0.0)
    let opt2 = opt1
    assert (opt1 == opt2) == false

    let mut m: Map<String, Float64> = Map.new()
    m.insert(key: "k", value: 0.0 / 0.0)
    let m2 = m
    assert (m == m2) == false
    assert m.sameEntries(m2) == false

    let ok1 = [1.5, -0.0, 3.25]
    let ok2 = ok1
    assert ok1 == ok2
    assert ok1 == [1.5, 0.0, 3.25]
}
`
	prog := checkSingleTestProg(t, src, "", true)
	assertDiffTestProgram(t, prog, nil)
}

func TestM1Diff_StringBytesAndTraps(t *testing.T) {
	src := `module app.m1_diff_str_bytes_test

@test
fn testStringMethodsAndUtf8RoundTrip() {
    let s = "alpha::beta::gamma"
    assert s.byteAt(0) == 0x61
    assert s.byteAt(5) == 0x3A
    assert s.getByte(0) == Some(0x61)
    assert s.getByte(17) == Some(0x61)
    assert s.getByte(-1) == None
    assert s.getByte(18) == None

    assert s.endsWith("gamma")
    assert s.endsWith("")
    assert !s.endsWith("alpha")
    assert s.indexOf("::") == Some(5)
    assert s.indexOf("gamma") == Some(13)
    assert s.indexOf("missing") == None
    assert s.indexOf("") == Some(0)

    assert s.split("::") == ["alpha", "beta", "gamma"]
    assert "a,b,".split(",") == ["a", "b", ""]
    assert "solo".split(",") == ["solo"]
    assert "".split(",") == [""]

    assert s.replace(old: "::", new: "/") == "alpha/beta/gamma"
    assert s.replace(old: "::", new: "") == "alphabetagamma"
    assert s.replace(old: "zzz", new: "x") == s

    let multi = "A\u{3042}\u{1F680}Z"
    assert multi.len() == 9
    assert multi.slice(0..<1) == "A"
    assert multi.slice(1..<4) == "\u{3042}"
    assert multi.slice(4..<8) == "\u{1F680}"
    assert multi.slice(8..<9) == "Z"
    assert multi.slice(1..<8) == "\u{3042}\u{1F680}"
    assert multi.slice(4..<4) == ""

    let bs = multi.toBytes()
    assert bs.len() == 9
    assert bs.byteAt(0) == 0x41
    assert bs.byteAt(1) == 0xE3
    assert bs.byteAt(4) == 0xF0
    assert bs.byteAt(8) == 0x5A
    assert String.fromUtf8(bs) == Ok(multi)

    let badBytes = Bytes.fromList([0xFF]).unwrapOr(Bytes.new())
    let badRes = String.fromUtf8(badBytes)
    assert badRes.isErr()
    let badSeq = Bytes.fromList([0x41, 0xC0, 0xAF, 0x42]).unwrapOr(Bytes.new())
    assert String.fromUtf8(badSeq).isErr()
}

@test
fn testBytesOperationsAndCoW() {
    let empty = Bytes.new()
    assert empty.isEmpty()
    assert empty.len() == 0
    assert empty.get(0) == None
    assert empty.get(-1) == None

    let mut b = Bytes.withCapacity(8)
    assert b.isEmpty()
    b.push(0)
    b.push(65)
    b.push(255)
    assert !b.isEmpty()
    assert b.len() == 3
    assert b.byteAt(0) == 0 && b.byteAt(1) == 65 && b.byteAt(2) == 255
    assert b.get(1) == Some(65)
    assert b.get(3) == None

    let snap = b
    b.append(snap)
    assert b.len() == 6
    assert snap.len() == 3
    assert b.byteAt(3) == 0 && b.byteAt(4) == 65 && b.byteAt(5) == 255

    let other = Bytes.fromList([10, 20]).unwrapOr(Bytes.new())
    let cat = snap.concat(other)
    assert cat.len() == 5
    assert cat.byteAt(0) == 0 && cat.byteAt(3) == 10 && cat.byteAt(4) == 20
    b.append(empty)
    assert b.len() == 6

    let okList = Bytes.fromList([0, 128, 255])
    assert okList.isOk()
    let errHigh = Bytes.fromList([0, 256])
    let errNeg = Bytes.fromList([-1, 0])
    assert errHigh.isErr()
    assert errNeg.isErr()
    assert errHigh.err() == errNeg.err()
}

@test
fn trapStringSliceMidUtf8Start() {
    let s = "\u{3042}"
    let _ = s.slice(1..<3)
}

@test
fn trapStringSliceMidUtf8End() {
    let s = "A\u{1F680}"
    let _ = s.slice(0..<3)
}

@test
fn trapStringSplitEmptySep() {
    let _ = "hello".split("")
}

@test
fn trapStringReplaceEmptyOld() {
    let _ = "hello".replace(old: "", new: "-")
}

@test
fn trapBytesWithCapNeg() {
    let _ = Bytes.withCapacity(-1)
}

@test
fn trapBytesWithCapOverLimit() {
    let _ = Bytes.withCapacity(67108865)
}

@test
fn trapBytesPush256() {
    let mut b = Bytes.new()
    b.push(256)
}

@test
fn trapBytesPushNeg() {
    let mut b = Bytes.new()
    b.push(-1)
}

@test
fn trapBytesByteAtOOB() {
    let b = Bytes.new()
    let _ = b.byteAt(0)
}

@test
fn trapStringByteAtOOB() {
    let _ = "abc".byteAt(3)
}
`
	prog := checkSingleTestProg(t, src, "", true)
	assertDiffTestProgram(t, prog, map[string]string{
		"trapStringSliceMidUtf8Start": "SHR-TRAP-BOUNDS",
		"trapStringSliceMidUtf8End":   "SHR-TRAP-BOUNDS",
		"trapStringSplitEmptySep":     "SHR-TRAP-BOUNDS",
		"trapStringReplaceEmptyOld":   "SHR-TRAP-BOUNDS",
		"trapBytesWithCapNeg":         "SHR-TRAP-BOUNDS",
		"trapBytesWithCapOverLimit":   "SHR-TRAP-BOUNDS",
		"trapBytesPush256":            "SHR-TRAP-BOUNDS",
		"trapBytesPushNeg":            "SHR-TRAP-BOUNDS",
		"trapBytesByteAtOOB":          "SHR-TRAP-BOUNDS",
		"trapStringByteAtOOB":         "SHR-TRAP-BOUNDS",
	})
}

func TestM1Diff_CollectionsMapEntryOptionResult(t *testing.T) {
	src := `module app.m1_diff_collections_test

fn ltOrd<T: Ord>(a: T, b: T) -> Bool {
    return a < b
}

@test
fn testListPopAppendConcatClearCoW() {
    let mut xs: List<Int32> = List.withCapacity(8)
    assert xs.isEmpty()
    let popInit = xs.pop()
    assert popInit == None

    xs.push(10)
    xs.push(20)
    xs.push(30)
    let snapFull = xs

    let pop1 = xs.pop()
    assert pop1 == Some(30)
    assert xs == [10, 20]
    let snapMid = xs
    xs.push(99)
    assert xs == [10, 20, 99]
    assert snapMid == [10, 20]
    assert snapFull == [10, 20, 30]

    let alias = xs
    xs.append(alias)
    assert xs == [10, 20, 99, 10, 20, 99]
    assert alias == [10, 20, 99]

    let cat = snapMid.concat([7, 8])
    assert cat == [10, 20, 7, 8]
    xs.clear()
    assert xs.isEmpty()
    assert xs.len() == 0
    let popEmpty = xs.pop()
    assert popEmpty == None
    assert alias == [10, 20, 99]
    xs.push(42)
    assert xs == [42]
    assert alias == [10, 20, 99]
}

@test
fn testMapHeavyChurnOrderAndMapEntry() {
    let mut m: Map<String, Int32> = Map.new()
    assert m.isEmpty()

    for i in 0..<24 {
        m.insert(key: "k${i}", value: i * 10)
    }
    assert m.len() == 24

    for i in 0..<24 {
        if i % 2 == 0 {
            m.insert(key: "k${i}", value: i * 100 + 1)
        }
    }
    assert m.len() == 24
    let ksAfterOverwrite = m.keys()
    assert ksAfterOverwrite[0] == "k0"
    assert ksAfterOverwrite[1] == "k1"
    assert ksAfterOverwrite[23] == "k23"

    for i in 0..<24 {
        if i % 3 == 0 {
            let removed = m.remove("k${i}")
            assert removed.isSome()
        }
    }
    assert m.len() == 16
    let remMissing = m.remove("k0")
    assert remMissing == None

    let snapBeforeReinsert = m
    for i in 0..<24 {
        if i % 3 == 0 {
            m.insert(key: "k${i}", value: 9000 + i)
        }
    }
    assert snapBeforeReinsert.len() == 16
    assert m.len() == 24

    let mut expectedKeys: List<String> = []
    let mut expectedVals: List<Int32> = []
    let mut expectedEntries: List<MapEntry<String, Int32>> = []
    for i in 0..<24 {
        if i % 3 != 0 {
            let v = if i % 2 == 0 { i * 100 + 1 } else { i * 10 }
            expectedKeys.push("k${i}")
            expectedVals.push(v)
            expectedEntries.push(MapEntry { key: "k${i}", value: v })
        }
    }
    for i in 0..<24 {
        if i % 3 == 0 {
            expectedKeys.push("k${i}")
            expectedVals.push(9000 + i)
            expectedEntries.push(MapEntry { key: "k${i}", value: 9000 + i })
        }
    }
    assert m.keys() == expectedKeys
    assert m.values() == expectedVals
    assert m.entries() == expectedEntries

    let mut mReordered: Map<String, Int32> = Map.new()
    for i in 0..<24 {
        let idx = 23 - i
        let v = if idx % 3 == 0 {
            9000 + idx
        } else if idx % 2 == 0 {
            idx * 100 + 1
        } else {
            idx * 10
        }
        mReordered.insert(key: "k${idx}", value: v)
    }
    assert !(m == mReordered)
    assert m != mReordered
    assert m.sameEntries(mReordered)
    assert mReordered.sameEntries(m)

    let mut seen: List<MapEntry<String, Int32>> = []
    for entry in m {
        seen.push(entry)
    }
    assert seen == expectedEntries
    assert forall entry in m => entry.value >= 1
    assert exists entry in m => entry.key == "k21" && entry.value == 9021

    let e1: MapEntry<String, Int32> = MapEntry { key: "alpha", value: 1 }
    let e2: MapEntry<String, Int32> = MapEntry { key: "alpha", value: 2 }
    let e3: MapEntry<String, Int32> = MapEntry { key: "beta", value: 0 }
    let e1Copy: MapEntry<String, Int32> = MapEntry { key: "alpha", value: 1 }
    assert e1 == e1Copy
    assert e1 != e2
    assert ltOrd(a: e1, b: e2)
    assert ltOrd(a: e2, b: e3)
    assert !ltOrd(a: e3, b: e1)
}

@test
fn testSetOrderAndOptionResult() {
    let mut s: Set<Int32> = Set.new()
    assert s.isEmpty()
    for i in 0..<10 {
        s.insert(i)
    }
    s.insert(2)
    let snap = s
    let rem2a = s.remove(2)
    let rem2b = s.remove(2)
    let rem5 = s.remove(5)
    assert rem2a == true
    assert rem2b == false
    assert rem5 == true
    assert snap.len() == 10 && snap.contains(2) && snap.contains(5)
    assert s.len() == 8

    s.insert(5)
    s.insert(2)
    assert s.len() == 10

    let mut order: List<Int32> = []
    for x in s {
        order.push(x)
    }
    assert order == [0, 1, 3, 4, 6, 7, 8, 9, 5, 2]
    assert s != snap
    assert s.sameElements(snap)
    assert snap.sameElements(s)

    let sSome: Option<String> = Some("ok")
    let sNone: Option<String> = None
    assert sSome.isSome() && !sSome.isNone()
    assert sNone.isNone() && !sNone.isSome()
    assert sSome.unwrapOr("fb") == "ok"
    assert sNone.unwrapOr("fb") == "fb"

    let rOk: Result<Int32, String> = Ok(77)
    let rErr: Result<Int32, String> = Err("boom")
    assert rOk.isOk() && !rOk.isErr()
    assert rErr.isErr() && !rErr.isOk()
    assert rOk.ok() == Some(77)
    assert rOk.err() == None
    assert rErr.ok() == None
    assert rErr.err() == Some("boom")
    assert rOk.unwrapOr(-1) == 77
    assert rErr.unwrapOr(-1) == -1
}
`
	prog := checkSingleTestProg(t, src, "", true)
	assertDiffTestProgram(t, prog, nil)
}

func TestM1Diff_Concurrent64TaskStress(t *testing.T) {
	src := `module app.m1_diff_stress64_test

@test
fn testConcurrent64TasksSharedCollectionsStress() effects { suspends } {
    let mut initList: List<Int32> = List.withCapacity(64)
    initList.push(10)
    initList.push(20)
    initList.push(30)
    let baseList = initList

    let mut initBytes = Bytes.withCapacity(64)
    initBytes.push(1)
    initBytes.push(2)
    initBytes.push(3)
    let baseBytes = initBytes

    let mut initMap: Map<String, Int32> = Map.new()
    initMap.insert(key: "base0", value: 100)
    initMap.insert(key: "base1", value: 200)
    initMap.insert(key: "base2", value: 300)
    let baseMap = initMap

    let mut initSet: Set<Int32> = Set.new()
    initSet.insert(7)
    initSet.insert(8)
    initSet.insert(9)
    let baseSet = initSet

    let digest = task scope {
        let mut tasks: List<Task<Int64>> = []
        for tid in 0..<64 {
            let t = spawn {
                let mut l = baseList
                let mut b = baseBytes
                let mut m = baseMap
                let mut s = baseSet

                l.push(tid)
                l.append([tid + 100, tid + 200])
                let popped = l.pop().unwrapOr(-1)
                assert popped == tid + 200
                l.push(tid + 300)
                let lSlice = l.slice(1..<5)
                assert lSlice.len() == 4
                assert lSlice[0] == 20 && lSlice[1] == 30 && lSlice[2] == tid && lSlice[3] == tid + 100

                b.push((tid * 3 + 1) % 256)
                let bExtra = Bytes.fromList([(tid + 10) % 256, (tid + 20) % 256]).unwrapOr(Bytes.new())
                b.append(bExtra)
                let bSlice = b.slice(1..<5)
                assert bSlice.len() == 4
                assert bSlice.byteAt(0) == 2 && bSlice.byteAt(1) == 3

                m.insert(key: "t_${tid}", value: tid * 10)
                m.insert(key: "base1", value: 200 + tid)
                let removed = m.remove("base0").unwrapOr(-1)
                assert removed == 100
                m.insert(key: "base0", value: 1000 + tid)
                assert m.keys() == ["base1", "base2", "t_${tid}", "base0"]

                s.insert(100 + tid)
                let rem8 = s.remove(8)
                assert rem8 == true
                s.insert(8)
                assert s.len() == 4
                assert s.contains(7) && s.contains(9) && s.contains(100 + tid) && s.contains(8)

                let acc = Int64.fromInt32(lSlice[3]) +
                    Int64.fromInt32(bSlice.byteAt(2)) +
                    Int64.fromInt32(m.get("base0").unwrapOr(0)) +
                    Int64.fromInt32(m.get("t_${tid}").unwrapOr(0)) +
                    Int64.fromInt32(s.len())
                acc
            }
            tasks.push(t)
        }

        let mut total: Int64 = 0
        for t in tasks {
            total += t.await
        }
        total
    }

    assert baseList == [10, 20, 30]
    assert baseBytes.len() == 3 && baseBytes.byteAt(0) == 1 && baseBytes.byteAt(1) == 2 && baseBytes.byteAt(2) == 3
    assert baseMap.keys() == ["base0", "base1", "base2"]
    assert baseMap.values() == [100, 200, 300]
    let mut baseSetOrder: List<Int32> = []
    for v in baseSet {
        baseSetOrder.push(v)
    }
    assert baseSetOrder == [7, 8, 9]

    assert digest == 100960
}
`
	prog := checkSingleTestProg(t, src, "", true)
	assertDiffTestProgram(t, prog, nil)
}

func TestM1Diff_ModeMainStdoutParity(t *testing.T) {
	src := `module app.m1_diff_main

import std.os.io.{Stdio}

pub fn main() -> Result<Unit, String>
    effects { Stdio, suspends }
{
    let max32: Int32 = 0x7FFF_FFFF
    let min32: Int32 = -0x8000_0000
    let binVal: Int32 = 0b1010_0101
    let fnvOffset = Int64.fromHiLo(hi: -0x340D_631C, lo: -0x7BDD_DCDB)
    let rawLit = """\u{41}"""
    Stdio.println("lit:${max32}:${min32}:${binVal}:${rawLit}")

    let max64: Int64 = 0x7FFF_FFFF_FFFF_FFFF
    let min64: Int64 = -0x8000_0000_0000_0000
    let hi1 = max64.mulHiU(-1)
    let hi2 = min64.mulHiU(min64)
    let rotVal = (0x1234_5678).rotl(8)
    Stdio.println("num:${fnvOffset}:${hi1}:${hi2}:${rotVal}")

    let nan = 0.0 / 0.0
    let sNaN = Float64.fromBits(0x7FF0_0000_0000_0001)
    let nanBits = nan.toBits()
    let sNaNBits = sNaN.toBits()
    let xs = [nan]
    let ys = xs
    let nanEq = xs == ys
    let negZeroBits = (-0.0).toBits()
    Stdio.println("flt:${nanBits}:${sNaNBits}:${nanEq}:${negZeroBits}")

    let mut b = Bytes.withCapacity(4)
    b.push(0x48)
    b.push(0x69)
    let bAlias = b
    b.append(bAlias)
    let decoded = String.fromUtf8(b)?
    let parts = "a:b:c".replace(old: ":", new: "-").split("-")
    let partsLen = parts.len()
    let endsOk = "abc".endsWith("bc")
    let badUtf8Err = String.fromUtf8(Bytes.fromList([0xFF]).unwrapOr(Bytes.new())).err().unwrapOr("")
    let badListErr = Bytes.fromList([256]).err().unwrapOr("")
    Stdio.println("str:${decoded}:${partsLen}:${endsOk}:${badUtf8Err}:${badListErr}")

    let mut m: Map<String, Int32> = Map.new()
    m.insert(key: "x", value: 1)
    m.insert(key: "y", value: 2)
    let _ = m.remove("x")
    m.insert(key: "x", value: 3)
    let mut orderStr = ""
    for e in m {
        orderStr = "${orderStr}${e.key}=${e.value};"
    }
    let optVal: Option<Int32> = None
    let resVal: Result<Int32, String> = Ok(42)
    let optUnwrapped = optVal.unwrapOr(9)
    let resUnwrapped = resVal.ok().unwrapOr(0)
    Stdio.println("col:${orderStr}:${optUnwrapped}:${resUnwrapped}")

    let base: List<Int32> = [1, 2, 3]
    let sum = task scope {
        let mut ts: List<Task<Int32>> = []
        for i in 0..<64 {
            let t = spawn {
                let mut local = base
                local.push(i)
                let _ = local.pop()
                local.append([i, i + 1])
                local[3] + local[4]
            }
            ts.push(t)
        }
        let mut acc: Int32 = 0
        for t in ts {
            acc += t.await
        }
        acc
    }
    let baseLen = base.len()
    Stdio.println("stress64:${sum}:${baseLen}")
    return Ok(())
}
`
	prog := checkSingleTestProg(t, src, "", false)
	stdout, stderr, exitCode := assertDiffMainProgram(t, prog, "app.m1_diff_main", nil, nil)
	if exitCode != 0 || stderr != "" {
		t.Fatalf("expected exitCode=0 and empty stderr, got exitCode=%d stderr=%q\nstdout:\n%s", exitCode, stderr, stdout)
	}
	wantLines := []string{
		`lit:2147483647:-2147483648:165:\u{41}`,
		`num:-3750763034362895579:9223372036854775806:4611686018427387904:878082066`,
		`flt:9221120237041090560:9221120237041090560:false:-9223372036854775808`,
		`str:HiHi:3:true:invalid UTF-8 byte sequence:byte value out of range 0..255`,
		`col:y=2;x=3;:9:42`,
		`stress64:4096:3`,
	}
	want := strings.Join(wantLines, "\n") + "\n"
	if stdout != want {
		t.Fatalf("ModeMain stdout mismatch:\ngot:\n%s\nwant:\n%s", stdout, want)
	}
}

func TestM1Diff_HostUTF8BoundaryParity(t *testing.T) {
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "good.txt"), []byte("こんにちは"), 0o644); err != nil {
		t.Fatalf("write good.txt: %v", err)
	}
	if err := os.WriteFile(filepath.Join(dir, "bad.txt"), []byte{0xFF, 0xFE, 0x41}, 0o644); err != nil {
		t.Fatalf("write bad.txt: %v", err)
	}

	src := `module app.m1_diff_host_utf8

import std.os.fs.{Fs}
import std.os.io.{Stdio}

fn roundTrip(path: String) -> Bool
    effects { Fs, suspends }
    ensures result == true
{
    match Fs.readText(path).await {
        Ok(s) => { return String.fromUtf8(s.toBytes()).isOk() }
        Err(_) => { return true }
    }
}

pub fn main() -> Result<Unit, String>
    effects { Fs, Stdio, suspends }
{
    let rtBad = roundTrip("bad.txt").await
    let badMsg = match Fs.readText("bad.txt").await {
        Ok(s) => "OK:${s}",
        Err(e) => "ERR:${e}",
    }
    let rtGood = roundTrip("good.txt").await
    let goodMsg = match Fs.readText("good.txt").await {
        Ok(s) => "OK:${s}",
        Err(e) => "ERR:${e}",
    }
    let stdinBad = match Stdio.readLine().await {
        Ok(s) => "OK:${s}",
        Err(e) => "ERR:${e}",
    }
    let stdinGood = match Stdio.readLine().await {
        Ok(s) => "OK:${s}",
        Err(e) => "ERR:${e}",
    }
    Stdio.println("rtBad:${rtBad}")
    Stdio.println("bad:${badMsg}")
    Stdio.println("rtGood:${rtGood}")
    Stdio.println("good:${goodMsg}")
    Stdio.println("stdinBad:${stdinBad}")
    Stdio.println("stdinGood:${stdinGood}")
    return Ok(())
}
`
	prog := checkSingleTestProg(t, src, "", false)

	ctx, cancel := context.WithTimeout(context.Background(), 30*time.Second)
	defer cancel()

	stdinBytes := []byte{0xFF, 0xFE, '\n', 'h', 'e', 'l', 'l', 'o', '\n'}

	// 1. Run reference interpreter with real OS FSRoot and invalid-UTF-8 stdin.
	var iOut, iErr bytes.Buffer
	host := interp.NewHostRuntime(interp.HostConfig{
		AllowOS: true,
		FSRoot:  dir,
		Stdin:   bytes.NewReader(stdinBytes),
		Stdout:  &iOut,
		Stderr:  &iErr,
	})
	rt, err := interp.New(prog, interp.Options{Host: host, Context: ctx})
	if err != nil {
		t.Fatalf("interp.New: %v", err)
	}
	ret, trap := rt.RunMain(ctx, "app.m1_diff_host_utf8")
	if trap != nil {
		t.Fatalf("interp.RunMain trapped: %v", trap)
	}
	if ev, ok := ret.(*interp.EnumVal); ok && ev != nil && ev.Variant == "Err" {
		t.Fatalf("interp.RunMain returned Err: %v", ev)
	}

	// 2. Compile and run standalone ModeMain binary in dir with identical stdin.
	opts := codegen.Options{Mode: codegen.ModeMain, MainModule: "app.m1_diff_host_utf8"}
	assertGeneratedOutputPureAndDeterministic(t, prog, opts)

	binDir := t.TempDir()
	binPath := filepath.Join(binDir, exeName("sheer_utf8_main"))
	_, err = codegen.Build(ctx, prog, codegen.BuildOptions{
		Options:    opts,
		OutputPath: binPath,
		EmitGoDir:  filepath.Join(binDir, "src"),
	})
	if err != nil {
		t.Fatalf("codegen.Build(ModeMain) failed: %v", err)
	}

	cmd := exec.CommandContext(ctx, binPath)
	cmd.Dir = dir
	cmd.Stdin = bytes.NewReader(stdinBytes)
	var bOut, bErr bytes.Buffer
	cmd.Stdout = &bOut
	cmd.Stderr = &bErr
	if runErr := cmd.Run(); runErr != nil {
		t.Fatalf("compiled binary failed: %v\nstdout:\n%s\nstderr:\n%s", runErr, bOut.String(), bErr.String())
	}

	iOutStr := strings.ReplaceAll(iOut.String(), "\r\n", "\n")
	bOutStr := strings.ReplaceAll(bOut.String(), "\r\n", "\n")
	iErrStr := strings.ReplaceAll(iErr.String(), "\r\n", "\n")
	bErrStr := strings.ReplaceAll(bErr.String(), "\r\n", "\n")

	if iErrStr != "" || bErrStr != "" {
		t.Fatalf("unexpected stderr: interp=%q binary=%q", iErrStr, bErrStr)
	}
	if iOutStr != bOutStr {
		t.Fatalf("stdout parity mismatch:\ninterp:\n%s\nbinary:\n%s", iOutStr, bOutStr)
	}

	wantLines := []string{
		"rtBad:true",
		"bad:ERR:invalid UTF-8 byte sequence",
		"rtGood:true",
		"good:OK:こんにちは",
		"stdinBad:ERR:invalid UTF-8 byte sequence",
		"stdinGood:OK:hello",
	}
	want := strings.Join(wantLines, "\n") + "\n"
	if bOutStr != want {
		t.Fatalf("stdout mismatch:\ngot:\n%s\nwant:\n%s", bOutStr, want)
	}
}
