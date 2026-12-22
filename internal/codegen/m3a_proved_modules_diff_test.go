package codegen_test

import (
	"context"
	"encoding/binary"
	"fmt"
	"math"
	"strings"
	"testing"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/interp"
	"github.com/sheerlang/sheer/internal/sir"
	"github.com/sheerlang/sheer/internal/verify"
)

func TestM3A_Proved_StdMath_AllFunctionsAndBoundaries(t *testing.T) {
	src := `module app.m3a_std_math_test

import std.math.{
    minInt32, maxInt32, clampInt32, absInt32,
    minInt64, maxInt64, clampInt64, absInt64,
    signInt32, signInt64,
    absDiffInt32, checkedAbsDiffInt64,
    checkedAddInt32, checkedSubInt32, checkedMulInt32,
    checkedAddInt64, checkedSubInt64, checkedMulInt64,
    divEuclidInt32, remEuclidInt32, divEuclidInt64, remEuclidInt64,
    gcdInt32, gcdInt64,
    checkedPowInt64,
    absFloat64, minFloat64, maxFloat64, clampFloat64
}

@test
fn testBaseAndSignAndAbsDiff() {
    let min32: Int32 = -2147483648
    let max32: Int32 = 2147483647
    let min64: Int64 = -9223372036854775808
    let max64: Int64 = 9223372036854775807

    assert minInt32(a: min32, b: max32) == min32
    assert maxInt32(a: min32, b: max32) == max32
    assert clampInt32(x: -5, lo: 0, hi: 10) == 0
    assert absInt32(-2147483647) == max32
    assert minInt64(a: min64, b: max64) == min64
    assert maxInt64(a: min64, b: max64) == max64
    assert clampInt64(x: 99, lo: 0, hi: 10) == 10
    assert absInt64(-9223372036854775807) == max64

    assert signInt32(min32) == -1
    assert signInt32(-1) == -1
    assert signInt32(0) == 0
    assert signInt32(1) == 1
    assert signInt32(max32) == 1

    assert signInt64(min64) == -1
    assert signInt64(-1) == -1
    assert signInt64(0) == 0
    assert signInt64(1) == 1
    assert signInt64(max64) == 1

    assert absDiffInt32(a: min32, b: max32) == 4294967295
    assert absDiffInt32(a: max32, b: min32) == 4294967295
    assert absDiffInt32(a: min32, b: min32) == 0
    assert absDiffInt32(a: -10, b: 15) == 25

    assert checkedAbsDiffInt64(a: min64, b: 0) == None
    assert checkedAbsDiffInt64(a: 0, b: min64) == None
    assert checkedAbsDiffInt64(a: min64, b: max64) == None
    assert checkedAbsDiffInt64(a: max64, b: min64) == None
    assert checkedAbsDiffInt64(a: min64, b: -1) == Some(max64)
    assert checkedAbsDiffInt64(a: -1, b: min64) == Some(max64)
    assert checkedAbsDiffInt64(a: max64, b: 0) == Some(max64)
    assert checkedAbsDiffInt64(a: min64, b: min64) == Some(0)
    assert checkedAbsDiffInt64(a: -50, b: 70) == Some(120)
}

@test
fn testCheckedArithmeticInt32AndInt64() {
    let min32: Int32 = -2147483648
    let max32: Int32 = 2147483647
    let min64: Int64 = -9223372036854775808
    let max64: Int64 = 9223372036854775807

    assert checkedAddInt32(a: max32, b: 0) == Some(max32)
    assert checkedAddInt32(a: max32, b: 1) == None
    assert checkedAddInt32(a: min32, b: -1) == None
    assert checkedAddInt32(a: min32, b: max32) == Some(-1)

    assert checkedSubInt32(a: min32, b: 0) == Some(min32)
    assert checkedSubInt32(a: min32, b: 1) == None
    assert checkedSubInt32(a: max32, b: -1) == None
    assert checkedSubInt32(a: min32, b: min32) == Some(0)

    assert checkedMulInt32(a: 46340, b: 46340) == Some(2147395600)
    assert checkedMulInt32(a: 46341, b: 46341) == None
    assert checkedMulInt32(a: min32, b: -1) == None
    assert checkedMulInt32(a: min32, b: 1) == Some(min32)
    assert checkedMulInt32(a: min32, b: 0) == Some(0)

    assert checkedAddInt64(a: max64, b: 0) == Some(max64)
    assert checkedAddInt64(a: max64, b: 1) == None
    assert checkedAddInt64(a: min64, b: -1) == None
    assert checkedAddInt64(a: min64, b: max64) == Some(-1)

    assert checkedSubInt64(a: min64, b: 0) == Some(min64)
    assert checkedSubInt64(a: min64, b: 1) == None
    assert checkedSubInt64(a: max64, b: -1) == None
    assert checkedSubInt64(a: min64, b: min64) == Some(0)

    assert checkedMulInt64(a: 0, b: min64) == Some(0)
    assert checkedMulInt64(a: min64, b: 0) == Some(0)
    assert checkedMulInt64(a: 1, b: min64) == Some(min64)
    assert checkedMulInt64(a: min64, b: 1) == Some(min64)
    assert checkedMulInt64(a: -1, b: min64) == None
    assert checkedMulInt64(a: min64, b: -1) == None
    assert checkedMulInt64(a: -1, b: max64) == Some(-9223372036854775807)
    assert checkedMulInt64(a: max64, b: -1) == Some(-9223372036854775807)
    assert checkedMulInt64(a: 3037000499, b: 3037000499) == Some(9223372030926249001)
    assert checkedMulInt64(a: 3037000500, b: 3037000500) == None
    assert checkedMulInt64(a: -3037000500, b: -3037000500) == None
    assert checkedMulInt64(a: 3037000500, b: -3037000500) == None
    assert checkedMulInt64(a: -3037000500, b: 3037000500) == None
    assert checkedMulInt64(a: -4611686018427387904, b: 2) == Some(min64)
    assert checkedMulInt64(a: 2, b: -4611686018427387904) == Some(min64)
    assert checkedMulInt64(a: -4611686018427387905, b: 2) == None
    assert checkedMulInt64(a: 4611686018427387904, b: 2) == None
    assert checkedMulInt64(a: -4611686018427387904, b: -2) == None
}

@test
fn testEuclidGcdAndPow() {
    let min32: Int32 = -2147483648
    let min64: Int64 = -9223372036854775808
    let max64: Int64 = 9223372036854775807

    assert divEuclidInt32(a: 7, b: 4) == 1
    assert remEuclidInt32(a: 7, b: 4) == 3
    assert divEuclidInt32(a: -7, b: 4) == -2
    assert remEuclidInt32(a: -7, b: 4) == 1
    assert divEuclidInt32(a: 7, b: -4) == -1
    assert remEuclidInt32(a: 7, b: -4) == 3
    assert divEuclidInt32(a: -7, b: -4) == 2
    assert remEuclidInt32(a: -7, b: -4) == 1
    assert divEuclidInt32(a: -8, b: 4) == -2
    assert remEuclidInt32(a: -8, b: 4) == 0
    assert divEuclidInt32(a: -8, b: -4) == 2
    assert remEuclidInt32(a: -8, b: -4) == 0
    assert divEuclidInt32(a: min32, b: 2) == -1073741824
    assert remEuclidInt32(a: min32, b: 2) == 0
    assert divEuclidInt32(a: min32, b: min32) == 1
    assert remEuclidInt32(a: min32, b: min32) == 0
    assert divEuclidInt32(a: -1, b: min32) == 1
    assert remEuclidInt32(a: -1, b: min32) == 2147483647

    assert divEuclidInt64(a: -7, b: 4) == -2
    assert remEuclidInt64(a: -7, b: 4) == 1
    assert divEuclidInt64(a: 7, b: -4) == -1
    assert remEuclidInt64(a: 7, b: -4) == 3
    assert divEuclidInt64(a: -7, b: -4) == 2
    assert remEuclidInt64(a: -7, b: -4) == 1
    assert divEuclidInt64(a: min64, b: 2) == -4611686018427387904
    assert remEuclidInt64(a: min64, b: 2) == 0
    assert divEuclidInt64(a: -1, b: min64) == 1
    assert remEuclidInt64(a: -1, b: min64) == max64

    assert gcdInt32(a: 0, b: 0) == 0
    assert gcdInt32(a: 0, b: -42) == 42
    assert gcdInt32(a: -42, b: 0) == 42
    assert gcdInt32(a: -48, b: 18) == 6
    assert gcdInt32(a: -48, b: -18) == 6
    assert gcdInt32(a: 2147483647, b: -2147483647) == 2147483647

    assert gcdInt64(a: 0, b: 0) == 0
    assert gcdInt64(a: 0, b: -1000000000000) == 1000000000000
    assert gcdInt64(a: -4611686018427387904, b: 1073741824) == 1073741824
    assert gcdInt64(a: -9223372036854775807, b: 9223372036854775807) == 9223372036854775807

    assert checkedPowInt64(base: 0, exp: 0) == Some(1)
    assert checkedPowInt64(base: min64, exp: 0) == Some(1)
    assert checkedPowInt64(base: 0, exp: 100) == Some(0)
    assert checkedPowInt64(base: 1, exp: 1000000) == Some(1)
    assert checkedPowInt64(base: -1, exp: 999999) == Some(-1)
    assert checkedPowInt64(base: -1, exp: 1000000) == Some(1)
    assert checkedPowInt64(base: 4000000000, exp: 1) == Some(4000000000)
    assert checkedPowInt64(base: 2, exp: 62) == Some(4611686018427387904)
    assert checkedPowInt64(base: 2, exp: 63) == None
    assert checkedPowInt64(base: -2, exp: 63) == Some(min64)
    assert checkedPowInt64(base: -2, exp: 64) == None
    assert checkedPowInt64(base: 3, exp: 39) == Some(4052555153018976267)
    assert checkedPowInt64(base: 3, exp: 40) == None
}

@test
fn testFloat64HelpersIEEE754() {
    let nan = Float64.fromBits(9221120237041090560)
    let posZero = 0.0
    let negZero = Float64.fromBits(-9223372036854775808)
    let posInf = Float64.fromBits(9218868437227405312)
    let negInf = Float64.fromBits(-4503599627370496)

    assert absFloat64(nan).isNaN()
    assert absFloat64(negZero).toBits() == 0
    assert absFloat64(posZero).toBits() == 0
    assert absFloat64(-3.5) == 3.5
    assert absFloat64(3.5) == 3.5
    assert absFloat64(negInf) == posInf
    assert absFloat64(posInf) == posInf

    assert minFloat64(a: nan, b: 1.0).isNaN()
    assert minFloat64(a: 1.0, b: nan).isNaN()
    assert minFloat64(a: negZero, b: posZero).toBits() < 0
    assert minFloat64(a: posZero, b: negZero).toBits() < 0
    assert minFloat64(a: posZero, b: posZero).toBits() == 0
    assert minFloat64(a: negZero, b: negZero).toBits() < 0
    assert minFloat64(a: negInf, b: posInf) == negInf
    assert minFloat64(a: -2.5, b: 4.5) == -2.5

    assert maxFloat64(a: nan, b: 1.0).isNaN()
    assert maxFloat64(a: 1.0, b: nan).isNaN()
    assert maxFloat64(a: negZero, b: posZero).toBits() == 0
    assert maxFloat64(a: posZero, b: negZero).toBits() == 0
    assert maxFloat64(a: negZero, b: negZero).toBits() < 0
    assert maxFloat64(a: negInf, b: posInf) == posInf
    assert maxFloat64(a: -2.5, b: 4.5) == 4.5

    assert clampFloat64(x: nan, lo: 0.0, hi: 1.0).isNaN()
    assert clampFloat64(x: 0.5, lo: 0.0, hi: 1.0) == 0.5
    assert clampFloat64(x: posInf, lo: -10.0, hi: 10.0) == 10.0
    assert clampFloat64(x: negInf, lo: -10.0, hi: 10.0) == -10.0
    assert clampFloat64(x: negZero, lo: posZero, hi: 1.0).toBits() == 0
    assert clampFloat64(x: posZero, lo: -1.0, hi: negZero).toBits() < 0
}

@test
fn testDivEuclidMinNegOneTrap() {
    let _ = divEuclidInt32(a: -2147483648, b: -1)
}

@test
fn testGcdMinTrap() {
    let _ = gcdInt32(a: -2147483648, b: 1)
}

@test
fn testCheckedPowNegExpTrap() {
    let _ = checkedPowInt64(base: 2, exp: -1)
}

@test
fn testClampFloatBadBoundsTrap() {
    let _ = clampFloat64(x: 0.0, lo: 2.0, hi: 1.0)
}
`
	prog := checkSingleTestProg(t, src, "domain", true)
	assertDiffTestProgram(t, prog, map[string]string{
		"testDivEuclidMinNegOneTrap": interp.TrapContract,
		"testGcdMinTrap":             interp.TrapContract,
		"testCheckedPowNegExpTrap":   interp.TrapContract,
		"testClampFloatBadBoundsTrap": interp.TrapContract,
	})
}

func TestM3A_Proved_StdTime_DurationAndInstant(t *testing.T) {
	src := `module app.m3a_std_time_test

import std.time.duration.{
    Duration,
    MILLIS_PER_SEC, MILLIS_PER_MIN, MILLIS_PER_HOUR, MILLIS_PER_DAY,
    MAX_SECS, MIN_SECS, MAX_MINUTES, MIN_MINUTES, MAX_HOURS, MIN_HOURS
}
import std.time.instant.{Instant}

@test
fn testDurationAllOperations() {
    let min64: Int64 = -9223372036854775808
    let max64: Int64 = 9223372036854775807

    assert MILLIS_PER_SEC == 1000
    assert MILLIS_PER_MIN == 60000
    assert MILLIS_PER_HOUR == 3600000
    assert MILLIS_PER_DAY == 86400000
    assert MAX_SECS == 9223372036854775
    assert MIN_SECS == -9223372036854775
    assert MAX_MINUTES == 153722867280912
    assert MIN_MINUTES == -153722867280912
    assert MAX_HOURS == 2562047788015
    assert MIN_HOURS == -2562047788015

    let z = Duration.zero()
    assert z.asMillis() == 0
    assert z.isZero()
    assert !z.isNegative()
    assert !z.isPositive()

    let s3 = Duration.fromSecs(3)
    assert s3.asMillis() == 3000
    assert s3.asSecsTrunc() == 3
    assert s3.isPositive()
    assert !s3.isZero()
    assert !s3.isNegative()

    let neg = Duration.fromMillis(-1500)
    assert neg.asSecsTrunc() == -1
    assert neg.isNegative()
    assert neg.checkedAbs() == Some(Duration.fromMillis(1500))
    assert Duration.fromMillis(min64).checkedAbs() == None

    assert Duration.checkedFromSecs(MAX_SECS) == Some(Duration.fromSecs(MAX_SECS))
    assert Duration.checkedFromSecs(MIN_SECS) == Some(Duration.fromSecs(MIN_SECS))
    assert Duration.checkedFromSecs(MAX_SECS + 1) == None
    assert Duration.checkedFromSecs(MIN_SECS - 1) == None

    assert Duration.fromMinutes(2).asMillis() == 120000
    assert Duration.checkedFromMinutes(MAX_MINUTES) == Some(Duration.fromMinutes(MAX_MINUTES))
    assert Duration.checkedFromMinutes(MAX_MINUTES + 1) == None
    assert Duration.checkedFromMinutes(MIN_MINUTES - 1) == None

    assert Duration.fromHours(2).asMillis() == 7200000
    assert Duration.checkedFromHours(MAX_HOURS) == Some(Duration.fromHours(MAX_HOURS))
    assert Duration.checkedFromHours(MAX_HOURS + 1) == None
    assert Duration.checkedFromHours(MIN_HOURS - 1) == None

    assert s3.add(neg).asMillis() == 1500
    assert s3.sub(neg).asMillis() == 4500

    let dMax = Duration.fromMillis(max64)
    let dMin = Duration.fromMillis(min64)
    let dOne = Duration.fromMillis(1)
    let dNegOne = Duration.fromMillis(-1)

    assert dMax.checkedAdd(dOne) == None
    assert dMin.checkedAdd(dNegOne) == None
    assert dMax.checkedAdd(z) == Some(dMax)
    assert dMin.checkedSub(dOne) == None
    assert dMax.checkedSub(dNegOne) == None
    assert dMin.checkedSub(dMin) == Some(z)

    assert dMax.saturatingAdd(dOne).asMillis() == max64
    assert dMin.saturatingAdd(dNegOne).asMillis() == min64
    assert dMax.saturatingSub(dNegOne).asMillis() == max64
    assert dMin.saturatingSub(dOne).asMillis() == min64
    assert s3.saturatingAdd(neg).asMillis() == 1500
    assert s3.saturatingSub(neg).asMillis() == 4500

    assert neg.cmp(s3) == -1
    assert s3.cmp(s3) == 0
    assert s3.cmp(neg) == 1
}

@test
fn testInstantAllOperations() {
    let min64: Int64 = -9223372036854775808
    let max64: Int64 = 9223372036854775807

    let t0 = Instant.fromEpochMillis(1000)
    let t1 = t0.add(Duration.fromSecs(5))
    assert t1.epochMillis() == 6000
    assert t1.sub(Duration.fromSecs(2)).epochMillis() == 4000
    assert t1.diff(t0).asMillis() == 5000
    assert t0.diff(t1).asMillis() == -5000

    assert t0.isBefore(t1)
    assert !t1.isBefore(t0)
    assert t1.isAfter(t0)
    assert !t0.isAfter(t1)
    assert t0.cmp(t1) == -1
    assert t0.cmp(t0) == 0
    assert t1.cmp(t0) == 1

    let iMax = Instant.fromEpochMillis(max64)
    let iMin = Instant.fromEpochMillis(min64)
    let dOne = Duration.fromMillis(1)
    let dNegOne = Duration.fromMillis(-1)

    assert iMax.checkedAdd(dOne) == None
    assert iMin.checkedAdd(dNegOne) == None
    assert iMax.checkedAdd(Duration.zero()) == Some(iMax)
    assert iMin.checkedSub(dOne) == None
    assert iMax.checkedSub(dNegOne) == None
    assert iMin.checkedSub(Duration.zero()) == Some(iMin)
    assert iMax.checkedDiff(Instant.fromEpochMillis(-1)) == None
    assert iMin.checkedDiff(Instant.fromEpochMillis(1)) == None
    assert iMin.checkedDiff(iMin) == Some(Duration.zero())
}

@test
fn testDurationFromSecsOverflowTrap() {
    let _ = Duration.fromSecs(MAX_SECS + 1)
}

@test
fn testInstantDiffOverflowTrap() {
    let _ = Instant.fromEpochMillis(9223372036854775807).diff(Instant.fromEpochMillis(-1))
}
`
	prog := checkSingleTestProg(t, src, "domain", true)
	assertDiffTestProgram(t, prog, map[string]string{
		"testDurationFromSecsOverflowTrap": interp.TrapContract,
		"testInstantDiffOverflowTrap":      interp.TrapContract,
	})

	// Opus L3 check: verify an external caller can statically prove
	// `Duration.fromSecs(3).asMillis() == 3000` and `Instant.diff` in Z3!
	callerSrc := `module app.m3a_l3_caller

import std.time.duration.{Duration}
import std.time.instant.{Instant}

pub fn checkExactGetters() -> Int64
    ensures result == 3000
{
    let d = Duration.fromSecs(3)
    assert d.asMillis() == 3000
    let t0 = Instant.fromEpochMillis(1000)
    let t1 = t0.add(d)
    assert t1.epochMillis() == 4000
    return t1.diff(t0).asMillis()
}
`
	file, parseDiags := cst.Parse("l3_caller.sheer", callerSrc)
	if cst.HasErrors(parseDiags) {
		t.Fatalf("parse failed: %+v", parseDiags)
	}
	rep, err := verify.VerifyFiles(context.Background(), []*sir.FileInput{{RelPath: "l3_caller.sheer", File: file}}, verify.VerifyOptions{
		Solver: verify.DefaultSolverConfig(),
	})
	if err != nil {
		t.Fatalf("VerifyFiles failed: %v", err)
	}
	if !rep.Passed {
		t.Fatalf("expected external caller L3 exact getter proof to pass:\n%s", verify.FormatVerifyReportText(rep))
	}
	if len(rep.TrustedStdContracts) != 0 {
		t.Fatalf("expected 0 TrustedStdContracts for l2_proved std.time.{duration,instant}, got %v", rep.TrustedStdContracts)
	}
}

func TestM3A_Proved_StdEncodingBinary_GoOracleParity(t *testing.T) {
	u16Vals := []uint16{0, 1, 255, 256, 0x1234, 0x8000, 0xFEFF, 65535}
	i32Vals := []int32{0, 1, -1, 127, -128, 0x01020304, -0x01020304, math.MaxInt32, math.MinInt32, math.MinInt32 + 1}
	i64Vals := []int64{
		0, 1, -1, 255, -256,
		0x0102030405060708, -0x0102030405060708,
		1 << 32, -(1 << 32),
		math.MaxInt64, math.MinInt64, math.MinInt64 + 1,
	}

	var sb strings.Builder
	sb.WriteString(`module app.m3a_std_binary_oracle_test

import std.encoding.binary.{
    readUInt16BE, readUInt16LE, readInt32BE, readInt32LE, readInt64BE, readInt64LE,
    encodeUInt16BE, encodeUInt16LE, encodeInt32BE, encodeInt32LE, encodeInt64BE, encodeInt64LE,
    appendUInt16BE, appendUInt16LE, appendInt32BE, appendInt32LE, appendInt64BE, appendInt64LE,
    writeInt32BE, writeInt32LE, writeInt64BE, writeInt64LE
}

fn makeBytes(vals: List<Int32>) -> Bytes {
    match Bytes.fromList(vals) {
        Ok(b) => { return b },
        Err(_) => { return Bytes.new() },
    }
}

@test
fn testUInt16Oracle() {
`)
	for _, v := range u16Vals {
		var be, le [2]byte
		binary.BigEndian.PutUint16(be[:], v)
		binary.LittleEndian.PutUint16(le[:], v)
		fmt.Fprintf(&sb, "    let be_%d = makeBytes([%d, %d])\n", v, be[0], be[1])
		fmt.Fprintf(&sb, "    let le_%d = makeBytes([%d, %d])\n", v, le[0], le[1])
		fmt.Fprintf(&sb, "    assert encodeUInt16BE(%d) == be_%d\n", v, v)
		fmt.Fprintf(&sb, "    assert encodeUInt16LE(%d) == le_%d\n", v, v)
		fmt.Fprintf(&sb, "    assert readUInt16BE(data: be_%d, offset: 0) == Ok(%d)\n", v, v)
		fmt.Fprintf(&sb, "    assert readUInt16LE(data: le_%d, offset: 0) == Ok(%d)\n", v, v)
		fmt.Fprintf(&sb, "    let appBe_%d = appendUInt16BE(buf: makeBytes([0xAA]), v: %d)\n", v, v)
		fmt.Fprintf(&sb, "    assert appBe_%d == makeBytes([0xAA, %d, %d])\n", v, be[0], be[1])
		fmt.Fprintf(&sb, "    assert readUInt16BE(data: appBe_%d, offset: 1) == Ok(%d)\n", v, v)
		fmt.Fprintf(&sb, "    let appLe_%d = appendUInt16LE(buf: makeBytes([0xBB]), v: %d)\n", v, v)
		fmt.Fprintf(&sb, "    assert appLe_%d == makeBytes([0xBB, %d, %d])\n", v, le[0], le[1])
		fmt.Fprintf(&sb, "    assert readUInt16LE(data: appLe_%d, offset: 1) == Ok(%d)\n", v, v)
	}
	sb.WriteString(`}

@test
fn testInt32Oracle() {
`)
	for i, v := range i32Vals {
		var be, le [4]byte
		binary.BigEndian.PutUint32(be[:], uint32(v))
		binary.LittleEndian.PutUint32(le[:], uint32(v))
		fmt.Fprintf(&sb, "    let v32_%d: Int32 = %d\n", i, v)
		fmt.Fprintf(&sb, "    let be32_%d = makeBytes([%d, %d, %d, %d])\n", i, be[0], be[1], be[2], be[3])
		fmt.Fprintf(&sb, "    let le32_%d = makeBytes([%d, %d, %d, %d])\n", i, le[0], le[1], le[2], le[3])
		fmt.Fprintf(&sb, "    assert encodeInt32BE(v32_%d) == be32_%d\n", i, i)
		fmt.Fprintf(&sb, "    assert encodeInt32LE(v32_%d) == le32_%d\n", i, i)
		fmt.Fprintf(&sb, "    assert readInt32BE(data: be32_%d, offset: 0) == Ok(v32_%d)\n", i, i)
		fmt.Fprintf(&sb, "    assert readInt32LE(data: le32_%d, offset: 0) == Ok(v32_%d)\n", i, i)
		fmt.Fprintf(&sb, "    let appBe32_%d = appendInt32BE(buf: makeBytes([1, 2]), v: v32_%d)\n", i, i)
		fmt.Fprintf(&sb, "    assert appBe32_%d == makeBytes([1, 2, %d, %d, %d, %d])\n", i, be[0], be[1], be[2], be[3])
		fmt.Fprintf(&sb, "    assert readInt32BE(data: appBe32_%d, offset: 2) == Ok(v32_%d)\n", i, i)
		fmt.Fprintf(&sb, "    let appLe32_%d = appendInt32LE(buf: makeBytes([3]), v: v32_%d)\n", i, i)
		fmt.Fprintf(&sb, "    assert appLe32_%d == makeBytes([3, %d, %d, %d, %d])\n", i, le[0], le[1], le[2], le[3])
		fmt.Fprintf(&sb, "    assert readInt32LE(data: appLe32_%d, offset: 1) == Ok(v32_%d)\n", i, i)
		fmt.Fprintf(&sb, "    let base32_%d = makeBytes([9, 0, 0, 0, 0, 8])\n", i)
		fmt.Fprintf(&sb, "    assert writeInt32BE(data: base32_%d, offset: 1, v: v32_%d) == Ok(makeBytes([9, %d, %d, %d, %d, 8]))\n", i, i, be[0], be[1], be[2], be[3])
		fmt.Fprintf(&sb, "    assert writeInt32LE(data: base32_%d, offset: 1, v: v32_%d) == Ok(makeBytes([9, %d, %d, %d, %d, 8]))\n", i, i, le[0], le[1], le[2], le[3])
	}
	sb.WriteString(`}

@test
fn testInt64Oracle() {
`)
	for i, v := range i64Vals {
		var be, le [8]byte
		binary.BigEndian.PutUint64(be[:], uint64(v))
		binary.LittleEndian.PutUint64(le[:], uint64(v))
		fmt.Fprintf(&sb, "    let v64_%d: Int64 = %d\n", i, v)
		fmt.Fprintf(&sb, "    let be64_%d = makeBytes([%d, %d, %d, %d, %d, %d, %d, %d])\n", i, be[0], be[1], be[2], be[3], be[4], be[5], be[6], be[7])
		fmt.Fprintf(&sb, "    let le64_%d = makeBytes([%d, %d, %d, %d, %d, %d, %d, %d])\n", i, le[0], le[1], le[2], le[3], le[4], le[5], le[6], le[7])
		fmt.Fprintf(&sb, "    assert encodeInt64BE(v64_%d) == be64_%d\n", i, i)
		fmt.Fprintf(&sb, "    assert encodeInt64LE(v64_%d) == le64_%d\n", i, i)
		fmt.Fprintf(&sb, "    assert readInt64BE(data: be64_%d, offset: 0) == Ok(v64_%d)\n", i, i)
		fmt.Fprintf(&sb, "    assert readInt64LE(data: le64_%d, offset: 0) == Ok(v64_%d)\n", i, i)
		fmt.Fprintf(&sb, "    let appBe64_%d = appendInt64BE(buf: makeBytes([7]), v: v64_%d)\n", i, i)
		fmt.Fprintf(&sb, "    assert appBe64_%d == makeBytes([7, %d, %d, %d, %d, %d, %d, %d, %d])\n", i, be[0], be[1], be[2], be[3], be[4], be[5], be[6], be[7])
		fmt.Fprintf(&sb, "    assert readInt64BE(data: appBe64_%d, offset: 1) == Ok(v64_%d)\n", i, i)
		fmt.Fprintf(&sb, "    let appLe64_%d = appendInt64LE(buf: makeBytes([6]), v: v64_%d)\n", i, i)
		fmt.Fprintf(&sb, "    assert appLe64_%d == makeBytes([6, %d, %d, %d, %d, %d, %d, %d, %d])\n", i, le[0], le[1], le[2], le[3], le[4], le[5], le[6], le[7])
		fmt.Fprintf(&sb, "    assert readInt64LE(data: appLe64_%d, offset: 1) == Ok(v64_%d)\n", i, i)
		fmt.Fprintf(&sb, "    let base64_%d = makeBytes([5, 0, 0, 0, 0, 0, 0, 0, 0, 4])\n", i)
		fmt.Fprintf(&sb, "    assert writeInt64BE(data: base64_%d, offset: 1, v: v64_%d) == Ok(makeBytes([5, %d, %d, %d, %d, %d, %d, %d, %d, 4]))\n", i, i, be[0], be[1], be[2], be[3], be[4], be[5], be[6], be[7])
		fmt.Fprintf(&sb, "    assert writeInt64LE(data: base64_%d, offset: 1, v: v64_%d) == Ok(makeBytes([5, %d, %d, %d, %d, %d, %d, %d, %d, 4]))\n", i, i, le[0], le[1], le[2], le[3], le[4], le[5], le[6], le[7])
	}
	sb.WriteString(`}

@test
fn testOutOfBoundsAndOffsetOverflowSafety() {
    let empty = Bytes.new()
    let b1 = makeBytes([1])
    let b3 = makeBytes([1, 2, 3])
    let b7 = makeBytes([1, 2, 3, 4, 5, 6, 7])
    let b8 = makeBytes([1, 2, 3, 4, 5, 6, 7, 8])
    let max32: Int32 = 2147483647

    assert readUInt16BE(data: empty, offset: 0).isErr()
    assert readUInt16BE(data: b1, offset: 0).isErr()
    assert readUInt16BE(data: b8, offset: -1).isErr()
    assert readUInt16BE(data: b8, offset: 7).isErr()
    assert readUInt16BE(data: b8, offset: max32).isErr()

    assert readUInt16LE(data: b1, offset: 0).isErr()
    assert readUInt16LE(data: b8, offset: max32).isErr()

    assert readInt32BE(data: b3, offset: 0).isErr()
    assert readInt32BE(data: b8, offset: -1).isErr()
    assert readInt32BE(data: b8, offset: 5).isErr()
    assert readInt32BE(data: b8, offset: max32).isErr()

    assert readInt32LE(data: b3, offset: 0).isErr()
    assert readInt32LE(data: b8, offset: max32).isErr()

    assert readInt64BE(data: b7, offset: 0).isErr()
    assert readInt64BE(data: b8, offset: -1).isErr()
    assert readInt64BE(data: b8, offset: 1).isErr()
    assert readInt64BE(data: b8, offset: max32).isErr()

    assert readInt64LE(data: b7, offset: 0).isErr()
    assert readInt64LE(data: b8, offset: max32).isErr()

    assert writeInt32BE(data: b3, offset: 0, v: 1).isErr()
    assert writeInt32BE(data: b8, offset: -1, v: 1).isErr()
    assert writeInt32BE(data: b8, offset: 5, v: 1).isErr()
    assert writeInt32BE(data: b8, offset: max32, v: 1).isErr()
    assert writeInt32LE(data: b3, offset: 0, v: 1).isErr()
    assert writeInt32LE(data: b8, offset: max32, v: 1).isErr()

    assert writeInt64BE(data: b7, offset: 0, v: 1).isErr()
    assert writeInt64BE(data: b8, offset: -1, v: 1).isErr()
    assert writeInt64BE(data: b8, offset: 1, v: 1).isErr()
    assert writeInt64BE(data: b8, offset: max32, v: 1).isErr()
    assert writeInt64LE(data: b7, offset: 0, v: 1).isErr()
    assert writeInt64LE(data: b8, offset: max32, v: 1).isErr()
}

@test
fn testEncodeUInt16NegativeTrap() {
    let _ = encodeUInt16BE(-1)
}

@test
fn testEncodeUInt16TooLargeTrap() {
    let _ = encodeUInt16LE(65536)
}
`)

	prog := checkSingleTestProg(t, sb.String(), "domain", true)
	assertDiffTestProgram(t, prog, map[string]string{
		"testEncodeUInt16NegativeTrap": interp.TrapContract,
		"testEncodeUInt16TooLargeTrap": interp.TrapContract,
	})
}

func TestM3A_Proved_StdTesting_AllHelpersAndFormattingParity(t *testing.T) {
	testSrc := `module app.m3a_std_testing_test

import std.testing.{
    fail, assertTrue, assertFalse, assertEq, assertNe,
    assertFloatBits, assertOk, assertErr, assertSome, assertNone
}

@test
fn testAllStdTestingHelpersPassAndErr() {
    let f: Result<Int32, String> = fail("boom")
    assert f == Err("boom")

    assert assertTrue(cond: true, msg: "ok").isOk()
    assert assertTrue(cond: false, msg: "bad true") == Err("bad true")

    assert assertFalse(cond: false, msg: "ok").isOk()
    assert assertFalse(cond: true, msg: "bad false") == Err("bad false")

    assert assertEq(actual: 42, expected: 42).isOk()
    assert assertEq(actual: 7, expected: 9) == Err("assertion failed: expected ` + "`9`" + `, got ` + "`7`" + `")
    assert assertEq(actual: "foo", expected: "bar") == Err("assertion failed: expected ` + "`bar`" + `, got ` + "`foo`" + `")

    assert assertNe(actual: 7, unexpected: 9).isOk()
    assert assertNe(actual: 5, unexpected: 5) == Err("assertion failed: expected value distinct from ` + "`5`" + `, got ` + "`5`" + `")

    let nan1 = Float64.fromBits(9221120237041090560)
    let nan2 = Float64.fromBits(9218868437227405313)
    let negZero = Float64.fromBits(-9223372036854775808)
    assert assertFloatBits(actual: nan1, expected: nan2).isOk()
    assert assertFloatBits(actual: negZero, expected: negZero).isOk()
    assert assertFloatBits(actual: negZero, expected: 0.0) == Err("assertion failed: expected float bits ` + "`0`" + `, got ` + "`-9223372036854775808`" + `")

    let okRes: Result<Int32, String> = Ok(123)
    let errRes: Result<Int32, String> = Err("nope")
    assert assertOk(okRes) == Ok(123)
    assert assertOk(errRes) == Err("assertion failed: expected Ok, got Err(` + "`nope`" + `)")

    assert assertErr(errRes) == Ok("nope")
    assert assertErr(okRes) == Err("assertion failed: expected Err, got Ok(` + "`123`" + `)")

    let someOpt: Option<Int32> = Some(55)
    let noneOpt: Option<Int32> = None
    assert assertSome(someOpt) == Ok(55)
    assert assertSome(noneOpt) == Err("assertion failed: expected Some, got None")

    assert assertNone(noneOpt).isOk()
    assert assertNone(someOpt) == Err("assertion failed: expected None, got Some(` + "`55`" + `)")
}
`
	prog := checkSingleTestProg(t, testSrc, "domain", true)
	assertDiffTestProgram(t, prog, nil)

	// Also verify exact stdout formatting parity on Err messages (including Unit Ok payload in assertErr).
	mainSrc := `module app.main

import std.os.io.{Stdio}
import std.testing.{assertEq, assertNe, assertFloatBits, assertOk, assertErr, assertSome, assertNone}

fn unwrapErrMsg<T>(r: Result<T, String>) -> String {
    match r {
        Ok(_) => { return "OK" },
        Err(m) => { return m },
    }
}

pub fn main()
    effects { Stdio }
{
    let xs: List<Int32> = [1, 2]
    let ys: List<Int32> = [1, 3]
    let m1 = unwrapErrMsg(assertEq(actual: xs, expected: ys))
    let m2 = unwrapErrMsg(assertNe(actual: true, unexpected: true))
    let m3 = unwrapErrMsg(assertFloatBits(actual: 1.5, expected: 2.5))
    let okUnit: Result<Unit, String> = Ok(())
    let m4 = unwrapErrMsg(assertErr(okUnit))
    let errInt: Result<Int32, Int32> = Err(404)
    let m5 = unwrapErrMsg(assertOk(errInt))
    let noneStr: Option<String> = None
    let m6 = unwrapErrMsg(assertSome(noneStr))
    let someBool: Option<Bool> = Some(false)
    let m7 = unwrapErrMsg(assertNone(someBool))
    Stdio.println(m1)
    Stdio.println(m2)
    Stdio.println(m3)
    Stdio.println(m4)
    Stdio.println(m5)
    Stdio.println(m6)
    Stdio.println(m7)
}
`
	mainProg := checkSingleTestProg(t, mainSrc, "service", false)
	stdout, stderr, exitCode := assertDiffMainProgram(t, mainProg, "app.main", nil, nil)
	if exitCode != 0 || stderr != "" {
		t.Fatalf("unexpected exit=%d stderr=%q stdout=%q", exitCode, stderr, stdout)
	}
	if !strings.Contains(stdout, "assertion failed: expected `[1, 3]`, got `[1, 2]`") {
		t.Fatalf("unexpected stdout:\n%s", stdout)
	}
}
