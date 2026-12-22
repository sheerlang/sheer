package codegen_test

import (
	"strings"
	"testing"

	"github.com/sheerlang/sheer/internal/codegen"
	"github.com/sheerlang/sheer/internal/gate"
)

func TestM1Codegen_LiteralsAndAllPreludeMethods(t *testing.T) {
	src := `module app.m1_all_test

fn isLess<T: Ord>(a: T, b: T) -> Bool {
    return a < b
}

@test
fn testHexBinUnicodeLiterals() {
    let h: Int32 = 0x1A_2b
    assert h == 6699
    let b: Int32 = 0b1010_0101
    assert b == 165
    let negH: Int32 = -0x8000_0000
    assert negH == -2147483648
    let big: Int64 = 0x7FFF_FFFF_FFFF_FFFF
    assert big == 9223372036854775807
    let negBig: Int64 = -0x8000_0000_0000_0000
    assert negBig == -9223372036854775808

    let matched = match h {
        0x1A2B => true,
        _ => false
    }
    assert matched
    let matchedBin = match b {
        0b10100101 => true,
        _ => false
    }
    assert matchedBin

    let u1 = "\u{41}\u{3042}\u{1F600}"
    assert u1.len() == 8
    assert u1.byteAt(0) == 0x41
    assert u1.slice(0..<1) == "A"
    assert u1.slice(1..<4) == "\u{3042}"
    assert u1.slice(4..<8) == "\u{1F600}"
    let nul = "a\0b\$c"
    assert nul.len() == 5
    assert nul.byteAt(1) == 0
    assert nul.byteAt(3) == 0x24
}

@test
fn testInt32AndInt64MethodsAndAssocFns() {
    let max32: Int32 = 0x7FFF_FFFF
    let min32: Int32 = -0x8000_0000
    assert max32.wrappingAdd(1) == min32
    assert min32.wrappingSub(1) == max32
    assert max32.wrappingMul(2) == -2
    assert (42).toFloat64() == 42.0

    assert (0x0F0F).bitAnd(0x00FF) == 0x000F
    assert (0x0F00).bitOr(0x000F) == 0x0F0F
    assert (0x0F0F).bitXor(0x00FF) == 0x0FF0
    assert (0).bitNot() == -1
    assert (1).shl(31) == min32
    assert min32.shrU(31) == 1
    assert min32.shrS(31) == -1
    assert (0x1234_5678).rotl(8) == 0x3456_7812
    assert (0x1234_5678).rotr(8) == 0x7812_3456

    assert Int32.truncFrom(0x1_0000_002A) == 42
    assert Int32.tryFrom(123) == Some(123)
    assert Int32.tryFrom(0x1_0000_0000) == None

    let max64: Int64 = 0x7FFF_FFFF_FFFF_FFFF
    let min64: Int64 = -0x8000_0000_0000_0000
    assert max64.wrappingAdd(1) == min64
    assert min64.wrappingSub(1) == max64
    assert max64.wrappingMul(2) == -2
    let negOne64: Int64 = -1
    assert negOne64.mulHiU(-1) == -2
    let k64: Int64 = 1000
    assert k64.toFloat64() == 1000.0

    assert Int64.fromInt32(0xFF00) == 0xFF00
    let x64: Int64 = 0x0F0F
    let y64: Int64 = 0x00FF
    assert x64.bitAnd(y64) == 0x000F
    assert x64.bitOr(y64) == 0x0FFF
    assert x64.bitXor(y64) == 0x0FF0
    let zero64: Int64 = 0
    assert zero64.bitNot() == -1
    let one64: Int64 = 1
    assert one64.shl(63) == min64
    assert min64.shrU(63) == 1
    assert min64.shrS(63) == -1
    let v64: Int64 = 0x0123_4567_89AB_CDEF
    assert v64.rotl(16).rotr(16) == v64

    assert Int64.fromInt32(-1) == -1
    assert Int64.fromInt32Unsigned(-1) == 0x0000_0000_FFFF_FFFF
    assert Int64.fromHiLo(hi: 0x1234_5678, lo: -1) == 0x1234_5678_FFFF_FFFF
    assert Int64.fromHiLo(hi: -1, lo: -1) == -1

    let fHiLo = Int64.fromHiLo
    assert fHiLo(1, 2) == 0x0000_0001_0000_0002
    let fTrunc = Int32.truncFrom
    assert fTrunc(0x2_0000_0007) == 7
    let fTry = Int32.tryFrom
    assert fTry(99) == Some(99)
    let fWiden = Int64.fromInt32Unsigned
    assert fWiden(-1) == 4294967295
}

@test
fn testFloat64DualNaNCanonicalizationAndPredicates() {
    let canon: Int64 = 0x7FF8_0000_0000_0000
    let sNaN = Float64.fromBits(0x7FF0_0000_0000_0001)
    let negQNaN = Float64.fromBits(-0x0008_0000_0000_0000)
    let payloadNaN = Float64.fromBits(0x7FF8_0000_0000_1234)
    let divNaN = 0.0 / 0.0

    assert sNaN.isNaN()
    assert negQNaN.isNaN()
    assert payloadNaN.isNaN()
    assert divNaN.isNaN()
    assert sNaN.toBits() == canon
    assert negQNaN.toBits() == canon
    assert payloadNaN.toBits() == canon
    assert divNaN.toBits() == canon

    let posInf = 1.0 / 0.0
    let negInf = -1.0 / 0.0
    assert posInf.isInfinite()
    assert negInf.isInfinite()
    assert !posInf.isFinite()
    assert !divNaN.isFinite()
    assert (3.5).isFinite()
    assert !(3.5).isNaN()
    assert !(3.5).isInfinite()

    let negZero = -0.0
    let negZeroBits: Int64 = -0x8000_0000_0000_0000
    assert negZero.toBits() == negZeroBits
    assert Float64.fromBits(negZeroBits).toBits() == negZeroBits

    let fFromBits = Float64.fromBits
    assert fFromBits(0x3FF0_0000_0000_0000) == 1.0

    let nanList: List<Float64> = [divNaN]
    assert !(nanList == nanList)
    assert nanList != nanList
    let okList: List<Float64> = [1.0, 2.5]
    assert okList == okList
}

@test
fn testStringAndBytesMethods() {
    let s = "hello,world,sheer"
    assert s.byteAt(0) == 104
    assert s.getByte(0) == Some(104)
    assert s.getByte(-1) == None
    assert s.getByte(99) == None
    assert s.endsWith("sheer")
    assert !s.endsWith("hello")
    assert s.indexOf("world") == Some(6)
    assert s.indexOf("nope") == None
    assert s.split(",") == ["hello", "world", "sheer"]
    assert s.replace(old: ",", new: "-") == "hello-world-sheer"
    assert s.slice(6..<11) == "world"

    let raw = s.toBytes()
    assert !raw.isEmpty()
    assert raw.len() == 17
    assert raw.byteAt(0) == 104
    assert raw.get(0) == Some(104)
    assert raw.get(17) == None
    assert String.fromUtf8(raw) == Ok(s)

    let mut b = Bytes.withCapacity(8)
    assert b.isEmpty()
    b.push(65)
    b.push(66)
    let bSnap = b
    b.push(67)
    assert bSnap.len() == 2
    assert b.len() == 3
    let bAlias = b
    b.append(bAlias)
    assert b.len() == 6
    assert bAlias.len() == 3
    assert String.fromUtf8(b) == Ok("ABCABC")

    let b2 = Bytes.new().concat(bSnap)
    assert String.fromUtf8(b2) == Ok("AB")

    let fromOk = Bytes.fromList([0xE3, 0x81, 0x82])
    assert fromOk.isOk()
    let utfOk = String.fromUtf8(fromOk.unwrapOr(Bytes.new()))
    assert utfOk == Ok("\u{3042}")

    let fromBad = Bytes.fromList([1, 256])
    assert fromBad.isErr()

    let badUtf8Bytes = Bytes.fromList([0xFF, 0xFE]).unwrapOr(Bytes.new())
    assert String.fromUtf8(badUtf8Bytes).isErr()

    let fFromUtf8 = String.fromUtf8
    assert fFromUtf8(bSnap) == Ok("AB")
    let fNewBytes = Bytes.new
    assert fNewBytes().isEmpty()
    let fWithCap = Bytes.withCapacity
    assert fWithCap(8).isEmpty()
    let fFromList = Bytes.fromList
    assert fFromList([65]).isOk()
}

@test
fn testListMapSetOptionResultAndMapEntry() {
    let mut xs: List<Int32> = List.withCapacity(4)
    xs.push(1)
    xs.push(2)
    let xsSnap = xs
    xs.push(3)
    assert xsSnap == [1, 2]
    assert xs == [1, 2, 3]
    let popped1 = xs.pop()
    assert popped1 == Some(3)
    assert xs == [1, 2]
    let xsAfterPop = xs
    xs.push(99)
    assert xsAfterPop == [1, 2]
    assert xs == [1, 2, 99]

    let xsAlias = xs
    xs.append(xsAlias)
    assert xs == [1, 2, 99, 1, 2, 99]
    assert xsAlias == [1, 2, 99]
    let conc = xsSnap.concat([10, 20])
    assert conc == [1, 2, 10, 20]
    xs.clear()
    assert xs.isEmpty()
    let poppedEmpty = xs.pop()
    assert poppedEmpty == None

    let mut m: Map<String, Int32> = Map.new()
    m.insert(key: "a", value: 1)
    m.insert(key: "b", value: 2)
    m.insert(key: "c", value: 3)
    m.insert(key: "b", value: 20)
    assert m.keys() == ["a", "b", "c"]
    assert m.values() == [1, 20, 3]
    assert m.entries() == [
        MapEntry { key: "a", value: 1 },
        MapEntry { key: "b", value: 20 },
        MapEntry { key: "c", value: 3 }
    ]

    let mSnap = m
    let remA = m.remove("a")
    assert remA == Some(1)
    assert mSnap.len() == 3
    assert m.len() == 2
    assert m.keys() == ["b", "c"]
    m.insert(key: "a", value: 100)
    assert m.keys() == ["b", "c", "a"]
    assert m.values() == [20, 3, 100]

    let e1 = MapEntry { key: "a", value: 1 }
    let e2 = MapEntry { key: "a", value: 2 }
    assert e1.key == "a" && e1.value == 1
    assert e1 != e2
    assert isLess(a: e1, b: e2)
    assert !isLess(a: e2, b: e1)

    let mut sum: Int32 = 0
    let mut seenKeys: List<String> = []
    for entry in m {
        sum += entry.value
        seenKeys.push(entry.key)
    }
    assert sum == 123
    assert seenKeys == ["b", "c", "a"]
    assert forall entry in m => entry.value > 0
    assert exists entry in m => entry.key == "c" && entry.value == 3

    let mut nested: Map<List<Int32>, Int32> = Map.new()
    nested.insert(key: [1, 2], value: 10)
    nested.insert(key: [3, 4], value: 20)
    assert nested.get([1, 2]) == Some(10)
    assert nested.containsKey([3, 4])
    assert !nested.containsKey([2, 1])

    let mut es: Set<MapEntry<String, Int32>> = Set.new()
    es.insert(e1)
    es.insert(e2)
    assert es.len() == 2
    assert es.contains(e1)

    let oSome: Option<Int32> = Some(7)
    let oNone: Option<Int32> = None
    assert oSome.isSome() && !oSome.isNone()
    assert oNone.isNone() && !oNone.isSome()
    assert oSome.unwrapOr(0) == 7
    assert oNone.unwrapOr(42) == 42

    let rOk: Result<Int32, String> = Ok(9)
    let rErr: Result<Int32, String> = Err("bad")
    assert rOk.isOk() && !rOk.isErr()
    assert rErr.isErr() && !rErr.isOk()
    assert rOk.ok() == Some(9)
    assert rOk.err() == None
    assert rErr.ok() == None
    assert rErr.err() == Some("bad")
    assert rOk.unwrapOr(0) == 9
    assert rErr.unwrapOr(55) == 55
}

@test
fn testConcurrent32TasksCoWStress() effects { suspends } {
    let mut initList: List<Int32> = List.withCapacity(64)
    initList.push(100)
    initList.push(200)
    let baseList = initList

    let mut initBytes = Bytes.withCapacity(64)
    initBytes.push(1)
    initBytes.push(2)
    let baseBytes = initBytes

    let mut initMap: Map<Int32, Int32> = Map.new()
    initMap.insert(key: 0, value: 10)
    initMap.insert(key: 1, value: 20)
    let baseMap = initMap

    let mut initSet: Set<Int32> = Set.new()
    initSet.insert(10)
    initSet.insert(20)
    let baseSet = initSet

    let total = task scope {
        let mut tasks: List<Task<Int32>> = []
        for tid in 0..<32 {
            let t = spawn {
                let mut l = baseList
                let mut b = baseBytes
                let mut m = baseMap
                let mut s = baseSet

                for step in 0..<16 {
                    l.push(tid * 100 + step)
                    b.push((tid + step) % 256)
                    m.insert(key: 100 + step, value: tid + step)
                    s.insert(1000 + tid * 100 + step)
                }
                assert l.len() == 18
                assert l[0] == 100 && l[1] == 200
                assert l[17] == tid * 100 + 15

                assert b.len() == 18
                assert b.byteAt(0) == 1 && b.byteAt(1) == 2
                assert b.byteAt(17) == (tid + 15) % 256

                assert m.len() == 18
                assert m.get(0) == Some(10)
                assert m.get(115) == Some(tid + 15)

                assert s.len() == 18
                assert s.contains(10)
                assert s.contains(1000 + tid * 100 + 15)

                l[17]
            }
            tasks.push(t)
        }
        let mut acc: Int32 = 0
        for t in tasks {
            acc += t.await
        }
        acc
    }

    assert baseList == [100, 200]
    assert baseBytes.len() == 2 && baseBytes.byteAt(0) == 1 && baseBytes.byteAt(1) == 2
    assert baseMap.len() == 2 && baseMap.get(0) == Some(10) && baseMap.get(1) == Some(20)
    assert baseSet.len() == 2 && baseSet.contains(10) && baseSet.contains(20)
    assert total == 50080
}
`
	prog := checkSingleTestProg(t, src, "", true)

	// Gate check: determinism + LF-only + gofmt + Go 1.24 go/types (0 unused imports, 0 unsafe, 0 raw map range).
	opts := codegen.Options{Mode: codegen.ModeTest}
	out1, err := codegen.Generate(prog, opts)
	if err != nil {
		t.Fatalf("Generate 1 failed: %v", err)
	}
	out2, err := codegen.Generate(prog, opts)
	if err != nil {
		t.Fatalf("Generate 2 failed: %v", err)
	}
	if vs := gate.CheckCodegenOutputs("m1_all_test", out1, out2); len(vs) > 0 {
		t.Fatalf("gate.CheckCodegenOutputs violations: %+v", vs)
	}

	stdout, stderr, exitCode := buildAndRun(t, prog, opts, nil, nil)
	if exitCode != 0 || stderr != "" {
		t.Fatalf("M1 ModeTest binary failed: exitCode=%d\nstderr:\n%s\nstdout:\n%s", exitCode, stderr, stdout)
	}
	if !strings.Contains(stdout, "sheer test: 6 passed, 0 failed") {
		t.Fatalf("unexpected test summary:\n%s", stdout)
	}
}

func TestM1Codegen_Traps(t *testing.T) {
	src := `module app.m1_traps_test

@test
fn trapI32ShlOOB() {
    let _ = (1).shl(32)
}

@test
fn trapI32ShrUNeg() {
    let _ = (1).shrU(-1)
}

@test
fn trapI64ShrSOOB() {
    let x: Int64 = 1
    let _ = x.shrS(64)
}

@test
fn trapI64RotlNeg() {
    let x: Int64 = 1
    let _ = x.rotl(-1)
}

@test
fn trapStringSplitEmpty() {
    let _ = "abc".split("")
}

@test
fn trapStringReplaceEmpty() {
    let _ = "abc".replace(old: "", new: "x")
}

@test
fn trapStringSliceMidUtf8() {
    let s = "\u{3042}"
    let _ = s.slice(0..<1)
}

@test
fn trapStringByteAtOOB() {
    let _ = "hi".byteAt(2)
}

@test
fn trapBytesWithCapNeg() {
    let _ = Bytes.withCapacity(-1)
}

@test
fn trapBytesWithCapTooLarge() {
    let _ = Bytes.withCapacity(67108865)
}

@test
fn trapBytesPushOOB() {
    let mut b = Bytes.new()
    b.push(256)
}

@test
fn trapBytesByteAtOOB() {
    let b = Bytes.new()
    let _ = b.byteAt(0)
}
`
	prog := checkSingleTestProg(t, src, "", true)
	opts := codegen.Options{Mode: codegen.ModeTest}

	stdout, stderr, exitCode := buildAndRun(t, prog, opts, nil, nil)
	if exitCode != 1 || stderr != "" {
		t.Fatalf("expected exitCode=1 and empty stderr, got exitCode=%d stderr=%q\nstdout:\n%s", exitCode, stderr, stdout)
	}

	results, passed, failed := parseBinaryTestOutput(t, stdout)
	if passed != 0 || failed != 12 {
		t.Fatalf("expected 0 passed, 12 failed; got %d passed, %d failed\nstdout:\n%s", passed, failed, stdout)
	}
	for _, r := range results {
		if r.Passed {
			t.Errorf("test %s unexpectedly passed", r.FullName)
		}
		if r.TrapCode != "SHR-TRAP-BOUNDS" {
			t.Errorf("test %s trap code = %q, want SHR-TRAP-BOUNDS (detail=%q)", r.FullName, r.TrapCode, r.Detail)
		}
	}
}
