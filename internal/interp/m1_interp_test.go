package interp

import (
	"context"
	"fmt"
	"math"
	"testing"

	"github.com/sheerlang/sheer/internal/cst"
)

func evalInlineFn(t *testing.T, src, fnName string, args ...Value) Value {
	t.Helper()
	rt := checkInlineRuntime(t, "m1_test.sheer", src, "domain", false, Options{})
	val, trap := rt.EvalFunction(context.Background(), "m1_test", fnName, args, nil)
	if trap != nil {
		t.Fatalf("%s trapped unexpectedly: %v", fnName, trap)
	}
	return val
}

func evalInlineFnTrap(t *testing.T, src, fnName string, wantCode string, args ...Value) {
	t.Helper()
	rt := checkInlineRuntime(t, "m1_test.sheer", src, "domain", false, Options{})
	val, trap := rt.EvalFunction(context.Background(), "m1_test", fnName, args, nil)
	if trap == nil {
		t.Fatalf("%s returned %v, want trap %s", fnName, val, wantCode)
	}
	assertTrapCode(t, trap, wantCode)
}

func TestM1LiteralsAndStringEscapes(t *testing.T) {
	src := `module m1_test

pub fn testInts() -> Bool {
	let hex32: Int32 = 0x7FFF_FFFF
	let min32: Int32 = -0x8000_0000
	let paren64: Int64 = -(0x8000_0000)
	let bin32: Int32 = 0b1010_0101
	let negBin: Int32 = -0b1111
	let min64: Int64 = -0x8000_0000_0000_0000
	let max64: Int64 = 0x7FFF_FFFF_FFFF_FFFF

	let matched = match min32 {
		-0x8000_0000 => true,
		_ => false,
	}
	let matched64 = match paren64 {
		-2147483648 => true,
		_ => false,
	}
	let matchedBin = match bin32 {
		0b1010_0101 => true,
		_ => false,
	}

	return hex32 == 2147483647 && min32 == -2147483648 && paren64 == -2147483648 && bin32 == 165 && negBin == -15 && min64 == -9223372036854775808 && max64 == 9223372036854775807 && matched && matched64 && matchedBin
}

pub fn testStrings() -> Bool {
	let name = "sheer"
	let s = "A=\u{41}, lam=\u{03BB}, grin=\u{1F600}, nul=\0, dollar=\$, interp=${name}"
	let patOk = match "\u{41}\u{03BB}" {
		"Aλ" => true,
		_ => false,
	}
	let raw = """\n\t\u{41}\0${name}"""
	return s.startsWith("A=A, lam=λ, grin=😀, nul=") && s.endsWith(", dollar=$, interp=sheer") && s.byteAt(28) == 0 && patOk && raw.len() == 19 && raw.startsWith("\\n\\t\\u{41}\\0") && raw.endsWith("\${name}")
}
`
	if got := evalInlineFn(t, src, "testInts"); !EqualValues(got, TrueValue) {
		t.Fatalf("testInts() = %v, want true", got)
	}
	if got := evalInlineFn(t, src, "testStrings"); !EqualValues(got, TrueValue) {
		t.Fatalf("testStrings() = %v, want true", got)
	}
}

func TestM1Int32AndInt64PreludeMethods(t *testing.T) {
	src := `module m1_test

pub fn testInt32Ops() -> Bool {
	let max: Int32 = 0x7FFF_FFFF
	let min: Int32 = -0x8000_0000
	let wAdd = max.wrappingAdd(1) == min
	let wSub = min.wrappingSub(1) == max
	let wMul = (0x10000).wrappingMul(0x10000) == 0
	let f = (-42).toFloat64() == -42.0
	let bw = (0xF0).bitAnd(0x3C) == 0x30 && (0xF0).bitOr(0x0F) == 0xFF && (0xFF).bitXor(0x0F) == 0xF0 && (0).bitNot() == -1
	let shifts = (1).shl(31) == min && min.shrU(31) == 1 && min.shrS(31) == -1 && (1).rotl(31) == min && min.rotr(31) == 1 && (0x1234_5678).rotl(4) == 0x2345_6781 && (0x2345_6781).rotr(4) == 0x1234_5678
	let conv = Int32.truncFrom(0x1_0000_002A) == 42 && Int32.truncFrom(0xFFFF_FFFF) == -1 && Int32.tryFrom(2147483647) == Some(2147483647) && Int32.tryFrom(-2147483648) == Some(-2147483648) && Int32.tryFrom(2147483648) == None && Int32.tryFrom(-2147483649) == None
	return wAdd && wSub && wMul && f && bw && shifts && conv
}

pub fn testInt64Ops() -> Bool {
	let max: Int64 = 0x7FFF_FFFF_FFFF_FFFF
	let min: Int64 = -0x8000_0000_0000_0000
	let one: Int64 = 1
	let zero: Int64 = 0
	let neg1: Int64 = -1
	let wAdd = max.wrappingAdd(1) == min
	let wSub = min.wrappingSub(1) == max
	let wMul = (0x1_0000_0000).wrappingMul(0x1_0000_0000) == 0
	let hi = neg1.mulHiU(neg1) == -2 && (0x1_0000_0000).mulHiU(0x1_0000_0000) == 1
	let fromI32 = Int64.fromInt32(-1) == -1 && Int64.fromInt32Unsigned(-1) == 0xFFFF_FFFF && Int64.fromHiLo(hi: 0x1234_5678, lo: -1) == 0x1234_5678_FFFF_FFFF && Int64.fromHiLo(hi: -0x8000_0000, lo: 0) == min && Int64.fromHiLo(hi: -1, lo: -1) == -1
	let f = (1000000000000).toFloat64() == 1000000000000.0
	let bw = (0x1_0000_000F).bitAnd(0x0_0000_000F) == 0x0F && (0x1_0000_0000).bitOr(0x55) == 0x1_0000_0055 && (0x1_0000_00FF).bitXor(0x0F) == 0x1_0000_00F0 && zero.bitNot() == -1
	let shifts = one.shl(63) == min && min.shrU(63) == 1 && min.shrS(63) == -1 && one.rotl(63) == min && min.rotr(63) == 1 && one.rotl(0) == 1 && one.rotr(0) == 1
	return wAdd && wSub && wMul && hi && fromI32 && f && bw && shifts
}

pub fn trapShift32Neg() -> Int32 {
	return (1).shl(-1)
}

pub fn trapShift32High() -> Int32 {
	return (1).shl(32)
}

pub fn trapRot32High() -> Int32 {
	return (1).rotl(32)
}

pub fn trapShift64Neg() -> Int64 {
	let x: Int64 = 1
	return x.shrU(-1)
}

pub fn trapShift64High() -> Int64 {
	let x: Int64 = 1
	return x.shrS(64)
}

pub fn trapRot64High() -> Int64 {
	let x: Int64 = 1
	return x.rotr(64)
}

pub fn trapNormalAddOverflow() -> Int32 {
	return 0x7FFF_FFFF + 1
}
`
	if got := evalInlineFn(t, src, "testInt32Ops"); !EqualValues(got, TrueValue) {
		t.Fatalf("testInt32Ops() = %v, want true", got)
	}
	if got := evalInlineFn(t, src, "testInt64Ops"); !EqualValues(got, TrueValue) {
		t.Fatalf("testInt64Ops() = %v, want true", got)
	}
	for _, fn := range []string{"trapShift32Neg", "trapShift32High", "trapRot32High", "trapShift64Neg", "trapShift64High", "trapRot64High"} {
		evalInlineFnTrap(t, src, fn, TrapBounds)
	}
	evalInlineFnTrap(t, src, "trapNormalAddOverflow", TrapOverflow)
}

func TestM1Float64CanonicalNaNAndListNaNEquality(t *testing.T) {
	// Opus B5: dual NaN canonicalization on both fromBits and toBits
	span := cst.Span{}
	for _, rawBits := range []uint64{
		0xFFF8000000000001, // negative qNaN with payload
		0x7FF0000000000001, // signaling NaN
		0x7FFFFFFFFFFFFFFF, // all-ones payload NaN
		0xFFF0000000000001, // negative signaling NaN
	} {
		fVal, trap := EvalPreludeAssocFn("Float64", "fromBits", []Value{Int64Val(int64(rawBits))}, span)
		if trap != nil {
			t.Fatalf("Float64.fromBits(0x%X) trapped: %v", rawBits, trap)
		}
		_, bitsVal, trap := EvalPreludeMethod(fVal, "toBits", nil, span)
		if trap != nil {
			t.Fatalf("toBits trapped: %v", trap)
		}
		if bitsVal != Int64Val(int64(canonicalNaNBits)) {
			t.Fatalf("fromBits(0x%X).toBits() = 0x%X, want 0x%X", rawBits, uint64(bitsVal.(Int64Val)), canonicalNaNBits)
		}

		direct := Float64Val(math.Float64frombits(rawBits))
		_, directBits, trap := EvalPreludeMethod(direct, "toBits", nil, span)
		if trap != nil || directBits != Int64Val(int64(canonicalNaNBits)) {
			t.Fatalf("direct Float64(0x%X).toBits() = (%v, %v), want 0x%X", rawBits, directBits, trap, canonicalNaNBits)
		}
	}

	// End-to-end Sheer check for Float64 methods + Opus L1 List<Float64> NaN == NaN
	src := `module m1_test

pub fn testFloat64() -> Bool {
	let canonBits: Int64 = 0x7FF8_0000_0000_0000
	let negQNaNBits = Int64.fromHiLo(hi: -0x0008_0000, lo: 1)
	let sNaNBits: Int64 = 0x7FF0_0000_0000_0001
	let negZeroBits: Int64 = -0x8000_0000_0000_0000
	let posInfBits: Int64 = 0x7FF0_0000_0000_0000
	let negInfBits = Int64.fromHiLo(hi: -0x0010_0000, lo: 0)

	let qn = Float64.fromBits(negQNaNBits)
	let sn = Float64.fromBits(sNaNBits)
	let nz = Float64.fromBits(negZeroBits)
	let pinf = Float64.fromBits(posInfBits)
	let ninf = Float64.fromBits(negInfBits)

	let xs: List<Float64> = [qn]
	let ys = xs
	let nanListEqSelf = xs == xs
	let nanListEqCopy = xs == ys

	return qn.isNaN() && !qn.isFinite() && !qn.isInfinite() && qn.toBits() == canonBits && sn.isNaN() && sn.toBits() == canonBits && nz == 0.0 && nz.toBits() == negZeroBits && nz.isFinite() && !nz.isNaN() && !nz.isInfinite() && pinf.isInfinite() && !pinf.isFinite() && !pinf.isNaN() && ninf.isInfinite() && !ninf.isFinite() && !ninf.isNaN() && !nanListEqSelf && !nanListEqCopy
}
`
	if got := evalInlineFn(t, src, "testFloat64"); !EqualValues(got, TrueValue) {
		t.Fatalf("testFloat64() = %v, want true", got)
	}
}

func TestM1StringPreludeMethodsAndTraps(t *testing.T) {
	src := `module m1_test

pub fn testStringOps() -> Bool {
	let s = "a\u{1F600}b"
	let b0 = s.byteAt(0) == 97
	let b5 = s.byteAt(5) == 98
	let g0 = s.getByte(0) == Some(97)
	let gOob = s.getByte(6) == None && s.getByte(-1) == None
	let sl1 = s.slice(0..<1) == "a"
	let sl2 = s.slice(1..<5) == "\u{1F600}"
	let sl3 = s.slice(5..<6) == "b"
	let slEmpty = s.slice(1..<1) == ""

	let bs = s.toBytes()
	let roundTrip = match String.fromUtf8(bs) {
		Ok(t) => t == s,
		Err(_) => false,
	}
	let badUtf8 = match Bytes.fromList([0xFF, 0xFE]) {
		Ok(bad) => match String.fromUtf8(bad) {
			Ok(_) => false,
			Err(msg) => msg == "invalid UTF-8 byte sequence",
		},
		Err(_) => false,
	}

	let ew = "hello.sheer".endsWith(".sheer") && !"hello.sheer".endsWith(".go")
	let idx = "hello sheer".indexOf("sheer") == Some(6) && "hello sheer".indexOf("xyz") == None && "hello".indexOf("") == Some(0)
	let parts = "a,b,,c".split(",")
	let splitOk = parts == ["a", "b", "", "c"]
	let rep = "foo bar foo".replace(old: "foo", new: "baz") == "baz bar baz"

	return b0 && b5 && g0 && gOob && sl1 && sl2 && sl3 && slEmpty && roundTrip && badUtf8 && ew && idx && splitOk && rep
}

pub fn trapByteAtOob() -> Int32 {
	return "hi".byteAt(2)
}

pub fn trapSliceMidUtf8Lo() -> String {
	return "a\u{1F600}b".slice(2..<5)
}

pub fn trapSliceMidUtf8Hi() -> String {
	return "a\u{1F600}b".slice(1..<3)
}

pub fn trapSplitEmptySep() -> List<String> {
	return "abc".split("")
}

pub fn trapReplaceEmptyOld() -> String {
	return "abc".replace(old: "", new: "x")
}
`
	if got := evalInlineFn(t, src, "testStringOps"); !EqualValues(got, TrueValue) {
		t.Fatalf("testStringOps() = %v, want true", got)
	}
	for _, fn := range []string{"trapByteAtOob", "trapSliceMidUtf8Lo", "trapSliceMidUtf8Hi", "trapSplitEmptySep", "trapReplaceEmptyOld"} {
		evalInlineFnTrap(t, src, fn, TrapBounds)
	}
}

func TestM1BytesAndListCASCoW(t *testing.T) {
	src := `module m1_test

pub fn testBytesOps() -> Bool {
	let mut b = Bytes.withCapacity(8)
	let empty0 = b.isEmpty() && b.len() == 0
	b.push(65)
	b.push(66)
	let snap = b
	b.append(snap)
	let okAfterAppend = b.len() == 4 && b.byteAt(0) == 65 && b.byteAt(1) == 66 && b.byteAt(2) == 65 && b.byteAt(3) == 66 && snap.len() == 2 && snap.get(1) == Some(66) && snap.get(2) == None

	let c = snap.concat(b)
	let okConcat = c.len() == 6 && c.byteAt(0) == 65 && c.byteAt(5) == 66

	let sl = c.slice(1..<4)
	let cp = sl.compact()
	let okSlice = sl == cp && sl.len() == 3 && sl.byteAt(0) == 66 && sl.byteAt(2) == 66

	let fromOk = match Bytes.fromList([0, 127, 255]) {
		Ok(v) => v.len() == 3 && v.byteAt(0) == 0 && v.byteAt(2) == 255,
		Err(_) => false,
	}
	let fromBadNeg = match Bytes.fromList([1, -1]) {
		Ok(_) => false,
		Err(msg) => msg == "byte value out of range 0..255",
	}
	let fromBadHigh = match Bytes.fromList([256]) {
		Ok(_) => false,
		Err(msg) => msg == "byte value out of range 0..255",
	}

	let n = Bytes.new()
	return empty0 && okAfterAppend && okConcat && okSlice && fromOk && fromBadNeg && fromBadHigh && n.isEmpty()
}

pub fn testListOps() -> Bool {
	let mut xs: List<Int32> = List.withCapacity(8)
	xs.push(1)
	xs.push(2)
	let snap = xs
	xs.append(snap)
	let okAppend = xs == [1, 2, 1, 2] && snap == [1, 2]

	let snap2 = xs
	let p1 = xs.pop()
	let p2 = xs.pop()
	xs.push(99)
	let okPop = p1 == Some(2) && p2 == Some(1) && xs == [1, 2, 99] && snap2 == [1, 2, 1, 2]

	let cat = snap.concat([3, 4])
	let mut ys = snap2
	ys.clear()
	let popEmpty = ys.pop()
	ys.push(7)
	let okClear = cat == [1, 2, 3, 4] && popEmpty == None && ys == [7] && snap2 == [1, 2, 1, 2]

	return okAppend && okPop && okClear
}

pub fn trapBytesCapNeg() -> Bytes {
	return Bytes.withCapacity(-1)
}

pub fn trapBytesCapTooBig() -> Bytes {
	return Bytes.withCapacity(67108865)
}

pub fn trapBytesPushNeg() -> Unit {
	let mut b = Bytes.new()
	b.push(-1)
}

pub fn trapBytesPush256() -> Unit {
	let mut b = Bytes.new()
	b.push(256)
}

pub fn trapBytesByteAtOob() -> Int32 {
	let b = Bytes.new()
	return b.byteAt(0)
}
`
	if got := evalInlineFn(t, src, "testBytesOps"); !EqualValues(got, TrueValue) {
		t.Fatalf("testBytesOps() = %v, want true", got)
	}
	if got := evalInlineFn(t, src, "testListOps"); !EqualValues(got, TrueValue) {
		t.Fatalf("testListOps() = %v, want true", got)
	}
	for _, fn := range []string{"trapBytesCapNeg", "trapBytesCapTooBig", "trapBytesPushNeg", "trapBytesPush256", "trapBytesByteAtOob"} {
		evalInlineFnTrap(t, src, fn, TrapBounds)
	}

	// Direct Go-level CAS watermark invariants (Opus L2) + self-append safety:
	span := cst.Span{}
	lv, trap := EvalPreludeAssocFn("List", "withCapacity", []Value{Int32Val(8)}, span)
	if trap != nil {
		t.Fatalf("List.withCapacity failed: %v", trap)
	}
	origBuf := lv.(*ListVal).buf
	lv, _, _ = EvalPreludeMethod(lv, "push", []Value{Int32Val(10)}, span)
	lv, _, _ = EvalPreludeMethod(lv, "push", []Value{Int32Val(20)}, span)
	if lv.(*ListVal).buf != origBuf || origBuf.claimed.Load() != 2 {
		t.Fatalf("expected CAS in-place append on unique owner; bufSame=%v claimed=%d", lv.(*ListVal).buf == origBuf, origBuf.claimed.Load())
	}
	// Self-append xs.append(xs) directly on CAS-backed ListVal
	lvSelf, _, trap := EvalPreludeMethod(lv, "append", []Value{lv}, span)
	if trap != nil || !EqualValues(lvSelf, &ListVal{Elems: []Value{Int32Val(10), Int32Val(20), Int32Val(10), Int32Val(20)}}) {
		t.Fatalf("List self-append failed: (%v, %v)", lvSelf, trap)
	}
	if !EqualValues(lv, &ListVal{Elems: []Value{Int32Val(10), Int32Val(20)}}) {
		t.Fatalf("original List mutated on self-append: %v", lv)
	}

	// Self-append b.append(b) directly on CAS-backed BytesVal
	bv, _ := EvalPreludeAssocFn("Bytes", "withCapacity", []Value{Int32Val(8)}, span)
	bv, _, _ = EvalPreludeMethod(bv, "push", []Value{Int32Val(65)}, span)
	bv, _, _ = EvalPreludeMethod(bv, "push", []Value{Int32Val(66)}, span)
	bvSelf, _, trap := EvalPreludeMethod(bv, "append", []Value{bv}, span)
	if trap != nil || !EqualValues(bvSelf, &BytesVal{Data: []byte{65, 66, 65, 66}}) {
		t.Fatalf("Bytes self-append failed: (%v, %v)", bvSelf, trap)
	}
	if !EqualValues(bv, &BytesVal{Data: []byte{65, 66}}) {
		t.Fatalf("original Bytes mutated on self-append: %v", bv)
	}

	// pop / slice / clear NEVER decrement buf.claimed
	claimedBefore := origBuf.claimed.Load()
	popped, _, _ := EvalPreludeMethod(lvSelf, "pop", nil, span)
	if origBuf.claimed.Load() != claimedBefore {
		t.Fatalf("pop decremented buf.claimed from %d to %d (violates Opus L2)", claimedBefore, origBuf.claimed.Load())
	}
	_, _, _ = EvalPreludeMethod(lvSelf, "slice", []Value{&RangeVal{Start: 0, End: 2}}, span)
	if origBuf.claimed.Load() != claimedBefore {
		t.Fatalf("slice decremented buf.claimed from %d to %d (violates Opus L2)", claimedBefore, origBuf.claimed.Load())
	}
	_, _, _ = EvalPreludeMethod(lvSelf, "clear", nil, span)
	if origBuf.claimed.Load() != claimedBefore {
		t.Fatalf("clear decremented buf.claimed from %d to %d (violates Opus L2)", claimedBefore, origBuf.claimed.Load())
	}
	afterPopPush, _, _ := EvalPreludeMethod(popped, "push", []Value{Int32Val(99)}, span)
	if afterPopPush.(*ListVal).buf == origBuf {
		t.Fatalf("push after pop reused claimed slot!")
	}
	if !EqualValues(lvSelf, &ListVal{Elems: []Value{Int32Val(10), Int32Val(20), Int32Val(10), Int32Val(20)}}) {
		t.Fatalf("lvSelf was corrupted after popped.push: %v", lvSelf)
	}

	// Zero-value & nil ListVal / BytesVal safety
	var nilList *ListVal
	var nilBytes *BytesVal
	for _, m := range []string{"len", "isEmpty", "pop", "clear", "compact"} {
		if _, _, tr := EvalPreludeMethod(nilList, m, nil, span); tr != nil {
			t.Fatalf("nilList.%s trapped: %v", m, tr)
		}
	}
	if _, _, tr := EvalPreludeMethod(nilList, "push", []Value{Int32Val(1)}, span); tr != nil {
		t.Fatalf("nilList.push trapped: %v", tr)
	}
	for _, m := range []string{"len", "isEmpty", "compact"} {
		if _, _, tr := EvalPreludeMethod(nilBytes, m, nil, span); tr != nil {
			t.Fatalf("nilBytes.%s trapped: %v", m, tr)
		}
	}
	if _, _, tr := EvalPreludeMethod(nilBytes, "push", []Value{Int32Val(65)}, span); tr != nil {
		t.Fatalf("nilBytes.push trapped: %v", tr)
	}
}

func TestM1MapDenseIndexMapOrderAndIteration(t *testing.T) {
	src := `module m1_test

pub fn testMapOrderAndIter() -> Bool {
	let mut m: Map<String, Int32> = Map.new()
	m.insert(key: "a", value: 1)
	m.insert(key: "b", value: 2)
	m.insert(key: "c", value: 3)
	m.insert(key: "b", value: 20)
	let ks1 = m.keys()
	let vs1 = m.values()

	let rem = m.remove("b")
	m.insert(key: "b", value: 200)
	let ks2 = m.keys()
	let vs2 = m.values()

	let es = m.entries()
	let entriesOk = es.len() == 3 && es[0].key == "a" && es[0].value == 1 && es[1].key == "c" && es[1].value == 3 && es[2].key == "b" && es[2].value == 200

	let mut seenKeys: List<String> = []
	let mut sum: Int32 = 0
	for entry in m {
		seenKeys.push(entry.key)
		sum += entry.value
		m.insert(key: "extra", value: 999)
	}
	let forOk = seenKeys == ["a", "c", "b"] && sum == 204 && m.len() == 4

	let allPos = forall e in m => e.value > 0
	let has200 = exists e in m => e.key == "b" && e.value == 200
	let noNeg = !(exists e in m => e.value < 0)

	let mut m2: Map<String, Int32> = Map.new()
	m2.insert(key: "extra", value: 999)
	m2.insert(key: "b", value: 200)
	m2.insert(key: "c", value: 3)
	m2.insert(key: "a", value: 1)
	let eqCheck = !(m == m2) && m.sameEntries(m2)

	return ks1 == ["a", "b", "c"] && vs1 == [1, 20, 3] && rem == Some(20) && ks2 == ["a", "c", "b"] && vs2 == [1, 3, 200] && entriesOk && forOk && allPos && has200 && noNeg && eqCheck
}
`
	if got := evalInlineFn(t, src, "testMapOrderAndIter"); !EqualValues(got, TrueValue) {
		t.Fatalf("testMapOrderAndIter() = %v, want true", got)
	}

	// Stress test dense MapVal & SetVal growth, rehash, overwrite, remove, re-insert, and -0.0/+0.0 key hashing.
	m := &MapVal{}
	s := &SetVal{}
	for i := 0; i < 400; i++ {
		k := StringVal(fmt.Sprintf("key-%03d", i))
		m.Insert(k, Int32Val(int32(i)))
		s.Insert(k)
	}
	if len(m.Entries) != 400 || len(s.Elems) != 400 {
		t.Fatalf("unexpected len after 400 inserts: map=%d set=%d", len(m.Entries), len(s.Elems))
	}
	for i := 0; i < 400; i += 2 {
		k := StringVal(fmt.Sprintf("key-%03d", i))
		if v, ok := m.Remove(k); !ok || v != Int32Val(int32(i)) {
			t.Fatalf("m.Remove(%s) = (%v, %v)", k, v, ok)
		}
		if !s.Remove(k) {
			t.Fatalf("s.Remove(%s) = false", k)
		}
	}
	if len(m.Entries) != 200 || len(s.Elems) != 200 {
		t.Fatalf("unexpected len after removes: map=%d set=%d", len(m.Entries), len(s.Elems))
	}
	for idx, i := 0, 1; i < 400; idx, i = idx+1, i+2 {
		wantK := StringVal(fmt.Sprintf("key-%03d", i))
		if m.Entries[idx].Key != wantK || m.Entries[idx].Val != Int32Val(int32(i)) {
			t.Fatalf("map entry %d = %v, want %s:%d", idx, m.Entries[idx], wantK, i)
		}
		if got, ok := m.Get(wantK); !ok || got != Int32Val(int32(i)) {
			t.Fatalf("m.Get(%s) = (%v, %v)", wantK, got, ok)
		}
		if s.Elems[idx] != wantK || !s.Contains(wantK) {
			t.Fatalf("set elem %d mismatch", idx)
		}
	}

	// Verify -0.0 and +0.0 hash identically and match as Map keys
	fm := &MapVal{}
	fm.Insert(Float64Val(math.Copysign(0, -1)), Int32Val(1))
	fm.Insert(Float64Val(0.0), Int32Val(2))
	if len(fm.Entries) != 1 {
		t.Fatalf("-0.0 and +0.0 created duplicate entries in MapVal: %v", fm)
	}
	if got, ok := fm.Get(Float64Val(0.0)); !ok || got != Int32Val(2) {
		t.Fatalf("fm.Get(+0.0) = (%v, %v), want (2, true)", got, ok)
	}
}

func TestM1OptionResultAndFirstClassAssocFns(t *testing.T) {
	src := `module m1_test

pub fn testOptionResult() -> Bool {
	let s: Option<Int32> = Some(42)
	let n: Option<Int32> = None
	let optOk = s.isSome() && !s.isNone() && s.unwrapOr(0) == 42 && !n.isSome() && n.isNone() && n.unwrapOr(99) == 99

	let okv: Result<Int32, String> = Ok(7)
	let errv: Result<Int32, String> = Err("boom")
	let resOk = okv.isOk() && !okv.isErr() && okv.ok() == Some(7) && okv.err() == None && okv.unwrapOr(0) == 7 && !errv.isOk() && errv.isErr() && errv.ok() == None && errv.err() == Some("boom") && errv.unwrapOr(5) == 5

	return optOk && resOk
}

pub fn testFirstClassAssocFns() -> Bool {
	let fFrom32 = Int64.fromInt32
	let fFrom32U = Int64.fromInt32Unsigned
	let fHiLo = Int64.fromHiLo
	let fTrunc = Int32.truncFrom
	let fTry = Int32.tryFrom
	let fBits = Float64.fromBits
	let fUtf8 = String.fromUtf8
	let fBytesNew = Bytes.new
	let fBytesCap = Bytes.withCapacity
	let fBytesFrom = Bytes.fromList

	let b0 = fBytesNew()
	let b1 = fBytesCap(4)
	let utfOk = match fBytesFrom([104, 105]) {
		Ok(bs) => fUtf8(bs) == Ok("hi"),
		Err(_) => false,
	}

	return fFrom32(-1) == -1 && fFrom32U(-1) == 0xFFFF_FFFF && fHiLo(1, 2) == 0x1_0000_0002 && fTrunc(0x1_0000_0007) == 7 && fTry(123) == Some(123) && fBits(0x3FF0_0000_0000_0000) == 1.0 && b0.isEmpty() && b1.isEmpty() && utfOk
}
`
	if got := evalInlineFn(t, src, "testOptionResult"); !EqualValues(got, TrueValue) {
		t.Fatalf("testOptionResult() = %v, want true", got)
	}
	if got := evalInlineFn(t, src, "testFirstClassAssocFns"); !EqualValues(got, TrueValue) {
		t.Fatalf("testFirstClassAssocFns() = %v, want true", got)
	}
}

func TestM1ConcurrentTaskScopeCoWStress(t *testing.T) {
	src := `module m1_test

fn worker(
	id: Int32,
	baseList: List<Int32>,
	baseBytes: Bytes,
	baseMap: Map<String, Int32>,
	baseSet: Set<Int32>
) -> Bool {
	let mut xs = baseList
	xs.push(id)
	xs.append([id + 100, id + 200])
	let sl = xs.slice(1..<5)
	let popped = xs.pop()
	xs.push(id + 300)

	let mut bs = baseBytes
	bs.push(id)
	bs.append(baseBytes)
	let bsl = bs.slice(0..<4)

	let mut mp = baseMap
	mp.insert(key: "k${id}", value: id)
	mp.insert(key: "shared", value: id + 1000)
	let _ = mp.remove("drop")

	let mut st = baseSet
	st.insert(id + 500)
	let _ = st.remove(2)

	return xs.len() == 6 && xs[0] == 10 && xs[1] == 20 && xs[2] == 30 && xs[3] == id && xs[4] == id + 100 && xs[5] == id + 300 && sl.len() == 4 && sl[0] == 20 && popped == Some(id + 200) && bs.len() == 7 && bs.byteAt(0) == 1 && bs.byteAt(3) == id && bsl.len() == 4 && mp.get("k${id}") == Some(id) && mp.get("shared") == Some(id + 1000) && !mp.containsKey("drop") && st.contains(id + 500) && !st.contains(2) && st.contains(1)
}

pub fn runStress() -> Bool
	effects { suspends }
{
	let mut initList: List<Int32> = List.withCapacity(16)
	initList.push(10)
	initList.push(20)
	initList.push(30)
	let baseList = initList

	let mut initBytes = Bytes.withCapacity(16)
	initBytes.push(1)
	initBytes.push(2)
	initBytes.push(3)
	let baseBytes = initBytes

	let mut initMap: Map<String, Int32> = Map.new()
	initMap.insert(key: "shared", value: 0)
	initMap.insert(key: "drop", value: -1)
	let baseMap = initMap

	let mut initSet: Set<Int32> = Set.new()
	initSet.insert(1)
	initSet.insert(2)
	initSet.insert(3)
	let baseSet = initSet

	let allWorkersOk = task scope {
		let mut tasks: List<Task<Bool>> = List.new()
		for i in 0..<32 {
			let id = i
			let h = spawn {
				worker(id: id, baseList: baseList, baseBytes: baseBytes, baseMap: baseMap, baseSet: baseSet)
			}
			tasks.push(h)
		}
		let mut ok = true
		for taskHandle in tasks {
			if !taskHandle.await {
				ok = false
			}
		}
		ok
	}

	return allWorkersOk && baseList == [10, 20, 30] && baseBytes.len() == 3 && baseBytes.byteAt(0) == 1 && baseBytes.byteAt(1) == 2 && baseBytes.byteAt(2) == 3 && baseMap.len() == 2 && baseMap.get("shared") == Some(0) && baseMap.get("drop") == Some(-1) && baseSet.len() == 3 && baseSet.contains(1) && baseSet.contains(2) && baseSet.contains(3)
}
`
	if got := evalInlineFn(t, src, "runStress"); !EqualValues(got, TrueValue) {
		t.Fatalf("runStress() = %v, want true", got)
	}
}
