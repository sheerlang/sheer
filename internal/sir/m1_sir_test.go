package sir

import (
	"testing"

	"github.com/sheerlang/sheer/internal/cst"
)

func checkSingleFileM1(t *testing.T, src string) *Program {
	t.Helper()
	return CheckFiles(nil, []*FileInput{
		{RelPath: "app/m1.sheer", Source: src, Layer: ""},
	}, CheckOptions{})
}

func countDiagCode(diags []cst.Diagnostic, code string) int {
	n := 0
	for _, d := range diags {
		if d.Code == code {
			n++
		}
	}
	return n
}

// -----------------------------------------------------------------------------
// 1. Inductive Inhabitation Check (SHR-TYPE-UNINHABITED & Opus L4)
// -----------------------------------------------------------------------------

func TestM1_Inhabitation_UninhabitedDecls(t *testing.T) {
	tests := []struct {
		name string
		src  string
	}{
		{
			name: "empty_enum_Void",
			src: `module app.t
pub enum Void {}
`,
		},
		{
			name: "self_recursive_enum_Bad",
			src: `module app.t
pub enum Bad {
    A(Bad),
}
`,
		},
		{
			name: "generic_self_recursive_enum_BadT",
			src: `module app.t
pub enum Bad<T> {
    A(Bad<T>),
}
`,
		},
		{
			name: "mutual_struct_enum_cycle",
			src: `module app.t
pub struct S {
    pub e: E,
}
pub enum E {
    A(S),
}
`,
		},
		{
			name: "partial_generic_and_sneaky",
			src: `module app.t
pub enum Partial<A, B> {
    Keep(A),
}
pub enum Sneaky<X> {
    Go(Partial<Sneaky<X>, X>),
}
`,
		},
		{
			name: "swapped_params_mutual_uninhabited",
			src: `module app.t
pub enum SwapA<X, Y> {
    Next(SwapB<Y, X>),
}
pub enum SwapB<X, Y> {
    Next(SwapA<Y, X>),
}
`,
		},
		{
			name: "swapped_params_partial_loop",
			src: `module app.t
pub enum A<X, Y> {
    Base(X),
    Step(B<Y, X>),
}
pub enum B<U, V> {
    Step(A<V, U>),
}
pub enum Loop {
    Go(A<Loop, Int32>),
}
`,
		},
		{
			name: "polymorphic_recursion_Nest_no_base",
			src: `module app.t
pub struct Pair<A, B> {
    pub a: A,
    pub b: B,
}
pub enum Nest<T> {
    More(Nest<Pair<T, T>>),
}
`,
		},
		{
			name: "polymorphic_recursion_Nest_List_no_base",
			src: `module app.t
pub enum Nest<T> {
    More(Nest<List<T>>),
}
`,
		},
		{
			name: "actor_self_uninhabited_state_Opus_L4",
			src: `module app.t
pub actor BadActor(x: Int32) {
    state me: BadActor = BadActor(x)
}
`,
		},
		{
			name: "actor_generic_uninhabited_state_Opus_L4",
			src: `module app.t
pub struct Box<T> {
    pub v: T,
}
pub actor BadActor(x: Int32) {
    state b: Box<BadActor> = Box { v: BadActor(x) }
}
`,
		},
		{
			name: "actor_partial_generic_uninhabited_state_Opus_L4",
			src: `module app.t
pub enum Partial<A, B> {
    Keep(A),
}
pub actor BadActor(x: Int32) {
    state s: Partial<BadActor, Int32> = Partial.Keep(BadActor(x))
}
`,
		},
		{
			name: "actor_ctor_param_uninhabited",
			src: `module app.t
pub struct Box<T> {
    pub v: T,
}
pub actor BadCtor(b: Box<BadCtor>) {
    state count: Int32 = 0
}
`,
		},
		{
			name: "uninhabited_via_MapEntry",
			src: `module app.t
pub enum BadEntry {
    Node(MapEntry<BadEntry, Int32>),
}
`,
		},
		{
			name: "uninhabited_via_Range",
			src: `module app.t
pub enum BadRange {
    Node(Range<BadRange>),
}
`,
		},
		{
			name: "uninhabited_via_Result_both_bad",
			src: `module app.t
pub enum BadRes {
    Node(Result<BadRes, BadRes>),
}
`,
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			prog := checkSingleFileM1(t, tc.src)
			requireHasDiagCode(t, prog, "SHR-TYPE-UNINHABITED")
			if hasDiagCode(prog.Diagnostics, "SHR-TYPE-CYCLE") {
				t.Fatalf("did not expect SHR-TYPE-CYCLE alongside SHR-TYPE-UNINHABITED:\n%s", diagSummary(prog.Diagnostics))
			}
		})
	}
}

func TestM1_Inhabitation_ValidInhabitedTypes(t *testing.T) {
	src := `module app.inhabited_ok

pub struct Rose {
    pub value: Int32,
    pub kids: List<Rose>,
}

pub enum OptTree {
    Node(Option<OptTree>),
}

pub enum ResultTree {
    Node(Result<ResultTree, Int32>),
}

pub struct MapNode {
    pub children: Map<String, MapNode>,
}

pub struct SetNode {
    pub elems: Set<SetNode>,
}

pub struct FnNode {
    pub cb: fn(FnNode) -> Int32,
}

pub enum SwapGoodA<X, Y> {
    Base(X),
    Step(SwapGoodB<Y, X>),
}

pub enum SwapGoodB<U, V> {
    Step(SwapGoodA<V, U>),
}

pub enum GoodLoop {
    Go(SwapGoodA<Int32, GoodLoop>),
}

pub actor OkActor(initial: Int32) {
    state count: Int32 = initial
    state peer: Option<OkActor> = None
}
`
	prog := checkSingleFileM1(t, src)
	requireNoErrors(t, prog)

	// Polymorphic recursion with a base case is inhabited (flagged only by SHR-TYPE-POLYREC,
	// never falsely flagged with SHR-TYPE-UNINHABITED).
	polyRecInhab := `module app.polyrec_inhab
pub enum NestGood<T> {
    Leaf(T),
    More(NestGood<List<T>>),
}
`
	polyProg := checkSingleFileM1(t, polyRecInhab)
	if hasDiagCode(polyProg.Diagnostics, "SHR-TYPE-UNINHABITED") {
		t.Fatalf("did not expect SHR-TYPE-UNINHABITED for inhabited NestGood:\n%s", diagSummary(polyProg.Diagnostics))
	}
}

func TestM1_Inhabitation_NoDuplicateOnValueTypeCycle(t *testing.T) {
	t.Run("direct_self_struct_cycle", func(t *testing.T) {
		src := `module app.cyc
pub struct A {
    pub a: A,
}
`
		prog := checkSingleFileM1(t, src)
		requireHasDiagCode(t, prog, "SHR-TYPE-CYCLE")
		if hasDiagCode(prog.Diagnostics, "SHR-TYPE-UNINHABITED") {
			t.Fatalf("expected no duplicate SHR-TYPE-UNINHABITED on SHR-TYPE-CYCLE decl:\n%s", diagSummary(prog.Diagnostics))
		}
	})

	t.Run("mutual_struct_cycle", func(t *testing.T) {
		src := `module app.cyc2
pub struct A {
    pub b: B,
}
pub struct B {
    pub a: A,
}
`
		prog := checkSingleFileM1(t, src)
		requireHasDiagCode(t, prog, "SHR-TYPE-CYCLE")
		if hasDiagCode(prog.Diagnostics, "SHR-TYPE-UNINHABITED") {
			t.Fatalf("expected no duplicate SHR-TYPE-UNINHABITED on mutual SHR-TYPE-CYCLE SCC:\n%s", diagSummary(prog.Diagnostics))
		}
	})

	t.Run("cascading_suppression_external_void", func(t *testing.T) {
		src := `module app.cascade
pub enum Void {}
pub struct Wrap {
    pub v: Void,
}
pub actor WrapActor(x: Int32) {
    state v: Void = makeVoid()
}
pub fn makeVoid() -> Void {
    return makeVoid()
}
pub fn takeVoid(x: Void) -> Int32 {
    return 0
}
`
		prog := checkSingleFileM1(t, src)
		if got := countDiagCode(prog.Diagnostics, "SHR-TYPE-UNINHABITED"); got != 1 {
			t.Fatalf("expected exactly 1 SHR-TYPE-UNINHABITED (only on Void, suppressing cascading errors), got %d:\n%s",
				got, diagSummary(prog.Diagnostics))
		}
	})

	t.Run("concrete_uninhabited_instantiation_in_signature", func(t *testing.T) {
		src := `module app.inst
pub enum Void {}
pub struct Box<T> {
    pub v: T,
}
pub enum Either<A, B> {
    Left(A),
    Right(B),
}
pub fn okEither(x: Either<Void, Int32>) -> Int32 {
    return 0
}
pub fn badBox(x: Box<Void>) -> Int32 {
    return 0
}
`
		prog := checkSingleFileM1(t, src)
		// Expect 1 on Void + 1 on Box<Void> (and 0 on Either<Void, Int32> which IS inhabited!).
		if got := countDiagCode(prog.Diagnostics, "SHR-TYPE-UNINHABITED"); got != 2 {
			t.Fatalf("expected 2 SHR-TYPE-UNINHABITED (Void and Box<Void>, NOT Either<Void, Int32>), got %d:\n%s",
				got, diagSummary(prog.Diagnostics))
		}
	})
}

// -----------------------------------------------------------------------------
// 2. Hex/Binary Integer Literals & Opus L5 Unary Minus Rules
// -----------------------------------------------------------------------------

func TestM1_HexBinIntLiteralsAndOpusL5(t *testing.T) {
	t.Run("valid_hex_bin_and_negative_bounds", func(t *testing.T) {
		src := `module app.ints

pub fn ok() -> Int64 {
    let a: Int32 = -0x8000_0000
    let b = -0x8000_0000
    let bCheck: Int32 = b
    let c: Int32 = 0x7FFF_FFFF
    let d: Int32 = 0b0111_1111
    let e: Int32 = -0b1000_0000_0000_0000_0000_0000_0000_0000
    let f = 0x8000_0000
    let fCheck: Int64 = f
    let g = 0xFFFF_FFFF
    let gCheck: Int64 = g
    let h = -(0x8000_0000)
    let hCheck: Int64 = h
    let i: Int64 = -0x8000_0000_0000_0000
    let j = -0x8000_0000_0000_0000
    let jCheck: Int64 = j
    let k: Int64 = 0x7FFF_FFFF_FFFF_FFFF
    let m: Int64 = 1
    let n = -0x8000_0000.bitAnd(m)
    let nCheck: Int64 = n
    let p: Int32 = 0xFF.bitAnd(0x0F)
    let q: Int32 = (-5).wrappingAdd(3)
    return Int64.fromInt32(a.wrappingAdd(bCheck).wrappingAdd(c).wrappingAdd(d).wrappingAdd(e).wrappingAdd(p).wrappingAdd(q))
        .wrappingAdd(fCheck).wrappingAdd(gCheck).wrappingAdd(hCheck).wrappingAdd(i).wrappingAdd(jCheck).wrappingAdd(k).wrappingAdd(nCheck)
}

pub fn matchHexBin(x: Int32, y: Int64) -> Int32 {
    let r1 = match x {
        -0x8000_0000 => 1,
        0b1010 => 2,
        0xFF => 3,
        _ => 0,
    }
    let r2 = match y {
        -0x8000_0000_0000_0000 => 10,
        0xFFFF_FFFF => 20,
        _ => 0,
    }
    return r1 + r2
}
`
		prog := checkSingleFileM1(t, src)
		requireNoErrors(t, prog)
	})

	overflowTests := []struct {
		name string
		src  string
	}{
		{
			name: "0x8000_0000_overflows_Int32",
			src: `module app.ov1
pub fn f() -> Int32 {
    let x: Int32 = 0x8000_0000
    return x
}
`,
		},
		{
			name: "0xFFFF_FFFF_overflows_Int32",
			src: `module app.ov2
pub fn f() -> Int32 {
    let x: Int32 = 0xFFFF_FFFF
    return x
}
`,
		},
		{
			name: "paren_neg_0x8000_0000_overflows_Int32_Opus_L5",
			src: `module app.ov3
pub fn f() -> Int32 {
    let x: Int32 = -(0x8000_0000)
    return x
}
`,
		},
		{
			name: "0x8000_0000_0000_0000_overflows_Int64",
			src: `module app.ov4
pub fn f() -> Int64 {
    let x: Int64 = 0x8000_0000_0000_0000
    return x
}
`,
		},
		{
			name: "paren_neg_0x8000_0000_0000_0000_overflows_Int64_Opus_L5",
			src: `module app.ov5
pub fn f() -> Int64 {
    let x: Int64 = -(0x8000_0000_0000_0000)
    return x
}
`,
		},
		{
			name: "0b1000_0000_0000_0000_0000_0000_0000_0000_overflows_Int32",
			src: `module app.ov6
pub fn f() -> Int32 {
    let x: Int32 = 0b1000_0000_0000_0000_0000_0000_0000_0000
    return x
}
`,
		},
		{
			name: "match_pattern_0x8000_0000_overflows_Int32",
			src: `module app.ov7
pub fn f(x: Int32) -> Int32 {
    return match x {
        0x8000_0000 => 1,
        _ => 0,
    }
}
`,
		},
	}

	for _, tc := range overflowTests {
		t.Run(tc.name, func(t *testing.T) {
			prog := checkSingleFileM1(t, tc.src)
			requireHasDiagCode(t, prog, "SHR-TYPE-INT-OVERFLOW")
		})
	}

	t.Run("paren_neg_0x8000_0000_inferred_as_Int64_rejects_Int32_assign", func(t *testing.T) {
		src := `module app.l5_inferred
pub fn f() -> Int32 {
    let x = -(0x8000_0000)
    return x
}
`
		prog := checkSingleFileM1(t, src)
		requireHasDiagCode(t, prog, "SHR-TYPE-MISMATCH")
	})

	t.Run("neg_hex_dot_method_binds_to_Int64_Opus_L5", func(t *testing.T) {
		src := `module app.l5_method
pub fn f(x: Int32) -> Int32 {
    return -0x8000_0000.bitAnd(x)
}
`
		prog := checkSingleFileM1(t, src)
		requireHasDiagCode(t, prog, "SHR-TYPE-MISMATCH")
	})
}

// -----------------------------------------------------------------------------
// 3. Complete M1 Prelude Methods, Assoc Fns, First-Class Refs & Labels
// -----------------------------------------------------------------------------

func TestM1_PreludeMethodsAndAssocFns(t *testing.T) {
	src := `module app.prelude_m1

pub fn testInt32(a: Int32, b: Int32, wide: Int64) -> Float64 {
    let t1: Int32 = Int32.truncFrom(wide)
    let t2: Option<Int32> = Int32.tryFrom(wide)
    let f1: fn(Int64) -> Int32 = Int32.truncFrom
    let f2: fn(Int64) -> Option<Int32> = Int32.tryFrom
    let v1: Int32 = a.wrappingAdd(b)
    let v2: Int32 = v1.wrappingSub(t1)
    let v3: Int32 = v2.wrappingMul(f1(wide))
    let v4: Int32 = v3.bitAnd(b).bitOr(a).bitXor(b).bitNot()
    let v5: Int32 = v4.shl(3).shrU(2).shrS(1).rotl(4).rotr(4)
    let v6: Int32 = t2.unwrapOr(f2(wide).unwrapOr(v5))
    return v6.toFloat64()
}

pub fn testInt64(a: Int64, b: Int64, hi: Int32, lo: Int32) -> Float64 {
    let x1: Int64 = Int64.fromInt32(hi)
    let x2: Int64 = Int64.fromInt32Unsigned(lo)
    let x3: Int64 = Int64.fromHiLo(hi: hi, lo: lo)
    let fnRef: fn(Int32) -> Int64 = Int64.fromInt32
    let fnHiLo: fn(Int32, Int32) -> Int64 = Int64.fromHiLo
    let v1: Int64 = a.wrappingAdd(b).wrappingSub(x1).wrappingMul(x2)
    let v2: Int64 = v1.mulHiU(x3).wrappingAdd(fnRef(hi)).wrappingAdd(fnHiLo(hi, lo))
    let v3: Int64 = v2.bitAnd(b).bitOr(a).bitXor(b).bitNot()
    let v4: Int64 = v3.shl(5).shrU(2).shrS(1).rotl(7).rotr(3)
    return v4.toFloat64()
}

pub fn testFloat64(x: Float64, bits: Int64) -> Bool {
    let y: Float64 = Float64.fromBits(bits)
    let b: Int64 = x.toBits()
    let fnBits: fn(Int64) -> Float64 = Float64.fromBits
    let z: Float64 = fnBits(b)
    return y.isNaN() || z.isInfinite() || x.isFinite()
}

pub fn testString(s: String, raw: Bytes) -> String {
    let decoded: Result<String, String> = String.fromUtf8(raw)
    let fnUtf8: fn(Bytes) -> Result<String, String> = String.fromUtf8
    let b0: Int32 = s.byteAt(0)
    let ob: Option<Int32> = s.getByte(0)
    let sub: String = s.slice(0..<2)
    let bs: Bytes = sub.toBytes()
    let ew: Bool = s.endsWith("z")
    let idx: Option<Int32> = s.indexOf("a")
    let parts: List<String> = s.split(",")
    let rep: String = s.replace(old: "a", new: "b")
    let uni: String = "\u{1F600} ${rep} \u{41}"
    if ew && ob.isSome() && idx.isNone() && b0 >= 0 && parts.len() >= 0 && bs.len() >= 0 {
        return decoded.unwrapOr(fnUtf8(bs).unwrapOr(uni))
    }
    return uni
}

pub fn testBytes() -> Result<Bytes, String> {
    let mut b: Bytes = Bytes.new()
    let mut c: Bytes = Bytes.withCapacity(16)
    b.push(65)
    c.push(66)
    b.append(c)
    let combined: Bytes = b.concat(c)
    let g: Option<Int32> = combined.get(0)
    let ba: Int32 = combined.byteAt(0)
    let emp: Bool = combined.isEmpty()
    if !emp && g.isSome() && ba == 65 {
        return Bytes.fromList([65, 66, 67])
    }
    return Ok(combined)
}

pub fn testList() -> List<Int32> {
    let mut xs: List<Int32> = List.new()
    xs.push(1)
    xs.push(2)
    let popped: Option<Int32> = xs.pop()
    let other: List<Int32> = [3, 4]
    xs.append(other)
    let joined: List<Int32> = xs.concat(other)
    xs.clear()
    if popped.isSome() && xs.isEmpty() {
        return joined
    }
    return xs
}

pub fn testMapOptionResult() -> Int32 {
    let mut m: Map<String, Int32> = Map.new()
    m.insert(key: "a", value: 10)
    let ks: List<String> = m.keys()
    let vs: List<Int32> = m.values()
    let es: List<MapEntry<String, Int32>> = m.entries()

    let o1: Option<Int32> = Some(42)
    let o2: Option<Int32> = None
    let r1: Result<Int32, String> = Ok(7)
    let r2: Result<Int32, String> = Err("nope")

    let a: Int32 = o1.unwrapOr(0) + o2.unwrapOr(1)
    let b: Int32 = r1.unwrapOr(0) + r2.unwrapOr(2)
    let okOpt: Option<Int32> = r1.ok()
    let errOpt: Option<String> = r2.err()
    if o1.isSome() && o2.isNone() && r1.isOk() && r2.isErr() && okOpt.isSome() && errOpt.isSome() {
        return a + b + ks.len() + vs.len() + es.len()
    }
    return 0
}
`
	prog := checkSingleFileM1(t, src)
	requireNoErrors(t, prog)
}

func TestM1_PreludeLabelAndMutabilityChecks(t *testing.T) {
	t.Run("Int64_fromHiLo_requires_labels", func(t *testing.T) {
		src := `module app.lbl1
pub fn f() -> Int64 {
    return Int64.fromHiLo(1, 2)
}
`
		prog := checkSingleFileM1(t, src)
		requireHasDiagCode(t, prog, "SHR-CALL-LABEL")
	})

	t.Run("String_replace_requires_labels", func(t *testing.T) {
		src := `module app.lbl2
pub fn f(s: String) -> String {
    return s.replace("a", "b")
}
`
		prog := checkSingleFileM1(t, src)
		requireHasDiagCode(t, prog, "SHR-CALL-LABEL")
	})

	t.Run("Int64_shl_rejects_Int64_shift_amount_Opus_L6", func(t *testing.T) {
		src := `module app.l6
pub fn f(x: Int64, bits: Int64) -> Int64 {
    return x.shl(bits)
}
`
		prog := checkSingleFileM1(t, src)
		requireHasDiagCode(t, prog, "SHR-CALL-TYPE")
	})

	t.Run("Bytes_push_rejects_immutable_receiver", func(t *testing.T) {
		src := `module app.bytes_mut
pub fn f(b: Bytes) -> Unit {
    b.push(1)
}
`
		prog := checkSingleFileM1(t, src)
		requireHasDiagCode(t, prog, "SHR-MVS-IMMUTABLE")
	})

	t.Run("List_clear_rejects_immutable_receiver", func(t *testing.T) {
		src := `module app.list_mut
pub fn f(xs: List<Int32>) -> Unit {
    xs.clear()
}
`
		prog := checkSingleFileM1(t, src)
		requireHasDiagCode(t, prog, "SHR-MVS-IMMUTABLE")
	})
}

// -----------------------------------------------------------------------------
// 4. MapEntry<K, V>, `for entry in map`, and `forall entry in map`
// -----------------------------------------------------------------------------

func TestM1_MapEntry_ForLoop_And_Quantifier(t *testing.T) {
	src := `module app.mapentry

pub fn requireOrd<T: Ord>(x: T) -> T {
    return x
}

pub fn requireEq<T: Eq>(x: T) -> T {
    return x
}

pub fn useMapEntryAndLoops(m: Map<String, Int32>) -> Int32
    requires forall entry in m => entry.value >= 0
    requires forall entry: MapEntry<String, Int32> in m => entry.key.len() >= 0
    requires exists entry in m => entry.value >= 0 || m.isEmpty()
{
    let e1: MapEntry<String, Int32> = MapEntry { key: "k1", value: 1 }
    let e2: MapEntry<String, Int32> = MapEntry { key: "k2", value: 2 }
    let ef: MapEntry<Float64, String> = MapEntry { key: 1.5, value: "pi" }

    let eqCheck: Bool = e1 == e2
    let ordVal: MapEntry<String, Int32> = requireOrd(e1)
    let eqVal: MapEntry<String, Int32> = requireEq(e2)
    let mut s: Set<MapEntry<String, Int32>> = Set.new()
    s.insert(ordVal)
    s.insert(eqVal)

    let mut total: Int32 = 0
    for entry in m {
        let k: String = entry.key
        let v: Int32 = entry.value
        total = total + v + k.len()
    }
    if eqCheck || ef.value.len() > 0 {
        return total
    }
    return total
}
`
	prog := checkSingleFileM1(t, src)
	requireNoErrors(t, prog)

	// Verify MapEntry<String, Int32> satisfies Eq & Ord, while MapEntry<Float64, String> does not.
	meOk := namedMapEntry(TypeString, TypeInt32)
	if !SatisfiesEq(meOk, prog.LookupType) {
		t.Fatalf("expected MapEntry<String, Int32> to satisfy Eq")
	}
	if !SatisfiesOrd(meOk, prog.LookupType) {
		t.Fatalf("expected MapEntry<String, Int32> to satisfy Ord")
	}
	meFloat := namedMapEntry(TypeFloat64, TypeString)
	if SatisfiesEq(meFloat, prog.LookupType) {
		t.Fatalf("expected MapEntry<Float64, String> NOT to satisfy Eq")
	}
	if SatisfiesOrd(meFloat, prog.LookupType) {
		t.Fatalf("expected MapEntry<Float64, String> NOT to satisfy Ord")
	}
}
