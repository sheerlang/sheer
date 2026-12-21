package verify

import (
	"bufio"
	"errors"
	"io"
	"math"
	"strings"
	"testing"

	"github.com/sheerlang/sheer/internal/interp"
	"github.com/sheerlang/sheer/internal/sir"
)

func TestSExprParserEdgeCases(t *testing.T) {
	t.Run("empty_and_comments_only", func(t *testing.T) {
		exprs, err := ParseSExprs("   \t\r\n ; comment without newline")
		if err != nil {
			t.Fatalf("unexpected error: %v", err)
		}
		if len(exprs) != 0 {
			t.Fatalf("expected 0 exprs, got %d", len(exprs))
		}
		if _, err := ParseSExpr("; only comment\n   "); !errors.Is(err, io.EOF) {
			t.Fatalf("expected io.EOF, got %v", err)
		}
	})

	t.Run("nested_lists_empty_list_and_comments", func(t *testing.T) {
		src := `
		; leading comment
		()
		((_ to_fp 11 53) ; inline comment
		  RNE (/ 7 2))
		`
		exprs, err := ParseSExprs(src)
		if err != nil {
			t.Fatalf("ParseSExprs failed: %v", err)
		}
		if len(exprs) != 2 {
			t.Fatalf("expected 2 exprs, got %d", len(exprs))
		}
		if exprs[0].Kind != SExprList || len(exprs[0].List) != 0 || exprs[0].String() != "()" {
			t.Fatalf("unexpected empty list: %#v", exprs[0])
		}
		if exprs[1].String() != "((_ to_fp 11 53) RNE (/ 7 2))" {
			t.Fatalf("unexpected round-trip string: %q", exprs[1].String())
		}
	})

	t.Run("strings_and_quoted_symbols", func(t *testing.T) {
		exprs, err := ParseSExprs(`"" "hello ""world""" "\u{0a}" |sym with spaces| bare_atom`)
		if err != nil {
			t.Fatalf("ParseSExprs failed: %v", err)
		}
		if len(exprs) != 5 {
			t.Fatalf("expected 5 exprs, got %d", len(exprs))
		}
		if exprs[0].Kind != SExprString || exprs[0].Value != "" || exprs[0].String() != `""` {
			t.Fatalf("unexpected empty string: %#v", exprs[0])
		}
		if exprs[1].Kind != SExprString || exprs[1].Value != `hello "world"` || exprs[1].String() != `"hello ""world"""` {
			t.Fatalf("unexpected doubled-quote string: %#v (%q)", exprs[1], exprs[1].String())
		}
		if exprs[2].Kind != SExprString || exprs[2].Value != `\u{0a}` {
			t.Fatalf("unexpected escape-preserving string: %#v", exprs[2])
		}
		if exprs[3].Kind != SExprAtom || !exprs[3].Quoted || exprs[3].Value != "sym with spaces" || exprs[3].String() != "|sym with spaces|" {
			t.Fatalf("unexpected quoted symbol: %#v", exprs[3])
		}
		if exprs[4].Kind != SExprAtom || exprs[4].Quoted || exprs[4].Value != "bare_atom" {
			t.Fatalf("unexpected bare atom: %#v", exprs[4])
		}
	})

	t.Run("error_detection_and_message", func(t *testing.T) {
		ex, err := ParseSExpr(`(error "line 4 column 12: unknown constant foo")`)
		if err != nil {
			t.Fatalf("ParseSExpr failed: %v", err)
		}
		if !ex.IsError() {
			t.Fatalf("expected IsError() == true")
		}
		if got := ex.ErrorMessage(); got != "line 4 column 12: unknown constant foo" {
			t.Fatalf("unexpected ErrorMessage: %q", got)
		}
	})

	t.Run("malformed_inputs", func(t *testing.T) {
		cases := []string{
			`(unterminated list`,
			`)`,
			`"unterminated string`,
			`|unterminated symbol`,
		}
		for _, tc := range cases {
			if _, err := ParseSExprs(tc); err == nil {
				t.Errorf("expected parse error for %q, got nil", tc)
			}
		}
		if _, err := ParseSExpr("a b"); err == nil {
			t.Errorf("expected ParseSExpr error for multiple top-level exprs")
		}
	})

	t.Run("sentinel_quote_normalization_z3_and_cvc5", func(t *testing.T) {
		// Z3 prints bare atom `shr-ready`, cvc5 prints quoted string `"shr-ready"`.
		// A nested `"shr-ready"` inside a list must NOT terminate ReadUntilSentinel early.
		z3Stream := "((s \"shr-ready\"))\nsat\nshr-ready\ntrailing\n"
		exprs, err := ReadUntilSentinel(bufio.NewReader(strings.NewReader(z3Stream)), "shr-ready")
		if err != nil {
			t.Fatalf("Z3 ReadUntilSentinel failed: %v", err)
		}
		if len(exprs) != 2 || !exprs[1].IsAtom("sat") {
			t.Fatalf("unexpected Z3 exprs before sentinel: %v", formatSExprList(exprs))
		}

		cvc5Stream := "((s \"shr-ready\"))\nunsat\n\"shr-ready\"\ntrailing\n"
		exprs2, err := ReadUntilSentinel(bufio.NewReader(strings.NewReader(cvc5Stream)), "shr-ready")
		if err != nil {
			t.Fatalf("cvc5 ReadUntilSentinel failed: %v", err)
		}
		if len(exprs2) != 2 || !exprs2[1].IsAtom("unsat") {
			t.Fatalf("unexpected cvc5 exprs before sentinel: %v", formatSExprList(exprs2))
		}
	})
}

func makeDecodeTestProgram() *sir.Program {
	mod := &sir.Module{
		Path:  "app",
		Types: make(map[string]*sir.TypeDeclInfo),
	}
	// struct Point { x: Int32, y: Float64 }
	mod.Types["Point"] = &sir.TypeDeclInfo{
		Module: "app",
		Name:   "Point",
		Kind:   sir.SymStruct,
		Fields: []*sir.FieldInfo{
			{Name: "x", Type: sir.TypeInt32},
			{Name: "y", Type: sir.TypeFloat64},
		},
	}
	// struct Box<T> { inner: T }
	mod.Types["Box"] = &sir.TypeDeclInfo{
		Module:     "app",
		Name:       "Box",
		Kind:       sir.SymStruct,
		TypeParams: []*sir.TypeParamInfo{{Name: "T"}},
		Fields: []*sir.FieldInfo{
			{Name: "inner", Type: &sir.TypeParamType{Name: "T"}},
		},
	}
	// enum Shape<T> { Empty, Tagged(String, T) }
	mod.Types["Shape"] = &sir.TypeDeclInfo{
		Module:     "app",
		Name:       "Shape",
		Kind:       sir.SymEnum,
		TypeParams: []*sir.TypeParamInfo{{Name: "T"}},
		Variants: []*sir.VariantInfo{
			{Name: "Empty"},
			{Name: "Tagged", Payload: []sir.Type{sir.TypeString, &sir.TypeParamType{Name: "T"}}},
		},
	}
	// type DiscountPct(Int32)
	mod.Types["DiscountPct"] = &sir.TypeDeclInfo{
		Module:    "app",
		Name:      "DiscountPct",
		Kind:      sir.SymTypeWrapper,
		InnerType: sir.TypeInt32,
	}
	return &sir.Program{
		Modules:      []*sir.Module{mod},
		ModuleByPath: map[string]*sir.Module{"app": mod},
	}
}

func mustParseSExpr(t *testing.T, s string) *SExpr {
	t.Helper()
	ex, err := ParseSExpr(s)
	if err != nil {
		t.Fatalf("ParseSExpr(%q) failed: %v", s, err)
	}
	return ex
}

func TestDecodeSMTValuePrimitivesAndFloat64(t *testing.T) {
	prog := makeDecodeTestProgram()

	// Unit & Bool
	if v, ok := DecodeSMTValue(mustParseSExpr(t, "mk_unit"), sir.TypeUnit, prog); !ok || v != interp.UnitValue {
		t.Fatalf("unit decode failed: ok=%v val=%#v", ok, v)
	}
	if v, ok := DecodeSMTValue(mustParseSExpr(t, "true"), sir.TypeBool, prog); !ok || v != interp.TrueValue {
		t.Fatalf("bool true decode failed: ok=%v val=%#v", ok, v)
	}
	if v, ok := DecodeSMTValue(mustParseSExpr(t, "false"), sir.TypeBool, prog); !ok || v != interp.FalseValue {
		t.Fatalf("bool false decode failed: ok=%v val=%#v", ok, v)
	}

	// Int32 & Int64 (positive, negative, min/max, overflow rejection)
	if v, ok := DecodeSMTValue(mustParseSExpr(t, "(- 42)"), sir.TypeInt32, prog); !ok || v != interp.Int32Val(-42) {
		t.Fatalf("int32 negative decode failed: ok=%v val=%#v", ok, v)
	}
	if v, ok := DecodeSMTValue(mustParseSExpr(t, "(- 2147483648)"), sir.TypeInt32, prog); !ok || v != interp.Int32Val(math.MinInt32) {
		t.Fatalf("int32 min decode failed: ok=%v val=%#v", ok, v)
	}
	if _, ok := DecodeSMTValue(mustParseSExpr(t, "2147483648"), sir.TypeInt32, prog); ok {
		t.Fatalf("expected int32 overflow to be rejected")
	}
	if v, ok := DecodeSMTValue(mustParseSExpr(t, "(- 9223372036854775808)"), sir.TypeInt64, prog); !ok || v != interp.Int64Val(math.MinInt64) {
		t.Fatalf("int64 min decode failed: ok=%v val=%#v", ok, v)
	}

	// Float64: Z3 named constants & cvc5/Z3 bit-triples
	floatCases := []struct {
		name  string
		smt   string
		check func(float64) bool
	}{
		{
			name:  "z3_named_nan",
			smt:   "(_ NaN 11 53)",
			check: func(f float64) bool { return math.IsNaN(f) },
		},
		{
			name:  "cvc5_qnan_bits",
			smt:   "(fp #b0 #b11111111111 #b1000000000000000000000000000000000000000000000000000)",
			check: func(f float64) bool { return math.IsNaN(f) },
		},
		{
			name:  "cvc5_neg_snan_bits",
			smt:   "(fp #b1 #b11111111111 #b0000000000000000000000000000000000000000000000000001)",
			check: func(f float64) bool { return math.IsNaN(f) },
		},
		{
			name:  "z3_pos_zero",
			smt:   "(_ +zero 11 53)",
			check: func(f float64) bool { return f == 0 && !math.Signbit(f) },
		},
		{
			name:  "z3_neg_zero",
			smt:   "(_ -zero 11 53)",
			check: func(f float64) bool { return f == 0 && math.Signbit(f) },
		},
		{
			name:  "cvc5_pos_zero_bits",
			smt:   "(fp #b0 #b00000000000 #b0000000000000000000000000000000000000000000000000000)",
			check: func(f float64) bool { return f == 0 && !math.Signbit(f) },
		},
		{
			name:  "cvc5_neg_zero_bits",
			smt:   "(fp #b1 #b00000000000 #b0000000000000000000000000000000000000000000000000000)",
			check: func(f float64) bool { return f == 0 && math.Signbit(f) },
		},
		{
			name:  "z3_pos_inf",
			smt:   "(_ +oo 11 53)",
			check: func(f float64) bool { return math.IsInf(f, 1) },
		},
		{
			name:  "z3_neg_inf",
			smt:   "(_ -oo 11 53)",
			check: func(f float64) bool { return math.IsInf(f, -1) },
		},
		{
			name:  "cvc5_pos_inf_bits",
			smt:   "(fp #b0 #b11111111111 #b0000000000000000000000000000000000000000000000000000)",
			check: func(f float64) bool { return math.IsInf(f, 1) },
		},
		{
			name:  "cvc5_neg_inf_bits",
			smt:   "(fp #b1 #b11111111111 #b0000000000000000000000000000000000000000000000000000)",
			check: func(f float64) bool { return math.IsInf(f, -1) },
		},
		{
			name:  "fp_bits_1_5",
			smt:   "(fp #b0 #b01111111111 #b1000000000000000000000000000000000000000000000000000)",
			check: func(f float64) bool { return f == 1.5 },
		},
		{
			name:  "fp_bv_decimal_neg_2_5",
			smt:   "(fp (_ bv1 1) (_ bv1024 11) #x4000000000000)",
			check: func(f float64) bool { return f == -2.5 },
		},
		{
			name:  "fp_neg_wrapper",
			smt:   "(fp.neg (_ +zero 11 53))",
			check: func(f float64) bool { return f == 0 && math.Signbit(f) },
		},
	}

	for _, tc := range floatCases {
		t.Run(tc.name, func(t *testing.T) {
			v, ok := DecodeSMTValue(mustParseSExpr(t, tc.smt), sir.TypeFloat64, prog)
			if !ok {
				t.Fatalf("DecodeSMTValue(%s) returned ok=false", tc.smt)
			}
			fv, isF := v.(interp.Float64Val)
			if !isF || !tc.check(float64(fv)) {
				t.Fatalf("unexpected decoded Float64 %#v (bits=%#x)", v, math.Float64bits(float64(fv)))
			}
		})
	}

	// String escapes: \u{...}, UTF-8 byte sequence, direct Unicode, doubled quotes, str.++
	strCases := []struct {
		smt  string
		want string
	}{
		{`"hello\u{0a}world"`, "hello\nworld"},
		{`"quote""here"`, `quote"here`},
		{`"\u{e3}\u{81}\u{82}"`, "あ"},
		{`"\u{3042}"`, "あ"},
		{`"\u0041\x42"`, "AB"},
		{`(str.++ "foo" "\u{20}" "bar")`, "foo bar"},
	}
	for _, tc := range strCases {
		v, ok := DecodeSMTValue(mustParseSExpr(t, tc.smt), sir.TypeString, prog)
		if !ok || v != interp.StringVal(tc.want) {
			t.Fatalf("string decode(%s): got (%#v, %v), want %q", tc.smt, v, ok, tc.want)
		}
	}

	// Bytes
	bv, ok := DecodeSMTValue(mustParseSExpr(t, `(mk_bytes "\u{00}\u{ff}\u{41}")`), sir.TypeBytes, prog)
	if !ok {
		t.Fatalf("bytes decode failed")
	}
	bytesVal, ok := bv.(*interp.BytesVal)
	if !ok || len(bytesVal.Data) != 3 || bytesVal.Data[0] != 0x00 || bytesVal.Data[1] != 0xFF || bytesVal.Data[2] != 0x41 {
		t.Fatalf("unexpected bytes value: %#v", bv)
	}
}

func TestDecodeSMTValueCollectionsAndADTs(t *testing.T) {
	prog := makeDecodeTestProgram()

	// List<Int32> with let-binding & seq.++
	listType := &sir.NamedType{Name: "List", Args: []sir.Type{sir.TypeInt32}}
	v, ok := DecodeSMTValue(
		mustParseSExpr(t, `(let ((a!1 (seq.unit (- 7)))) (seq.++ (seq.unit 1) a!1 (as seq.empty (Seq Int))))`),
		listType,
		prog,
	)
	if !ok {
		t.Fatalf("list decode failed")
	}
	lv := v.(*interp.ListVal)
	if len(lv.Elems) != 2 || lv.Elems[0] != interp.Int32Val(1) || lv.Elems[1] != interp.Int32Val(-7) {
		t.Fatalf("unexpected list: %#v", lv)
	}

	// Set<String>
	setType := &sir.NamedType{Name: "Set", Args: []sir.Type{sir.TypeString}}
	sv, ok := DecodeSMTValue(
		mustParseSExpr(t, `(mk_set_3 (seq.++ (seq.unit "beta") (seq.unit "alpha")))`),
		setType,
		prog,
	)
	if !ok {
		t.Fatalf("set decode failed")
	}
	setVal := sv.(*interp.SetVal)
	if len(setVal.Elems) != 2 || setVal.Elems[0] != interp.StringVal("beta") || setVal.Elems[1] != interp.StringVal("alpha") {
		t.Fatalf("unexpected set: %#v", setVal)
	}

	// Map<String, Float64> (parallel-sequence form with NaN value)
	mapType := &sir.NamedType{Name: "Map", Args: []sir.Type{sir.TypeString, sir.TypeFloat64}}
	mv, ok := DecodeSMTValue(
		mustParseSExpr(t, `(mk_map_4 (seq.++ (seq.unit "k1") (seq.unit "k2")) (seq.++ (seq.unit (_ NaN 11 53)) (seq.unit (_ -zero 11 53))))`),
		mapType,
		prog,
	)
	if !ok {
		t.Fatalf("map decode failed")
	}
	mapVal := mv.(*interp.MapVal)
	if len(mapVal.Entries) != 2 || mapVal.Entries[0].Key != interp.StringVal("k1") || !math.IsNaN(float64(mapVal.Entries[0].Val.(interp.Float64Val))) {
		t.Fatalf("unexpected map entry 0: %#v", mapVal)
	}
	f1 := float64(mapVal.Entries[1].Val.(interp.Float64Val))
	if mapVal.Entries[1].Key != interp.StringVal("k2") || f1 != 0 || !math.Signbit(f1) {
		t.Fatalf("unexpected map entry 1: %#v", mapVal)
	}

	// Option<Int32>
	optType := &sir.NamedType{Name: "Option", Args: []sir.Type{sir.TypeInt32}}
	noneVal, ok := DecodeSMTValue(mustParseSExpr(t, `(as mk_None_2 ShrOpt_2)`), optType, prog)
	if !ok || noneVal.(*interp.EnumVal).Variant != "None" {
		t.Fatalf("option None decode failed: (%#v, %v)", noneVal, ok)
	}
	someVal, ok := DecodeSMTValue(mustParseSExpr(t, `(mk_Some_2 99)`), optType, prog)
	if !ok || someVal.(*interp.EnumVal).Variant != "Some" || someVal.(*interp.EnumVal).Payload[0] != interp.Int32Val(99) {
		t.Fatalf("option Some decode failed: (%#v, %v)", someVal, ok)
	}
	if _, ok := DecodeSMTValue(mustParseSExpr(t, `mk_bottom_2`), optType, prog); ok {
		t.Fatalf("expected mk_bottom_2 to be rejected")
	}

	// Result<Int32, String>
	resType := &sir.NamedType{Name: "Result", Args: []sir.Type{sir.TypeInt32, sir.TypeString}}
	okVal, ok := DecodeSMTValue(mustParseSExpr(t, `(mk_Ok_5 123)`), resType, prog)
	if !ok || okVal.(*interp.EnumVal).Variant != "Ok" || okVal.(*interp.EnumVal).Payload[0] != interp.Int32Val(123) {
		t.Fatalf("result Ok decode failed: (%#v, %v)", okVal, ok)
	}
	errVal, ok := DecodeSMTValue(mustParseSExpr(t, `(mk_Err_5 "oops")`), resType, prog)
	if !ok || errVal.(*interp.EnumVal).Variant != "Err" || errVal.(*interp.EnumVal).Payload[0] != interp.StringVal("oops") {
		t.Fatalf("result Err decode failed: (%#v, %v)", errVal, ok)
	}

	// Range<Int32> and Range<Int64>
	range32Type := &sir.NamedType{Name: "Range", Args: []sir.Type{sir.TypeInt32}}
	r32, ok := DecodeSMTValue(mustParseSExpr(t, `(mk_Range_6 0 10)`), range32Type, prog)
	if !ok || r32.(*interp.RangeVal).Start != 0 || r32.(*interp.RangeVal).End != 10 || r32.(*interp.RangeVal).IsInt64 {
		t.Fatalf("range32 decode failed: (%#v, %v)", r32, ok)
	}
	range64Type := &sir.NamedType{Name: "Range", Args: []sir.Type{sir.TypeInt64}}
	r64, ok := DecodeSMTValue(mustParseSExpr(t, `(mk_Range_7 (- 5) 5000000000)`), range64Type, prog)
	if !ok || r64.(*interp.RangeVal).Start != -5 || r64.(*interp.RangeVal).End != 5000000000 || !r64.(*interp.RangeVal).IsInt64 {
		t.Fatalf("range64 decode failed: (%#v, %v)", r64, ok)
	}

	// Struct using VIR's `mk_struct_<id>` and generic Box<Int32> using `mk_Box_<id>`
	pointType := &sir.NamedType{Module: "app", Name: "Point"}
	pv, ok := DecodeSMTValue(mustParseSExpr(t, `(mk_struct_8 5 (_ +oo 11 53))`), pointType, prog)
	if !ok {
		t.Fatalf("Point decode with mk_struct_8 failed")
	}
	ps := pv.(*interp.StructVal)
	if ps.Name != "Point" || ps.Fields[0].Val != interp.Int32Val(5) || !math.IsInf(float64(ps.Fields[1].Val.(interp.Float64Val)), 1) {
		t.Fatalf("unexpected Point: %#v", ps)
	}
	boxType := &sir.NamedType{Module: "app", Name: "Box", Args: []sir.Type{sir.TypeInt32}}
	bv, ok := DecodeSMTValue(mustParseSExpr(t, `(mk_Box_9 77)`), boxType, prog)
	if !ok || bv.(*interp.StructVal).Fields[0].Val != interp.Int32Val(77) {
		t.Fatalf("Box<Int32> decode failed: (%#v, %v)", bv, ok)
	}

	// Enum using VIR's `mk_var_<id>_<vi>_<VariantName>`
	shapeType := &sir.NamedType{Module: "app", Name: "Shape", Args: []sir.Type{sir.TypeInt32}}
	ev0, ok := DecodeSMTValue(mustParseSExpr(t, `mk_var_10_0_Empty`), shapeType, prog)
	if !ok || ev0.(*interp.EnumVal).Variant != "Empty" || len(ev0.(*interp.EnumVal).Payload) != 0 {
		t.Fatalf("Shape.Empty decode failed: (%#v, %v)", ev0, ok)
	}
	ev1, ok := DecodeSMTValue(mustParseSExpr(t, `(mk_var_10_1_Tagged "hi" (- 3))`), shapeType, prog)
	if !ok || ev1.(*interp.EnumVal).Variant != "Tagged" || ev1.(*interp.EnumVal).Payload[0] != interp.StringVal("hi") || ev1.(*interp.EnumVal).Payload[1] != interp.Int32Val(-3) {
		t.Fatalf("Shape.Tagged decode failed: (%#v, %v)", ev1, ok)
	}

	// TypeWrapper using VIR's `mk_wrap_<id>` and `mk_<Name>_<id>`
	discType := &sir.NamedType{Module: "app", Name: "DiscountPct"}
	wv1, ok := DecodeSMTValue(mustParseSExpr(t, `(mk_wrap_11 25)`), discType, prog)
	if !ok || wv1.(*interp.WrappedVal).TypeName != "DiscountPct" || wv1.(*interp.WrappedVal).Inner != interp.Int32Val(25) {
		t.Fatalf("DiscountPct decode with mk_wrap_11 failed: (%#v, %v)", wv1, ok)
	}
	wv2, ok := DecodeSMTValue(mustParseSExpr(t, `(mk_DiscountPct_11 50)`), discType, prog)
	if !ok || wv2.(*interp.WrappedVal).Inner != interp.Int32Val(50) {
		t.Fatalf("DiscountPct decode with mk_DiscountPct_11 failed: (%#v, %v)", wv2, ok)
	}
}

func TestEncodeCanonicalStateDeterminismAndFloat64Keying(t *testing.T) {
	// 1. All NaN bit patterns collapse to canonical NaN 0x7ff8000000000000.
	nanVariants := []float64{
		math.NaN(),
		math.Float64frombits(0x7ff8000000000000), // canonical qNaN
		math.Float64frombits(0x7ff8000000000001), // non-canonical qNaN payload
		math.Float64frombits(0xfff8000000000000), // negative qNaN
		math.Float64frombits(0x7ff0000000000001), // signaling NaN
	}
	baseNaNKey := EncodeCanonicalValue(interp.Float64Val(nanVariants[0]))
	for i, f := range nanVariants[1:] {
		if k := EncodeCanonicalValue(interp.Float64Val(f)); k != baseNaNKey {
			t.Fatalf("NaN variant %d (bits=%#x) produced different canonical key", i+1, math.Float64bits(f))
		}
	}

	// 2. -0.0 (0x8000000000000000) and +0.0 (0x0000000000000000) MUST remain distinct.
	posZero := math.Float64frombits(0x0000000000000000)
	negZero := math.Float64frombits(0x8000000000000000)
	kPos := EncodeCanonicalValue(interp.Float64Val(posZero))
	kNeg := EncodeCanonicalValue(interp.Float64Val(negZero))
	if kPos == kNeg {
		t.Fatalf("expected +0.0 and -0.0 to have distinct canonical keys")
	}
	if EncodeCanonicalValue(interp.Float64Val(math.Inf(1))) == EncodeCanonicalValue(interp.Float64Val(math.Inf(-1))) {
		t.Fatalf("expected +Inf and -Inf to have distinct canonical keys")
	}

	// 3. Map and Set insertion order MUST be preserved in canonical keys.
	setAB := &interp.SetVal{Elems: []interp.Value{interp.StringVal("a"), interp.StringVal("b")}}
	setBA := &interp.SetVal{Elems: []interp.Value{interp.StringVal("b"), interp.StringVal("a")}}
	if EncodeCanonicalValue(setAB) == EncodeCanonicalValue(setBA) {
		t.Fatalf("expected Set insertion order to produce distinct canonical keys")
	}

	mapAB := &interp.MapVal{Entries: []interp.MapEntry{
		{Key: interp.StringVal("a"), Val: interp.Int32Val(1)},
		{Key: interp.StringVal("b"), Val: interp.Int32Val(2)},
	}}
	mapBA := &interp.MapVal{Entries: []interp.MapEntry{
		{Key: interp.StringVal("b"), Val: interp.Int32Val(2)},
		{Key: interp.StringVal("a"), Val: interp.Int32Val(1)},
	}}
	if EncodeCanonicalValue(mapAB) == EncodeCanonicalValue(mapBA) {
		t.Fatalf("expected Map insertion order to produce distinct canonical keys")
	}

	// 4. Collision-free length-prefixing & type tagging.
	s1 := EncodeCanonicalState(
		[]interp.NamedField{{Name: "a", Val: interp.StringVal("xy")}},
		[]interp.NamedField{{Name: "b", Val: interp.StringVal("z")}},
	)
	s2 := EncodeCanonicalState(
		[]interp.NamedField{{Name: "a", Val: interp.StringVal("x")}},
		[]interp.NamedField{{Name: "b", Val: interp.StringVal("yz")}},
	)
	if s1 == s2 {
		t.Fatalf("length-prefix collision between (xy, z) and (x, yz)")
	}
	if EncodeCanonicalValue(interp.Int32Val(1)) == EncodeCanonicalValue(interp.Int64Val(1)) {
		t.Fatalf("Int32(1) and Int64(1) collided")
	}

	// 5. Full determinism on rich composite actor state.
	ctor := []interp.NamedField{
		{Name: "limit", Val: interp.Int32Val(10)},
	}
	stateA := []interp.NamedField{
		{Name: "f", Val: interp.Float64Val(math.Float64frombits(0x7ff8000000000005))},
		{Name: "m", Val: mapAB},
		{Name: "w", Val: &interp.WrappedVal{Module: "app", TypeName: "DiscountPct", Inner: interp.Int32Val(20)}},
		{Name: "b", Val: &interp.BytesVal{Data: []byte{1, 2, 3}}},
		{Name: "r", Val: &interp.RangeVal{Start: 0, End: 5}},
	}
	stateB := []interp.NamedField{
		{Name: "f", Val: interp.Float64Val(math.Float64frombits(0xfff8000000000009))},
		{Name: "m", Val: mapAB},
		{Name: "w", Val: &interp.WrappedVal{Module: "app", TypeName: "DiscountPct", Inner: interp.Int32Val(20)}},
		{Name: "b", Val: &interp.BytesVal{Data: []byte{1, 2, 3}}},
		{Name: "r", Val: &interp.RangeVal{Start: 0, End: 5}},
	}
	if EncodeCanonicalState(ctor, stateA) != EncodeCanonicalState(ctor, stateB) {
		t.Fatalf("expected identical canonical keys for states differing only in NaN bit pattern")
	}
}

func TestL3StatusCancelledDegradation(t *testing.T) {
	if string(L3DegradedCancelled) != "degraded_to_l2_cancelled" {
		t.Fatalf("unexpected L3DegradedCancelled wire value: %q", L3DegradedCancelled)
	}
	if !L3DegradedCancelled.IsDegraded() {
		t.Fatalf("expected L3DegradedCancelled.IsDegraded() == true")
	}
	if L3Verified.IsDegraded() || L3Refuted.IsDegraded() {
		t.Fatalf("verified/refuted must not report IsDegraded() == true")
	}
}
