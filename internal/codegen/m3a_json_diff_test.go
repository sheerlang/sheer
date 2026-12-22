package codegen_test

import (
	"bytes"
	"encoding/json"
	"fmt"
	"math"
	"strings"
	"testing"
)

func oracleMarshalJSON(t *testing.T, v any, pretty bool, indent int) string {
	t.Helper()
	var buf bytes.Buffer
	enc := json.NewEncoder(&buf)
	enc.SetEscapeHTML(false)
	if pretty {
		enc.SetIndent("", strings.Repeat(" ", indent))
	}
	if err := enc.Encode(v); err != nil {
		t.Fatalf("oracle json.Encoder.Encode failed: %v", err)
	}
	return strings.TrimSuffix(buf.String(), "\n")
}

func TestM3A_Json_PrimitivesStringsAndGoOracleDiff(t *testing.T) {
	var sb strings.Builder
	sb.WriteString(`module app.m3a_json_primitives_oracle_test

import std.encoding.json.{
    MAX_DEPTH, JsonValue,
    parse, stringify, stringifyPretty,
    isNull, asBool, asNumber, asString, asArray, asObject, getField, getIndex
}

@test
fn testJsonPrimitivesGoOracle() {
    assert MAX_DEPTH == 128

    let pNull = parse(" \t\r\n null \r\n\t ")
    assert pNull == Ok(JsonValue.Null)
    assert stringify(JsonValue.Null) == Ok("null")

    let pTrue = parse("true")
    assert pTrue == Ok(JsonValue.Bool(true))
    assert stringify(JsonValue.Bool(true)) == Ok("true")

    let pFalse = parse("\n\tfalse ")
    assert pFalse == Ok(JsonValue.Bool(false))
    assert stringify(JsonValue.Bool(false)) == Ok("false")
`)

	// Numeric vectors verified against Go encoding/json.Unmarshal (bit-exact IEEE-754)
	// and canonical stringify / round-trip.
	numInputs := []struct {
		raw       string
		canonical string
	}{
		{"0", "0"},
		{"-0", "0"},
		{"0.0", "0"},
		{"-0.0", "0"},
		{"42", "42"},
		{"-42", "-42"},
		{"3.14159", "3.14159"},
		{"-0.0001", "-0.0001"},
		{"1e20", "1e20"},
		{"1E+20", "1e20"},
		{"5e-324", "5e-324"},
		{"1.7976931348623157e308", "1.7976931348623157e308"},
		{"-1.7976931348623157e308", "-1.7976931348623157e308"},
		{"2.2250738585072014e-308", "2.2250738585072014e-308"},
		{"9007199254740992", "9007199254740992"},
		{"1e-400", "0"},
	}

	for idx, tc := range numInputs {
		var goNum float64
		if err := json.Unmarshal([]byte(tc.raw), &goNum); err != nil {
			t.Fatalf("oracle json.Unmarshal(%q) failed: %v", tc.raw, err)
		}
		goBits := int64(math.Float64bits(goNum))
		fmt.Fprintf(&sb, "    match parse(%s) {\n", sheerStringLit(tc.raw))
		fmt.Fprintf(&sb, "        Ok(v%d) => {\n", idx)
		fmt.Fprintf(&sb, "            match asNumber(v%d) {\n", idx)
		fmt.Fprintf(&sb, "                Some(n%d) => {\n", idx)
		fmt.Fprintf(&sb, "                    assert n%d.toBits() == %d\n", idx, goBits)
		fmt.Fprintf(&sb, "                    let s%d = stringify(v%d)\n", idx, idx)
		fmt.Fprintf(&sb, "                    assert s%d == Ok(%s)\n", idx, sheerStringLit(tc.canonical))
		fmt.Fprintf(&sb, "                    match s%d {\n", idx)
		fmt.Fprintf(&sb, "                        Ok(txt%d) => {\n", idx)
		fmt.Fprintf(&sb, "                            assert parse(txt%d) == Ok(v%d)\n", idx, idx)
		fmt.Fprintf(&sb, "                        },\n")
		fmt.Fprintf(&sb, "                        Err(_) => { assert false },\n")
		fmt.Fprintf(&sb, "                    }\n")
		fmt.Fprintf(&sb, "                },\n")
		fmt.Fprintf(&sb, "                None => { assert false },\n")
		fmt.Fprintf(&sb, "            }\n")
		fmt.Fprintf(&sb, "        },\n")
		fmt.Fprintf(&sb, "        Err(_) => { assert false },\n")
		fmt.Fprintf(&sb, "    }\n")
	}

	sb.WriteString(`}

@test
fn testJsonStringsEscapesSurrogatesAndUtf8GoOracle() {
`)

	// Raw JSON string literals verified against Go encoding/json.Unmarshal
	// plus round-trip stringify -> parse -> JsonValue == JsonValue.
	rawJsonStrings := []string{
		`""`,
		`"hello, world!"`,
		`"quote:\" backslash:\\ slash:\/"`,
		`"controls:\b\f\n\r\t"`,
		`"\u0000\u0001\u0007\u0008\u0009\u000a\u000b\u000c\u000d\u000e\u001f"`,
		`"\u0041\u00e9\u3042\u65e5\u672c\u8a9e"`,
		`"日本語テスト / café / naïve / <tag>&attr"`,
		`"\uD83D\uDE00"`,
		`"\ud83d\ude80 rocket \uD834\uDD1E clef \uDBFF\uDFFF max"`,
		`"😀🚀𝄞"`,
		`"slash/solidus"`,
	}

	for idx, rawJSON := range rawJsonStrings {
		var goStr string
		if err := json.Unmarshal([]byte(rawJSON), &goStr); err != nil {
			t.Fatalf("oracle json.Unmarshal(%s) failed: %v", rawJSON, err)
		}
		wantEncoded := oracleMarshalJSON(t, goStr, false, 0)
		fmt.Fprintf(&sb, "    let strParsed%d = parse(%s)\n", idx, sheerStringLit(rawJSON))
		fmt.Fprintf(&sb, "    assert strParsed%d == Ok(JsonValue.String(%s))\n", idx, sheerStringLit(goStr))
		fmt.Fprintf(&sb, "    let strSer%d = stringify(JsonValue.String(%s))\n", idx, sheerStringLit(goStr))
		fmt.Fprintf(&sb, "    assert strSer%d == Ok(%s)\n", idx, sheerStringLit(wantEncoded))
		fmt.Fprintf(&sb, "    assert parse(%s) == Ok(JsonValue.String(%s))\n", sheerStringLit(wantEncoded), sheerStringLit(goStr))
	}

	// Verify every single control byte 0x00..0x1F escapes identically to Go encoding/json.
	var ctrlBuf strings.Builder
	for b := 0; b < 32; b++ {
		ctrlBuf.WriteByte(byte(b))
	}
	allCtrls := ctrlBuf.String()
	wantCtrlJSON := oracleMarshalJSON(t, allCtrls, false, 0)
	// Go encodes \b as \u0008 and \f as \u000c, whereas Sheer uses RFC 8259 named escapes \b and \f.
	wantSheerCtrlJSON := strings.ReplaceAll(wantCtrlJSON, `\u0008`, `\b`)
	wantSheerCtrlJSON = strings.ReplaceAll(wantSheerCtrlJSON, `\u000c`, `\f`)
	fmt.Fprintf(&sb, "    let allCtrls = %s\n", sheerStringLit(allCtrls))
	fmt.Fprintf(&sb, "    let ctrlOut = stringify(JsonValue.String(allCtrls))\n")
	fmt.Fprintf(&sb, "    assert ctrlOut == Ok(%s)\n", sheerStringLit(wantSheerCtrlJSON))
	fmt.Fprintf(&sb, "    assert parse(%s) == Ok(JsonValue.String(allCtrls))\n", sheerStringLit(wantSheerCtrlJSON))

	sb.WriteString("}\n")

	prog := checkSingleTestProg(t, sb.String(), "domain", true)
	assertDiffTestProgram(t, prog, nil)
}

func TestM3A_Json_NestedPrettyAndRoundTripDiff(t *testing.T) {
	// Construct complex nested Go structures and compare compact + pretty outputs
	// (indent 0, 2, 4) directly against Go's encoding/json oracle!
	complexInput := `{
  "z_last": [true, false, null, -7, 3.14, "hello\n\"world\""],
  "a_first": {
    "nested_empty_arr": [],
    "nested_empty_obj": {},
    "emoji": "\uD83D\uDE00",
    "jp": "東京"
  },
  "m_mid": [
    {"b": 2, "a": 1},
    [],
    {}
  ]
}`
	var goVal any
	if err := json.Unmarshal([]byte(complexInput), &goVal); err != nil {
		t.Fatalf("oracle json.Unmarshal failed: %v", err)
	}
	wantCompact := oracleMarshalJSON(t, goVal, false, 0)
	wantPretty2 := oracleMarshalJSON(t, goVal, true, 2)
	wantPretty4 := oracleMarshalJSON(t, goVal, true, 4)
	// Go's json.Encoder.SetIndent("", "") disables pretty-printing; derive the
	// indent=0 newline-formatted canonical expectation by stripping leading spaces.
	pretty2Lines := strings.Split(wantPretty2, "\n")
	for i, line := range pretty2Lines {
		pretty2Lines[i] = strings.TrimLeft(line, " ")
	}
	wantPretty0 := strings.Join(pretty2Lines, "\n")

	var sb strings.Builder
	sb.WriteString(`module app.m3a_json_nested_pretty_test

import std.encoding.json.{
    JsonValue,
    parse, stringify, stringifyPretty
}

@test
fn testNestedSortedCompactPrettyAndRoundTrip() {
`)
	fmt.Fprintf(&sb, "    let src = %s\n", sheerStringLit(complexInput))
	fmt.Fprintf(&sb, "    match parse(src) {\n")
	fmt.Fprintf(&sb, "        Ok(v) => {\n")
	fmt.Fprintf(&sb, "            let c = stringify(v)\n")
	fmt.Fprintf(&sb, "            assert c == Ok(%s)\n", sheerStringLit(wantCompact))
	fmt.Fprintf(&sb, "            let p0 = stringifyPretty(val: v, indent: 0)\n")
	fmt.Fprintf(&sb, "            assert p0 == Ok(%s)\n", sheerStringLit(wantPretty0))
	fmt.Fprintf(&sb, "            let p2 = stringifyPretty(val: v, indent: 2)\n")
	fmt.Fprintf(&sb, "            assert p2 == Ok(%s)\n", sheerStringLit(wantPretty2))
	fmt.Fprintf(&sb, "            let p4 = stringifyPretty(val: v, indent: 4)\n")
	fmt.Fprintf(&sb, "            assert p4 == Ok(%s)\n", sheerStringLit(wantPretty4))
	fmt.Fprintf(&sb, "            let rCompact = parse(%s)\n", sheerStringLit(wantCompact))
	fmt.Fprintf(&sb, "            let rPretty0 = parse(%s)\n", sheerStringLit(wantPretty0))
	fmt.Fprintf(&sb, "            let rPretty2 = parse(%s)\n", sheerStringLit(wantPretty2))
	fmt.Fprintf(&sb, "            let rPretty4 = parse(%s)\n", sheerStringLit(wantPretty4))
	fmt.Fprintf(&sb, "            assert rCompact.isOk()\n")
	fmt.Fprintf(&sb, "            assert rCompact == rPretty0\n")
	fmt.Fprintf(&sb, "            assert rCompact == rPretty2\n")
	fmt.Fprintf(&sb, "            assert rCompact == rPretty4\n")
	fmt.Fprintf(&sb, "            match rCompact {\n")
	fmt.Fprintf(&sb, "                Ok(vCanon) => {\n")
	fmt.Fprintf(&sb, "                    assert stringify(vCanon) == Ok(%s)\n", sheerStringLit(wantCompact))
	fmt.Fprintf(&sb, "                    assert parse(%s) == Ok(vCanon)\n", sheerStringLit(wantCompact))
	fmt.Fprintf(&sb, "                },\n")
	fmt.Fprintf(&sb, "                Err(_) => { assert false },\n")
	fmt.Fprintf(&sb, "            }\n")
	fmt.Fprintf(&sb, "        },\n")
	fmt.Fprintf(&sb, "        Err(_) => { assert false },\n")
	fmt.Fprintf(&sb, "    }\n")

	// Verify deterministic sorted key order regardless of Map insertion order,
	// plus empty containers in pretty mode.
	sb.WriteString(`
    let mut m1: Map<String, JsonValue> = Map.new()
    m1.insert(key: "zebra", value: JsonValue.Number(3.0))
    m1.insert(key: "alpha", value: JsonValue.Number(1.0))
    m1.insert(key: "middle", value: JsonValue.Number(2.0))
    let mut m2: Map<String, JsonValue> = Map.new()
    m2.insert(key: "alpha", value: JsonValue.Number(1.0))
    m2.insert(key: "middle", value: JsonValue.Number(2.0))
    m2.insert(key: "zebra", value: JsonValue.Number(3.0))

    assert stringify(JsonValue.Object(m1)) == Ok("{\"alpha\":1,\"middle\":2,\"zebra\":3}")
    assert stringify(JsonValue.Object(m1)) == stringify(JsonValue.Object(m2))
    assert stringifyPretty(val: JsonValue.Object(m1), indent: 2) == stringifyPretty(val: JsonValue.Object(m2), indent: 2)

    let emptyArr: List<JsonValue> = List.new()
    let emptyObj: Map<String, JsonValue> = Map.new()
    assert stringify(JsonValue.Array(emptyArr)) == Ok("[]")
    assert stringifyPretty(val: JsonValue.Array(emptyArr), indent: 2) == Ok("[]")
    assert stringify(JsonValue.Object(emptyObj)) == Ok("{}")
    assert stringifyPretty(val: JsonValue.Object(emptyObj), indent: 2) == Ok("{}")
}
`)

	prog := checkSingleTestProg(t, sb.String(), "domain", true)
	assertDiffTestProgram(t, prog, nil)
}

func TestM3A_Json_RFC8259RejectionAndDepthBoundaryDiff(t *testing.T) {
	// Strict RFC 8259 / JSONTestSuite invalid inputs (n_* vectors + strict duplicate-key & surrogate rejection).
	invalidVectors := []struct {
		name  string
		input string
	}{
		// Empty / whitespace / BOM
		{"empty", ""},
		{"ws_only", "   \t\r\n  "},
		{"vertical_tab", "\v1"},
		{"form_feed", "\f1"},
		{"utf8_bom", "\xef\xbb\xbf1"},
		{"nbsp_ws", "\u00a01"},
		// Trailing garbage
		{"trailing_num", "123 456"},
		{"trailing_bool", "true false"},
		{"trailing_comma_top", "1,"},
		{"trailing_bracket", "[] ]"},
		{"null_suffix", "nullx"},
		{"true_suffix", "truex"},
		{"false_suffix", "falsex"},
		// Duplicate keys (RFC 8259 strict policy)
		{"dup_key_simple", `{"a":1,"a":2}`},
		{"dup_key_escaped", `{"\u0061":1,"a":2}`},
		{"dup_key_nested", `{"x":{"k":1,"k":2}}`},
		{"dup_key_empty", `{"":1,"":2}`},
		// Surrogate rejection (strict RFC 8259 / JSONTestSuite)
		{"lone_high_surrogate_min", `"\uD800"`},
		{"lone_high_surrogate_max", `"\uDBFF"`},
		{"lone_low_surrogate_min", `"\uDC00"`},
		{"lone_low_surrogate_max", `"\uDFFF"`},
		{"reversed_surrogates", `"\uDC00\uD800"`},
		{"high_followed_by_ascii", `"\uD800a"`},
		{"high_followed_by_bmp_escape", `"\uD800\u0041"`},
		{"high_followed_by_high", `"\uD800\uD800"`},
		{"high_followed_by_truncated_u", `"\uD800\u"`},
		{"high_followed_by_short_hex", `"\uD800\uDC0"`},
		{"high_followed_by_bad_hex", `"\uD800\uDC0G"`},
		{"high_followed_by_n_escape", `"\uD800\n"`},
		// Unescaped control chars in strings
		{"raw_nul", "\"a\x00b\""},
		{"raw_tab", "\"a\tb\""},
		{"raw_lf", "\"a\nb\""},
		{"raw_cr", "\"a\rb\""},
		{"raw_us_1f", "\"a\x1fb\""},
		// Invalid escapes & unterminated strings
		{"bad_escape_a", `"\a"`},
		{"bad_escape_x", `"\x41"`},
		{"bad_escape_single_quote", `"\'"`},
		{"truncated_unicode_3", `"\u123"`},
		{"invalid_unicode_hex", `"\u123g"`},
		{"unterminated_string", `"abc`},
		{"unterminated_escape", `"abc\`},
		// Invalid numbers
		{"leading_zero", "01"},
		{"neg_leading_zero", "-01"},
		{"double_zero", "00"},
		{"leading_plus", "+1"},
		{"leading_plus_zero", "+0"},
		{"trailing_dot", "1."},
		{"leading_dot", ".5"},
		{"neg_leading_dot", "-.5"},
		{"empty_exp", "1e"},
		{"empty_exp_plus", "1e+"},
		{"empty_exp_minus", "1e-"},
		{"bare_minus", "-"},
		{"nan_lit", "NaN"},
		{"inf_lit", "Infinity"},
		{"neg_inf_lit", "-Infinity"},
		{"overflow_1e309", "1e309"},
		{"overflow_just_over_max", "1.7976931348623159e308"},
		{"hex_number", "0x10"},
		// Syntax errors
		{"trailing_comma_arr", "[1,]"},
		{"trailing_comma_obj", `{"a":1,}`},
		{"leading_comma_arr", "[,1]"},
		{"double_comma_arr", "[1,,2]"},
		{"missing_comma_arr", "[1 2]"},
		{"single_quoted_str", "'a'"},
		{"unquoted_key", "{a:1}"},
		{"missing_colon", `{"a" 1}`},
		{"missing_value", `{"a":}`},
		{"unterminated_arr", "[1, 2"},
		{"unterminated_obj", `{"a": 1`},
		{"line_comment", "// comment\n1"},
		{"block_comment", "/* comment */ 1"},
	}

	// Confirm Go's json.Valid agrees that syntax/number/control errors are invalid
	// (note: Go json.Valid allows duplicate keys & replaces lone surrogates with U+FFFD,
	// whereas Sheer strictly rejects them!).
	syntaxChecksForGo := []string{
		"", "   ", "\v1", "\f1", "123 456", "01", "-01", "+1", "1.", ".5",
		"1e", "1e+", "-", "NaN", "Infinity", "[1,]", `{"a":1,}`, "'a'", "{a:1}",
	}
	for _, bad := range syntaxChecksForGo {
		if json.Valid([]byte(bad)) {
			t.Fatalf("expected Go json.Valid(%q) to be false", bad)
		}
	}

	var sb strings.Builder
	sb.WriteString(`module app.m3a_json_rejection_depth_test

import std.encoding.json.{
    MAX_DEPTH, JsonValue,
    parse, stringify, stringifyPretty
}

@test
fn testRFC8259StrictRejections() {
`)
	for _, tc := range invalidVectors {
		fmt.Fprintf(&sb, "    assert parse(%s).isErr()\n", sheerStringLit(tc.input))
	}

	// Depth boundary: 128 accepted, 129 rejected (both arrays and objects, both parse and stringify!).
	arr128 := strings.Repeat("[", 128) + "0" + strings.Repeat("]", 128)
	arr129 := strings.Repeat("[", 129) + "0" + strings.Repeat("]", 129)
	obj128 := strings.Repeat(`{"a":`, 128) + "0" + strings.Repeat("}", 128)
	obj129 := strings.Repeat(`{"a":`, 129) + "0" + strings.Repeat("}", 129)

	fmt.Fprintf(&sb, "    let arr128 = %s\n", sheerStringLit(arr128))
	fmt.Fprintf(&sb, "    let arr129 = %s\n", sheerStringLit(arr129))
	fmt.Fprintf(&sb, "    let obj128 = %s\n", sheerStringLit(obj128))
	fmt.Fprintf(&sb, "    let obj129 = %s\n", sheerStringLit(obj129))
	sb.WriteString(`
    match parse(arr128) {
        Ok(vArr128) => {
            assert stringify(vArr128) == Ok(arr128)
            assert stringifyPretty(val: vArr128, indent: 1).isOk()
            let wrapped129 = JsonValue.Array([vArr128])
            assert stringify(wrapped129).isErr()
            assert stringifyPretty(val: wrapped129, indent: 1).isErr()
        },
        Err(_) => { assert false },
    }
    assert parse(arr129).isErr()

    match parse(obj128) {
        Ok(vObj128) => {
            assert stringify(vObj128) == Ok(obj128)
            assert stringifyPretty(val: vObj128, indent: 1).isOk()
            let mut m129: Map<String, JsonValue> = Map.new()
            m129.insert(key: "a", value: vObj128)
            let wrappedObj129 = JsonValue.Object(m129)
            assert stringify(wrappedObj129).isErr()
            assert stringifyPretty(val: wrappedObj129, indent: 1).isErr()
        },
        Err(_) => { assert false },
    }
    assert parse(obj129).isErr()
    assert MAX_DEPTH == 128
}
`)

	prog := checkSingleTestProg(t, sb.String(), "domain", true)
	assertDiffTestProgram(t, prog, nil)
}

func TestM3A_Json_AccessorsAndNonFiniteStringifyDiff(t *testing.T) {
	src := `module app.m3a_json_accessors_test

import std.encoding.json.{
    JsonValue,
    parse, stringify, stringifyPretty,
    isNull, asBool, asNumber, asString, asArray, asObject, getField, getIndex
}

@test
fn testNonFiniteAndCanonicalNumberStringify() {
    let nanVal = Float64.fromBits(9221120237041090560)
    let posInf = Float64.fromBits(9218868437227405312)
    let negInf = Float64.fromBits(-4503599627370496)
    let negZero = Float64.fromBits(-9223372036854775808)

    assert stringify(JsonValue.Number(nanVal)).isErr()
    assert stringify(JsonValue.Number(posInf)).isErr()
    assert stringify(JsonValue.Number(negInf)).isErr()
    assert stringifyPretty(val: JsonValue.Number(nanVal), indent: 2).isErr()
    assert stringifyPretty(val: JsonValue.Number(posInf), indent: 2).isErr()
    assert stringifyPretty(val: JsonValue.Number(negInf), indent: 2).isErr()

    assert stringify(JsonValue.Array([JsonValue.Number(nanVal)])).isErr()
    let mut badObj: Map<String, JsonValue> = Map.new()
    badObj.insert(key: "k", value: JsonValue.Number(posInf))
    assert stringify(JsonValue.Object(badObj)).isErr()

    assert stringify(JsonValue.Number(negZero)) == Ok("0")
    assert stringify(JsonValue.Number(0.0)) == Ok("0")
    assert stringify(JsonValue.Number(42.0)) == Ok("42")
    assert stringify(JsonValue.Number(-7.0)) == Ok("-7")
    assert stringify(JsonValue.Number(3.14)) == Ok("3.14")
    assert stringify(JsonValue.Number(100000000000000000000.0)) == Ok("1e20")
}

@test
fn testTypedAccessorsOnAllVariants() {
    let vNull = JsonValue.Null
    let vBool = JsonValue.Bool(true)
    let vNum = JsonValue.Number(12.5)
    let vNan = JsonValue.Number(Float64.fromBits(9221120237041090560))
    let vStr = JsonValue.String("sheer")
    let vArr = JsonValue.Array([JsonValue.Number(10.0), JsonValue.String("two")])
    let mut m: Map<String, JsonValue> = Map.new()
    m.insert(key: "name", value: JsonValue.String("alice"))
    m.insert(key: "score", value: JsonValue.Number(99.0))
    let vObj = JsonValue.Object(m)

    assert isNull(vNull)
    assert !isNull(vBool)
    assert !isNull(vNum)
    assert !isNull(vStr)
    assert !isNull(vArr)
    assert !isNull(vObj)

    assert asBool(vBool) == Some(true)
    assert asBool(vNull) == None
    assert asBool(vNum) == None

    assert asNumber(vNum) == Some(12.5)
    assert asNumber(vNan).isSome()
    assert asNumber(vStr) == None
    assert asNumber(vNull) == None

    assert asString(vStr) == Some("sheer")
    assert asString(vNull) == None
    assert asString(vBool) == None

    match asArray(vArr) {
        Some(xs) => {
            assert xs.len() == 2
            assert xs[0] == JsonValue.Number(10.0)
            assert xs[1] == JsonValue.String("two")
        },
        None => { assert false },
    }
    assert asArray(vObj).isNone()
    assert asArray(vNull).isNone()

    match asObject(vObj) {
        Some(obj) => {
            assert obj.len() == 2
            assert obj.get("name") == Some(JsonValue.String("alice"))
            assert obj.get("score") == Some(JsonValue.Number(99.0))
        },
        None => { assert false },
    }
    assert asObject(vArr).isNone()
    assert asObject(vNull).isNone()

    assert getField(val: vObj, key: "name") == Some(JsonValue.String("alice"))
    assert getField(val: vObj, key: "score") == Some(JsonValue.Number(99.0))
    assert getField(val: vObj, key: "missing") == None
    assert getField(val: vArr, key: "name") == None
    assert getField(val: vNull, key: "name") == None

    assert getIndex(val: vArr, index: 0) == Some(JsonValue.Number(10.0))
    assert getIndex(val: vArr, index: 1) == Some(JsonValue.String("two"))
    assert getIndex(val: vArr, index: -1) == None
    assert getIndex(val: vArr, index: 2) == None
    assert getIndex(val: vObj, index: 0) == None
    assert getIndex(val: vNull, index: 0) == None

    match parse("{\"items\":[1,{\"ok\":true}]}") {
        Ok(root) => {
            match getField(val: root, key: "items") {
                Some(itemsVal) => {
                    assert getIndex(val: itemsVal, index: 0) == Some(JsonValue.Number(1.0))
                    match getIndex(val: itemsVal, index: 1) {
                        Some(inner) => {
                            assert getField(val: inner, key: "ok") == Some(JsonValue.Bool(true))
                        },
                        None => { assert false },
                    }
                },
                None => { assert false },
            }
        },
        Err(_) => { assert false },
    }
}
`
	prog := checkSingleTestProg(t, src, "domain", true)
	assertDiffTestProgram(t, prog, nil)
}
