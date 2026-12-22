package codegen_test

import (
	"fmt"
	"math"
	"strconv"
	"strings"
	"testing"

	"github.com/sheerlang/sheer/internal/interp"
)

func sheerStringLit(s string) string {
	var b strings.Builder
	b.WriteByte('"')
	for _, r := range s {
		switch r {
		case '\\':
			b.WriteString(`\\`)
		case '"':
			b.WriteString(`\"`)
		case '\n':
			b.WriteString(`\n`)
		case '\r':
			b.WriteString(`\r`)
		case '\t':
			b.WriteString(`\t`)
		case '$':
			b.WriteString(`\$`)
		default:
			if r < 0x20 || r == 0x7f {
				fmt.Fprintf(&b, `\u{%X}`, r)
			} else {
				b.WriteRune(r)
			}
		}
	}
	b.WriteByte('"')
	return b.String()
}

// oracleFormatFloat64 uses Go's strconv.FormatFloat (shortest round-trip) as an
// independent oracle and formats its digits into Sheer's pinned canonical grammar:
// fixed decimal when -4 <= E < 16 (whole numbers end in ".0"), scientific lowercase
// "e" without '+' otherwise, and "NaN" / "Inf" / "-Inf" / "0.0" / "-0.0" for specials.
func oracleFormatFloat64(x float64) string {
	if math.IsNaN(x) {
		return "NaN"
	}
	if math.IsInf(x, 1) {
		return "Inf"
	}
	if math.IsInf(x, -1) {
		return "-Inf"
	}
	if x == 0 {
		if math.Signbit(x) {
			return "-0.0"
		}
		return "0.0"
	}
	neg := math.Signbit(x)
	ax := math.Abs(x)
	sci := strconv.FormatFloat(ax, 'e', -1, 64)
	mantStr, expStr, ok := strings.Cut(sci, "e")
	if !ok {
		panic("unexpected strconv.FormatFloat output: " + sci)
	}
	sciExp, err := strconv.Atoi(expStr)
	if err != nil {
		panic(err)
	}
	digits := strings.ReplaceAll(mantStr, ".", "")
	decExp := sciExp + 1

	var out strings.Builder
	if neg {
		out.WriteByte('-')
	}
	if sciExp >= -4 && sciExp < 16 {
		if decExp <= 0 {
			out.WriteString("0.")
			out.WriteString(strings.Repeat("0", -decExp))
			out.WriteString(digits)
		} else if decExp >= len(digits) {
			out.WriteString(digits)
			out.WriteString(strings.Repeat("0", decExp-len(digits)))
			out.WriteString(".0")
		} else {
			out.WriteString(digits[:decExp])
			out.WriteByte('.')
			out.WriteString(digits[decExp:])
		}
	} else {
		out.WriteByte(digits[0])
		if len(digits) > 1 {
			out.WriteByte('.')
			out.WriteString(digits[1:])
		}
		out.WriteByte('e')
		out.WriteString(strconv.Itoa(sciExp))
	}
	return out.String()
}

func TestM3A_TextConv_StdText_StringsOracle(t *testing.T) {
	var sb strings.Builder
	sb.WriteString(`module app.m3a_std_text_oracle_test

import std.text.{
    StringPair,
    isAsciiByte, isAsciiDigit, isAsciiHexDigit, isAsciiAlpha, isAsciiAlphanumeric, isAsciiWhitespace, isAscii,
    join, repeat, padLeft, padRight,
    trimStart, trimEnd, trimPrefix, trimSuffix,
    toUpperAscii, toLowerAscii, eqIgnoreAsciiCase,
    lines, splitOnce, lastIndexOf, countOccurrences
}

@test
fn testAsciiPredicatesAndIsAscii() {
    assert isAsciiByte(0)
    assert isAsciiByte(65)
    assert isAsciiByte(127)
    assert !isAsciiByte(-1)
    assert !isAsciiByte(128)
    assert !isAsciiByte(255)

    assert isAsciiDigit(48)
    assert isAsciiDigit(57)
    assert !isAsciiDigit(47)
    assert !isAsciiDigit(58)

    assert isAsciiHexDigit(48)
    assert isAsciiHexDigit(57)
    assert isAsciiHexDigit(65)
    assert isAsciiHexDigit(70)
    assert !isAsciiHexDigit(71)
    assert isAsciiHexDigit(97)
    assert isAsciiHexDigit(102)
    assert !isAsciiHexDigit(103)

    assert isAsciiAlpha(65)
    assert isAsciiAlpha(90)
    assert !isAsciiAlpha(91)
    assert isAsciiAlpha(97)
    assert isAsciiAlpha(122)
    assert !isAsciiAlpha(123)
    assert !isAsciiAlpha(48)

    assert isAsciiAlphanumeric(48)
    assert isAsciiAlphanumeric(57)
    assert isAsciiAlphanumeric(65)
    assert isAsciiAlphanumeric(122)
    assert !isAsciiAlphanumeric(45)
    assert !isAsciiAlphanumeric(95)

    assert isAsciiWhitespace(32)
    assert isAsciiWhitespace(9)
    assert isAsciiWhitespace(10)
    assert isAsciiWhitespace(13)
    assert isAsciiWhitespace(12)
    assert isAsciiWhitespace(11)
    assert !isAsciiWhitespace(33)
    assert !isAsciiWhitespace(0)

    assert isAscii("")
    assert isAscii("Hello, Sheer 123!\t\n")
    assert !isAscii("café")
    assert !isAscii("日本語")
    assert !isAscii("hi 🚀")
}

@test
fn testJoinRepeatPadTrimCaseOracle() {
`)

	joinCases := []struct {
		parts []string
		sep   string
	}{
		{nil, ","},
		{[]string{""}, ","},
		{[]string{"solo"}, ","},
		{[]string{"a", "b", "c"}, ","},
		{[]string{"a", "", "c"}, "::"},
		{[]string{"café", "日本語", "🚀"}, " | "},
	}
	for _, tc := range joinCases {
		want := strings.Join(tc.parts, tc.sep)
		var elemLits []string
		for _, p := range tc.parts {
			elemLits = append(elemLits, sheerStringLit(p))
		}
		fmt.Fprintf(&sb, "    assert join(parts: [%s], sep: %s) == %s\n",
			strings.Join(elemLits, ", "), sheerStringLit(tc.sep), sheerStringLit(want))
	}

	repeatCases := []struct {
		s     string
		count int
	}{
		{"", 0},
		{"", 5},
		{"abc", 0},
		{"abc", 1},
		{"ab", 4},
		{"é", 3},
	}
	for _, tc := range repeatCases {
		want := strings.Repeat(tc.s, tc.count)
		fmt.Fprintf(&sb, "    assert repeat(s: %s, count: %d) == %s\n",
			sheerStringLit(tc.s), tc.count, sheerStringLit(want))
	}

	sb.WriteString(`
    assert padLeft(s: "42", width: 5, padByte: 48) == "00042"
    assert padLeft(s: "hello", width: 3, padByte: 32) == "hello"
    assert padLeft(s: "", width: 3, padByte: 45) == "---"
    assert padLeft(s: "é", width: 4, padByte: 46) == "..é"

    assert padRight(s: "42", width: 5, padByte: 48) == "42000"
    assert padRight(s: "hello", width: 3, padByte: 32) == "hello"
    assert padRight(s: "", width: 3, padByte: 45) == "---"
    assert padRight(s: "é", width: 4, padByte: 46) == "é.."

    assert trimStart(" \t\r\n\u{0B}\u{0C}hello \t") == "hello \t"
    assert trimStart("   ") == ""
    assert trimStart("") == ""
    assert trimStart("  café  ") == "café  "

    assert trimEnd(" \thello \t\r\n\u{0B}\u{0C}") == " \thello"
    assert trimEnd("   ") == ""
    assert trimEnd("") == ""
    assert trimEnd("  café  ") == "  café"
`)

	prefixSuffixCases := []struct {
		s   string
		aff string
	}{
		{"foobar", "foo"},
		{"foobar", "bar"},
		{"foobar", ""},
		{"", "a"},
		{"café!", "café"},
		{"café!", "!"},
		{"aaa", "aa"},
	}
	for _, tc := range prefixSuffixCases {
		wantPre := strings.TrimPrefix(tc.s, tc.aff)
		wantSuf := strings.TrimSuffix(tc.s, tc.aff)
		fmt.Fprintf(&sb, "    assert trimPrefix(s: %s, prefix: %s) == %s\n",
			sheerStringLit(tc.s), sheerStringLit(tc.aff), sheerStringLit(wantPre))
		fmt.Fprintf(&sb, "    assert trimSuffix(s: %s, suffix: %s) == %s\n",
			sheerStringLit(tc.s), sheerStringLit(tc.aff), sheerStringLit(wantSuf))
	}

	asciiCaseSamples := []string{"", "abcXYZ123!@#", "Hello World", "already_lower", "ALREADY_UPPER"}
	for _, s := range asciiCaseSamples {
		fmt.Fprintf(&sb, "    assert toUpperAscii(%s) == %s\n", sheerStringLit(s), sheerStringLit(strings.ToUpper(s)))
		fmt.Fprintf(&sb, "    assert toLowerAscii(%s) == %s\n", sheerStringLit(s), sheerStringLit(strings.ToLower(s)))
	}
	// Non-ASCII bytes must pass through untouched in ASCII-only case conversion.
	sb.WriteString(`
    assert toUpperAscii("café-ß-日本語") == "CAFé-ß-日本語"
    assert toLowerAscii("CAFé-ß-日本語") == "café-ß-日本語"
    assert eqIgnoreAsciiCase(a: "Hello_123", b: "hELLO_123")
    assert !eqIgnoreAsciiCase(a: "Hello", b: "Hell")
    assert !eqIgnoreAsciiCase(a: "abc", b: "abd")
    assert eqIgnoreAsciiCase(a: "café", b: "CAFé")
    assert !eqIgnoreAsciiCase(a: "café", b: "CAFÉ")
}

@test
fn testLinesSplitLastIndexCountOracle() {
    let emptyLines: List<String> = []
    assert lines("") == emptyLines
    assert lines("\n") == [""]
    assert lines("\r\n") == [""]
    assert lines("a") == ["a"]
    assert lines("a\n") == ["a"]
    assert lines("a\nb\n") == ["a", "b"]
    assert lines("a\r\nb\r\n") == ["a", "b"]
    assert lines("a\nb\n\n") == ["a", "b", ""]
    assert lines("a\r\nb") == ["a", "b"]
    assert lines("a\rb") == ["a\rb"]
    assert lines("日本語\r\ncafé\n") == ["日本語", "café"]

    assert splitOnce(s: "hello", sep: "") == Some(StringPair { before: "", after: "hello" })
    assert splitOnce(s: "", sep: "") == Some(StringPair { before: "", after: "" })
`)

	cutCases := []struct {
		s   string
		sep string
	}{
		{"a=b=c", "="},
		{"key::val::more", "::"},
		{"nosep", ","},
		{"", ","},
		{"café:日本語:🚀", ":"},
		{":leading", ":"},
		{"trailing:", ":"},
	}
	for _, tc := range cutCases {
		before, after, found := strings.Cut(tc.s, tc.sep)
		if found {
			fmt.Fprintf(&sb, "    assert splitOnce(s: %s, sep: %s) == Some(StringPair { before: %s, after: %s })\n",
				sheerStringLit(tc.s), sheerStringLit(tc.sep), sheerStringLit(before), sheerStringLit(after))
		} else {
			fmt.Fprintf(&sb, "    assert splitOnce(s: %s, sep: %s) == None\n",
				sheerStringLit(tc.s), sheerStringLit(tc.sep))
		}
	}

	searchCases := []struct {
		s   string
		sub string
	}{
		{"", ""},
		{"abc", ""},
		{"", "a"},
		{"banana", "an"},
		{"banana", "na"},
		{"banana", "x"},
		{"aaaaa", "aa"},
		{"café-café", "café"},
		{"🚀a🚀b🚀", "🚀"},
	}
	for _, tc := range searchCases {
		lastIdx := strings.LastIndex(tc.s, tc.sub)
		if lastIdx >= 0 {
			fmt.Fprintf(&sb, "    assert lastIndexOf(s: %s, substr: %s) == Some(%d)\n",
				sheerStringLit(tc.s), sheerStringLit(tc.sub), lastIdx)
		} else {
			fmt.Fprintf(&sb, "    assert lastIndexOf(s: %s, substr: %s) == None\n",
				sheerStringLit(tc.s), sheerStringLit(tc.sub))
		}
		if tc.sub == "" {
			fmt.Fprintf(&sb, "    assert countOccurrences(s: %s, substr: \"\") == 0\n", sheerStringLit(tc.s))
		} else {
			wantCount := strings.Count(tc.s, tc.sub)
			fmt.Fprintf(&sb, "    assert countOccurrences(s: %s, substr: %s) == %d\n",
				sheerStringLit(tc.s), sheerStringLit(tc.sub), wantCount)
		}
	}

	sb.WriteString(`}

@test
fn testRepeatNegativeCountTrap() {
    let _ = repeat(s: "a", count: -1)
}

@test
fn testRepeatOverBudgetTrap() {
    let _ = repeat(s: "abcd", count: 20000000)
}

@test
fn testPadLeftNonAsciiTrap() {
    let _ = padLeft(s: "a", width: 5, padByte: 128)
}

@test
fn testPadRightNegativeWidthTrap() {
    let _ = padRight(s: "a", width: -1, padByte: 32)
}
`)

	prog := checkSingleTestProg(t, sb.String(), "domain", true)
	assertDiffTestProgram(t, prog, map[string]string{
		"testRepeatNegativeCountTrap": interp.TrapContract,
		"testRepeatOverBudgetTrap":    interp.TrapContract,
		"testPadLeftNonAsciiTrap":     interp.TrapContract,
		"testPadRightNegativeWidthTrap": interp.TrapContract,
	})
}

func TestM3A_TextConv_BoolAndIntegers_StrconvOracle(t *testing.T) {
	var sb strings.Builder
	sb.WriteString(`module app.m3a_std_text_conv_int_test

import std.text.conv.{
    formatBool, parseBool,
    formatInt32, formatInt64, formatInt32Radix, formatInt64Radix,
    parseInt32, parseInt64, parseInt32Radix, parseInt64Radix
}

@test
fn testBoolConv() {
    assert formatBool(true) == "true"
    assert formatBool(false) == "false"
    assert parseBool("true") == Ok(true)
    assert parseBool("false") == Ok(false)
    assert parseBool("").isErr()
    assert parseBool("True").isErr()
    assert parseBool("FALSE").isErr()
    assert parseBool("1").isErr()
    assert parseBool("0").isErr()
    assert parseBool(" true").isErr()
    assert parseBool("true ").isErr()
}

@test
fn testInt32AndInt64Oracle() {
`)

	radices := []int{2, 8, 10, 16, 36}
	i32Vals := []int32{0, 1, -1, 7, -7, 10, -10, 35, -36, 255, -256, 123456789, -987654321, math.MaxInt32, math.MinInt32, math.MinInt32 + 1}
	for i, v := range i32Vals {
		fmt.Fprintf(&sb, "    let v32_%d: Int32 = %d\n", i, v)
		want10 := strconv.FormatInt(int64(v), 10)
		fmt.Fprintf(&sb, "    assert formatInt32(v32_%d) == %s\n", i, sheerStringLit(want10))
		fmt.Fprintf(&sb, "    assert parseInt32(%s) == Ok(v32_%d)\n", sheerStringLit(want10), i)
		for _, r := range radices {
			want := strconv.FormatInt(int64(v), r)
			fmt.Fprintf(&sb, "    assert formatInt32Radix(v: v32_%d, radix: %d) == %s\n", i, r, sheerStringLit(want))
			fmt.Fprintf(&sb, "    assert parseInt32Radix(s: %s, radix: %d) == Ok(v32_%d)\n", sheerStringLit(want), r, i)
			if upper := strings.ToUpper(want); upper != want {
				fmt.Fprintf(&sb, "    assert parseInt32Radix(s: %s, radix: %d) == Ok(v32_%d)\n", sheerStringLit(upper), r, i)
			}
		}
	}

	i64Vals := []int64{0, 1, -1, 42, -42, 1 << 32, -(1 << 32), 1234567890123456789, -1234567890123456789, math.MaxInt64, math.MinInt64, math.MinInt64 + 1}
	for i, v := range i64Vals {
		fmt.Fprintf(&sb, "    let v64_%d: Int64 = %d\n", i, v)
		want10 := strconv.FormatInt(v, 10)
		fmt.Fprintf(&sb, "    assert formatInt64(v64_%d) == %s\n", i, sheerStringLit(want10))
		fmt.Fprintf(&sb, "    assert parseInt64(%s) == Ok(v64_%d)\n", sheerStringLit(want10), i)
		for _, r := range radices {
			want := strconv.FormatInt(v, r)
			fmt.Fprintf(&sb, "    assert formatInt64Radix(v: v64_%d, radix: %d) == %s\n", i, r, sheerStringLit(want))
			fmt.Fprintf(&sb, "    assert parseInt64Radix(s: %s, radix: %d) == Ok(v64_%d)\n", sheerStringLit(want), r, i)
			if upper := strings.ToUpper(want); upper != want {
				fmt.Fprintf(&sb, "    assert parseInt64Radix(s: %s, radix: %d) == Ok(v64_%d)\n", sheerStringLit(upper), r, i)
			}
		}
	}

	sb.WriteString(`
    assert parseInt32("+0") == Ok(0)
    assert parseInt32("-0") == Ok(0)
    assert parseInt32("+42") == Ok(42)
    assert parseInt32Radix(s: "+deadBEEF", radix: 16).isErr()
    assert parseInt32Radix(s: "7fFfFfFf", radix: 16) == Ok(2147483647)
    assert parseInt32Radix(s: "-80000000", radix: 16) == Ok(-2147483648)

    assert parseInt32("2147483648").isErr()
    assert parseInt32("-2147483649").isErr()
    assert parseInt32("999999999999").isErr()
    assert parseInt32("").isErr()
    assert parseInt32("+").isErr()
    assert parseInt32("-").isErr()
    assert parseInt32(" 42").isErr()
    assert parseInt32("42 ").isErr()
    assert parseInt32("1_000").isErr()
    assert parseInt32Radix(s: "12g", radix: 16).isErr()
    assert parseInt32Radix(s: "2", radix: 2).isErr()

    assert parseInt64("+0") == Ok(0)
    assert parseInt64("-0") == Ok(0)
    assert parseInt64("+9223372036854775807") == Ok(9223372036854775807)
    assert parseInt64("-9223372036854775808") == Ok(-9223372036854775808)
    assert parseInt64("9223372036854775808").isErr()
    assert parseInt64("-9223372036854775809").isErr()
    assert parseInt64("99999999999999999999999").isErr()
    assert parseInt64("").isErr()
    assert parseInt64("+").isErr()
    assert parseInt64("-").isErr()
    assert parseInt64(" 1").isErr()
    assert parseInt64("1_000").isErr()
    assert parseInt64Radix(s: "123z", radix: 35).isErr()
}

@test
fn testFormatInt32RadixLowTrap() {
    let _ = formatInt32Radix(v: 1, radix: 1)
}

@test
fn testParseInt64RadixHighTrap() {
    let _ = parseInt64Radix(s: "1", radix: 37)
}
`)

	prog := checkSingleTestProg(t, sb.String(), "domain", true)
	assertDiffTestProgram(t, prog, map[string]string{
		"testFormatInt32RadixLowTrap":  interp.TrapContract,
		"testParseInt64RadixHighTrap":  interp.TrapContract,
	})
}

func TestM3A_TextConv_Float64_StrconvOracleAndEdgeVectors(t *testing.T) {
	// Collect critical IEEE-754 bit patterns to verify formatFloat64 + round-trip parseFloat64
	// against Go's strconv.FormatFloat / strconv.ParseFloat.
	floatVals := []float64{
		0.0,
		math.Copysign(0.0, -1),
		math.NaN(),
		math.Inf(1),
		math.Inf(-1),
		1.0,
		-1.0,
		2.0,
		4.0,
		0.5,
		0.25,
		10.0,
		15.0,
		42.0,
		1000.0,
		1024.0,
		0.1,
		0.2,
		0.3,
		0.0001,
		0.00009999,
		1e-4,
		1e-5,
		1e15,
		1e16,
		1e20,
		1e23,
		-1e23,
		math.Pi,
		math.E,
		math.SmallestNonzeroFloat64,             // 5e-324 (min subnormal)
		-math.SmallestNonzeroFloat64,            // -5e-324
		math.Float64frombits(0x0000000000000002), // 1e-323
		math.Float64frombits(0x0000000000000003), // 1.5e-323
		math.Float64frombits(0x000FFFFFFFFFFFFF), // 2.225073858507201e-308 (max subnormal)
		math.Float64frombits(0x0010000000000000), // 2.2250738585072014e-308 (min normal)
		math.Float64frombits(0x0010000000000001), // min normal + 1 ULP
		math.Float64frombits(0x0020000000000000), // 2^-1021 (lower boundary!)
		math.MaxFloat64,                         // 1.7976931348623157e308
		-math.MaxFloat64,                        // -1.7976931348623157e308
		9007199254740992.0,                      // 2^53 (lower boundary!)
		9007199254740991.0,                      // 2^53 - 1
		math.Pow(2, -1022),
		math.Pow(2, -1021),
		math.Pow(2, 1023),
		math.Pow(2, 100),
		math.Pow(2, -100),
		math.Float64frombits(0x3FEFFFFFFFFFFFFF), // 1 - 2^-53
		math.Float64frombits(0x3FF0000000000001), // 1 + 2^-52
		math.Float64frombits(0x4024000000000000), // 10.0
		math.Float64frombits(0x4023FFFFFFFFFFFF), // just below 10.0
		math.Float64frombits(0x4024000000000001), // just above 10.0
		math.Float64frombits(0x4341C37937E08000), // 1e16
		math.Float64frombits(0x4341C37937E07FFF), // just below 1e16
		math.Float64frombits(0x4341C37937E08001), // just above 1e16
		// Burger-Dybvig decimal tie-breaking and boundary stress values
		1.2345678901234567,
		1.2345678901234565,
		9.999999999999998e-5,
		9.999999999999999e-5,
		1e-308,
		1e-320,
		1e308,
		1e-20,
		1e-22,
		1e-23,
		1e22,
	}

	// Add 40 deterministic pseudo-random IEEE-754 Float64 values spanning normal and subnormal ranges.
	var rngState uint64 = 0x5348454552000001
	nextRand := func() uint64 {
		rngState += 0x9e3779b97f4a7c15
		z := rngState
		z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9
		z = (z ^ (z >> 27)) * 0x94d049bb133111eb
		return z ^ (z >> 31)
	}
	for i := 0; i < 32; i++ {
		raw := nextRand()
		exp := (raw >> 52) & 0x7FF
		if exp == 0x7FF {
			raw = (raw &^ (uint64(0x7FF) << 52)) | (uint64(1023) << 52)
		}
		floatVals = append(floatVals, math.Float64frombits(raw))
	}
	for i := 0; i < 8; i++ {
		mant := (nextRand() & 0x000FFFFFFFFFFFFF) | 1
		sign := (uint64(i&1) << 63)
		floatVals = append(floatVals, math.Float64frombits(sign|mant))
	}

	var sb strings.Builder
	sb.WriteString(`module app.m3a_std_text_conv_float_test

import std.text.conv.{formatFloat64, parseFloat64}

@test
fn testFormatFloat64OracleAndRoundTrip() {
`)
	for i, x := range floatVals {
		bits := int64(math.Float64bits(x))
		want := oracleFormatFloat64(x)
		fmt.Fprintf(&sb, "    let f_%d = Float64.fromBits(%d)\n", i, bits)
		fmt.Fprintf(&sb, "    let s_%d = formatFloat64(f_%d)\n", i, i)
		fmt.Fprintf(&sb, "    assert s_%d == %s\n", i, sheerStringLit(want))
		if math.IsNaN(x) {
			fmt.Fprintf(&sb, "    match parseFloat64(s_%d) { Ok(v) => { assert v.isNaN() }, Err(_) => { assert false } }\n", i)
		} else {
			fmt.Fprintf(&sb, "    match parseFloat64(s_%d) { Ok(v) => { assert v.toBits() == %d }, Err(_) => { assert false } }\n", i, bits)
		}
	}
	sb.WriteString(`}

@test
fn testParseFloat64OracleEdgeAndHalfwayVectors() {
`)

	// Valid strings parsed and bit-compared against Go's strconv.ParseFloat(s, 64).
	parseValidStrings := []string{
		"0",
		"+0",
		"-0",
		"0.0",
		"-0.0",
		"+0.0",
		"0e0",
		"-0e999999999",
		"0.0000000000000000000000000000e-999999999",
		"1",
		"+1",
		"-1",
		"1.0",
		"15.0",
		"42.0",
		"0.1",
		"0.2",
		"0.3",
		"0.0001",
		"0.00009999",
		"1e15",
		"1e16",
		"1e20",
		"1e23",
		"1e-4",
		"1e-5",
		"1E+2",
		"1E-2",
		"000123.45000",
		"Inf",
		"+Inf",
		"-Inf",
		"Infinity",
		"+Infinity",
		"-Infinity",
		// Exact subnormal / normal boundaries
		"5e-324",
		"-5e-324",
		"4.9406564584124654e-324",
		"2.225073858507201e-308",
		"2.2250738585072011e-308",
		"2.2250738585072012e-308",
		"2.2250738585072014e-308",
		"1.7976931348623157e308",
		"-1.7976931348623157e308",
		"9007199254740991",
		"9007199254740992",
		"9007199254740993", // exact halfway tie -> rounds to even 9007199254740992
		"9007199254740994",
		"9007199254740995", // exact halfway tie -> rounds to even 9007199254740996
		// Halfway ties near 1.0 and Clinger boundary
		"1.00000000000000011102230246251565404236316680908203125",  // 1 + 2^-53 -> rounds to even 1.0
		"1.000000000000000111022302462515654042363166809082031251", // 1 + 2^-53 + eps -> rounds up to 1 + 2^-52
		"1.00000000000000033306690738754696212708950042724609375",  // 1 + 3*2^-53 -> rounds to even 1 + 2^-51
		"18014398509481984.5",
		"18014398509481985.5",
		// Subnormal halfway tie around 2^-1075 = 2.4703282292062327208828439643411...e-324
		"1e-324",
		"-1e-324",
		"2.47e-324",
		"2.48e-324",
		"-2.47e-324",
		"-2.48e-324",
		"1e-400",
		"-1e-400",
		"1e-99999999999999999999",
		// 768+ digit sticky-bit truncation stress: 1 + 2^-53 + 10^-800 MUST round UP (not tie to even!)
		"1.00000000000000011102230246251565404236316680908203125" + strings.Repeat("0", 750) + "1",
		"1.00000000000000011102230246251565404236316680908203125" + strings.Repeat("0", 750) + "0",
	}

	for i, s := range parseValidStrings {
		want, err := strconv.ParseFloat(s, 64)
		if err != nil {
			t.Fatalf("Go strconv.ParseFloat(%q) unexpectedly failed: %v", s, err)
		}
		wantBits := int64(math.Float64bits(want))
		fmt.Fprintf(&sb, "    match parseFloat64(%s) { Ok(v) => { assert v.toBits() == %d }, Err(_) => { assert false } }\n",
			sheerStringLit(s), wantBits)
		_ = i
	}

	sb.WriteString(`
    match parseFloat64("NaN") {
        Ok(v) => { assert v.isNaN() },
        Err(_) => { assert false },
    }

    assert parseFloat64("1.7976931348623159e308").isErr()
    assert parseFloat64("-1.7976931348623159e308").isErr()
    assert parseFloat64("1e309").isErr()
    assert parseFloat64("-1e309").isErr()
    assert parseFloat64("1e99999999999999999999").isErr()

    assert parseFloat64("").isErr()
    assert parseFloat64(".").isErr()
    assert parseFloat64(".5").isErr()
    assert parseFloat64("5.").isErr()
    assert parseFloat64("5.e2").isErr()
    assert parseFloat64("1e").isErr()
    assert parseFloat64("1e+").isErr()
    assert parseFloat64("1e-").isErr()
    assert parseFloat64("1_000").isErr()
    assert parseFloat64("+NaN").isErr()
    assert parseFloat64("-NaN").isErr()
    assert parseFloat64("nan").isErr()
    assert parseFloat64("inf").isErr()
    assert parseFloat64(" 1.0").isErr()
    assert parseFloat64("1.0 ").isErr()
    assert parseFloat64("1.0x").isErr()
    assert parseFloat64("+").isErr()
    assert parseFloat64("-").isErr()
}
`)

	prog := checkSingleTestProg(t, sb.String(), "domain", true)
	assertDiffTestProgram(t, prog, nil)
}
