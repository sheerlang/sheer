package codegen_test

import (
	"encoding/base64"
	"encoding/hex"
	"fmt"
	"strings"
	"testing"
	"unicode/utf8"
)

func sheerBytesExpr(data []byte) string {
	if len(data) == 0 {
		return "Bytes.new()"
	}
	parts := make([]string, len(data))
	for i, b := range data {
		parts[i] = fmt.Sprintf("%d", int(b))
	}
	return fmt.Sprintf("mkBytes([%s])", strings.Join(parts, ", "))
}

// oracleDecodeLossyMaximalSubpart decodes arbitrary bytes into valid UTF-8 using
// Go's utf8.DecodeRune for valid runes and the Unicode Standard §3.9 / WHATWG
// "maximal subpart of an ill-formed subsequence" rule (1..3 bytes per U+FFFD).
// Note: Go's utf8.DecodeRune alone always advances by 1 byte on invalid input;
// this oracle uses utf8.DecodeRune for every valid sequence and enforces the
// Unicode §3.9 Table 3-7 maximal subpart width on invalid prefixes.
func oracleDecodeLossyMaximalSubpart(data []byte) string {
	var out strings.Builder
	for i := 0; i < len(data); {
		r, sz := utf8.DecodeRune(data[i:])
		if r != utf8.RuneError || sz == 3 {
			out.WriteRune(r)
			i += sz
			continue
		}
		out.WriteRune(utf8.RuneError)
		b0 := data[i]
		if b0 >= 0xE0 && b0 <= 0xEF {
			lo1, hi1 := byte(0x80), byte(0xBF)
			if b0 == 0xE0 {
				lo1 = 0xA0
			} else if b0 == 0xED {
				hi1 = 0x9F
			}
			if i+1 < len(data) && data[i+1] >= lo1 && data[i+1] <= hi1 {
				i += 2
				continue
			}
		} else if b0 >= 0xF0 && b0 <= 0xF4 {
			lo1, hi1 := byte(0x80), byte(0xBF)
			if b0 == 0xF0 {
				lo1 = 0x90
			} else if b0 == 0xF4 {
				hi1 = 0x8F
			}
			if i+1 < len(data) && data[i+1] >= lo1 && data[i+1] <= hi1 {
				if i+2 < len(data) && data[i+2] >= 0x80 && data[i+2] <= 0xBF {
					i += 3
					continue
				}
				i += 2
				continue
			}
		}
		i++
	}
	return out.String()
}

func TestM3A_Encodings_Utf8_OracleAndRFC3629(t *testing.T) {
	var sb strings.Builder
	sb.WriteString(`module app.m3a_std_encoding_utf8_test

import std.encoding.utf8.{
    REPLACEMENT_SCALAR, MAX_SCALAR, Utf8Scalar,
    isValidScalar, scalarByteLen, decodeScalarAt, isValid,
    encodeScalar, decodeScalars, encodeScalars, scalarCount, decodeLossy
}

fn mkBytes(xs: List<Int32>) -> Bytes {
    match Bytes.fromList(xs) {
        Ok(b) => { return b },
        Err(_) => {
            assert false
            return Bytes.new()
        },
    }
}

@test
fn testUtf8ConstantsAndScalarPredicatesOracle() {
    assert REPLACEMENT_SCALAR == 65533
    assert MAX_SCALAR == 1114111
`)

	scalarCases := []int32{
		-2147483648, -1,
		0x0000, 0x0001, 0x0041, 0x007F,
		0x0080, 0x00E9, 0x07FF,
		0x0800, 0x3042, 0xD7FF,
		0xD800, 0xD801, 0xDBFF, 0xDC00, 0xDFFF,
		0xE000, 0xFFFD, 0xFFFF,
		0x10000, 0x1F680, 0x10FFFF,
		0x110000, 2147483647,
	}
	for _, cp := range scalarCases {
		valid := utf8.ValidRune(rune(cp))
		rlen := utf8.RuneLen(rune(cp))
		fmt.Fprintf(&sb, "    assert isValidScalar(%d) == %v\n", cp, valid)
		if valid {
			fmt.Fprintf(&sb, "    assert scalarByteLen(%d) == Some(%d)\n", cp, rlen)
			var buf [4]byte
			n := utf8.EncodeRune(buf[:], rune(cp))
			fmt.Fprintf(&sb, "    assert encodeScalar(%d) == Ok(%s)\n", cp, sheerBytesExpr(buf[:n]))
			fmt.Fprintf(&sb, "    assert decodeScalarAt(data: %s, offset: 0) == Ok(Utf8Scalar { codepoint: %d, byteLen: %d })\n",
				sheerBytesExpr(buf[:n]), cp, n)
		} else {
			fmt.Fprintf(&sb, "    assert scalarByteLen(%d) == None\n", cp)
			fmt.Fprintf(&sb, "    assert encodeScalar(%d).isErr()\n", cp)
		}
	}

	sb.WriteString(`}

@test
fn testUtf8DecodeScalarAtOffsetsAndRFC3629Rejections() {
    let empty = Bytes.new()
    assert decodeScalarAt(data: empty, offset: 0).isErr()
    assert decodeScalarAt(data: empty, offset: -1).isErr()

    let multi = "Aé中🚀".toBytes()
    assert decodeScalarAt(data: multi, offset: -1).isErr()
    assert decodeScalarAt(data: multi, offset: 0) == Ok(Utf8Scalar { codepoint: 65, byteLen: 1 })
    assert decodeScalarAt(data: multi, offset: 1) == Ok(Utf8Scalar { codepoint: 233, byteLen: 2 })
    assert decodeScalarAt(data: multi, offset: 2).isErr()
    assert decodeScalarAt(data: multi, offset: 3) == Ok(Utf8Scalar { codepoint: 20013, byteLen: 3 })
    assert decodeScalarAt(data: multi, offset: 6) == Ok(Utf8Scalar { codepoint: 128640, byteLen: 4 })
    assert decodeScalarAt(data: multi, offset: 10).isErr()
    assert decodeScalarAt(data: multi, offset: 11).isErr()
`)

	invalidSequences := [][]byte{
		// Lone continuation bytes
		{0x80},
		{0xBF},
		// Overlong 2-byte
		{0xC0, 0x80},
		{0xC0, 0xAF},
		{0xC1, 0xBF},
		// Overlong 3-byte
		{0xE0, 0x80, 0xAF},
		{0xE0, 0x9F, 0xBF},
		// Overlong 4-byte
		{0xF0, 0x80, 0x80, 0xAF},
		{0xF0, 0x8F, 0xBF, 0xBF},
		// UTF-16 surrogates U+D800..U+DFFF
		{0xED, 0xA0, 0x80},
		{0xED, 0xAD, 0xBF},
		{0xED, 0xAE, 0x80},
		{0xED, 0xB0, 0x80},
		{0xED, 0xBF, 0xBF},
		// Above U+10FFFF
		{0xF4, 0x90, 0x80, 0x80},
		{0xF4, 0xBF, 0xBF, 0xBF},
		{0xF5, 0x80, 0x80, 0x80},
		{0xFE},
		{0xFF},
		// Truncated sequences
		{0xC2},
		{0xE0},
		{0xE0, 0xA0},
		{0xE1, 0x80},
		{0xED, 0x9F},
		{0xF0},
		{0xF0, 0x90},
		{0xF0, 0x90, 0x80},
		{0xF4, 0x8F, 0xBF},
		// Invalid continuation bytes
		{0xC2, 0x41},
		{0xE1, 0x41, 0x80},
		{0xE1, 0x80, 0x41},
		{0xF0, 0x90, 0x41, 0x80},
		{0xF0, 0x90, 0x80, 0x41},
	}

	for _, seq := range invalidSequences {
		if utf8.Valid(seq) {
			t.Fatalf("expected invalid UTF-8 sequence %x, but Go utf8.Valid returned true", seq)
		}
		expr := sheerBytesExpr(seq)
		fmt.Fprintf(&sb, "    assert decodeScalarAt(data: %s, offset: 0).isErr()\n", expr)
		fmt.Fprintf(&sb, "    assert !isValid(%s)\n", expr)
	}

	sb.WriteString(`}

@test
fn testUtf8IsValidScalarsAndLossyOracle() {
`)

	validStrings := []string{
		"",
		"ASCII 0123456789!@#",
		"\x00\x7f",
		"café",
		"日本語",
		"a\x00\u007f\u0080\u07ff\u0800\ud7ff\ue000\ufffd\uffff\U00010000\U0001F680\U0010FFFF",
	}
	for _, s := range validStrings {
		raw := []byte(s)
		if !utf8.Valid(raw) {
			t.Fatalf("expected valid UTF-8 for %q", s)
		}
		runes := []rune(s)
		runeParts := make([]string, len(runes))
		for i, r := range runes {
			runeParts[i] = fmt.Sprintf("%d", int32(r))
		}
		listLit := "[]"
		if len(runeParts) > 0 {
			listLit = "[" + strings.Join(runeParts, ", ") + "]"
		}
		sLit := sheerStringLit(s)
		bExpr := sheerBytesExpr(raw)
		fmt.Fprintf(&sb, "    assert isValid(%s)\n", bExpr)
		fmt.Fprintf(&sb, "    assert scalarCount(%s) == %d\n", sLit, utf8.RuneCountInString(s))
		if len(runes) == 0 {
			fmt.Fprintf(&sb, "    let emptyScalars: List<Int32> = []\n")
			fmt.Fprintf(&sb, "    assert decodeScalars(%s) == emptyScalars\n", sLit)
			fmt.Fprintf(&sb, "    assert encodeScalars(emptyScalars) == Ok(%s)\n", sLit)
		} else {
			fmt.Fprintf(&sb, "    assert decodeScalars(%s) == %s\n", sLit, listLit)
			fmt.Fprintf(&sb, "    assert encodeScalars(%s) == Ok(%s)\n", listLit, sLit)
		}
		fmt.Fprintf(&sb, "    assert decodeLossy(%s) == %s\n", bExpr, sLit)
	}

	sb.WriteString(`
    assert encodeScalars([65, -1, 66]).isErr()
    assert encodeScalars([65, 55296]).isErr()
    assert encodeScalars([57343]).isErr()
    assert encodeScalars([1114112]).isErr()
`)

	lossyCases := []struct {
		raw  []byte
		want string
	}{
		// Overlong sequences: each byte is a 1-byte maximal subpart
		{[]byte{0xC0, 0xAF}, "\uFFFD\uFFFD"},
		{[]byte{0xE0, 0x80, 0xAF}, "\uFFFD\uFFFD\uFFFD"},
		{[]byte{0xF0, 0x80, 0x80, 0xAF}, "\uFFFD\uFFFD\uFFFD\uFFFD"},
		// UTF-16 surrogates & above-max: 1-byte maximal subparts
		{[]byte{0xED, 0xA0, 0x80}, "\uFFFD\uFFFD\uFFFD"},
		{[]byte{0xED, 0xBF, 0xBF}, "\uFFFD\uFFFD\uFFFD"},
		{[]byte{0xF4, 0x90, 0x80, 0x80}, "\uFFFD\uFFFD\uFFFD\uFFFD"},
		// Truncated valid 2-byte prefix of 3-byte sequence (maximal subpart = 2 bytes -> 1 U+FFFD)
		{[]byte{0xE1, 0x80}, "\uFFFD"},
		{[]byte{0xE1, 0x80, 'A'}, "\uFFFDA"},
		{[]byte{0xE0, 0xA0, 'B'}, "\uFFFDB"},
		{[]byte{0xED, 0x9F, 'C'}, "\uFFFDC"},
		// Truncated valid 2-byte and 3-byte prefixes of 4-byte sequences (1 U+FFFD each)
		{[]byte{0xF0, 0x90}, "\uFFFD"},
		{[]byte{0xF0, 0x90, 'X'}, "\uFFFDX"},
		{[]byte{0xF0, 0x90, 0x80}, "\uFFFD"},
		{[]byte{0xF0, 0x90, 0x80, 'Y'}, "\uFFFDY"},
		{[]byte{0xF4, 0x8F, 0xBF}, "\uFFFD"},
		{[]byte{0xF4, 0x8F, 0xBF, 'Z'}, "\uFFFDZ"},
		// Mixed valid and ill-formed subsequences
		{[]byte{'h', 'i', 0xFF, 0xC3, 0xA9, 0xF0, 0x90, 0x80, 0xF0, 0x9F, 0x9A, 0x80, 0x80}, "hi\uFFFDé\uFFFD🚀\uFFFD"},
		{[]byte{0xC2, 0xC2, 0xA2}, "\uFFFD¢"},
	}

	for _, tc := range lossyCases {
		oracleWant := oracleDecodeLossyMaximalSubpart(tc.raw)
		if oracleWant != tc.want {
			t.Fatalf("lossy oracle mismatch on %x: got %q, want %q", tc.raw, oracleWant, tc.want)
		}
		fmt.Fprintf(&sb, "    assert !isValid(%s)\n", sheerBytesExpr(tc.raw))
		fmt.Fprintf(&sb, "    assert decodeLossy(%s) == %s\n", sheerBytesExpr(tc.raw), sheerStringLit(oracleWant))
	}

	sb.WriteString("}\n")

	prog := checkSingleTestProg(t, sb.String(), "domain", true)
	assertDiffTestProgram(t, prog, nil)
}

func TestM3A_Encodings_Hex_OracleAndRFC4648(t *testing.T) {
	var sb strings.Builder
	sb.WriteString(`module app.m3a_std_encoding_hex_test

import std.encoding.hex.{encode, encodeUpper, decode}

fn mkBytes(xs: List<Int32>) -> Bytes {
    match Bytes.fromList(xs) {
        Ok(b) => { return b },
        Err(_) => {
            assert false
            return Bytes.new()
        },
    }
}

@test
fn testHexRFC4648AndGoOracle() {
`)

	allBytes := make([]byte, 256)
	for i := range allBytes {
		allBytes[i] = byte(i)
	}
	hexVectors := [][]byte{
		// RFC 4648 §10 test vectors
		{},
		[]byte("f"),
		[]byte("fo"),
		[]byte("foo"),
		[]byte("foob"),
		[]byte("fooba"),
		[]byte("foobar"),
		// Binary edge patterns
		{0x00},
		{0xFF},
		{0x00, 0x01, 0x09, 0x0A, 0x0F, 0x10, 0x7F, 0x80, 0xDE, 0xAD, 0xBE, 0xEF},
		allBytes,
	}

	for _, raw := range hexVectors {
		lower := hex.EncodeToString(raw)
		upper := strings.ToUpper(lower)
		dec, err := hex.DecodeString(lower)
		if err != nil || string(dec) != string(raw) {
			t.Fatalf("Go hex oracle failed on %x: %v", raw, err)
		}
		bExpr := sheerBytesExpr(raw)
		fmt.Fprintf(&sb, "    assert encode(%s) == %s\n", bExpr, sheerStringLit(lower))
		fmt.Fprintf(&sb, "    assert encodeUpper(%s) == %s\n", bExpr, sheerStringLit(upper))
		fmt.Fprintf(&sb, "    assert decode(%s) == Ok(%s)\n", sheerStringLit(lower), bExpr)
		fmt.Fprintf(&sb, "    assert decode(%s) == Ok(%s)\n", sheerStringLit(upper), bExpr)
	}

	mixedInputs := []string{"DeAdBeEf", "0123456789aBcDeF", "Ff00Aa55"}
	for _, s := range mixedInputs {
		dec, err := hex.DecodeString(s)
		if err != nil {
			t.Fatalf("Go hex.DecodeString(%q) failed: %v", s, err)
		}
		fmt.Fprintf(&sb, "    assert decode(%s) == Ok(%s)\n", sheerStringLit(s), sheerBytesExpr(dec))
	}

	invalidHex := []string{
		"a",
		"abc",
		"0",
		"zz",
		"0g",
		"g0",
		"0G",
		"G0",
		"0x00",
		"0X00",
		" 00",
		"00 ",
		"00\n",
		"00\r",
		"00\t",
		"00 11",
		"0/",
		"0:",
		"0@",
		"0`",
		"é",
	}
	for _, s := range invalidHex {
		if _, err := hex.DecodeString(s); err == nil {
			t.Fatalf("Go hex.DecodeString(%q) unexpectedly succeeded", s)
		}
		fmt.Fprintf(&sb, "    assert decode(%s).isErr()\n", sheerStringLit(s))
	}

	sb.WriteString(`
    match decode("abzz") {
        Ok(_) => { assert false },
        Err(msg) => { assert msg.contains("offset 2") },
    }
    match decode("ab0z") {
        Ok(_) => { assert false },
        Err(msg) => { assert msg.contains("offset 3") },
    }
}
`)

	prog := checkSingleTestProg(t, sb.String(), "domain", true)
	assertDiffTestProgram(t, prog, nil)
}

func TestM3A_Encodings_Base64_OracleAndRFC4648(t *testing.T) {
	var sb strings.Builder
	sb.WriteString(`module app.m3a_std_encoding_base64_test

import std.encoding.base64.{
    encodeStd, decodeStd,
    encodeRawStd, decodeRawStd,
    encodeUrl, decodeUrl,
    encodeRawUrl, decodeRawUrl
}

fn mkBytes(xs: List<Int32>) -> Bytes {
    match Bytes.fromList(xs) {
        Ok(b) => { return b },
        Err(_) => {
            assert false
            return Bytes.new()
        },
    }
}

@test
fn testBase64RFC4648AllVariantsOracle() {
`)

	allBytes := make([]byte, 256)
	for i := range allBytes {
		allBytes[i] = byte(i)
	}
	vectors := [][]byte{
		// RFC 4648 §10 test vectors
		{},
		[]byte("f"),
		[]byte("fo"),
		[]byte("foo"),
		[]byte("foob"),
		[]byte("fooba"),
		[]byte("foobar"),
		// Sextets 62 ('+'/'-') and 63 ('/'/'_') exercise
		{0xFB},
		{0xFF},
		{0xFB, 0xEF},
		{0xFB, 0xFF},
		{0xFB, 0xEF, 0xFF},
		{0xFF, 0xFF, 0xFF},
		{0xF8, 0xFC, 0xFE, 0xFF},
		{0x00},
		{0x00, 0x00},
		{0x00, 0x00, 0x00},
		{0x00, 0x00, 0x00, 0x00},
		{0x01, 0x02, 0x03, 0x04, 0x05},
		{0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07},
		allBytes,
	}

	stdStrict := base64.StdEncoding.Strict()
	rawStdStrict := base64.RawStdEncoding.Strict()
	urlStrict := base64.URLEncoding.Strict()
	rawUrlStrict := base64.RawURLEncoding.Strict()

	for _, raw := range vectors {
		bExpr := sheerBytesExpr(raw)

		encStd := stdStrict.EncodeToString(raw)
		encRawStd := rawStdStrict.EncodeToString(raw)
		encUrl := urlStrict.EncodeToString(raw)
		encRawUrl := rawUrlStrict.EncodeToString(raw)

		fmt.Fprintf(&sb, "    assert encodeStd(%s) == %s\n", bExpr, sheerStringLit(encStd))
		fmt.Fprintf(&sb, "    assert decodeStd(%s) == Ok(%s)\n", sheerStringLit(encStd), bExpr)

		fmt.Fprintf(&sb, "    assert encodeRawStd(%s) == %s\n", bExpr, sheerStringLit(encRawStd))
		fmt.Fprintf(&sb, "    assert decodeRawStd(%s) == Ok(%s)\n", sheerStringLit(encRawStd), bExpr)

		fmt.Fprintf(&sb, "    assert encodeUrl(%s) == %s\n", bExpr, sheerStringLit(encUrl))
		fmt.Fprintf(&sb, "    assert decodeUrl(%s) == Ok(%s)\n", sheerStringLit(encUrl), bExpr)

		fmt.Fprintf(&sb, "    assert encodeRawUrl(%s) == %s\n", bExpr, sheerStringLit(encRawUrl))
		fmt.Fprintf(&sb, "    assert decodeRawUrl(%s) == Ok(%s)\n", sheerStringLit(encRawUrl), bExpr)
	}

	sb.WriteString(`}

@test
fn testBase64StrictTrailingBitsCrossAlphabetAndPaddingRejections() {
`)

	// Strict canonical trailing pad-bit vectors (RFC 4648 §3.5): cross-checked against Go Strict()!
	strictPaddedCases := []string{
		// Valid canonical (trailing bits == 0)
		"AA==", "AQ==", "Ag==", "Aw==", "Zg==", "Zm8=", "AAA=", "AAE=", "AAI=",
		// Invalid non-zero trailing pad bits in 2-char final quantum (v1 & 15 != 0)
		"AB==", "AC==", "AD==", "AP==", "AR==", "A/==", "Zh==",
		// Invalid non-zero trailing pad bits in 3-char final quantum (v2 & 3 != 0)
		"AAB=", "AAC=", "AAD=", "ABF=", "ABG=", "ABH=", "Zm9=",
		// Invalid padding / length
		"A", "AA", "AAA", "AAAAA", "=", "==", "===", "====", "A===", "AA=A", "A=AA", "=AAA", "AA==AA==",
	}
	for _, s := range strictPaddedCases {
		dec, err := stdStrict.DecodeString(s)
		if err != nil {
			fmt.Fprintf(&sb, "    assert decodeStd(%s).isErr()\n", sheerStringLit(s))
		} else {
			fmt.Fprintf(&sb, "    assert decodeStd(%s) == Ok(%s)\n", sheerStringLit(s), sheerBytesExpr(dec))
		}
	}

	strictRawCases := []string{
		// Valid canonical raw
		"AA", "AQ", "Zg", "Zm8", "AAA", "AAE",
		// Invalid non-zero trailing pad bits in raw mode
		"AB", "AC", "AP", "Zh", "AAB", "AAC", "AAD", "Zm9",
		// Invalid raw lengths and forbidden '=' padding
		"A", "AAAAA", "AA==", "AAA=", "Zg==", "Zm8=", "A=", "====",
	}
	for _, s := range strictRawCases {
		dec, err := rawStdStrict.DecodeString(s)
		if err != nil {
			fmt.Fprintf(&sb, "    assert decodeRawStd(%s).isErr()\n", sheerStringLit(s))
		} else {
			fmt.Fprintf(&sb, "    assert decodeRawStd(%s) == Ok(%s)\n", sheerStringLit(s), sheerBytesExpr(dec))
		}
	}

	// Strict trailing-bit rejections for URL variants as well
	strictUrlCases := []string{
		"AA==", "AQ==", "AB==", "AP==", "A_==", "AAA=", "AAE=", "AAB=", "AAC=", "AAD=",
		"A", "==", "===", "====", "A===", "AA=A",
	}
	for _, s := range strictUrlCases {
		dec, err := urlStrict.DecodeString(s)
		if err != nil {
			fmt.Fprintf(&sb, "    assert decodeUrl(%s).isErr()\n", sheerStringLit(s))
		} else {
			fmt.Fprintf(&sb, "    assert decodeUrl(%s) == Ok(%s)\n", sheerStringLit(s), sheerBytesExpr(dec))
		}
	}

	strictRawUrlCases := []string{
		"AA", "AQ", "AB", "A_", "AAA", "AAE", "AAB", "AAC",
		"A", "AAAAA", "AA==", "AAA=",
	}
	for _, s := range strictRawUrlCases {
		dec, err := rawUrlStrict.DecodeString(s)
		if err != nil {
			fmt.Fprintf(&sb, "    assert decodeRawUrl(%s).isErr()\n", sheerStringLit(s))
		} else {
			fmt.Fprintf(&sb, "    assert decodeRawUrl(%s) == Ok(%s)\n", sheerStringLit(s), sheerBytesExpr(dec))
		}
	}

	// Cross-alphabet rejections: Std rejects '-','_' and URL rejects '+','/'
	stdOnlyValid := []string{"++//", "+w==", "/w==", "+/A="}
	for _, s := range stdOnlyValid {
		dec, err := stdStrict.DecodeString(s)
		if err != nil {
			t.Fatalf("expected stdStrict to accept %q: %v", s, err)
		}
		if _, urlErr := urlStrict.DecodeString(s); urlErr == nil {
			t.Fatalf("expected urlStrict to reject std-only %q", s)
		}
		fmt.Fprintf(&sb, "    assert decodeStd(%s) == Ok(%s)\n", sheerStringLit(s), sheerBytesExpr(dec))
		fmt.Fprintf(&sb, "    assert decodeUrl(%s).isErr()\n", sheerStringLit(s))
	}
	stdOnlyRaw := []string{"++//", "+w", "/w", "+/A"}
	for _, s := range stdOnlyRaw {
		dec, err := rawStdStrict.DecodeString(s)
		if err != nil {
			t.Fatalf("expected rawStdStrict to accept %q: %v", s, err)
		}
		if _, urlErr := rawUrlStrict.DecodeString(s); urlErr == nil {
			t.Fatalf("expected rawUrlStrict to reject std-only %q", s)
		}
		fmt.Fprintf(&sb, "    assert decodeRawStd(%s) == Ok(%s)\n", sheerStringLit(s), sheerBytesExpr(dec))
		fmt.Fprintf(&sb, "    assert decodeRawUrl(%s).isErr()\n", sheerStringLit(s))
	}

	urlOnlyValid := []string{"--__", "-w==", "_w==", "-_A="}
	for _, s := range urlOnlyValid {
		dec, err := urlStrict.DecodeString(s)
		if err != nil {
			t.Fatalf("expected urlStrict to accept %q: %v", s, err)
		}
		if _, stdErr := stdStrict.DecodeString(s); stdErr == nil {
			t.Fatalf("expected stdStrict to reject url-only %q", s)
		}
		fmt.Fprintf(&sb, "    assert decodeUrl(%s) == Ok(%s)\n", sheerStringLit(s), sheerBytesExpr(dec))
		fmt.Fprintf(&sb, "    assert decodeStd(%s).isErr()\n", sheerStringLit(s))
	}
	urlOnlyRaw := []string{"--__", "-w", "_w", "-_A"}
	for _, s := range urlOnlyRaw {
		dec, err := rawUrlStrict.DecodeString(s)
		if err != nil {
			t.Fatalf("expected rawUrlStrict to accept %q: %v", s, err)
		}
		if _, stdErr := rawStdStrict.DecodeString(s); stdErr == nil {
			t.Fatalf("expected rawStdStrict to reject url-only %q", s)
		}
		fmt.Fprintf(&sb, "    assert decodeRawUrl(%s) == Ok(%s)\n", sheerStringLit(s), sheerBytesExpr(dec))
		fmt.Fprintf(&sb, "    assert decodeRawStd(%s).isErr()\n", sheerStringLit(s))
	}

	// Strict RFC 4648 whitespace rejection (note: Go's encoding/base64 skips \r/\n,
	// whereas Sheer's strict RFC 4648 decoder rejects all whitespace in all 4 modes).
	sb.WriteString(`
    assert decodeStd(" Zg==").isErr()
    assert decodeStd("Zg== ").isErr()
    assert decodeStd("Zg==\n").isErr()
    assert decodeStd("Zg==\r\n").isErr()
    assert decodeStd("Zg\n==").isErr()
    assert decodeStd("Zg\t==").isErr()
    assert decodeStd("    ").isErr()
    assert decodeStd("\n\n\n\n").isErr()

    assert decodeRawStd(" Zg").isErr()
    assert decodeRawStd("Zg ").isErr()
    assert decodeRawStd("Zg\n").isErr()
    assert decodeRawStd("Zg\r\n").isErr()

    assert decodeUrl(" Zg==").isErr()
    assert decodeUrl("Zg==\n").isErr()
    assert decodeUrl("Zg==\r\n").isErr()

    assert decodeRawUrl(" Zg").isErr()
    assert decodeRawUrl("Zg\n").isErr()
    assert decodeRawUrl("Zg\r\n").isErr()
}
`)

	prog := checkSingleTestProg(t, sb.String(), "domain", true)
	assertDiffTestProgram(t, prog, nil)
}
