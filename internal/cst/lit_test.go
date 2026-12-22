package cst

import (
	"math/big"
	"testing"
)

func TestParseIntLitValue(t *testing.T) {
	validCases := []struct {
		name     string
		raw      string
		negative bool
		want     string
	}{
		{"zero", "0", false, "0"},
		{"neg_zero", "0", true, "0"},
		{"decimal_plain", "42", false, "42"},
		{"decimal_neg", "42", true, "-42"},
		{"decimal_underscores", "1_000_000", false, "1000000"},
		{"decimal_leading_zero_not_octal", "010", false, "10"},
		{"decimal_leading_zero_neg", "010", true, "-10"},
		{"hex_zero", "0x0", false, "0"},
		{"hex_lower_underscores", "0xdead_beef", false, "3735928559"},
		{"hex_upper_leading_zeros", "0x00_FF", false, "255"},
		{"hex_min_int32", "0x8000_0000", true, "-2147483648"},
		{"hex_u32_max", "0xFFFF_FFFF", false, "4294967295"},
		{"hex_min_int64", "0x8000_0000_0000_0000", true, "-9223372036854775808"},
		{"hex_exceeds_uint64", "0x1_0000_0000_0000_0000", false, "18446744073709551616"},
		{"bin_zero", "0b0", false, "0"},
		{"bin_underscores", "0b1010_0101", false, "165"},
		{"bin_leading_zeros", "0b0000_1111", false, "15"},
		{"bin_neg", "0b1000_0000", true, "-128"},
	}

	for _, tc := range validCases {
		t.Run(tc.name, func(t *testing.T) {
			got, ok := ParseIntLitValue(tc.raw, tc.negative)
			if !ok || got == nil {
				t.Fatalf("ParseIntLitValue(%q, %v) = (%v, %v), want (%s, true)", tc.raw, tc.negative, got, ok, tc.want)
			}
			wantBig, _ := new(big.Int).SetString(tc.want, 10)
			if got.Cmp(wantBig) != 0 {
				t.Errorf("ParseIntLitValue(%q, %v) = %s, want %s", tc.raw, tc.negative, got.String(), wantBig.String())
			}
		})
	}

	invalidCases := []struct {
		name string
		raw  string
	}{
		{"empty", ""},
		{"hex_empty_body", "0x"},
		{"bin_empty_body", "0b"},
		{"upper_hex_prefix", "0X1"},
		{"upper_bin_prefix", "0B1"},
		{"octal_lower", "0o17"},
		{"octal_upper", "0O17"},
		{"hex_leading_underscore", "0x_1"},
		{"hex_trailing_underscore", "0x1_"},
		{"hex_double_underscore", "0x1__2"},
		{"hex_invalid_digit", "0x1G"},
		{"hex_float_p", "0x1p3"},
		{"bin_leading_underscore", "0b_1"},
		{"bin_trailing_underscore", "0b1_"},
		{"bin_double_underscore", "0b1__0"},
		{"bin_invalid_digit", "0b102"},
		{"dec_leading_underscore", "_1"},
		{"dec_trailing_underscore", "1_"},
		{"dec_double_underscore", "1__2"},
		{"dec_trailing_alpha", "1abc"},
		{"embedded_minus", "-1"},
		{"embedded_plus", "+1"},
		{"hex_minus_body", "0x-1"},
		{"whitespace", " 10 "},
	}

	for _, tc := range invalidCases {
		t.Run("invalid_"+tc.name, func(t *testing.T) {
			if got, ok := ParseIntLitValue(tc.raw, false); ok || got != nil {
				t.Errorf("ParseIntLitValue(%q, false) = (%v, %v), want (nil, false)", tc.raw, got, ok)
			}
			if got, ok := ParseIntLitValue(tc.raw, true); ok || got != nil {
				t.Errorf("ParseIntLitValue(%q, true) = (%v, %v), want (nil, false)", tc.raw, got, ok)
			}
		})
	}
}

func TestDecodeStringEscape(t *testing.T) {
	validCases := []struct {
		name     string
		raw      string
		slashIdx int
		wantRune rune
		wantNext int
	}{
		{"newline", `\n`, 0, '\n', 2},
		{"cr", `\r`, 0, '\r', 2},
		{"tab", `\t`, 0, '\t', 2},
		{"backslash", `\\`, 0, '\\', 2},
		{"quote", `\"`, 0, '"', 2},
		{"dollar", `\$`, 0, '$', 2},
		{"nul", `\0`, 0, 0, 2},
		{"unicode_zero", `\u{0}`, 0, 0, 5},
		{"unicode_ascii_A", `\u{41}`, 0, 'A', 6},
		{"unicode_6_digits", `\u{000041}`, 0, 'A', 10},
		{"unicode_rocket", `\u{1F680}`, 0, 0x1F680, 9},
		{"unicode_lower_hex", `\u{1f680}`, 0, 0x1F680, 9},
		{"unicode_max", `\u{10FFFF}`, 0, 0x10FFFF, 10},
		{"unicode_before_surrogate", `\u{D7FF}`, 0, 0xD7FF, 8},
		{"unicode_after_surrogate", `\u{E000}`, 0, 0xE000, 8},
		{"nonzero_offset", `abc\u{41}xyz`, 3, 'A', 9},
	}

	for _, tc := range validCases {
		t.Run(tc.name, func(t *testing.T) {
			r, nextIdx, ok := DecodeStringEscape(tc.raw, tc.slashIdx)
			if !ok || r != tc.wantRune || nextIdx != tc.wantNext {
				t.Errorf("DecodeStringEscape(%q, %d) = (%U, %d, %v), want (%U, %d, true)",
					tc.raw, tc.slashIdx, r, nextIdx, ok, tc.wantRune, tc.wantNext)
			}
		})
	}

	invalidCases := []struct {
		name     string
		raw      string
		slashIdx int
	}{
		{"negative_idx", `\n`, -1},
		{"oob_idx", `\n`, 2},
		{"not_slash", `abc`, 0},
		{"trailing_slash", `\`, 0},
		{"unknown_escape", `\q`, 0},
		{"unicode_bare", `\u`, 0},
		{"unicode_no_brace", `\u41`, 0},
		{"unicode_empty", `\u{}`, 0},
		{"unicode_7_digits", `\u{0000041}`, 0},
		{"unicode_surrogate_low", `\u{D800}`, 0},
		{"unicode_surrogate_mid", `\u{DABC}`, 0},
		{"unicode_surrogate_high", `\u{DFFF}`, 0},
		{"unicode_above_max", `\u{110000}`, 0},
		{"unicode_bad_hex", `\u{1G}`, 0},
		{"unicode_underscore", `\u{1_2}`, 0},
		{"unicode_space", `\u{ 41}`, 0},
		{"unicode_plus", `\u{+41}`, 0},
		{"unicode_unclosed", `\u{41`, 0},
	}

	for _, tc := range invalidCases {
		t.Run("invalid_"+tc.name, func(t *testing.T) {
			r, nextIdx, ok := DecodeStringEscape(tc.raw, tc.slashIdx)
			if ok || r != 0 || nextIdx != tc.slashIdx {
				t.Errorf("DecodeStringEscape(%q, %d) = (%U, %d, %v), want (0, %d, false)",
					tc.raw, tc.slashIdx, r, nextIdx, ok, tc.slashIdx)
			}
		})
	}
}

func TestDecodeStringContent(t *testing.T) {
	validCases := []struct {
		name     string
		rawInner string
		want     string
	}{
		{"empty", "", ""},
		{"plain_ascii", "hello world", "hello world"},
		{"plain_utf8", "こんにちは世界", "こんにちは世界"},
		{"all_simple_escapes", `\n\r\t\\\"\$` + `\0`, "\n\r\t\\\"$\x00"},
		{"unicode_escapes", `\u{41}-\u{1F680}-\u{0}-\u{10FFFF}`, "A-\U0001F680-\x00-\U0010FFFF"},
		{"mixed_utf8_and_escapes", `日本語\t\u{41}\n`, "日本語\tA\n"},
	}

	for _, tc := range validCases {
		t.Run(tc.name, func(t *testing.T) {
			got, ok := DecodeStringContent(tc.rawInner)
			if !ok || got != tc.want {
				t.Errorf("DecodeStringContent(%q) = (%q, %v), want (%q, true)", tc.rawInner, got, ok, tc.want)
			}
		})
	}

	invalidCases := []string{
		`\q`,
		`\`,
		`ok\u{D800}bad`,
		`ok\u{110000}bad`,
		`ok\u{0000041}bad`,
		`ok\u{41`,
	}
	for _, rawInner := range invalidCases {
		t.Run("invalid_"+rawInner, func(t *testing.T) {
			if got, ok := DecodeStringContent(rawInner); ok || got != "" {
				t.Errorf("DecodeStringContent(%q) = (%q, %v), want (\"\", false)", rawInner, got, ok)
			}
		})
	}
}
