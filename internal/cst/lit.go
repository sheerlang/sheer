package cst

import (
	"math/big"
	"strings"
	"unicode/utf8"
)

// ParseIntLitValue parses a Sheer integer literal raw token string (decimal,
// `0x` hexadecimal, or `0b` binary, with optional single `_` separators) into
// its exact mathematical *big.Int value, applying negation when negative is true.
//
// Radix is selected strictly by explicit prefix (`0x` -> 16, `0b` -> 2,
// otherwise 10; leading-zero decimal strings such as "010" are parsed in base
// 10, never octal). Malformed inputs return (nil, false).
func ParseIntLitValue(raw string, negative bool) (*big.Int, bool) {
	if raw == "" {
		return nil, false
	}

	var (
		base int
		body string
	)
	switch {
	case strings.HasPrefix(raw, "0x"):
		base = 16
		body = raw[2:]
		if !isValidDigitsWithUnderscores(body, isHexDigit) {
			return nil, false
		}
	case strings.HasPrefix(raw, "0b"):
		base = 2
		body = raw[2:]
		if !isValidDigitsWithUnderscores(body, isBinDigit) {
			return nil, false
		}
	default:
		base = 10
		body = raw
		if !isValidDigitsWithUnderscores(body, isDigit) {
			return nil, false
		}
	}

	digits := body
	if strings.IndexByte(body, '_') >= 0 {
		digits = strings.ReplaceAll(body, "_", "")
	}

	v, ok := new(big.Int).SetString(digits, base)
	if !ok {
		return nil, false
	}
	if negative {
		v.Neg(v)
	}
	return v, true
}

// DecodeStringEscape decodes a single Sheer string escape sequence beginning
// with '\' at raw[slashIdx]. It supports \n, \r, \t, \\, \", \$, \0, and
// \u{1..6 hex} (rejecting UTF-16 surrogates 0xD800..0xDFFF and values > 0x10FFFF).
//
// On success it returns the decoded Unicode scalar value, the byte index
// immediately following the escape sequence, and ok == true.
// On failure it returns (0, slashIdx, false).
func DecodeStringEscape(raw string, slashIdx int) (r rune, nextIdx int, ok bool) {
	if slashIdx < 0 || slashIdx >= len(raw) || raw[slashIdx] != '\\' {
		return 0, slashIdx, false
	}
	if slashIdx+1 >= len(raw) {
		return 0, slashIdx, false
	}

	switch raw[slashIdx+1] {
	case 'n':
		return '\n', slashIdx + 2, true
	case 'r':
		return '\r', slashIdx + 2, true
	case 't':
		return '\t', slashIdx + 2, true
	case '\\':
		return '\\', slashIdx + 2, true
	case '"':
		return '"', slashIdx + 2, true
	case '$':
		return '$', slashIdx + 2, true
	case '0':
		return 0, slashIdx + 2, true
	case 'u':
		if slashIdx+2 >= len(raw) || raw[slashIdx+2] != '{' {
			return 0, slashIdx, false
		}
		start := slashIdx + 3
		end := start
		for end < len(raw) && raw[end] != '}' && end-start < 6 {
			end++
		}
		if end >= len(raw) || raw[end] != '}' {
			return 0, slashIdx, false
		}
		cp, valid := parseUnicodeEscapeBody(raw[start:end])
		if !valid {
			return 0, slashIdx, false
		}
		return rune(cp), end + 1, true
	default:
		return 0, slashIdx, false
	}
}

// DecodeStringContent decodes an unquoted normal-string segment (without `${...}`
// interpolation) by expanding all valid Sheer escape sequences via
// DecodeStringEscape and utf8.AppendRune. Returns ("", false) if any escape
// sequence is malformed.
func DecodeStringContent(rawInner string) (string, bool) {
	if strings.IndexByte(rawInner, '\\') < 0 {
		return rawInner, true
	}
	buf := make([]byte, 0, len(rawInner))
	for i := 0; i < len(rawInner); {
		if rawInner[i] == '\\' {
			r, nextIdx, ok := DecodeStringEscape(rawInner, i)
			if !ok {
				return "", false
			}
			buf = utf8.AppendRune(buf, r)
			i = nextIdx
			continue
		}
		buf = append(buf, rawInner[i])
		i++
	}
	return string(buf), true
}

func isValidDigitsWithUnderscores(body string, isValidDigit func(byte) bool) bool {
	if len(body) == 0 {
		return false
	}
	prevUnderscore := true // rejects leading '_'
	for i := 0; i < len(body); i++ {
		b := body[i]
		if b == '_' {
			if prevUnderscore {
				return false
			}
			prevUnderscore = true
			continue
		}
		if !isValidDigit(b) {
			return false
		}
		prevUnderscore = false
	}
	return !prevUnderscore // rejects trailing '_'
}

func hexDigitValue(b byte) (uint32, bool) {
	switch {
	case b >= '0' && b <= '9':
		return uint32(b - '0'), true
	case b >= 'a' && b <= 'f':
		return uint32(b-'a') + 10, true
	case b >= 'A' && b <= 'F':
		return uint32(b-'A') + 10, true
	default:
		return 0, false
	}
}

func parseUnicodeEscapeBody(body string) (uint32, bool) {
	if len(body) < 1 || len(body) > 6 {
		return 0, false
	}
	var cp uint32
	for i := 0; i < len(body); i++ {
		d, ok := hexDigitValue(body[i])
		if !ok {
			return 0, false
		}
		cp = (cp << 4) | d
	}
	if cp >= 0xD800 && cp <= 0xDFFF {
		return 0, false
	}
	if cp > 0x10FFFF {
		return 0, false
	}
	return cp, true
}
