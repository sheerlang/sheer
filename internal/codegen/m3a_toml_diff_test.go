package codegen_test

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// Cross-backend (interp + codegen) differential test suite for std.encoding.toml.
// Covers Sheer's strict TOML v1.0 subset, real-world repo manifests (sheer.toml and
// verify_manifest.toml), Opus L7 structural table-path disambiguation, canonical
// stringify round-trips, strict rejection vectors, depth limits, and all typed accessors.

func TestM3A_Toml_RepoManifestsAndPathDisambiguationDiff(t *testing.T) {
	sheerTomlBytes, err := os.ReadFile(filepath.Join("..", "..", "sheer.toml"))
	if err != nil {
		t.Fatalf("failed to read sheer.toml: %v", err)
	}
	verifyManifestBytes, err := os.ReadFile(filepath.Join("..", "stdembed", "std", "verify_manifest.toml"))
	if err != nil {
		t.Fatalf("failed to read verify_manifest.toml: %v", err)
	}

	// Normalize CRLF -> LF for raw repo files if checked out with CRLF on Windows,
	// while separately testing CRLF explicitly in TestM3A_Toml_ValuesAndRoundTripDiff.
	sheerTomlSrc := string(sheerTomlBytes)
	verifyManifestSrc := string(verifyManifestBytes)

	var sb strings.Builder
	sb.WriteString(`module app.m3a_toml_manifests_disambiguation_test

import std.encoding.toml.{
    MAX_DEPTH, TomlValue, TomlDoc,
    parse, stringify,
    get, getField, asBool, asInt, asFloat, asString, asArray, asTable
}

@test
fn testParseRealSheerTomlAndVerifyManifest() {
    assert MAX_DEPTH == 64

`)
	fmt.Fprintf(&sb, "    let sheerTomlSrc = %s\n", sheerStringLit(sheerTomlSrc))
	fmt.Fprintf(&sb, "    let manifestSrc = %s\n", sheerStringLit(verifyManifestSrc))
	sb.WriteString(`
    match parse(sheerTomlSrc) {
        Ok(doc) => {
            assert get(doc: doc, path: ["package", "name"]) == Some(TomlValue.String("sheer-examples"))
            assert get(doc: doc, path: ["package", "version"]) == Some(TomlValue.String("0.0.3"))
            assert get(doc: doc, path: ["package", "edition"]) == Some(TomlValue.String("2026"))
            assert get(doc: doc, path: ["dependencies", "ext", "path"]) == Some(TomlValue.String("packages/ext"))
            assert get(doc: doc, path: ["layers", "workflow", "allow_actors"]) == Some(TomlValue.Bool(true))
            assert get(doc: doc, path: ["layers", "service", "allow_main"]) == Some(TomlValue.Bool(true))
            assert get(doc: doc, path: ["layers", "service", "public_boundary"]) == Some(TomlValue.Bool(true))
            match get(doc: doc, path: ["layers", "domain", "allow_std"]) {
                Some(v) => {
                    match asArray(v) {
                        Some(xs) => {
                            assert xs.len() == 4
                            assert xs[0] == TomlValue.String("std.math")
                        },
                        None => { assert false },
                    }
                },
                None => { assert false },
            }
            match stringify(doc) {
                Ok(ser1) => {
                    match parse(ser1) {
                        Ok(doc2) => {
                            assert get(doc: doc2, path: ["package", "name"]) == Some(TomlValue.String("sheer-examples"))
                            assert get(doc: doc2, path: ["dependencies", "ext", "path"]) == Some(TomlValue.String("packages/ext"))
                            assert get(doc: doc2, path: ["layers", "service", "public_boundary"]) == Some(TomlValue.Bool(true))
                            assert stringify(doc2) == Ok(ser1)
                            assert parse(ser1) == Ok(doc2)
                        },
                        Err(_) => { assert false },
                    }
                },
                Err(_) => { assert false },
            }
        },
        Err(_) => { assert false },
    }

    match parse(manifestSrc) {
        Ok(mdoc) => {
            assert get(doc: mdoc, path: ["schema"]) == Some(TomlValue.String("sheer.std-verify-manifest/v1"))
            assert get(doc: mdoc, path: ["spec_version"]) == Some(TomlValue.String("0.0.3"))
            assert get(doc: mdoc, path: ["modules", "std.encoding.json", "verify_level"]) == Some(TomlValue.String("l2_algo_checked"))
            assert get(doc: mdoc, path: ["modules", "std.encoding.toml", "file"]) == Some(TomlValue.String("std/encoding/toml.sheer"))
            assert get(doc: mdoc, path: ["modules", "std.encoding.toml", "verify_level"]) == Some(TomlValue.String("l2_algo_checked"))
            assert get(doc: mdoc, path: ["modules", "std.math", "verify_level"]) == Some(TomlValue.String("l2_proved"))
            assert get(doc: mdoc, path: ["modules", "std", "encoding", "toml", "file"]) == None
            match stringify(mdoc) {
                Ok(mser1) => {
                    match parse(mser1) {
                        Ok(mdoc2) => {
                            assert get(doc: mdoc2, path: ["modules", "std.encoding.toml", "verify_level"]) == Some(TomlValue.String("l2_algo_checked"))
                            assert get(doc: mdoc2, path: ["modules", "std", "encoding", "toml", "verify_level"]) == None
                            assert stringify(mdoc2) == Ok(mser1)
                            assert parse(mser1) == Ok(mdoc2)
                        },
                        Err(_) => { assert false },
                    }
                },
                Err(_) => { assert false },
            }
        },
        Err(_) => { assert false },
    }
}

@test
fn testOpusL7StructuralTablePathDisambiguation() {
    let collisionDoc = "[\"a.b\"]\nx = 1\n\n[a.b]\nx = 2\n\n[\"a.b\".c]\ny = 3\n\n[a.\"b.c\"]\ny = 4\n"
    match parse(collisionDoc) {
        Ok(doc) => {
            assert get(doc: doc, path: ["a.b", "x"]) == Some(TomlValue.Int(1))
            assert get(doc: doc, path: ["a", "b", "x"]) == Some(TomlValue.Int(2))
            assert get(doc: doc, path: ["a.b", "c", "y"]) == Some(TomlValue.Int(3))
            assert get(doc: doc, path: ["a", "b.c", "y"]) == Some(TomlValue.Int(4))
            assert get(doc: doc, path: ["a.b.c", "y"]) == None

            match stringify(doc) {
                Ok(canonText) => {
                    match parse(canonText) {
                        Ok(doc2) => {
                            assert get(doc: doc2, path: ["a.b", "x"]) == Some(TomlValue.Int(1))
                            assert get(doc: doc2, path: ["a", "b", "x"]) == Some(TomlValue.Int(2))
                            assert get(doc: doc2, path: ["a.b", "c", "y"]) == Some(TomlValue.Int(3))
                            assert get(doc: doc2, path: ["a", "b.c", "y"]) == Some(TomlValue.Int(4))
                            assert stringify(doc2) == Ok(canonText)
                            assert parse(canonText) == Ok(doc2)
                        },
                        Err(_) => { assert false },
                    }
                },
                Err(_) => { assert false },
            }
        },
        Err(_) => { assert false },
    }
}
`)

	prog := checkSingleTestProg(t, sb.String(), "domain", true)
	assertDiffTestProgram(t, prog, nil)
}

func TestM3A_Toml_ValuesEscapesTablesAndRoundTripDiff(t *testing.T) {
	// Comprehensive TOML v1.0 subset valid document exercising every supported construct.
	tomlDoc := "# Leading comment\r\n" +
		"\r\n" +
		"bool_true = true # inline comment\r\n" +
		"bool_false = false\r\n" +
		"int_zero = 0\r\n" +
		"int_plus_zero = +0\r\n" +
		"int_neg_zero = -0\r\n" +
		"int_pos = +1_000_000\r\n" +
		"int_max = 9_223_372_036_854_775_807\r\n" +
		"int_min = -9_223_372_036_854_775_808\r\n" +
		"int_hex = 0xdead_beef\r\n" +
		"int_hex_max = 0x7fff_ffff_ffff_ffff\r\n" +
		"int_oct = 0o0_7_5_5\r\n" +
		"int_bin = 0b1101_0110\r\n" +
		"flt_zero = 0.0\r\n" +
		"flt_neg_zero = -0.0\r\n" +
		"flt_pi = 3.141_592\r\n" +
		"flt_exp_int = 1e06\r\n" +
		"flt_exp_neg = -2E-2\r\n" +
		"flt_subnormal = 5e-324\r\n" +
		"flt_max = 1.7976931348623157e308\r\n" +
		"flt_under = 1_000.5_0e+1_0\r\n" +
		"str_basic = \"esc:\\b\\t\\n\\f\\r\\\"\\\\ \\u0041 \\U0001F600 \\u0000 \\u007f \\uD7FF \\uE000 \\U0010FFFF\"\r\n" +
		"str_basic_tab = \"a\tb\"\r\n" +
		"str_basic_utf8 = \"日本語テスト\"\r\n" +
		"str_empty = \"\"\r\n" +
		"str_lit = 'C:\\Users\\sheer\\t\"quote\"'\r\n" +
		"str_lit_tab = 'x\ty'\r\n" +
		"str_lit_empty = ''\r\n" +
		"\"\" = \"empty-key\"\r\n" +
		"a.b.c = 42\r\n" +
		"a.b.d = 43\r\n" +
		"arr_multi = [\r\n" +
		"  # array comment\r\n" +
		"  1,\r\n" +
		"  \"two\",\r\n" +
		"  true,\r\n" +
		"  [3, 4,],\r\n" +
		"  { k = \"v\", nested.x = 9 },\r\n" +
		"]\r\n" +
		"arr_empty = []\r\n" +
		"inl_empty = {}\r\n" +
		"inl_full = { bare = 1, \"quoted.key\" = 'lit', sub.x = 10, sub.y = 20 }\r\n" +
		"\r\n" +
		"[super.sub]\r\n" +
		"x = 1\r\n" +
		"\r\n" +
		"[super]\r\n" +
		"y = 2\r\n" +
		"\r\n" +
		"[empty_tbl]\r\n" +
		"\r\n" +
		"[a.b.sub_after_dotted]\r\n" +
		"ok = true\r\n"

	var sb strings.Builder
	sb.WriteString(`module app.m3a_toml_values_roundtrip_test

import std.encoding.toml.{
    TomlValue, TomlDoc,
    parse, stringify,
    get, getField, asBool, asInt, asFloat, asString, asArray, asTable
}

@test
fn testEmptyAndCommentOnlyDocs() {
    match parse("") {
        Ok(d) => {
            assert d.root.isEmpty()
            assert stringify(d) == Ok("")
        },
        Err(_) => { assert false },
    }
    match parse("  # just a comment\n\r\n\t# trailing comment no newline") {
        Ok(d) => {
            assert d.root.isEmpty()
            assert stringify(d) == Ok("")
        },
        Err(_) => { assert false },
    }
}

@test
fn testAllTomlV10SubsetValueTypesAndRoundTrip() {
`)
	fmt.Fprintf(&sb, "    let src = %s\n", sheerStringLit(tomlDoc))
	sb.WriteString(`
    match parse(src) {
        Ok(doc) => {
            assert get(doc: doc, path: ["bool_true"]) == Some(TomlValue.Bool(true))
            assert get(doc: doc, path: ["bool_false"]) == Some(TomlValue.Bool(false))
            assert get(doc: doc, path: ["int_zero"]) == Some(TomlValue.Int(0))
            assert get(doc: doc, path: ["int_plus_zero"]) == Some(TomlValue.Int(0))
            assert get(doc: doc, path: ["int_neg_zero"]) == Some(TomlValue.Int(0))
            assert get(doc: doc, path: ["int_pos"]) == Some(TomlValue.Int(1000000))
            assert get(doc: doc, path: ["int_max"]) == Some(TomlValue.Int(9223372036854775807))
            assert get(doc: doc, path: ["int_min"]) == Some(TomlValue.Int(-9223372036854775808))
            assert get(doc: doc, path: ["int_hex"]) == Some(TomlValue.Int(3735928559))
            assert get(doc: doc, path: ["int_hex_max"]) == Some(TomlValue.Int(9223372036854775807))
            assert get(doc: doc, path: ["int_oct"]) == Some(TomlValue.Int(493))
            assert get(doc: doc, path: ["int_bin"]) == Some(TomlValue.Int(214))

            match get(doc: doc, path: ["flt_neg_zero"]) {
                Some(v) => {
                    match asFloat(v) {
                        Some(f) => {
                            assert f.toBits() == -9223372036854775808
                        },
                        None => { assert false },
                    }
                },
                None => { assert false },
            }
            assert get(doc: doc, path: ["flt_zero"]) == Some(TomlValue.Float(0.0))
            assert get(doc: doc, path: ["flt_pi"]) == Some(TomlValue.Float(3.141592))
            assert get(doc: doc, path: ["flt_exp_int"]) == Some(TomlValue.Float(1000000.0))
            assert get(doc: doc, path: ["flt_exp_neg"]) == Some(TomlValue.Float(-0.02))
            assert get(doc: doc, path: ["flt_subnormal"]) == Some(TomlValue.Float(5e-324))
            assert get(doc: doc, path: ["flt_max"]) == Some(TomlValue.Float(1.7976931348623157e308))
            assert get(doc: doc, path: ["flt_under"]) == Some(TomlValue.Float(1000.5e10))

            assert get(doc: doc, path: ["str_basic"]) == Some(TomlValue.String("esc:\u{8}\t\n\u{c}\r\"\\ A 😀 \u{0} \u{7f} \u{d7ff} \u{e000} \u{10ffff}"))
            assert get(doc: doc, path: ["str_basic_tab"]) == Some(TomlValue.String("a\tb"))
            assert get(doc: doc, path: ["str_basic_utf8"]) == Some(TomlValue.String("日本語テスト"))
            assert get(doc: doc, path: ["str_empty"]) == Some(TomlValue.String(""))
            assert get(doc: doc, path: ["str_lit"]) == Some(TomlValue.String("C:\\Users\\sheer\\t\"quote\""))
            assert get(doc: doc, path: ["str_lit_tab"]) == Some(TomlValue.String("x\ty"))
            assert get(doc: doc, path: ["str_lit_empty"]) == Some(TomlValue.String(""))
            assert get(doc: doc, path: [""]) == Some(TomlValue.String("empty-key"))

            assert get(doc: doc, path: ["a", "b", "c"]) == Some(TomlValue.Int(42))
            assert get(doc: doc, path: ["a", "b", "d"]) == Some(TomlValue.Int(43))
            assert get(doc: doc, path: ["a", "b", "sub_after_dotted", "ok"]) == Some(TomlValue.Bool(true))
            assert get(doc: doc, path: ["super", "sub", "x"]) == Some(TomlValue.Int(1))
            assert get(doc: doc, path: ["super", "y"]) == Some(TomlValue.Int(2))
            assert get(doc: doc, path: ["empty_tbl"]) == Some(TomlValue.Table(Map.new()))

            assert get(doc: doc, path: ["inl_empty"]) == Some(TomlValue.Table(Map.new()))
            assert get(doc: doc, path: ["inl_full", "bare"]) == Some(TomlValue.Int(1))
            assert get(doc: doc, path: ["inl_full", "quoted.key"]) == Some(TomlValue.String("lit"))
            assert get(doc: doc, path: ["inl_full", "sub", "x"]) == Some(TomlValue.Int(10))
            assert get(doc: doc, path: ["inl_full", "sub", "y"]) == Some(TomlValue.Int(20))

            match get(doc: doc, path: ["arr_multi"]) {
                Some(v) => {
                    match asArray(v) {
                        Some(xs) => {
                            assert xs.len() == 5
                            assert xs[0] == TomlValue.Int(1)
                            assert xs[1] == TomlValue.String("two")
                            assert xs[2] == TomlValue.Bool(true)
                            assert xs[3] == TomlValue.Array([TomlValue.Int(3), TomlValue.Int(4)])
                            assert getField(val: xs[4], key: "k") == Some(TomlValue.String("v"))
                            match getField(val: xs[4], key: "nested") {
                                Some(nv) => {
                                    assert getField(val: nv, key: "x") == Some(TomlValue.Int(9))
                                },
                                None => { assert false },
                            }
                        },
                        None => { assert false },
                    }
                },
                None => { assert false },
            }

            match stringify(doc) {
                Ok(ser) => {
                    match parse(ser) {
                        Ok(doc2) => {
                            assert stringify(doc2) == Ok(ser)
                            assert parse(ser) == Ok(doc2)
                            assert get(doc: doc2, path: ["str_basic"]) == Some(TomlValue.String("esc:\u{8}\t\n\u{c}\r\"\\ A 😀 \u{0} \u{7f} \u{d7ff} \u{e000} \u{10ffff}"))
                            assert get(doc: doc2, path: ["int_min"]) == Some(TomlValue.Int(-9223372036854775808))
                            assert get(doc: doc2, path: ["super", "sub", "x"]) == Some(TomlValue.Int(1))
                            assert get(doc: doc2, path: ["super", "y"]) == Some(TomlValue.Int(2))
                            assert get(doc: doc2, path: ["empty_tbl"]) == Some(TomlValue.Table(Map.new()))
                            match get(doc: doc2, path: ["flt_neg_zero"]) {
                                Some(v2) => {
                                    match asFloat(v2) {
                                        Some(f2) => {
                                            assert f2.toBits() == -9223372036854775808
                                        },
                                        None => { assert false },
                                    }
                                },
                                None => { assert false },
                            }
                        },
                        Err(_) => { assert false },
                    }
                },
                Err(_) => { assert false },
            }
        },
        Err(_) => { assert false },
    }
}
`)

	prog := checkSingleTestProg(t, sb.String(), "domain", true)
	assertDiffTestProgram(t, prog, nil)
}

func TestM3A_Toml_StrictRejectionAndDepthBoundaryDiff(t *testing.T) {
	// Strict TOML v1.0 rejection vectors + excluded subset features.
	invalidVectors := []struct {
		name  string
		input string
	}{
		// Duplicate keys
		{"dup_key_bare", "a = 1\na = 2\n"},
		{"dup_key_escaped", "\"\\u0061\" = 1\na = 2\n"},
		{"dup_key_quoted_vs_bare", "'a' = 1\na = 2\n"},
		{"dup_key_dotted", "a.b = 1\na.b = 2\n"},
		{"dup_key_in_table", "[t]\nk = 1\nk = 2\n"},
		{"dup_key_in_inline", "t = { a = 1, a = 2 }\n"},
		{"dup_dotted_in_inline", "t = { a.b = 1, a.b = 2 }\n"},
		// Duplicate / conflicting table headers
		{"dup_table_header", "[a]\nx = 1\n[a]\ny = 2\n"},
		{"dup_table_quoted", "[a]\nx = 1\n[\"a\"]\ny = 2\n"},
		{"dup_super_table_reopen", "[a.b]\nx = 1\n[a]\ny = 2\n[a]\nz = 3\n"},
		{"redefine_dotted_table", "a.b = 1\n[a]\nc = 2\n"},
		{"redefine_nested_dotted_table", "a.b.c = 1\n[a.b]\nd = 2\n"},
		{"extend_explicit_table_via_dotted", "[a.b]\nx = 1\n[a]\nb.y = 2\n"},
		// Inline table immutability / freezing
		{"reopen_inline_as_header", "a = { b = 1 }\n[a]\nc = 2\n"},
		{"extend_inline_via_dotted", "a = { b = 1 }\na.c = 2\n"},
		{"subtable_under_inline", "a = { b = 1 }\n[a.c]\nd = 2\n"},
		{"extend_nested_inline", "a = { b = { c = 1 }, b.d = 2 }\n"},
		// Type collisions (scalar/array vs table)
		{"overwrite_scalar_with_table", "a = 1\n[a]\nb = 2\n"},
		{"overwrite_scalar_with_subtable", "a = 1\n[a.b]\nc = 2\n"},
		{"overwrite_scalar_with_dotted", "a = 1\na.b = 2\n"},
		{"overwrite_table_with_scalar", "[a]\nb = 1\n[x]\n[a]\n"},
		{"overwrite_subtable_with_scalar", "[a.b]\nx = 1\n[a]\nb = 2\n"},
		{"overwrite_array_with_table", "a = [1, 2]\n[a]\nb = 3\n"},
		// Input hygiene: BOM, bare CR, control characters
		{"utf8_bom", "\xef\xbb\xbfa = 1\n"},
		{"bare_cr_eol", "a = 1\rb = 2\n"},
		{"bare_cr_end", "a = 1\r"},
		{"bare_cr_in_comment", "# hi\rthere\na = 1\n"},
		{"ctrl_nul_ws", "\x00a = 1\n"},
		{"ctrl_bel_comment", "# bad\x07comment\n"},
		{"ctrl_vt_ws", "\va = 1\n"},
		{"ctrl_ff_ws", "\fa = 1\n"},
		{"ctrl_del_comment", "# del\x7f\n"},
		{"ctrl_nul_basic_str", "a = \"hi\x00\"\n"},
		{"ctrl_bel_basic_str", "a = \"hi\x07\"\n"},
		{"ctrl_del_basic_str", "a = \"hi\x7f\"\n"},
		{"ctrl_nul_lit_str", "a = 'hi\x00'\n"},
		{"ctrl_bel_lit_str", "a = 'hi\x07'\n"},
		{"ctrl_del_lit_str", "a = 'hi\x7f'\n"},
		// String escapes, surrogates, newlines
		{"newline_in_basic_str", "a = \"line1\nline2\"\n"},
		{"newline_in_lit_str", "a = 'line1\nline2'\n"},
		{"unterminated_basic_str", "a = \"abc\n"},
		{"unterminated_lit_str", "a = 'abc\n"},
		{"bad_escape_slash", "a = \"\\/\"\n"},
		{"bad_escape_a", "a = \"\\a\"\n"},
		{"bad_escape_x", "a = \"\\x41\"\n"},
		{"truncated_u4", "a = \"\\u123\"\n"},
		{"truncated_U8", "a = \"\\U1234567\"\n"},
		{"bad_hex_u4", "a = \"\\u123G\"\n"},
		{"surrogate_high_u4", "a = \"\\uD800\"\n"},
		{"surrogate_low_u4", "a = \"\\uDFFF\"\n"},
		{"surrogate_high_U8", "a = \"\\U0000D800\"\n"},
		{"surrogate_low_U8", "a = \"\\U0000DFFF\"\n"},
		{"out_of_range_U8", "a = \"\\U00110000\"\n"},
		{"max_u32_U8", "a = \"\\UFFFFFFFF\"\n"},
		// Integers
		{"int_leading_zero_01", "a = 01\n"},
		{"int_leading_zero_00", "a = 00\n"},
		{"int_leading_zero_plus", "a = +01\n"},
		{"int_leading_zero_minus", "a = -01\n"},
		{"int_zero_underscore", "a = 0_0\n"},
		{"int_leading_underscore", "a = _1\n"},
		{"int_trailing_underscore", "a = 1_\n"},
		{"int_double_underscore", "a = 1__2\n"},
		{"int_plus_hex", "a = +0x10\n"},
		{"int_minus_hex", "a = -0x10\n"},
		{"int_plus_oct", "a = +0o7\n"},
		{"int_minus_bin", "a = -0b1\n"},
		{"int_upper_hex_prefix", "a = 0X10\n"},
		{"int_upper_oct_prefix", "a = 0O7\n"},
		{"int_upper_bin_prefix", "a = 0B1\n"},
		{"int_hex_leading_under", "a = 0x_1\n"},
		{"int_hex_trailing_under", "a = 0x1_\n"},
		{"int_hex_double_under", "a = 0x1__2\n"},
		{"int_hex_bad_digit", "a = 0x1g\n"},
		{"int_oct_bad_digit", "a = 0o8\n"},
		{"int_bin_bad_digit", "a = 0b2\n"},
		{"int_overflow_pos", "a = 9223372036854775808\n"},
		{"int_overflow_neg", "a = -9223372036854775809\n"},
		{"int_overflow_hex", "a = 0x8000_0000_0000_0000\n"},
		// Floats (strict finite TOML v1.0 subset)
		{"flt_nan", "a = nan\n"},
		{"flt_plus_nan", "a = +nan\n"},
		{"flt_minus_nan", "a = -nan\n"},
		{"flt_inf", "a = inf\n"},
		{"flt_plus_inf", "a = +inf\n"},
		{"flt_minus_inf", "a = -inf\n"},
		{"flt_leading_zero", "a = 01.5\n"},
		{"flt_neg_leading_zero", "a = -01.5\n"},
		{"flt_trailing_dot", "a = 1.\n"},
		{"flt_leading_dot", "a = .5\n"},
		{"flt_neg_leading_dot", "a = -.5\n"},
		{"flt_under_before_dot", "a = 1_.5\n"},
		{"flt_under_after_dot", "a = 1._5\n"},
		{"flt_under_trailing_frac", "a = 1.5_\n"},
		{"flt_under_double_frac", "a = 1.5__6\n"},
		{"flt_empty_exp", "a = 1e\n"},
		{"flt_empty_exp_sign", "a = 1e+\n"},
		{"flt_under_before_exp", "a = 1_e2\n"},
		{"flt_under_after_exp", "a = 1e_2\n"},
		{"flt_under_trailing_exp", "a = 1e2_\n"},
		{"flt_overflow_1e309", "a = 1e309\n"},
		{"flt_overflow_max_plus", "a = 1.7976931348623159e308\n"},
		// Inline tables & arrays & syntax
		{"inline_newline_open", "a = {\n b = 1 }\n"},
		{"inline_newline_mid", "a = { b = 1,\n c = 2 }\n"},
		{"inline_newline_close", "a = { b = 1\n }\n"},
		{"inline_trailing_comma", "a = { b = 1, }\n"},
		{"inline_missing_eq", "a = { b 1 }\n"},
		{"inline_unterminated", "a = { b = 1\n"},
		{"arr_leading_comma", "a = [, 1]\n"},
		{"arr_double_comma", "a = [1,, 2]\n"},
		{"arr_missing_comma", "a = [1 2]\n"},
		{"arr_unterminated", "a = [1, 2\n"},
		{"empty_header", "[]\n"},
		{"header_trailing_dot", "[a.]\n"},
		{"header_leading_dot", "[.a]\n"},
		{"header_double_dot", "[a..b]\n"},
		{"two_kv_same_line", "a = 1 b = 2\n"},
		{"header_and_kv_same_line", "[a] b = 1\n"},
		{"missing_eq", "a 1\n"},
		{"missing_val", "a =\n"},
		{"bool_cap", "a = True\n"},
		// Intentionally excluded TOML features (cleanly rejected with Err)
		{"excluded_array_of_tables", "[[items]]\nname = \"a\"\n"},
		{"excluded_multiline_basic", "a = \"\"\"hello\nworld\"\"\"\n"},
		{"excluded_multiline_lit", "a = '''hello\nworld'''\n"},
		{"excluded_datetime_rfc3339", "a = 1979-05-27T07:32:00Z\n"},
		{"excluded_local_date", "a = 1979-05-27\n"},
		{"excluded_local_time", "a = 07:32:00\n"},
	}

	// Depth boundary cases (MAX_DEPTH = 64): 64 accepted, 65 rejected.
	arr64 := "a = " + strings.Repeat("[", 64) + "0" + strings.Repeat("]", 64) + "\n"
	arr65 := "a = " + strings.Repeat("[", 65) + "0" + strings.Repeat("]", 65) + "\n"
	inl64 := "a = " + strings.Repeat("{ b = ", 64) + "0" + strings.Repeat(" }", 64) + "\n"
	inl65 := "a = " + strings.Repeat("{ b = ", 65) + "0" + strings.Repeat(" }", 65) + "\n"

	seg64 := make([]string, 64)
	for i := range seg64 {
		seg64[i] = "k"
	}
	seg65 := make([]string, 65)
	for i := range seg65 {
		seg65[i] = "k"
	}
	hdr64 := "[" + strings.Join(seg64, ".") + "]\nv = 1\n"
	hdr65 := "[" + strings.Join(seg65, ".") + "]\nv = 1\n"
	dot64 := strings.Join(seg64, ".") + ".v = 1\n"
	dot65 := strings.Join(seg65, ".") + ".v = 1\n"

	var sb strings.Builder
	sb.WriteString(`module app.m3a_toml_rejection_depth_test

import std.encoding.toml.{
    MAX_DEPTH, TomlValue, TomlDoc,
    parse, stringify
}

@test
fn testStrictTomlV10RejectionsAndDepthBounds() {
    assert MAX_DEPTH == 64
`)
	for _, tc := range invalidVectors {
		fmt.Fprintf(&sb, "    assert parse(%s).isErr()\n", sheerStringLit(tc.input))
	}

	fmt.Fprintf(&sb, "    let arr64 = %s\n", sheerStringLit(arr64))
	fmt.Fprintf(&sb, "    let arr65 = %s\n", sheerStringLit(arr65))
	fmt.Fprintf(&sb, "    let inl64 = %s\n", sheerStringLit(inl64))
	fmt.Fprintf(&sb, "    let inl65 = %s\n", sheerStringLit(inl65))
	fmt.Fprintf(&sb, "    let hdr64 = %s\n", sheerStringLit(hdr64))
	fmt.Fprintf(&sb, "    let hdr65 = %s\n", sheerStringLit(hdr65))
	fmt.Fprintf(&sb, "    let dot64 = %s\n", sheerStringLit(dot64))
	fmt.Fprintf(&sb, "    let dot65 = %s\n", sheerStringLit(dot65))
	sb.WriteString(`
    match parse(arr64) {
        Ok(dArr64) => {
            assert stringify(dArr64).isOk()
            match dArr64.root.get("a") {
                Some(innerArr) => {
                    let mut m65: Map<String, TomlValue> = Map.new()
                    m65.insert(key: "a", value: TomlValue.Array([innerArr]))
                    assert stringify(TomlDoc { root: m65 }).isErr()
                },
                None => { assert false },
            }
        },
        Err(_) => { assert false },
    }
    assert parse(arr65).isErr()

    match parse(inl64) {
        Ok(dInl64) => {
            assert stringify(dInl64).isOk()
            let mut wrap65: Map<String, TomlValue> = Map.new()
            wrap65.insert(key: "outer", value: TomlValue.Table(dInl64.root))
            assert stringify(TomlDoc { root: wrap65 }).isErr()
        },
        Err(_) => { assert false },
    }
    assert parse(inl65).isErr()

    match parse(hdr64) {
        Ok(dHdr64) => {
            assert stringify(dHdr64).isOk()
        },
        Err(_) => { assert false },
    }
    assert parse(hdr65).isErr()

    match parse(dot64) {
        Ok(dDot64) => {
            assert stringify(dDot64).isOk()
        },
        Err(_) => { assert false },
    }
    assert parse(dot65).isErr()
}
`)

	prog := checkSingleTestProg(t, sb.String(), "domain", true)
	assertDiffTestProgram(t, prog, nil)
}

func TestM3A_Toml_AccessorsAndNonFiniteStringifyDiff(t *testing.T) {
	src := `module app.m3a_toml_accessors_test

import std.encoding.toml.{
    TomlValue, TomlDoc,
    parse, stringify,
    get, getField, asBool, asInt, asFloat, asString, asArray, asTable
}

@test
fn testNonFiniteStringifyErrors() {
    let nanVal = Float64.fromBits(9221120237041090560)
    let posInf = Float64.fromBits(9218868437227405312)
    let negInf = Float64.fromBits(-4503599627370496)

    let mut mNan: Map<String, TomlValue> = Map.new()
    mNan.insert(key: "x", value: TomlValue.Float(nanVal))
    assert stringify(TomlDoc { root: mNan }).isErr()

    let mut mInf: Map<String, TomlValue> = Map.new()
    mInf.insert(key: "x", value: TomlValue.Float(posInf))
    assert stringify(TomlDoc { root: mInf }).isErr()

    let mut mNegInf: Map<String, TomlValue> = Map.new()
    mNegInf.insert(key: "x", value: TomlValue.Array([TomlValue.Float(negInf)]))
    assert stringify(TomlDoc { root: mNegInf }).isErr()

    let mut sub: Map<String, TomlValue> = Map.new()
    sub.insert(key: "bad", value: TomlValue.Float(nanVal))
    let mut mNested: Map<String, TomlValue> = Map.new()
    mNested.insert(key: "tbl", value: TomlValue.Table(sub))
    assert stringify(TomlDoc { root: mNested }).isErr()
}

@test
fn testTypedAccessorsOnAllVariants() {
    let vBool = TomlValue.Bool(true)
    let vInt = TomlValue.Int(42)
    let vFloat = TomlValue.Float(3.5)
    let vNan = TomlValue.Float(Float64.fromBits(9221120237041090560))
    let vStr = TomlValue.String("sheer")
    let vArr = TomlValue.Array([TomlValue.Int(1), TomlValue.String("two")])
    let mut inner: Map<String, TomlValue> = Map.new()
    inner.insert(key: "k", value: TomlValue.Int(7))
    let vTbl = TomlValue.Table(inner)

    assert asBool(vBool) == Some(true)
    assert asBool(vInt) == None
    assert asBool(vStr) == None

    assert asInt(vInt) == Some(42)
    assert asInt(vFloat) == None
    assert asInt(vBool) == None

    assert asFloat(vFloat) == Some(3.5)
    assert asFloat(vNan).isSome()
    assert asFloat(vInt) == None
    assert asFloat(vStr) == None

    assert asString(vStr) == Some("sheer")
    assert asString(vInt) == None
    assert asString(vTbl) == None

    match asArray(vArr) {
        Some(xs) => {
            assert xs.len() == 2
            assert xs[0] == TomlValue.Int(1)
            assert xs[1] == TomlValue.String("two")
        },
        None => { assert false },
    }
    assert asArray(vTbl).isNone()
    assert asArray(vInt).isNone()

    match asTable(vTbl) {
        Some(m) => {
            assert m.len() == 1
            assert m.get("k") == Some(TomlValue.Int(7))
        },
        None => { assert false },
    }
    assert asTable(vArr).isNone()
    assert asTable(vStr).isNone()

    assert getField(val: vTbl, key: "k") == Some(TomlValue.Int(7))
    assert getField(val: vTbl, key: "missing") == None
    assert getField(val: vArr, key: "k") == None
    assert getField(val: vInt, key: "k") == None

    let mut root: Map<String, TomlValue> = Map.new()
    root.insert(key: "flag", value: vBool)
    root.insert(key: "sec", value: vTbl)
    let doc = TomlDoc { root: root }
    assert get(doc: doc, path: []) == None
    assert get(doc: doc, path: ["flag"]) == Some(vBool)
    assert get(doc: doc, path: ["flag", "nested"]) == None
    assert get(doc: doc, path: ["sec", "k"]) == Some(TomlValue.Int(7))
    assert get(doc: doc, path: ["sec", "missing"]) == None
    assert get(doc: doc, path: ["missing"]) == None

    let _ = parse("x = 1\n")
}
`
	prog := checkSingleTestProg(t, src, "domain", true)
	assertDiffTestProgram(t, prog, nil)
}
