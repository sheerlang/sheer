package codegen_test

import (
	"bytes"
	"encoding/csv"
	"encoding/json"
	"fmt"
	"io"
	"math"
	"reflect"
	"strings"
	"testing"
)

func sheerStringListExpr(xs []string) string {
	if len(xs) == 0 {
		return "[]"
	}
	var b strings.Builder
	b.WriteByte('[')
	for i, s := range xs {
		if i > 0 {
			b.WriteString(", ")
		}
		b.WriteString(sheerStringLit(s))
	}
	b.WriteByte(']')
	return b.String()
}

func sheerRowsExpr(rows [][]string) string {
	if len(rows) == 0 {
		return "[]"
	}
	var b strings.Builder
	b.WriteByte('[')
	for i, row := range rows {
		if i > 0 {
			b.WriteString(", ")
		}
		b.WriteString(sheerStringListExpr(row))
	}
	b.WriteByte(']')
	return b.String()
}

func goCsvReadAll(input string, delim rune, strictColumns bool) ([][]string, error) {
	r := csv.NewReader(strings.NewReader(input))
	r.Comma = delim
	if strictColumns {
		r.FieldsPerRecord = 0
	} else {
		r.FieldsPerRecord = -1
	}
	return r.ReadAll()
}

func goCsvWriteAll(t *testing.T, rows [][]string, delim rune) string {
	t.Helper()
	var buf bytes.Buffer
	w := csv.NewWriter(&buf)
	w.Comma = delim
	if err := w.WriteAll(rows); err != nil {
		t.Fatalf("Go csv.Writer.WriteAll failed: %v", err)
	}
	return buf.String()
}

func TestM3B_CsvLog_Csv_GoOracleAndEdgeCases(t *testing.T) {
	var sb strings.Builder
	sb.WriteString(`module app.m3b_std_csv_oracle_test

import std.encoding.csv.{
    CsvOptions,
    defaultOptions,
    parse,
    parseWith,
    parseRecords,
    format,
    formatWith
}

@test
fn testCsvDefaultOptionsAndGoReaderOracle() {
    let def = defaultOptions()
    assert def.delimiter == 44
    assert def.strictColumns

`)

	type csvCase struct {
		name          string
		input         string
		delim         rune
		strictColumns bool
		expectErr     bool
	}

	cases := []csvCase{
		{name: "empty", input: "", delim: ',', strictColumns: true},
		{name: "only_lf_blank_lines", input: "\n\n\n", delim: ',', strictColumns: true},
		{name: "only_crlf_blank_lines", input: "\r\n\r\n", delim: ',', strictColumns: true},
		{name: "simple_lf", input: "a,b,c\n1,2,3\n", delim: ',', strictColumns: true},
		{name: "simple_no_trailing_nl", input: "a,b,c\n1,2,3", delim: ',', strictColumns: true},
		{name: "simple_crlf", input: "a,b,c\r\n1,2,3\r\n", delim: ',', strictColumns: true},
		{name: "blank_lines_interspersed", input: "\n\r\na,b\n\n\r\n1,2\r\n\n", delim: ',', strictColumns: true},
		{name: "quoted_commas_and_escapes", input: "\"a,b\",\"c\"\"d\",\"\"\"\"\n\"\",plain,\"  spaces  \"\n", delim: ',', strictColumns: true},
		{name: "quoted_newlines_and_crlf_norm", input: "\"line1\nline2\",\"win1\r\nwin2\"\r\n\"x\",\"y\"\r\n", delim: ',', strictColumns: true},
		{name: "quoted_empty_single_field", input: "\"\"\n", delim: ',', strictColumns: true},
		{name: "quoted_empty_multi_row", input: "\"\"\n\"a\"\n\"\"\n", delim: ',', strictColumns: true},
		{name: "trailing_comma_eof", input: "a,", delim: ',', strictColumns: true},
		{name: "trailing_comma_nl", input: "a,\n", delim: ',', strictColumns: true},
		{name: "single_comma_eof", input: ",", delim: ',', strictColumns: true},
		{name: "single_comma_nl", input: ",\n", delim: ',', strictColumns: true},
		{name: "quoted_then_trailing_comma", input: "\"a\",", delim: ',', strictColumns: true},
		{name: "bare_cr_only_eof", input: "\r", delim: ',', strictColumns: true},
		{name: "bare_cr_in_unquoted", input: "a\rb,c\r\n1\r2,3\r\r\n", delim: ',', strictColumns: true},
		{name: "bare_cr_at_eof", input: "a\r", delim: ',', strictColumns: true},
		{name: "double_bare_cr_at_eof", input: "a\r\r", delim: ',', strictColumns: true},
		{name: "bare_cr_in_quoted", input: "\"a\rb\",c\n", delim: ',', strictColumns: true},
		{name: "bare_cr_at_end_of_quoted", input: "\"a\r\"", delim: ',', strictColumns: true},
		{name: "utf8_cjk_emoji", input: "名前,都市,メモ\n太郎,東京,\"こんにちは\r\n🚀,世界\"\n", delim: ',', strictColumns: true},
		{name: "tsv_tab_delimiter", input: "col1\tcol2\tcol3\n\"a\tb\"\tplain\t\"c\"\"d\"\n", delim: '\t', strictColumns: true},
		{name: "semicolon_delimiter", input: "a;b;c\n\"1;2\";3;4\n", delim: ';', strictColumns: true},
		{name: "pipe_delimiter", input: "k|v\n\"a|b\"|c\n", delim: '|', strictColumns: true},
		{name: "space_delimiter", input: "a b c\n\"x y\" z w\n", delim: ' ', strictColumns: true},
		{name: "ragged_relaxed", input: "a,b\n1\n1,2,3\n", delim: ',', strictColumns: false},
		{name: "ragged_strict_err", input: "a,b\n1\n", delim: ',', strictColumns: true, expectErr: true},
		{name: "ragged_strict_too_many_err", input: "a,b\n1,2,3\n", delim: ',', strictColumns: true, expectErr: true},
		{name: "bare_quote_unquoted_err", input: "a\"b,c\n", delim: ',', strictColumns: true, expectErr: true},
		{name: "leading_space_before_quote_err", input: " \"a\",b\n", delim: ',', strictColumns: true, expectErr: true},
		{name: "unclosed_quote_eof_err", input: "\"abc", delim: ',', strictColumns: true, expectErr: true},
		{name: "unclosed_quote_second_field_err", input: "a,\"b\"\"", delim: ',', strictColumns: true, expectErr: true},
		{name: "trailing_char_after_quote_err", input: "\"a\"b,c\n", delim: ',', strictColumns: true, expectErr: true},
		{name: "trailing_space_after_quote_err", input: "\"a\" ,b\n", delim: ',', strictColumns: true, expectErr: true},
		{name: "trailing_bare_cr_after_quote_at_eof", input: "\"a\"\r", delim: ',', strictColumns: true},
		{name: "trailing_bare_cr_char_after_quote_err", input: "\"a\"\rb\n", delim: ',', strictColumns: true, expectErr: true},
	}

	for idx, tc := range cases {
		goRows, goErr := goCsvReadAll(tc.input, tc.delim, tc.strictColumns)
		if tc.expectErr {
			if goErr == nil {
				t.Fatalf("case %s: Go encoding/csv unexpectedly succeeded with %v", tc.name, goRows)
			}
		} else if goErr != nil {
			t.Fatalf("case %s: Go encoding/csv unexpectedly failed: %v", tc.name, goErr)
		}

		fmt.Fprintf(&sb, "    let opts%d = CsvOptions { delimiter: %d, strictColumns: %v }\n", idx, int(tc.delim), tc.strictColumns)
		if goErr != nil {
			fmt.Fprintf(&sb, "    assert parseWith(input: %s, opts: opts%d).isErr()\n", sheerStringLit(tc.input), idx)
			if tc.delim == ',' && tc.strictColumns {
				fmt.Fprintf(&sb, "    assert parse(%s).isErr()\n", sheerStringLit(tc.input))
			}
		} else {
			wantExpr := sheerRowsExpr(goRows)
			fmt.Fprintf(&sb, "    let want%d: List<List<String>> = %s\n", idx, wantExpr)
			fmt.Fprintf(&sb, "    assert parseWith(input: %s, opts: opts%d) == Ok(want%d)\n", sheerStringLit(tc.input), idx, idx)
			if tc.delim == ',' && tc.strictColumns {
				fmt.Fprintf(&sb, "    assert parse(%s) == Ok(want%d)\n", sheerStringLit(tc.input), idx)
			}
		}
	}

	sb.WriteString(`}

@test
fn testCsvInvalidDelimitersAndRecordsAndFormat() {
    let invalidDelims: List<Int32> = [-1, 0, 8, 10, 13, 31, 34, 127, 128, 200]
    let mut i: Int32 = 0
    while i < invalidDelims.len() {
        let bad = CsvOptions { delimiter: invalidDelims[i], strictColumns: true }
        assert parseWith(input: "a,b\n", opts: bad).isErr()
        assert parseRecords(input: "a,b\n1,2\n", opts: bad).isErr()
        assert formatWith(rows: [["a", "b"]], opts: bad).isErr()
        i += 1
    }

    let recInput = "name,city,note\nAlice,Tokyo,\"hello, \"\"world\"\"\"\nBob,Osaka,\"line1\r\nline2\"\n"
    match parseRecords(input: recInput, opts: defaultOptions()) {
        Ok(recs) => {
            assert recs.len() == 2
            assert recs[0].get("name") == Some("Alice")
            assert recs[0].get("city") == Some("Tokyo")
            assert recs[0].get("note") == Some("hello, \"world\"")
            assert recs[1].get("name") == Some("Bob")
            assert recs[1].get("city") == Some("Osaka")
            assert recs[1].get("note") == Some("line1\nline2")
        },
        Err(_) => { assert false },
    }

    let tsvOpts = CsvOptions { delimiter: 9, strictColumns: false }
    match parseRecords(input: "k\tv\nalpha\t1\nbeta\t\"2\t3\"\n", opts: tsvOpts) {
        Ok(recs) => {
            assert recs.len() == 2
            assert recs[0].get("k") == Some("alpha")
            assert recs[0].get("v") == Some("1")
            assert recs[1].get("k") == Some("beta")
            assert recs[1].get("v") == Some("2\t3")
        },
        Err(_) => { assert false },
    }

    match parseRecords(input: "a,b,c\n", opts: defaultOptions()) {
        Ok(recs) => { assert recs.len() == 0 },
        Err(_) => { assert false },
    }

    assert parseRecords(input: "", opts: defaultOptions()).isErr()
    assert parseRecords(input: "\n\r\n", opts: defaultOptions()).isErr()
    assert parseRecords(input: "a,b,a\n1,2,3\n", opts: defaultOptions()).isErr()
    assert parseRecords(input: "a,b\n1\n", opts: CsvOptions { delimiter: 44, strictColumns: false }).isErr()
    assert parseRecords(input: "a,b\n1,2,3\n", opts: CsvOptions { delimiter: 44, strictColumns: false }).isErr()

`)

	formatOracleRows := []struct {
		delim rune
		rows  [][]string
	}{
		{
			delim: ',',
			rows: [][]string{
				{"a", "b", "c"},
				{"1,2", "say \"hi\"", "line1\nline2"},
				{"", "mid", ""},
				{"日本語", "café", "🚀"},
				{"bare\rcr", "crlf\r\nend", "plain"},
			},
		},
		{
			delim: '\t',
			rows: [][]string{
				{"h1", "h2"},
				{"a\tb", "c,d"},
				{"\"q\"", "ok"},
			},
		},
		{
			delim: ';',
			rows: [][]string{
				{"x", "y"},
				{"1;2", "3,4"},
			},
		},
	}

	for idx, fc := range formatOracleRows {
		goOut := goCsvWriteAll(t, fc.rows, fc.delim)
		fmt.Fprintf(&sb, "    let fRows%d: List<List<String>> = %s\n", idx, sheerRowsExpr(fc.rows))
		fmt.Fprintf(&sb, "    let fOpts%d = CsvOptions { delimiter: %d, strictColumns: true }\n", idx, int(fc.delim))
		fmt.Fprintf(&sb, "    assert formatWith(rows: fRows%d, opts: fOpts%d) == Ok(%s)\n", idx, idx, sheerStringLit(goOut))
		if fc.delim == ',' {
			fmt.Fprintf(&sb, "    assert format(fRows%d) == %s\n", idx, sheerStringLit(goOut))
		}
	}

	sb.WriteString(`
    let singleEmpty: List<List<String>> = [[""]]
    assert format(singleEmpty) == "\"\"\n"
    assert formatWith(rows: singleEmpty, opts: defaultOptions()) == Ok("\"\"\n")
    assert parse(format(singleEmpty)) == Ok(singleEmpty)

    let withEmptyRows: List<List<String>> = [[], ["a", "b"], [], ["", ""], []]
    let expectedSkipped = "a,b\n,\n"
    assert format(withEmptyRows) == expectedSkipped
    assert formatWith(rows: withEmptyRows, opts: defaultOptions()) == Ok(expectedSkipped)
    assert parse(expectedSkipped) == Ok([["a", "b"], ["", ""]])

    let noRows: List<List<String>> = []
    assert format(noRows) == ""
    assert formatWith(rows: noRows, opts: defaultOptions()) == Ok("")
}
`)

	prog := checkSingleTestProg(t, sb.String(), "domain", true)
	assertDiffTestProgram(t, prog, nil)
}

func TestM3B_CsvLog_Csv_FormatLiveGoOracle(t *testing.T) {
	// Run BOTH interp and codegen in ModeMain to emit formatted CSV and parse it live with Go encoding/csv.NewReader!
	src := `module app.m3b_csv_format_live_main

import std.encoding.csv.{CsvOptions, defaultOptions, format, formatWith}
import std.os.io.{Stdio}

pub fn main()
    effects { Stdio }
{
    let rows: List<List<String>> = [
        ["id", "name", "bio"],
        ["1", "Alice, Jr.", "Line 1\nLine \"2\""],
        ["2", "", "日本語 🚀"],
    ]
    let csvText = format(rows)
    Stdio.print(csvText)
    Stdio.print("---SPLIT---\n")
    let singleEmpty: List<List<String>> = [[""], ["x"], [""]]
    Stdio.print(format(singleEmpty))
    Stdio.print("---SPLIT---\n")
    match formatWith(rows: [["a\tb", "c\"d"], ["e", "f"]], opts: CsvOptions { delimiter: 9, strictColumns: true }) {
        Ok(tsvText) => { Stdio.print(tsvText) },
        Err(_) => { assert false },
    }
    let _ = defaultOptions()
}
`
	prog := checkSingleTestProg(t, src, "service", false)
	stdout, stderr, exitCode := assertDiffMainProgram(t, prog, "app.m3b_csv_format_live_main", nil, nil)
	if exitCode != 0 || stderr != "" {
		t.Fatalf("unexpected exit=%d stderr=%q stdout=%q", exitCode, stderr, stdout)
	}

	parts := strings.Split(stdout, "---SPLIT---\n")
	if len(parts) != 3 {
		t.Fatalf("expected 3 output sections, got %d:\n%s", len(parts), stdout)
	}

	got1, err := goCsvReadAll(parts[0], ',', true)
	if err != nil {
		t.Fatalf("Go csv.Reader failed on Sheer format output: %v\nraw:\n%s", err, parts[0])
	}
	want1 := [][]string{
		{"id", "name", "bio"},
		{"1", "Alice, Jr.", "Line 1\nLine \"2\""},
		{"2", "", "日本語 🚀"},
	}
	if !reflect.DeepEqual(got1, want1) {
		t.Fatalf("section 1 mismatch:\ngot:  %#v\nwant: %#v", got1, want1)
	}

	got2, err := goCsvReadAll(parts[1], ',', true)
	if err != nil {
		t.Fatalf("Go csv.Reader failed on single-empty-field CSV: %v\nraw:\n%s", err, parts[1])
	}
	want2 := [][]string{{""}, {"x"}, {""}}
	if !reflect.DeepEqual(got2, want2) {
		t.Fatalf("section 2 mismatch:\ngot:  %#v\nwant: %#v", got2, want2)
	}

	got3, err := goCsvReadAll(parts[2], '\t', true)
	if err != nil {
		t.Fatalf("Go csv.Reader failed on Sheer TSV output: %v\nraw:\n%s", err, parts[2])
	}
	want3 := [][]string{{"a\tb", "c\"d"}, {"e", "f"}}
	if !reflect.DeepEqual(got3, want3) {
		t.Fatalf("section 3 mismatch:\ngot:  %#v\nwant: %#v", got3, want3)
	}
}

func TestM3B_CsvLog_Log_LevelsAndFormatText(t *testing.T) {
	src := `module app.m3b_std_log_unit_test

import std.log.{
    LogLevel,
    LogField,
    LogRecord,
    levelRank,
    levelName,
    parseLevel,
    shouldLog,
    field,
    formatText,
    formatJson
}

@test
fn testLogLevelsAndShouldLogMatrix() {
    assert levelRank(LogLevel.Debug) == 10
    assert levelRank(LogLevel.Info) == 20
    assert levelRank(LogLevel.Warn) == 30
    assert levelRank(LogLevel.Error) == 40

    assert levelName(LogLevel.Debug) == "DEBUG"
    assert levelName(LogLevel.Info) == "INFO"
    assert levelName(LogLevel.Warn) == "WARN"
    assert levelName(LogLevel.Error) == "ERROR"

    assert parseLevel("debug") == Ok(LogLevel.Debug)
    assert parseLevel("DEBUG") == Ok(LogLevel.Debug)
    assert parseLevel("DeBuG") == Ok(LogLevel.Debug)
    assert parseLevel("info") == Ok(LogLevel.Info)
    assert parseLevel("INFO") == Ok(LogLevel.Info)
    assert parseLevel("InFo") == Ok(LogLevel.Info)
    assert parseLevel("warn") == Ok(LogLevel.Warn)
    assert parseLevel("WARN") == Ok(LogLevel.Warn)
    assert parseLevel("warning") == Ok(LogLevel.Warn)
    assert parseLevel("WaRnInG") == Ok(LogLevel.Warn)
    assert parseLevel("error") == Ok(LogLevel.Error)
    assert parseLevel("ERROR") == Ok(LogLevel.Error)
    assert parseLevel("Error") == Ok(LogLevel.Error)

    assert parseLevel("").isErr()
    assert parseLevel(" debug").isErr()
    assert parseLevel("debug ").isErr()
    assert parseLevel("trace").isErr()
    assert parseLevel("fatal").isErr()
    assert parseLevel("info\n").isErr()
    assert parseLevel("警告").isErr()

    let levels: List<LogLevel> = [LogLevel.Debug, LogLevel.Info, LogLevel.Warn, LogLevel.Error]
    let mut minI: Int32 = 0
    while minI < 4 {
        let mut recI: Int32 = 0
        while recI < 4 {
            assert shouldLog(minLevel: levels[minI], recordLevel: levels[recI]) == (recI >= minI)
            recI += 1
        }
        minI += 1
    }
}

@test
fn testLogFormatTextAndValidation() {
    let f1 = field(key: "req_id", value: "abc-123")
    assert f1.key == "req_id"
    assert f1.value == "abc-123"

    let recBasic = LogRecord {
        level: LogLevel.Info,
        timestampMs: 1700000000123,
        message: "started",
        fields: [f1, field(key: "env", value: "prod")],
    }
    assert formatText(recBasic) == Ok("ts=1700000000123 level=INFO msg=started req_id=abc-123 env=prod")

    let recEmpty = LogRecord {
        level: LogLevel.Debug,
        timestampMs: 0,
        message: "",
        fields: [field(key: "empty", value: "")],
    }
    assert formatText(recEmpty) == Ok("ts=0 level=DEBUG msg=\"\" empty=\"\"")

    let recEsc = LogRecord {
        level: LogLevel.Warn,
        timestampMs: -9223372036854775808,
        message: "hello world",
        fields: [
            field(key: "eq", value: "a=b"),
            field(key: "quote", value: "say \"hi\""),
            field(key: "slash", value: "c:\\tmp"),
            field(key: "ctrl", value: "a\nb\rc\td\u{00}e\u{1F}f\u{7F}"),
            field(key: "utf8", value: "日本語"),
        ],
    }
    assert formatText(recEsc) == Ok(
        "ts=-9223372036854775808 level=WARN msg=\"hello world\" eq=\"a=b\" quote=\"say \\\"hi\\\"\" slash=\"c:\\\\tmp\" ctrl=\"a\\nb\\rc\\td\\u0000e\\u001ff\\u007f\" utf8=日本語"
    )

    let badKeys: List<String> = [
        "",
        "a b",
        "a=b",
        "a\"b",
        "a\\b",
        "a\tb",
        "a\nb",
        "a\rb",
        "a\u{00}b",
        "a\u{1F}b",
        "a\u{7F}b",
        "日本語",
    ]
    let mut k: Int32 = 0
    while k < badKeys.len() {
        let badRec = LogRecord {
            level: LogLevel.Error,
            timestampMs: 1,
            message: "m",
            fields: [field(key: badKeys[k], value: "v")],
        }
        assert formatText(badRec).isErr()
        k += 1
    }

    let dupRec = LogRecord {
        level: LogLevel.Error,
        timestampMs: 9223372036854775807,
        message: "dup",
        fields: [field(key: "k", value: "1"), field(key: "k", value: "2")],
    }
    assert formatText(dupRec).isErr()
    assert formatJson(dupRec).isErr()
}
`
	prog := checkSingleTestProg(t, src, "domain", true)
	assertDiffTestProgram(t, prog, nil)
}

func TestM3B_CsvLog_Log_FormatJsonLiveGoOracle(t *testing.T) {
	type logFieldCase struct {
		key string
		val string
	}
	type logJsonCase struct {
		name      string
		levelExpr string
		levelName string
		ts        int64
		msg       string
		fields    []logFieldCase
	}

	cases := []logJsonCase{
		{
			name:      "empty_fields_zero_ts",
			levelExpr: "LogLevel.Debug",
			levelName: "DEBUG",
			ts:        0,
			msg:       "",
			fields:    nil,
		},
		{
			name:      "beyond_float64_2pow53_plus_1",
			levelExpr: "LogLevel.Info",
			levelName: "INFO",
			ts:        9007199254740993,
			msg:       "exact int64 beyond 2^53",
			fields: []logFieldCase{
				{key: "z_last", val: "1"},
				{key: "a_first", val: "2"},
				{key: "m_mid", val: ""},
			},
		},
		{
			name:      "neg_beyond_float64",
			levelExpr: "LogLevel.Warn",
			levelName: "WARN",
			ts:        -9007199254740993,
			msg:       "negative exact int64",
			fields:    []logFieldCase{{key: "k", val: "v"}},
		},
		{
			name:      "int64_max",
			levelExpr: "LogLevel.Error",
			levelName: "ERROR",
			ts:        math.MaxInt64,
			msg:       "max int64 timestamp",
			fields:    []logFieldCase{{key: "max", val: "true"}},
		},
		{
			name:      "int64_min",
			levelExpr: "LogLevel.Error",
			levelName: "ERROR",
			ts:        math.MinInt64,
			msg:       "min int64 timestamp",
			fields:    []logFieldCase{{key: "min", val: "true"}},
		},
		{
			name:      "reserved_field_names_zero_collision",
			levelExpr: "LogLevel.Info",
			levelName: "INFO",
			ts:        1700000000999,
			msg:       "top-level message",
			fields: []logFieldCase{
				{key: "ts", val: "nested-ts"},
				{key: "level", val: "nested-level"},
				{key: "msg", val: "nested-msg"},
				{key: "fields", val: "nested-fields"},
			},
		},
		{
			name:      "html_unicode_and_all_control_bytes",
			levelExpr: "LogLevel.Warn",
			levelName: "WARN",
			ts:        42,
			msg:       "<script>&\"quote\"\\slash\b\f\n\r\t\x00\x01\x0b\x0e\x1f 日本語 café 🚀",
			fields: []logFieldCase{
				{key: "html", val: "<a>&</a>"},
				{key: "ctrl", val: "\x00\x07\x08\x09\x0a\x0c\x0d\x1b\x1f"},
				{key: "utf8", val: "東京/naïve/🔥"},
			},
		},
	}

	var sb strings.Builder
	sb.WriteString(`module app.m3b_log_json_live_main

import std.log.{LogLevel, LogField, LogRecord, field, formatJson}
import std.os.io.{Stdio}

pub fn main()
    effects { Stdio }
{
`)

	for idx, tc := range cases {
		fmt.Fprintf(&sb, "    let fields%d: List<LogField> = [", idx)
		for fi, f := range tc.fields {
			if fi > 0 {
				sb.WriteString(", ")
			}
			fmt.Fprintf(&sb, "field(key: %s, value: %s)", sheerStringLit(f.key), sheerStringLit(f.val))
		}
		sb.WriteString("]\n")
		fmt.Fprintf(&sb, "    let rec%d = LogRecord { level: %s, timestampMs: %d, message: %s, fields: fields%d }\n",
			idx, tc.levelExpr, tc.ts, sheerStringLit(tc.msg), idx)
		fmt.Fprintf(&sb, "    match formatJson(rec%d) {\n", idx)
		fmt.Fprintf(&sb, "        Ok(line%d) => { Stdio.println(line%d) },\n", idx, idx)
		fmt.Fprintf(&sb, "        Err(_) => { assert false },\n")
		fmt.Fprintf(&sb, "    }\n")
	}

	sb.WriteString("}\n")

	prog := checkSingleTestProg(t, sb.String(), "service", false)
	stdout, stderr, exitCode := assertDiffMainProgram(t, prog, "app.m3b_log_json_live_main", nil, nil)
	if exitCode != 0 || stderr != "" {
		t.Fatalf("unexpected exit=%d stderr=%q stdout=%q", exitCode, stderr, stdout)
	}

	lines := strings.Split(strings.TrimSuffix(stdout, "\n"), "\n")
	if len(lines) != len(cases) {
		t.Fatalf("expected %d JSON lines, got %d:\n%s", len(cases), len(lines), stdout)
	}

	for idx, tc := range cases {
		line := lines[idx]

		// Verify strict fixed top-level key order prefix: {"ts":<ts>,"level":"<LVL>","msg":
		wantPrefix := fmt.Sprintf(`{"ts":%d,"level":%q,"msg":`, tc.ts, tc.levelName)
		if !strings.HasPrefix(line, wantPrefix) {
			t.Fatalf("case %s: expected fixed top-level key prefix %q, got %q", tc.name, wantPrefix, line)
		}

		// Parse via Go encoding/json with UseNumber() to check exact Int64 ts & full RFC 8259 validity!
		dec := json.NewDecoder(strings.NewReader(line))
		dec.UseNumber()
		var parsed map[string]any
		if err := dec.Decode(&parsed); err != nil {
			t.Fatalf("case %s: Go encoding/json failed to decode %q: %v", tc.name, line, err)
		}
		// Ensure no trailing garbage after JSON object.
		var extra any
		if err := dec.Decode(&extra); err != io.EOF {
			t.Fatalf("case %s: unexpected trailing token after JSON object in %q: err=%v extra=%v", tc.name, line, err, extra)
		}

		if len(parsed) != 4 {
			t.Fatalf("case %s: expected 4 top-level keys, got %d: %#v", tc.name, len(parsed), parsed)
		}

		tsNum, ok := parsed["ts"].(json.Number)
		if !ok {
			t.Fatalf("case %s: ts is not json.Number: %T (%#v)", tc.name, parsed["ts"], parsed["ts"])
		}
		gotTs, err := tsNum.Int64()
		if err != nil {
			t.Fatalf("case %s: ts json.Number(%q).Int64() failed: %v", tc.name, tsNum.String(), err)
		}
		if gotTs != tc.ts {
			t.Fatalf("case %s: exact Int64 ts mismatch: got %d, want %d", tc.name, gotTs, tc.ts)
		}

		if gotLvl, ok := parsed["level"].(string); !ok || gotLvl != tc.levelName {
			t.Fatalf("case %s: level mismatch: got %#v, want %q", tc.name, parsed["level"], tc.levelName)
		}
		if gotMsg, ok := parsed["msg"].(string); !ok || gotMsg != tc.msg {
			t.Fatalf("case %s: msg mismatch: got %#v, want %q", tc.name, parsed["msg"], tc.msg)
		}

		rawFields, ok := parsed["fields"].(map[string]any)
		if !ok {
			t.Fatalf("case %s: fields is not JSON object: %T (%#v)", tc.name, parsed["fields"], parsed["fields"])
		}
		if len(rawFields) != len(tc.fields) {
			t.Fatalf("case %s: fields len mismatch: got %d, want %d (%#v)", tc.name, len(rawFields), len(tc.fields), rawFields)
		}
		for _, wantF := range tc.fields {
			gotV, exists := rawFields[wantF.key]
			if !exists {
				t.Fatalf("case %s: missing field key %q in %#v", tc.name, wantF.key, rawFields)
			}
			if gotStr, ok := gotV.(string); !ok || gotStr != wantF.val {
				t.Fatalf("case %s: field %q mismatch: got %#v, want %q", tc.name, wantF.key, gotV, wantF.val)
			}
		}

		// Verify canonical sorted key order inside "fields" for multi-key cases.
		if tc.name == "beyond_float64_2pow53_plus_1" {
			wantFieldsSubstr := `"fields":{"a_first":"2","m_mid":"","z_last":"1"}`
			if !strings.Contains(line, wantFieldsSubstr) {
				t.Fatalf("case %s: expected sorted fields %q in %q", tc.name, wantFieldsSubstr, line)
			}
		}
		if tc.name == "reserved_field_names_zero_collision" {
			wantFieldsSubstr := `"fields":{"fields":"nested-fields","level":"nested-level","msg":"nested-msg","ts":"nested-ts"}`
			if !strings.Contains(line, wantFieldsSubstr) {
				t.Fatalf("case %s: expected sorted reserved fields %q in %q", tc.name, wantFieldsSubstr, line)
			}
		}
	}
}
