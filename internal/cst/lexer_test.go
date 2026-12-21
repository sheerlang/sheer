package cst

import (
	"io/fs"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

func TestLexAllExamples(t *testing.T) {
	examplesDir := filepath.Join("..", "..", "examples")
	var files []string
	err := filepath.WalkDir(examplesDir, func(path string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if !d.IsDir() && strings.HasSuffix(d.Name(), ".sheer") {
			files = append(files, path)
		}
		return nil
	})
	if err != nil {
		t.Fatalf("failed to walk examples dir: %v", err)
	}
	if len(files) != 15 {
		t.Fatalf("expected 15 example .sheer files, found %d", len(files))
	}

	for _, path := range files {
		rel, _ := filepath.Rel(examplesDir, path)
		t.Run(filepath.ToSlash(rel), func(t *testing.T) {
			data, err := os.ReadFile(path)
			if err != nil {
				t.Fatalf("read failed: %v", err)
			}
			toks, diags := Lex(filepath.ToSlash(rel), string(data))
			if len(diags) != 0 {
				for _, d := range diags {
					t.Errorf("unexpected diagnostic: %s", d.String())
				}
			}
			if len(toks) == 0 || toks[len(toks)-1].Kind != TokEOF {
				t.Fatalf("token stream must end with TokEOF")
			}
			for _, tok := range toks {
				if tok.Kind == TokIllegal {
					t.Errorf("unexpected TokIllegal %q at %+v", tok.Literal, tok.Span)
				}
			}
		})
	}
}

func TestLexRangeAndNestedGenerics(t *testing.T) {
	t.Run("range_0_to_len", func(t *testing.T) {
		toks, diags := Lex("test.sheer", "0..<values.len()")
		if len(diags) != 0 {
			t.Fatalf("unexpected diagnostics: %v", diags)
		}
		wantKinds := []TokenKind{
			TokInt, TokRange, TokIdent, TokDot, TokIdent, TokLParen, TokRParen, TokEOF,
		}
		wantLits := []string{
			"0", "..<", "values", ".", "len", "(", ")", "",
		}
		if len(toks) != len(wantKinds) {
			t.Fatalf("got %d tokens, want %d: %+v", len(toks), len(wantKinds), toks)
		}
		for i := range wantKinds {
			if toks[i].Kind != wantKinds[i] || toks[i].Literal != wantLits[i] {
				t.Errorf("tok[%d] = (%v, %q), want (%v, %q)", i, toks[i].Kind, toks[i].Literal, wantKinds[i], wantLits[i])
			}
		}
	})

	t.Run("nested_generics_three_gt", func(t *testing.T) {
		toks, diags := Lex("test.sheer", "List<Task<Result<Int32, String>>>")
		if len(diags) != 0 {
			t.Fatalf("unexpected diagnostics: %v", diags)
		}
		wantKinds := []TokenKind{
			TokIdent, TokLt,
			TokIdent, TokLt,
			TokIdent, TokLt,
			TokIdent, TokComma, TokIdent,
			TokGt, TokGt, TokGt,
			TokEOF,
		}
		if len(toks) != len(wantKinds) {
			t.Fatalf("got %d tokens, want %d: %+v", len(toks), len(wantKinds), toks)
		}
		for i, wk := range wantKinds {
			if toks[i].Kind != wk {
				t.Errorf("tok[%d].Kind = %v, want %v", i, toks[i].Kind, wk)
			}
		}
	})
}

func TestLexStringsAndNumbersAndContextualKeywords(t *testing.T) {
	t.Run("sql_placeholders_not_interpolation", func(t *testing.T) {
		src := `"INSERT INTO orders VALUES ($1, $2, $3)"`
		toks, diags := Lex("sql.sheer", src)
		if len(diags) != 0 {
			t.Fatalf("unexpected diagnostics: %v", diags)
		}
		if len(toks) != 2 || toks[0].Kind != TokString || toks[0].Literal != src {
			t.Fatalf("got %+v", toks)
		}
	})

	t.Run("valid_interpolations", func(t *testing.T) {
		cases := []string{
			`"${self.currency}:${self.cents}"`,
			`"{\"error\":\"${reason}\"}"`,
			`"${a.b.c}"`,
			`"${where}:${state}:${actor}"`,
			`"\${not_an_interp}"`,
		}
		for _, tc := range cases {
			toks, diags := Lex("interp.sheer", tc)
			if len(diags) != 0 {
				t.Errorf("case %s: unexpected diagnostics: %v", tc, diags)
			}
			if len(toks) != 2 || toks[0].Kind != TokString || toks[0].Literal != tc {
				t.Errorf("case %s: got %+v", tc, toks)
			}
		}
	})

	t.Run("multiline_string_and_crlf_and_lone_cr", func(t *testing.T) {
		src := "@doc(\"\"\"\r\nline 1\rline 2\r\r\nline 4\r\n\"\"\")\r"
		toks, diags := Lex("doc.sheer", src)
		if len(diags) != 0 {
			t.Fatalf("unexpected diagnostics: %v", diags)
		}
		if toks[0].Kind != TokAttr || toks[0].AttrName() != "doc" {
			t.Fatalf("tok[0] = %+v, want @doc", toks[0])
		}
		wantLit := "\"\"\"\nline 1\nline 2\n\nline 4\n\"\"\""
		if toks[2].Kind != TokMultilineString || toks[2].Literal != wantLit {
			t.Fatalf("tok[2] = %+v, want literal %q", toks[2], wantLit)
		}
		if toks[2].Span.Start.Line != 1 || toks[2].Span.End.Line != 6 {
			t.Fatalf("unexpected multiline span: %+v", toks[2].Span)
		}
		// Verify idempotency: lexing the already-normalized literal produces identical output.
		toks2, diags2 := Lex("doc.sheer", "@doc("+wantLit+")\n")
		if len(diags2) != 0 || toks2[2].Literal != wantLit {
			t.Fatalf("normalization not idempotent: toks2=%+v diags2=%v", toks2, diags2)
		}
	})

	t.Run("multiline_string_is_raw", func(t *testing.T) {
		// Escapes and ${...} are not processed inside raw multiline doc strings.
		src := "\"\"\"\\q ${a + b} \\n\"\"\""
		toks, diags := Lex("raw.sheer", src)
		if len(diags) != 0 {
			t.Fatalf("unexpected diagnostics for raw multiline string: %v", diags)
		}
		if len(toks) != 2 || toks[0].Kind != TokMultilineString || toks[0].Literal != src {
			t.Fatalf("got %+v", toks)
		}
	})

	t.Run("floats_and_ints", func(t *testing.T) {
		toks, diags := Lex("num.sheer", "0 42 1_000_000 3.141_59 0.5 0.005")
		if len(diags) != 0 {
			t.Fatalf("unexpected diagnostics: %v", diags)
		}
		want := []struct {
			kind TokenKind
			lit  string
		}{
			{TokInt, "0"},
			{TokInt, "42"},
			{TokInt, "1_000_000"},
			{TokFloat, "3.141_59"},
			{TokFloat, "0.5"},
			{TokFloat, "0.005"},
			{TokEOF, ""},
		}
		if len(toks) != len(want) {
			t.Fatalf("got %d tokens, want %d", len(toks), len(want))
		}
		for i, w := range want {
			if toks[i].Kind != w.kind || toks[i].Literal != w.lit {
				t.Errorf("tok[%d] = (%v, %q), want (%v, %q)", i, toks[i].Kind, toks[i].Literal, w.kind, w.lit)
			}
		}
	})

	t.Run("contextual_keywords_lex_as_ident", func(t *testing.T) {
		allCtx := append(slices.Clone(ContextualDeclarationKeywords), ContextualClauseKeywords...)
		src := strings.Join(allCtx, " ")
		toks, diags := Lex("ctx.sheer", src)
		if len(diags) != 0 {
			t.Fatalf("unexpected diagnostics: %v", diags)
		}
		if len(toks) != len(allCtx)+1 {
			t.Fatalf("got %d tokens, want %d", len(toks), len(allCtx)+1)
		}
		for i, word := range allCtx {
			if !toks[i].IsContextual(word) {
				t.Errorf("tok[%d] = (%v, %q), want contextual %q", i, toks[i].Kind, toks[i].Literal, word)
			}
		}
	})
}

func TestLexNegativeCases(t *testing.T) {
	cases := []struct {
		name     string
		src      string
		wantCode string
	}{
		{"line_comment", "let x = 1 // comment\nlet y = 2", "SHR-LEX-COMMENT-001"},
		{"block_comment", "let x = /* nope */ 1", "SHR-LEX-COMMENT-002"},
		{"double_colon", "Tier::Vip", "SHR-LEX-SEP-001"},
		{"unterminated_string_eof", `"hello`, "SHR-LEX-STR-001"},
		{"unterminated_string_newline", "\"hello\nlet x = 1", "SHR-LEX-STR-001"},
		{"unterminated_multiline_string", "\"\"\"hello\nworld", "SHR-LEX-STR-001"},
		{"interp_binary_expr", `"${a + b}"`, "SHR-LEX-STR-002"},
		{"interp_empty", `"${}"`, "SHR-LEX-STR-002"},
		{"interp_await_member", `"${x.await}"`, "SHR-LEX-STR-002"},
		{"interp_hard_keyword", `"${let}"`, "SHR-LEX-STR-002"},
		{"interp_self_member", `"${x.self}"`, "SHR-LEX-STR-002"},
		{"interp_unclosed", `"${a"`, "SHR-LEX-STR-002"},
		{"invalid_escape", `"\q"`, "SHR-LEX-STR-002"},
		{"lone_at", "@ 123", "SHR-LEX-CHAR-001"},
		{"invalid_dot_dot", "0..10", "SHR-LEX-CHAR-001"},
		{"single_ampersand", "a & b", "SHR-LEX-CHAR-001"},
		{"unknown_char", "let x = #1", "SHR-LEX-CHAR-001"},
		// UTF-8, BOM, and NUL validation
		{"utf8_bom", "\xEF\xBB\xBFmodule t\n", "SHR-LEX-UTF8-001"},
		{"invalid_utf8_code", "let x = \xff", "SHR-LEX-UTF8-001"},
		{"invalid_utf8_in_string", "\"hello\xffworld\"", "SHR-LEX-UTF8-001"},
		{"invalid_utf8_in_multiline", "\"\"\"hello\xfe\"\"\"", "SHR-LEX-UTF8-001"},
		{"nul_in_code", "let x\x00 = 1", "SHR-LEX-UTF8-001"},
		{"nul_in_string", "\"hello\x00world\"", "SHR-LEX-UTF8-001"},
		{"nul_in_multiline", "\"\"\"hello\x00world\"\"\"", "SHR-LEX-UTF8-001"},
		// Numeric literal validation
		{"leading_zero_007", "007", "SHR-LEX-NUM-001"},
		{"leading_zero_01", "01", "SHR-LEX-NUM-001"},
		{"leading_zero_0_1", "0_1", "SHR-LEX-NUM-001"},
		{"leading_zero_float", "00.5", "SHR-LEX-NUM-001"},
		{"double_underscore_int", "1__0", "SHR-LEX-NUM-001"},
		{"double_underscore_float", "1.0__5", "SHR-LEX-NUM-001"},
		{"trailing_underscore_int", "10_", "SHR-LEX-NUM-001"},
		{"trailing_underscore_float", "1.5_", "SHR-LEX-NUM-001"},
		{"underscore_before_dot", "1_.5", "SHR-LEX-NUM-001"},
		{"underscore_after_dot", "1._5", "SHR-LEX-NUM-001"},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			_, diags := Lex("neg.sheer", tc.src)
			if !HasErrors(diags) {
				t.Fatalf("expected error diagnostic %s, got none", tc.wantCode)
			}
			found := false
			for _, d := range diags {
				if d.Code == tc.wantCode {
					found = true
					break
				}
			}
			if !found {
				t.Errorf("expected diagnostic code %s, got %v", tc.wantCode, diags)
			}
		})
	}

	t.Run("utf8_bom_single_diagnostic_and_clean_skip", func(t *testing.T) {
		toks, diags := Lex("bom.sheer", "\xEF\xBB\xBFmodule t\n")
		if len(diags) != 1 || diags[0].Code != "SHR-LEX-UTF8-001" {
			t.Fatalf("expected exactly 1 SHR-LEX-UTF8-001 diagnostic, got %v", diags)
		}
		if len(toks) < 2 || !toks[0].IsContextual("module") || toks[1].Literal != "t" {
			t.Fatalf("expected clean tokens after skipping BOM, got %+v", toks)
		}
	})
}

func TestDiagnosticsFormattingAndSort(t *testing.T) {
	diags := []Diagnostic{
		{
			Code:     "SHR-LEX-SEP-001",
			Severity: SeverityError,
			File:     "b.sheer",
			Span:     Span{Start: Pos{Offset: 10, Line: 2, Column: 3}, End: Pos{Offset: 12, Line: 2, Column: 5}},
			Message:  "bad sep",
		},
		{
			Code:     "SHR-LEX-COMMENT-001",
			Severity: SeverityWarning,
			File:     "a.sheer",
			Span:     Span{Start: Pos{Offset: 5, Line: 1, Column: 6}, End: Pos{Offset: 9, Line: 1, Column: 10}},
			Message:  "comment",
		},
		{
			Code:     "SHR-LEX-CHAR-001",
			Severity: SeverityError,
			File:     "a.sheer",
			Span:     Span{Start: Pos{Offset: 0, Line: 1, Column: 1}, End: Pos{Offset: 1, Line: 1, Column: 2}},
			Message:  "bad char",
		},
	}

	SortDiagnostics(diags)
	if diags[0].Code != "SHR-LEX-CHAR-001" || diags[1].Code != "SHR-LEX-COMMENT-001" || diags[2].Code != "SHR-LEX-SEP-001" {
		t.Fatalf("unexpected sort order: %+v", diags)
	}
	wantStr := "a.sheer:1:1: [SHR-LEX-CHAR-001] error: bad char"
	if got := diags[0].String(); got != wantStr {
		t.Errorf("Diagnostic.String() = %q, want %q", got, wantStr)
	}
	if !HasErrors(diags) {
		t.Errorf("HasErrors = false, want true")
	}
	if HasErrors([]Diagnostic{{Severity: SeverityWarning}}) {
		t.Errorf("HasErrors on warning-only slice = true, want false")
	}
}
