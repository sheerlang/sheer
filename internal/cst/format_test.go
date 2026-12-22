package cst

import (
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"reflect"
	"sort"
	"strings"
	"testing"
	"time"
)

func TestFormatExamplesRoundTripAndIdempotency(t *testing.T) {
	examplesDir := filepath.Join("..", "..", "examples")
	var files []string
	err := filepath.WalkDir(examplesDir, func(path string, d fs.DirEntry, walkErr error) error {
		if walkErr != nil {
			return walkErr
		}
		if !d.IsDir() && strings.HasSuffix(d.Name(), ".sheer") {
			files = append(files, path)
		}
		return nil
	})
	if err != nil {
		t.Fatalf("failed to walk examples directory: %v", err)
	}
	sort.Strings(files)

	if len(files) != 15 {
		t.Fatalf("expected 15 example .sheer files, found %d", len(files))
	}

	for _, path := range files {
		rel, err := filepath.Rel(examplesDir, path)
		if err != nil {
			rel = path
		}
		t.Run(filepath.ToSlash(rel), func(t *testing.T) {
			rawBytes, err := os.ReadFile(path)
			if err != nil {
				t.Fatalf("read %s: %v", path, err)
			}
			src := strings.ReplaceAll(string(rawBytes), "\r\n", "\n")

			ast1, diags1 := Parse(rel, src)
			if len(diags1) != 0 {
				t.Fatalf("initial parse of %s produced %d diagnostics: %v", rel, len(diags1), diags1)
			}

			out1 := Format(ast1)
			if strings.Contains(out1, "\r") {
				t.Fatalf("formatted output contains CR")
			}
			if !strings.HasSuffix(out1, "\n") || strings.HasSuffix(out1, "\n\n") {
				t.Fatalf("formatted output must end with exactly one LF")
			}

			outFromSource, srcDiags := FormatSource(rel, src)
			if len(srcDiags) != 0 {
				t.Fatalf("FormatSource produced diagnostics: %v", srcDiags)
			}
			if outFromSource != out1 {
				t.Fatalf("FormatSource output differed from Format(Parse(...))")
			}

			ast2, diags2 := Parse(rel, out1)
			if len(diags2) != 0 {
				t.Fatalf("re-parse of formatted %s produced %d diagnostics:\n%v\n--- formatted ---\n%s", rel, len(diags2), diags2, out1)
			}

			out2 := Format(ast2)
			if out1 != out2 {
				t.Fatalf("formatter is not idempotent on %s:\n--- pass 1 ---\n%s\n--- pass 2 ---\n%s", rel, out1, out2)
			}

			assertASTEqual(t, ast1, ast2)

			if out1 == src {
				t.Logf("EXACT MATCH: %s", filepath.ToSlash(rel))
			} else {
				t.Logf("CANONICAL DIFF: %s\n%s", filepath.ToSlash(rel), firstLineDiff(src, out1))
			}
		})
	}
}

func firstLineDiff(a, b string) string {
	la := strings.Split(a, "\n")
	lb := strings.Split(b, "\n")
	n := len(la)
	if len(lb) > n {
		n = len(lb)
	}
	var sb strings.Builder
	diffs := 0
	for i := 0; i < n; i++ {
		var sa, sbLine string
		if i < len(la) {
			sa = la[i]
		}
		if i < len(lb) {
			sbLine = lb[i]
		}
		if sa != sbLine {
			diffs++
			if diffs <= 8 {
				fmt.Fprintf(&sb, "  line %d:\n    orig: %q\n    fmtd: %q\n", i+1, sa, sbLine)
			}
		}
	}
	fmt.Fprintf(&sb, "  (total differing lines: %d, orig lines: %d, fmtd lines: %d)", diffs, len(la), len(lb))
	return sb.String()
}

func TestFormatNormalizationAndConstructs(t *testing.T) {
	cases := []struct {
		name     string
		input    string
		expected string
	}{
		{
			name: "extra_blank_lines_and_weird_spacing_crlf",
			input: "module   a.b.c\r\n\r\n\r\n\r\n" +
				"import   std.os.io.{ Stdio }\r\n\r\n\r\n" +
				"import   std.os.env.Env   as   OsEnv\r\n\r\n\r\n" +
				"pub   fn   add( x:Int32 ,  y : Int32 ) -> Int32 {\r\n" +
				"\t\tlet   a  =  x + y\r\n\r\n\r\n\r\n" +
				"  return   a\r\n" +
				"}\r\n",
			expected: "module a.b.c\n\n" +
				"import std.os.io.{Stdio}\n" +
				"import std.os.env.Env as OsEnv\n\n" +
				"pub fn add(x: Int32, y: Int32) -> Int32 {\n" +
				"    let a = x + y\n\n" +
				"    return a\n" +
				"}\n",
		},
		{
			name: "mut_param_canonical_syntax",
			input: "module test.mutparams\n\n" +
				"pub struct Box { pub v: Int32 }\n\n" +
				"pub fn bump(mut self: Box, mut other: Box, mut delta: Int32) {\n" +
				"    self.v += delta\n" +
				"    other.v += delta\n" +
				"}\n\n" +
				"actor Counter(mut init: Int32) {\n" +
				"    state n: Int32 = init\n\n" +
				"    pub fn inc(mut self, mut step: Int32) {\n" +
				"        self.n += step\n" +
				"    }\n\n" +
				"    pub fn get(self) -> Int32 {\n" +
				"        return self.n\n" +
				"    }\n" +
				"}\n",
			expected: "module test.mutparams\n\n" +
				"pub struct Box {\n" +
				"    pub v: Int32,\n" +
				"}\n\n" +
				"pub fn bump(mut self: Box, mut other: Box, mut delta: Int32) {\n" +
				"    self.v += delta\n" +
				"    other.v += delta\n" +
				"}\n\n" +
				"actor Counter(mut init: Int32) {\n" +
				"    state n: Int32 = init\n\n" +
				"    pub fn inc(mut self, mut step: Int32) {\n" +
				"        self.n += step\n" +
				"    }\n\n" +
				"    pub fn get(self) -> Int32 {\n" +
				"        return self.n\n" +
				"    }\n" +
				"}\n",
		},
		{
			name: "const_and_imports_with_aliases",
			input: "module test.consts\n\n" +
				"import a.b.Single\n" +
				"import a.b.Renamed as LocalRenamed\n" +
				"import a.b.{X as LocalX, Y}\n" +
				"import a.b.{}\n\n" +
				"@doc(\"Maximum batch size.\")\n" +
				"pub const MAX_BATCH: Int32 = 100\n\n" +
				"const UNIT_VAL: Unit = ()\n",
			expected: "module test.consts\n\n" +
				"import a.b.Single\n" +
				"import a.b.Renamed as LocalRenamed\n" +
				"import a.b.{X as LocalX, Y}\n" +
				"import a.b.{}\n\n" +
				"@doc(\"Maximum batch size.\")\n" +
				"pub const MAX_BATCH: Int32 = 100\n\n" +
				"const UNIT_VAL: Unit = ()\n",
		},
		{
			name: "quantifiers_implies_and_parenthesized_struct_lit",
			input: "module test.logic\n\n" +
				"pub struct Point { pub x: Int32, pub y: Int32 }\n\n" +
				"pub fn check(xs: List<Int32>, p: Point) -> Bool\n" +
				"    requires p != (Point { x: 0, y: 0 })\n" +
				"    requires forall i in 0..<xs.len() => xs[i] >= 0 implies xs[i] <= 100\n" +
				"    ensures exists k: Int32 => (k > 0 implies k >= 1) implies result\n" +
				"{\n" +
				"    if p == (Point { x: 1, y: 2 }) {\n" +
				"        return true\n" +
				"    }\n" +
				"    return false\n" +
				"}\n",
			expected: "module test.logic\n\n" +
				"pub struct Point {\n" +
				"    pub x: Int32,\n" +
				"    pub y: Int32,\n" +
				"}\n\n" +
				"pub fn check(xs: List<Int32>, p: Point) -> Bool\n" +
				"    requires p != (Point { x: 0, y: 0 })\n" +
				"    requires forall i in 0..<xs.len() => xs[i] >= 0 implies xs[i] <= 100\n" +
				"    ensures exists k: Int32 => (k > 0 implies k >= 1) implies result\n" +
				"{\n" +
				"    if p == (Point { x: 1, y: 2 }) {\n" +
				"        return true\n" +
				"    }\n" +
				"    return false\n" +
				"}\n",
		},
		{
			name: "with_attrs_unit_closures_empty_decls",
			input: "module test.misc\n\n" +
				"pub struct Empty {}\n\n" +
				"pub enum Never {}\n\n" +
				"pub effect EmptyEff {}\n\n" +
				"pub interface EmptyIface {}\n\n" +
				"impl EmptyIface for Empty {}\n\n" +
				"actor EmptyActor() {}\n\n" +
				"pub fn apply(f: fn(Int32, Int32) -> Int32 effects {}) -> Int32 {\n" +
				"    let empty: List<Int32> = []\n" +
				"    let u = ()\n" +
				"    let f0 = () => 1\n" +
				"    let f1 = (x) => x + 1\n" +
				"    let f2 = (x: Int32, y: Int32) => x + y\n" +
				"    @why(\"override clock for deterministic execution\")\n" +
				"    with { Clock: c } {\n" +
				"        let v = @why(\"nested override\")\n" +
				"        with { Db: d } {\n" +
				"            f(f0(), f1(f2(1, 2)))\n" +
				"        }\n" +
				"        return v\n" +
				"    }\n" +
				"}\n",
			expected: "module test.misc\n\n" +
				"pub struct Empty {}\n\n" +
				"pub enum Never {}\n\n" +
				"pub effect EmptyEff {}\n\n" +
				"pub interface EmptyIface {}\n\n" +
				"impl EmptyIface for Empty {}\n\n" +
				"actor EmptyActor() {}\n\n" +
				"pub fn apply(f: fn(Int32, Int32) -> Int32 effects {}) -> Int32 {\n" +
				"    let empty: List<Int32> = []\n" +
				"    let u = ()\n" +
				"    let f0 = () => 1\n" +
				"    let f1 = (x) => x + 1\n" +
				"    let f2 = (x: Int32, y: Int32) => x + y\n" +
				"    @why(\"override clock for deterministic execution\")\n" +
				"    with { Clock: c } {\n" +
				"        let v = @why(\"nested override\")\n" +
				"        with { Db: d } {\n" +
				"            f(f0(), f1(f2(1, 2)))\n" +
				"        }\n" +
				"        return v\n" +
				"    }\n" +
				"}\n",
		},
		{
			name: "else_if_and_negative_patterns_and_bare_return",
			input: "module test.control\n\n" +
				"pub fn classify(n: Int32) -> String {\n" +
				"    if n < 0 {\n" +
				"        return \"neg\"\n" +
				"    } else if n == 0 {\n" +
				"        return \"zero\"\n" +
				"    } else {\n" +
				"        return match n {\n" +
				"            -1 | 0 => \"edge\",\n" +
				"            1 => \"one\",\n" +
				"            _ => \"many\",\n" +
				"        }\n" +
				"    }\n" +
				"}\n\n" +
				"pub fn earlyReturn(flag: Bool) {\n" +
				"    if flag {\n" +
				"        return\n" +
				"    }\n" +
				"    match flag {\n" +
				"        true => return,\n" +
				"        false => (),\n" +
				"    }\n" +
				"}\n",
			expected: "module test.control\n\n" +
				"pub fn classify(n: Int32) -> String {\n" +
				"    if n < 0 {\n" +
				"        return \"neg\"\n" +
				"    } else if n == 0 {\n" +
				"        return \"zero\"\n" +
				"    } else {\n" +
				"        return match n {\n" +
				"            -1 | 0 => \"edge\",\n" +
				"            1 => \"one\",\n" +
				"            _ => \"many\",\n" +
				"        }\n" +
				"    }\n" +
				"}\n\n" +
				"pub fn earlyReturn(flag: Bool) {\n" +
				"    if flag {\n" +
				"        return\n" +
				"    }\n" +
				"    match flag {\n" +
				"        true => return,\n" +
				"        false => (),\n" +
				"    }\n" +
				"}\n",
		},
		{
			name: "multiline_chained_await_and_long_list_and_four_field_struct",
			input: "module test.wrapping\n\n" +
				"pub fn run() -> Result<Int32, String>\n" +
				"    effects { Db, suspends }\n" +
				"{\n" +
				"    let xs = [\"alpha-long-item-1\", \"beta-long-item-2\", \"gamma-long-item-3\", \"delta-long-item-4\", \"epsilon-long-item-5\"]\n" +
				"    let rec = Record { a: 1, b: 2, c: 3, d: 4 }\n" +
				"    return Db.fetch(first: 1, second: 2, third: 3, fourth: 4).await.process(rec, xs).await\n" +
				"}\n",
			expected: "module test.wrapping\n\n" +
				"pub fn run() -> Result<Int32, String>\n" +
				"    effects { Db, suspends }\n" +
				"{\n" +
				"    let xs = [\n" +
				"        \"alpha-long-item-1\",\n" +
				"        \"beta-long-item-2\",\n" +
				"        \"gamma-long-item-3\",\n" +
				"        \"delta-long-item-4\",\n" +
				"        \"epsilon-long-item-5\",\n" +
				"    ]\n" +
				"    let rec = Record {\n" +
				"        a: 1,\n" +
				"        b: 2,\n" +
				"        c: 3,\n" +
				"        d: 4,\n" +
				"    }\n" +
				"    return Db.fetch(\n" +
				"        first: 1,\n" +
				"        second: 2,\n" +
				"        third: 3,\n" +
				"        fourth: 4,\n" +
				"    ).await.process(rec, xs).await\n" +
				"}\n",
		},
		{
			name: "generic_multi_bounds_and_multiline_doc_verbatim",
			input: "@doc(\"\"\"\nLine 1\n  Indented line 2\n\"\"\")\n" +
				"module test.bounds\n\n" +
				"pub fn combine<T: Codec<T> + Eq<T>>(a: T, b: T) -> Bool {\n" +
				"    return a == b\n" +
				"}\n",
			expected: "@doc(\"\"\"\nLine 1\n  Indented line 2\n\"\"\")\n" +
				"module test.bounds\n\n" +
				"pub fn combine<T: Codec<T> + Eq<T>>(a: T, b: T) -> Bool {\n" +
				"    return a == b\n" +
				"}\n",
		},
		{
			name: "negative_float_pattern_and_variant_empty_parens",
			input: "module test.patterns\n\n" +
				"pub fn f(x: Float64) -> Int32 {\n" +
				"    return match x {\n" +
				"        -1.5 => 1,\n" +
				"        0.0 => 2,\n" +
				"        _ => 3,\n" +
				"    }\n" +
				"}\n\n" +
				"pub fn g(v: Kind) -> Int32 {\n" +
				"    return match v {\n" +
				"        Kind.Empty() => 0,\n" +
				"        Kind.Bare => 1,\n" +
				"    }\n" +
				"}\n",
			expected: "module test.patterns\n\n" +
				"pub fn f(x: Float64) -> Int32 {\n" +
				"    return match x {\n" +
				"        -1.5 => 1,\n" +
				"        0.0 => 2,\n" +
				"        _ => 3,\n" +
				"    }\n" +
				"}\n\n" +
				"pub fn g(v: Kind) -> Int32 {\n" +
				"    return match v {\n" +
				"        Kind.Empty() => 0,\n" +
				"        Kind.Bare => 1,\n" +
				"    }\n" +
				"}\n",
		},
		{
			name: "paren_fn_return_type_vs_decl_effects",
			input: "module test.parentype\n\n" +
				"pub fn f() -> (fn(Int32) -> Int32 effects { Db }) {\n" +
				"    return (x: Int32) => x + 1\n" +
				"}\n\n" +
				"pub fn g() -> fn(Int32) -> Int32 effects { Db } {\n" +
				"    return (x: Int32) => x + 1\n" +
				"}\n",
			expected: "module test.parentype\n\n" +
				"pub fn f() -> (fn(Int32) -> Int32 effects { Db }) {\n" +
				"    return (x: Int32) => x + 1\n" +
				"}\n\n" +
				"pub fn g() -> fn(Int32) -> Int32\n" +
				"    effects { Db }\n" +
				"{\n" +
				"    return (x: Int32) => x + 1\n" +
				"}\n",
		},
		{
			name: "multiline_requires_and_quantifier_closure_domain",
			input: "module test.contracts\n\n" +
				"pub fn check(a: Bool, b: Bool, xs: List<Int32>) -> Bool\n" +
				"    requires (a\n" +
				" || b)\n" +
				"    ensures forall x in xs.map((y) => y + 1) => x > 0\n" +
				"{\n" +
				"    return a || b\n" +
				"}\n",
			expected: "module test.contracts\n\n" +
				"pub fn check(a: Bool, b: Bool, xs: List<Int32>) -> Bool\n" +
				"    requires (a || b)\n" +
				"    ensures forall x in xs.map((y) => y + 1) => x > 0\n" +
				"{\n" +
				"    return a || b\n" +
				"}\n",
		},
		{
			name: "struct_contextual_pub_field_names",
			input: "module test.pubfields\n\n" +
				"struct S { pub: Bool }\n\n" +
				"struct S2 { pub pub: Bool }\n",
			expected: "module test.pubfields\n\n" +
				"struct S {\n" +
				"    pub: Bool,\n" +
				"}\n\n" +
				"struct S2 {\n" +
				"    pub pub: Bool,\n" +
				"}\n",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			ast1, diags1 := Parse(tc.name+".sheer", tc.input)
			if len(diags1) != 0 {
				t.Fatalf("input parse failed with diagnostics: %v", diags1)
			}

			out1, fmtDiags := FormatSource(tc.name+".sheer", tc.input)
			if len(fmtDiags) != 0 {
				t.Fatalf("FormatSource returned unexpected diagnostics: %v", fmtDiags)
			}
			if out1 != tc.expected {
				t.Fatalf("formatted output mismatch:\n--- got ---\n%s\n--- want ---\n%s", out1, tc.expected)
			}

			ast2, diags2 := Parse(tc.name+".sheer", out1)
			if len(diags2) != 0 {
				t.Fatalf("re-parse failed with diagnostics: %v\n--- formatted ---\n%s", diags2, out1)
			}

			out2 := Format(ast2)
			if out2 != out1 {
				t.Fatalf("not idempotent:\n--- pass 1 ---\n%s\n--- pass 2 ---\n%s", out1, out2)
			}

			assertASTEqual(t, ast1, ast2)
		})
	}
}

func TestFormatAssertStmtPreservesAssertNode(t *testing.T) {
	input := "module test.asserts\n\n" +
		"pub fn verify(a: Int32, b: Int32, xs: List<Int32>) {\n" +
		"    assert (a + b) * 2 > 0\n" +
		"    assert [1, 2] == xs\n" +
		"}\n"

	ast1, diags1 := Parse("asserts.sheer", input)
	if len(diags1) != 0 {
		t.Fatalf("parse failed: %v", diags1)
	}

	out1 := Format(ast1)
	if out1 != input {
		t.Fatalf("formatted output mismatch:\n--- got ---\n%s\n--- want ---\n%s", out1, input)
	}
	if !strings.Contains(out1, "assert (a + b) * 2 > 0") {
		t.Fatalf("expected space after assert before '(', got:\n%s", out1)
	}
	if !strings.Contains(out1, "assert [1, 2] == xs") {
		t.Fatalf("expected space after assert before '[', got:\n%s", out1)
	}

	ast2, diags2 := Parse("asserts.sheer", out1)
	if len(diags2) != 0 {
		t.Fatalf("re-parse failed: %v", diags2)
	}
	if out2 := Format(ast2); out2 != out1 {
		t.Fatalf("not idempotent:\n--- pass 1 ---\n%s\n--- pass 2 ---\n%s", out1, out2)
	}

	fn, ok := ast2.Decls[0].(*FnDecl)
	if !ok || fn.Body == nil || len(fn.Body.Stmts) != 2 {
		t.Fatalf("expected 2 statements in verify body, got %#v", ast2.Decls)
	}
	for i, stmt := range fn.Body.Stmts {
		if _, ok := stmt.(*AssertStmt); !ok {
			t.Fatalf("stmt[%d] re-parsed as %T, want *AssertStmt", i, stmt)
		}
	}
	assertASTEqual(t, ast1, ast2)
}

func TestFormatDeepNestingLinearTime(t *testing.T) {
	const budget = 200 * time.Millisecond

	checkLinear := func(t *testing.T, name string, expr string) {
		t.Helper()
		src := "module test.perf\n\npub fn run(y: Int32) {\n    let x = " + expr + "\n}\n"

		ast1, diags1 := Parse(name+".sheer", src)
		if len(diags1) != 0 {
			t.Fatalf("initial parse failed: %v", diags1)
		}

		start1 := time.Now()
		out1 := Format(ast1)
		elapsed1 := time.Since(start1)
		if elapsed1 >= budget {
			t.Fatalf("pass 1 formatting took %v (budget %v)", elapsed1, budget)
		}

		ast2, diags2 := Parse(name+".sheer", out1)
		if len(diags2) != 0 {
			t.Fatalf("re-parse failed: %v", diags2)
		}

		start2 := time.Now()
		out2 := Format(ast2)
		elapsed2 := time.Since(start2)
		if elapsed2 >= budget {
			t.Fatalf("pass 2 formatting took %v (budget %v)", elapsed2, budget)
		}

		if out1 != out2 {
			t.Fatalf("formatter is not idempotent for %s", name)
		}
		assertASTEqual(t, ast1, ast2)
		t.Logf("%s: pass1=%v pass2=%v outputBytes=%d", name, elapsed1, elapsed2, len(out1))
	}

	t.Run("nested_calls_closure_depth_50", func(t *testing.T) {
		const depth = 50
		expr := strings.Repeat("g(", depth) + "() => { h() }" + strings.Repeat(")", depth)
		checkLinear(t, "calls_depth_50", expr)
	})

	t.Run("nested_call_struct_match_depth_30", func(t *testing.T) {
		const depth = 30
		expr := strings.Repeat("g(P { a: ", depth) + "match y { _ => 1 }" + strings.Repeat(" })", depth)
		checkLinear(t, "struct_match_depth_30", expr)
	})

	t.Run("nested_if_depth_40", func(t *testing.T) {
		const depth = 40
		expr := "true"
		for i := 0; i < depth; i++ {
			expr = "if (" + expr + ") { 1 } else { 2 }"
		}
		checkLinear(t, "if_depth_40", expr)
	})

	t.Run("nested_with_depth_40", func(t *testing.T) {
		const depth = 40
		expr := "h"
		for i := 0; i < depth; i++ {
			expr = "with { E: " + expr + " } {}"
		}
		checkLinear(t, "with_depth_40", expr)
	})

	t.Run("nested_list_depth_40", func(t *testing.T) {
		const depth = 40
		expr := strings.Repeat("[", depth) + "1" + strings.Repeat("]", depth)
		checkLinear(t, "list_depth_40", expr)
	})

	t.Run("nested_mixed_if_with_list_depth_40", func(t *testing.T) {
		const depth = 40
		expr := "1"
		for i := 0; i < depth; i++ {
			switch i % 3 {
			case 0:
				expr = "[" + expr + "]"
			case 1:
				expr = "with { E: " + expr + " } {}"
			case 2:
				expr = "if (" + expr + ") { 1 } else { 2 }"
			}
		}
		checkLinear(t, "mixed_if_with_list_depth_40", expr)
	})
}

func TestFormatNilFile(t *testing.T) {
	if got := Format(nil); got != "" {
		t.Fatalf("Format(nil) = %q, want empty string", got)
	}
}

func TestFormatSourceErrorCases(t *testing.T) {
	t.Run("syntax_error", func(t *testing.T) {
		out, diags := FormatSource("broken.sheer", "module a.b\n\npub fn broken( {\n")
		if out != "" {
			t.Fatalf("expected empty output on syntax error, got %q", out)
		}
		if !HasErrors(diags) {
			t.Fatalf("expected error diagnostics, got %v", diags)
		}
	})

	t.Run("forbidden_comment", func(t *testing.T) {
		out, diags := FormatSource("comment.sheer", "// bad\nmodule a.b\n")
		if out != "" {
			t.Fatalf("expected empty output on lex error, got %q", out)
		}
		if !HasErrors(diags) {
			t.Fatalf("expected error diagnostics, got %v", diags)
		}
		found := false
		for _, d := range diags {
			if d.Code == "SHR-LEX-COMMENT-001" {
				found = true
				break
			}
		}
		if !found {
			t.Fatalf("expected SHR-LEX-COMMENT-001 in diagnostics, got %v", diags)
		}
	})
}

// -----------------------------------------------------------------------------
// Deep Structural AST Equality Helper (ignores Span)
// -----------------------------------------------------------------------------

func assertASTEqual(t *testing.T, a, b *File) {
	t.Helper()
	if (a == nil) != (b == nil) {
		t.Fatalf("File nil mismatch: %v vs %v", a == nil, b == nil)
	}
	if a == nil {
		return
	}
	assertModuleEqual(t, a.Module, b.Module)
	assertSliceLen(t, "Imports", len(a.Imports), len(b.Imports))
	for i := range a.Imports {
		assertImportEqual(t, fmt.Sprintf("Imports[%d]", i), a.Imports[i], b.Imports[i])
	}
	assertSliceLen(t, "Decls", len(a.Decls), len(b.Decls))
	for i := range a.Decls {
		assertDeclEqual(t, fmt.Sprintf("Decls[%d]", i), a.Decls[i], b.Decls[i])
	}
}

func assertSliceLen(t *testing.T, ctx string, la, lb int) {
	t.Helper()
	if la != lb {
		t.Fatalf("%s: length mismatch %d vs %d", ctx, la, lb)
	}
}

func assertStringsEqual(t *testing.T, ctx string, a, b []string) {
	t.Helper()
	if !reflect.DeepEqual(a, b) {
		t.Fatalf("%s: string slice mismatch %v vs %v", ctx, a, b)
	}
}

func assertAttrsEqual(t *testing.T, ctx string, a, b []*Attr) {
	t.Helper()
	assertSliceLen(t, ctx+".Attrs", len(a), len(b))
	for i := range a {
		ac := fmt.Sprintf("%s.Attrs[%d]", ctx, i)
		if a[i].Name != b[i].Name || a[i].HasParens != b[i].HasParens {
			t.Fatalf("%s: mismatch (%q, %v) vs (%q, %v)", ac, a[i].Name, a[i].HasParens, b[i].Name, b[i].HasParens)
		}
		assertSliceLen(t, ac+".Args", len(a[i].Args), len(b[i].Args))
		for j := range a[i].Args {
			assertExprEqual(t, fmt.Sprintf("%s.Args[%d]", ac, j), a[i].Args[j], b[i].Args[j])
		}
	}
}

func assertModuleEqual(t *testing.T, a, b *ModuleDecl) {
	t.Helper()
	if (a == nil) != (b == nil) {
		t.Fatalf("Module nil mismatch: %v vs %v", a == nil, b == nil)
	}
	if a == nil {
		return
	}
	assertAttrsEqual(t, "Module", a.Attrs, b.Attrs)
	assertStringsEqual(t, "Module.Path", a.Path, b.Path)
}

func assertImportEqual(t *testing.T, ctx string, a, b *ImportDecl) {
	t.Helper()
	assertStringsEqual(t, ctx+".Path", a.Path, b.Path)
	if a.Alias != b.Alias {
		t.Fatalf("%s.Alias: %q vs %q", ctx, a.Alias, b.Alias)
	}
	if (a.Items == nil) != (b.Items == nil) {
		t.Fatalf("%s.Items nilness mismatch: %v vs %v", ctx, a.Items == nil, b.Items == nil)
	}
	assertSliceLen(t, ctx+".Items", len(a.Items), len(b.Items))
	for i := range a.Items {
		if a.Items[i].Name != b.Items[i].Name || a.Items[i].Alias != b.Items[i].Alias {
			t.Fatalf("%s.Items[%d]: (%q, %q) vs (%q, %q)", ctx, i, a.Items[i].Name, a.Items[i].Alias, b.Items[i].Name, b.Items[i].Alias)
		}
	}
}

func assertTypeParamsEqual(t *testing.T, ctx string, a, b []*TypeParam) {
	t.Helper()
	assertSliceLen(t, ctx+".TypeParams", len(a), len(b))
	for i := range a {
		tc := fmt.Sprintf("%s.TypeParams[%d]", ctx, i)
		if a[i].Name != b[i].Name || a[i].IsEffectRow != b[i].IsEffectRow {
			t.Fatalf("%s: mismatch (%q, %v) vs (%q, %v)", tc, a[i].Name, a[i].IsEffectRow, b[i].Name, b[i].IsEffectRow)
		}
		assertSliceLen(t, tc+".Bounds", len(a[i].Bounds), len(b[i].Bounds))
		for j := range a[i].Bounds {
			assertTypeEqual(t, fmt.Sprintf("%s.Bounds[%d]", tc, j), a[i].Bounds[j], b[i].Bounds[j])
		}
	}
}

func assertParamsEqual(t *testing.T, ctx string, a, b []*Param) {
	t.Helper()
	assertSliceLen(t, ctx+".Params", len(a), len(b))
	for i := range a {
		pc := fmt.Sprintf("%s.Params[%d]", ctx, i)
		if a[i].Name != b[i].Name || a[i].IsSelf != b[i].IsSelf || a[i].Mutable != b[i].Mutable || a[i].MutBeforeName != b[i].MutBeforeName {
			t.Fatalf("%s: mismatch (%q, self=%v, mut=%v, mutBefore=%v) vs (%q, self=%v, mut=%v, mutBefore=%v)",
				pc, a[i].Name, a[i].IsSelf, a[i].Mutable, a[i].MutBeforeName,
				b[i].Name, b[i].IsSelf, b[i].Mutable, b[i].MutBeforeName)
		}
		assertTypeEqual(t, pc+".Type", a[i].Type, b[i].Type)
	}
}

func assertEffectClauseEqual(t *testing.T, ctx string, a, b *EffectClause) {
	t.Helper()
	if (a == nil) != (b == nil) {
		t.Fatalf("%s.Effects nil mismatch: %v vs %v", ctx, a == nil, b == nil)
	}
	if a == nil {
		return
	}
	assertSliceLen(t, ctx+".Effects.Items", len(a.Items), len(b.Items))
	for i := range a.Items {
		ic := fmt.Sprintf("%s.Effects.Items[%d]", ctx, i)
		if a.Items[i].Kind != b.Items[i].Kind || a.Items[i].UsesParam != b.Items[i].UsesParam {
			t.Fatalf("%s: mismatch (%v, %q) vs (%v, %q)", ic, a.Items[i].Kind, a.Items[i].UsesParam, b.Items[i].Kind, b.Items[i].UsesParam)
		}
		assertStringsEqual(t, ic+".Path", a.Items[i].Path, b.Items[i].Path)
	}
}

func assertContractsEqual(t *testing.T, ctx string, a, b []*ContractClause) {
	t.Helper()
	assertSliceLen(t, ctx+".Contracts", len(a), len(b))
	for i := range a {
		cc := fmt.Sprintf("%s.Contracts[%d]", ctx, i)
		if a[i].Kind != b[i].Kind {
			t.Fatalf("%s.Kind: %v vs %v", cc, a[i].Kind, b[i].Kind)
		}
		assertExprEqual(t, cc+".Expr", a[i].Expr, b[i].Expr)
	}
}

func assertDeclEqual(t *testing.T, ctx string, a, b Decl) {
	t.Helper()
	if reflect.TypeOf(a) != reflect.TypeOf(b) {
		t.Fatalf("%s: decl type mismatch %T vs %T", ctx, a, b)
	}
	switch da := a.(type) {
	case *StructDecl:
		db := b.(*StructDecl)
		assertAttrsEqual(t, ctx, da.Attrs, db.Attrs)
		if da.Pub != db.Pub || da.Name != db.Name {
			t.Fatalf("%s: struct header mismatch (%v, %q) vs (%v, %q)", ctx, da.Pub, da.Name, db.Pub, db.Name)
		}
		assertTypeParamsEqual(t, ctx, da.TypeParams, db.TypeParams)
		assertSliceLen(t, ctx+".Fields", len(da.Fields), len(db.Fields))
		for i := range da.Fields {
			fc := fmt.Sprintf("%s.Fields[%d]", ctx, i)
			assertAttrsEqual(t, fc, da.Fields[i].Attrs, db.Fields[i].Attrs)
			if da.Fields[i].Pub != db.Fields[i].Pub || da.Fields[i].Name != db.Fields[i].Name {
				t.Fatalf("%s: field mismatch", fc)
			}
			assertTypeEqual(t, fc+".Type", da.Fields[i].Type, db.Fields[i].Type)
		}
	case *EnumDecl:
		db := b.(*EnumDecl)
		assertAttrsEqual(t, ctx, da.Attrs, db.Attrs)
		if da.Pub != db.Pub || da.Name != db.Name {
			t.Fatalf("%s: enum header mismatch", ctx)
		}
		assertTypeParamsEqual(t, ctx, da.TypeParams, db.TypeParams)
		assertSliceLen(t, ctx+".Variants", len(da.Variants), len(db.Variants))
		for i := range da.Variants {
			vc := fmt.Sprintf("%s.Variants[%d]", ctx, i)
			assertAttrsEqual(t, vc, da.Variants[i].Attrs, db.Variants[i].Attrs)
			if da.Variants[i].Name != db.Variants[i].Name {
				t.Fatalf("%s: variant name mismatch %q vs %q", vc, da.Variants[i].Name, db.Variants[i].Name)
			}
			assertSliceLen(t, vc+".Payload", len(da.Variants[i].Payload), len(db.Variants[i].Payload))
			for j := range da.Variants[i].Payload {
				assertTypeEqual(t, fmt.Sprintf("%s.Payload[%d]", vc, j), da.Variants[i].Payload[j], db.Variants[i].Payload[j])
			}
		}
	case *TypeDecl:
		db := b.(*TypeDecl)
		assertAttrsEqual(t, ctx, da.Attrs, db.Attrs)
		if da.Pub != db.Pub || da.Name != db.Name {
			t.Fatalf("%s: type header mismatch", ctx)
		}
		assertTypeParamsEqual(t, ctx, da.TypeParams, db.TypeParams)
		assertTypeEqual(t, ctx+".Inner", da.Inner, db.Inner)
		assertExprEqual(t, ctx+".Where", da.Where, db.Where)
	case *ConstDecl:
		db := b.(*ConstDecl)
		assertAttrsEqual(t, ctx, da.Attrs, db.Attrs)
		if da.Pub != db.Pub || da.Name != db.Name {
			t.Fatalf("%s: const header mismatch", ctx)
		}
		assertTypeEqual(t, ctx+".Type", da.Type, db.Type)
		assertExprEqual(t, ctx+".Value", da.Value, db.Value)
	case *EffectDecl:
		db := b.(*EffectDecl)
		assertAttrsEqual(t, ctx, da.Attrs, db.Attrs)
		if da.Pub != db.Pub || da.Name != db.Name {
			t.Fatalf("%s: effect header mismatch", ctx)
		}
		assertSliceLen(t, ctx+".Ops", len(da.Ops), len(db.Ops))
		for i := range da.Ops {
			assertFnDeclEqual(t, fmt.Sprintf("%s.Ops[%d]", ctx, i), da.Ops[i], db.Ops[i])
		}
	case *InterfaceDecl:
		db := b.(*InterfaceDecl)
		assertAttrsEqual(t, ctx, da.Attrs, db.Attrs)
		if da.Pub != db.Pub || da.Name != db.Name {
			t.Fatalf("%s: interface header mismatch", ctx)
		}
		assertTypeParamsEqual(t, ctx, da.TypeParams, db.TypeParams)
		assertSliceLen(t, ctx+".Methods", len(da.Methods), len(db.Methods))
		for i := range da.Methods {
			assertFnDeclEqual(t, fmt.Sprintf("%s.Methods[%d]", ctx, i), da.Methods[i], db.Methods[i])
		}
	case *ImplDecl:
		db := b.(*ImplDecl)
		assertAttrsEqual(t, ctx, da.Attrs, db.Attrs)
		if da.Pub != db.Pub {
			t.Fatalf("%s: impl pub mismatch", ctx)
		}
		assertTypeEqual(t, ctx+".Target", da.Target, db.Target)
		assertTypeEqual(t, ctx+".ForType", da.ForType, db.ForType)
		assertEffectClauseEqual(t, ctx, da.Effects, db.Effects)
		assertSliceLen(t, ctx+".Methods", len(da.Methods), len(db.Methods))
		for i := range da.Methods {
			assertFnDeclEqual(t, fmt.Sprintf("%s.Methods[%d]", ctx, i), da.Methods[i], db.Methods[i])
		}
	case *ActorDecl:
		db := b.(*ActorDecl)
		assertAttrsEqual(t, ctx, da.Attrs, db.Attrs)
		if da.Pub != db.Pub || da.Name != db.Name {
			t.Fatalf("%s: actor header mismatch", ctx)
		}
		assertTypeParamsEqual(t, ctx, da.TypeParams, db.TypeParams)
		assertParamsEqual(t, ctx, da.Params, db.Params)
		assertContractsEqual(t, ctx+".Requires", da.Requires, db.Requires)
		assertSliceLen(t, ctx+".States", len(da.States), len(db.States))
		for i := range da.States {
			sc := fmt.Sprintf("%s.States[%d]", ctx, i)
			assertAttrsEqual(t, sc, da.States[i].Attrs, db.States[i].Attrs)
			if da.States[i].Name != db.States[i].Name {
				t.Fatalf("%s.Name: %q vs %q", sc, da.States[i].Name, db.States[i].Name)
			}
			assertTypeEqual(t, sc+".Type", da.States[i].Type, db.States[i].Type)
			assertExprEqual(t, sc+".Init", da.States[i].Init, db.States[i].Init)
		}
		assertContractsEqual(t, ctx+".Invariants", da.Invariants, db.Invariants)
		assertSliceLen(t, ctx+".Methods", len(da.Methods), len(db.Methods))
		for i := range da.Methods {
			assertFnDeclEqual(t, fmt.Sprintf("%s.Methods[%d]", ctx, i), da.Methods[i], db.Methods[i])
		}
	case *FnDecl:
		assertFnDeclEqual(t, ctx, da, b.(*FnDecl))
	default:
		t.Fatalf("%s: unhandled decl type %T", ctx, a)
	}
}

func assertFnDeclEqual(t *testing.T, ctx string, a, b *FnDecl) {
	t.Helper()
	assertAttrsEqual(t, ctx, a.Attrs, b.Attrs)
	if a.Pub != b.Pub || a.ReceiverType != b.ReceiverType || a.Name != b.Name {
		t.Fatalf("%s: fn header mismatch (%v, %q, %q) vs (%v, %q, %q)",
			ctx, a.Pub, a.ReceiverType, a.Name, b.Pub, b.ReceiverType, b.Name)
	}
	assertTypeParamsEqual(t, ctx, a.TypeParams, b.TypeParams)
	assertParamsEqual(t, ctx, a.Params, b.Params)
	assertTypeEqual(t, ctx+".ReturnType", a.ReturnType, b.ReturnType)
	assertContractsEqual(t, ctx, a.Contracts, b.Contracts)
	assertEffectClauseEqual(t, ctx, a.Effects, b.Effects)
	assertBlockEqual(t, ctx+".Body", a.Body, b.Body)
}

func assertTypeEqual(t *testing.T, ctx string, a, b TypeExpr) {
	t.Helper()
	if (a == nil) != (b == nil) {
		t.Fatalf("%s: type nil mismatch %v vs %v", ctx, a == nil, b == nil)
	}
	if a == nil {
		return
	}
	if reflect.TypeOf(a) != reflect.TypeOf(b) {
		t.Fatalf("%s: type kind mismatch %T vs %T", ctx, a, b)
	}
	switch ta := a.(type) {
	case *NamedType:
		tb := b.(*NamedType)
		assertStringsEqual(t, ctx+".Path", ta.Path, tb.Path)
		assertSliceLen(t, ctx+".TypeArgs", len(ta.TypeArgs), len(tb.TypeArgs))
		for i := range ta.TypeArgs {
			assertTypeEqual(t, fmt.Sprintf("%s.TypeArgs[%d]", ctx, i), ta.TypeArgs[i], tb.TypeArgs[i])
		}
	case *FnType:
		tb := b.(*FnType)
		assertSliceLen(t, ctx+".Params", len(ta.Params), len(tb.Params))
		for i := range ta.Params {
			assertTypeEqual(t, fmt.Sprintf("%s.Params[%d]", ctx, i), ta.Params[i], tb.Params[i])
		}
		assertTypeEqual(t, ctx+".ReturnType", ta.ReturnType, tb.ReturnType)
		assertEffectClauseEqual(t, ctx, ta.Effects, tb.Effects)
	case *ParenType:
		tb := b.(*ParenType)
		assertTypeEqual(t, ctx+".Inner", ta.Inner, tb.Inner)
	default:
		t.Fatalf("%s: unhandled TypeExpr %T", ctx, a)
	}
}

func assertBlockEqual(t *testing.T, ctx string, a, b *BlockExpr) {
	t.Helper()
	if (a == nil) != (b == nil) {
		t.Fatalf("%s: block nil mismatch %v vs %v", ctx, a == nil, b == nil)
	}
	if a == nil {
		return
	}
	assertSliceLen(t, ctx+".Stmts", len(a.Stmts), len(b.Stmts))
	for i := range a.Stmts {
		assertStmtEqual(t, fmt.Sprintf("%s.Stmts[%d]", ctx, i), a.Stmts[i], b.Stmts[i])
	}
}

func assertStmtEqual(t *testing.T, ctx string, a, b Stmt) {
	t.Helper()
	if reflect.TypeOf(a) != reflect.TypeOf(b) {
		t.Fatalf("%s: stmt type mismatch %T vs %T", ctx, a, b)
	}
	switch sa := a.(type) {
	case *LetStmt:
		sb := b.(*LetStmt)
		if sa.Mutable != sb.Mutable || sa.BlankBefore != sb.BlankBefore {
			t.Fatalf("%s: let flags mismatch (%v, %v) vs (%v, %v)", ctx, sa.Mutable, sa.BlankBefore, sb.Mutable, sb.BlankBefore)
		}
		assertPatternEqual(t, ctx+".Pattern", sa.Pattern, sb.Pattern)
		assertTypeEqual(t, ctx+".Type", sa.Type, sb.Type)
		assertExprEqual(t, ctx+".Value", sa.Value, sb.Value)
	case *AssignStmt:
		sb := b.(*AssignStmt)
		if sa.Op != sb.Op || sa.BlankBefore != sb.BlankBefore {
			t.Fatalf("%s: assign flags mismatch", ctx)
		}
		assertExprEqual(t, ctx+".Target", sa.Target, sb.Target)
		assertExprEqual(t, ctx+".Value", sa.Value, sb.Value)
	case *ReturnStmt:
		sb := b.(*ReturnStmt)
		if sa.BlankBefore != sb.BlankBefore {
			t.Fatalf("%s: return BlankBefore mismatch", ctx)
		}
		assertExprEqual(t, ctx+".Value", sa.Value, sb.Value)
	case *WhileStmt:
		sb := b.(*WhileStmt)
		if sa.BlankBefore != sb.BlankBefore {
			t.Fatalf("%s: while BlankBefore mismatch", ctx)
		}
		assertExprEqual(t, ctx+".Cond", sa.Cond, sb.Cond)
		assertContractsEqual(t, ctx, sa.Contracts, sb.Contracts)
		assertBlockEqual(t, ctx+".Body", sa.Body, sb.Body)
	case *ForStmt:
		sb := b.(*ForStmt)
		if sa.Var != sb.Var || sa.BlankBefore != sb.BlankBefore {
			t.Fatalf("%s: for header mismatch", ctx)
		}
		assertExprEqual(t, ctx+".Iter", sa.Iter, sb.Iter)
		assertContractsEqual(t, ctx, sa.Contracts, sb.Contracts)
		assertBlockEqual(t, ctx+".Body", sa.Body, sb.Body)
	case *AssertStmt:
		sb := b.(*AssertStmt)
		if sa.BlankBefore != sb.BlankBefore {
			t.Fatalf("%s: assert BlankBefore mismatch", ctx)
		}
		assertExprEqual(t, ctx+".Expr", sa.Expr, sb.Expr)
	case *ExprStmt:
		sb := b.(*ExprStmt)
		if sa.BlankBefore != sb.BlankBefore {
			t.Fatalf("%s: expr stmt BlankBefore mismatch", ctx)
		}
		assertExprEqual(t, ctx+".Expr", sa.Expr, sb.Expr)
	default:
		t.Fatalf("%s: unhandled Stmt %T", ctx, a)
	}
}

func assertExprEqual(t *testing.T, ctx string, a, b Expr) {
	t.Helper()
	if (a == nil) != (b == nil) {
		t.Fatalf("%s: expr nil mismatch %v vs %v", ctx, a == nil, b == nil)
	}
	if a == nil {
		return
	}
	if reflect.TypeOf(a) != reflect.TypeOf(b) {
		t.Fatalf("%s: expr type mismatch %T vs %T", ctx, a, b)
	}
	switch ea := a.(type) {
	case *IdentExpr:
		eb := b.(*IdentExpr)
		if ea.Name != eb.Name {
			t.Fatalf("%s: ident %q vs %q", ctx, ea.Name, eb.Name)
		}
	case *SelfExpr:
	case *IntLit:
		eb := b.(*IntLit)
		if ea.Raw != eb.Raw {
			t.Fatalf("%s: int %q vs %q", ctx, ea.Raw, eb.Raw)
		}
	case *FloatLit:
		eb := b.(*FloatLit)
		if ea.Raw != eb.Raw {
			t.Fatalf("%s: float %q vs %q", ctx, ea.Raw, eb.Raw)
		}
	case *BoolLit:
		eb := b.(*BoolLit)
		if ea.Value != eb.Value {
			t.Fatalf("%s: bool %v vs %v", ctx, ea.Value, eb.Value)
		}
	case *StringLit:
		eb := b.(*StringLit)
		if ea.Raw != eb.Raw || ea.Multiline != eb.Multiline {
			t.Fatalf("%s: string (%q, %v) vs (%q, %v)", ctx, ea.Raw, ea.Multiline, eb.Raw, eb.Multiline)
		}
	case *UnitLit:
	case *ListLit:
		eb := b.(*ListLit)
		assertSliceLen(t, ctx+".Elements", len(ea.Elements), len(eb.Elements))
		for i := range ea.Elements {
			assertExprEqual(t, fmt.Sprintf("%s.Elements[%d]", ctx, i), ea.Elements[i], eb.Elements[i])
		}
	case *StructLit:
		eb := b.(*StructLit)
		assertStringsEqual(t, ctx+".TypePath", ea.TypePath, eb.TypePath)
		assertSliceLen(t, ctx+".Fields", len(ea.Fields), len(eb.Fields))
		for i := range ea.Fields {
			fc := fmt.Sprintf("%s.Fields[%d]", ctx, i)
			if ea.Fields[i].Name != eb.Fields[i].Name {
				t.Fatalf("%s.Name: %q vs %q", fc, ea.Fields[i].Name, eb.Fields[i].Name)
			}
			assertExprEqual(t, fc+".Value", ea.Fields[i].Value, eb.Fields[i].Value)
		}
	case *ParenExpr:
		eb := b.(*ParenExpr)
		assertExprEqual(t, ctx+".Inner", ea.Inner, eb.Inner)
	case *UnaryExpr:
		eb := b.(*UnaryExpr)
		if ea.Op != eb.Op {
			t.Fatalf("%s.Op: %v vs %v", ctx, ea.Op, eb.Op)
		}
		assertExprEqual(t, ctx+".Operand", ea.Operand, eb.Operand)
	case *BinaryExpr:
		eb := b.(*BinaryExpr)
		if ea.Op != eb.Op || ea.OpText != eb.OpText {
			t.Fatalf("%s.Op: (%v, %q) vs (%v, %q)", ctx, ea.Op, ea.OpText, eb.Op, eb.OpText)
		}
		assertExprEqual(t, ctx+".Left", ea.Left, eb.Left)
		assertExprEqual(t, ctx+".Right", ea.Right, eb.Right)
	case *RangeExpr:
		eb := b.(*RangeExpr)
		assertExprEqual(t, ctx+".Start", ea.Start, eb.Start)
		assertExprEqual(t, ctx+".End", ea.End, eb.End)
	case *CallExpr:
		eb := b.(*CallExpr)
		assertExprEqual(t, ctx+".Callee", ea.Callee, eb.Callee)
		assertSliceLen(t, ctx+".Args", len(ea.Args), len(eb.Args))
		for i := range ea.Args {
			ac := fmt.Sprintf("%s.Args[%d]", ctx, i)
			if ea.Args[i].Label != eb.Args[i].Label || ea.Args[i].Mutable != eb.Args[i].Mutable {
				t.Fatalf("%s: label/mut mismatch (%q, %v) vs (%q, %v)",
					ac, ea.Args[i].Label, ea.Args[i].Mutable, eb.Args[i].Label, eb.Args[i].Mutable)
			}
			assertExprEqual(t, ac+".Value", ea.Args[i].Value, eb.Args[i].Value)
		}
	case *FieldExpr:
		eb := b.(*FieldExpr)
		if ea.Field != eb.Field {
			t.Fatalf("%s.Field: %q vs %q", ctx, ea.Field, eb.Field)
		}
		assertExprEqual(t, ctx+".X", ea.X, eb.X)
	case *AwaitExpr:
		eb := b.(*AwaitExpr)
		assertExprEqual(t, ctx+".X", ea.X, eb.X)
	case *TryExpr:
		eb := b.(*TryExpr)
		assertExprEqual(t, ctx+".X", ea.X, eb.X)
	case *IndexExpr:
		eb := b.(*IndexExpr)
		assertExprEqual(t, ctx+".X", ea.X, eb.X)
		assertExprEqual(t, ctx+".Index", ea.Index, eb.Index)
	case *BlockExpr:
		assertBlockEqual(t, ctx, ea, b.(*BlockExpr))
	case *IfExpr:
		eb := b.(*IfExpr)
		assertExprEqual(t, ctx+".Cond", ea.Cond, eb.Cond)
		assertBlockEqual(t, ctx+".Then", ea.Then, eb.Then)
		assertExprEqual(t, ctx+".Else", ea.Else, eb.Else)
	case *MatchExpr:
		eb := b.(*MatchExpr)
		assertExprEqual(t, ctx+".Scrutinee", ea.Scrutinee, eb.Scrutinee)
		assertSliceLen(t, ctx+".Arms", len(ea.Arms), len(eb.Arms))
		for i := range ea.Arms {
			ac := fmt.Sprintf("%s.Arms[%d]", ctx, i)
			assertSliceLen(t, ac+".Patterns", len(ea.Arms[i].Patterns), len(eb.Arms[i].Patterns))
			for j := range ea.Arms[i].Patterns {
				assertPatternEqual(t, fmt.Sprintf("%s.Patterns[%d]", ac, j), ea.Arms[i].Patterns[j], eb.Arms[i].Patterns[j])
			}
			assertExprEqual(t, ac+".Body", ea.Arms[i].Body, eb.Arms[i].Body)
		}
	case *WithExpr:
		eb := b.(*WithExpr)
		assertAttrsEqual(t, ctx, ea.Attrs, eb.Attrs)
		assertSliceLen(t, ctx+".Bindings", len(ea.Bindings), len(eb.Bindings))
		for i := range ea.Bindings {
			bc := fmt.Sprintf("%s.Bindings[%d]", ctx, i)
			if ea.Bindings[i].Effect != eb.Bindings[i].Effect {
				t.Fatalf("%s.Effect: %q vs %q", bc, ea.Bindings[i].Effect, eb.Bindings[i].Effect)
			}
			assertExprEqual(t, bc+".Handler", ea.Bindings[i].Handler, eb.Bindings[i].Handler)
		}
		assertBlockEqual(t, ctx+".Body", ea.Body, eb.Body)
	case *TaskScopeExpr:
		assertBlockEqual(t, ctx+".Body", ea.Body, b.(*TaskScopeExpr).Body)
	case *SpawnExpr:
		assertBlockEqual(t, ctx+".Body", ea.Body, b.(*SpawnExpr).Body)
	case *ClosureExpr:
		eb := b.(*ClosureExpr)
		assertSliceLen(t, ctx+".Params", len(ea.Params), len(eb.Params))
		for i := range ea.Params {
			pc := fmt.Sprintf("%s.Params[%d]", ctx, i)
			if ea.Params[i].Name != eb.Params[i].Name {
				t.Fatalf("%s.Name: %q vs %q", pc, ea.Params[i].Name, eb.Params[i].Name)
			}
			assertTypeEqual(t, pc+".Type", ea.Params[i].Type, eb.Params[i].Type)
		}
		assertExprEqual(t, ctx+".Body", ea.Body, eb.Body)
	case *ReturnExpr:
		eb := b.(*ReturnExpr)
		assertExprEqual(t, ctx+".Value", ea.Value, eb.Value)
	case *QuantifierExpr:
		eb := b.(*QuantifierExpr)
		if ea.Kind != eb.Kind || ea.Var != eb.Var {
			t.Fatalf("%s: quantifier mismatch (%q, %q) vs (%q, %q)", ctx, ea.Kind, ea.Var, eb.Kind, eb.Var)
		}
		assertTypeEqual(t, ctx+".Type", ea.Type, eb.Type)
		assertExprEqual(t, ctx+".Domain", ea.Domain, eb.Domain)
		assertExprEqual(t, ctx+".Body", ea.Body, eb.Body)
	default:
		t.Fatalf("%s: unhandled Expr %T", ctx, a)
	}
}

func assertPatternEqual(t *testing.T, ctx string, a, b Pattern) {
	t.Helper()
	if (a == nil) != (b == nil) {
		t.Fatalf("%s: pattern nil mismatch %v vs %v", ctx, a == nil, b == nil)
	}
	if a == nil {
		return
	}
	if reflect.TypeOf(a) != reflect.TypeOf(b) {
		t.Fatalf("%s: pattern type mismatch %T vs %T", ctx, a, b)
	}
	switch pa := a.(type) {
	case *WildcardPattern:
	case *IdentPattern:
		pb := b.(*IdentPattern)
		if pa.Name != pb.Name {
			t.Fatalf("%s.Name: %q vs %q", ctx, pa.Name, pb.Name)
		}
	case *LiteralPattern:
		pb := b.(*LiteralPattern)
		if pa.Negated != pb.Negated {
			t.Fatalf("%s.Negated: %v vs %v", ctx, pa.Negated, pb.Negated)
		}
		assertExprEqual(t, ctx+".Literal", pa.Literal, pb.Literal)
	case *VariantPattern:
		pb := b.(*VariantPattern)
		assertStringsEqual(t, ctx+".Path", pa.Path, pb.Path)
		if pa.HasParens != pb.HasParens {
			t.Fatalf("%s.HasParens: %v vs %v", ctx, pa.HasParens, pb.HasParens)
		}
		assertSliceLen(t, ctx+".Args", len(pa.Args), len(pb.Args))
		for i := range pa.Args {
			assertPatternEqual(t, fmt.Sprintf("%s.Args[%d]", ctx, i), pa.Args[i], pb.Args[i])
		}
	default:
		t.Fatalf("%s: unhandled Pattern %T", ctx, a)
	}
}

func TestFormatHexBinaryAndUnicodeLiterals(t *testing.T) {
	input := "module test.literals\n\n" +
		"@doc(\"\"\"\nraw \\u{1f680} escape\n\"\"\")\n" +
		"pub const MASK: Int32 = 0xdead_beef\n\n" +
		"pub fn demo(x: Int32) -> String {\n" +
		"    let a = 0x00_ab_cd\n" +
		"    let b = 0b1010_0101\n" +
		"    let c = 1_000_000\n" +
		"    let d = -0x8000_0000\n" +
		"    let e = 0xff.bitAnd(0x0f)\n" +
		"    for i in 0x0..<0x1a {\n" +
		"        let s = \"\\u{41}\\u{1f680}\\u{0}\"\n" +
		"    }\n" +
		"    return match x {\n" +
		"        0xdead_beef | -0x0a => \"\\u{10ffff}\",\n" +
		"        0b0010_0100 => \"bin\",\n" +
		"        _ => \"other\",\n" +
		"    }\n" +
		"}\n"

	expected := "module test.literals\n\n" +
		"@doc(\"\"\"\nraw \\u{1f680} escape\n\"\"\")\n" +
		"pub const MASK: Int32 = 0xDEAD_BEEF\n\n" +
		"pub fn demo(x: Int32) -> String {\n" +
		"    let a = 0x00_AB_CD\n" +
		"    let b = 0b1010_0101\n" +
		"    let c = 1_000_000\n" +
		"    let d = -0x8000_0000\n" +
		"    let e = 0xFF.bitAnd(0x0F)\n" +
		"    for i in 0x0..<0x1A {\n" +
		"        let s = \"\\u{41}\\u{1f680}\\u{0}\"\n" +
		"    }\n" +
		"    return match x {\n" +
		"        0xDEAD_BEEF | -0x0A => \"\\u{10ffff}\",\n" +
		"        0b0010_0100 => \"bin\",\n" +
		"        _ => \"other\",\n" +
		"    }\n" +
		"}\n"

	out1, diags1 := FormatSource("literals.sheer", input)
	if len(diags1) != 0 {
		t.Fatalf("FormatSource pass 1 failed: %v", diags1)
	}
	if out1 != expected {
		t.Fatalf("formatted output mismatch:\n--- got ---\n%s\n--- want ---\n%s", out1, expected)
	}

	// Double-format idempotence check.
	ast2, diags2 := Parse("literals.sheer", out1)
	if len(diags2) != 0 {
		t.Fatalf("re-parse failed: %v", diags2)
	}
	out2 := Format(ast2)
	if out2 != out1 {
		t.Fatalf("formatter not idempotent:\n--- pass 1 ---\n%s\n--- pass 2 ---\n%s", out1, out2)
	}
	ast3, diags3 := Parse("literals.sheer", out2)
	if len(diags3) != 0 {
		t.Fatalf("third parse failed: %v", diags3)
	}
	assertASTEqual(t, ast2, ast3)
}
