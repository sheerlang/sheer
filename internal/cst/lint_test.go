package cst

import (
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

func lintHasDiagCode(diags []Diagnostic, code string) bool {
	for _, d := range diags {
		if d.Code == code {
			return true
		}
	}
	return false
}

func lintFormatDiags(diags []Diagnostic) string {
	var b strings.Builder
	for _, d := range diags {
		b.WriteString(d.String())
		b.WriteByte('\n')
	}
	return b.String()
}

func lintAssertNoParseErrors(t *testing.T, diags []Diagnostic) {
	t.Helper()
	for _, d := range diags {
		if strings.HasPrefix(d.Code, "SHR-PARSE-") || strings.HasPrefix(d.Code, "SHR-LEX-") {
			t.Fatalf("unexpected lex/parse diagnostic:\n%s", lintFormatDiags(diags))
		}
	}
}

func TestLintAllExamplesZeroDiagnostics(t *testing.T) {
	examplesRoot := filepath.Join("..", "..", "examples")
	var files []string
	err := filepath.WalkDir(examplesRoot, func(path string, d os.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if !d.IsDir() && strings.HasSuffix(path, ".sheer") {
			files = append(files, path)
		}
		return nil
	})
	if err != nil {
		t.Fatalf("failed to walk examples dir %s: %v", examplesRoot, err)
	}
	slices.Sort(files)
	if len(files) != 15 {
		t.Fatalf("expected 15 example .sheer files, found %d: %v", len(files), files)
	}

	for _, path := range files {
		rel, _ := filepath.Rel(examplesRoot, path)
		t.Run(rel, func(t *testing.T) {
			raw, err := os.ReadFile(path)
			if err != nil {
				t.Fatalf("read %s: %v", path, err)
			}
			file, diags := LintSource(path, string(raw))
			if file == nil {
				t.Fatalf("LintSource returned nil file for %s", path)
			}
			if len(diags) != 0 {
				t.Fatalf("expected 0 diagnostics for %s, got %d:\n%s", path, len(diags), lintFormatDiags(diags))
			}
		})
	}
}

func TestLintNilFile(t *testing.T) {
	if diags := Lint(nil); len(diags) != 0 {
		t.Fatalf("expected 0 diagnostics for Lint(nil), got %v", diags)
	}
}

func TestLintAttrUnknownAndRetired(t *testing.T) {
	cases := []struct {
		name        string
		src         string
		wantSubstr  string
	}{
		{
			name: "unknown attribute",
			src: `module test.attr
@foo
pub fn f() -> Int32 {
    return 1
}
`,
			wantSubstr: "unknown",
		},
		{
			name: "retired @approved attribute",
			src: `module test.attr
@approved
pub fn f() -> Int32 {
    return 1
}
`,
			wantSubstr: "retired",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			_, diags := LintSource("attr.sheer", tc.src)
			lintAssertNoParseErrors(t, diags)
			if !lintHasDiagCode(diags, "SHR-LINT-ATTR-001") {
				t.Fatalf("expected SHR-LINT-ATTR-001, got:\n%s", lintFormatDiags(diags))
			}
			found := false
			for _, d := range diags {
				if d.Code == "SHR-LINT-ATTR-001" && strings.Contains(strings.ToLower(d.Message), tc.wantSubstr) {
					found = true
				}
			}
			if !found {
				t.Fatalf("expected SHR-LINT-ATTR-001 message containing %q, got:\n%s", tc.wantSubstr, lintFormatDiags(diags))
			}
		})
	}
}

func TestLintAttrArgs(t *testing.T) {
	cases := []struct {
		name string
		src  string
	}{
		{
			name: "@doc missing parens",
			src: `module test.attr
@doc
pub fn f() {}
`,
		},
		{
			name: "@doc empty parens",
			src: `module test.attr
@doc()
pub fn f() {}
`,
		},
		{
			name: "@doc non-string arg",
			src: `module test.attr
@doc(123)
pub fn f() {}
`,
		},
		{
			name: "@doc empty string",
			src: `module test.attr
@doc("")
pub fn f() {}
`,
		},
		{
			name: "@why empty multiline string",
			src: "module test.attr\n@why(\"\"\"\"\"\")\npub fn f() {}\n",
		},
		{
			name: "@sensitive with arg",
			src: `module test.attr
@sensitive("x")
pub type Token(String)
`,
		},
		{
			name: "@exclusive with arg",
			src: `module test.attr
pub actor Counter() {
    state n: Int32 = 0
    @exclusive("y")
    pub fn inc(self) {
        self.n += 1
    }
}
`,
		},
		{
			name: "@sealed with empty parens",
			src: `module test.attr
@sealed()
pub effect Auth {
    fn check() -> Bool
}
`,
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			_, diags := LintSource("attr_args.sheer", tc.src)
			lintAssertNoParseErrors(t, diags)
			if !lintHasDiagCode(diags, "SHR-LINT-ATTR-002") {
				t.Fatalf("expected SHR-LINT-ATTR-002, got:\n%s", lintFormatDiags(diags))
			}
		})
	}
}

func TestLintAttrPlacement(t *testing.T) {
	invalidCases := []struct {
		name string
		src  string
	}{
		{
			name: "@sealed on struct",
			src: `module test.place
@sealed
pub struct Foo {
    pub x: Int32,
}
`,
		},
		{
			name: "@exclusive on top-level fn",
			src: `module test.place
@exclusive
pub fn f() {}
`,
		},
		{
			name: "@test on actor method",
			src: `module test.place
pub actor Counter() {
    state n: Int32 = 0
    @test
    pub fn check(self) {}
}
`,
		},
		{
			name: "@test on value method",
			src: `module test.place
pub struct Box {
    pub x: Int32,
}
@test
pub fn check(self: Box) {}
`,
		},
		{
			name: "@test on associated fn",
			src: `module test.place
pub struct Box {
    pub x: Int32,
}
@test
pub fn Box.make() -> Box {
    return Box { x: 1 }
}
`,
		},
		{
			name: "@sensitive on fn",
			src: `module test.place
@sensitive
pub fn secret() -> String {
    return "x"
}
`,
		},
		{
			name: "@idempotent on struct",
			src: `module test.place
@idempotent
pub struct Item {
    pub id: Int32,
}
`,
		},
		{
			name: "@doc on with expression",
			src: `module test.place
pub effect Clock {
    fn now() -> Int64
}
struct FixedClock {}
impl Clock for FixedClock {
    fn now(self) -> Int64 {
        return 0
    }
}
pub fn run() -> Int64 {
    return @doc("not allowed on with") with { Clock: FixedClock {} } {
        Clock.now()
    }
}
`,
		},
	}

	for _, tc := range invalidCases {
		t.Run(tc.name, func(t *testing.T) {
			_, diags := LintSource("attr_place.sheer", tc.src)
			lintAssertNoParseErrors(t, diags)
			if !lintHasDiagCode(diags, "SHR-LINT-ATTR-003") {
				t.Fatalf("expected SHR-LINT-ATTR-003, got:\n%s", lintFormatDiags(diags))
			}
		})
	}

	t.Run("@why valid on with expression", func(t *testing.T) {
		src := `module test.place
pub effect Clock {
    fn now() -> Int64
}
struct FixedClock {}
impl Clock for FixedClock {
    fn now(self) -> Int64 {
        return 0
    }
}
pub fn run() -> Int64 {
    return @why("override clock for replay") with { Clock: FixedClock {} } {
        Clock.now()
    }
}
`
		_, diags := LintSource("why_with.sheer", src)
		if len(diags) != 0 {
			t.Fatalf("expected 0 diagnostics for @why on with, got:\n%s", lintFormatDiags(diags))
		}
	})
}

func TestLintAttrDuplicate(t *testing.T) {
	cases := []struct {
		name string
		src  string
	}{
		{
			name: "duplicate @sealed",
			src: `module test.dup
@sealed
@sealed
pub effect Auth {
    fn ok() -> Bool
}
`,
		},
		{
			name: "duplicate @exclusive",
			src: `module test.dup
pub actor Counter() {
    state n: Int32 = 0
    @exclusive
    @exclusive
    pub fn inc(self) {
        self.n += 1
    }
}
`,
		},
		{
			name: "duplicate @sensitive",
			src: `module test.dup
@sensitive
@sensitive
pub type Token(String)
`,
		},
		{
			name: "duplicate @idempotent",
			src: `module test.dup
@idempotent
@idempotent
pub fn save() {}
`,
		},
		{
			name: "duplicate @test",
			src: `module test.dup
@test
@test
fn testOne() {}
`,
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			_, diags := LintSource("attr_dup.sheer", tc.src)
			lintAssertNoParseErrors(t, diags)
			if !lintHasDiagCode(diags, "SHR-LINT-ATTR-004") {
				t.Fatalf("expected SHR-LINT-ATTR-004, got:\n%s", lintFormatDiags(diags))
			}
		})
	}
}

func TestLintRetiredIdentifiers(t *testing.T) {
	cases := []struct {
		name string
		src  string
	}{
		{
			name: "Host in type position",
			src: `module test.retired
pub fn run(h: Host) {}
`,
		},
		{
			name: "unsafe in let binding",
			src: `module test.retired
pub fn run() -> Int32 {
    let unsafe = 1
    return unsafe
}
`,
		},
		{
			name: "move as fn name",
			src: `module test.retired
pub fn move() {}
`,
		},
		{
			name: "record as struct field",
			src: `module test.retired
pub struct Item {
    pub record: String,
}
`,
		},
		{
			name: "capability as param and expr",
			src: `module test.retired
pub fn useCap(capability: Int32) -> Int32 {
    return capability
}
`,
		},
		{
			name: "Unique in effect and field access",
			src: `module test.retired
pub struct Box {
    pub x: Int32,
}
pub fn run(b: Box) -> Int32 {
    return b.gc
}
`,
		},
		{
			name: "retired word inside string interpolation",
			src: `module test.retired
pub struct Cap {
    pub name: String,
}
pub fn fmt(cap: Cap) -> String {
    return "${cap.record}"
}
`,
		},
		{
			name: "retired word inside parenthesized type",
			src: `module test.retired
pub fn run(f: (fn(Host) -> Int32)) -> Int32 {
    return 0
}
`,
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			_, diags := LintSource("retired.sheer", tc.src)
			lintAssertNoParseErrors(t, diags)
			if !lintHasDiagCode(diags, "SHR-LINT-RETIRED-001") {
				t.Fatalf("expected SHR-LINT-RETIRED-001, got:\n%s", lintFormatDiags(diags))
			}
		})
	}

	t.Run("positive: retired words in plain string, escaped interpolation, and multiline string are allowed", func(t *testing.T) {
		src := "module test.retired\npub fn ok(name: String) -> String {\n    let a = \"record and unsafe outside interpolation\"\n    let b = \"\\${cap.record}\"\n    let c = \"\"\"${cap.record}\"\"\"\n    let d = \"hello ${name}\"\n    return d\n}\n"
		_, diags := LintSource("retired_str_ok.sheer", src)
		if len(diags) != 0 {
			t.Fatalf("expected 0 diagnostics, got:\n%s", lintFormatDiags(diags))
		}
	})
}

func TestLintCallLabels(t *testing.T) {
	t.Run("SHR-LINT-LABEL-001 single-arg labeled fn call", func(t *testing.T) {
		src := `module test.label
pub fn foo(x: Int32) -> Int32 {
    return x
}
pub fn main() -> Int32 {
    return foo(x: 1)
}
`
		_, diags := LintSource("label1.sheer", src)
		lintAssertNoParseErrors(t, diags)
		if !lintHasDiagCode(diags, "SHR-LINT-LABEL-001") {
			t.Fatalf("expected SHR-LINT-LABEL-001, got:\n%s", lintFormatDiags(diags))
		}
	})

	t.Run("SHR-LINT-LABEL-001 single-arg labeled method call", func(t *testing.T) {
		src := `module test.label
pub fn run(mut xs: List<Int32>) {
    xs.push(x: 1)
}
`
		_, diags := LintSource("label1m.sheer", src)
		lintAssertNoParseErrors(t, diags)
		if !lintHasDiagCode(diags, "SHR-LINT-LABEL-001") {
			t.Fatalf("expected SHR-LINT-LABEL-001, got:\n%s", lintFormatDiags(diags))
		}
	})

	t.Run("SHR-LINT-LABEL-002 mixed labeled and unlabeled", func(t *testing.T) {
		src := `module test.label
pub fn foo(a: Int32, b: Int32) -> Int32 {
    return a + b
}
pub fn main() -> Int32 {
    return foo(a: 1, 2)
}
`
		_, diags := LintSource("label2.sheer", src)
		lintAssertNoParseErrors(t, diags)
		if !lintHasDiagCode(diags, "SHR-LINT-LABEL-002") {
			t.Fatalf("expected SHR-LINT-LABEL-002, got:\n%s", lintFormatDiags(diags))
		}
	})

	t.Run("SHR-LINT-LABEL-003 duplicate label", func(t *testing.T) {
		src := `module test.label
pub fn foo(a: Int32, b: Int32) -> Int32 {
    return a + b
}
pub fn main() -> Int32 {
    return foo(a: 1, a: 2)
}
`
		_, diags := LintSource("label3.sheer", src)
		lintAssertNoParseErrors(t, diags)
		if !lintHasDiagCode(diags, "SHR-LINT-LABEL-003") {
			t.Fatalf("expected SHR-LINT-LABEL-003, got:\n%s", lintFormatDiags(diags))
		}
	})

	t.Run("SHR-LINT-LABEL-004 unlabeled 2-arg call to declared fn", func(t *testing.T) {
		src := `module test.label
pub fn add(a: Int32, b: Int32) -> Int32 {
    return a + b
}
pub fn main() -> Int32 {
    return add(1, 2)
}
`
		_, diags := LintSource("label4fn.sheer", src)
		lintAssertNoParseErrors(t, diags)
		if !lintHasDiagCode(diags, "SHR-LINT-LABEL-004") {
			t.Fatalf("expected SHR-LINT-LABEL-004, got:\n%s", lintFormatDiags(diags))
		}
	})

	t.Run("SHR-LINT-LABEL-004 unlabeled 2-arg call to declared actor", func(t *testing.T) {
		src := `module test.label
pub actor Ledger(minVal: Int32, maxVal: Int32) {
    state current: Int32 = minVal
}
pub fn make() -> Ledger {
    return Ledger(0, 100)
}
`
		_, diags := LintSource("label4actor.sheer", src)
		lintAssertNoParseErrors(t, diags)
		if !lintHasDiagCode(diags, "SHR-LINT-LABEL-004") {
			t.Fatalf("expected SHR-LINT-LABEL-004, got:\n%s", lintFormatDiags(diags))
		}
	})

	t.Run("SHR-LINT-LABEL-004 unlabeled 2-arg declared method call", func(t *testing.T) {
		src := `module test.label
pub struct Bucket {
    pub total: Int32,
}
pub fn addPair(mut self: Bucket, a: Int32, b: Int32) {
    self.total += a + b
}
pub fn fill(mut b: Bucket) {
    b.addPair(1, 2)
}
`
		_, diags := LintSource("label4method.sheer", src)
		lintAssertNoParseErrors(t, diags)
		if !lintHasDiagCode(diags, "SHR-LINT-LABEL-004") {
			t.Fatalf("expected SHR-LINT-LABEL-004, got:\n%s", lintFormatDiags(diags))
		}
	})

	t.Run("SHR-LINT-LABEL-004 unlabeled 2-arg static/effect/associated call", func(t *testing.T) {
		src := `module test.label
pub effect Db {
    fn insertOrder(id: String, amount: Int32) -> Unit
}
pub fn save()
    effects { Db }
{
    Db.insertOrder("o1", 100)
}
`
		_, diags := LintSource("label4static.sheer", src)
		lintAssertNoParseErrors(t, diags)
		if !lintHasDiagCode(diags, "SHR-LINT-LABEL-004") {
			t.Fatalf("expected SHR-LINT-LABEL-004, got:\n%s", lintFormatDiags(diags))
		}
	})

	t.Run("SHR-LINT-LABEL-005 labeled call to local closure", func(t *testing.T) {
		src := `module test.label
pub fn run(cmp: fn(Int32, Int32) -> Int32) -> Int32 {
    return cmp(a: 1, b: 2)
}
`
		_, diags := LintSource("label5closure.sheer", src)
		lintAssertNoParseErrors(t, diags)
		if !lintHasDiagCode(diags, "SHR-LINT-LABEL-005") {
			t.Fatalf("expected SHR-LINT-LABEL-005, got:\n%s", lintFormatDiags(diags))
		}
	})

	t.Run("SHR-LINT-LABEL-005 labeled call to unqualified and qualified enum variants", func(t *testing.T) {
		src := `module test.label
pub enum PairEnum {
    Pair(Int32, Int32),
}
pub fn a() -> PairEnum {
    return Pair(l: 1, r: 2)
}
pub fn b() -> PairEnum {
    return PairEnum.Pair(l: 1, r: 2)
}
`
		_, diags := LintSource("label5variant.sheer", src)
		lintAssertNoParseErrors(t, diags)
		count := 0
		for _, d := range diags {
			if d.Code == "SHR-LINT-LABEL-005" {
				count++
			}
		}
		if count != 2 {
			t.Fatalf("expected 2 SHR-LINT-LABEL-005 diagnostics, got %d:\n%s", count, lintFormatDiags(diags))
		}
	})

	t.Run("SHR-LINT-LABEL-005 labeled call to closure literal", func(t *testing.T) {
		src := `module test.label
pub fn run() -> Int32 {
    return ((a, b) => a + b)(a: 1, b: 2)
}
`
		_, diags := LintSource("label5lit.sheer", src)
		lintAssertNoParseErrors(t, diags)
		if !lintHasDiagCode(diags, "SHR-LINT-LABEL-005") {
			t.Fatalf("expected SHR-LINT-LABEL-005, got:\n%s", lintFormatDiags(diags))
		}
	})

	t.Run("positive: closure-typed struct field self.cmp(a, b) and external method no false positive", func(t *testing.T) {
		src := `module test.label
pub struct Sorter {
    pub cmp: fn(Int32, Int32) -> Int32,
    pub wrapped: (fn(Int32, Int32) -> Int32),
}
pub struct Other {}
pub fn cmp(self: Other, a: Int32, b: Int32) -> Int32 {
    return a - b
}
pub fn compare(self: Sorter, a: Int32, b: Int32) -> Int32 {
    let x = self.cmp(a, b)
    let y = self.wrapped(a, b)
    return x + y
}
pub fn externalCall(mut m: Map<String, Int32>) {
    m.insert("a", 1)
}
`
		_, diags := LintSource("label_field_ok.sheer", src)
		if len(diags) != 0 {
			t.Fatalf("expected 0 diagnostics, got:\n%s", lintFormatDiags(diags))
		}
	})

	t.Run("positive: enum variant and closure param allowed unlabeled", func(t *testing.T) {
		src := `module test.label
pub enum PairEnum {
    Pair(Int32, Int32),
}
pub fn cmp(a: Int32, b: Int32) -> Int32 {
    return a - b
}
pub fn useClosure(cmp: fn(Int32, Int32) -> Int32, op: fn(Int32, Int32) -> Int32) -> PairEnum {
    let x = cmp(1, 2)
    let y = op(3, 4)
    return PairEnum.Pair(x, y)
}
`
		_, diags := LintSource("label_ok.sheer", src)
		if len(diags) != 0 {
			t.Fatalf("expected 0 diagnostics, got:\n%s", lintFormatDiags(diags))
		}
	})
}

func TestLintWithRules(t *testing.T) {
	t.Run("SHR-LINT-WITH-001 empty with bindings", func(t *testing.T) {
		src := `module test.with_rules
pub fn run() -> Int32 {
    return with {} {
        42
    }
}
`
		_, diags := LintSource("with_empty.sheer", src)
		lintAssertNoParseErrors(t, diags)
		if !lintHasDiagCode(diags, "SHR-LINT-WITH-001") {
			t.Fatalf("expected SHR-LINT-WITH-001, got:\n%s", lintFormatDiags(diags))
		}
	})

	t.Run("SHR-LINT-WITH-002 duplicate effect key", func(t *testing.T) {
		src := `module test.with_rules
pub effect Clock {
    fn now() -> Int64
}
struct FixedClock {
    v: Int64,
}
impl Clock for FixedClock {
    fn now(self) -> Int64 {
        return self.v
    }
}
pub fn run() -> Int64 {
    let c1 = FixedClock { v: 1 }
    let c2 = FixedClock { v: 2 }
    return with { Clock: c1, Clock: c2 } {
        Clock.now()
    }
}
`
		_, diags := LintSource("with_dup.sheer", src)
		lintAssertNoParseErrors(t, diags)
		if !lintHasDiagCode(diags, "SHR-LINT-WITH-002") {
			t.Fatalf("expected SHR-LINT-WITH-002, got:\n%s", lintFormatDiags(diags))
		}
	})
}

func TestLintImplRules(t *testing.T) {
	t.Run("SHR-LINT-IMPL-001 pub impl", func(t *testing.T) {
		src := `module test.impl_rules
pub interface Show {
    fn show(self) -> String
}
pub struct Item {}
pub impl Show for Item {
    fn show(self) -> String {
        return "item"
    }
}
`
		_, diags := LintSource("pub_impl.sheer", src)
		lintAssertNoParseErrors(t, diags)
		if !lintHasDiagCode(diags, "SHR-LINT-IMPL-001") {
			t.Fatalf("expected SHR-LINT-IMPL-001, got:\n%s", lintFormatDiags(diags))
		}
	})

	t.Run("SHR-LINT-IMPL-001 pub fn inside impl", func(t *testing.T) {
		src := `module test.impl_rules
pub interface Show {
    fn show(self) -> String
}
pub struct Item {}
impl Show for Item {
    pub fn show(self) -> String {
        return "item"
    }
}
`
		_, diags := LintSource("pub_impl_method.sheer", src)
		lintAssertNoParseErrors(t, diags)
		if !lintHasDiagCode(diags, "SHR-LINT-IMPL-001") {
			t.Fatalf("expected SHR-LINT-IMPL-001, got:\n%s", lintFormatDiags(diags))
		}
	})

	t.Run("SHR-LINT-IMPL-001 pub fn inside effect and interface", func(t *testing.T) {
		src := `module test.impl_rules
pub effect E {
    pub fn op() -> Int32
}
pub interface I {
    pub fn m(self) -> Int32
}
`
		_, diags := LintSource("pub_sig.sheer", src)
		lintAssertNoParseErrors(t, diags)
		count := 0
		for _, d := range diags {
			if d.Code == "SHR-LINT-IMPL-001" {
				count++
			}
		}
		if count != 2 {
			t.Fatalf("expected 2 SHR-LINT-IMPL-001 diagnostics, got %d:\n%s", count, lintFormatDiags(diags))
		}
	})

	t.Run("SHR-LINT-IMPL-002 mut self inside impl", func(t *testing.T) {
		src := `module test.impl_rules
pub effect Store {
    fn save() -> Unit
}
pub struct MemStore {}
impl Store for MemStore {
    fn save(mut self) -> Unit {}
}
`
		_, diags := LintSource("mut_self_impl.sheer", src)
		lintAssertNoParseErrors(t, diags)
		if !lintHasDiagCode(diags, "SHR-LINT-IMPL-002") {
			t.Fatalf("expected SHR-LINT-IMPL-002, got:\n%s", lintFormatDiags(diags))
		}
	})
}

func TestLintResultParamConflict(t *testing.T) {
	t.Run("SHR-LINT-RESULT-001 result param with ensures", func(t *testing.T) {
		src := `module test.result
pub fn f(result: Int32) -> Int32
    ensures result > 0
{
    return result
}
`
		_, diags := LintSource("result_bad.sheer", src)
		lintAssertNoParseErrors(t, diags)
		if !lintHasDiagCode(diags, "SHR-LINT-RESULT-001") {
			t.Fatalf("expected SHR-LINT-RESULT-001, got:\n%s", lintFormatDiags(diags))
		}
	})

	t.Run("positive: result param without ensures is allowed", func(t *testing.T) {
		src := `module test.result
pub fn f(result: Int32) -> Int32 {
    return result
}
`
		_, diags := LintSource("result_ok.sheer", src)
		if len(diags) != 0 {
			t.Fatalf("expected 0 diagnostics, got:\n%s", lintFormatDiags(diags))
		}
	})
}

func TestLintDuplicates(t *testing.T) {
	cases := []struct {
		name string
		src  string
	}{
		{
			name: "duplicate struct decl field",
			src: `module test.dup
pub struct Point {
    pub x: Int32,
    pub x: Int32,
}
`,
		},
		{
			name: "duplicate struct lit field",
			src: `module test.dup
pub struct Point {
    pub x: Int32,
    pub y: Int32,
}
pub fn make() -> Point {
    return Point { x: 1, x: 2 }
}
`,
		},
		{
			name: "duplicate enum variant",
			src: `module test.dup
pub enum Status {
    Active,
    Active,
}
`,
		},
		{
			name: "duplicate actor state",
			src: `module test.dup
pub actor Counter() {
    state count: Int32 = 0
    state count: Int32 = 1
}
`,
		},
		{
			name: "duplicate fn param",
			src: `module test.dup
pub fn add(x: Int32, x: Int32) -> Int32 {
    return x
}
`,
		},
		{
			name: "duplicate actor param",
			src: `module test.dup
pub actor Ledger(capVal: Int32, capVal: Int32) {
    state avail: Int32 = capVal
}
`,
		},
		{
			name: "duplicate closure param",
			src: `module test.dup
pub fn make() -> fn(Int32, Int32) -> Int32 {
    return (x, x) => x
}
`,
		},
		{
			name: "duplicate type param",
			src: `module test.dup
pub struct Box<T, T> {
    pub value: T,
}
`,
		},
		{
			name: "duplicate type and effect row param",
			src: `module test.dup
pub fn apply<T, effects T>(x: T) -> T
    effects { T }
{
    return x
}
`,
		},
		{
			name: "duplicate named effect in clause",
			src: `module test.dup
pub effect Db {
    fn ping() -> Bool
}
pub fn run() -> Bool
    effects { Db, Db }
{
    return Db.ping()
}
`,
		},
		{
			name: "duplicate suspends in effects clause",
			src: `module test.dup
pub fn run()
    effects { suspends, suspends }
{}
`,
		},
		{
			name: "duplicate uses in effects clause",
			src: `module test.dup
pub fn run(f: fn() -> Unit effects { stateful })
    effects { uses(f), uses(f) }
{
    f()
}
`,
		},
		{
			name: "duplicate effect op",
			src: `module test.dup
pub effect Store {
    fn get() -> Int32
    fn get() -> Int32
}
`,
		},
		{
			name: "duplicate interface method",
			src: `module test.dup
pub interface Show {
    fn show(self) -> String
    fn show(self) -> String
}
`,
		},
		{
			name: "duplicate impl method",
			src: `module test.dup
pub interface Show {
    fn show(self) -> String
}
pub struct Item {}
impl Show for Item {
    fn show(self) -> String {
        return "a"
    }
    fn show(self) -> String {
        return "b"
    }
}
`,
		},
		{
			name: "duplicate actor method",
			src: `module test.dup
pub actor Counter() {
    state n: Int32 = 0
    pub fn inc(self) {
        self.n += 1
    }
    pub fn inc(self) {
        self.n += 2
    }
}
`,
		},
		{
			name: "duplicate binding in single match pattern branch",
			src: `module test.dup
pub enum PairEnum {
    Pair(Int32, Int32),
}
pub fn sum(p: PairEnum) -> Int32 {
    return match p {
        Pair(x, x) => x,
    }
}
`,
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			_, diags := LintSource("dup.sheer", tc.src)
			lintAssertNoParseErrors(t, diags)
			if !lintHasDiagCode(diags, "SHR-LINT-DUP-001") {
				t.Fatalf("expected SHR-LINT-DUP-001, got:\n%s", lintFormatDiags(diags))
			}
		})
	}

	t.Run("positive: same binding across separate OR pattern branches and unit variants allowed", func(t *testing.T) {
		src := `module test.dup
pub enum Shape {
    A(Int32),
    B(Int32),
    Pair(Option<Int32>, Option<Int32>),
}
pub fn extract(s: Shape) -> Int32 {
    return match s {
        A(x) | B(x) => x,
        Pair(None, None) => 0,
        Pair(_, _) => 1,
    }
}
`
		_, diags := LintSource("dup_or_ok.sheer", src)
		if len(diags) != 0 {
			t.Fatalf("expected 0 diagnostics, got:\n%s", lintFormatDiags(diags))
		}
	})
}

func TestLintAssignTargets(t *testing.T) {
	invalidCases := []struct {
		name string
		src  string
	}{
		{
			name: "wildcard target",
			src: `module test.assign
pub fn f() {
    _ = 1
}
`,
		},
		{
			name: "immutable bare self target",
			src: `module test.assign
pub struct Box {
    pub x: Int32,
}
pub fn f(self: Box, other: Box) {
    self = other
}
`,
		},
		{
			name: "immutable bare self index target",
			src: `module test.assign
pub struct Box {
    pub x: Int32,
}
pub fn f(self: Box) {
    self[0] = 1
}
`,
		},
		{
			name: "call result field target",
			src: `module test.assign
pub struct Box {
    pub x: Int32,
}
pub fn g() -> Box {
    return Box { x: 0 }
}
pub fn f() {
    g().x = 1
}
`,
		},
		{
			name: "integer literal target",
			src: `module test.assign
pub fn f() {
    1 = 2
}
`,
		},
		{
			name: "call expression target",
			src: `module test.assign
pub fn g() -> Int32 {
    return 1
}
pub fn f() {
    g() = 3
}
`,
		},
		{
			name: "binary expression target",
			src: `module test.assign
pub fn f(a: Int32, b: Int32, c: Int32) {
    a + b = c
}
`,
		},
		{
			name: "string literal compound assign target",
			src: `module test.assign
pub fn f() {
    "s" += 1
}
`,
		},
		{
			name: "parenthesized variable target",
			src: `module test.assign
pub fn f() {
    let mut x = 0
    (x) = 1
}
`,
		},
	}

	for _, tc := range invalidCases {
		t.Run(tc.name, func(t *testing.T) {
			_, diags := LintSource("assign_bad.sheer", tc.src)
			lintAssertNoParseErrors(t, diags)
			if !lintHasDiagCode(diags, "SHR-LINT-ASSIGN-001") {
				t.Fatalf("expected SHR-LINT-ASSIGN-001, got:\n%s", lintFormatDiags(diags))
			}
		})
	}

	t.Run("positive: valid place expressions allowed", func(t *testing.T) {
		src := `module test.assign
pub enum Light {
    Red,
    Green,
}
pub struct Item {
    pub qty: Int32,
}
pub struct Inner {
    pub c: Int32,
}
pub struct Outer {
    pub b: Inner,
}
pub fn flip(mut self: Light) {
    self = Light.Green
}
pub fn setFirst(mut self: List<Int32>) {
    self[0] = 1
}
pub actor Stock() {
    state available: Int32 = 10
    state items: List<Int32> = [1, 2]
    pub fn update(self, qty: Int32) {
        self.available -= qty
        self.items[0] = qty
    }
}
pub fn mutate(mut a: Outer, mut arr: List<Item>) {
    let mut x = 0
    x = 1
    a.b.c = 2
    arr[0].qty += 3
}
`
		_, diags := LintSource("assign_ok.sheer", src)
		if len(diags) != 0 {
			t.Fatalf("expected 0 diagnostics, got:\n%s", lintFormatDiags(diags))
		}
	})

	t.Run("negative: self and self[i] rejected when receiver is not mut self", func(t *testing.T) {
		badSelfAssign := []struct {
			name string
			src  string
		}{
			{
				name: "immutable value method self assign",
				src: `module test.assign
pub enum Light {
    Red,
    Green,
}
pub fn flip(self: Light) {
    self = Light.Green
}
`,
			},
			{
				name: "immutable value method self index assign",
				src: `module test.assign
pub fn setFirst(self: List<Int32>) {
    self[0] = 1
}
`,
			},
			{
				name: "actor method whole self assign",
				src: `module test.assign
pub actor Stock() {
    state n: Int32 = 0
    pub fn reset(self, other: Stock) {
        self = other
    }
}
`,
			},
			{
				name: "closure inside mut self method cannot assign self",
				src: `module test.assign
pub enum Light {
    Red,
    Green,
}
pub fn flip(mut self: Light) {
    let f = () => {
        self = Light.Green
    }
    f()
}
`,
			},
		}
		for _, tc := range badSelfAssign {
			t.Run(tc.name, func(t *testing.T) {
				_, diags := LintSource("assign_self_bad.sheer", tc.src)
				lintAssertNoParseErrors(t, diags)
				if !lintHasDiagCode(diags, "SHR-LINT-ASSIGN-001") {
					t.Fatalf("expected SHR-LINT-ASSIGN-001 for %s, got:\n%s", tc.name, lintFormatDiags(diags))
				}
			})
		}
	})
}

func TestLintSelfPlacement(t *testing.T) {
	invalidCases := []struct {
		name string
		src  string
	}{
		{
			name: "self at index > 0 in top-level fn",
			src: `module test.self_rule
pub struct Box {
    pub x: Int32,
}
pub fn f(a: Int32, self: Box) -> Int32 {
    return a + self.x
}
`,
		},
		{
			name: "top-level untyped self",
			src: `module test.self_rule
pub fn g(self) -> Int32 {
    return 1
}
`,
		},
		{
			name: "associated fn with self",
			src: `module test.self_rule
pub struct Box {
    pub x: Int32,
}
pub fn Box.h(self: Box) -> Int32 {
    return self.x
}
`,
		},
		{
			name: "actor constructor with self",
			src: `module test.self_rule
pub actor Counter(self: Int32) {
    state n: Int32 = 0
}
`,
		},
		{
			name: "impl method missing self",
			src: `module test.self_rule
pub interface Show {
    fn show(self) -> String
}
pub struct Item {}
impl Show for Item {
    fn show() -> String {
        return "x"
    }
}
`,
		},
		{
			name: "impl method typed self",
			src: `module test.self_rule
pub interface Show {
    fn show(self) -> String
}
pub struct Item {}
impl Show for Item {
    fn show(self: Item) -> String {
        return "x"
    }
}
`,
		},
		{
			name: "actor method missing self",
			src: `module test.self_rule
pub actor Counter() {
    state n: Int32 = 0
    pub fn get() -> Int32 {
        return 0
    }
}
`,
		},
		{
			name: "actor method mut self",
			src: `module test.self_rule
pub actor Counter() {
    state n: Int32 = 0
    pub fn inc(mut self) {
        self.n += 1
    }
}
`,
		},
		{
			name: "actor method typed self",
			src: `module test.self_rule
pub actor Counter() {
    state n: Int32 = 0
    pub fn get(self: Counter) -> Int32 {
        return self.n
    }
}
`,
		},
		{
			name: "effect op with self",
			src: `module test.self_rule
pub effect Clock {
    fn now(self) -> Int64
}
`,
		},
		{
			name: "interface method missing self",
			src: `module test.self_rule
pub interface Codec {
    fn decode(raw: String) -> Int32
}
`,
		},
		{
			name: "interface method with typed self",
			src: `module test.self_rule
pub interface Show {
    fn show(self: Self) -> String
}
`,
		},
		{
			name: "interface method with self at index > 0",
			src: `module test.self_rule
pub interface Show {
    fn show(prefix: String, self) -> String
}
`,
		},
	}

	for _, tc := range invalidCases {
		t.Run(tc.name, func(t *testing.T) {
			_, diags := LintSource("self_bad.sheer", tc.src)
			lintAssertNoParseErrors(t, diags)
			if !lintHasDiagCode(diags, "SHR-LINT-SELF-001") {
				t.Fatalf("expected SHR-LINT-SELF-001, got:\n%s", lintFormatDiags(diags))
			}
		})
	}

	t.Run("positive: valid self placements allowed", func(t *testing.T) {
		src := `module test.self_rule
pub struct Box {
    pub x: Int32,
}
pub fn get(self: Box) -> Int32 {
    return self.x
}
pub fn bump(mut self: Box) {
    self.x += 1
}
pub fn Box.zero() -> Box {
    return Box { x: 0 }
}
pub interface Codec {
    fn encode(self) -> String
    fn decode(self, raw: String) -> Int32
}
impl Codec for Box {
    fn encode(self) -> String {
        return "box"
    }
    fn decode(self, raw: String) -> Int32 {
        return self.x
    }
}
pub actor Counter(start: Int32) {
    state n: Int32 = start
    pub fn get(self) -> Int32 {
        return self.n
    }
}
`
		_, diags := LintSource("self_ok.sheer", src)
		if len(diags) != 0 {
			t.Fatalf("expected 0 diagnostics, got:\n%s", lintFormatDiags(diags))
		}
	})
}

func TestLintLoopDecreases(t *testing.T) {
	t.Run("while with multiple decreases", func(t *testing.T) {
		src := `module test.loop
pub fn run(n: Int32) -> Int32 {
    let mut i = n
    while i > 0
        invariant i >= 0
        decreases i
        decreases i + 1
    {
        i -= 1
    }
    return i
}
`
		_, diags := LintSource("loop_while.sheer", src)
		lintAssertNoParseErrors(t, diags)
		if !lintHasDiagCode(diags, "SHR-LINT-LOOP-001") {
			t.Fatalf("expected SHR-LINT-LOOP-001, got:\n%s", lintFormatDiags(diags))
		}
	})

	t.Run("for with multiple decreases", func(t *testing.T) {
		src := `module test.loop
pub fn run(n: Int32) -> Int32 {
    let mut total = 0
    for i in 0..<n
        invariant total >= 0
        decreases n - i
        decreases n - i + 1
    {
        total += i
    }
    return total
}
`
		_, diags := LintSource("loop_for.sheer", src)
		lintAssertNoParseErrors(t, diags)
		if !lintHasDiagCode(diags, "SHR-LINT-LOOP-001") {
			t.Fatalf("expected SHR-LINT-LOOP-001, got:\n%s", lintFormatDiags(diags))
		}
	})

	t.Run("positive: single decreases with multiple invariants allowed", func(t *testing.T) {
		src := `module test.loop
pub fn run(n: Int32) -> Int32 {
    let mut i = 0
    let mut total = 0
    while i < n
        invariant i >= 0
        invariant total >= 0
        decreases n - i
    {
        total += i
        i += 1
    }
    return total
}
`
		_, diags := LintSource("loop_ok.sheer", src)
		if len(diags) != 0 {
			t.Fatalf("expected 0 diagnostics, got:\n%s", lintFormatDiags(diags))
		}
	})
}

func TestLintSpawnEscapeBoundary(t *testing.T) {
	t.Run("return directly inside spawn", func(t *testing.T) {
		src := `module test.spawn_escape
pub fn run() -> Int32
    effects { suspends }
{
    return task scope {
        let t = spawn {
            return 1
        }
        t.await
    }
}
`
		_, diags := LintSource("spawn_ret.sheer", src)
		lintAssertNoParseErrors(t, diags)
		if !lintHasDiagCode(diags, "SHR-LINT-SPAWN-001") {
			t.Fatalf("expected SHR-LINT-SPAWN-001, got:\n%s", lintFormatDiags(diags))
		}
	})

	t.Run("return inside if/match inside spawn", func(t *testing.T) {
		src := `module test.spawn_escape
pub fn run(flag: Bool) -> Int32
    effects { suspends }
{
    return task scope {
        let t = spawn {
            match flag {
                true => return 1,
                false => 2,
            }
        }
        t.await
    }
}
`
		_, diags := LintSource("spawn_match_ret.sheer", src)
		lintAssertNoParseErrors(t, diags)
		if !lintHasDiagCode(diags, "SHR-LINT-SPAWN-001") {
			t.Fatalf("expected SHR-LINT-SPAWN-001, got:\n%s", lintFormatDiags(diags))
		}
	})

	t.Run("postfix ? directly inside spawn", func(t *testing.T) {
		src := `module test.spawn_escape
pub fn fetch() -> Result<Int32, String> {
    return Ok(1)
}
pub fn run() -> Result<Int32, String>
    effects { suspends }
{
    return task scope {
        let t = spawn {
            let v = fetch()?
            Ok(v)
        }
        t.await
    }
}
`
		_, diags := LintSource("spawn_try.sheer", src)
		lintAssertNoParseErrors(t, diags)
		if !lintHasDiagCode(diags, "SHR-LINT-SPAWN-001") {
			t.Fatalf("expected SHR-LINT-SPAWN-001, got:\n%s", lintFormatDiags(diags))
		}
	})

	t.Run("SHR-LINT-SPAWN-002 spawn outside task scope", func(t *testing.T) {
		src := `module test.spawn_scope
pub fn run() -> Int32
    effects { suspends }
{
    let t = spawn {
        1
    }
    return t.await
}
`
		_, diags := LintSource("spawn_no_scope.sheer", src)
		lintAssertNoParseErrors(t, diags)
		if !lintHasDiagCode(diags, "SHR-LINT-SPAWN-002") {
			t.Fatalf("expected SHR-LINT-SPAWN-002, got:\n%s", lintFormatDiags(diags))
		}
	})

	t.Run("SHR-LINT-SPAWN-002 spawn inside closure inside task scope", func(t *testing.T) {
		src := `module test.spawn_scope
pub fn run() -> Int32
    effects { suspends }
{
    return task scope {
        let makeTask = () => {
            let t = spawn {
                1
            }
            t.await
        }
        makeTask()
    }
}
`
		_, diags := LintSource("spawn_in_closure.sheer", src)
		lintAssertNoParseErrors(t, diags)
		if !lintHasDiagCode(diags, "SHR-LINT-SPAWN-002") {
			t.Fatalf("expected SHR-LINT-SPAWN-002, got:\n%s", lintFormatDiags(diags))
		}
	})

	t.Run("positive: return and ? inside nested closure inside spawn are allowed", func(t *testing.T) {
		src := `module test.spawn_escape
pub fn fetch() -> Result<Int32, String> {
    return Ok(1)
}
pub fn run() -> Result<Int32, String>
    effects { suspends }
{
    return task scope {
        let t = spawn {
            let f = () => {
                let v = fetch()?
                return Ok(v)
            }
            f()
        }
        t.await
    }
}
`
		_, diags := LintSource("spawn_closure_ok.sheer", src)
		if len(diags) != 0 {
			t.Fatalf("expected 0 diagnostics, got:\n%s", lintFormatDiags(diags))
		}
	})
}

func TestLintModuleQualifiedActorLabels(t *testing.T) {
	t.Run("positive: module-qualified actor call with labels allowed", func(t *testing.T) {
		src := `module test.actor_call
pub fn make() -> Int32 {
    let _ = ledger.StockLedger(capacity: 1, max: 2)
    return 0
}
`
		_, diags := LintSource("mod_actor_ok.sheer", src)
		if len(diags) != 0 {
			t.Fatalf("expected 0 diagnostics for module-qualified actor call, got:\n%s", lintFormatDiags(diags))
		}
	})

	t.Run("negative: enum variant call E.Pair with labels rejected", func(t *testing.T) {
		src := `module test.enum_call
pub fn make() -> Int32 {
    let _ = E.Pair(l: 1, r: 2)
    return 0
}
`
		_, diags := LintSource("enum_variant_bad.sheer", src)
		lintAssertNoParseErrors(t, diags)
		if !lintHasDiagCode(diags, "SHR-LINT-LABEL-005") {
			t.Fatalf("expected SHR-LINT-LABEL-005 for E.Pair(l: 1, r: 2), got:\n%s", lintFormatDiags(diags))
		}
	})
}
