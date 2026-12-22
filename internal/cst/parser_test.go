package cst

import (
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

func hasDiagCode(diags []Diagnostic, code string) bool {
	for _, d := range diags {
		if d.Code == code {
			return true
		}
	}
	return false
}

func formatDiags(diags []Diagnostic) string {
	var b strings.Builder
	for _, d := range diags {
		b.WriteString(d.String())
		b.WriteByte('\n')
	}
	return b.String()
}

func TestParseAllExamples(t *testing.T) {
	type exampleExpectation struct {
		relPath    string
		modulePath []string
		numImports int
		numDecls   int
	}

	cases := []exampleExpectation{
		{
			relPath:    "domain/01_types_and_methods.sheer",
			modulePath: []string{"examples", "domain", "types_and_methods"},
			numImports: 0,
			numDecls:   8,
		},
		{
			relPath:    "domain/02_collections_and_mvs.sheer",
			modulePath: []string{"examples", "domain", "collections_and_mvs"},
			numImports: 0,
			numDecls:   3,
		},
		{
			relPath:    "domain/03_generics_and_interface.sheer",
			modulePath: []string{"examples", "domain", "generics_and_interface"},
			numImports: 0,
			numDecls:   7,
		},
		{
			relPath:    "domain/04_contracts_and_loops.sheer",
			modulePath: []string{"examples", "domain", "contracts_and_loops"},
			numImports: 0,
			numDecls:   4,
		},
		{
			relPath:    "domain/05_contextual_identifiers.sheer",
			modulePath: []string{"examples", "domain", "contextual_identifiers"},
			numImports: 0,
			numDecls:   2,
		},
		{
			relPath:    "domain/06_sensitive_and_doc.sheer",
			modulePath: []string{"examples", "domain", "sensitive_and_doc"},
			numImports: 0,
			numDecls:   4,
		},
		{
			relPath:    "workflow/07_effects_and_idempotent.sheer",
			modulePath: []string{"examples", "workflow", "effects_and_idempotent"},
			numImports: 1,
			numDecls:   2,
		},
		{
			relPath:    "workflow/08_multi_instance_migration.sheer",
			modulePath: []string{"examples", "workflow", "multi_instance_migration"},
			numImports: 0,
			numDecls:   3,
		},
		{
			relPath:    "workflow/09_tx_derivation_and_sealed.sheer",
			modulePath: []string{"examples", "workflow", "tx_derivation_and_sealed"},
			numImports: 0,
			numDecls:   7,
		},
		{
			relPath:    "workflow/10_row_polymorphism_retry.sheer",
			modulePath: []string{"examples", "workflow", "row_polymorphism_retry"},
			numImports: 1,
			numDecls:   5,
		},
		{
			relPath:    "workflow/11_actor_stock_ledger.sheer",
			modulePath: []string{"examples", "workflow", "actor_stock_ledger"},
			numImports: 0,
			numDecls:   2,
		},
		{
			relPath:    "workflow/12_structured_concurrency.sheer",
			modulePath: []string{"examples", "workflow", "structured_concurrency"},
			numImports: 0,
			numDecls:   5,
		},
		{
			relPath:    "workflow/13_unit_tests_mocking_test.sheer",
			modulePath: []string{"examples", "workflow", "unit_tests_mocking_test"},
			numImports: 1,
			numDecls:   10,
		},
		{
			relPath:    "service/14_hello_cli.sheer",
			modulePath: []string{"examples", "service", "hello_cli"},
			numImports: 2,
			numDecls:   1,
		},
		{
			relPath:    "service/15_http_order_service.sheer",
			modulePath: []string{"examples", "service", "http_order_service"},
			numImports: 5,
			numDecls:   7,
		},
	}

	examplesRoot := filepath.Join("..", "..", "examples")
	var diskFiles []string
	err := filepath.WalkDir(examplesRoot, func(path string, d os.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if !d.IsDir() && strings.HasSuffix(d.Name(), ".sheer") {
			rel, relErr := filepath.Rel(examplesRoot, path)
			if relErr != nil {
				return relErr
			}
			diskFiles = append(diskFiles, filepath.ToSlash(rel))
		}
		return nil
	})
	if err != nil {
		t.Fatalf("failed to walk examples directory: %v", err)
	}
	if len(diskFiles) != len(cases) {
		t.Fatalf("expected %d example files on disk, found %d: %v", len(cases), len(diskFiles), diskFiles)
	}

	for _, tc := range cases {
		t.Run(tc.relPath, func(t *testing.T) {
			fullPath := filepath.Join(examplesRoot, filepath.FromSlash(tc.relPath))
			data, err := os.ReadFile(fullPath)
			if err != nil {
				t.Fatalf("read %s: %v", fullPath, err)
			}

			file, diags := Parse(tc.relPath, string(data))
			if len(diags) != 0 {
				t.Fatalf("expected 0 diagnostics for %s, got %d:\n%s", tc.relPath, len(diags), formatDiags(diags))
			}
			if file == nil {
				t.Fatalf("expected non-nil File for %s", tc.relPath)
			}
			if file.Module == nil {
				t.Fatalf("expected non-nil Module for %s", tc.relPath)
			}
			if !slices.Equal(file.Module.Path, tc.modulePath) {
				t.Errorf("module path = %v, want %v", file.Module.Path, tc.modulePath)
			}
			if len(file.Imports) != tc.numImports {
				t.Errorf("imports count = %d, want %d", len(file.Imports), tc.numImports)
			}
			if len(file.Decls) != tc.numDecls {
				t.Errorf("decls count = %d, want %d", len(file.Decls), tc.numDecls)
			}
		})
	}
}

func TestParseConstAndImports(t *testing.T) {
	src := `module test.imports

import a.b.X
import a.b.Y as LocalY
import std.collections.{
    List,
    Map as OrderedMap,
}

@doc("Maximum retries.")
pub const MAX_RETRIES: Int32 = 5
const DEFAULT_NAME: String = "sheer"
`
	file, diags := Parse("imports.sheer", src)
	if len(diags) != 0 {
		t.Fatalf("unexpected diagnostics:\n%s", formatDiags(diags))
	}
	if len(file.Imports) != 3 {
		t.Fatalf("expected 3 imports, got %d", len(file.Imports))
	}

	if !slices.Equal(file.Imports[0].Path, []string{"a", "b", "X"}) || file.Imports[0].Alias != "" || file.Imports[0].Items != nil {
		t.Errorf("unexpected import[0]: %+v", file.Imports[0])
	}
	if !slices.Equal(file.Imports[1].Path, []string{"a", "b", "Y"}) || file.Imports[1].Alias != "LocalY" || file.Imports[1].Items != nil {
		t.Errorf("unexpected import[1]: %+v", file.Imports[1])
	}
	if !slices.Equal(file.Imports[2].Path, []string{"std", "collections"}) || len(file.Imports[2].Items) != 2 {
		t.Fatalf("unexpected import[2]: %+v", file.Imports[2])
	}
	if file.Imports[2].Items[0].Name != "List" || file.Imports[2].Items[0].Alias != "" {
		t.Errorf("unexpected import[2].Items[0]: %+v", file.Imports[2].Items[0])
	}
	if file.Imports[2].Items[1].Name != "Map" || file.Imports[2].Items[1].Alias != "OrderedMap" {
		t.Errorf("unexpected import[2].Items[1]: %+v", file.Imports[2].Items[1])
	}

	if len(file.Decls) != 2 {
		t.Fatalf("expected 2 const decls, got %d", len(file.Decls))
	}
	c0, ok := file.Decls[0].(*ConstDecl)
	if !ok || !c0.Pub || c0.Name != "MAX_RETRIES" || len(c0.Attrs) != 1 {
		t.Errorf("unexpected const[0]: %+v", file.Decls[0])
	}
	c1, ok := file.Decls[1].(*ConstDecl)
	if !ok || c1.Pub || c1.Name != "DEFAULT_NAME" {
		t.Errorf("unexpected const[1]: %+v", file.Decls[1])
	}
}

func TestParseParamFormsAndGenerics(t *testing.T) {
	src := `module test.params

pub struct Box<T: Eq + Ord> {
    pub val: T,
}

pub fn m1(mut self: Box<Int32>, mut a: Int32, b: Int32) -> List<Task<Result<Int32, String>>> {
    return List.new()
}

pub fn m2(mut self: Box<Int32>) {
    return
}

impl Codec<Int32> for Int32 {
    pub fn show(mut self) -> String {
        return ""
    }
}

pub impl Codec<String> for String {
    fn show(self) -> String {
        return self
    }
}
`
	file, diags := Parse("params.sheer", src)
	if len(diags) != 0 {
		t.Fatalf("unexpected diagnostics:\n%s", formatDiags(diags))
	}

	st := file.Decls[0].(*StructDecl)
	if len(st.TypeParams) != 1 || len(st.TypeParams[0].Bounds) != 2 {
		t.Fatalf("expected 1 type param with 2 bounds, got %+v", st.TypeParams)
	}

	m1 := file.Decls[1].(*FnDecl)
	if len(m1.Params) != 3 {
		t.Fatalf("expected 3 params on m1, got %d", len(m1.Params))
	}
	if !m1.Params[0].IsSelf || !m1.Params[0].Mutable || !m1.Params[0].MutBeforeName {
		t.Errorf("unexpected m1 param[0]: %+v", m1.Params[0])
	}
	if m1.Params[1].Name != "a" || !m1.Params[1].Mutable || !m1.Params[1].MutBeforeName {
		t.Errorf("unexpected m1 param[1]: %+v", m1.Params[1])
	}
	if m1.Params[2].Name != "b" || m1.Params[2].Mutable {
		t.Errorf("unexpected m1 param[2]: %+v", m1.Params[2])
	}

	m2 := file.Decls[2].(*FnDecl)
	if !m2.Params[0].IsSelf || !m2.Params[0].Mutable || !m2.Params[0].MutBeforeName {
		t.Errorf("unexpected m2 param[0]: %+v", m2.Params[0])
	}

	impl1 := file.Decls[3].(*ImplDecl)
	if impl1.Pub || !impl1.Methods[0].Pub || !impl1.Methods[0].Params[0].Mutable {
		t.Errorf("unexpected impl1: pub=%v methodPub=%v", impl1.Pub, impl1.Methods[0].Pub)
	}
	impl2 := file.Decls[4].(*ImplDecl)
	if !impl2.Pub {
		t.Errorf("expected pub impl to be captured with Pub=true")
	}

	// Non-canonical `name: mut Type` and `self: mut Type` must be rejected with SHR-PARSE-MUT-001.
	badCases := []struct {
		name string
		src  string
	}{
		{"param_mut_after_colon", "module t\nfn f(x: mut Int32) {}\n"},
		{"self_mut_after_colon", "module t\nfn f(self: mut Box) {}\n"},
		{"dup_mut_param", "module t\nfn f(mut x: mut Int32) {}\n"},
		{"dup_mut_self", "module t\nfn f(mut self: mut Box) {}\n"},
	}
	for _, tc := range badCases {
		t.Run(tc.name, func(t *testing.T) {
			_, diags := Parse(tc.name+".sheer", tc.src)
			if !hasDiagCode(diags, "SHR-PARSE-MUT-001") {
				t.Fatalf("expected SHR-PARSE-MUT-001 for %s, got:\n%s", tc.name, formatDiags(diags))
			}
		})
	}
}

func TestParseQuantifiersAndImplies(t *testing.T) {
	src := `module test.logic

pub fn check(a: List<Int32>, n: Int32, p: Bool, q: Bool, r: Bool) -> Bool
    requires forall x: Int32 => x >= 0 || x < 0
    requires forall x in a => x > 0
    requires exists i in 0..<n => a[i] == 1
    requires forall y in (a) => y >= 0
    requires n > 0 implies forall i in 0..<n => a[i] >= 0
    ensures p implies q implies r
{
    return true
}
`
	file, diags := Parse("logic.sheer", src)
	if len(diags) != 0 {
		t.Fatalf("unexpected diagnostics:\n%s", formatDiags(diags))
	}

	fn := file.Decls[0].(*FnDecl)
	if len(fn.Contracts) != 6 {
		t.Fatalf("expected 6 contract clauses, got %d", len(fn.Contracts))
	}

	// Verify right-associativity of `p implies q implies r`: p implies (q implies r).
	imp, ok := fn.Contracts[5].Expr.(*BinaryExpr)
	if !ok || imp.OpText != "implies" {
		t.Fatalf("expected BinaryExpr(implies), got %T", fn.Contracts[5].Expr)
	}
	if leftId, ok := imp.Left.(*IdentExpr); !ok || leftId.Name != "p" {
		t.Errorf("expected left=p, got %#v", imp.Left)
	}
	rhs, ok := imp.Right.(*BinaryExpr)
	if !ok || rhs.OpText != "implies" {
		t.Fatalf("expected right-associative nested implies, got %#v", imp.Right)
	}
	if rl, ok := rhs.Left.(*IdentExpr); !ok || rl.Name != "q" {
		t.Errorf("expected rhs.Left=q, got %#v", rhs.Left)
	}
	if rr, ok := rhs.Right.(*IdentExpr); !ok || rr.Name != "r" {
		t.Errorf("expected rhs.Right=r, got %#v", rhs.Right)
	}

	// Verify quantifier with parenthesized domain: `forall y in (a) => y >= 0`.
	qParen, ok := fn.Contracts[3].Expr.(*QuantifierExpr)
	if !ok || qParen.Kind != "forall" || qParen.Var != "y" {
		t.Fatalf("expected QuantifierExpr, got %#v", fn.Contracts[3].Expr)
	}
	if _, ok := qParen.Domain.(*ParenExpr); !ok {
		t.Errorf("expected ParenExpr domain, got %T", qParen.Domain)
	}
}

func TestParseParenStructLitAndContinuations(t *testing.T) {
	src := `module test.cont

pub struct Point {
    pub x: Int32,
    pub y: Int32,
}

pub fn test(p: Point) -> Int32
    requires (Point { x: 1, y: 2 }) == p
{
    let a = p
        .x
    let sum = a +
        1

    let b = if (Point { x: 1, y: 2 }) == p {
        10
    }
    else {
        20
    }
    return a + sum + b
}
`
	file, diags := Parse("cont.sheer", src)
	if len(diags) != 0 {
		t.Fatalf("unexpected diagnostics:\n%s", formatDiags(diags))
	}

	fn := file.Decls[1].(*FnDecl)
	if len(fn.Body.Stmts) != 4 {
		t.Fatalf("expected 4 statements, got %d", len(fn.Body.Stmts))
	}
	s0 := fn.Body.Stmts[0].(*LetStmt)
	s1 := fn.Body.Stmts[1].(*LetStmt)
	s2 := fn.Body.Stmts[2].(*LetStmt)
	s3 := fn.Body.Stmts[3].(*ReturnStmt)

	if s0.BlankBefore {
		t.Errorf("first stmt should have BlankBefore=false")
	}
	if s1.BlankBefore {
		t.Errorf("second stmt without blank line should have BlankBefore=false")
	}
	if !s2.BlankBefore {
		t.Errorf("third stmt after blank line should have BlankBefore=true")
	}
	if s3.BlankBefore {
		t.Errorf("fourth stmt without blank line should have BlankBefore=false")
	}
	if _, ok := s0.Value.(*FieldExpr); !ok {
		t.Errorf("expected multi-line FieldExpr, got %T", s0.Value)
	}
	if _, ok := s1.Value.(*BinaryExpr); !ok {
		t.Errorf("expected multi-line BinaryExpr, got %T", s1.Value)
	}
	ifExpr, ok := s2.Value.(*IfExpr)
	if !ok || ifExpr.Else == nil {
		t.Errorf("expected IfExpr with else on next line, got %#v", s2.Value)
	}
}

func TestParseClosuresUnitWithAttrAndContextualIdents(t *testing.T) {
	src := `module test.misc

pub effect Clock {
    fn now() -> Int64
}

pub fn misc(c: Clock) -> Int32
    effects { uses(c) }
{
    let u = ()
    let c0 = () => 1
    let c1 = (x) => x + 1
    let c2 = (x: Int32, y: Int32) => {
        return x + y
    }
    let c3 = (f: fn(Int32) -> Bool) => f(1)

    let task = 1
    let scope = 2
    let mut assert = 3
    assert += 1
    let forall = 4
    let exists = 5
    let implies = 6
    let type = 7
    let state = 8
    let actor = 9
    let result = 10

    @why("override clock in shadow test")
    with { Clock: c } {
        let _ = Clock.now()
    }

    let emptyWith = with {} {
        42
    }

    let m = match task {
        -1 | 0 => 0,
        1 => 1,
        _ => 2,
    }
    assert m >= 0
    assert(m)
    let retWith = @why("expr-pos shadow")
    with { Clock: c } {
        Clock.now()
    }
    let _ = retWith
    return task + scope + assert + forall + exists + implies + type + state + actor + result + emptyWith + m
}
`
	file, diags := Parse("misc.sheer", src)
	if len(diags) != 0 {
		t.Fatalf("unexpected diagnostics:\n%s", formatDiags(diags))
	}

	fn := file.Decls[1].(*FnDecl)
	if _, ok := fn.Body.Stmts[0].(*LetStmt).Value.(*UnitLit); !ok {
		t.Errorf("expected UnitLit, got %T", fn.Body.Stmts[0].(*LetStmt).Value)
	}
	for i := 1; i <= 4; i++ {
		if _, ok := fn.Body.Stmts[i].(*LetStmt).Value.(*ClosureExpr); !ok {
			t.Errorf("stmt[%d]: expected ClosureExpr, got %T", i, fn.Body.Stmts[i].(*LetStmt).Value)
		}
	}

	// Verify `assert += 1` parsed as AssignStmt, not AssertStmt.
	assignStmt, ok := fn.Body.Stmts[8].(*AssignStmt)
	if !ok || assignStmt.Op != TokPlusAssign {
		t.Errorf("expected AssignStmt(+=) for `assert += 1`, got %T", fn.Body.Stmts[8])
	}

	// Verify `@why(...) with { ... } { ... }` parsed as ExprStmt(WithExpr) with Attrs.
	withStmt, ok := fn.Body.Stmts[16].(*ExprStmt)
	if !ok {
		t.Fatalf("expected ExprStmt for annotated with, got %T", fn.Body.Stmts[16])
	}
	we, ok := withStmt.Expr.(*WithExpr)
	if !ok || len(we.Attrs) != 1 || we.Attrs[0].Name != "why" {
		t.Errorf("expected WithExpr with @why attr, got %#v", withStmt.Expr)
	}

	// Verify empty `with {} { 42 }` parsed cleanly with 0 bindings so linter can flag it.
	emptyWithStmt := fn.Body.Stmts[17].(*LetStmt)
	ewe, ok := emptyWithStmt.Value.(*WithExpr)
	if !ok || len(ewe.Bindings) != 0 {
		t.Errorf("expected empty WithExpr, got %#v", emptyWithStmt.Value)
	}

	// Verify `assert m >= 0` and `assert(m)` both parse as AssertStmt.
	if _, ok := fn.Body.Stmts[19].(*AssertStmt); !ok {
		t.Errorf("expected AssertStmt for `assert m >= 0`, got %T", fn.Body.Stmts[19])
	}
	assertParenStmt, ok := fn.Body.Stmts[20].(*AssertStmt)
	if !ok {
		t.Fatalf("expected AssertStmt for `assert(m)`, got %T", fn.Body.Stmts[20])
	}
	if _, ok := assertParenStmt.Expr.(*ParenExpr); !ok {
		t.Errorf("expected ParenExpr inside AssertStmt for `assert(m)`, got %T", assertParenStmt.Expr)
	}

	// Verify expression-position `@why(...) with { ... } { ... }`.
	retWithLet := fn.Body.Stmts[21].(*LetStmt)
	retWithExpr, ok := retWithLet.Value.(*WithExpr)
	if !ok || len(retWithExpr.Attrs) != 1 || retWithExpr.Attrs[0].Name != "why" {
		t.Errorf("expected annotated WithExpr in let RHS, got %#v", retWithLet.Value)
	}
}

func TestParseBareStructLitForbidden(t *testing.T) {
	cases := []struct {
		name string
		src  string
	}{
		{
			name: "if_header",
			src: `module t
fn f(p: Point) -> Bool {
    if Point { x: 1 } == p {
        return true
    }
    return false
}
`,
		},
		{
			name: "if_header_empty_struct",
			src: `module t
fn f(e: Empty) -> Bool {
    if Empty {} == e {
        return true
    }
    return false
}
`,
		},
		{
			name: "while_header",
			src: `module t
fn f(p: Point) {
    while Point { x: 1 } == p {
        return
    }
}
`,
		},
		{
			name: "for_header",
			src: `module t
fn f() {
    for x in Point { x: 1 }.items {
        return
    }
}
`,
		},
		{
			name: "match_header",
			src: `module t
fn f() -> Int32 {
    return match Point { x: 1 } {
        _ => 0,
    }
}
`,
		},
		{
			name: "requires_clause",
			src: `module t
fn f(p: Point) -> Bool
    requires Point { x: 1 } == p
{
    return true
}
`,
		},
		{
			name: "ensures_clause",
			src: `module t
fn f() -> Point
    ensures result == Point { x: 1 }
{
    return Point { x: 1 }
}
`,
		},
		{
			name: "where_clause",
			src: `module t
type Wrapped(Point) where value == Point { x: 1 }
`,
		},
		{
			name: "invariant_clause",
			src: `module t
fn f(p: Point) {
    while true
        invariant p == Point { x: 1 }
    {
        return
    }
}
`,
		},
		{
			name: "decreases_clause",
			src: `module t
fn f() {
    while true
        decreases Point { x: 1 }.x
    {
        return
    }
}
`,
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			_, diags := Parse(tc.name+".sheer", tc.src)
			if !hasDiagCode(diags, "SHR-PARSE-STRUCTLIT-001") {
				t.Fatalf("expected SHR-PARSE-STRUCTLIT-001 for %s, got:\n%s", tc.name, formatDiags(diags))
			}
		})
	}
}

func TestParseForbiddenAwaitMemberNames(t *testing.T) {
	cases := []struct {
		name string
		src  string
	}{
		{
			name: "struct_field",
			src:  "module t\nstruct S {\n    await: Int32,\n}\n",
		},
		{
			name: "actor_state",
			src:  "module t\nactor A() {\n    state await: Int32 = 0\n}\n",
		},
		{
			name: "actor_method",
			src:  "module t\nactor A() {\n    pub fn await(self) {}\n}\n",
		},
		{
			name: "impl_method",
			src:  "module t\nimpl E for T {\n    fn await(self) {}\n}\n",
		},
		{
			name: "effect_op",
			src:  "module t\neffect E {\n    fn await() -> Int32\n}\n",
		},
		{
			name: "interface_method",
			src:  "module t\ninterface I {\n    fn await(self) -> Int32\n}\n",
		},
		{
			name: "associated_fn",
			src:  "module t\npub fn Foo.await() {}\n",
		},
		{
			name: "value_method",
			src:  "module t\npub fn await(self: Foo) {}\n",
		},
		{
			name: "enum_variant",
			src:  "module t\nenum E {\n    await,\n}\n",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			_, diags := Parse(tc.name+".sheer", tc.src)
			if !hasDiagCode(diags, "SHR-PARSE-MEMBER-001") {
				t.Fatalf("expected SHR-PARSE-MEMBER-001 for %s, got:\n%s", tc.name, formatDiags(diags))
			}
		})
	}
}

func TestParseSemicolonAndLexErrorsSurfaced(t *testing.T) {
	t.Run("semicolon", func(t *testing.T) {
		src := "module t\nfn f() {\n    let x = 1;\n}\n"
		_, diags := Parse("semi.sheer", src)
		if !hasDiagCode(diags, "SHR-PARSE-SEMI-001") {
			t.Fatalf("expected SHR-PARSE-SEMI-001, got:\n%s", formatDiags(diags))
		}
	})

	t.Run("lex_errors_surfaced", func(t *testing.T) {
		src := "module t\n// line comment\n/* block comment */\nfn f() {\n    let x = Foo::bar()\n}\n"
		_, diags := Parse("lex.sheer", src)
		for _, want := range []string{"SHR-LEX-COMMENT-001", "SHR-LEX-COMMENT-002", "SHR-LEX-SEP-001"} {
			if !hasDiagCode(diags, want) {
				t.Errorf("expected %s in diagnostics, got:\n%s", want, formatDiags(diags))
			}
		}
	})
}

func TestParseSyntaxErrorsAndCleanTermination(t *testing.T) {
	cases := []struct {
		name string
		src  string
	}{
		{
			name: "missing_module",
			src:  "pub struct Point { pub x: Int32 }\n",
		},
		{
			name: "malformed_decl",
			src:  "module t\n12345\nfn ok() { return }\n",
		},
		{
			name: "unclosed_block",
			src:  "module t\nfn f() {\n    let x = 1\n",
		},
		{
			name: "unclosed_struct",
			src:  "module t\nstruct S {\n    a: Int32,\n",
		},
		{
			name: "unclosed_match",
			src:  "module t\nfn f(x: Int32) -> Int32 {\n    return match x {\n        1 => 2,\n",
		},
		{
			name: "unclosed_call_and_generics",
			src:  "module t\nfn f<T(x: List<Int32) {\n    foo(1, 2\n}\n",
		},
		{
			name: "effect_op_with_body",
			src:  "module t\neffect E {\n    fn op() -> Int32 {\n        return 1\n    }\n}\n",
		},
		{
			name: "empty_file",
			src:  "",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			file, diags := Parse(tc.name+".sheer", tc.src)
			if file == nil {
				t.Fatalf("expected non-nil File even on syntax errors")
			}
			if !hasDiagCode(diags, "SHR-PARSE-SYNTAX-001") {
				t.Fatalf("expected SHR-PARSE-SYNTAX-001 for %s, got:\n%s", tc.name, formatDiags(diags))
			}
		})
	}
}

func TestParseAuditP0AndP1Fixes(t *testing.T) {
	t.Run("P0_1_newline_continuation_inside_delimiters", func(t *testing.T) {
		src := `module test.delim

struct P {
    x: Int32,
}

fn f(a: Bool, b: Bool, n: Int32, m: Int32) -> Int32
    requires (a
        || b)
{
    let x = g(n
        + m)
    let xs = [n
        + m]
    let p = P {
        x: n
            + m,
    }
    let y = g({
        let z = n
        z
    })
    let ch = (xs
        [0])
    return x + p.x + y + ch
}
`
		file, diags := Parse("delim.sheer", src)
		if len(diags) != 0 {
			t.Fatalf("expected 0 diagnostics, got:\n%s", formatDiags(diags))
		}
		fn := file.Decls[1].(*FnDecl)
		// Verify nested statement block inside call `g({ let z = n\n z })` has 2 statements.
		yLet := fn.Body.Stmts[3].(*LetStmt)
		yCall := yLet.Value.(*CallExpr)
		innerBlock, ok := yCall.Args[0].Value.(*BlockExpr)
		if !ok || len(innerBlock.Stmts) != 2 {
			t.Fatalf("expected nested BlockExpr with 2 statements, got %#v", yCall.Args[0].Value)
		}
	})

	t.Run("P0_2_assert_parens_and_brackets", func(t *testing.T) {
		src := `module test.assert_forms

fn f(a: Int32, b: Int32, xs: List<Int32>, flag: Bool) -> Int32 {
    assert (a + b) * 2 > 0
    assert (a > 0) implies (b > 0)
    assert [1, 2] == xs
    assert !flag
    let mut assert = 1
    assert += 1
    return assert
}
`
		file, diags := Parse("assert.sheer", src)
		if len(diags) != 0 {
			t.Fatalf("expected 0 diagnostics, got:\n%s", formatDiags(diags))
		}
		fn := file.Decls[0].(*FnDecl)
		if len(fn.Body.Stmts) != 7 {
			t.Fatalf("expected 7 statements, got %d", len(fn.Body.Stmts))
		}
		for i := 0; i < 4; i++ {
			if _, ok := fn.Body.Stmts[i].(*AssertStmt); !ok {
				t.Errorf("stmt[%d]: expected *AssertStmt, got %T", i, fn.Body.Stmts[i])
			}
		}
		if _, ok := fn.Body.Stmts[4].(*LetStmt); !ok {
			t.Errorf("stmt[4]: expected *LetStmt, got %T", fn.Body.Stmts[4])
		}
		if asgn, ok := fn.Body.Stmts[5].(*AssignStmt); !ok || asgn.Op != TokPlusAssign {
			t.Errorf("stmt[5]: expected AssignStmt(+=), got %#v", fn.Body.Stmts[5])
		}
		if ret, ok := fn.Body.Stmts[6].(*ReturnStmt); !ok {
			t.Errorf("stmt[6]: expected *ReturnStmt, got %T", fn.Body.Stmts[6])
		} else if id, ok := ret.Value.(*IdentExpr); !ok || id.Name != "assert" {
			t.Errorf("stmt[6]: expected return assert, got %#v", ret.Value)
		}
	})

	t.Run("P0_3_closure_inside_quantifier_domain", func(t *testing.T) {
		src := `module test.quant_closure

fn f(xs: List<Int32>) -> Bool
    ensures forall x in xs.map((y) => y + 1) => x > 0
{
    return true
}
`
		file, diags := Parse("quant_closure.sheer", src)
		if len(diags) != 0 {
			t.Fatalf("expected 0 diagnostics, got:\n%s", formatDiags(diags))
		}
		fn := file.Decls[0].(*FnDecl)
		q, ok := fn.Contracts[0].Expr.(*QuantifierExpr)
		if !ok || q.Kind != "forall" || q.Var != "x" {
			t.Fatalf("expected QuantifierExpr, got %#v", fn.Contracts[0].Expr)
		}
		call, ok := q.Domain.(*CallExpr)
		if !ok || len(call.Args) != 1 {
			t.Fatalf("expected CallExpr domain, got %#v", q.Domain)
		}
		if _, ok := call.Args[0].Value.(*ClosureExpr); !ok {
			t.Fatalf("expected ClosureExpr arg inside quantifier domain, got %T", call.Args[0].Value)
		}
	})

	t.Run("P1_1_empty_block_followed_by_unary_minus", func(t *testing.T) {
		src := `module test.empty_block

fn f(done: Bool, running: Bool, x: Int32) -> Int32 {
    if done {}
    -x
    while running {}
    -1
    return x
}
`
		file, diags := Parse("empty_block.sheer", src)
		if len(diags) != 0 {
			t.Fatalf("expected 0 diagnostics, got:\n%s", formatDiags(diags))
		}
		fn := file.Decls[0].(*FnDecl)
		if len(fn.Body.Stmts) != 5 {
			t.Fatalf("expected 5 statements, got %d", len(fn.Body.Stmts))
		}
	})

	t.Run("P1_2_recursion_depth_cap", func(t *testing.T) {
		cases := []struct {
			name string
			src  string
		}{
			{
				name: "100k_parens",
				src:  "module t\nfn f() {\n    let x = " + strings.Repeat("(", 100000) + "1" + strings.Repeat(")", 100000) + "\n}\n",
			},
			{
				name: "100k_unary_minus",
				src:  "module t\nfn f() {\n    let x = " + strings.Repeat("-", 100000) + "1\n}\n",
			},
			{
				name: "100k_nested_types",
				src:  "module t\nconst X: " + strings.Repeat("List<", 1000) + "Int32" + strings.Repeat(">", 1000) + " = []\n",
			},
		}
		for _, tc := range cases {
			t.Run(tc.name, func(t *testing.T) {
				file, diags := Parse(tc.name+".sheer", tc.src)
				if file == nil {
					t.Fatalf("expected non-nil File")
				}
				if !hasDiagCode(diags, "SHR-PARSE-DEPTH-001") {
					t.Fatalf("expected SHR-PARSE-DEPTH-001 for %s, got:\n%s", tc.name, formatDiags(diags))
				}
			})
		}
	})

	t.Run("P1_3_contextual_pub_struct_field", func(t *testing.T) {
		src := `module test.pub_field

struct S1 {
    pub: Bool,
}

struct S2 {
    pub pub: Bool,
}
`
		file, diags := Parse("pub_field.sheer", src)
		if len(diags) != 0 {
			t.Fatalf("expected 0 diagnostics, got:\n%s", formatDiags(diags))
		}
		s1 := file.Decls[0].(*StructDecl)
		if len(s1.Fields) != 1 || s1.Fields[0].Pub || s1.Fields[0].Name != "pub" {
			t.Errorf("unexpected S1 field: %+v", s1.Fields)
		}
		s2 := file.Decls[1].(*StructDecl)
		if len(s2.Fields) != 1 || !s2.Fields[0].Pub || s2.Fields[0].Name != "pub" {
			t.Errorf("unexpected S2 field: %+v", s2.Fields)
		}
	})

	t.Run("P1_6_unambiguous_fn_return_type_effects", func(t *testing.T) {
		src := `module test.fn_ret_effects

fn f1() -> fn(Int32) -> Int32 effects { Db } {
    return (x) => x
}

fn f2() -> fn(Int32) -> Int32
    effects { Db }
{
    return (x) => x
}

fn f3() -> (fn(Int32) -> Int32 effects { Db }) {
    return (x) => x
}

fn f4() -> (fn(Int32) -> Int32
    effects { Db })
{
    return (x) => x
}

fn f5(op: fn() -> Int32 effects { Eff }) -> Int32
    effects { Eff }
{
    return op()
}
`
		file, diags := Parse("fn_ret_effects.sheer", src)
		if len(diags) != 0 {
			t.Fatalf("expected 0 diagnostics, got:\n%s", formatDiags(diags))
		}
		// f1 and f2: effects { Db } attaches to the outer FnDecl, NOT the returned FnType.
		for idx := 0; idx < 2; idx++ {
			fn := file.Decls[idx].(*FnDecl)
			if fn.Effects == nil || len(fn.Effects.Items) != 1 {
				t.Errorf("f%d: expected Effects on FnDecl, got %+v", idx+1, fn.Effects)
			}
			rt, ok := fn.ReturnType.(*FnType)
			if !ok {
				t.Fatalf("f%d: expected *FnType return type, got %T", idx+1, fn.ReturnType)
			}
			if rt.Effects != nil {
				t.Errorf("f%d: expected nil Effects on returned FnType, got %+v", idx+1, rt.Effects)
			}
		}
		// f3 and f4: ParenType attaches effects { Db } to the returned FnType, NOT outer FnDecl.
		for idx := 2; idx < 4; idx++ {
			fn := file.Decls[idx].(*FnDecl)
			if fn.Effects != nil {
				t.Errorf("f%d: expected nil Effects on outer FnDecl, got %+v", idx+1, fn.Effects)
			}
			pt, ok := fn.ReturnType.(*ParenType)
			if !ok {
				t.Fatalf("f%d: expected *ParenType return type, got %T", idx+1, fn.ReturnType)
			}
			rt, ok := pt.Inner.(*FnType)
			if !ok || rt.Effects == nil || len(rt.Effects.Items) != 1 {
				t.Errorf("f%d: expected inner FnType with Effects, got %#v", idx+1, pt.Inner)
			}
		}
		// f5: parameter FnType still parses inline effects { Eff }.
		f5 := file.Decls[4].(*FnDecl)
		opTy, ok := f5.Params[0].Type.(*FnType)
		if !ok || opTy.Effects == nil || len(opTy.Effects.Items) != 1 {
			t.Errorf("f5: expected param FnType with Effects, got %#v", f5.Params[0].Type)
		}
	})
}

func TestParseAuditP2Hardening(t *testing.T) {
	t.Run("empty_lists_rejected", func(t *testing.T) {
		cases := []struct {
			name string
			src  string
		}{
			{"empty_type_args", "module t\nconst X: List<> = []\n"},
			{"empty_struct_type_params", "module t\nstruct S<> {\n    x: Int32,\n}\n"},
			{"empty_fn_type_params", "module t\nfn f<>() {}\n"},
			{"empty_enum_variant_parens", "module t\nenum E {\n    Vip(),\n}\n"},
		}
		for _, tc := range cases {
			t.Run(tc.name, func(t *testing.T) {
				_, diags := Parse(tc.name+".sheer", tc.src)
				if !hasDiagCode(diags, "SHR-PARSE-SYNTAX-001") {
					t.Fatalf("expected SHR-PARSE-SYNTAX-001 for %s, got:\n%s", tc.name, formatDiags(diags))
				}
			})
		}
	})

	t.Run("ge_split_after_generics", func(t *testing.T) {
		src := `module t

const X: List<Int32>= []
const Y: List<List<Int32>>= []
`
		file, diags := Parse("ge_split.sheer", src)
		if len(diags) != 0 {
			t.Fatalf("expected 0 diagnostics, got:\n%s", formatDiags(diags))
		}
		if len(file.Decls) != 2 {
			t.Fatalf("expected 2 decls, got %d", len(file.Decls))
		}
	})

	t.Run("missing_top_level_separators", func(t *testing.T) {
		cases := []struct {
			name string
			src  string
		}{
			{"module_and_import_same_line", "module a import b\n"},
			{"import_and_import_same_line", "module a\nimport b import c\n"},
			{"const_and_fn_same_line", "module a\nconst A: Int32 = 1 fn f() {}\n"},
			{"fn_and_fn_same_line", "module a\nfn f() {} fn g() {}\n"},
		}
		for _, tc := range cases {
			t.Run(tc.name, func(t *testing.T) {
				_, diags := Parse(tc.name+".sheer", tc.src)
				if !hasDiagCode(diags, "SHR-PARSE-SYNTAX-001") {
					t.Fatalf("expected SHR-PARSE-SYNTAX-001 for %s, got:\n%s", tc.name, formatDiags(diags))
				}
			})
		}
	})

	t.Run("actor_member_ordering", func(t *testing.T) {
		badCases := []struct {
			name string
			src  string
		}{
			{
				name: "state_after_invariant",
				src: `module t
actor A() {
    invariant true
    state x: Int32 = 0
}
`,
			},
			{
				name: "state_after_method",
				src: `module t
actor A() {
    pub fn get(self) -> Int32 {
        return 0
    }
    state x: Int32 = 0
}
`,
			},
			{
				name: "invariant_after_method",
				src: `module t
actor A() {
    state x: Int32 = 0
    pub fn get(self) -> Int32 {
        return 0
    }
    invariant x >= 0
}
`,
			},
		}
		for _, tc := range badCases {
			t.Run(tc.name, func(t *testing.T) {
				_, diags := Parse(tc.name+".sheer", tc.src)
				if !hasDiagCode(diags, "SHR-PARSE-ORDER-001") {
					t.Fatalf("expected SHR-PARSE-ORDER-001 for %s, got:\n%s", tc.name, formatDiags(diags))
				}
			})
		}
	})

	t.Run("struct_lit_in_header_via_closure", func(t *testing.T) {
		badSrc := `module t
fn f(c: fn(Int32) -> P) {
    while c == (y) => P { a: 1 } {
        return
    }
}
`
		_, diags := Parse("closure_hdr_bad.sheer", badSrc)
		if !hasDiagCode(diags, "SHR-PARSE-STRUCTLIT-001") {
			t.Fatalf("expected SHR-PARSE-STRUCTLIT-001, got:\n%s", formatDiags(diags))
		}

		// Block-bodied and parenthesized closure bodies still allow struct literals.
		okSrc := `module t
fn f(c: fn(Int32) -> P) {
    while c == (y) => { P { a: 1 } } {
        return
    }
    while c == (y) => (P { a: 1 }) {
        return
    }
}
`
		_, okDiags := Parse("closure_hdr_ok.sheer", okSrc)
		if len(okDiags) != 0 {
			t.Fatalf("expected 0 diagnostics, got:\n%s", formatDiags(okDiags))
		}
	})

	t.Run("P1A_multiline_match_without_trailing_comma", func(t *testing.T) {
		cases := []struct {
			name string
			src  string
		}{
			{
				name: "expr_arm_no_trailing_comma",
				src: `module t
fn f(x: Int32) -> Int32 {
    return match x {
        0 => 1,
        _ => 2
    }
}
`,
			},
			{
				name: "block_arm_no_trailing_comma",
				src: `module t
fn f(x: Int32) -> Int32 {
    return match x {
        0 => {
            1
        }
        _ => {
            2
        }
    }
}
`,
			},
			{
				name: "ensures_match_no_trailing_comma",
				src: `module t
fn f(x: Int32) -> Result<Int32, String>
    ensures match result {
        Ok(v) => v >= 0,
        Err(_) => true
    }
{
    return Ok(x)
}
`,
			},
		}
		for _, tc := range cases {
			t.Run(tc.name, func(t *testing.T) {
				_, diags := Parse(tc.name+".sheer", tc.src)
				if len(diags) != 0 {
					t.Fatalf("expected 0 diagnostics for %s, got:\n%s", tc.name, formatDiags(diags))
				}
			})
		}
	})

	t.Run("P2_1_empty_block_followed_by_postfix_or_binary", func(t *testing.T) {
		okCases := []struct {
			name string
			src  string
		}{
			{
				name: "if_empty_block_dot_postfix",
				src: `module t
fn f(done: Bool) {
    if done {}.foo()
}
`,
			},
			{
				name: "if_empty_block_in_call_plus",
				src: `module t
fn f(done: Bool) {
    g(if done {} + 1)
}
`,
			},
			{
				name: "match_empty_block_in_parens_minus",
				src: `module t
fn f(x: Int32) {
    let _ = (match x {} - 1)
}
`,
			},
		}
		for _, tc := range okCases {
			t.Run(tc.name, func(t *testing.T) {
				f1, diags1 := Parse(tc.name+".sheer", tc.src)
				if len(diags1) != 0 {
					t.Fatalf("expected 0 diagnostics for %s, got:\n%s", tc.name, formatDiags(diags1))
				}
				out1 := Format(f1)
				f2, diags2 := Parse(tc.name+"_fmt.sheer", out1)
				if len(diags2) != 0 {
					t.Fatalf("re-parse failed for %s:\n%s\ndiags:\n%s", tc.name, out1, formatDiags(diags2))
				}
				if out2 := Format(f2); out1 != out2 {
					t.Fatalf("non-idempotent format for %s:\n--- out1 ---\n%s\n--- out2 ---\n%s", tc.name, out1, out2)
				}
			})
		}

		// Disallowed bare empty struct literals in headers & contracts MUST still be rejected.
		badCases := []struct {
			name string
			src  string
		}{
			{
				name: "if_empty_struct_lit",
				src: `module t
fn f(e: Empty) {
    if Empty {} == e {
        return
    }
}
`,
			},
			{
				name: "where_empty_struct_lit",
				src: `module t
type T(Empty) where Empty {} == value
`,
			},
		}
		for _, tc := range badCases {
			t.Run(tc.name, func(t *testing.T) {
				_, diags := Parse(tc.name+".sheer", tc.src)
				if !hasDiagCode(diags, "SHR-PARSE-STRUCTLIT-001") {
					t.Fatalf("expected SHR-PARSE-STRUCTLIT-001 for %s, got:\n%s", tc.name, formatDiags(diags))
				}
			})
		}
	})
}

func TestParseBodylessImplAndAssocFn(t *testing.T) {
	t.Run("bodyless_impl_method_and_roundtrip", func(t *testing.T) {
		src := `module std.net.http

pub struct HttpRequest {
    pub path: String,
}

pub struct HttpResponse {
    pub status: Int32,
}

pub struct HttpServer {}

pub fn HttpServer.default() -> HttpServer

pub effect Http {
    fn listen<effects E>(addr: String, handler: fn(HttpRequest) -> HttpResponse effects { suspends, E }) -> Result<Unit, String>
        effects { suspends, E }
}

impl Http for HttpServer
    effects { Net }
{
    fn listen<effects E>(self, addr: String, handler: fn(HttpRequest) -> HttpResponse effects { suspends, E }) -> Result<Unit, String>
        effects { Net, suspends, E }
}
`
		file, diags := Parse("http.sheer", src)
		if len(diags) != 0 {
			t.Fatalf("expected 0 diagnostics, got:\n%s", formatDiags(diags))
		}
		if len(file.Decls) != 6 {
			t.Fatalf("expected 6 decls, got %d", len(file.Decls))
		}

		assocFn, ok := file.Decls[3].(*FnDecl)
		if !ok || assocFn.ReceiverType != "HttpServer" || assocFn.Name != "default" {
			t.Fatalf("expected HttpServer.default FnDecl, got %#v", file.Decls[3])
		}
		if assocFn.Body != nil {
			t.Fatalf("expected nil body on HttpServer.default, got %#v", assocFn.Body)
		}

		implDecl, ok := file.Decls[5].(*ImplDecl)
		if !ok || len(implDecl.Methods) != 1 {
			t.Fatalf("expected ImplDecl with 1 method, got %#v", file.Decls[5])
		}
		if implDecl.Methods[0].Body != nil {
			t.Fatalf("expected nil body on impl Http for HttpServer.listen, got %#v", implDecl.Methods[0].Body)
		}

		out1, fmtDiags1 := FormatSource("http.sheer", src)
		if len(fmtDiags1) != 0 {
			t.Fatalf("FormatSource failed: %s", formatDiags(fmtDiags1))
		}
		if out1 != src {
			t.Fatalf("FormatSource mismatch:\n--- got ---\n%s\n--- want ---\n%s", out1, src)
		}
		out2, fmtDiags2 := FormatSource("http_fmt.sheer", out1)
		if len(fmtDiags2) != 0 || out2 != out1 {
			t.Fatalf("FormatSource not idempotent")
		}
	})

	t.Run("bodyless_assoc_fn_at_eof", func(t *testing.T) {
		src := `module t

pub struct HttpServer {}

pub fn HttpServer.default() -> HttpServer
`
		file, diags := Parse("eof.sheer", src)
		if len(diags) != 0 {
			t.Fatalf("expected 0 diagnostics, got:\n%s", formatDiags(diags))
		}
		fn := file.Decls[1].(*FnDecl)
		if fn.Body != nil {
			t.Fatalf("expected nil body, got %#v", fn.Body)
		}
		out1, d1 := FormatSource("eof.sheer", src)
		if len(d1) != 0 || out1 != src {
			t.Fatalf("FormatSource failed or mismatched: diags=%v\n%s", d1, out1)
		}
	})

	t.Run("rejected_bodyless_forms", func(t *testing.T) {
		badCases := []struct {
			name string
			src  string
		}{
			{
				name: "plain_top_level_fn_bodyless",
				src: `module t

pub fn foo() -> Int32
`,
			},
			{
				name: "plain_top_level_fn_bodyless_before_next_decl",
				src: `module t

pub fn foo() -> Int32

pub fn bar() -> Int32 {
    return 1
}
`,
			},
			{
				name: "actor_method_bodyless",
				src: `module t

actor Counter() {
    state n: Int32 = 0

    pub fn get(self) -> Int32
}
`,
			},
			{
				name: "same_line_garbage_after_bodyless_impl_method",
				src: `module t

impl I for T {
    fn foo(self) -> Int32 = 1
}
`,
			},
			{
				name: "same_line_garbage_after_bodyless_assoc_fn",
				src: `module t

pub fn T.default() -> T = 1
`,
			},
			{
				name: "same_line_second_decl_after_bodyless_assoc_fn",
				src: `module t

pub fn T.default() -> T pub fn bar() {}
`,
			},
		}
		for _, tc := range badCases {
			t.Run(tc.name, func(t *testing.T) {
				_, diags := Parse(tc.name+".sheer", tc.src)
				if !hasDiagCode(diags, "SHR-PARSE-SYNTAX-001") {
					t.Fatalf("expected SHR-PARSE-SYNTAX-001 for %s, got:\n%s", tc.name, formatDiags(diags))
				}
			})
		}
	})
}
