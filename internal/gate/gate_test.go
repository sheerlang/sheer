package gate

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/sheerlang/sheer/internal/codegen"
)

func repoRoot(t *testing.T) string {
	t.Helper()
	root, err := filepath.Abs(filepath.Join("..", ".."))
	if err != nil {
		t.Fatalf("resolve repo root: %v", err)
	}
	return root
}

func hasCode(vs []Violation, code string) bool {
	for _, v := range vs {
		if v.Code == code {
			return true
		}
	}
	return false
}

func TestRepoPassesAllGateChecks(t *testing.T) {
	root := repoRoot(t)
	rep := CheckAll(root)
	if !rep.OK() {
		for _, v := range rep.Violations {
			t.Errorf("unexpected violation: %s", v.String())
		}
	}
}

func TestKeywordsValidAndNegativeCases(t *testing.T) {
	validTOML := `
[meta]
spec_version = "0.1"

[hard]
keywords = ["fn", "let", "mut", "self", "if", "else", "match", "while", "for", "in", "return", "true", "false", "spawn", "with"]

[contextual]
declaration = ["module", "import", "as", "pub", "struct", "enum", "type", "const", "effect", "interface", "impl", "actor"]
clause_and_effect = ["where", "effects", "uses", "suspends", "stateful", "requires", "ensures", "result", "invariant", "decreases", "state", "old", "implies", "forall", "exists", "assert", "task", "scope", "await"]
forbidden_as_member_name = ["await"]

[attributes]
standard = ["doc", "why", "sensitive", "test", "exclusive", "idempotent", "sealed"]

[retired]
forbidden = ["move", "Host", "@approved", "unsafe"]
`

	if vs := CheckKeywordsContent("spec/keywords.toml", validTOML); len(vs) != 0 {
		t.Fatalf("expected valid keywords.toml to pass, got: %v", vs)
	}

	t.Run("duplicate hard keyword", func(t *testing.T) {
		bad := strings.Replace(validTOML, `"with"`, `"fn"`, 1)
		vs := CheckKeywordsContent("spec/keywords.toml", bad)
		if !hasCode(vs, "SHR-GATE-KW-007") {
			t.Fatalf("expected SHR-GATE-KW-007 for duplicate keyword, got: %v", vs)
		}
	})

	t.Run("wrong hard keyword count", func(t *testing.T) {
		bad := strings.Replace(validTOML, `"with"`, `"with", "extra"`, 1)
		vs := CheckKeywordsContent("spec/keywords.toml", bad)
		if !hasCode(vs, "SHR-GATE-KW-003") {
			t.Fatalf("expected SHR-GATE-KW-003 for wrong hard count, got: %v", vs)
		}
	})

	t.Run("overlap between hard and contextual", func(t *testing.T) {
		bad := strings.Replace(validTOML, `"actor"`, `"with"`, 1)
		vs := CheckKeywordsContent("spec/keywords.toml", bad)
		if !hasCode(vs, "SHR-GATE-KW-008") {
			t.Fatalf("expected SHR-GATE-KW-008 for hard/contextual overlap, got: %v", vs)
		}
	})

	t.Run("overlap between contextual and retired", func(t *testing.T) {
		bad := strings.Replace(validTOML, `"Host"`, `"state"`, 1)
		vs := CheckKeywordsContent("spec/keywords.toml", bad)
		if !hasCode(vs, "SHR-GATE-KW-008") {
			t.Fatalf("expected SHR-GATE-KW-008 for contextual/retired overlap, got: %v", vs)
		}
	})

	t.Run("wrong attribute count", func(t *testing.T) {
		bad := strings.Replace(validTOML, `"sealed"`, `"sealed", "extra"`, 1)
		vs := CheckKeywordsContent("spec/keywords.toml", bad)
		if !hasCode(vs, "SHR-GATE-KW-005") {
			t.Fatalf("expected SHR-GATE-KW-005 for wrong attribute count, got: %v", vs)
		}
	})

	t.Run("missing await in forbidden_as_member_name", func(t *testing.T) {
		bad := strings.Replace(validTOML, `forbidden_as_member_name = ["await"]`, `forbidden_as_member_name = []`, 1)
		vs := CheckKeywordsContent("spec/keywords.toml", bad)
		if !hasCode(vs, "SHR-GATE-KW-009") {
			t.Fatalf("expected SHR-GATE-KW-009 when await missing, got: %v", vs)
		}
	})
}

func TestGoPurityChecks(t *testing.T) {
	t.Run("rejects import unsafe", func(t *testing.T) {
		src := `package sample
import "unsafe"
var _ = unsafe.Sizeof(0)
`
		vs := CheckGoFile("internal/gate/bad.go", []byte(src))
		if !hasCode(vs, "SHR-GATE-GO-001") {
			t.Fatalf("expected SHR-GATE-GO-001 for import unsafe, got: %v", vs)
		}
	})

	t.Run("rejects import C", func(t *testing.T) {
		src := `package sample
import "C"
func f() {}
`
		vs := CheckGoFile("internal/cst/cgo.go", []byte(src))
		if !hasCode(vs, "SHR-GATE-GO-001") {
			t.Fatalf("expected SHR-GATE-GO-001 for import C, got: %v", vs)
		}
	})

	t.Run("rejects raw map range in deterministic core package", func(t *testing.T) {
		src := `package codegen

type Emitter struct {
	symbols map[string]int
}

func emit(entries map[string]string, e Emitter) {
	for k, v := range entries {
		_, _ = k, v
	}
	local := make(map[string]int)
	for k := range local {
		_ = k
	}
	for k := range e.symbols {
		_ = k
	}
}
`
		vs := CheckGoFile("internal/codegen/emit.go", []byte(src))
		count := 0
		for _, v := range vs {
			if v.Code == "SHR-GATE-GO-002" {
				count++
			}
		}
		if count != 3 {
			t.Fatalf("expected 3 SHR-GATE-GO-002 violations, got %d: %v", count, vs)
		}
	})

	t.Run("allows sorted slice iteration in deterministic core package", func(t *testing.T) {
		src := `package verify

import (
	"maps"
	"slices"
)

func check(entries map[string]int) int {
	total := 0
	for _, k := range slices.Sorted(maps.Keys(entries)) {
		total += entries[k]
	}
	return total
}
`
		vs := CheckGoFile("internal/verify/check.go", []byte(src))
		if len(vs) != 0 {
			t.Fatalf("expected 0 violations for sorted key iteration, got: %v", vs)
		}
	})

	t.Run("rejects raw map range in internal/interp deterministic core package", func(t *testing.T) {
		src := `package interp

func eval(env map[string]int) {
	for k := range env {
		_ = k
	}
}
`
		vs := CheckGoFile("internal/interp/eval.go", []byte(src))
		if !hasCode(vs, "SHR-GATE-GO-002") {
			t.Fatalf("expected SHR-GATE-GO-002 for raw map range in internal/interp/, got: %v", vs)
		}
	})

	t.Run("rejects unsorted maps.Keys and maps.Values range in deterministic core package", func(t *testing.T) {
		src := `package verify

import (
	"maps"
	mymaps "maps"
	"slices"
)

func check(entries map[string]int) int {
	total := 0
	for k := range maps.Keys(entries) {
		total += entries[k]
	}
	for v := range maps.Values(entries) {
		total += v
	}
	for k := range mymaps.Keys(entries) {
		total += entries[k]
	}
	for _, k := range slices.Sorted(maps.Keys(entries)) {
		total += entries[k]
	}
	return total
}
`
		vs := CheckGoFile("internal/verify/maps_iter.go", []byte(src))
		count := 0
		for _, v := range vs {
			if v.Code == "SHR-GATE-GO-002" {
				count++
			}
		}
		if count != 3 {
			t.Fatalf("expected 3 SHR-GATE-GO-002 violations (maps.Keys, maps.Values, mymaps.Keys), got %d: %v", count, vs)
		}
	})

	t.Run("rejects cross-file package map range in deterministic core package dir", func(t *testing.T) {
		tmp := t.TempDir()
		pkgDir := filepath.Join(tmp, "internal", "interp")
		if err := os.MkdirAll(pkgDir, 0o755); err != nil {
			t.Fatalf("mkdir: %v", err)
		}

		decls := `package interp

type SymbolTable map[string]int

type State struct {
	globals SymbolTable
}

var pkgCache = map[string]int{"a": 1}
`
		use := `package interp

func run(st State) {
	for k := range pkgCache {
		_ = k
	}
	for k := range st.globals {
		_ = k
	}
}
`
		if err := os.WriteFile(filepath.Join(pkgDir, "state.go"), []byte(decls), 0o644); err != nil {
			t.Fatalf("write state.go: %v", err)
		}
		if err := os.WriteFile(filepath.Join(pkgDir, "run.go"), []byte(use), 0o644); err != nil {
			t.Fatalf("write run.go: %v", err)
		}

		vs := CheckGoPurity(tmp)
		count := 0
		for _, v := range vs {
			if v.Code == "SHR-GATE-GO-002" {
				count++
			}
		}
		if count != 2 {
			t.Fatalf("expected 2 SHR-GATE-GO-002 violations for cross-file pkgCache and st.globals, got %d: %v", count, vs)
		}
	})

	t.Run("allows raw map range in non-core packages and test files", func(t *testing.T) {
		src := `package codegen

func helper(m map[string]int) {
	for k := range m {
		_ = k
	}
}
`
		if vs := CheckGoFile("internal/codegen/emit_test.go", []byte(src)); len(vs) != 0 {
			t.Fatalf("expected test file to pass, got: %v", vs)
		}
		if vs := CheckGoFile("internal/gate/helper.go", []byte(src)); len(vs) != 0 {
			t.Fatalf("expected non-core package to pass, got: %v", vs)
		}
	})

	t.Run("rejects type-checked complex map range expressions", func(t *testing.T) {
		src := `package sir

func getMap() map[string]int { return nil }

type Base struct {
	embedded map[string]int
}

type Derived struct {
	Base
}

type PtrDerived struct {
	*Base
}

type MapConstraint interface {
	~map[string]int
}

func checkAll(
	mm map[string]map[string]int,
	list []map[string]int,
	mp *map[string]int,
	d Derived,
	pd PtrDerived,
	x any,
) {
	for k := range getMap() {
		_ = k
	}
	for k := range mm["a"] {
		_ = k
	}
	for k := range list[0] {
		_ = k
	}
	for k := range *mp {
		_ = k
	}
	for k := range d.embedded {
		_ = k
	}
	for k := range pd.embedded {
		_ = k
	}
	for k := range x.(map[string]int) {
		_ = k
	}
	switch v := x.(type) {
	case map[string]int:
		for k := range v {
			_ = k
		}
	}
	type localMap map[string]int
	var lm localMap
	for k := range lm {
		_ = k
	}
}

func checkGenericInline[M ~map[string]int](m M) {
	for k := range m {
		_ = k
	}
}

func checkGenericUnion[C ~[]int | ~map[int]string](c C) {
	for k := range c {
		_ = k
	}
}

func checkGenericInterface[M MapConstraint](m M) {
	for k := range m {
		_ = k
	}
}

var pkgFuncLit = func(m map[string]int) {
	for range m {
	}
}
`
		vs := CheckGoFile("internal/sir/complex_maps.go", []byte(src))
		count := 0
		for _, v := range vs {
			if v.Code == "SHR-GATE-GO-002" {
				count++
			}
		}
		if count != 13 {
			t.Fatalf("expected 13 SHR-GATE-GO-002 violations, got %d: %v", count, vs)
		}
	})

	t.Run("rejects maps.All and slices.Collect over unsorted map iterators while allowing Sorted/SortedFunc", func(t *testing.T) {
		src := `package verify

import (
	"maps"
	mymaps "maps"
	"slices"
	myslices "slices"
)

func check(m map[string]int) {
	for k, v := range maps.All(m) {
		_, _ = k, v
	}
	for _, k := range slices.Collect(maps.Keys(m)) {
		_ = k
	}
	for _, v := range slices.Collect(maps.Values(m)) {
		_ = v
	}
	for _, k := range myslices.Collect(mymaps.Keys(m)) {
		_ = k
	}
	for _, k := range slices.Sorted(maps.Keys(m)) {
		_ = k
	}
	for _, k := range slices.SortedFunc(maps.Keys(m), func(a, b string) int { return 0 }) {
		_ = k
	}
}
`
		vs := CheckGoFile("internal/verify/collect_maps.go", []byte(src))
		count := 0
		for _, v := range vs {
			if v.Code == "SHR-GATE-GO-002" {
				count++
			}
		}
		if count != 4 {
			t.Fatalf("expected 4 SHR-GATE-GO-002 violations (maps.All, slices.Collect(Keys/Values), aliased Collect), got %d: %v", count, vs)
		}
	})

	t.Run("avoids false positives on shadowed variables and same-named slice fields", func(t *testing.T) {
		src := `package sir

var pkgMap = map[string]int{"a": 1}

type HasMap struct {
	items map[string]int
}

type HasSlice struct {
	items []string
}

type fakeMaps struct{}

func (fakeMaps) Keys() []string { return nil }

func checkSafe(m map[string]int, hs HasSlice, list []map[string]int) {
	{
		m := []int{1, 2, 3}
		for _, v := range m {
			_ = v
		}
	}
	pkgMap := []string{"x", "y"}
	for _, s := range pkgMap {
		_ = s
	}
	for _, item := range hs.items {
		_ = item
	}
	for _, elem := range list {
		_ = elem
	}
	maps := fakeMaps{}
	for _, k := range maps.Keys() {
		_ = k
	}
}
`
		vs := CheckGoFile("internal/sir/safe_shadow.go", []byte(src))
		if len(vs) != 0 {
			t.Fatalf("expected 0 violations for shadowed non-map vars and slice fields, got: %v", vs)
		}
	})

	t.Run("handles maps and slices containing unresolved imported types", func(t *testing.T) {
		src := `package sir

import "github.com/sheerlang/sheer/internal/cst"

type Table struct {
	files []*cst.File
	index map[string]*cst.Decl
}

func walk(t Table) {
	for _, f := range t.files {
		_ = f
	}
	for k := range t.index {
		_ = k
	}
}
`
		vs := CheckGoFile("internal/sir/imported_types.go", []byte(src))
		count := 0
		for _, v := range vs {
			if v.Code == "SHR-GATE-GO-002" {
				count++
			}
		}
		if count != 1 {
			t.Fatalf("expected exactly 1 SHR-GATE-GO-002 violation (for t.index only, not t.files), got %d: %v", count, vs)
		}
	})

	t.Run("rejects cross-package maps, indirect maps.Keys/Collect, and maps.Clone in multi-package module", func(t *testing.T) {
		tmp := t.TempDir()
		goMod := "module example.com/sheer-test\n\ngo 1.24\n"
		if err := os.WriteFile(filepath.Join(tmp, "go.mod"), []byte(goMod), 0o644); err != nil {
			t.Fatalf("write go.mod: %v", err)
		}

		sirDir := filepath.Join(tmp, "internal", "sir")
		interpDir := filepath.Join(tmp, "internal", "interp")
		if err := os.MkdirAll(sirDir, 0o755); err != nil {
			t.Fatalf("mkdir sir: %v", err)
		}
		if err := os.MkdirAll(interpDir, 0o755); err != nil {
			t.Fatalf("mkdir interp: %v", err)
		}

		sirTypes := `package sir

type Type struct {
	Name string
}

type Module struct {
	Types map[string]*Type
}

type NamedMap map[string]int

func GetMap() map[string]int {
	return map[string]int{"a": 1}
}
`
		interpEval := `package interp

import (
	"maps"
	"slices"

	"example.com/sheer-test/internal/sir"
)

func eval(m *sir.Module, nm sir.NamedMap, raw map[string]int) {
	// 1. Cross-package struct field map
	for k := range m.Types {
		_ = k
	}
	// 2. Cross-package named map type
	for k := range nm {
		_ = k
	}
	// 3. Cross-package function returning map
	for k := range sir.GetMap() {
		_ = k
	}
	// 4. Indirect maps.Keys iterator via local variable
	ks := maps.Keys(raw)
	for k := range ks {
		_ = k
	}
	// 5. Indirect slices.Collect(maps.Keys(...)) via local variable
	collected := slices.Collect(maps.Keys(raw))
	for _, k := range collected {
		_ = k
	}
	// 6. Direct range over maps.Clone
	for k := range maps.Clone(raw) {
		_ = k
	}
	// 7. Indirect range over maps.Clone via local variable
	cloned := maps.Clone(raw)
	for k := range cloned {
		_ = k
	}
}
`
		if err := os.WriteFile(filepath.Join(sirDir, "types.go"), []byte(sirTypes), 0o644); err != nil {
			t.Fatalf("write types.go: %v", err)
		}
		if err := os.WriteFile(filepath.Join(interpDir, "eval.go"), []byte(interpEval), 0o644); err != nil {
			t.Fatalf("write eval.go: %v", err)
		}

		vs := CheckGoPurity(tmp)
		count := 0
		for _, v := range vs {
			if v.Code == "SHR-GATE-GO-002" {
				count++
			}
		}
		if count != 7 {
			t.Fatalf("expected 7 SHR-GATE-GO-002 violations across all Opus Condition 1 cases, got %d: %v", count, vs)
		}
	})

	t.Run("allows slices.Sorted, slices.SortedFunc, slices.SortedStableFunc, and integer range in multi-package module", func(t *testing.T) {
		tmp := t.TempDir()
		goMod := "module example.com/sheer-ok\n\ngo 1.24\n"
		if err := os.WriteFile(filepath.Join(tmp, "go.mod"), []byte(goMod), 0o644); err != nil {
			t.Fatalf("write go.mod: %v", err)
		}

		sirDir := filepath.Join(tmp, "internal", "sir")
		interpDir := filepath.Join(tmp, "internal", "interp")
		if err := os.MkdirAll(sirDir, 0o755); err != nil {
			t.Fatalf("mkdir sir: %v", err)
		}
		if err := os.MkdirAll(interpDir, 0o755); err != nil {
			t.Fatalf("mkdir interp: %v", err)
		}

		sirTypes := `package sir

type Module struct {
	Types map[string]int
}

type NamedMap map[string]int

func GetMap() map[string]int { return nil }
`
		interpEval := `package interp

import (
	"cmp"
	"maps"
	"slices"

	"example.com/sheer-ok/internal/sir"
)

func eval(m *sir.Module, nm sir.NamedMap) int {
	total := 0
	for _, k := range slices.Sorted(maps.Keys(m.Types)) {
		total += m.Types[k]
	}
	for _, k := range slices.SortedFunc(maps.Keys(nm), cmp.Compare) {
		total += nm[k]
	}
	for _, k := range slices.SortedStableFunc(maps.Keys(sir.GetMap()), cmp.Compare) {
		total += len(k)
	}
	sorted := slices.Sorted(maps.Keys(m.Types))
	for _, k := range sorted {
		total += m.Types[k]
	}
	for i := range 5 {
		total += i
	}
	return total
}
`
		if err := os.WriteFile(filepath.Join(sirDir, "types.go"), []byte(sirTypes), 0o644); err != nil {
			t.Fatalf("write types.go: %v", err)
		}
		if err := os.WriteFile(filepath.Join(interpDir, "eval.go"), []byte(interpEval), 0o644); err != nil {
			t.Fatalf("write eval.go: %v", err)
		}

		vs := CheckGoPurity(tmp)
		if len(vs) != 0 {
			t.Fatalf("expected 0 violations for sorted map iteration and integer range, got: %v", vs)
		}
	})

	t.Run("rejects non-call function value escape of maps.Keys", func(t *testing.T) {
		src := `package interp

import "maps"

func escape(m map[string]int) {
	fn := maps.Keys[map[string]int, string, int]
	for k := range fn(m) {
		_ = k
	}
}
`
		vs := CheckGoFile("internal/interp/escape.go", []byte(src))
		if !hasCode(vs, "SHR-GATE-GO-002") {
			t.Fatalf("expected SHR-GATE-GO-002 for maps.Keys function value escape, got: %v", vs)
		}
	})

	t.Run("fails closed on unresolved import in CheckGoPurity", func(t *testing.T) {
		tmp := t.TempDir()
		goMod := "module example.com/sheer-unresolved\n\ngo 1.24\n"
		if err := os.WriteFile(filepath.Join(tmp, "go.mod"), []byte(goMod), 0o644); err != nil {
			t.Fatalf("write go.mod: %v", err)
		}

		interpDir := filepath.Join(tmp, "internal", "interp")
		if err := os.MkdirAll(interpDir, 0o755); err != nil {
			t.Fatalf("mkdir interp: %v", err)
		}

		src := `package interp

import (
	"example.com/does/not/exist"
	"example.com/sheer-unresolved/internal/missing"
)

func run(x missing.Table) {
	for k := range exist.GetData() {
		_ = k
	}
	for k := range x {
		_ = k
	}
}
`
		if err := os.WriteFile(filepath.Join(interpDir, "unresolved.go"), []byte(src), 0o644); err != nil {
			t.Fatalf("write unresolved.go: %v", err)
		}

		vs := CheckGoPurity(tmp)
		count := 0
		for _, v := range vs {
			if v.Code == "SHR-GATE-GO-002" && strings.Contains(v.Message, "fails closed") {
				count++
			}
		}
		if count != 2 {
			t.Fatalf("expected 2 fail-closed SHR-GATE-GO-002 violations for unresolved imports, got %d: %v", count, vs)
		}
	})

	t.Run("enforces GoVersion go1.24 language level", func(t *testing.T) {
		validGo124 := `package codegen

type Alias[T any] = []T

func count() int {
	total := 0
	for i := range 3 {
		total += i
	}
	var xs Alias[int]
	return total + len(xs)
}
`
		if vs := CheckGoFile("internal/codegen/ok_go124.go", []byte(validGo124)); len(vs) != 0 {
			t.Fatalf("expected valid Go 1.24 code to pass, got: %v", vs)
		}

		// new(expr) is a Go 1.26 language feature and is invalid under Go 1.24.
		go126Only := `package main

func main() {
	p := new(42)
	_ = p
}
`
		vs := CheckGeneratedGoFiles([]codegen.GeneratedFile{
			{Name: "shr_main.go", Content: []byte(go126Only)},
		})
		if !hasCode(vs, "SHR-GATE-CG-003") {
			t.Fatalf("expected SHR-GATE-CG-003 when generated code uses Go 1.26 new(42) under GoVersion go1.24, got: %v", vs)
		}
	})
}

func TestGoPurityCodegenDeterminismAndPurityHelpers(t *testing.T) {
	validMod := codegen.GeneratedFile{
		Name:    "go.mod",
		Content: []byte("module sheer_app\n\ngo 1.24\n"),
	}
	validMain := codegen.GeneratedFile{
		Name: "shr_main.go",
		Content: []byte(`package main

import (
	"fmt"
	"maps"
	"slices"
)

func main() {
	m := map[string]int{"b": 2, "a": 1}
	for _, k := range slices.Sorted(maps.Keys(m)) {
		fmt.Println(k, m[k])
	}
}
`),
	}

	t.Run("valid deterministic Go 1.24 output passes", func(t *testing.T) {
		out1 := &codegen.Output{Files: []codegen.GeneratedFile{validMod, validMain}}
		out2 := &codegen.Output{Files: []codegen.GeneratedFile{validMod, validMain}}
		if vs := CheckCodegenOutputs("test", out1, out2); len(vs) != 0 {
			t.Fatalf("expected 0 violations for valid generated output, got: %v", vs)
		}
	})

	t.Run("empty output emits SHR-GATE-CG-001", func(t *testing.T) {
		vs := CheckCodegenOutputs("test", &codegen.Output{}, &codegen.Output{})
		if !hasCode(vs, "SHR-GATE-CG-001") {
			t.Fatalf("expected SHR-GATE-CG-001 for empty output, got: %v", vs)
		}
	})

	t.Run("non-deterministic content emits SHR-GATE-CG-002", func(t *testing.T) {
		diffMain := codegen.GeneratedFile{
			Name:    "shr_main.go",
			Content: []byte("package main\n\nfunc main() {}\n"),
		}
		out1 := &codegen.Output{Files: []codegen.GeneratedFile{validMod, validMain}}
		out2 := &codegen.Output{Files: []codegen.GeneratedFile{validMod, diffMain}}
		vs := CheckCodegenOutputs("test", out1, out2)
		if !hasCode(vs, "SHR-GATE-CG-002") {
			t.Fatalf("expected SHR-GATE-CG-002 for differing content, got: %v", vs)
		}
	})

	t.Run("non-deterministic file count or name emits SHR-GATE-CG-002", func(t *testing.T) {
		out1 := &codegen.Output{Files: []codegen.GeneratedFile{validMod, validMain}}
		out2 := &codegen.Output{Files: []codegen.GeneratedFile{validMain}}
		if vs := CheckCodegenOutputs("test", out1, out2); !hasCode(vs, "SHR-GATE-CG-002") {
			t.Fatalf("expected SHR-GATE-CG-002 for differing file count, got: %v", vs)
		}

		renamed := codegen.GeneratedFile{Name: "shr_other.go", Content: validMain.Content}
		out3 := &codegen.Output{Files: []codegen.GeneratedFile{validMod, renamed}}
		if vs := CheckCodegenOutputs("test", out1, out3); !hasCode(vs, "SHR-GATE-CG-002") {
			t.Fatalf("expected SHR-GATE-CG-002 for differing file name, got: %v", vs)
		}
	})

	t.Run("CRLF line endings emit SHR-GATE-CG-002", func(t *testing.T) {
		crlfMod := codegen.GeneratedFile{
			Name:    "go.mod",
			Content: []byte("module sheer_app\r\n\r\ngo 1.24\r\n"),
		}
		out := &codegen.Output{Files: []codegen.GeneratedFile{crlfMod, validMain}}
		if vs := CheckCodegenOutputs("test", out, out); !hasCode(vs, "SHR-GATE-CG-002") {
			t.Fatalf("expected SHR-GATE-CG-002 for CRLF line endings, got: %v", vs)
		}
	})

	t.Run("non-canonical gofmt formatting emits SHR-GATE-CG-002", func(t *testing.T) {
		messyMain := codegen.GeneratedFile{
			Name:    "shr_main.go",
			Content: []byte("package main\nfunc   main(  ) {}\n"),
		}
		out := &codegen.Output{Files: []codegen.GeneratedFile{validMod, messyMain}}
		if vs := CheckCodegenOutputs("test", out, out); !hasCode(vs, "SHR-GATE-CG-002") {
			t.Fatalf("expected SHR-GATE-CG-002 for non-canonical gofmt, got: %v", vs)
		}
	})

	t.Run("purity and go/types violations emit SHR-GATE-CG-003", func(t *testing.T) {
		cases := []struct {
			name string
			src  string
		}{
			{
				name: "import unsafe",
				src:  "package main\n\nimport \"unsafe\"\n\nfunc main() {\n\t_ = unsafe.Sizeof(0)\n}\n",
			},
			{
				name: "raw map range",
				src:  "package main\n\nfunc main() {\n\tm := map[string]int{\"a\": 1}\n\tfor k := range m {\n\t\t_ = k\n\t}\n}\n",
			},
			{
				name: "unsorted maps.Keys",
				src:  "package main\n\nimport \"maps\"\n\nfunc main() {\n\tm := map[string]int{\"a\": 1}\n\tfor k := range maps.Keys(m) {\n\t\t_ = k\n\t}\n}\n",
			},
			{
				name: "unused import",
				src:  "package main\n\nimport \"fmt\"\n\nfunc main() {}\n",
			},
			{
				name: "non-stdlib import",
				src:  "package main\n\nimport \"example.com/external/pkg\"\n\nfunc main() {\n\t_ = pkg.X\n}\n",
			},
		}

		for _, tc := range cases {
			t.Run(tc.name, func(t *testing.T) {
				out := &codegen.Output{Files: []codegen.GeneratedFile{
					validMod,
					{Name: "shr_main.go", Content: []byte(tc.src)},
				}}
				vs := CheckCodegenOutputs("test", out, out)
				if !hasCode(vs, "SHR-GATE-CG-003") {
					t.Fatalf("%s: expected SHR-GATE-CG-003, got: %v", tc.name, vs)
				}
			})
		}
	})

	t.Run("CheckCodegen skips cleanly when SIR check fails", func(t *testing.T) {
		tmp := t.TempDir()
		if vs := CheckCodegen(tmp); len(vs) != 0 {
			t.Fatalf("expected CheckCodegen to return nil on dir without sheer.toml, got: %v", vs)
		}
	})
}

func TestSheerSamplesChecks(t *testing.T) {
	retired := defaultRetiredForbidden

	t.Run("valid module with leading multiline doc and symbols inside strings", func(t *testing.T) {
		src := `@doc("""
Mentions // comments, /* blocks */, :: separators, Host, and @approved only inside strings.
""")
module examples.domain.valid_sample

pub fn url() -> String {
    return "https://example.com/a::b"
}
`
		if vs := CheckSheerContent("examples/domain/valid.sheer", src, retired); len(vs) != 0 {
			t.Fatalf("expected valid .sheer sample to pass, got: %v", vs)
		}
	})

	t.Run("rejects line comment", func(t *testing.T) {
		src := `module examples.domain.bad
// prose comment
pub fn f() {}
`
		vs := CheckSheerContent("examples/domain/bad.sheer", src, retired)
		if !hasCode(vs, "SHR-GATE-SHR-001") {
			t.Fatalf("expected SHR-GATE-SHR-001 for // comment, got: %v", vs)
		}
	})

	t.Run("rejects block comment", func(t *testing.T) {
		src := `module examples.domain.bad
/* block comment */
pub fn f() {}
`
		vs := CheckSheerContent("examples/domain/bad.sheer", src, retired)
		if !hasCode(vs, "SHR-GATE-SHR-001") {
			t.Fatalf("expected SHR-GATE-SHR-001 for /* comment, got: %v", vs)
		}
	})

	t.Run("rejects double colon separator", func(t *testing.T) {
		src := `module examples.domain.bad
pub fn f() -> Int32 {
    return Tier::Vip
}
`
		vs := CheckSheerContent("examples/domain/bad.sheer", src, retired)
		if !hasCode(vs, "SHR-GATE-SHR-002") {
			t.Fatalf("expected SHR-GATE-SHR-002 for :: separator, got: %v", vs)
		}
	})

	t.Run("rejects retired keywords and attributes", func(t *testing.T) {
		cases := []struct {
			name string
			body string
		}{
			{"capability", "pub capability Db {}"},
			{"Host", "pub fn main(h: Host) {}"},
			{"record", "pub record Foo { x: Int32 }"},
			{"newtype", "pub newtype Id(Int64)"},
			{"inout", "pub fn f(inout x: Int32) {}"},
			{"move", "pub fn f(move x: Int32) {}"},
			{"@approved", "@approved\npub fn f() {}"},
			{"unsafe", "pub fn f() { unsafe {} }"},
		}
		for _, tc := range cases {
			src := "module examples.domain.bad\n" + tc.body + "\n"
			vs := CheckSheerContent("examples/domain/bad.sheer", src, retired)
			if !hasCode(vs, "SHR-GATE-SHR-003") {
				t.Errorf("%s: expected SHR-GATE-SHR-003, got: %v", tc.name, vs)
			}
		}
	})

	t.Run("rejects missing module declaration", func(t *testing.T) {
		src := `pub fn orphan() {}
`
		vs := CheckSheerContent("examples/domain/bad.sheer", src, retired)
		if !hasCode(vs, "SHR-GATE-SHR-004") {
			t.Fatalf("expected SHR-GATE-SHR-004 for missing module declaration, got: %v", vs)
		}
	})
}

func TestKeywordsMatchesCST(t *testing.T) {
	root := repoRoot(t)
	spec, err := LoadKeywordSpec(root)
	if err != nil {
		t.Fatalf("load spec/keywords.toml: %v", err)
	}

	if vs := CheckKeywordsMatchesCST("spec/keywords.toml", spec); len(vs) != 0 {
		t.Fatalf("expected repo keywords.toml to match internal/cst, got: %v", vs)
	}

	clone := func(in []string) []string {
		out := make([]string, len(in))
		copy(out, in)
		return out
	}

	cases := []struct {
		name   string
		mutate func(*KeywordSpec)
	}{
		{
			name: "hard drift",
			mutate: func(s *KeywordSpec) {
				s.Hard = append(clone(s.Hard), "extra")
			},
		},
		{
			name: "contextual declaration drift",
			mutate: func(s *KeywordSpec) {
				s.ContextualDeclaration = clone(s.ContextualDeclaration)
				s.ContextualDeclaration[0] = "changed"
			},
		},
		{
			name: "contextual clause drift",
			mutate: func(s *KeywordSpec) {
				s.ContextualClauseEffect = clone(s.ContextualClauseEffect)[:len(s.ContextualClauseEffect)-1]
			},
		},
		{
			name: "forbidden member drift",
			mutate: func(s *KeywordSpec) {
				s.ForbiddenAsMemberName = append(clone(s.ForbiddenAsMemberName), "state")
			},
		},
		{
			name: "standard attributes drift",
			mutate: func(s *KeywordSpec) {
				s.StandardAttributes = clone(s.StandardAttributes)
				s.StandardAttributes[0] = "other"
			},
		},
		{
			name: "retired forbidden drift",
			mutate: func(s *KeywordSpec) {
				s.RetiredForbidden = append(clone(s.RetiredForbidden), "legacy")
			},
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			mutated := spec
			tc.mutate(&mutated)
			vs := CheckKeywordsMatchesCST("spec/keywords.toml", mutated)
			if !hasCode(vs, "SHR-GATE-KW-011") {
				t.Fatalf("expected SHR-GATE-KW-011 for %s, got: %v", tc.name, vs)
			}
		})
	}
}

func TestSheerSampleCSTChecks(t *testing.T) {
	t.Run("passes on valid Sheer code", func(t *testing.T) {
		src := `module examples.domain.cst_valid

pub struct Point {
    x: Int32,
    y: Int32,
}

pub fn origin() -> Point {
    return Point { x: 0, y: 0 }
}
`
		if vs := CheckSheerSampleCST("examples/domain/cst_valid.sheer", src); len(vs) != 0 {
			t.Fatalf("expected valid Sheer code to pass CST gate, got: %v", vs)
		}
	})

	t.Run("emits SHR-GATE-SHR-005 on bare struct literal in if condition", func(t *testing.T) {
		src := `module examples.domain.bad_if

pub struct Point {
    x: Int32,
}

pub fn check(p: Point) -> Bool {
    if Point { x: 1 } == p {
        return true
    }
    return false
}
`
		vs := CheckSheerSampleCST("examples/domain/bad_if.sheer", src)
		if !hasCode(vs, "SHR-GATE-SHR-005") {
			t.Fatalf("expected SHR-GATE-SHR-005 for bare struct literal in if, got: %v", vs)
		}
	})

	t.Run("emits SHR-GATE-SHR-005 on empty with expression", func(t *testing.T) {
		src := `module examples.domain.bad_with

pub fn run_empty() -> Int32 {
    return with {} {
        1
    }
}
`
		vs := CheckSheerSampleCST("examples/domain/bad_with.sheer", src)
		if !hasCode(vs, "SHR-GATE-SHR-005") {
			t.Fatalf("expected SHR-GATE-SHR-005 for empty with {}, got: %v", vs)
		}
	})

	t.Run("emits SHR-GATE-SHR-005 on 1-arg labeled call", func(t *testing.T) {
		src := `module examples.domain.bad_call

pub fn id(x: Int32) -> Int32 {
    return x
}

pub fn caller() -> Int32 {
    return id(x: 1)
}
`
		vs := CheckSheerSampleCST("examples/domain/bad_call.sheer", src)
		if !hasCode(vs, "SHR-GATE-SHR-005") {
			t.Fatalf("expected SHR-GATE-SHR-005 for 1-arg labeled call, got: %v", vs)
		}
	})

	t.Run("emits SHR-GATE-SHR-006 on non-canonical formatting", func(t *testing.T) {
		src := "module examples.domain.unformatted\n\npub fn   f(  x:Int32)->Int32{\nreturn x\n}\n"
		vs := CheckSheerSampleCST("examples/domain/unformatted.sheer", src)
		if !hasCode(vs, "SHR-GATE-SHR-006") {
			t.Fatalf("expected SHR-GATE-SHR-006 for non-canonical sample, got: %v", vs)
		}
	})
}

func TestSheerSamplesPhase2SIRGate(t *testing.T) {
	manifest := `[package]
name = "gate-sir-test"
version = "0.0.1"
edition = "2026"

[layers.domain]
paths = ["examples/domain/**"]
allow_std = ["std.text.*", "std.collections.*", "std.encoding.*"]
allow_effects = []

[layers.workflow]
paths = ["examples/workflow/**"]
depends_on = ["domain"]
allow_std = ["std.text.*", "std.collections.*", "std.encoding.*", "std.time.clock.*", "std.random.*"]
allow_effects = ["suspends", "stateful", "self.*", "std.time.clock.*", "std.random.*"]
allow_actors = true

[layers.service]
paths = ["examples/service/**"]
depends_on = ["domain", "workflow"]
allow_std = ["*"]
allow_deps = ["*"]
allow_effects = ["*"]
allow_actors = true
allow_main = true
public_boundary = true
`

	t.Run("emits SHR-GATE-SHR-007 on domain layer importing std.time.clock", func(t *testing.T) {
		tmp := t.TempDir()
		if err := os.WriteFile(filepath.Join(tmp, "sheer.toml"), []byte(manifest), 0o644); err != nil {
			t.Fatalf("write sheer.toml: %v", err)
		}
		samplePath := filepath.Join(tmp, "examples", "domain", "bad_clock.sheer")
		if err := os.MkdirAll(filepath.Dir(samplePath), 0o755); err != nil {
			t.Fatalf("mkdir: %v", err)
		}
		src := `module examples.domain.bad_clock

import std.time.clock.{Clock}

pub fn now() -> Int64
    effects { Clock }
{
    return Clock.nowMillis()
}
`
		if err := os.WriteFile(samplePath, []byte(src), 0o644); err != nil {
			t.Fatalf("write sample: %v", err)
		}

		vs := CheckSheerSamples(tmp)
		if !hasCode(vs, "SHR-GATE-SHR-007") {
			t.Fatalf("expected SHR-GATE-SHR-007 for domain layer Clock import, got: %v", vs)
		}
	})

	t.Run("emits SHR-GATE-SHR-007 on mut aliasing violation", func(t *testing.T) {
		tmp := t.TempDir()
		if err := os.WriteFile(filepath.Join(tmp, "sheer.toml"), []byte(manifest), 0o644); err != nil {
			t.Fatalf("write sheer.toml: %v", err)
		}
		samplePath := filepath.Join(tmp, "examples", "domain", "bad_alias.sheer")
		if err := os.MkdirAll(filepath.Dir(samplePath), 0o755); err != nil {
			t.Fatalf("mkdir: %v", err)
		}
		src := `module examples.domain.bad_alias

pub fn bump(a: mut Int32, b: mut Int32) {
    a = a + 1
    b = b + 1
}

pub fn caller() {
    let mut x: Int32 = 1
    bump(a: mut x, b: mut x)
}
`
		if err := os.WriteFile(samplePath, []byte(src), 0o644); err != nil {
			t.Fatalf("write sample: %v", err)
		}

		vs := CheckSheerSamples(tmp)
		if !hasCode(vs, "SHR-GATE-SHR-007") {
			t.Fatalf("expected SHR-GATE-SHR-007 for mut aliasing, got: %v", vs)
		}
	})
}

func TestSheerSamplesPhase3TestGate(t *testing.T) {
	manifest := `[package]
name = "gate-interp-test"
version = "0.0.1"
edition = "2026"

[layers.domain]
paths = ["examples/domain/**"]
allow_std = ["std.text.*", "std.collections.*", "std.encoding.*"]
allow_effects = []

[layers.workflow]
paths = ["examples/workflow/**"]
depends_on = ["domain"]
allow_std = ["std.text.*", "std.collections.*", "std.encoding.*", "std.time.clock.*", "std.random.*"]
allow_effects = ["suspends", "stateful", "self.*", "std.time.clock.*", "std.random.*"]
allow_actors = true

[layers.service]
paths = ["examples/service/**"]
depends_on = ["domain", "workflow"]
allow_std = ["*"]
allow_deps = ["*"]
allow_effects = ["*"]
allow_actors = true
allow_main = true
public_boundary = true
`

	t.Run("emits SHR-GATE-SHR-008 on failing @test assertion", func(t *testing.T) {
		tmp := t.TempDir()
		if err := os.WriteFile(filepath.Join(tmp, "sheer.toml"), []byte(manifest), 0o644); err != nil {
			t.Fatalf("write sheer.toml: %v", err)
		}
		samplePath := filepath.Join(tmp, "examples", "domain", "failing_assert_test.sheer")
		if err := os.MkdirAll(filepath.Dir(samplePath), 0o755); err != nil {
			t.Fatalf("mkdir: %v", err)
		}
		src := `module examples.domain.failing_assert_test

@test
fn testBrokenAssert() {
    assert 1 == 2
}
`
		if err := os.WriteFile(samplePath, []byte(src), 0o644); err != nil {
			t.Fatalf("write sample: %v", err)
		}

		vs := CheckSheerSamples(tmp)
		if !hasCode(vs, "SHR-GATE-SHR-008") {
			t.Fatalf("expected SHR-GATE-SHR-008 for failing @test, got: %v", vs)
		}
		for _, v := range vs {
			if v.Code != "SHR-GATE-SHR-008" {
				t.Errorf("unexpected non-SHR-008 violation: %s", v.String())
			}
		}
	})

	t.Run("emits SHR-GATE-SHR-008 on @test returning Err via ?", func(t *testing.T) {
		tmp := t.TempDir()
		if err := os.WriteFile(filepath.Join(tmp, "sheer.toml"), []byte(manifest), 0o644); err != nil {
			t.Fatalf("write sheer.toml: %v", err)
		}
		samplePath := filepath.Join(tmp, "examples", "domain", "failing_result_test.sheer")
		if err := os.MkdirAll(filepath.Dir(samplePath), 0o755); err != nil {
			t.Fatalf("mkdir: %v", err)
		}
		src := `module examples.domain.failing_result_test

fn alwaysFail() -> Result<Unit, String> {
    return Err("boom")
}

@test
fn testReturnedErr() -> Result<Unit, String> {
    let _ = alwaysFail()?
    return Ok(())
}
`
		if err := os.WriteFile(samplePath, []byte(src), 0o644); err != nil {
			t.Fatalf("write sample: %v", err)
		}

		vs := CheckSheerSamples(tmp)
		if !hasCode(vs, "SHR-GATE-SHR-008") {
			t.Fatalf("expected SHR-GATE-SHR-008 for @test returning Err, got: %v", vs)
		}
		for _, v := range vs {
			if v.Code != "SHR-GATE-SHR-008" {
				t.Errorf("unexpected non-SHR-008 violation: %s", v.String())
			}
		}
	})
	t.Run("scans packages/ext/*.sheer for retired tokens and formatting alongside examples/", func(t *testing.T) {
		tmp := t.TempDir()
		examplePath := filepath.Join(tmp, "examples", "domain", "ok.sheer")
		if err := os.MkdirAll(filepath.Dir(examplePath), 0o755); err != nil {
			t.Fatalf("mkdir examples: %v", err)
		}
		if err := os.WriteFile(examplePath, []byte("module examples.domain.ok\n\npub fn one() -> Int32 {\n    return 1\n}\n"), 0o644); err != nil {
			t.Fatalf("write example: %v", err)
		}
		extDir := filepath.Join(tmp, "packages", "ext")
		if err := os.MkdirAll(extDir, 0o755); err != nil {
			t.Fatalf("mkdir packages/ext: %v", err)
		}
		badComment := "module ext.bad_comment\n\n// prose comment not allowed\npub fn f(x: Int32) -> Int32 {\n    return x\n}\n"
		if err := os.WriteFile(filepath.Join(extDir, "bad_comment.sheer"), []byte(badComment), 0o644); err != nil {
			t.Fatalf("write bad_comment.sheer: %v", err)
		}
		badFmt := "module ext.bad_fmt\n\npub fn   f(  x:Int32)->Int32{\nreturn x\n}\n"
		if err := os.WriteFile(filepath.Join(extDir, "bad_fmt.sheer"), []byte(badFmt), 0o644); err != nil {
			t.Fatalf("write bad_fmt.sheer: %v", err)
		}

		vs := CheckSheerSamples(tmp)
		var sawComment, sawFmt bool
		for _, v := range vs {
			if v.File == "packages/ext/bad_comment.sheer" && v.Code == "SHR-GATE-SHR-001" {
				sawComment = true
			}
			if v.File == "packages/ext/bad_fmt.sheer" && v.Code == "SHR-GATE-SHR-006" {
				sawFmt = true
			}
		}
		if !sawComment || !sawFmt {
			t.Fatalf("expected CheckSheerSamples to flag SHR-GATE-SHR-001 on bad_comment.sheer and SHR-GATE-SHR-006 on bad_fmt.sheer, got: %v", vs)
		}
	})
}

func TestCodegenRepoGate(t *testing.T) {
	root := repoRoot(t)
	vs := CheckCodegen(root)
	if len(vs) != 0 {
		for _, v := range vs {
			t.Errorf("unexpected codegen gate violation: %s", v.String())
		}
	}
}
