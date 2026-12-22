package codegen_test

import (
	"bytes"
	"go/ast"
	"go/importer"
	"go/parser"
	"go/token"
	"go/types"
	"os"
	"os/exec"
	"path/filepath"
	"testing"

	"github.com/sheerlang/sheer/internal/codegen"
	"github.com/sheerlang/sheer/internal/gate"
)

func TestRuntimeDeterminismAndPurity(t *testing.T) {
	for _, includeHTTP := range []bool{false, true} {
		f1 := codegen.RuntimeFiles(includeHTTP)
		f2 := codegen.RuntimeFiles(includeHTTP)
		if len(f1) != len(f2) {
			t.Fatalf("RuntimeFiles(%v) length mismatch: %d vs %d", includeHTTP, len(f1), len(f2))
		}
		wantCount := 1
		if includeHTTP {
			wantCount = 2
		}
		if len(f1) != wantCount {
			t.Fatalf("RuntimeFiles(%v) count = %d, want %d", includeHTTP, len(f1), wantCount)
		}
		for i := range f1 {
			if f1[i].Name != f2[i].Name {
				t.Fatalf("filename mismatch at %d: %q vs %q", i, f1[i].Name, f2[i].Name)
			}
			if !bytes.Equal(f1[i].Content, f2[i].Content) {
				t.Fatalf("RuntimeFiles(%v)[%d] (%s) is not deterministic", includeHTTP, i, f1[i].Name)
			}
			if bytes.Contains(f1[i].Content, []byte("\r")) {
				t.Fatalf("RuntimeFiles(%v)[%d] (%s) contains CR bytes; must be LF-only", includeHTTP, i, f1[i].Name)
			}
			// Check against internal/gate purity & determinism rules.
			vs := gate.CheckGoFile("internal/codegen/"+f1[i].Name, f1[i].Content)
			if len(vs) > 0 {
				t.Fatalf("gate purity violations in %s: %+v", f1[i].Name, vs)
			}
		}

		s1 := codegen.RuntimeSource(includeHTTP)
		s2 := codegen.RuntimeSource(includeHTTP)
		if !bytes.Equal(s1, s2) {
			t.Fatalf("RuntimeSource(%v) is not deterministic", includeHTTP)
		}
		if bytes.Contains(s1, []byte("\r")) {
			t.Fatalf("RuntimeSource(%v) contains CR bytes", includeHTTP)
		}
	}
}

func typeCheckGoFiles(t *testing.T, files []codegen.GeneratedFile) {
	t.Helper()
	fset := token.NewFileSet()
	astFiles := make([]*ast.File, 0, len(files))
	for _, gf := range files {
		af, err := parser.ParseFile(fset, gf.Name, gf.Content, 0)
		if err != nil {
			t.Fatalf("parse %s failed: %v", gf.Name, err)
		}
		astFiles = append(astFiles, af)
	}
	cfg := types.Config{
		GoVersion: "go1.24",
		Importer:  importer.Default(),
		Error: func(err error) {
			t.Errorf("go/types error: %v", err)
		},
	}
	if _, err := cfg.Check("main", fset, astFiles, nil); err != nil {
		t.Fatalf("go/types Check failed: %v", err)
	}
}

func TestRuntimeGoTypesGo124(t *testing.T) {
	t.Run("core only", func(t *testing.T) {
		typeCheckGoFiles(t, codegen.RuntimeFiles(false))
	})
	t.Run("core plus http", func(t *testing.T) {
		typeCheckGoFiles(t, codegen.RuntimeFiles(true))
	})
	t.Run("combined single file", func(t *testing.T) {
		typeCheckGoFiles(t, []codegen.GeneratedFile{{Name: "shr_runtime.go", Content: codegen.RuntimeSource(true)}})
	})
}

func TestEmittedRuntimeExecution(t *testing.T) {
	dir := t.TempDir()

	if err := os.WriteFile(filepath.Join(dir, "go.mod"), codegen.GoModContent("sheer_rt_test"), 0o644); err != nil {
		t.Fatalf("write go.mod: %v", err)
	}
	for _, gf := range codegen.RuntimeFiles(true) {
		if err := os.WriteFile(filepath.Join(dir, gf.Name), gf.Content, 0o644); err != nil {
			t.Fatalf("write %s: %v", gf.Name, err)
		}
	}

	testPath := filepath.Join(dir, "runtime_behavior_test.go")
	if err := os.WriteFile(testPath, []byte(emittedRuntimeBehaviorTestSrc), 0o644); err != nil {
		t.Fatalf("write runtime_behavior_test.go: %v", err)
	}

	args := []string{"test", "-v", "-count=1"}
	cgoEnv := "CGO_ENABLED=0"
	if os.Getenv("CGO_ENABLED") == "1" {
		args = append(args, "-race")
		cgoEnv = "CGO_ENABLED=1"
	}
	args = append(args, ".")
	cmd := exec.Command("go", args...)
	cmd.Dir = dir
	cmd.Env = append(os.Environ(), cgoEnv)
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("emitted runtime go test failed: %v\n%s", err, string(out))
	}
}

const emittedRuntimeBehaviorTestSrc = `package main

import (
	"bytes"
	"context"
	"fmt"
	"io"
	"math"
	"net/http"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"
	"unicode/utf8"
)

func expectTrap(t *testing.T, wantCode string, fn func()) *shrTrapError {
	t.Helper()
	trap := shrCatchTrap(fn)
	if trap == nil {
		t.Fatalf("expected trap %s, got nil", wantCode)
	}
	if trap.Code != wantCode {
		t.Fatalf("trap code = %s, want %s (msg=%q)", trap.Code, wantCode, trap.Message)
	}
	return trap
}

func TestCheckedInt32AndInt64Math(t *testing.T) {
	sp := shrSpan{File: "math.sheer", Line: 10, Col: 5}

	if got := shrAddI32(10, 20, sp); got != 30 {
		t.Fatalf("AddI32 = %d, want 30", got)
	}
	if got := shrSubI32(10, 25, sp); got != -15 {
		t.Fatalf("SubI32 = %d, want -15", got)
	}
	if got := shrMulI32(-6, 7, sp); got != -42 {
		t.Fatalf("MulI32 = %d, want -42", got)
	}
	if got := shrDivI32(-7, 2, sp); got != -3 {
		t.Fatalf("DivI32 = %d, want -3", got)
	}
	if got := shrModI32(-7, 2, sp); got != -1 {
		t.Fatalf("ModI32 = %d, want -1", got)
	}
	if got := shrNegI32(42, sp); got != -42 {
		t.Fatalf("NegI32 = %d, want -42", got)
	}

	expectTrap(t, shrTrapOverflow, func() { _ = shrAddI32(math.MaxInt32, 1, sp) })
	expectTrap(t, shrTrapOverflow, func() { _ = shrSubI32(math.MinInt32, 1, sp) })
	expectTrap(t, shrTrapOverflow, func() { _ = shrMulI32(math.MaxInt32, 2, sp) })
	expectTrap(t, shrTrapDivZero, func() { _ = shrDivI32(math.MinInt32, 0, sp) })
	expectTrap(t, shrTrapOverflow, func() { _ = shrDivI32(math.MinInt32, -1, sp) })
	expectTrap(t, shrTrapDivZero, func() { _ = shrModI32(math.MinInt32, 0, sp) })
	expectTrap(t, shrTrapOverflow, func() { _ = shrModI32(math.MinInt32, -1, sp) })
	expectTrap(t, shrTrapOverflow, func() { _ = shrNegI32(math.MinInt32, sp) })

	if got := shrAddI64(100, 200, sp); got != 300 {
		t.Fatalf("AddI64 = %d, want 300", got)
	}
	if got := shrSubI64(10, 25, sp); got != -15 {
		t.Fatalf("SubI64 = %d, want -15", got)
	}
	if got := shrMulI64(math.MaxInt32, math.MaxInt32, sp); got != int64(math.MaxInt32)*int64(math.MaxInt32) {
		t.Fatalf("MulI64 unexpected: %d", got)
	}
	if got := shrDivI64(-9, 2, sp); got != -4 {
		t.Fatalf("DivI64 = %d, want -4", got)
	}
	if got := shrModI64(-9, 2, sp); got != -1 {
		t.Fatalf("ModI64 = %d, want -1", got)
	}
	if got := shrNegI64(99, sp); got != -99 {
		t.Fatalf("NegI64 = %d, want -99", got)
	}

	expectTrap(t, shrTrapOverflow, func() { _ = shrAddI64(math.MaxInt64, 1, sp) })
	expectTrap(t, shrTrapOverflow, func() { _ = shrSubI64(math.MinInt64, 1, sp) })
	expectTrap(t, shrTrapOverflow, func() { _ = shrMulI64(math.MinInt64, -1, sp) })
	expectTrap(t, shrTrapOverflow, func() { _ = shrMulI64(math.MaxInt64, 2, sp) })
	expectTrap(t, shrTrapDivZero, func() { _ = shrDivI64(math.MinInt64, 0, sp) })
	expectTrap(t, shrTrapOverflow, func() { _ = shrDivI64(math.MinInt64, -1, sp) })
	expectTrap(t, shrTrapDivZero, func() { _ = shrModI64(math.MinInt64, 0, sp) })
	expectTrap(t, shrTrapOverflow, func() { _ = shrModI64(math.MinInt64, -1, sp) })
	expectTrap(t, shrTrapOverflow, func() { _ = shrNegI64(math.MinInt64, sp) })

	// Verify TrapError formatting and first-location-wins.
	err1 := &shrTrapError{Code: shrTrapOverflow, Span: sp, Message: "boom"}
	if got, want := err1.Error(), "math.sheer:10:5: [SHR-TRAP-OVERFLOW] trap: boom"; got != want {
		t.Fatalf("TrapError.Error() = %q, want %q", got, want)
	}
	err2 := err1.withLocation(shrSpan{File: "other.sheer", Line: 99, Col: 1})
	if err2.Span != sp {
		t.Fatalf("withLocation overwrote existing location: %+v", err2.Span)
	}
	errEmpty := (&shrTrapError{Code: shrTrapRuntime, Message: "x"}).withLocation(sp)
	if errEmpty.Span != sp {
		t.Fatalf("withLocation failed to fill missing location: %+v", errEmpty.Span)
	}
}

func TestFloat64IEEE754(t *testing.T) {
	nz := shrNegZero()
	if !math.Signbit(nz) {
		t.Fatalf("shrNegZero() must have signbit set")
	}
	if !shrRepF64.eq(nz, 0.0) {
		t.Fatalf("-0.0 == 0.0 must be true")
	}
	if got := shrFmtF64(nz); got != "-0" {
		t.Fatalf("shrFmtF64(-0.0) = %q, want \"-0\"", got)
	}

	posInf := shrF64(1.0) / shrF64(0.0)
	negInf := shrF64(-1.0) / shrF64(0.0)
	nanVal := shrF64(0.0) / shrF64(0.0)

	if !math.IsInf(posInf, 1) || !math.IsInf(negInf, -1) || !math.IsNaN(nanVal) {
		t.Fatalf("unexpected IEEE-754 results: +Inf=%v -Inf=%v NaN=%v", posInf, negInf, nanVal)
	}
	if shrRepF64.eq(nanVal, nanVal) {
		t.Fatalf("NaN == NaN must be false")
	}
	if got := shrFmtF64(posInf); got != "+Inf" {
		t.Fatalf("shrFmtF64(+Inf) = %q", got)
	}
}

func TestMVSCollectionsCoWAndOrder(t *testing.T) {
	sp := shrSpan{File: "coll.sheer", Line: 1, Col: 1}

	// List withCapacity bounds + aliasing isolation.
	expectTrap(t, shrTrapBounds, func() { _ = shrListWithCapacity[int32](-1, sp) })
	expectTrap(t, shrTrapBounds, func() { _ = shrListWithCapacity[int32](shrMaxListCapacity+1, sp) })
	l0 := shrListWithCapacity[int32](8, sp)
	l1 := l0.push(10, sp)
	l2a := l1.push(20, sp)
	l2b := l1.push(30, sp)
	if l2a.index(1, sp) != 20 || l2b.index(1, sp) != 30 {
		t.Fatalf("List CoW aliasing violation: l2a=%s l2b=%s", l2a.str(shrRepI32), l2b.str(shrRepI32))
	}
	l2aMod := l2a.setIndex(0, 99, sp)
	if l2a.index(0, sp) != 10 || l2aMod.index(0, sp) != 99 {
		t.Fatalf("List setIndex mutated original")
	}
	sl := l2a.slice(shrRangeI32{start: 0, end: 1}, sp)
	sl2 := sl.push(77, sp)
	if l2a.index(1, sp) != 20 || sl2.index(1, sp) != 77 {
		t.Fatalf("List slice CoW violation")
	}
	poppedList, poppedOpt := l2a.pop()
	if !poppedOpt.isSome() || poppedOpt.unwrap(sp) != 20 || poppedList.len(sp) != 1 || l2a.len(sp) != 2 {
		t.Fatalf("List pop unexpected")
	}
	// Popped list push must NOT overwrite l2a's element 1 (claimed watermark never decremented).
	popPushed := poppedList.push(88, sp)
	if l2a.index(1, sp) != 20 || popPushed.index(1, sp) != 88 {
		t.Fatalf("List pop+push CoW violation: l2a=%s popPushed=%s", l2a.str(shrRepI32), popPushed.str(shrRepI32))
	}
	// Self-append safety.
	selfApp := l2a.append(l2a, sp)
	if selfApp.str(shrRepI32) != "[10, 20, 10, 20]" || l2a.str(shrRepI32) != "[10, 20]" {
		t.Fatalf("List self-append unexpected: selfApp=%s l2a=%s", selfApp.str(shrRepI32), l2a.str(shrRepI32))
	}
	// Zero-value shrList methods safety (Opus L2).
	var zeroList shrList[int32]
	if zeroList.len(sp) != 0 || !zeroList.isEmpty() || zeroList.get(0).isSome() || zeroList.clear().len(sp) != 0 {
		t.Fatalf("zero shrList failed")
	}
	if _, zp := zeroList.pop(); zp.isSome() {
		t.Fatalf("zero shrList.pop should return None")
	}
	if zeroList.push(5, sp).str(shrRepI32) != "[5]" {
		t.Fatalf("zero shrList.push failed")
	}
	// Opus L1: List<Float64> NaN == NaN MUST be false even when sharing exact same backing buffer!
	nanVal := shrF64(0.0) / shrF64(0.0)
	nanList := shrListOf[float64](nanVal)
	if nanList.eq(nanList, shrRepF64) {
		t.Fatalf("List<Float64> containing NaN must NOT equal itself")
	}
	// Opus L6: MaxInt32 length overflow traps with SHR-TRAP-OVERFLOW on push/append/concat without allocating 2GB,
	// with exact message parity against internal/interp/builtins.go (P2-2).
	if tr := expectTrap(t, shrTrapOverflow, func() { _ = (shrList[int32]{ln: math.MaxInt32}).push(1, sp) }); tr.Message != "List.push length overflows Int32" {
		t.Fatalf("List.push overflow msg = %q", tr.Message)
	}
	if tr := expectTrap(t, shrTrapOverflow, func() { _ = (shrList[int32]{ln: math.MaxInt32}).append(shrListOf[int32](1), sp) }); tr.Message != "List.append length 2147483648 overflows Int32" {
		t.Fatalf("List.append overflow msg = %q", tr.Message)
	}
	if tr := expectTrap(t, shrTrapOverflow, func() { _ = (shrList[int32]{ln: math.MaxInt32}).concat(shrListOf[int32](1), sp) }); tr.Message != "List.concat length 2147483648 overflows Int32" {
		t.Fatalf("List.concat overflow msg = %q", tr.Message)
	}
	if tr := expectTrap(t, shrTrapOverflow, func() { _ = (shrBytes{ln: math.MaxInt32}).push(1, sp) }); tr.Message != "Bytes.push length overflows Int32" {
		t.Fatalf("Bytes.push overflow msg = %q", tr.Message)
	}
	if tr := expectTrap(t, shrTrapOverflow, func() { _ = (shrBytes{ln: math.MaxInt32}).append(shrBytesFromOwned([]byte{1}), sp) }); tr.Message != "Bytes.append length 2147483648 overflows Int32" {
		t.Fatalf("Bytes.append overflow msg = %q", tr.Message)
	}
	if tr := expectTrap(t, shrTrapOverflow, func() { _ = (shrBytes{ln: math.MaxInt32}).concat(shrBytesFromOwned([]byte{1}), sp) }); tr.Message != "Bytes.concat length 2147483648 overflows Int32" {
		t.Fatalf("Bytes.concat overflow msg = %q", tr.Message)
	}
	if !l2a.contains(20, shrRepI32) || l2a.contains(99, shrRepI32) {
		t.Fatalf("List contains unexpected")
	}
	if l2a.cmp(l2b, shrRepI32) >= 0 {
		t.Fatalf("expected [10, 20] < [10, 30]")
	}

	// Map insertion order + CoW + eq vs sameEntries + dense compaction (remove then re-insert appends to end).
	m1 := shrMapNew[string, int32]()
	m1 = m1.insert("a", 1, shrRepString)
	m1 = m1.insert("b", 2, shrRepString)
	m1Updated := m1.insert("a", 10, shrRepString)
	if m1.get("a", shrRepString).unwrap(sp) != 1 || m1Updated.get("a", shrRepString).unwrap(sp) != 10 {
		t.Fatalf("Map CoW violation")
	}
	if m1Updated.str(shrRepString, shrRepI32) != "Map{a: 10, b: 2}" {
		t.Fatalf("Map update did not preserve insertion order: %s", m1Updated.str(shrRepString, shrRepI32))
	}
	m2 := shrMapNew[string, int32]().insert("b", 2, shrRepString).insert("a", 1, shrRepString)
	if m1.eq(m2, shrRepString, shrRepI32) {
		t.Fatalf("Map.eq must be insertion-order sensitive")
	}
	if !m1.sameEntries(m2, shrRepString, shrRepI32) {
		t.Fatalf("Map.sameEntries must be order-insensitive")
	}
	m1Rem, remOpt := m1.remove("a", shrRepString)
	if !remOpt.isSome() || remOpt.unwrap(sp) != 1 || m1Rem.len(sp) != 1 || m1.len(sp) != 2 {
		t.Fatalf("Map.remove CoW violation")
	}
	m1Reins := m1Rem.insert("a", 99, shrRepString)
	if m1Reins.str(shrRepString, shrRepI32) != "Map{b: 2, a: 99}" {
		t.Fatalf("Map remove+reinsert order = %s, want Map{b: 2, a: 99}", m1Reins.str(shrRepString, shrRepI32))
	}

	// Set insertion order + CoW + eq vs sameElements.
	s1 := shrSetNew[int32]().insert(1, shrRepI32).insert(2, shrRepI32)
	s2 := shrSetNew[int32]().insert(2, shrRepI32).insert(1, shrRepI32)
	if s1.eq(s2, shrRepI32) {
		t.Fatalf("Set.eq must be insertion-order sensitive")
	}
	if !s1.sameElements(s2, shrRepI32) {
		t.Fatalf("Set.sameElements must be order-insensitive")
	}
	s3 := s1.insert(3, shrRepI32)
	if s1.len(sp) != 2 || s3.len(sp) != 3 {
		t.Fatalf("Set CoW violation")
	}
	if got := s1.union(shrSetNew[int32]().insert(2, shrRepI32).insert(4, shrRepI32), shrRepI32).str(shrRepI32); got != "Set{1, 2, 4}" {
		t.Fatalf("Set.union = %s", got)
	}
	if got := s1.intersection(shrSetNew[int32]().insert(2, shrRepI32).insert(4, shrRepI32), shrRepI32).str(shrRepI32); got != "Set{2}" {
		t.Fatalf("Set.intersection = %s", got)
	}
	if got := s1.difference(shrSetNew[int32]().insert(2, shrRepI32), shrRepI32).str(shrRepI32); got != "Set{1}" {
		t.Fatalf("Set.difference = %s", got)
	}

	// Bytes CoW + 0..255 + UTF-8.
	bRes := shrBytesFromList(shrListOf[int32](65, 66, 67))
	if !bRes.isOk {
		t.Fatalf("Bytes.fromList valid failed: %+v", bRes)
	}
	b := bRes.okVal()
	if badList := shrBytesFromList(shrListOf[int32](65, 256)); badList.isOk {
		t.Fatalf("Bytes.fromList out-of-range should return Err")
	}
	b2 := b.set(1, 90, sp)
	if b.index(1, sp) != 66 || b2.index(1, sp) != 90 {
		t.Fatalf("Bytes CoW violation")
	}
	expectTrap(t, shrTrapBounds, func() { _ = b.set(0, 256, sp) })
	expectTrap(t, shrTrapBounds, func() { _ = b.set(0, -1, sp) })
	utfRes := b.toString()
	if !utfRes.isOk || utfRes.okVal() != "ABC" {
		t.Fatalf("Bytes.toString failed: %+v", utfRes)
	}
	badUtf := shrBytesFromOwned([]byte{0xff, 0xfe}).toString()
	if badUtf.isOk {
		t.Fatalf("expected invalid UTF-8 to return Err")
	}

	// Option / Result cmp ordering.
	if shrNone[int32]().cmp(shrSome[int32](0), shrRepI32) >= 0 {
		t.Fatalf("expected None < Some")
	}
	if shrOk[int32, string](1).cmp(shrErr[int32, string]("a"), shrRepI32, shrRepString) >= 0 {
		t.Fatalf("expected Ok < Err")
	}
}

func TestTaskScopePriorityAdaptAndForeignPanic(t *testing.T) {
	sp := shrSpan{File: "conc.sheer", Line: 1, Col: 1}

	// 1. Non-blocking covariant shrAdaptTask.
	gateCh := make(chan struct{})
	val, _, hasEarly := shrRunTaskScope[string, shrUnit](shrRootCtx(context.Background(), 0), func(c shrCtx, sc *shrTaskScope) (string, shrUnit, bool) {
		rawTask := shrSpawn(c, sc, sp, func(cc shrCtx) int32 {
			<-gateCh
			return 42
		})
		// Must NOT block even though gateCh is not yet closed!
		adapted := shrAdaptTask(rawTask, func(v int32) string {
			return "val=" + shrRepI32.str(v)
		})
		close(gateCh)
		return shrAwaitTask(c, adapted, sp), shrUnit{}, false
	})
	if hasEarly || val != "val=42" {
		t.Fatalf("shrAdaptTask got (%q, %v), want (\"val=42\", false)", val, hasEarly)
	}

	// 2. Root-cause non-cancel child trap beats body cancellation trap.
	trap := expectTrap(t, shrTrapDivZero, func() {
		_, _, _ = shrRunTaskScope[int32, int32](shrRootCtx(context.Background(), 0), func(c shrCtx, sc *shrTaskScope) (int32, int32, bool) {
			t1 := shrSpawn(c, sc, sp, func(cc shrCtx) int32 {
				return shrDivI32(1, 0, sp)
			})
			// Wait for child to cancel scope, then trigger body cancel trap.
			<-c.context().Done()
			c.step(sp) // throws SHR-TRAP-CANCELLED
			return shrAwaitTask(c, t1, sp), 0, false
		})
	})
	if trap.Code != shrTrapDivZero {
		t.Fatalf("expected child root-cause SHR-TRAP-DIVZERO, got %s", trap.Code)
	}

	// 3. Early return beats sibling cancellation trap caused by early return's own cancel().
	var siblingJoined atomic.Bool
	_, earlyVal, early := shrRunTaskScope[int32, string](shrRootCtx(context.Background(), 0), func(c shrCtx, sc *shrTaskScope) (int32, string, bool) {
		_ = shrSpawn(c, sc, sp, func(cc shrCtx) int32 {
			<-cc.context().Done()
			siblingJoined.Store(true)
			cc.step(sp) // throws SHR-TRAP-CANCELLED
			return 0
		})
		return 0, "early-ok", true
	})
	if !early || earlyVal != "early-ok" || !siblingJoined.Load() {
		t.Fatalf("early return failed: early=%v earlyVal=%q joined=%v", early, earlyVal, siblingJoined.Load())
	}

	// 4. Child real non-cancel trap beats early return.
	expectTrap(t, shrTrapOverflow, func() {
		_, _, _ = shrRunTaskScope[int32, string](shrRootCtx(context.Background(), 0), func(c shrCtx, sc *shrTaskScope) (int32, string, bool) {
			done := make(chan struct{})
			_ = shrSpawn(c, sc, sp, func(cc shrCtx) int32 {
				defer close(done)
				return shrAddI32(math.MaxInt32, 1, sp)
			})
			<-done
			return 0, "early-ignored", true
		})
	})

	// 5. Foreign Go panic in body MUST re-panic (NEVER swallowed) after joining children.
	var childFinished atomic.Bool
	func() {
		defer func() {
			r := recover()
			if r != "foreign-body-boom" {
				t.Fatalf("expected foreign body panic, got %v", r)
			}
		}()
		_, _, _ = shrRunTaskScope[int32, int32](shrRootCtx(context.Background(), 0), func(c shrCtx, sc *shrTaskScope) (int32, int32, bool) {
			_ = shrSpawn(c, sc, sp, func(cc shrCtx) int32 {
				<-cc.context().Done()
				childFinished.Store(true)
				return 0
			})
			panic("foreign-body-boom")
		})
	}()
	if !childFinished.Load() {
		t.Fatalf("expected child to be joined before foreign body panic re-panicked")
	}

	// 6. Foreign Go panic in child MUST re-panic (NEVER swallowed).
	func() {
		defer func() {
			r := recover()
			if r != "foreign-child-boom" {
				t.Fatalf("expected foreign child panic, got %v", r)
			}
		}()
		_, _, _ = shrRunTaskScope[int32, int32](shrRootCtx(context.Background(), 0), func(c shrCtx, sc *shrTaskScope) (int32, int32, bool) {
			_ = shrSpawn(c, sc, sp, func(cc shrCtx) int32 {
				panic("foreign-child-boom")
			})
			return 1, 0, false
		})
	}()
}

func TestCallDepth1024ExactBoundaryAndStepLimit(t *testing.T) {
	sp := shrSpan{File: "rec.sheer", Line: 1, Col: 1}
	var recurse func(shrCtx, int) int
	recurse = func(c shrCtx, n int) int {
		c = c.enter(sp)
		if n == 0 {
			return 0
		}
		return recurse(c, n-1)
	}

	// Simulate main() entering at depth 1, then calling recurse(n).
	mainCtx := shrRootCtx(context.Background(), 0).enter(sp)
	if got := recurse(mainCtx, 1022); got != 0 {
		t.Fatalf("recurse(1022) = %d, want 0", got)
	}
	expectTrap(t, shrTrapStackOverflow, func() {
		_ = recurse(mainCtx, 1023)
	})

	// Step limit check.
	stepCtx := shrRootCtx(context.Background(), 3)
	stepCtx.step(sp)
	stepCtx.step(sp)
	stepCtx.step(sp)
	expectTrap(t, shrTrapStepLimit, func() {
		stepCtx.step(sp)
	})
}

func TestHostEffectsBasic(t *testing.T) {
	sp := shrSpan{File: "host.sheer", Line: 1, Col: 1}
	c := shrRootCtx(context.Background(), 0)

	// Env
	env := &shrHostEnv{env: map[string]string{"FOO": "bar"}}
	if r := env.get(c, sp, "FOO"); !r.isOk || r.okVal() != "bar" {
		t.Fatalf("Env.get(FOO) failed: %+v", r)
	}
	if r := env.get(c, sp, "MISSING"); r.isOk {
		t.Fatalf("Env.get(MISSING) should fail")
	}

	// Stdio (persistent unbuffered stdin)
	var outBuf, errBuf bytes.Buffer
	stdio := &shrHostStdio{
		stdout: &outBuf,
		stderr: &errBuf,
		stdin:  strings.NewReader("line1\r\nline2\n"),
	}
	stdio.println(c, sp, "hi")
	stdio.print(c, sp, "there")
	stdio.eprintln(c, sp, "oops")
	if outBuf.String() != "hi\nthere" || errBuf.String() != "oops\n" {
		t.Fatalf("stdio output mismatch: out=%q err=%q", outBuf.String(), errBuf.String())
	}
	if l1 := stdio.readLine(c, sp); !l1.isOk || l1.okVal() != "line1" {
		t.Fatalf("readLine 1 = %+v", l1)
	}
	if l2 := stdio.readLine(c, sp); !l2.isOk || l2.okVal() != "line2" {
		t.Fatalf("readLine 2 = %+v", l2)
	}
	if l3 := stdio.readLine(c, sp); l3.isOk || l3.errVal() != "EOF" {
		t.Fatalf("readLine 3 = %+v", l3)
	}

	// Fs with root isolation
	tmp := t.TempDir()
	fsHost := &shrHostFs{root: tmp}
	if r := fsHost.writeText(c, sp, "hello.txt", "world"); !r.isOk {
		t.Fatalf("Fs.writeText failed: %+v", r)
	}
	if r := fsHost.exists(c, sp, "hello.txt"); !r.isOk || !r.okVal() {
		t.Fatalf("Fs.exists failed: %+v", r)
	}
	if r := fsHost.readText(c, sp, "hello.txt"); !r.isOk || r.okVal() != "world" {
		t.Fatalf("Fs.readText failed: %+v", r)
	}
	if r := fsHost.readText(c, sp, "../escape.txt"); r.isOk {
		t.Fatalf("Fs root escape should fail")
	}
	_ = filepath.Join(tmp, "hello.txt")
	_ = os.ErrNotExist

	// Clock & Random
	clk := &shrHostClock{nowFn: func() int64 { return 1700000000000 }}
	if clk.nowMillis(c, sp) != 1700000000000 {
		t.Fatalf("Clock mismatch")
	}
	rnd := shrNewHostRandom()
	if b := rnd.nextBytes(c, sp, 16); b.len(sp) != 16 {
		t.Fatalf("Random.nextBytes len=%d", b.len(sp))
	}
	expectTrap(t, shrTrapBounds, func() { _ = rnd.nextBytes(c, sp, -1) })
}

func TestHttpServerHeadersDepthClampTrapAnd503Shutdown(t *testing.T) {
	sp := shrSpan{File: "http.sheer", Line: 1, Col: 1}
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()

	// Start listen from deep call depth (500) to verify depth resets to 0 in callback.
	deepCtx := shrRootCtx(ctx, 0)
	deepCtx.depth = 500

	addrCh := make(chan string, 1)
	srv := &shrHostHttpServer{
		onListen: func(addr string) {
			addrCh <- addr
		},
	}

	inHandlerCh := make(chan struct{}, 1)
	releaseHandlerCh := make(chan struct{})
	var releaseOnce sync.Once

	doneCh := make(chan shrResult[shrUnit, string], 1)
	go func() {
		doneCh <- srv.listen(deepCtx, sp, "127.0.0.1:0", func(reqCtx shrCtx, req shrHttpRequest) shrHttpResponse {
			if reqCtx.depth != 0 {
				shrThrow(shrTrapRuntime, sp, "callback depth was not reset to 0")
			}
			switch req.Path {
			case "/headers":
				keys := req.Headers.keys().str(shrRepString)
				return shrHttpResponse{Status: 201, ContentType: "text/plain", Body: keys}
			case "/clamp":
				return shrHttpResponse{Status: 99, ContentType: "text/plain", Body: "bad-status"}
			case "/trap":
				shrThrow(shrTrapDivZero, sp, "handler boom")
				return shrHttpResponse{}
			case "/slow":
				select {
				case inHandlerCh <- struct{}{}:
				default:
				}
				<-releaseHandlerCh
				return shrHttpResponse{Status: 200, ContentType: "text/plain", Body: "slow-done"}
			default:
				return shrHttpResponse{Status: 404, ContentType: "text/plain", Body: "not-found"}
			}
		})
	}()

	addr := <-addrCh
	client := &http.Client{Timeout: 5 * time.Second}

	// 1. Sorted headers + depth reset + 201 status.
	req, _ := http.NewRequest("GET", "http://"+addr+"/headers", nil)
	req.Header.Set("X-Zeta", "1")
	req.Header.Set("X-Alpha", "2")
	resp, err := client.Do(req)
	if err != nil {
		t.Fatalf("GET /headers failed: %v", err)
	}
	body, _ := io.ReadAll(resp.Body)
	resp.Body.Close()
	if resp.StatusCode != 201 {
		t.Fatalf("GET /headers status = %d, want 201", resp.StatusCode)
	}
	bodyStr := string(body)
	idxAlpha := strings.Index(bodyStr, "X-Alpha")
	idxZeta := strings.Index(bodyStr, "X-Zeta")
	if idxAlpha < 0 || idxZeta < 0 || idxAlpha > idxZeta {
		t.Fatalf("headers not sorted: %q", bodyStr)
	}

	// 2. Status clamping (<100 -> 500).
	resp2, err := client.Get("http://" + addr + "/clamp")
	if err != nil {
		t.Fatalf("GET /clamp failed: %v", err)
	}
	resp2.Body.Close()
	if resp2.StatusCode != 500 {
		t.Fatalf("GET /clamp status = %d, want 500", resp2.StatusCode)
	}

	// 3. Handler trap -> 500.
	resp3, err := client.Get("http://" + addr + "/trap")
	if err != nil {
		t.Fatalf("GET /trap failed: %v", err)
	}
	b3, _ := io.ReadAll(resp3.Body)
	resp3.Body.Close()
	if resp3.StatusCode != 500 || !strings.Contains(string(b3), shrTrapDivZero) {
		t.Fatalf("GET /trap = %d %q", resp3.StatusCode, string(b3))
	}

	// 4. Slow request + cancellation -> clean shutdown & post-ReadAll 503 gate.
	pr, pw := io.Pipe()
	bodyReqDone := make(chan int, 1)
	go func() {
		r, err := client.Post("http://"+addr+"/headers", "text/plain", pr)
		if err != nil {
			bodyReqDone <- -1
			return
		}
		r.Body.Close()
		bodyReqDone <- r.StatusCode
	}()

	// Also start an in-flight /slow request so Shutdown waits for handlerWG.
	slowDone := make(chan int, 1)
	go func() {
		r, err := client.Get("http://" + addr + "/slow")
		if err != nil {
			slowDone <- -1
			return
		}
		r.Body.Close()
		slowDone <- r.StatusCode
	}()
	<-inHandlerCh

	// Trigger shutdown while both requests are active.
	cancel()
	// Give shutdown goroutine a brief moment to flip handlersClosed before closing pipe.
	time.Sleep(50 * time.Millisecond)
	_ = pw.Close()
	releaseOnce.Do(func() { close(releaseHandlerCh) })

	if st := <-slowDone; st != 200 {
		t.Fatalf("/slow status = %d, want 200", st)
	}
	if st := <-bodyReqDone; st != http.StatusServiceUnavailable && st != -1 {
		t.Fatalf("post-ReadAll during shutdown status = %d, want 503 (or closed conn)", st)
	}

	res := <-doneCh
	if !res.isOk {
		t.Fatalf("listen returned Err on graceful shutdown: %+v", res)
	}
}

type testRecNode[T any] struct {
	v    T
	next shrOption[testRecNode[T]]
}

func testRepRecNode[T any](trT *shrTypeRep[T]) *shrTypeRep[testRecNode[T]] {
	rep := &shrTypeRep[testRecNode[T]]{}
	optNext := shrRepOption(rep)
	rep.eq = func(a, b testRecNode[T]) bool {
		return trT.eq(a.v, b.v) && optNext.eq(a.next, b.next)
	}
	rep.cmp = func(a, b testRecNode[T]) int {
		if c := trT.cmp(a.v, b.v); c != 0 {
			return c
		}
		return optNext.cmp(a.next, b.next)
	}
	rep.str = func(a testRecNode[T]) string {
		return "Node { v: " + trT.str(a.v) + ", next: " + optNext.str(a.next) + " }"
	}
	rep.hash = func(h *shrHasher, a testRecNode[T]) {
		trT.hash(h, a.v)
		optNext.hash(h, a.next)
	}
	return rep
}

func TestRecursiveADTTypeRepKnotTying(t *testing.T) {
	nodeRep := testRepRecNode(shrRepI32)

	n1 := testRecNode[int32]{
		v: 1,
		next: shrSome(testRecNode[int32]{
			v: 2,
			next: shrSome(testRecNode[int32]{
				v:    3,
				next: shrNone[testRecNode[int32]](),
			}),
		}),
	}
	n1Copy := testRecNode[int32]{
		v: 1,
		next: shrSome(testRecNode[int32]{
			v: 2,
			next: shrSome(testRecNode[int32]{
				v:    3,
				next: shrNone[testRecNode[int32]](),
			}),
		}),
	}
	n2 := testRecNode[int32]{
		v: 1,
		next: shrSome(testRecNode[int32]{
			v:    4,
			next: shrNone[testRecNode[int32]](),
		}),
	}

	if !nodeRep.eq(n1, n1Copy) {
		t.Fatalf("expected equal recursive Node[int32] chains")
	}
	if nodeRep.eq(n1, n2) {
		t.Fatalf("expected unequal recursive Node[int32] chains")
	}
	if nodeRep.cmp(n1, n2) >= 0 {
		t.Fatalf("expected n1 < n2 lexicographically")
	}
	if nodeRep.cmp(n1, n1Copy) != 0 {
		t.Fatalf("expected n1 == n1Copy under cmp")
	}
	wantStr := "Node { v: 1, next: Some(Node { v: 2, next: Some(Node { v: 3, next: None }) }) }"
	if got := nodeRep.str(n1); got != wantStr {
		t.Fatalf("nodeRep.str(n1) = %q, want %q", got, wantStr)
	}

	// Verify shrRepOpaque works as expected.
	opRep := shrRepOpaque[int32]("<actor Counter>")
	if opRep.eq(1, 1) || opRep.cmp(1, 2) != 0 || opRep.str(1) != "<actor Counter>" {
		t.Fatalf("unexpected shrRepOpaque behavior")
	}
}

func TestMVSCollectionsConcurrentCASStress(t *testing.T) {
	sp := shrSpan{File: "cas_stress.sheer", Line: 1, Col: 1}

	baseList := shrListWithCapacity[int32](64, sp)
	baseList = baseList.push(10, sp)
	baseList = baseList.push(20, sp)
	baseList = baseList.push(30, sp)

	baseBytes := shrBytesWithCapacity(64, sp)
	baseBytes = baseBytes.push(1, sp)
	baseBytes = baseBytes.push(2, sp)
	baseBytes = baseBytes.push(3, sp)

	const workers = 64
	startCh := make(chan struct{})
	var readyWG sync.WaitGroup
	var doneWG sync.WaitGroup
	errs := make([]string, workers)

	for i := 0; i < workers; i++ {
		readyWG.Add(1)
		doneWG.Add(1)
		go func(id int32) {
			defer doneWG.Done()
			readyWG.Done()
			<-startCh

			// Race direct self-append on shared base buffers with spare tail capacity.
			baseSelfList := baseList.append(baseList, sp)
			if baseSelfList.str(shrRepI32) != "[10, 20, 30, 10, 20, 30]" {
				errs[id] = fmt.Sprintf("worker %d baseSelfList = %s", id, baseSelfList.str(shrRepI32))
				return
			}
			baseSelfBytes := baseBytes.append(baseBytes, sp)
			if baseSelfBytes.str() != "Bytes[1, 2, 3, 1, 2, 3]" {
				errs[id] = fmt.Sprintf("worker %d baseSelfBytes = %s", id, baseSelfBytes.str())
				return
			}

			// List CoW operations: push, append, pop, push, slice, self-append, setIndex.
			l := baseList.push(100+id, sp)
			l = l.append(shrListOf[int32](200+id, 300+id), sp)
			lPop, popped := l.pop()
			if !popped.isSome() || popped.unwrap(sp) != 300+id || lPop.len(sp) != 5 {
				errs[id] = fmt.Sprintf("worker %d list pop mismatch: len=%d", id, lPop.len(sp))
				return
			}
			l = lPop.push(400+id, sp)
			lSlice := l.slice(shrRangeI32{start: 1, end: 5}, sp)
			lSlicePush := lSlice.push(500+id, sp)
			lSelf := l.append(l, sp)
			lSet := lSelf.setIndex(0, 900+id, sp)

			wantL := fmt.Sprintf("[10, 20, 30, %d, %d, %d]", 100+id, 200+id, 400+id)
			if l.len(sp) != 6 || l.str(shrRepI32) != wantL {
				errs[id] = fmt.Sprintf("worker %d list = %s, want %s", id, l.str(shrRepI32), wantL)
				return
			}
			wantLSlice := fmt.Sprintf("[20, 30, %d, %d, %d]", 100+id, 200+id, 500+id)
			if lSlicePush.len(sp) != 5 || lSlicePush.str(shrRepI32) != wantLSlice {
				errs[id] = fmt.Sprintf("worker %d list slice push = %s, want %s", id, lSlicePush.str(shrRepI32), wantLSlice)
				return
			}
			if lSelf.len(sp) != 12 || lSelf.index(0, sp) != 10 || lSelf.index(6, sp) != 10 || lSelf.index(11, sp) != 400+id {
				errs[id] = fmt.Sprintf("worker %d list self-append mismatch: %s", id, lSelf.str(shrRepI32))
				return
			}
			if lSet.len(sp) != 12 || lSet.index(0, sp) != 900+id || lSelf.index(0, sp) != 10 {
				errs[id] = fmt.Sprintf("worker %d list setIndex mismatch", id)
				return
			}

			// Bytes CoW operations: push, append, slice, self-append, set.
			b0 := (id*3 + 1) % 256
			b1 := (id + 10) % 256
			b2 := (id + 20) % 256
			b3 := (id + 30) % 256
			b := baseBytes.push(b0, sp)
			b = b.append(shrBytesFromOwned([]byte{byte(b1), byte(b2)}), sp)
			bSlice := b.slice(shrRangeI32{start: 1, end: 5}, sp)
			bSlicePush := bSlice.push(b3, sp)
			bSelf := b.append(b, sp)
			bSet := bSelf.set(0, (id+77)%256, sp)

			wantB := fmt.Sprintf("Bytes[1, 2, 3, %d, %d, %d]", b0, b1, b2)
			if b.len(sp) != 6 || b.str() != wantB {
				errs[id] = fmt.Sprintf("worker %d bytes = %s, want %s", id, b.str(), wantB)
				return
			}
			wantBSlice := fmt.Sprintf("Bytes[2, 3, %d, %d, %d]", b0, b1, b3)
			if bSlicePush.len(sp) != 5 || bSlicePush.str() != wantBSlice {
				errs[id] = fmt.Sprintf("worker %d bytes slice push = %s, want %s", id, bSlicePush.str(), wantBSlice)
				return
			}
			if bSelf.len(sp) != 12 || bSelf.index(0, sp) != 1 || bSelf.index(6, sp) != 1 || bSelf.index(11, sp) != b2 {
				errs[id] = fmt.Sprintf("worker %d bytes self-append mismatch: %s", id, bSelf.str())
				return
			}
			if bSet.len(sp) != 12 || bSet.index(0, sp) != (id+77)%256 || bSelf.index(0, sp) != 1 {
				errs[id] = fmt.Sprintf("worker %d bytes set mismatch", id)
				return
			}
		}(int32(i))
	}

	readyWG.Wait()
	close(startCh)
	doneWG.Wait()

	for _, msg := range errs {
		if msg != "" {
			t.Fatal(msg)
		}
	}

	if baseList.len(sp) != 3 || baseList.str(shrRepI32) != "[10, 20, 30]" {
		t.Fatalf("baseList mutated after concurrent stress: %s", baseList.str(shrRepI32))
	}
	if baseBytes.len(sp) != 3 || baseBytes.str() != "Bytes[1, 2, 3]" {
		t.Fatalf("baseBytes mutated after concurrent stress: %s", baseBytes.str())
	}
}

func TestHostEffectsUTF8Boundaries(t *testing.T) {
	const wantErr = "invalid UTF-8 byte sequence"
	sp := shrSpan{File: "utf8_host.sheer", Line: 1, Col: 1}
	c := shrRootCtx(context.Background(), 0)

	// 1. Fs.readText
	tmp := t.TempDir()
	if err := os.WriteFile(filepath.Join(tmp, "bad.txt"), []byte{0xFF, 0xFE, 0x41}, 0o644); err != nil {
		t.Fatalf("write bad.txt: %v", err)
	}
	if err := os.WriteFile(filepath.Join(tmp, "good.txt"), []byte("こんにちは"), 0o644); err != nil {
		t.Fatalf("write good.txt: %v", err)
	}
	fsHost := &shrHostFs{root: tmp}
	if r := fsHost.readText(c, sp, "bad.txt"); r.isOk || r.errVal() != wantErr {
		t.Fatalf("Fs.readText(bad.txt) = %+v, want Err(%q)", r, wantErr)
	}
	if r := fsHost.readText(c, sp, "good.txt"); !r.isOk || r.okVal() != "こんにちは" {
		t.Fatalf("Fs.readText(good.txt) = %+v, want Ok(\"こんにちは\")", r)
	}

	// 2. Stdio.readLine
	stdio := &shrHostStdio{
		stdin: bytes.NewReader([]byte{0xFF, 0xFE, '\n', 'o', 'k', '\n'}),
	}
	if r := stdio.readLine(c, sp); r.isOk || r.errVal() != wantErr {
		t.Fatalf("Stdio.readLine invalid = %+v, want Err(%q)", r, wantErr)
	}
	if r := stdio.readLine(c, sp); !r.isOk || r.okVal() != "ok" {
		t.Fatalf("Stdio.readLine valid = %+v, want Ok(\"ok\")", r)
	}

	// 3. Env.get
	env := &shrHostEnv{env: map[string]string{
		"BAD":  "\xff\xfe",
		"GOOD": "valid-utf8",
	}}
	if r := env.get(c, sp, "BAD"); r.isOk || r.errVal() != wantErr {
		t.Fatalf("Env.get(BAD) = %+v, want Err(%q)", r, wantErr)
	}
	if r := env.get(c, sp, "GOOD"); !r.isOk || r.okVal() != "valid-utf8" {
		t.Fatalf("Env.get(GOOD) = %+v, want Ok(\"valid-utf8\")", r)
	}

	// 4. shrSanitizeUTF8
	sanitized := shrSanitizeUTF8("a\xff\xfeb")
	if !utf8.ValidString(sanitized) || sanitized != "a\uFFFDb" {
		t.Fatalf("shrSanitizeUTF8 = %q, want %q", sanitized, "a\uFFFDb")
	}
}
`
