package codegen_test

import (
	"bytes"
	"context"
	"strings"
	"testing"
	"time"

	"github.com/sheerlang/sheer/internal/codegen"
	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/interp"
	"github.com/sheerlang/sheer/internal/stdembed"
)

func TestM2Diff_StdMathParity(t *testing.T) {
	src := `module app.m2_std_math_test

import std.math.{
    minInt32, maxInt32, clampInt32, absInt32,
    minInt64, maxInt64, clampInt64, absInt64
}

@test
fn testAllStdMathFunctionsAndBoundaries() {
    let min32: Int32 = -2147483648
    let min32Plus1: Int32 = -2147483647
    let max32: Int32 = 2147483647

    assert minInt32(a: 3, b: 7) == 3
    assert minInt32(a: 7, b: 3) == 3
    assert minInt32(a: min32, b: max32) == min32
    assert minInt32(a: min32Plus1, b: max32) == min32Plus1

    assert maxInt32(a: 3, b: 7) == 7
    assert maxInt32(a: 7, b: 3) == 7
    assert maxInt32(a: min32, b: max32) == max32
    assert maxInt32(a: min32Plus1, b: max32) == max32

    assert clampInt32(x: 5, lo: 0, hi: 10) == 5
    assert clampInt32(x: -10, lo: 0, hi: 10) == 0
    assert clampInt32(x: 25, lo: 0, hi: 10) == 10
    assert clampInt32(x: min32Plus1, lo: min32Plus1, hi: max32) == min32Plus1
    assert clampInt32(x: max32, lo: min32Plus1, hi: max32) == max32
    assert clampInt32(x: 7, lo: 7, hi: 7) == 7

    assert absInt32(0) == 0
    assert absInt32(42) == 42
    assert absInt32(-42) == 42
    assert absInt32(min32Plus1) == max32
    assert absInt32(max32) == max32

    let min64: Int64 = -9223372036854775808
    let min64Plus1: Int64 = -9223372036854775807
    let max64: Int64 = 9223372036854775807

    assert minInt64(a: 10, b: 20) == 10
    assert minInt64(a: 20, b: 10) == 10
    assert minInt64(a: min64, b: max64) == min64
    assert minInt64(a: min64Plus1, b: max64) == min64Plus1

    assert maxInt64(a: 10, b: 20) == 20
    assert maxInt64(a: 20, b: 10) == 20
    assert maxInt64(a: min64, b: max64) == max64
    assert maxInt64(a: min64Plus1, b: max64) == max64

    assert clampInt64(x: 50, lo: 10, hi: 100) == 50
    assert clampInt64(x: -5, lo: 10, hi: 100) == 10
    assert clampInt64(x: 500, lo: 10, hi: 100) == 100
    assert clampInt64(x: min64Plus1, lo: min64Plus1, hi: max64) == min64Plus1
    assert clampInt64(x: max64, lo: min64Plus1, hi: max64) == max64

    assert absInt64(0) == 0
    assert absInt64(1000000000000) == 1000000000000
    assert absInt64(-1000000000000) == 1000000000000
    assert absInt64(min64Plus1) == max64
    assert absInt64(max64) == max64
}

@test
fn testClampInt32RequiresTrap() {
    let _ = clampInt32(x: 0, lo: 10, hi: 5)
}

@test
fn testAbsInt32MinRequiresTrap() {
    let _ = absInt32(-2147483648)
}

@test
fn testAbsInt64MinRequiresTrap() {
    let _ = absInt64(-9223372036854775808)
}
`
	prog := checkSingleTestProg(t, src, "domain", true)
	assertDiffTestProgram(t, prog, map[string]string{
		"testClampInt32RequiresTrap":  interp.TrapContract,
		"testAbsInt32MinRequiresTrap": interp.TrapContract,
		"testAbsInt64MinRequiresTrap": interp.TrapContract,
	})
}

func TestM2Diff_RandomNextBytesContractAndBoundsParity(t *testing.T) {
	t.Run("ValidMain_RandomSliceAndClamp", func(t *testing.T) {
		src := `module app.main

import std.random.{Random}
import std.math.{clampInt32}
import std.os.io.{Stdio}

pub fn main()
    effects { Random, Stdio }
{
    let buf = Random.nextBytes(16)
    let sub = buf.slice(0..<8)
    let bufLen = buf.len()
    let subLen = sub.len()
    let clamped = clampInt32(x: bufLen, lo: 0, hi: 32)
    Stdio.println("buf=${bufLen},sub=${subLen},clamped=${clamped}")
}
`
		prog := checkSingleTestProg(t, src, "service", false)
		stdout, stderr, exitCode := assertDiffMainProgram(t, prog, "app.main", nil, nil)
		if exitCode != 0 || stderr != "" {
			t.Fatalf("unexpected exit=%d stderr=%q stdout=%q", exitCode, stderr, stdout)
		}
		if stdout != "buf=16,sub=8,clamped=16\n" {
			t.Fatalf("stdout = %q, want %q", stdout, "buf=16,sub=8,clamped=16\n")
		}
	})

	t.Run("BoundsTrap_NegativeLength", func(t *testing.T) {
		src := `module app.main

import std.random.{Random}

pub fn main()
    effects { Random }
{
    let _ = Random.nextBytes(-1)
}
`
		prog := checkSingleTestProg(t, src, "service", false)
		_, stderr, exitCode := assertDiffMainProgram(t, prog, "app.main", nil, nil)
		if exitCode != 1 {
			t.Fatalf("exitCode = %d, want 1", exitCode)
		}
		if !strings.Contains(stderr, interp.TrapBounds) {
			t.Fatalf("stderr = %q, want %s", stderr, interp.TrapBounds)
		}
	})

	t.Run("BoundsTrap_ExcessiveLength", func(t *testing.T) {
		src := `module app.main

import std.random.{Random}

pub fn main()
    effects { Random }
{
    let _ = Random.nextBytes(67108865)
}
`
		prog := checkSingleTestProg(t, src, "service", false)
		_, stderr, exitCode := assertDiffMainProgram(t, prog, "app.main", nil, nil)
		if exitCode != 1 {
			t.Fatalf("exitCode = %d, want 1", exitCode)
		}
		if !strings.Contains(stderr, interp.TrapBounds) {
			t.Fatalf("stderr = %q, want %s", stderr, interp.TrapBounds)
		}
	})

	t.Run("MockWith_FaultyAndValidRandomEnsuresClauseSpanParity", func(t *testing.T) {
		src := `module app.m2_random_mock_test

import std.random.{Random}

struct ShortRandom {}

impl Random for ShortRandom {
    fn nextInt32(self) -> Int32 {
        return 0
    }

    fn nextInt64(self) -> Int64 {
        return 0
    }

    fn nextBytes(self, length: Int32) -> Bytes {
        return Bytes.new()
    }
}

struct GoodRandom {}

impl Random for GoodRandom {
    fn nextInt32(self) -> Int32 {
        return 7
    }

    fn nextInt64(self) -> Int64 {
        return 7
    }

    fn nextBytes(self, length: Int32) -> Bytes {
        let mut out = Bytes.withCapacity(length)
        let mut i: Int32 = 0
        while i < length {
            out.push(0x41)
            i += 1
        }
        return out
    }
}

@test
fn testValidRandomMockPasses() {
    with { Random: GoodRandom {} } {
        let b = Random.nextBytes(16)
        assert b.len() == 16
        assert b.byteAt(0) == 0x41
    }
}

@test
fn testFaultyRandomMockTrapsWithContractAtStdRandomSpan() {
    with { Random: ShortRandom {} } {
        let _ = Random.nextBytes(16)
    }
}
`
		prog := checkSingleTestProg(t, src, "service", true)
		// assertDiffTestProgram asserts EXACT byte-for-byte Trap Detail parity (including file:line:col!).
		assertDiffTestProgram(t, prog, map[string]string{
			"testFaultyRandomMockTrapsWithContractAtStdRandomSpan": interp.TrapContract,
		})

		// Explicitly confirm the trap detail carries `<std:std/random.sheer>:line:col` in BOTH backends.
		rndMod := prog.CanonicalModule("std.random")
		var wantSpan cst.Span
		if rndMod != nil && rndMod.Types["Random"] != nil {
			for _, op := range rndMod.Types["Random"].Ops {
				if op != nil && op.Name == "nextBytes" && op.Decl != nil {
					for _, cl := range op.Decl.Contracts {
						if cl != nil && cl.Kind == cst.ClauseEnsures {
							wantSpan = cl.Span
						}
					}
				}
			}
		}
		if wantSpan.Start.Line == 0 {
			t.Fatalf("missing ensures clause span on std.random.Random.nextBytes")
		}
		ctx, cancel := context.WithTimeout(context.Background(), 15*time.Second)
		defer cancel()
		rt, err := interp.New(prog, interp.Options{Context: ctx})
		if err != nil {
			t.Fatalf("interp.New failed: %v", err)
		}
		sum := rt.RunTests(ctx, "testFaultyRandomMockTrapsWithContractAtStdRandomSpan")
		if len(sum.Results) != 1 || sum.Results[0].Trap == nil {
			t.Fatalf("expected 1 trapped test, got %+v", sum.Results)
		}
		trap := sum.Results[0].Trap
		if trap.File != "<std:std/random.sheer>" {
			t.Fatalf("trap.File = %q, want <std:std/random.sheer>", trap.File)
		}
		if trap.Span.Start.Line != wantSpan.Start.Line || trap.Span.Start.Column != wantSpan.Start.Column {
			t.Fatalf("trap.Span = %d:%d, want %d:%d",
				trap.Span.Start.Line, trap.Span.Start.Column,
				wantSpan.Start.Line, wantSpan.Start.Column)
		}
	})
}

func TestM2Codegen_PureStdEmittedOnlyWhenReached(t *testing.T) {
	// 1. Verify SupportsHostOp covers all 18 closed Host ABI v1 operations.
	ops := stdembed.AllHostABIOps()
	if len(ops) != 18 {
		t.Fatalf("expected 18 Host ABI v1 ops, got %d", len(ops))
	}
	for _, op := range ops {
		if !codegen.SupportsHostOp(op.ID) {
			t.Errorf("codegen.SupportsHostOp(%s) = false, want true", op.ID.String())
		}
	}
	if codegen.SupportsHostOp(stdembed.HostOpNone) {
		t.Errorf("codegen.SupportsHostOp(HostOpNone) = true, want false")
	}
	if codegen.SupportsHostOp(stdembed.HostOpID(255)) {
		t.Errorf("codegen.SupportsHostOp(255) = true, want false")
	}

	// 2. Program NOT importing std.math (even using Host-ABI std.* modules) must emit
	// NO shr_mod_std_*.go files at all.
	noMathSrc := `module app.main

import std.os.io.{Stdio}
import std.random.{Random}
import std.net.http.{Http, HttpRequest, HttpResponse, HttpServer}

pub fn main()
    effects { Stdio, Random }
{
    let b = Random.nextBytes(4)
    let _ = HttpServer.default()
    let n = b.len()
    Stdio.println("len=${n}")
}
`
	noMathProg := checkSingleTestProg(t, noMathSrc, "service", false)
	outNoMath, err := codegen.Generate(noMathProg, codegen.Options{Mode: codegen.ModeMain, MainModule: "app.main"})
	if err != nil {
		t.Fatalf("codegen.Generate(noMath) failed: %v", err)
	}
	for _, f := range outNoMath.Files {
		if strings.HasPrefix(f.Name, "shr_mod_std_") {
			t.Errorf("unexpected std module file emitted when no pure std module is reached: %s", f.Name)
		}
	}

	// 3. Program importing std.math + Host-ABI modules emits shr_mod_std_math.go deterministically,
	// and STILL emits NO shr_mod_std_*.go files for Host-ABI modules!
	withMathSrc := `module app.main

import std.math.{clampInt32}
import std.os.io.{Stdio}
import std.random.{Random}
import std.net.http.{HttpServer}

pub fn main()
    effects { Stdio, Random }
{
    let b = Random.nextBytes(8)
    let _ = HttpServer.default()
    let c = clampInt32(x: b.len(), lo: 0, hi: 16)
    Stdio.println("c=${c}")
}
`
	withMathProg := checkSingleTestProg(t, withMathSrc, "service", false)
	out1, err := codegen.Generate(withMathProg, codegen.Options{Mode: codegen.ModeMain, MainModule: "app.main"})
	if err != nil {
		t.Fatalf("codegen.Generate(withMath #1) failed: %v", err)
	}
	out2, err := codegen.Generate(withMathProg, codegen.Options{Mode: codegen.ModeMain, MainModule: "app.main"})
	if err != nil {
		t.Fatalf("codegen.Generate(withMath #2) failed: %v", err)
	}

	if len(out1.Files) != len(out2.Files) {
		t.Fatalf("non-deterministic file count: %d vs %d", len(out1.Files), len(out2.Files))
	}

	foundStdMath := false
	for i, f1 := range out1.Files {
		f2 := out2.Files[i]
		if f1.Name != f2.Name || !bytes.Equal(f1.Content, f2.Content) {
			t.Errorf("non-deterministic output for file %q vs %q", f1.Name, f2.Name)
		}
		if bytes.Contains(f1.Content, []byte("\r\n")) {
			t.Errorf("generated file %q contains CRLF", f1.Name)
		}
		if f1.Name == "shr_mod_std_math.go" {
			foundStdMath = true
			if !strings.Contains(string(f1.Content), "shrF_std_0math_2clampInt32") {
				t.Errorf("shr_mod_std_math.go missing shrF_std_0math_2clampInt32")
			}
		} else if strings.HasPrefix(f1.Name, "shr_mod_std_") {
			t.Errorf("unexpected Host-ABI std module file emitted: %s", f1.Name)
		}
	}
	if !foundStdMath {
		t.Fatalf("expected shr_mod_std_math.go to be emitted when std.math is imported")
	}
}
