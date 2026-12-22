package interp

import (
	"bytes"
	"context"
	"strings"
	"testing"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/sir"
	"github.com/sheerlang/sheer/internal/stdembed"
)

func TestM2Interp_SupportsHostOpCoversAllHostABIOps(t *testing.T) {
	ops := stdembed.AllHostABIOps()
	if len(ops) != 18 {
		t.Fatalf("expected 18 Host ABI v1 ops, got %d", len(ops))
	}
	for _, op := range ops {
		if !SupportsHostOp(op.ID) {
			t.Errorf("interp.SupportsHostOp(%s) = false, want true", op.ID.String())
		}
	}
	if SupportsHostOp(stdembed.HostOpNone) {
		t.Errorf("interp.SupportsHostOp(HostOpNone) = true, want false")
	}
	if SupportsHostOp(stdembed.HostOpID(255)) {
		t.Errorf("interp.SupportsHostOp(255) = true, want false")
	}
}

func TestM2Interp_FaultyHostOverrideTrapsWithContract(t *testing.T) {
	src := `module app.main

import std.random.{Random}
import std.os.io.{Stdio}

pub fn main()
    effects { Random, Stdio }
{
    let b = Random.nextBytes(16)
    let n = b.len()
    Stdio.println("len=${n}")
}
`
	prog := sir.CheckSingleSource("app/main.sheer", src, "service", false, sir.CheckOptions{})
	if cst.HasErrors(prog.Diagnostics) {
		t.Fatalf("SIR check failed: %+v", prog.Diagnostics)
	}

	// Find the exact ensures clause span from the real embedded std.random module.
	rndMod := prog.CanonicalModule("std.random")
	if rndMod == nil || !rndMod.IsEmbeddedStd() {
		t.Fatalf("expected embedded std.random module")
	}
	var wantSpan cst.Span
	if td := rndMod.Types["Random"]; td != nil {
		for _, op := range td.Ops {
			if op != nil && op.Name == "nextBytes" && op.Decl != nil {
				for _, cl := range op.Decl.Contracts {
					if cl != nil && cl.Kind == cst.ClauseEnsures {
						wantSpan = cl.Span
						break
					}
				}
			}
		}
	}
	if wantSpan.Start.Line == 0 {
		t.Fatalf("could not locate ensures clause span on std.random.Random.nextBytes")
	}

	// 1. Faulty host returning 3 bytes when length == 16 must trap with SHR-TRAP-CONTRACT
	// at `<std:std/random.sheer>:line:col`.
	var stdout bytes.Buffer
	faultyHost := NewHostRuntime(HostConfig{
		Stdout:  &stdout,
		AllowOS: false,
		OverrideHostOp: map[stdembed.HostOpID]func(ctx context.Context, args []Value) (Value, *TrapError){
			stdembed.HostOpRandomNextBytes: func(_ context.Context, _ []Value) (Value, *TrapError) {
				return NewBytesVal([]byte{1, 2, 3}), nil
			},
		},
	})
	rt, err := New(prog, Options{Host: faultyHost})
	if err != nil {
		t.Fatalf("interp.New failed: %v", err)
	}
	_, trap := rt.RunMain(context.Background(), "app.main")
	if trap == nil {
		t.Fatalf("expected SHR-TRAP-CONTRACT from faulty Random.nextBytes host override, got nil (stdout=%q)", stdout.String())
	}
	if trap.Code != TrapContract {
		t.Fatalf("trap.Code = %q, want %q (full: %s)", trap.Code, TrapContract, trap.Error())
	}
	if trap.File != "<std:std/random.sheer>" {
		t.Fatalf("trap.File = %q, want %q (full: %s)", trap.File, "<std:std/random.sheer>", trap.Error())
	}
	if trap.Span.Start.Line != wantSpan.Start.Line || trap.Span.Start.Column != wantSpan.Start.Column {
		t.Fatalf("trap.Span = %d:%d, want %d:%d (full: %s)",
			trap.Span.Start.Line, trap.Span.Start.Column,
			wantSpan.Start.Line, wantSpan.Start.Column, trap.Error())
	}
	if !strings.Contains(trap.Error(), "<std:std/random.sheer>:") {
		t.Fatalf("expected trap string to contain <std:std/random.sheer>:, got %q", trap.Error())
	}

	// 2. Compliant host override returning 16 bytes passes cleanly.
	stdout.Reset()
	goodHost := NewHostRuntime(HostConfig{
		Stdout:  &stdout,
		AllowOS: false,
		OverrideHostOp: map[stdembed.HostOpID]func(ctx context.Context, args []Value) (Value, *TrapError){
			stdembed.HostOpRandomNextBytes: func(_ context.Context, _ []Value) (Value, *TrapError) {
				return NewBytesVal(make([]byte, 16)), nil
			},
		},
	})
	rtGood, err := New(prog, Options{Host: goodHost})
	if err != nil {
		t.Fatalf("interp.New failed: %v", err)
	}
	if _, goodTrap := rtGood.RunMain(context.Background(), "app.main"); goodTrap != nil {
		t.Fatalf("compliant Random.nextBytes override trapped unexpectedly: %s", goodTrap.Error())
	}
	if got := stdout.String(); got != "len=16\n" {
		t.Fatalf("stdout = %q, want %q", got, "len=16\n")
	}
}

func TestM2Interp_PureStdMathAndHttpServerDefaultFnRef(t *testing.T) {
	src := `module app.m2_assoc

import std.math.{clampInt32, absInt64}
import std.net.http.{HttpServer}

pub fn checkMath() -> Bool {
    let c = clampInt32(x: 42, lo: 0, hi: 10)
    let a = absInt64(-9223372036854775807)
    return c == 10 && a == 9223372036854775807
}

pub fn makeServerViaFnRef() -> HttpServer {
    let f = HttpServer.default
    return f()
}
`
	prog := sir.CheckSingleSource("app/m2_assoc.sheer", src, "service", false, sir.CheckOptions{})
	if cst.HasErrors(prog.Diagnostics) {
		t.Fatalf("SIR check failed: %+v", prog.Diagnostics)
	}
	rt, err := New(prog, Options{})
	if err != nil {
		t.Fatalf("interp.New failed: %v", err)
	}

	if v, trap := rt.EvalFunction(context.Background(), "app.m2_assoc", "checkMath", nil, nil); trap != nil || !EqualValues(v, TrueValue) {
		t.Fatalf("checkMath() = (%v, %v), want (true, nil)", v, trap)
	}

	// Direct invocation on embedded std.math module.
	if v, trap := rt.EvalFunction(context.Background(), "std.math", "clampInt32", []Value{Int32Val(-5), Int32Val(0), Int32Val(10)}, nil); trap != nil || !EqualValues(v, Int32Val(0)) {
		t.Fatalf("std.math.clampInt32(-5, 0, 10) = (%v, %v), want (0, nil)", v, trap)
	}

	// First-class fn ref to bodyless Host ABI associated function HttpServer.default.
	srvVal, trap := rt.EvalFunction(context.Background(), "app.m2_assoc", "makeServerViaFnRef", nil, nil)
	if trap != nil {
		t.Fatalf("makeServerViaFnRef trapped: %s", trap.Error())
	}
	sv, ok := srvVal.(*StructVal)
	if !ok || sv == nil || sv.Module != "std.net.http" || sv.Name != "HttpServer" {
		t.Fatalf("makeServerViaFnRef() = %#v, want std.net.http.HttpServer", srvVal)
	}
}
