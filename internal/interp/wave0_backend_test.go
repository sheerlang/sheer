package interp_test

import (
	"context"
	"strings"
	"testing"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/interp"
	"github.com/sheerlang/sheer/internal/sir"
)

func mustCheckFiles(t *testing.T, files []*sir.FileInput) *sir.Program {
	t.Helper()
	prog := sir.CheckFiles(nil, files, sir.CheckOptions{})
	if cst.HasErrors(prog.Diagnostics) {
		var msgs []string
		for _, d := range prog.Diagnostics {
			if d.Severity == cst.SeverityError {
				msgs = append(msgs, d.String())
			}
		}
		t.Fatalf("unexpected SIR diagnostics:\n%s", strings.Join(msgs, "\n"))
	}
	return prog
}

func TestWave0_P02_UnreachableExternalConstNotInitialized(t *testing.T) {
	files := []*sir.FileInput{
		{
			RelPath:    "packages/dep/unused.sheer",
			Package:    "dep",
			IsExternal: true,
			Layer:      sir.LayerDomain,
			Source: `module dep.unused

pub const BOOM: Int32 = 1 / 0
`,
		},
		{
			RelPath:    "packages/dep/test_boom.sheer",
			Package:    "dep",
			IsExternal: true,
			Layer:      sir.LayerDomain,
			Source: `module dep.test_boom

pub const TEST_BOOM: Int32 = 1 / 0
`,
		},
		{
			RelPath: "app/main.sheer",
			Package: "app",
			Layer:   sir.LayerService,
			Source: `module app.main

import std.os.io.{Stdio}

pub fn main() effects { Stdio } {
    Stdio.println("ok")
}
`,
		},
		{
			RelPath:    "app/extra_test.sheer",
			Package:    "app",
			Layer:      sir.LayerService,
			IsTestFile: true,
			Source: `module app.extra_test

import dep.test_boom.{TEST_BOOM}

@test
fn unreachableInProd() {
    let _ = TEST_BOOM
}
`,
		},
	}

	prog := mustCheckFiles(t, files)

	var stdout strings.Builder
	host := interp.NewHostRuntime(interp.HostConfig{Stdout: &stdout})
	rt, err := interp.New(prog, interp.Options{Host: host})
	if err != nil {
		t.Fatalf("interp.New trapped on unreachable/test-only const: %v", err)
	}
	if _, trap := rt.RunMain(context.Background(), ""); trap != nil {
		t.Fatalf("RunMain trapped: %v", trap)
	}
	if stdout.String() != "ok\n" {
		t.Fatalf("stdout = %q, want %q", stdout.String(), "ok\n")
	}

	// Also verify RunTests ignores unreachable dep.unused while initializing test-only consts.
	testOnlyFiles := []*sir.FileInput{
		{
			RelPath:    "packages/dep/unused.sheer",
			Package:    "dep",
			IsExternal: true,
			Layer:      sir.LayerDomain,
			Source: `module dep.unused

pub const BOOM: Int32 = 1 / 0
`,
		},
		{
			RelPath:    "packages/dep/helper.sheer",
			Package:    "dep",
			IsExternal: true,
			Layer:      sir.LayerDomain,
			Source: `module dep.helper

pub const ANSWER: Int32 = 42
`,
		},
		{
			RelPath:    "app/ok_test.sheer",
			Package:    "app",
			Layer:      sir.LayerDomain,
			IsTestFile: true,
			Source: `module app.ok_test

import dep.helper.{ANSWER}

const TEST_CONST: Int32 = ANSWER + 1

@test
fn checkTestConst() {
    assert TEST_CONST == 43
}
`,
		},
	}
	testProg := mustCheckFiles(t, testOnlyFiles)
	testRT, err := interp.New(testProg, interp.Options{})
	if err != nil {
		t.Fatalf("interp.New(testProg) failed: %v", err)
	}
	summary := testRT.RunTests(context.Background(), "")
	if summary.Passed != 1 || summary.Failed != 0 {
		t.Fatalf("RunTests summary: passed=%d failed=%d results=%+v", summary.Passed, summary.Failed, summary.Results)
	}
}

func TestWave0_P2_RunMainRejectsDepMainAndTestMain(t *testing.T) {
	files := []*sir.FileInput{
		{
			RelPath:    "packages/dep/cli.sheer",
			Package:    "dep",
			IsExternal: true,
			Layer:      sir.LayerService,
			Source: `module dep.cli

import std.os.io.{Stdio}

pub fn main() effects { Stdio } {
    Stdio.println("dep-main")
}
`,
		},
		{
			RelPath:    "app/unit_test.sheer",
			Package:    "app",
			Layer:      sir.LayerService,
			IsTestFile: true,
			Source: `module app.unit_test

import std.os.io.{Stdio}

pub fn main() effects { Stdio } {
    Stdio.println("test-main")
}
`,
		},
		{
			RelPath: "app/main.sheer",
			Package: "app",
			Layer:   sir.LayerService,
			Source: `module app.main

import std.os.io.{Stdio}

pub fn main() effects { Stdio } {
    Stdio.println("root-main")
}
`,
		},
	}

	prog := mustCheckFiles(t, files)

	var stdout strings.Builder
	host := interp.NewHostRuntime(interp.HostConfig{Stdout: &stdout})
	rt, err := interp.New(prog, interp.Options{Host: host})
	if err != nil {
		t.Fatalf("interp.New failed: %v", err)
	}

	// 1. Auto-discovery ignores external dep.cli and test file app.unit_test, running app.main.
	if _, trap := rt.RunMain(context.Background(), ""); trap != nil {
		t.Fatalf("RunMain auto-discovery failed: %v", trap)
	}
	if stdout.String() != "root-main\n" {
		t.Fatalf("stdout = %q, want %q", stdout.String(), "root-main\n")
	}

	// 2. Explicit targeting of external dependency module must fail with SHR-RUN-DEP-MAIN.
	_, depTrap := rt.RunMain(context.Background(), "dep.cli")
	if depTrap == nil || !strings.Contains(depTrap.Error(), "SHR-RUN-DEP-MAIN") {
		t.Fatalf("expected SHR-RUN-DEP-MAIN trap for dep.cli, got %v", depTrap)
	}

	// 3. Explicit targeting of test file module must be rejected.
	_, testTrap := rt.RunMain(context.Background(), "app.unit_test")
	if testTrap == nil || !strings.Contains(testTrap.Error(), "test file") {
		t.Fatalf("expected test-file rejection trap for app.unit_test, got %v", testTrap)
	}
}

func TestWave0_P01_AttackC_LocalFieldShadowsModuleConst(t *testing.T) {
	files := []*sir.FileInput{
		{
			RelPath: "req/limits.sheer",
			Package: "app",
			Layer:   sir.LayerDomain,
			Source: `module req.limits

pub const max: Int32 = 999
`,
		},
		{
			RelPath:    "packages/dep/limits.sheer",
			Package:    "dep",
			IsExternal: true,
			Layer:      sir.LayerDomain,
			Source: `module dep.limits

pub const max: Int32 = 777
`,
		},
		{
			RelPath: "app/main.sheer",
			Package: "app",
			Layer:   sir.LayerService,
			Source: `module app.main

import std.os.io.{Stdio}

pub struct Limits {
    pub max: Int32,
}

pub struct Req {
    pub limits: Limits,
}

pub fn evalAttackC(req: Req) -> String {
    let a = req.limits.max
    let b = dep.limits.max
    return "${a}:${req.limits.max}:${b}:${dep.limits.max}"
}

pub fn main() effects { Stdio } {
    let r = Req { limits: Limits { max: 42 } }
    Stdio.println(evalAttackC(r))
}
`,
		},
	}

	prog := mustCheckFiles(t, files)

	var stdout strings.Builder
	host := interp.NewHostRuntime(interp.HostConfig{Stdout: &stdout})
	rt, err := interp.New(prog, interp.Options{Host: host})
	if err != nil {
		t.Fatalf("interp.New failed: %v", err)
	}
	if _, trap := rt.RunMain(context.Background(), ""); trap != nil {
		t.Fatalf("RunMain trapped: %v", trap)
	}
	if stdout.String() != "42:42:777:777\n" {
		t.Fatalf("stdout = %q, want %q", stdout.String(), "42:42:777:777\n")
	}
}
