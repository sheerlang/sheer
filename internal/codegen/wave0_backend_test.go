package codegen_test

import (
	"context"
	"strings"
	"testing"

	"github.com/sheerlang/sheer/internal/codegen"
	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/interp"
	"github.com/sheerlang/sheer/internal/sir"
)

func mustCheckWave0Files(t *testing.T, files []*sir.FileInput) *sir.Program {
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

func TestWave0_P02_LinkedSetEqualsVerifiedSet_Differential(t *testing.T) {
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
    Stdio.println("linked-ok")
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
fn testOnly() {
    let _ = TEST_BOOM
}
`,
		},
	}

	prog := mustCheckWave0Files(t, files)

	// Verify codegen output excludes unreachable and test-only external modules in ModeMain.
	out, err := codegen.Generate(prog, codegen.Options{Mode: codegen.ModeMain})
	if err != nil {
		t.Fatalf("codegen.Generate(ModeMain) failed: %v", err)
	}
	for _, f := range out.Files {
		src := string(f.Content)
		if strings.Contains(src, "BOOM") || strings.Contains(src, "TEST_BOOM") {
			t.Fatalf("unreachable/test-only const leaked into generated file %s", f.Name)
		}
	}

	stdout, stderr, code := assertDiffMainProgram(t, prog, "", nil, nil)
	if code != 0 || stderr != "" || stdout != "linked-ok\n" {
		t.Fatalf("unexpected diff result: code=%d stdout=%q stderr=%q", code, stdout, stderr)
	}
}

func TestWave0_P2_RunDepMainRejected_Differential(t *testing.T) {
	files := []*sir.FileInput{
		{
			RelPath:    "packages/dep/cli.sheer",
			Package:    "dep",
			IsExternal: true,
			Layer:      sir.LayerService,
			Source: `module dep.cli

import std.os.io.{Stdio}

pub fn main() effects { Stdio } {
    Stdio.println("dep-cli")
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
    Stdio.println("app-main")
}
`,
		},
	}

	prog := mustCheckWave0Files(t, files)

	// 1. Auto-discovery skips external dep.cli and test file app.unit_test in BOTH interp and codegen.
	stdout, stderr, code := assertDiffMainProgram(t, prog, "", nil, nil)
	if code != 0 || stderr != "" || stdout != "app-main\n" {
		t.Fatalf("unexpected diff result: code=%d stdout=%q stderr=%q", code, stdout, stderr)
	}

	// 2. Explicit targeting of external dependency module fails with SHR-RUN-DEP-MAIN in BOTH backends.
	rt, err := interp.New(prog, interp.Options{})
	if err != nil {
		t.Fatalf("interp.New failed: %v", err)
	}
	if _, trap := rt.RunMain(context.Background(), "dep.cli"); trap == nil || !strings.Contains(trap.Error(), "SHR-RUN-DEP-MAIN") {
		t.Fatalf("interp.RunMain(dep.cli) = %v, want SHR-RUN-DEP-MAIN", trap)
	}
	if _, cgErr := codegen.Generate(prog, codegen.Options{Mode: codegen.ModeMain, MainModule: "dep.cli"}); cgErr == nil || !strings.Contains(cgErr.Error(), "SHR-RUN-DEP-MAIN") {
		t.Fatalf("codegen.Generate(MainModule=dep.cli) = %v, want SHR-RUN-DEP-MAIN", cgErr)
	}

	// 3. Explicit targeting of test file module fails in BOTH backends.
	if _, trap := rt.RunMain(context.Background(), "app.unit_test"); trap == nil {
		t.Fatalf("interp.RunMain(app.unit_test) succeeded, want error")
	}
	if _, cgErr := codegen.Generate(prog, codegen.Options{Mode: codegen.ModeMain, MainModule: "app.unit_test"}); cgErr == nil {
		t.Fatalf("codegen.Generate(MainModule=app.unit_test) succeeded, want error")
	}
}

func TestWave0_P01_AttackC_LocalShadowing_Differential(t *testing.T) {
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

pub fn inspect(req: Req) -> String {
    let localExpr = req.limits.max
    let depExpr = dep.limits.max
    return "expr=${localExpr} interp=${req.limits.max} dep=${depExpr} dep_interp=${dep.limits.max}"
}

pub fn main() effects { Stdio } {
    let r = Req { limits: Limits { max: 42 } }
    Stdio.println(inspect(r))
}
`,
		},
	}

	prog := mustCheckWave0Files(t, files)

	stdout, stderr, code := assertDiffMainProgram(t, prog, "", nil, nil)
	want := "expr=42 interp=42 dep=777 dep_interp=777\n"
	if code != 0 || stderr != "" || stdout != want {
		t.Fatalf("Attack C differential mismatch: code=%d stdout=%q (want %q) stderr=%q", code, stdout, want, stderr)
	}
}
