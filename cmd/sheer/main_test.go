package main

import (
	"bytes"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"

	"github.com/sheerlang/sheer/internal/sir"
)

func execCLI(args []string, stdin string) (code int, stdout string, stderr string) {
	var outBuf, errBuf bytes.Buffer
	code = run(args, strings.NewReader(stdin), &outBuf, &errBuf)
	return code, outBuf.String(), errBuf.String()
}

func TestVersionAndHelp(t *testing.T) {
	for _, args := range [][]string{
		{"version"},
		{"--version"},
		{"-version"},
	} {
		code, out, errOut := execCLI(args, "")
		if code != 0 {
			t.Errorf("%v: expected exit 0, got %d (stderr=%q)", args, code, errOut)
		}
		if out != "sheer 0.0.1\n" {
			t.Errorf("%v: expected stdout %q, got %q", args, "sheer 0.0.1\n", out)
		}
		if errOut != "" {
			t.Errorf("%v: expected empty stderr, got %q", args, errOut)
		}
	}

	for _, args := range [][]string{
		{"help"},
		{"--help"},
	} {
		code, out, errOut := execCLI(args, "")
		if code != 0 {
			t.Errorf("%v: expected exit 0, got %d (stderr=%q)", args, code, errOut)
		}
		if !strings.Contains(out, "Usage: sheer") || !strings.Contains(out, "check") || !strings.Contains(out, "build") || !strings.Contains(out, "run") || !strings.Contains(out, "test") {
			t.Errorf("%v: expected usage output mentioning check, build, run, and test, got %q", args, out)
		}
		if errOut != "" {
			t.Errorf("%v: expected empty stderr, got %q", args, errOut)
		}
	}
}

func TestInvalidSubcommandsAndFlags(t *testing.T) {
	cases := []struct {
		name string
		args []string
	}{
		{"no args", nil},
		{"unknown subcommand", []string{"bogus"}},
		{"fmt -w and --check", []string{"fmt", "-w", "--check", "a.sheer"}},
		{"fmt -w with stdin dash", []string{"fmt", "-w", "-"}},
		{"fmt -w with no paths", []string{"fmt", "-w"}},
		{"fmt unknown flag", []string{"fmt", "--unknown-flag"}},
		{"lint unknown flag", []string{"lint", "--unknown-flag"}},
		{"check unknown flag", []string{"check", "--unknown-flag"}},
		{"check too many args", []string{"check", "a", "b"}},
		{"build unknown flag", []string{"build", "--unknown-flag"}},
		{"build too many args", []string{"build", "a", "b"}},
		{"run unknown flag", []string{"run", "--unknown-flag"}},
		{"run too many args", []string{"run", "a", "b"}},
		{"test unknown flag", []string{"test", "--unknown-flag"}},
		{"test too many args", []string{"test", "a", "b"}},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			code, _, errOut := execCLI(tc.args, "")
			if code != 2 {
				t.Fatalf("args %v: expected exit 2, got %d (stderr=%q)", tc.args, code, errOut)
			}
			if strings.TrimSpace(errOut) == "" {
				t.Fatalf("args %v: expected error message on stderr", tc.args)
			}
		})
	}
}

func TestLintExamplesClean(t *testing.T) {
	examplesDir := filepath.Join("..", "..", "examples")
	code, out, errOut := execCLI([]string{"lint", examplesDir}, "")
	if code != 0 {
		t.Fatalf("expected lint on examples to exit 0, got %d:\nstderr:\n%s", code, errOut)
	}
	if out != "" || errOut != "" {
		t.Fatalf("expected silent lint on clean examples, got stdout=%q stderr=%q", out, errOut)
	}
}

func TestLintErrors(t *testing.T) {
	dir := t.TempDir()

	t.Run("syntax error from prose comment", func(t *testing.T) {
		p := filepath.Join(dir, "comment.sheer")
		src := "module sample.bad\n// prose comment\npub fn f() {}\n"
		if err := os.WriteFile(p, []byte(src), 0o644); err != nil {
			t.Fatalf("write temp file: %v", err)
		}
		code, _, errOut := execCLI([]string{"lint", p}, "")
		if code != 1 {
			t.Fatalf("expected exit 1, got %d (stderr=%q)", code, errOut)
		}
		if !strings.Contains(errOut, "[SHR-") {
			t.Fatalf("expected SHR- diagnostic code in stderr, got %q", errOut)
		}
	})

	t.Run("lint error from empty with expression", func(t *testing.T) {
		p := filepath.Join(dir, "empty_with.sheer")
		src := "module sample.bad\npub fn f() -> Int32 {\n    return with {} {\n        1\n    }\n}\n"
		if err := os.WriteFile(p, []byte(src), 0o644); err != nil {
			t.Fatalf("write temp file: %v", err)
		}
		code, _, errOut := execCLI([]string{"lint", p}, "")
		if code != 1 {
			t.Fatalf("expected exit 1, got %d (stderr=%q)", code, errOut)
		}
		if !strings.Contains(errOut, "[SHR-") {
			t.Fatalf("expected SHR- diagnostic code in stderr, got %q", errOut)
		}
	})

	t.Run("lint from stdin", func(t *testing.T) {
		src := "module sample.ok\npub fn add(a: Int32, b: Int32) -> Int32 {\n    return a + b\n}\n"
		code, out, errOut := execCLI([]string{"lint", "-"}, src)
		if code != 0 || out != "" || errOut != "" {
			t.Fatalf("expected clean stdin lint, got code=%d stdout=%q stderr=%q", code, out, errOut)
		}
	})
}

func TestFmtStdinFileAndDirectory(t *testing.T) {
	messy := "module   sample.demo\n\npub   fn   add( a : Int32 , b : Int32 ) -> Int32 {\nreturn   a+b\n}\n"
	expected := "module sample.demo\n\npub fn add(a: Int32, b: Int32) -> Int32 {\n    return a + b\n}\n"

	t.Run("stdin default (no paths)", func(t *testing.T) {
		code, out, errOut := execCLI([]string{"fmt"}, messy)
		if code != 0 {
			t.Fatalf("expected exit 0, got %d (stderr=%q)", code, errOut)
		}
		if out != expected {
			t.Fatalf("unexpected formatted output:\ngot:\n%q\nwant:\n%q", out, expected)
		}
	})

	t.Run("stdin explicit dash", func(t *testing.T) {
		code, out, errOut := execCLI([]string{"fmt", "-"}, messy)
		if code != 0 {
			t.Fatalf("expected exit 0, got %d (stderr=%q)", code, errOut)
		}
		if out != expected {
			t.Fatalf("unexpected formatted output:\ngot:\n%q\nwant:\n%q", out, expected)
		}
	})

	t.Run("stdin --check", func(t *testing.T) {
		code, out, errOut := execCLI([]string{"fmt", "--check"}, messy)
		if code != 1 {
			t.Fatalf("expected exit 1 for unformatted stdin, got %d (stderr=%q)", code, errOut)
		}
		if strings.TrimSpace(out) != "<stdin>" {
			t.Fatalf("expected <stdin> on stdout, got %q", out)
		}

		code, out, errOut = execCLI([]string{"fmt", "--check"}, expected)
		if code != 0 || out != "" || errOut != "" {
			t.Fatalf("expected exit 0 for formatted stdin, got code=%d out=%q err=%q", code, out, errOut)
		}
	})

	t.Run("single file and directory with -w and --check", func(t *testing.T) {
		dir := t.TempDir()
		p1 := filepath.Join(dir, "a.sheer")
		p2 := filepath.Join(dir, "sub", "b.sheer")
		if err := os.MkdirAll(filepath.Dir(p2), 0o755); err != nil {
			t.Fatalf("mkdir: %v", err)
		}
		if err := os.WriteFile(p1, []byte(messy), 0o644); err != nil {
			t.Fatalf("write p1: %v", err)
		}
		if err := os.WriteFile(p2, []byte(messy), 0o644); err != nil {
			t.Fatalf("write p2: %v", err)
		}

		// Single file stdout mode
		code, out, errOut := execCLI([]string{"fmt", p1}, "")
		if code != 0 || out != expected || errOut != "" {
			t.Fatalf("single file fmt failed: code=%d out=%q err=%q", code, out, errOut)
		}

		// Directory --check before -w -> exit 1 and lists both files in sorted order
		code, out, errOut = execCLI([]string{"fmt", "--check", dir}, "")
		if code != 1 {
			t.Fatalf("expected exit 1 for unformatted dir, got %d (stderr=%q)", code, errOut)
		}
		lines := strings.Split(strings.TrimSpace(out), "\n")
		if len(lines) != 2 || lines[0] != p1 || lines[1] != p2 {
			t.Fatalf("expected [%q, %q], got %v", p1, p2, lines)
		}

		// Directory -w formats both files
		code, out, errOut = execCLI([]string{"fmt", "-w", dir}, "")
		if code != 0 || out != "" || errOut != "" {
			t.Fatalf("fmt -w failed: code=%d out=%q err=%q", code, out, errOut)
		}

		// Directory --check after -w -> exit 0
		code, out, errOut = execCLI([]string{"fmt", "--check", dir}, "")
		if code != 0 || out != "" || errOut != "" {
			t.Fatalf("fmt --check after -w failed: code=%d out=%q err=%q", code, out, errOut)
		}
	})

	t.Run("fmt syntax error exits 1 with diagnostics", func(t *testing.T) {
		dir := t.TempDir()
		p := filepath.Join(dir, "syntax.sheer")
		if err := os.WriteFile(p, []byte("module sample.bad\npub fn broken( {\n"), 0o644); err != nil {
			t.Fatalf("write file: %v", err)
		}
		code, out, errOut := execCLI([]string{"fmt", p}, "")
		if code != 1 {
			t.Fatalf("expected exit 1, got %d", code)
		}
		if out != "" {
			t.Fatalf("expected empty stdout on syntax error, got %q", out)
		}
		if !strings.Contains(errOut, "[SHR-") {
			t.Fatalf("expected SHR- diagnostic in stderr, got %q", errOut)
		}
	})
}

func TestFmtWriteAndCheckOnCopiesOfAllExamples(t *testing.T) {
	srcExamples := filepath.Join("..", "..", "examples")
	dstDir := t.TempDir()

	copied := 0
	err := filepath.WalkDir(srcExamples, func(path string, d fs.DirEntry, walkErr error) error {
		if walkErr != nil {
			return walkErr
		}
		if d.IsDir() || !strings.HasSuffix(d.Name(), ".sheer") {
			return nil
		}
		rel, err := filepath.Rel(srcExamples, path)
		if err != nil {
			return err
		}
		data, err := os.ReadFile(path)
		if err != nil {
			return err
		}
		dst := filepath.Join(dstDir, rel)
		if err := os.MkdirAll(filepath.Dir(dst), 0o755); err != nil {
			return err
		}
		if err := os.WriteFile(dst, data, 0o644); err != nil {
			return err
		}
		copied++
		return nil
	})
	if err != nil {
		t.Fatalf("copy examples: %v", err)
	}
	if copied == 0 {
		t.Fatal("expected to copy at least one .sheer example")
	}

	code, out, errOut := execCLI([]string{"fmt", "-w", dstDir}, "")
	if code != 0 || out != "" || errOut != "" {
		t.Fatalf("fmt -w on example copies failed: code=%d out=%q err=%q", code, out, errOut)
	}

	code, out, errOut = execCLI([]string{"fmt", "--check", dstDir}, "")
	if code != 0 || out != "" || errOut != "" {
		t.Fatalf("fmt --check after -w on example copies failed: code=%d out=%q err=%q", code, out, errOut)
	}

	code, out, errOut = execCLI([]string{"lint", dstDir}, "")
	if code != 0 || out != "" || errOut != "" {
		t.Fatalf("lint after fmt -w on example copies failed: code=%d out=%q err=%q", code, out, errOut)
	}
}

func TestCheckRepoAndSingleFiles(t *testing.T) {
	t.Run("repo root directory passes silently", func(t *testing.T) {
		root := filepath.Join("..", "..")
		code, out, errOut := execCLI([]string{"check", root}, "")
		if code != 0 {
			t.Fatalf("expected sheer check %s to exit 0, got %d:\nstderr:\n%s", root, code, errOut)
		}
		if out != "" || errOut != "" {
			t.Fatalf("expected silent check on repo root, got stdout=%q stderr=%q", out, errOut)
		}
	})

	t.Run("single service file with external package passes", func(t *testing.T) {
		sample := filepath.Join("..", "..", "examples", "service", "15_http_order_service.sheer")
		code, out, errOut := execCLI([]string{"check", sample}, "")
		if code != 0 {
			t.Fatalf("expected sheer check %s to exit 0, got %d:\nstderr:\n%s", sample, code, errOut)
		}
		if out != "" || errOut != "" {
			t.Fatalf("expected silent check on single service file, got stdout=%q stderr=%q", out, errOut)
		}
	})

	t.Run("single domain file passes", func(t *testing.T) {
		sample := filepath.Join("..", "..", "examples", "domain", "01_types_and_methods.sheer")
		code, out, errOut := execCLI([]string{"check", sample}, "")
		if code != 0 {
			t.Fatalf("expected sheer check %s to exit 0, got %d:\nstderr:\n%s", sample, code, errOut)
		}
		if out != "" || errOut != "" {
			t.Fatalf("expected silent check on single domain file, got stdout=%q stderr=%q", out, errOut)
		}
	})

	t.Run("check help exits 0", func(t *testing.T) {
		code, _, _ := execCLI([]string{"check", "--help"}, "")
		if code != 0 {
			t.Fatalf("expected check --help to exit 0, got %d", code)
		}
	})
}

func TestCheckSemanticErrors(t *testing.T) {
	t.Run("domain layer importing std.time.clock fails for dir and single file", func(t *testing.T) {
		dir := t.TempDir()
		manifest := `[package]
name = "bad-layer"
version = "0.0.1"
edition = "2026"

[layers.domain]
paths = ["src/domain/**"]
allow_std = ["std.text.*", "std.collections.*", "std.encoding.*"]
allow_effects = []

[layers.workflow]
paths = ["src/workflow/**"]
depends_on = ["domain"]
allow_std = ["std.text.*", "std.collections.*", "std.encoding.*", "std.time.clock.*", "std.random.*"]
allow_effects = ["suspends", "stateful", "self.*", "std.time.clock.*", "std.random.*"]
allow_actors = true

[layers.service]
paths = ["src/service/**"]
depends_on = ["domain", "workflow"]
allow_std = ["*"]
allow_deps = ["*"]
allow_effects = ["*"]
allow_actors = true
allow_main = true
public_boundary = true
`
		if err := os.WriteFile(filepath.Join(dir, "sheer.toml"), []byte(manifest), 0o644); err != nil {
			t.Fatalf("write sheer.toml: %v", err)
		}
		domainFile := filepath.Join(dir, "src", "domain", "bad_clock.sheer")
		if err := os.MkdirAll(filepath.Dir(domainFile), 0o755); err != nil {
			t.Fatalf("mkdir: %v", err)
		}
		src := `module bad.domain.clock

import std.time.clock.{Clock}

pub fn now() -> Int64
    effects { Clock }
{
    return Clock.nowMillis()
}
`
		if err := os.WriteFile(domainFile, []byte(src), 0o644); err != nil {
			t.Fatalf("write domainFile: %v", err)
		}

		code, _, errOut := execCLI([]string{"check", dir}, "")
		if code != 1 {
			t.Fatalf("expected exit 1 for dir check, got %d (stderr=%q)", code, errOut)
		}
		if !strings.Contains(errOut, "[SHR-LAYER-") {
			t.Fatalf("expected SHR-LAYER- diagnostic in stderr, got %q", errOut)
		}

		code, _, errOut = execCLI([]string{"check", domainFile}, "")
		if code != 1 {
			t.Fatalf("expected exit 1 for single file check, got %d (stderr=%q)", code, errOut)
		}
		if !strings.Contains(errOut, "[SHR-LAYER-") {
			t.Fatalf("expected SHR-LAYER- diagnostic in single file stderr, got %q", errOut)
		}
	})

	t.Run("mut aliasing error fails", func(t *testing.T) {
		dir := t.TempDir()
		p := filepath.Join(dir, "alias.sheer")
		src := `module bad.alias

pub fn bump(a: mut Int32, b: mut Int32) {
    a = a + 1
    b = b + 1
}

pub fn caller() {
    let mut x: Int32 = 1
    bump(a: mut x, b: mut x)
}
`
		if err := os.WriteFile(p, []byte(src), 0o644); err != nil {
			t.Fatalf("write alias.sheer: %v", err)
		}
		code, _, errOut := execCLI([]string{"check", p}, "")
		if code != 1 {
			t.Fatalf("expected exit 1 for mut aliasing, got %d (stderr=%q)", code, errOut)
		}
		if !strings.Contains(errOut, "[SHR-") {
			t.Fatalf("expected SHR- diagnostic in stderr, got %q", errOut)
		}
	})

	t.Run("unhandled custom effect in main fails", func(t *testing.T) {
		dir := t.TempDir()
		p := filepath.Join(dir, "unhandled.sheer")
		src := `module bad.main_effect

pub effect CustomDb {
    fn ping() -> Int32
}

pub fn main() -> Int32
    effects { CustomDb }
{
    return CustomDb.ping()
}
`
		if err := os.WriteFile(p, []byte(src), 0o644); err != nil {
			t.Fatalf("write unhandled.sheer: %v", err)
		}
		code, _, errOut := execCLI([]string{"check", p}, "")
		if code != 1 {
			t.Fatalf("expected exit 1 for unhandled effect in main, got %d (stderr=%q)", code, errOut)
		}
		if !strings.Contains(errOut, "[SHR-") {
			t.Fatalf("expected SHR- diagnostic in stderr, got %q", errOut)
		}
	})

	t.Run("non-existent path fails with message", func(t *testing.T) {
		missing := filepath.Join(t.TempDir(), "does_not_exist.sheer")
		code, _, errOut := execCLI([]string{"check", missing}, "")
		if code == 0 {
			t.Fatalf("expected non-zero exit for non-existent path, got 0")
		}
		if strings.TrimSpace(errOut) == "" {
			t.Fatalf("expected error message on stderr for non-existent path")
		}
	})
}

func TestTestSubcommand(t *testing.T) {
	t.Run("repo root runs all @test functions and passes", func(t *testing.T) {
		root := filepath.Join("..", "..")
		code, out, errOut := execCLI([]string{"test", root}, "")
		if code != 0 {
			t.Fatalf("expected sheer test %s to exit 0, got %d:\nstdout:\n%s\nstderr:\n%s", root, code, out, errOut)
		}
		if errOut != "" {
			t.Fatalf("expected empty stderr, got %q", errOut)
		}
		if !strings.Contains(out, "PASS examples.workflow.unit_tests_mocking_test.testFixedClockCheckout") {
			t.Fatalf("expected PASS for testFixedClockCheckout, got:\n%s", out)
		}
		if !strings.Contains(out, "PASS examples.workflow.unit_tests_mocking_test.testStatefulFakeClockCheckout") {
			t.Fatalf("expected PASS for testStatefulFakeClockCheckout, got:\n%s", out)
		}
		if !strings.Contains(out, "0 failed") {
			t.Fatalf("expected 0 failed summary, got:\n%s", out)
		}
	})

	t.Run("filter runs only matching test", func(t *testing.T) {
		root := filepath.Join("..", "..")
		code, out, errOut := execCLI([]string{"test", "--filter", "Stateful", root}, "")
		if code != 0 {
			t.Fatalf("expected exit 0, got %d (stdout=%q stderr=%q)", code, out, errOut)
		}
		if !strings.Contains(out, "PASS examples.workflow.unit_tests_mocking_test.testStatefulFakeClockCheckout") {
			t.Fatalf("expected PASS for testStatefulFakeClockCheckout, got:\n%s", out)
		}
		if strings.Contains(out, "testFixedClockCheckout") {
			t.Fatalf("expected testFixedClockCheckout to be filtered out, got:\n%s", out)
		}
		if !strings.Contains(out, "sheer test: 1 passed, 0 failed") {
			t.Fatalf("expected 1 passed, 0 failed summary, got:\n%s", out)
		}
	})

	t.Run("filter matching zero tests exits 0", func(t *testing.T) {
		root := filepath.Join("..", "..")
		code, out, errOut := execCLI([]string{"test", "--filter", "DoesNotMatchAnything", root}, "")
		if code != 0 {
			t.Fatalf("expected exit 0, got %d (stdout=%q stderr=%q)", code, out, errOut)
		}
		if strings.TrimSpace(out) != "sheer test: 0 tests found" {
			t.Fatalf("expected 'sheer test: 0 tests found', got %q", out)
		}
	})

	t.Run("failing assert test exits 1 with SHR-TRAP-CONTRACT", func(t *testing.T) {
		dir := t.TempDir()
		p := filepath.Join(dir, "failing_test.sheer")
		src := `module sample.failing_test

@test
fn testBrokenContract() {
    assert 1 == 2
}
`
		if err := os.WriteFile(p, []byte(src), 0o644); err != nil {
			t.Fatalf("write failing_test.sheer: %v", err)
		}
		code, out, errOut := execCLI([]string{"test", p}, "")
		if code != 1 {
			t.Fatalf("expected exit 1 for failing @test, got %d (stdout=%q stderr=%q)", code, out, errOut)
		}
		if !strings.Contains(out, "FAIL sample.failing_test.testBrokenContract") {
			t.Fatalf("expected FAIL line in stdout, got:\n%s", out)
		}
		if !strings.Contains(out, "SHR-TRAP-CONTRACT") {
			t.Fatalf("expected SHR-TRAP-CONTRACT in stdout, got:\n%s", out)
		}
		if !strings.Contains(out, "sheer test: 0 passed, 1 failed") {
			t.Fatalf("expected summary '0 passed, 1 failed', got:\n%s", out)
		}
	})

	t.Run("non-existent path exits 1", func(t *testing.T) {
		missing := filepath.Join(t.TempDir(), "missing_test.sheer")
		code, _, errOut := execCLI([]string{"test", missing}, "")
		if code != 1 {
			t.Fatalf("expected exit 1, got %d (stderr=%q)", code, errOut)
		}
		if strings.TrimSpace(errOut) == "" {
			t.Fatalf("expected error message on stderr")
		}
	})

	t.Run("test help exits 0", func(t *testing.T) {
		code, _, _ := execCLI([]string{"test", "--help"}, "")
		if code != 0 {
			t.Fatalf("expected test --help to exit 0, got %d", code)
		}
	})
}

func TestRunSubcommand(t *testing.T) {
	t.Run("single hello_cli file executes main and prints greeting", func(t *testing.T) {
		sample := filepath.Join("..", "..", "examples", "service", "14_hello_cli.sheer")
		code, out, errOut := execCLI([]string{"run", sample}, "")
		if code != 0 {
			t.Fatalf("expected sheer run %s to exit 0, got %d (stdout=%q stderr=%q)", sample, code, out, errOut)
		}
		if !strings.Contains(out, "Hello, ") {
			t.Fatalf("expected greeting containing 'Hello, ', got %q", out)
		}
		if errOut != "" {
			t.Fatalf("expected empty stderr, got %q", errOut)
		}
	})

	t.Run("repo root with --module executes hello_cli main", func(t *testing.T) {
		root := filepath.Join("..", "..")
		code, out, errOut := execCLI([]string{"run", "--module", "examples.service.hello_cli", root}, "")
		if code != 0 {
			t.Fatalf("expected exit 0, got %d (stdout=%q stderr=%q)", code, out, errOut)
		}
		if !strings.Contains(out, "Hello, ") {
			t.Fatalf("expected greeting containing 'Hello, ', got %q", out)
		}
		if errOut != "" {
			t.Fatalf("expected empty stderr, got %q", errOut)
		}
	})

	t.Run("trapping main exits 1 with trap diagnostic on stderr", func(t *testing.T) {
		dir := t.TempDir()
		p := filepath.Join(dir, "divzero.sheer")
		src := `module sample.divzero

pub fn main() -> Int32 {
    let denom: Int32 = 0
    return 1 / denom
}
`
		if err := os.WriteFile(p, []byte(src), 0o644); err != nil {
			t.Fatalf("write divzero.sheer: %v", err)
		}
		code, _, errOut := execCLI([]string{"run", p}, "")
		if code != 1 {
			t.Fatalf("expected exit 1 on div-by-zero trap, got %d (stderr=%q)", code, errOut)
		}
		if !strings.Contains(errOut, "SHR-TRAP-DIVZERO") {
			t.Fatalf("expected SHR-TRAP-DIVZERO on stderr, got %q", errOut)
		}
	})

	t.Run("main returning Err exits 1 with payload on stderr", func(t *testing.T) {
		dir := t.TempDir()
		p := filepath.Join(dir, "err_main.sheer")
		src := `module sample.err_main

pub fn main() -> Result<Unit, String> {
    return Err("bad")
}
`
		if err := os.WriteFile(p, []byte(src), 0o644); err != nil {
			t.Fatalf("write err_main.sheer: %v", err)
		}
		code, _, errOut := execCLI([]string{"run", p}, "")
		if code != 1 {
			t.Fatalf("expected exit 1 when main returns Err, got %d (stderr=%q)", code, errOut)
		}
		if !strings.Contains(errOut, "bad") {
			t.Fatalf("expected error payload 'bad' on stderr, got %q", errOut)
		}
	})

	t.Run("main returning Ok exits 0", func(t *testing.T) {
		dir := t.TempDir()
		p := filepath.Join(dir, "ok_main.sheer")
		src := `module sample.ok_main

pub fn main() -> Result<Unit, String> {
    return Ok(())
}
`
		if err := os.WriteFile(p, []byte(src), 0o644); err != nil {
			t.Fatalf("write ok_main.sheer: %v", err)
		}
		code, _, errOut := execCLI([]string{"run", p}, "")
		if code != 0 {
			t.Fatalf("expected exit 0 when main returns Ok, got %d (stderr=%q)", code, errOut)
		}
		if errOut != "" {
			t.Fatalf("expected empty stderr, got %q", errOut)
		}
	})

	t.Run("non-existent path exits 1", func(t *testing.T) {
		missing := filepath.Join(t.TempDir(), "missing_main.sheer")
		code, _, errOut := execCLI([]string{"run", missing}, "")
		if code != 1 {
			t.Fatalf("expected exit 1, got %d (stderr=%q)", code, errOut)
		}
		if strings.TrimSpace(errOut) == "" {
			t.Fatalf("expected error message on stderr")
		}
	})

	t.Run("run help exits 0", func(t *testing.T) {
		code, _, _ := execCLI([]string{"run", "--help"}, "")
		if code != 0 {
			t.Fatalf("expected run --help to exit 0, got %d", code)
		}
	})
}

func TestCLIBuildFlagsAndHelpers(t *testing.T) {
	t.Run("build help exits 0 and documents flags", func(t *testing.T) {
		for _, flagArg := range []string{"-h", "--help"} {
			code, _, errOut := execCLI([]string{"build", flagArg}, "")
			if code != 0 {
				t.Fatalf("build %s: expected exit 0, got %d (stderr=%q)", flagArg, code, errOut)
			}
			if !strings.Contains(errOut, "Usage: sheer build") ||
				!strings.Contains(errOut, "-o") ||
				!strings.Contains(errOut, "--emit-go") ||
				!strings.Contains(errOut, "--module") {
				t.Fatalf("build %s: unexpected usage output %q", flagArg, errOut)
			}
		}
	})

	t.Run("build invalid flags and extra args exit 2", func(t *testing.T) {
		for _, args := range [][]string{
			{"build", "--bogus"},
			{"build", "one", "two"},
		} {
			code, _, errOut := execCLI(args, "")
			if code != 2 {
				t.Fatalf("%v: expected exit 2, got %d (stderr=%q)", args, code, errOut)
			}
			if strings.TrimSpace(errOut) == "" {
				t.Fatalf("%v: expected diagnostic on stderr", args)
			}
		}
	})

	t.Run("build non-existent path exits 1", func(t *testing.T) {
		missing := filepath.Join(t.TempDir(), "missing.sheer")
		code, _, errOut := execCLI([]string{"build", missing}, "")
		if code != 1 {
			t.Fatalf("expected exit 1, got %d (stderr=%q)", code, errOut)
		}
		if strings.TrimSpace(errOut) == "" {
			t.Fatalf("expected error message on stderr")
		}
	})

	t.Run("build SIR error exits 1 with SHR diagnostic", func(t *testing.T) {
		dir := t.TempDir()
		p := filepath.Join(dir, "bad.sheer")
		src := `module sample.bad_build

pub fn main() -> Int32 {
    return "not_an_int"
}
`
		if err := os.WriteFile(p, []byte(src), 0o644); err != nil {
			t.Fatalf("write bad.sheer: %v", err)
		}
		code, _, errOut := execCLI([]string{"build", p}, "")
		if code != 1 {
			t.Fatalf("expected exit 1, got %d (stderr=%q)", code, errOut)
		}
		if !strings.Contains(errOut, "[SHR-") {
			t.Fatalf("expected SHR- diagnostic on stderr, got %q", errOut)
		}
	})

	t.Run("defaultBuildOutputPath rules", func(t *testing.T) {
		progWithManifest := &sir.Program{
			Manifest: &sir.Manifest{PackageName: "demo-svc"},
		}
		cases := []struct {
			name   string
			target string
			isDir  bool
			prog   *sir.Program
			goos   string
			want   string
		}{
			{"dir with manifest unix", ".", true, progWithManifest, "linux", "./demo-svc"},
			{"dir with manifest windows", ".", true, progWithManifest, "windows", "./demo-svc.exe"},
			{"dir without manifest unix", ".", true, &sir.Program{}, "linux", "./sheer_app"},
			{"dir without manifest windows", ".", true, nil, "windows", "./sheer_app.exe"},
			{"single sheer file unix", filepath.Join("examples", "service", "14_hello_cli.sheer"), false, nil, "linux", "./14_hello_cli"},
			{"single sheer file windows", filepath.Join("examples", "service", "14_hello_cli.sheer"), false, nil, "windows", "./14_hello_cli.exe"},
			{"non-sheer file fallback", "README.md", false, nil, "linux", "./sheer_app"},
		}
		for _, tc := range cases {
			got := defaultBuildOutputPath(tc.target, tc.isDir, tc.prog, tc.goos)
			if got != tc.want {
				t.Errorf("%s: got %q, want %q", tc.name, got, tc.want)
			}
		}
	})

	t.Run("externalPackageName matches sir.CheckDir", func(t *testing.T) {
		cases := []struct {
			rel  string
			want string
		}{
			{"packages/ext/postgres.sheer", "ext.postgres"},
			{"packages/other/foo.sheer", "other.foo"},
			{"packages/single.sheer", "single"},
			{"packages/", "ext"},
		}
		for _, tc := range cases {
			if got := externalPackageName(tc.rel); got != tc.want {
				t.Errorf("externalPackageName(%q) = %q, want %q", tc.rel, got, tc.want)
			}
		}
	})
}

func TestBuildSubcommand(t *testing.T) {
	helloSample, err := filepath.Abs(filepath.Join("..", "..", "examples", "service", "14_hello_cli.sheer"))
	if err != nil {
		t.Fatalf("resolve sample path: %v", err)
	}
	repoRoot, err := filepath.Abs(filepath.Join("..", ".."))
	if err != nil {
		t.Fatalf("resolve repo root: %v", err)
	}

	binName := "hello_bin"
	if runtime.GOOS == "windows" {
		binName += ".exe"
	}

	t.Run("emit-go without -o writes Go project without leaving binary in CWD", func(t *testing.T) {
		workDir := t.TempDir()
		emitDir := filepath.Join(t.TempDir(), "go_out")
		t.Chdir(workDir)

		code, out, errOut := execCLI([]string{"build", "--emit-go", emitDir, helloSample}, "")
		if code != 0 {
			t.Fatalf("expected exit 0, got %d (stdout=%q stderr=%q)", code, out, errOut)
		}
		if _, err := os.Stat(filepath.Join(emitDir, "go.mod")); err != nil {
			t.Fatalf("expected go.mod in emit dir: %v", err)
		}
		entries, err := os.ReadDir(workDir)
		if err != nil {
			t.Fatalf("read workDir: %v", err)
		}
		if len(entries) != 0 {
			t.Fatalf("expected no unrequested binary in CWD when only --emit-go is set, found %d entries", len(entries))
		}
	})

	t.Run("build single file with -o produces working binary", func(t *testing.T) {
		outBin := filepath.Join(t.TempDir(), binName)
		code, out, errOut := execCLI([]string{"build", "-o", outBin, helloSample}, "")
		if code != 0 {
			t.Fatalf("expected exit 0, got %d (stdout=%q stderr=%q)", code, out, errOut)
		}
		cmd := exec.Command(outBin)
		runOut, runErr := cmd.CombinedOutput()
		if runErr != nil {
			t.Fatalf("run built binary failed: %v\noutput:\n%s", runErr, string(runOut))
		}
		if !strings.Contains(string(runOut), "Hello, ") {
			t.Fatalf("expected greeting from built binary, got %q", string(runOut))
		}
	})

	t.Run("build repo root with --module --emit-go and -o", func(t *testing.T) {
		emitDir := filepath.Join(t.TempDir(), "emit")
		outBin := filepath.Join(t.TempDir(), binName)
		code, out, errOut := execCLI([]string{
			"build",
			"--module", "examples.service.hello_cli",
			"--emit-go", emitDir,
			"-o", outBin,
			repoRoot,
		}, "")
		if code != 0 {
			t.Fatalf("expected exit 0, got %d (stdout=%q stderr=%q)", code, out, errOut)
		}
		if _, err := os.Stat(filepath.Join(emitDir, "go.mod")); err != nil {
			t.Fatalf("expected go.mod in emitDir: %v", err)
		}
		cmd := exec.Command(outBin)
		runOut, runErr := cmd.CombinedOutput()
		if runErr != nil {
			t.Fatalf("run built binary failed: %v\noutput:\n%s", runErr, string(runOut))
		}
		if !strings.Contains(string(runOut), "Hello, ") {
			t.Fatalf("expected greeting from built binary, got %q", string(runOut))
		}
	})
}

func TestUnlayeredManifestAndLayerTypoCLI(t *testing.T) {
	t.Run("unlayered sheer.toml passes check, test, and run", func(t *testing.T) {
		dir := t.TempDir()
		manifest := `[package]
name = "unlayered-demo"
version = "0.0.1"
edition = "2026"
`
		if err := os.WriteFile(filepath.Join(dir, "sheer.toml"), []byte(manifest), 0o644); err != nil {
			t.Fatalf("write sheer.toml: %v", err)
		}
		srcDir := filepath.Join(dir, "src")
		if err := os.MkdirAll(srcDir, 0o755); err != nil {
			t.Fatalf("mkdir src: %v", err)
		}
		mainSrc := `module unlayered_demo.main

import std.os.io.{Stdio}

pub fn add(a: Int32, b: Int32) -> Int32 {
    return a + b
}

pub fn main() effects { Stdio } {
    let sum = add(a: 20, b: 22)
    Stdio.println("sum=${sum}")
}
`
		if err := os.WriteFile(filepath.Join(srcDir, "main.sheer"), []byte(mainSrc), 0o644); err != nil {
			t.Fatalf("write main.sheer: %v", err)
		}
		testSrc := `module unlayered_demo.main_test

import unlayered_demo.main.{add}

@test
fn testAdd() {
    assert add(a: 2, b: 3) == 5
}
`
		if err := os.WriteFile(filepath.Join(srcDir, "main_test.sheer"), []byte(testSrc), 0o644); err != nil {
			t.Fatalf("write main_test.sheer: %v", err)
		}

		code, out, errOut := execCLI([]string{"check", dir}, "")
		if code != 0 || out != "" || errOut != "" {
			t.Fatalf("sheer check on unlayered package failed: code=%d stdout=%q stderr=%q", code, out, errOut)
		}

		code, out, errOut = execCLI([]string{"test", dir}, "")
		if code != 0 || errOut != "" {
			t.Fatalf("sheer test on unlayered package failed: code=%d stdout=%q stderr=%q", code, out, errOut)
		}
		if !strings.Contains(out, "PASS unlayered_demo.main_test.testAdd") || !strings.Contains(out, "1 passed, 0 failed") {
			t.Fatalf("unexpected sheer test output:\n%s", out)
		}

		code, out, errOut = execCLI([]string{"run", dir}, "")
		if code != 0 || errOut != "" {
			t.Fatalf("sheer run on unlayered package failed: code=%d stdout=%q stderr=%q", code, out, errOut)
		}
		if out != "sum=42\n" {
			t.Fatalf("unexpected sheer run output: got %q, want %q", out, "sum=42\n")
		}
	})

	t.Run("typo [layer.domain] fails sheer check with SHR-MANIFEST-SYNTAX", func(t *testing.T) {
		dir := t.TempDir()
		manifest := `[package]
name = "typo-demo"
version = "0.0.1"
edition = "2026"

[layer.domain]
paths = ["src/**"]
`
		if err := os.WriteFile(filepath.Join(dir, "sheer.toml"), []byte(manifest), 0o644); err != nil {
			t.Fatalf("write sheer.toml: %v", err)
		}
		srcDir := filepath.Join(dir, "src")
		if err := os.MkdirAll(srcDir, 0o755); err != nil {
			t.Fatalf("mkdir src: %v", err)
		}
		if err := os.WriteFile(filepath.Join(srcDir, "a.sheer"), []byte("module typo_demo.a\npub fn ok() -> Int32 { return 1 }\n"), 0o644); err != nil {
			t.Fatalf("write a.sheer: %v", err)
		}

		code, _, errOut := execCLI([]string{"check", dir}, "")
		if code != 1 {
			t.Fatalf("expected exit 1 for [layer.domain] typo, got %d (stderr=%q)", code, errOut)
		}
		if !strings.Contains(errOut, "SHR-MANIFEST-SYNTAX") {
			t.Fatalf("expected SHR-MANIFEST-SYNTAX in stderr, got %q", errOut)
		}
	})
}
