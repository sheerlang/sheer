package main

import (
	"encoding/json"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/sheerlang/sheer/internal/spec"
	"github.com/sheerlang/sheer/internal/verify"
)

func initHermeticRepoCopy(t *testing.T, repoRoot string) string {
	t.Helper()
	gitBin, err := exec.LookPath("git")
	if err != nil {
		t.Skip("git binary not in PATH; skipping --git-base test")
	}
	dst := t.TempDir()

	// Copy sheer.toml, examples/, and packages/ from repoRoot so --git-base HEAD
	// tests are hermetic and independent of uncommitted manifest schema changes.
	copyFile := func(srcPath, dstPath string) {
		data, readErr := os.ReadFile(srcPath)
		if readErr != nil {
			t.Fatalf("read %s: %v", srcPath, readErr)
		}
		if mkErr := os.MkdirAll(filepath.Dir(dstPath), 0o755); mkErr != nil {
			t.Fatalf("mkdir %s: %v", filepath.Dir(dstPath), mkErr)
		}
		if writeErr := os.WriteFile(dstPath, data, 0o644); writeErr != nil {
			t.Fatalf("write %s: %v", dstPath, writeErr)
		}
	}
	copyFile(filepath.Join(repoRoot, "sheer.toml"), filepath.Join(dst, "sheer.toml"))
	for _, sub := range []string{"examples", "packages"} {
		srcSub := filepath.Join(repoRoot, sub)
		walkErr := filepath.WalkDir(srcSub, func(path string, d fs.DirEntry, wErr error) error {
			if wErr != nil {
				return wErr
			}
			if d.IsDir() {
				return nil
			}
			if !strings.HasSuffix(d.Name(), ".sheer") && d.Name() != "sheer.toml" {
				return nil
			}
			rel, relErr := filepath.Rel(repoRoot, path)
			if relErr != nil {
				return relErr
			}
			copyFile(path, filepath.Join(dst, rel))
			return nil
		})
		if walkErr != nil {
			t.Fatalf("copy %s: %v", sub, walkErr)
		}
	}

	runGit := func(args ...string) {
		cmd := exec.Command(gitBin, args...)
		cmd.Dir = dst
		cmd.Env = append(os.Environ(),
			"GIT_AUTHOR_NAME=Sheer Test",
			"GIT_AUTHOR_EMAIL=test@sheerlang.invalid",
			"GIT_COMMITTER_NAME=Sheer Test",
			"GIT_COMMITTER_EMAIL=test@sheerlang.invalid",
			"GIT_CONFIG_NOSYSTEM=1",
			"GIT_CONFIG_GLOBAL=/dev/null",
		)
		if out, runErr := cmd.CombinedOutput(); runErr != nil {
			t.Fatalf("git %v failed: %v\n%s", args, runErr, string(out))
		}
	}
	runGit("init")
	runGit("add", "-A")
	runGit("-c", "commit.gpgsign=false", "commit", "-m", "base snapshot")
	return dst
}

func TestPhase5HelpAndUsageErrors(t *testing.T) {
	code, out, errOut := execCLI([]string{"help"}, "")
	if code != 0 || errOut != "" {
		t.Fatalf("help: expected exit 0, empty stderr; got code=%d stderr=%q", code, errOut)
	}
	for _, cmd := range []string{"verify", "diff", "doc", "spec"} {
		if !strings.Contains(out, cmd) {
			t.Errorf("help output missing subcommand %q:\n%s", cmd, out)
		}
	}

	for _, cmd := range []string{"verify", "diff", "doc", "spec"} {
		code, _, _ := execCLI([]string{cmd, "--help"}, "")
		if code != 0 {
			t.Errorf("%s --help: expected exit 0, got %d", cmd, code)
		}
	}

	usageErrorCases := []struct {
		name string
		args []string
	}{
		{"verify unknown flag", []string{"verify", "--unknown-flag"}},
		{"verify unknown solver", []string{"verify", "--solver", "bogus", "../.."}},
		{"verify zero timeout", []string{"verify", "--vc-timeout", "0s", "../.."}},
		{"verify zero l3 states", []string{"verify", "--l3-max-states", "0", "../.."}},
		{"verify zero l3 depth", []string{"verify", "--l3-max-depth", "0", "../.."}},
		{"verify too many args", []string{"verify", "a", "b"}},
		{"diff unknown flag", []string{"diff", "--unknown-flag"}},
		{"diff unknown solver", []string{"diff", "--solver", "bogus", "a", "b"}},
		{"diff zero timeout", []string{"diff", "--vc-timeout", "0s", "a", "b"}},
		{"diff no args", []string{"diff"}},
		{"diff one arg without git-base", []string{"diff", "../.."}},
		{"diff three args without git-base", []string{"diff", "a", "b", "c"}},
		{"diff git-base with empty ref", []string{"diff", "--git-base", ""}},
		{"diff git-base with two positional args", []string{"diff", "--git-base", "HEAD", "a", "b"}},
		{"doc unknown flag", []string{"doc", "--unknown-flag"}},
		{"doc too many args", []string{"doc", "a", "b"}},
		{"spec unknown flag", []string{"spec", "--unknown-flag"}},
		{"spec too many args", []string{"spec", "a", "b"}},
	}

	for _, tc := range usageErrorCases {
		t.Run(tc.name, func(t *testing.T) {
			code, _, errOut := execCLI(tc.args, "")
			if code != 2 {
				t.Fatalf("args %v: expected exit 2, got %d (stderr=%q)", tc.args, code, errOut)
			}
			if strings.TrimSpace(errOut) == "" {
				t.Fatalf("args %v: expected diagnostic on stderr", tc.args)
			}
		})
	}
}

func TestPhase5VerifyRepoRootAndTLA(t *testing.T) {
	repoRoot := filepath.Join("..", "..")

	t.Run("text mode passes on repository root", func(t *testing.T) {
		code, out, errOut := execCLI([]string{"verify", repoRoot}, "")
		if code != 0 {
			t.Fatalf("sheer verify %s failed (exit %d):\nstdout:\n%s\nstderr:\n%s", repoRoot, code, out, errOut)
		}
		if strings.Contains(out, "\r") {
			t.Fatalf("expected LF-only stdout, found CR")
		}
		if !strings.Contains(out, "PASSED") || !strings.Contains(out, "L2 VCs:") || !strings.Contains(out, "L3 Actors:") {
			t.Fatalf("unexpected verify text output:\n%s", out)
		}
	})

	t.Run("json mode and --emit-tla on repository root", func(t *testing.T) {
		tlaDir := filepath.Join(t.TempDir(), "tla-out")
		code, out, errOut := execCLI([]string{"verify", "--json", "--emit-tla", tlaDir, repoRoot}, "")
		if code != 0 {
			t.Fatalf("sheer verify --json --emit-tla failed (exit %d):\nstdout:\n%s\nstderr:\n%s", code, out, errOut)
		}
		if strings.Contains(out, "\r") {
			t.Fatalf("expected LF-only JSON stdout, found CR")
		}

		var rep verify.VerifyReport
		if err := json.Unmarshal([]byte(out), &rep); err != nil {
			t.Fatalf("invalid JSON from sheer verify --json: %v\nraw:\n%s", err, out)
		}
		if !rep.Passed {
			t.Fatalf("expected report.Passed=true, got false: %+v", rep)
		}
		if rep.Solver != verify.SolverZ3 {
			t.Fatalf("expected solver z3, got %q", rep.Solver)
		}
		if len(rep.L2Results) == 0 {
			t.Fatalf("expected non-empty L2Results on repo root")
		}
		if len(rep.L3Results) == 0 {
			t.Fatalf("expected non-empty L3Results on repo root")
		}

		entries, err := os.ReadDir(tlaDir)
		if err != nil {
			t.Fatalf("read tla dir: %v", err)
		}
		var tlaCount, cfgCount int
		for _, e := range entries {
			data, readErr := os.ReadFile(filepath.Join(tlaDir, e.Name()))
			if readErr != nil {
				t.Fatalf("read %s: %v", e.Name(), readErr)
			}
			content := string(data)
			if strings.Contains(content, "\r") {
				t.Errorf("%s contains CR characters", e.Name())
			}
			switch {
			case strings.HasSuffix(e.Name(), ".tla"):
				tlaCount++
				if !strings.Contains(content, "NON-AUTHORITATIVE TLA+ EXPORT") {
					t.Errorf("%s missing non-authoritative header", e.Name())
				}
			case strings.HasSuffix(e.Name(), ".cfg"):
				cfgCount++
				if !strings.Contains(content, "CHECK_DEADLOCK FALSE") {
					t.Errorf("%s missing CHECK_DEADLOCK FALSE", e.Name())
				}
			}
		}
		if tlaCount == 0 || cfgCount == 0 || tlaCount != cfgCount {
			t.Fatalf("expected matching non-zero .tla and .cfg exports, got tla=%d cfg=%d", tlaCount, cfgCount)
		}
	})
}

func TestPhase5VerifyFailClosed(t *testing.T) {
	t.Run("semantic error fails closed in json and text", func(t *testing.T) {
		p := filepath.Join(t.TempDir(), "bad_sir.sheer")
		src := "module sample.badsir\n\npub fn f() -> Int32 {\n    return \"not an int\"\n}\n"
		if err := os.WriteFile(p, []byte(src), 0o644); err != nil {
			t.Fatalf("write file: %v", err)
		}

		code, out, _ := execCLI([]string{"verify", "--json", p}, "")
		if code != 1 {
			t.Fatalf("expected exit 1 on SIR error, got %d (out=%q)", code, out)
		}
		var rep verify.VerifyReport
		if err := json.Unmarshal([]byte(out), &rep); err != nil {
			t.Fatalf("invalid JSON on SIR error: %v\nraw:\n%s", err, out)
		}
		if rep.Passed {
			t.Fatalf("expected Passed=false on SIR error")
		}
		if len(rep.Diagnostics) == 0 {
			t.Fatalf("expected non-empty Diagnostics on SIR error")
		}
	})

	t.Run("vir static error fails closed", func(t *testing.T) {
		p := filepath.Join(t.TempDir(), "bad_vir.sheer")
		src := "module sample.badvir\n\npub fn f(x: Int32) -> Int32\n    requires forall y: Int32 => y == y\n{\n    return x\n}\n"
		if err := os.WriteFile(p, []byte(src), 0o644); err != nil {
			t.Fatalf("write file: %v", err)
		}

		code, out, _ := execCLI([]string{"verify", "--json", p}, "")
		if code != 1 {
			t.Fatalf("expected exit 1 on VIR error, got %d (out=%q)", code, out)
		}
		var rep verify.VerifyReport
		if err := json.Unmarshal([]byte(out), &rep); err != nil {
			t.Fatalf("invalid JSON on VIR error: %v\nraw:\n%s", err, out)
		}
		if rep.Passed || len(rep.Diagnostics) == 0 {
			t.Fatalf("expected Passed=false and VIR diagnostics, got %+v", rep)
		}
	})

	t.Run("refuted assertion fails closed", func(t *testing.T) {
		p := filepath.Join(t.TempDir(), "bad_assert.sheer")
		src := "module sample.badassert\n\npub fn bad(x: Int32) -> Int32\n    ensures result > 0\n{\n    return x\n}\n"
		if err := os.WriteFile(p, []byte(src), 0o644); err != nil {
			t.Fatalf("write file: %v", err)
		}

		code, out, _ := execCLI([]string{"verify", "--json", p}, "")
		if code != 1 {
			t.Fatalf("expected exit 1 on refuted ensures, got %d (out=%q)", code, out)
		}
		var rep verify.VerifyReport
		if err := json.Unmarshal([]byte(out), &rep); err != nil {
			t.Fatalf("invalid JSON on refuted ensures: %v\nraw:\n%s", err, out)
		}
		if rep.Passed {
			t.Fatalf("expected Passed=false on refuted ensures")
		}
		foundRefuted := false
		for _, vc := range rep.L2Results {
			if vc.Status == verify.StatusRefuted {
				foundRefuted = true
				break
			}
		}
		if !foundRefuted {
			t.Fatalf("expected at least one refuted VC, got %+v", rep.L2Results)
		}
	})

	t.Run("missing solver binary fails closed", func(t *testing.T) {
		p := filepath.Join(t.TempDir(), "ok.sheer")
		src := "module sample.ok\n\npub fn id(x: Int32) -> Int32 {\n    return x\n}\n"
		if err := os.WriteFile(p, []byte(src), 0o644); err != nil {
			t.Fatalf("write file: %v", err)
		}

		code, out, _ := execCLI([]string{"verify", "--solver-path", filepath.Join(t.TempDir(), "no-such-z3"), p}, "")
		if code != 1 {
			t.Fatalf("expected exit 1 for missing solver binary, got %d (out=%q)", code, out)
		}
	})
}

func TestPhase5DiffCLI(t *testing.T) {
	repoRoot := filepath.Join("..", "..")

	t.Run("self diff on repoRoot produces zero findings", func(t *testing.T) {
		code, out, errOut := execCLI([]string{"diff", "--fail-on-weaken", "--json", repoRoot, repoRoot}, "")
		if code != 0 {
			t.Fatalf("sheer diff repoRoot repoRoot failed (exit %d):\nstdout:\n%s\nstderr:\n%s", code, out, errOut)
		}
		var rep verify.DiffReport
		if err := json.Unmarshal([]byte(out), &rep); err != nil {
			t.Fatalf("invalid JSON from sheer diff --json: %v\nraw:\n%s", err, out)
		}
		if rep.P0Count != 0 || rep.P1Count != 0 || len(rep.Findings) != 0 {
			t.Fatalf("expected 0 findings on self diff, got P0=%d P1=%d findings=%+v", rep.P0Count, rep.P1Count, rep.Findings)
		}
	})

	t.Run("VCS-independent standalone files detect weakened ensures with --fail-on-weaken and --fail-on-p0", func(t *testing.T) {
		dir := t.TempDir()
		oldFile := filepath.Join(dir, "old.sheer")
		newFile := filepath.Join(dir, "new.sheer")

		oldSrc := `module sample.pricing

pub fn computeFee(x: Int32) -> Int32
    requires x >= 0 && x <= 1000
    ensures result >= 10
{
    return x + 10
}
`
		newSrc := `module sample.pricing

pub fn computeFee(x: Int32) -> Int32
    requires x >= 0 && x <= 1000
    ensures result >= 0
{
    return x
}
`
		if err := os.WriteFile(oldFile, []byte(oldSrc), 0o644); err != nil {
			t.Fatalf("write oldFile: %v", err)
		}
		if err := os.WriteFile(newFile, []byte(newSrc), 0o644); err != nil {
			t.Fatalf("write newFile: %v", err)
		}

		// Advisory mode (no --fail-on-weaken) exits 0 while reporting P0.
		code, out, errOut := execCLI([]string{"diff", oldFile, newFile}, "")
		if code != 0 {
			t.Fatalf("advisory sheer diff expected exit 0, got %d (stderr=%q)", code, errOut)
		}
		if !strings.Contains(out, verify.CodeDiffP0ContractWeaken) {
			t.Fatalf("expected %s in diff output:\n%s", verify.CodeDiffP0ContractWeaken, out)
		}

		// --fail-on-weaken exits 1.
		code, out, errOut = execCLI([]string{"diff", "--fail-on-weaken", oldFile, newFile}, "")
		if code != 1 {
			t.Fatalf("sheer diff --fail-on-weaken expected exit 1, got %d (stdout=%q stderr=%q)", code, out, errOut)
		}
		if !strings.Contains(out, verify.CodeDiffP0ContractWeaken) {
			t.Fatalf("expected %s in diff output:\n%s", verify.CodeDiffP0ContractWeaken, out)
		}

		// --fail-on-p0 alias + --json exits 1 with valid JSON.
		code, out, errOut = execCLI([]string{"diff", "--fail-on-p0", "--json", oldFile, newFile}, "")
		if code != 1 {
			t.Fatalf("sheer diff --fail-on-p0 --json expected exit 1, got %d (stderr=%q)", code, errOut)
		}
		var rep verify.DiffReport
		if err := json.Unmarshal([]byte(out), &rep); err != nil {
			t.Fatalf("invalid JSON from sheer diff --json: %v\nraw:\n%s", err, out)
		}
		if rep.P0Count == 0 {
			t.Fatalf("expected P0Count > 0, got %+v", rep)
		}
		foundWeaken := false
		for _, f := range rep.Findings {
			if f.Code == verify.CodeDiffP0ContractWeaken && f.Severity == verify.DiffP0 {
				foundWeaken = true
				break
			}
		}
		if !foundWeaken {
			t.Fatalf("expected %s finding in JSON report, got %+v", verify.CodeDiffP0ContractWeaken, rep.Findings)
		}
	})

	t.Run("--git-base HEAD on repoRoot exits 0", func(t *testing.T) {
		gitRoot := initHermeticRepoCopy(t, repoRoot)
		code, out, errOut := execCLI([]string{"diff", "--fail-on-weaken", "--git-base", "HEAD", gitRoot}, "")
		if code != 0 {
			t.Fatalf("sheer diff --git-base HEAD %s expected exit 0, got %d:\nstdout:\n%s\nstderr:\n%s", gitRoot, code, out, errOut)
		}
		if !strings.Contains(out, "P0: 0") {
			t.Fatalf("expected P0: 0 in git-base diff output:\n%s", out)
		}
	})

	t.Run("P1-6 --git-base HEAD on single file produces zero false deleted-module findings", func(t *testing.T) {
		gitRoot := initHermeticRepoCopy(t, repoRoot)
		targets := []string{
			filepath.Join(gitRoot, "examples", "domain", "01_types_and_methods.sheer"),
			filepath.Join(gitRoot, "examples", "workflow", "10_row_polymorphism_retry.sheer"),
			filepath.Join(gitRoot, "examples", "service", "15_http_order_service.sheer"),
		}
		for _, target := range targets {
			code, out, errOut := execCLI([]string{"diff", "--fail-on-weaken", "--json", "--git-base", "HEAD", target}, "")
			if code != 0 {
				t.Fatalf("sheer diff --git-base HEAD %s expected exit 0, got %d:\nstdout:\n%s\nstderr:\n%s", target, code, out, errOut)
			}
			var rep verify.DiffReport
			if err := json.Unmarshal([]byte(out), &rep); err != nil {
				t.Fatalf("invalid JSON from sheer diff --git-base HEAD %s: %v\nraw:\n%s", target, err, out)
			}
			if rep.P0Count != 0 || rep.P1Count != 0 || len(rep.Findings) != 0 {
				t.Fatalf("P1-6 regression on %s: expected 0 findings, got P0=%d P1=%d findings=%+v",
					target, rep.P0Count, rep.P1Count, rep.Findings)
			}
		}
	})
}

func TestPhase5DocAndSpecCLI(t *testing.T) {
	repoRoot := filepath.Join("..", "..")

	t.Run("sheer doc stdout and --out", func(t *testing.T) {
		code, mdOut, errOut := execCLI([]string{"doc", repoRoot}, "")
		if code != 0 {
			t.Fatalf("sheer doc failed (exit %d):\nstderr:\n%s", code, errOut)
		}
		if errOut != "" {
			t.Fatalf("expected empty stderr from clean sheer doc, got %q", errOut)
		}
		if strings.Contains(mdOut, "\r") {
			t.Fatalf("expected LF-only Markdown output")
		}
		if !strings.Contains(mdOut, "# ") || !strings.Contains(mdOut, "## Layer:") {
			t.Fatalf("unexpected Markdown output:\n%s", mdOut)
		}

		outFile := filepath.Join(t.TempDir(), "nested", "SPEC.md")
		code, stdout2, errOut2 := execCLI([]string{"doc", "--out", outFile, repoRoot}, "")
		if code != 0 || stdout2 != "" || errOut2 != "" {
			t.Fatalf("sheer doc --out failed: code=%d stdout=%q stderr=%q", code, stdout2, errOut2)
		}
		fileBytes, err := os.ReadFile(outFile)
		if err != nil {
			t.Fatalf("read --out file: %v", err)
		}
		if string(fileBytes) != mdOut {
			t.Fatalf("sheer doc --out content differs from stdout")
		}
	})

	t.Run("sheer spec stdout and --out", func(t *testing.T) {
		code, jsonOut, errOut := execCLI([]string{"spec", repoRoot}, "")
		if code != 0 {
			t.Fatalf("sheer spec failed (exit %d):\nstderr:\n%s", code, errOut)
		}
		if errOut != "" {
			t.Fatalf("expected empty stderr from clean sheer spec, got %q", errOut)
		}
		if strings.Contains(jsonOut, "\r") {
			t.Fatalf("expected LF-only JSON output")
		}

		var g spec.SpecGraph
		if err := json.Unmarshal([]byte(jsonOut), &g); err != nil {
			t.Fatalf("invalid JSON from sheer spec: %v\nraw:\n%s", err, jsonOut)
		}
		if g.Schema != "sheer.specgraph/v2" {
			t.Fatalf("expected schemaVersion %q, got %q", "sheer.specgraph/v2", g.Schema)
		}
		if g.Schema != spec.SchemaVersion {
			t.Fatalf("expected schemaVersion %q, got %q", spec.SchemaVersion, g.Schema)
		}
		if len(g.Modules) == 0 {
			t.Fatalf("expected non-empty Modules in SpecGraph")
		}

		outFile := filepath.Join(t.TempDir(), "nested", "spec.json")
		code, stdout2, errOut2 := execCLI([]string{"spec", "--out", outFile, repoRoot}, "")
		if code != 0 || stdout2 != "" || errOut2 != "" {
			t.Fatalf("sheer spec --out failed: code=%d stdout=%q stderr=%q", code, stdout2, errOut2)
		}
		fileBytes, err := os.ReadFile(outFile)
		if err != nil {
			t.Fatalf("read --out file: %v", err)
		}
		if string(fileBytes) != jsonOut {
			t.Fatalf("sheer spec --out content differs from stdout")
		}
	})

	t.Run("sensitive leak fails closed with SHR-DOC-SENS-001 and writes no --out file", func(t *testing.T) {
		dir := t.TempDir()
		leakFile := filepath.Join(dir, "leak.sheer")
		leakSrc := `module sample.leak

@sensitive
pub type ApiToken(String) where value.len() >= 1

pub fn leakToken(tok: ApiToken) -> String {
    return tok.value()
}
`
		if err := os.WriteFile(leakFile, []byte(leakSrc), 0o644); err != nil {
			t.Fatalf("write leakFile: %v", err)
		}

		for _, cmd := range []string{"doc", "spec"} {
			outFile := filepath.Join(dir, cmd+"_should_not_exist.out")
			code, out, errOut := execCLI([]string{cmd, "--out", outFile, leakFile}, "")
			if code != 1 {
				t.Fatalf("sheer %s on sensitive leak: expected exit 1, got %d (stdout=%q stderr=%q)", cmd, code, out, errOut)
			}
			if out != "" {
				t.Fatalf("sheer %s on sensitive leak: expected empty stdout, got %q", cmd, out)
			}
			if !strings.Contains(errOut, spec.DiagCodeSensitiveLeak) {
				t.Fatalf("sheer %s on sensitive leak: expected %s on stderr, got %q", cmd, spec.DiagCodeSensitiveLeak, errOut)
			}
			if _, statErr := os.Stat(outFile); !os.IsNotExist(statErr) {
				t.Fatalf("sheer %s on sensitive leak: --out file %q must not be created", cmd, outFile)
			}
		}
	})
}
