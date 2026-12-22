package main

import (
	"bytes"
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/sheerlang/sheer/internal/stdembed"
	"github.com/sheerlang/sheer/internal/verify"
)

func execCLIInDir(t *testing.T, dir string, args []string) (int, string, string) {
	t.Helper()
	origDir, err := os.Getwd()
	if err != nil {
		t.Fatalf("getwd: %v", err)
	}
	if err := os.Chdir(dir); err != nil {
		t.Fatalf("chdir %s: %v", dir, err)
	}
	defer func() {
		if chErr := os.Chdir(origDir); chErr != nil {
			t.Fatalf("restore chdir %s: %v", origDir, chErr)
		}
	}()

	var stdout, stderr bytes.Buffer
	code := run(args, strings.NewReader(""), &stdout, &stderr)
	return code, stdout.String(), stderr.String()
}

func TestM2CLI_VerifyStdTextAndJSONFromEmptyDir(t *testing.T) {
	emptyDir := t.TempDir()

	manifest, err := stdembed.LoadVerifyManifest()
	if err != nil {
		t.Fatalf("LoadVerifyManifest failed: %v", err)
	}
	var wantProved, wantAlgo, wantRuntime, wantNoObl int
	for _, sp := range manifest.Modules {
		switch sp.VerifyLevel {
		case stdembed.VerifyLevelL2Proved:
			wantProved++
		case stdembed.VerifyLevelL2AlgoChecked:
			wantAlgo++
		case stdembed.VerifyLevelL2RuntimeChecked:
			wantRuntime++
		case stdembed.VerifyLevelNoObligations:
			wantNoObl++
		}
	}
	wantTotal := len(manifest.Modules)

	t.Run("text mode from empty dir without sheer.toml", func(t *testing.T) {
		code, out, errOut := execCLIInDir(t, emptyDir, []string{"verify", "--verify-std"})
		if code != 0 {
			t.Fatalf("sheer verify --verify-std failed (exit %d):\nstdout:\n%s\nstderr:\n%s", code, out, errOut)
		}
		if strings.Contains(out, "\r") {
			t.Fatalf("expected LF-only stdout, found CR")
		}
		for _, want := range []string{
			"PASSED",
			"l2_algo_checked",
			"[verified] std.math",
			"[l2_runtime_checked] std.random",
		} {
			if !strings.Contains(out, want) {
				t.Errorf("verify --verify-std output missing %q:\n%s", want, out)
			}
		}
		for _, sp := range manifest.Modules {
			var wantStatus verify.StdVerifyStatus
			switch sp.VerifyLevel {
			case stdembed.VerifyLevelL2Proved:
				wantStatus = verify.StdStatusVerified
			case stdembed.VerifyLevelL2AlgoChecked:
				wantStatus = verify.StdVerifyAlgoChecked
			case stdembed.VerifyLevelL2RuntimeChecked:
				wantStatus = verify.StdStatusL2RuntimeChecked
			case stdembed.VerifyLevelNoObligations:
				wantStatus = verify.StdStatusNoObligations
			}
			wantLine := "[" + string(wantStatus) + "] " + sp.Module
			if !strings.Contains(out, wantLine) {
				t.Errorf("verify --verify-std output missing %q:\n%s", wantLine, out)
			}
		}
	})

	t.Run("json mode from empty dir without sheer.toml", func(t *testing.T) {
		code, out, errOut := execCLIInDir(t, emptyDir, []string{"verify", "--verify-std", "--json", "--vc-timeout", "5s"})
		if code != 0 {
			t.Fatalf("sheer verify --verify-std --json failed (exit %d):\nstdout:\n%s\nstderr:\n%s", code, out, errOut)
		}
		if strings.Contains(out, "\r") {
			t.Fatalf("expected LF-only JSON stdout, found CR")
		}
		var rep verify.VerifyReport
		if err := json.Unmarshal([]byte(out), &rep); err != nil {
			t.Fatalf("invalid JSON from --verify-std --json: %v\nraw:\n%s", err, out)
		}
		if !rep.Passed {
			t.Fatalf("expected Passed=true in JSON report")
		}
		if rep.StdVerification == nil {
			t.Fatalf("expected stdVerification field in JSON report")
		}
		if rep.StdVerification.TotalModules != wantTotal ||
			rep.StdVerification.ProvedModules != wantProved ||
			rep.StdVerification.AlgoCheckedModules != wantAlgo ||
			rep.StdVerification.RuntimeCheckedModules != wantRuntime ||
			rep.StdVerification.NoObligationsModules != wantNoObl ||
			rep.StdVerification.FailedModules != 0 {
			t.Fatalf("unexpected stdVerification summary: %+v (want total=%d proved=%d algo=%d runtime=%d noObl=%d failed=0)",
				rep.StdVerification, wantTotal, wantProved, wantAlgo, wantRuntime, wantNoObl)
		}
	})

	t.Run("missing solver binary fails closed with exit 1", func(t *testing.T) {
		missingSolver := filepath.Join(emptyDir, "definitely-no-such-z3-binary")
		code, out, _ := execCLIInDir(t, emptyDir, []string{"verify", "--verify-std", "--json", "--solver-path", missingSolver})
		if code != 1 {
			t.Fatalf("expected exit 1 on missing solver binary, got %d (stdout=%q)", code, out)
		}
		var rep verify.VerifyReport
		if err := json.Unmarshal([]byte(out), &rep); err != nil {
			t.Fatalf("expected valid JSON report on solver failure: %v\nraw:\n%s", err, out)
		}
		if rep.Passed {
			t.Fatalf("expected Passed=false when solver is missing")
		}
	})
}

func TestM2CLI_VerifyStdForbiddenFlagCombinationsExit2(t *testing.T) {
	emptyDir := t.TempDir()

	cases := []struct {
		name string
		args []string
	}{
		{"positional target", []string{"verify", "--verify-std", "."}},
		{"--verify-all", []string{"verify", "--verify-std", "--verify-all"}},
		{"--verify-deps", []string{"verify", "--verify-std", "--verify-deps"}},
		{"--include-tests", []string{"verify", "--verify-std", "--include-tests"}},
		{"--locked", []string{"verify", "--verify-std", "--locked"}},
		{"--emit-tla", []string{"verify", "--verify-std", "--emit-tla", filepath.Join(emptyDir, "tla")}},
		{"--l3-strict", []string{"verify", "--verify-std", "--l3-strict"}},
		{"--l3-max-states", []string{"verify", "--verify-std", "--l3-max-states", "100"}},
		{"--l3-max-states default value", []string{"verify", "--verify-std", "--l3-max-states", "5000"}},
		{"--l3-max-depth", []string{"verify", "--verify-std", "--l3-max-depth", "10"}},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			code, _, errOut := execCLIInDir(t, emptyDir, tc.args)
			if code != 2 {
				t.Fatalf("args %v: expected exit code 2, got %d (stderr=%q)", tc.args, code, errOut)
			}
			if !strings.Contains(errOut, "--verify-std") {
				t.Fatalf("args %v: expected stderr mentioning --verify-std, got %q", tc.args, errOut)
			}
		})
	}
}
