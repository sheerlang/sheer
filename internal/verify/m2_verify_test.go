package verify

import (
	"context"
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/sir"
	"github.com/sheerlang/sheer/internal/stdembed"
	"github.com/sheerlang/sheer/internal/vir"
)

func TestVerifyEmbeddedStd_AllModulesPass(t *testing.T) {
	ctx := context.Background()
	report, err := VerifyEmbeddedStd(ctx, Options{
		Solver: DefaultSolverConfig(),
	})
	if err != nil {
		t.Fatalf("VerifyEmbeddedStd returned unexpected error: %v", err)
	}
	if report == nil {
		t.Fatalf("VerifyEmbeddedStd returned nil report")
	}
	if !report.Passed {
		t.Fatalf("expected VerifyEmbeddedStd Passed=true, got false:\n%s", FormatVerifyReportText(report))
	}
	if len(report.Diagnostics) != 0 {
		t.Fatalf("expected 0 diagnostics, got %d: %+v", len(report.Diagnostics), report.Diagnostics)
	}
	sv := report.StdVerification
	if sv == nil {
		t.Fatalf("expected non-nil StdVerification report")
	}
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

	if sv.ManifestSchema != stdembed.ExpectedManifestSchema {
		t.Fatalf("ManifestSchema = %q, want %q", sv.ManifestSchema, stdembed.ExpectedManifestSchema)
	}
	if sv.TotalModules != wantTotal {
		t.Fatalf("TotalModules = %d, want %d", sv.TotalModules, wantTotal)
	}
	if sv.ProvedModules != wantProved {
		t.Fatalf("ProvedModules = %d, want %d", sv.ProvedModules, wantProved)
	}
	if sv.AlgoCheckedModules != wantAlgo {
		t.Fatalf("AlgoCheckedModules = %d, want %d", sv.AlgoCheckedModules, wantAlgo)
	}
	if sv.RuntimeCheckedModules != wantRuntime {
		t.Fatalf("RuntimeCheckedModules = %d, want %d", sv.RuntimeCheckedModules, wantRuntime)
	}
	if sv.NoObligationsModules != wantNoObl {
		t.Fatalf("NoObligationsModules = %d, want %d", sv.NoObligationsModules, wantNoObl)
	}
	if sv.FailedModules != 0 {
		t.Fatalf("FailedModules = %d, want 0", sv.FailedModules)
	}

	byMod := make(map[string]StdModuleVerifyReport, len(sv.Modules))
	totalHostOps := 0
	for _, m := range sv.Modules {
		byMod[m.Module] = m
		totalHostOps += m.HostOpCount
	}
	if totalHostOps != 18 {
		t.Fatalf("total HostOpCount across embedded std = %d, want 18", totalHostOps)
	}

	// std.math: l2_proved -> status "verified", VCTotal >= 8, 0 refuted, 0 unknown.
	mathRep, ok := byMod["std.math"]
	if !ok {
		t.Fatalf("missing std.math in StdVerification.Modules")
	}
	if mathRep.Status != StdStatusVerified {
		t.Fatalf("std.math status = %q, want %q", mathRep.Status, StdStatusVerified)
	}
	if mathRep.VCTotal < 8 || mathRep.VCVerified != mathRep.VCTotal || mathRep.VCRefuted != 0 || mathRep.VCUnknown != 0 {
		t.Fatalf("unexpected std.math VC counts: %+v", mathRep)
	}
	if mathRep.HostOpCount != 0 {
		t.Fatalf("std.math HostOpCount = %d, want 0", mathRep.HostOpCount)
	}

	// std.random: l2_runtime_checked -> NEVER "verified", ContractedHostOpsChecked >= 1,
	// VCVerified >= 2 (overall ensures vacuity + P implies Q antecedent+consequent vacuity).
	randRep, ok := byMod["std.random"]
	if !ok {
		t.Fatalf("missing std.random in StdVerification.Modules")
	}
	if randRep.Status != StdStatusL2RuntimeChecked {
		t.Fatalf("std.random status = %q, want %q (must NEVER be verified)", randRep.Status, StdStatusL2RuntimeChecked)
	}
	if randRep.ContractedHostOpsChecked < 1 || randRep.VCVerified < 2 || randRep.VCRefuted != 0 || randRep.VCUnknown != 0 {
		t.Fatalf("unexpected std.random counts: %+v", randRep)
	}

	// Every manifest module must match its exact level-derived status and structural invariants.
	for _, sp := range manifest.Modules {
		rep, found := byMod[sp.Module]
		if !found {
			t.Fatalf("missing %s in StdVerification.Modules", sp.Module)
		}
		switch sp.VerifyLevel {
		case stdembed.VerifyLevelL2Proved:
			if rep.Status != StdStatusVerified {
				t.Errorf("%s status = %q, want %q", sp.Module, rep.Status, StdStatusVerified)
			}
			if rep.HostOpCount != 0 || rep.VCTotal < 1 {
				t.Errorf("%s expected 0 hostOps and >= 1 VC, got %+v", sp.Module, rep)
			}
		case stdembed.VerifyLevelL2AlgoChecked:
			if rep.Status != StdVerifyAlgoChecked {
				t.Errorf("%s status = %q, want %q (must NEVER be verified)", sp.Module, rep.Status, StdVerifyAlgoChecked)
			}
			if rep.HostOpCount != 0 {
				t.Errorf("%s expected 0 hostOps, got %+v", sp.Module, rep)
			}
		case stdembed.VerifyLevelL2RuntimeChecked:
			if rep.Status != StdStatusL2RuntimeChecked {
				t.Errorf("%s status = %q, want %q", sp.Module, rep.Status, StdStatusL2RuntimeChecked)
			}
			if rep.HostOpCount < 1 {
				t.Errorf("%s HostOpCount = %d, want >= 1", sp.Module, rep.HostOpCount)
			}
		case stdembed.VerifyLevelNoObligations:
			if rep.Status != StdStatusNoObligations {
				t.Errorf("%s status = %q, want %q", sp.Module, rep.Status, StdStatusNoObligations)
			}
			if rep.VCTotal != 0 || rep.HostOpCount != 0 {
				t.Errorf("%s expected 0 VCs and 0 hostOps, got %+v", sp.Module, rep)
			}
		}
	}

	// Deterministic JSON rendering round-trip.
	jsonBytes, err := RenderVerifyReportJSON(report)
	if err != nil {
		t.Fatalf("RenderVerifyReportJSON failed: %v", err)
	}
	var decoded VerifyReport
	if err := json.Unmarshal(jsonBytes, &decoded); err != nil {
		t.Fatalf("JSON unmarshal failed: %v", err)
	}
	if decoded.StdVerification == nil || decoded.StdVerification.TotalModules != wantTotal || decoded.StdVerification.AlgoCheckedModules != wantAlgo {
		t.Fatalf("decoded JSON missing expected stdVerification: %+v", decoded.StdVerification)
	}
}

func TestM2Verify_RandomNextBytesCallerProof(t *testing.T) {
	src := `module app.randcaller

import std.random.{Random}

pub fn samplePrefix(n: Int32) -> Bytes
    effects { Random }
    requires n >= 8 && n <= 1024
    ensures result.len() == 8
{
    let buf = Random.nextBytes(n)
    return buf.slice(0..<8)
}
`
	res := runSingleL2(t, src)
	if len(res) == 0 {
		t.Fatalf("expected >= 1 VC for samplePrefix")
	}
	foundBounds := false
	foundEnsures := false
	for _, r := range res {
		if r.Status != StatusVerified {
			t.Errorf("VC %s (%s): got %s, want verified (detail=%q)", r.ID, r.Kind, r.Status, r.Detail)
		}
		if r.Kind == string(vir.VCAORTEBounds) {
			foundBounds = true
		}
		if r.Kind == string(vir.VCEnsures) {
			foundEnsures = true
		}
	}
	if !foundBounds {
		t.Fatalf("expected VC-AORTE-BOUNDS for buf.slice(0..<8), got %+v", res)
	}
	if !foundEnsures {
		t.Fatalf("expected VC-ENSURES for result.len() == 8, got %+v", res)
	}
}

func TestM2Verify_StdMathCallerProofAndRefutation(t *testing.T) {
	t.Run("valid clampInt32 call and contract unfolding pass", func(t *testing.T) {
		src := `module app.mathok

import std.math.{clampInt32, absInt32}

pub fn boundedScore(x: Int32) -> Int32
    ensures result >= 0 && result <= 10
    ensures result == clampInt32(x: x, lo: 0, hi: 10)
{
    return clampInt32(x: x, lo: 0, hi: 10)
}

pub fn safeAbs(x: Int32) -> Int32
    requires x > -2147483648
    ensures result >= 0
{
    return absInt32(x)
}
`
		res := runSingleL2(t, src)
		if len(res) == 0 {
			t.Fatalf("expected VCs for mathok")
		}
		for _, r := range res {
			if r.Status != StatusVerified {
				t.Errorf("VC %s (%s): got %s, want verified (detail=%q)", r.ID, r.Kind, r.Status, r.Detail)
			}
		}
	})

	t.Run("inverted clampInt32 bounds refute VC-REQUIRES", func(t *testing.T) {
		src := `module app.mathbadclamp

import std.math.{clampInt32}

pub fn badClamp(x: Int32) -> Int32 {
    return clampInt32(x: x, lo: 10, hi: 5)
}
`
		res := runSingleL2(t, src)
		foundRefutedReq := false
		for _, r := range res {
			if r.Kind == string(vir.VCRequires) && r.Status == StatusRefuted {
				foundRefutedReq = true
			}
		}
		if !foundRefutedReq {
			t.Fatalf("expected refuted VC-REQUIRES for clampInt32(x, 10, 5), got %+v", res)
		}
	})

	t.Run("unguarded absInt32 refutes VC-REQUIRES", func(t *testing.T) {
		src := `module app.mathbadabs

import std.math.{absInt32}

pub fn badAbs(x: Int32) -> Int32 {
    return absInt32(x)
}
`
		res := runSingleL2(t, src)
		foundRefutedReq := false
		for _, r := range res {
			if r.Kind == string(vir.VCRequires) && r.Status == StatusRefuted {
				foundRefutedReq = true
			}
		}
		if !foundRefutedReq {
			t.Fatalf("expected refuted VC-REQUIRES for unguarded absInt32(x), got %+v", res)
		}
	})
}

func TestM2Verify_RandomMockLSPEnsures(t *testing.T) {
	t.Run("buggy ShortRandom impl is refuted by VC-LSP-ENSURES", func(t *testing.T) {
		src := `module app.shortrand

import std.random.{Random}

pub struct ShortRandom {}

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
`
		res := runSingleL2(t, src)
		foundLSPRefuted := false
		for _, r := range res {
			if r.Kind == string(vir.VCLSPEnsures) && r.Status == StatusRefuted {
				foundLSPRefuted = true
			}
		}
		if !foundLSPRefuted {
			t.Fatalf("expected ShortRandom.nextBytes to be refuted by VC-LSP-ENSURES, got %+v", res)
		}
	})

	t.Run("valid GoodRandom impl verifies cleanly under VC-LSP-ENSURES", func(t *testing.T) {
		src := `module app.goodrand

import std.random.{Random}

pub struct GoodRandom {}

impl Random for GoodRandom {
    fn nextInt32(self) -> Int32 {
        return 0
    }
    fn nextInt64(self) -> Int64 {
        return 0
    }
    fn nextBytes(self, length: Int32) -> Bytes {
        if length < 0 || length > 67108864 {
            return Bytes.new()
        }
        let mut out: Bytes = Bytes.new()
        let mut i: Int32 = 0
        while i < length
            invariant i >= 0 && i <= length
            invariant out.len() == i
            decreases length - i
        {
            out.push(0)
            i += 1
        }
        return out
    }
}
`
		res := runSingleL2(t, src)
		foundLSPVerified := false
		for _, r := range res {
			if r.Status != StatusVerified {
				t.Errorf("VC %s (%s): got %s, want verified (detail=%q)", r.ID, r.Kind, r.Status, r.Detail)
			}
			if r.Kind == string(vir.VCLSPEnsures) {
				foundLSPVerified = true
			}
		}
		if !foundLSPVerified {
			t.Fatalf("expected verified VC-LSP-ENSURES for GoodRandom.nextBytes, got %+v", res)
		}
	})
}

func TestM2Verify_DiffExcludesEmbeddedStd(t *testing.T) {
	baseDir := t.TempDir()
	headDir := t.TempDir()

	writeFile := func(dir, rel, content string) {
		full := filepath.Join(dir, rel)
		if err := os.MkdirAll(filepath.Dir(full), 0o755); err != nil {
			t.Fatalf("mkdir %s: %v", full, err)
		}
		if err := os.WriteFile(full, []byte(content), 0o644); err != nil {
			t.Fatalf("write %s: %v", full, err)
		}
	}

	manifest := `[package]
name = "diffstd"
version = "0.1.0"
edition = "2026"
`
	baseSrc := `module diffstd.service

import std.math.{clampInt32}
import std.random.{Random}

pub fn score(x: Int32) -> Int32
    ensures result >= 0 && result <= 10
{
    return clampInt32(x: x, lo: 0, hi: 10)
}

pub fn tokenLen() -> Int32 {
    return 8
}
`
	headSrc := `module diffstd.service

import std.math.{clampInt32}
import std.random.{Random}

pub fn score(x: Int32) -> Int32
    ensures result >= 0 && result <= 20
{
    return clampInt32(x: x, lo: 0, hi: 20)
}

pub fn tokenLen() -> Int32
    effects { Random }
{
    let b = Random.nextBytes(8)
    return b.len()
}
`
	writeFile(baseDir, "sheer.toml", manifest)
	writeFile(baseDir, "src/service.sheer", baseSrc)
	writeFile(headDir, "sheer.toml", manifest)
	writeFile(headDir, "src/service.sheer", headSrc)

	report, err := RunDiffPaths(context.Background(), baseDir, headDir, DiffOptions{
		Solver: DefaultSolverConfig(),
	})
	if err != nil {
		t.Fatalf("RunDiffPaths failed: %v", err)
	}
	if report == nil {
		t.Fatalf("RunDiffPaths returned nil report")
	}

	var foundEffectExpand, foundContractWeaken bool
	for _, f := range report.Findings {
		if strings.HasPrefix(f.Module, "std.") {
			t.Errorf("unexpected std.* finding in sheer diff: %+v", f)
		}
		if f.Module == "diffstd.service" && f.Symbol == "tokenLen" && f.Code == CodeDiffP0EffectExpand {
			foundEffectExpand = true
		}
		if f.Module == "diffstd.service" && f.Symbol == "score" && f.Code == CodeDiffP0ContractWeaken {
			foundContractWeaken = true
		}
	}
	if !foundEffectExpand {
		t.Errorf("expected %s for diffstd.service.tokenLen adding effects { Random }; findings=%+v", CodeDiffP0EffectExpand, report.Findings)
	}
	if !foundContractWeaken {
		t.Errorf("expected %s for diffstd.service.score weakening ensures; findings=%+v", CodeDiffP0ContractWeaken, report.Findings)
	}

	// Self-diff with std.* imports must produce 0 findings.
	selfRep, err := RunDiffPaths(context.Background(), baseDir, baseDir, DiffOptions{
		Solver: DefaultSolverConfig(),
	})
	if err != nil {
		t.Fatalf("self RunDiffPaths failed: %v", err)
	}
	if len(selfRep.Findings) != 0 {
		t.Fatalf("expected 0 findings on self-diff with std.* imports, got %+v", selfRep.Findings)
	}
}

func TestM2Verify_LowerStdModuleRejectsNonEmbedded(t *testing.T) {
	file, diags := cst.Parse("user.sheer", "module app.user\npub fn f() -> Int32 { return 1 }\n")
	if cst.HasErrors(diags) {
		t.Fatalf("parse failed: %+v", diags)
	}
	prog := sir.CheckFiles(nil, []*sir.FileInput{{RelPath: "user.sheer", File: file}}, sir.CheckOptions{})
	if cst.HasErrors(prog.Diagnostics) {
		t.Fatalf("SIR failed: %+v", prog.Diagnostics)
	}
	vp := vir.LowerStdModule(prog, prog.Modules[0], vir.LowerOptions{})
	if !cst.HasErrors(vp.Diagnostics) {
		t.Fatalf("expected LowerStdModule to reject non-embedded module with error diagnostic")
	}
}

func TestM2Verify_EnsuresImpliesFalseCaughtByVacuity(t *testing.T) {
	t.Run("effect op with P implies false is refuted by VC-VACUITY", func(t *testing.T) {
		src := `module app.vacuous_implies

pub effect VacuousEffect {
    fn bad(length: Int32) -> Bytes
        ensures (length >= 0 && length <= 67108864) implies false
}
`
		res := runSingleL2(t, src)
		foundRefutedVacuity := false
		for _, r := range res {
			if r.Kind == string(vir.VCVacuity) && r.Status == StatusRefuted {
				foundRefutedVacuity = true
			}
		}
		if !foundRefutedVacuity {
			t.Fatalf("expected refuted VC-VACUITY for `ensures (length >= 0 && length <= 67108864) implies false`, got %+v", res)
		}
	})

	t.Run("effect op with satisfiable P implies Q passes all VC-VACUITY checks", func(t *testing.T) {
		src := `module app.valid_implies

pub effect ValidEffect {
    fn good(length: Int32) -> Bytes
        ensures (length >= 0 && length <= 67108864) implies result.len() == length
}
`
		res := runSingleL2(t, src)
		vacVerified := 0
		for _, r := range res {
			if r.Status != StatusVerified {
				t.Errorf("VC %s (%s): got %s, want verified (detail=%q)", r.ID, r.Kind, r.Status, r.Detail)
			}
			if r.Kind == string(vir.VCVacuity) {
				vacVerified++
			}
		}
		if vacVerified < 2 {
			t.Fatalf("expected >= 2 verified VC-VACUITY obligations (overall + implication), got %d (%+v)", vacVerified, res)
		}
	})
}
