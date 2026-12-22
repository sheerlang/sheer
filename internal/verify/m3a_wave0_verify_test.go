package verify

import (
	"context"
	"encoding/json"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/sir"
	"github.com/sheerlang/sheer/internal/stdembed"
	"github.com/sheerlang/sheer/internal/vir"
)

func TestM3AWave0_StdDependencyMonotonicity(t *testing.T) {
	t.Run("catches l2_proved importing l2_algo_checked module", func(t *testing.T) {
		provedMod := sir.NewModule("std.proved", "std", "<std:std/proved.sheer>", "")
		provedMod.Imports = []*sir.ImportBinding{
			{
				LocalName:    "parseInt",
				SourceModule: "std.algo",
				SourceName:   "parseInt",
				Span:         cst.Span{Start: cst.Pos{Line: 3, Column: 1}, End: cst.Pos{Line: 3, Column: 25}},
			},
		}
		algoMod := sir.NewModule("std.algo", "std", "<std:std/algo.sheer>", "")
		prog := sir.NewProgram(nil)
		prog.StdModules = []*sir.Module{algoMod, provedMod}

		manifest := &stdembed.VerifyManifest{
			Schema:      stdembed.ExpectedManifestSchema,
			SpecVersion: "0.0.3",
			Modules: []stdembed.ModuleVerifySpec{
				{Module: "std.algo", File: "std/algo.sheer", VerifyLevel: stdembed.VerifyLevelL2AlgoChecked, Rationale: "algo"},
				{Module: "std.proved", File: "std/proved.sheer", VerifyLevel: stdembed.VerifyLevelL2Proved},
			},
		}

		diags := checkStdDependencyMonotonicity(prog, manifest)
		if len(diags) != 1 {
			t.Fatalf("expected 1 SHR-STD-MANIFEST-004 diagnostic, got %d: %+v", len(diags), diags)
		}
		if diags[0].Code != "SHR-STD-MANIFEST-004" {
			t.Errorf("diagnostic code = %q, want SHR-STD-MANIFEST-004", diags[0].Code)
		}
		wantMsg := "l2_proved module std.proved must not depend on l2_algo_checked module std.algo"
		if diags[0].Message != wantMsg {
			t.Errorf("diagnostic message = %q, want %q", diags[0].Message, wantMsg)
		}
	})

	t.Run("catches l2_proved importing or calling l2_runtime_checked module", func(t *testing.T) {
		file, parseDiags := cst.Parse("<std:std/proved.sheer>", `module std.proved

pub fn bad() -> Int32 {
    return helper()
}
`)
		if cst.HasErrors(parseDiags) {
			t.Fatalf("parse failed: %+v", parseDiags)
		}
		var callExpr *cst.CallExpr
		provedMod := sir.NewModule("std.proved", "std", "<std:std/proved.sheer>", "")
		provedMod.File = file
		walkModuleExprs(provedMod, func(e cst.Expr) {
			if ce, ok := e.(*cst.CallExpr); ok && callExpr == nil {
				callExpr = ce
			}
		})
		if callExpr == nil {
			t.Fatalf("expected a CallExpr in synthetic std.proved")
		}

		rtMod := sir.NewModule("std.rt", "std", "<std:std/rt.sheer>", "")
		prog := sir.NewProgram(nil)
		prog.StdModules = []*sir.Module{provedMod, rtMod}
		prog.CallTargets[callExpr] = &sir.CallResolution{
			Kind:   sir.CallFn,
			Module: "std.rt",
			Name:   "helper",
		}

		manifest := &stdembed.VerifyManifest{
			Schema:      stdembed.ExpectedManifestSchema,
			SpecVersion: "0.0.3",
			Modules: []stdembed.ModuleVerifySpec{
				{Module: "std.proved", File: "std/proved.sheer", VerifyLevel: stdembed.VerifyLevelL2Proved},
				{Module: "std.rt", File: "std/rt.sheer", VerifyLevel: stdembed.VerifyLevelL2RuntimeChecked, Rationale: "host"},
			},
		}

		diags := checkStdDependencyMonotonicity(prog, manifest)
		if len(diags) != 1 {
			t.Fatalf("expected 1 SHR-STD-MANIFEST-004 diagnostic, got %d: %+v", len(diags), diags)
		}
		if diags[0].Code != "SHR-STD-MANIFEST-004" {
			t.Errorf("diagnostic code = %q, want SHR-STD-MANIFEST-004", diags[0].Code)
		}
		wantMsg := "l2_proved module std.proved must not depend on l2_runtime_checked module std.rt"
		if diags[0].Message != wantMsg {
			t.Errorf("diagnostic message = %q, want %q", diags[0].Message, wantMsg)
		}
	})

	t.Run("catches l2_proved referencing l2_algo_checked via ResolvedRefs", func(t *testing.T) {
		file, parseDiags := cst.Parse("<std:std/proved.sheer>", `module std.proved

pub fn bad() -> Int32 {
    return LIMIT
}
`)
		if cst.HasErrors(parseDiags) {
			t.Fatalf("parse failed: %+v", parseDiags)
		}
		var identExpr *cst.IdentExpr
		provedMod := sir.NewModule("std.proved", "std", "<std:std/proved.sheer>", "")
		provedMod.File = file
		walkModuleExprs(provedMod, func(e cst.Expr) {
			if id, ok := e.(*cst.IdentExpr); ok && id.Name == "LIMIT" {
				identExpr = id
			}
		})
		if identExpr == nil {
			t.Fatalf("expected IdentExpr LIMIT")
		}

		algoMod := sir.NewModule("std.algo", "std", "<std:std/algo.sheer>", "")
		prog := sir.NewProgram(nil)
		prog.StdModules = []*sir.Module{algoMod, provedMod}
		prog.ResolvedRefs[identExpr] = &sir.ResolvedRef{
			Kind:   sir.RefConst,
			Module: "std.algo",
			Name:   "LIMIT",
		}

		manifest := &stdembed.VerifyManifest{
			Schema:      stdembed.ExpectedManifestSchema,
			SpecVersion: "0.0.3",
			Modules: []stdembed.ModuleVerifySpec{
				{Module: "std.algo", File: "std/algo.sheer", VerifyLevel: stdembed.VerifyLevelL2AlgoChecked, Rationale: "algo"},
				{Module: "std.proved", File: "std/proved.sheer", VerifyLevel: stdembed.VerifyLevelL2Proved},
			},
		}

		diags := checkStdDependencyMonotonicity(prog, manifest)
		if len(diags) != 1 || diags[0].Code != "SHR-STD-MANIFEST-004" {
			t.Fatalf("expected 1 SHR-STD-MANIFEST-004 diagnostic, got %+v", diags)
		}
	})

	t.Run("allows l2_proved -> l2_proved and l2_algo_checked -> l2_runtime_checked", func(t *testing.T) {
		provedA := sir.NewModule("std.proved.a", "std", "<std:std/proved/a.sheer>", "")
		provedA.Imports = []*sir.ImportBinding{{LocalName: "x", SourceModule: "std.proved.b", SourceName: "x"}}
		provedB := sir.NewModule("std.proved.b", "std", "<std:std/proved/b.sheer>", "")
		algo := sir.NewModule("std.algo", "std", "<std:std/algo.sheer>", "")
		algo.Imports = []*sir.ImportBinding{{LocalName: "Clock", SourceModule: "std.rt", SourceName: "Clock"}}
		rt := sir.NewModule("std.rt", "std", "<std:std/rt.sheer>", "")

		prog := sir.NewProgram(nil)
		prog.StdModules = []*sir.Module{algo, provedA, provedB, rt}

		manifest := &stdembed.VerifyManifest{
			Schema:      stdembed.ExpectedManifestSchema,
			SpecVersion: "0.0.3",
			Modules: []stdembed.ModuleVerifySpec{
				{Module: "std.algo", File: "std/algo.sheer", VerifyLevel: stdembed.VerifyLevelL2AlgoChecked, Rationale: "algo"},
				{Module: "std.proved.a", File: "std/proved/a.sheer", VerifyLevel: stdembed.VerifyLevelL2Proved},
				{Module: "std.proved.b", File: "std/proved/b.sheer", VerifyLevel: stdembed.VerifyLevelL2Proved},
				{Module: "std.rt", File: "std/rt.sheer", VerifyLevel: stdembed.VerifyLevelL2RuntimeChecked, Rationale: "host"},
			},
		}

		diags := checkStdDependencyMonotonicity(prog, manifest)
		if len(diags) != 0 {
			t.Fatalf("expected 0 SHR-STD-MANIFEST-004 diagnostics, got %+v", diags)
		}
	})
}

func TestM3AWave0_TrustedStdContractsDisclosure(t *testing.T) {
	ctx := context.Background()

	t.Run("user caller of Random.nextBytes populates TrustedStdContracts", func(t *testing.T) {
		src := `module app.randtrust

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
		file, diags := cst.Parse("randtrust.sheer", src)
		if cst.HasErrors(diags) {
			t.Fatalf("parse failed: %+v", diags)
		}
		report, err := VerifyFiles(ctx, []*sir.FileInput{{RelPath: "randtrust.sheer", File: file}}, VerifyOptions{
			Solver: DefaultSolverConfig(),
		})
		if err != nil {
			t.Fatalf("VerifyFiles failed: %v", err)
		}
		if !report.Passed {
			t.Fatalf("expected Passed=true, got false:\n%s", FormatVerifyReportText(report))
		}
		want := []string{"std.random.Random.nextBytes"}
		if !slices.Equal(report.TrustedStdContracts, want) {
			t.Fatalf("TrustedStdContracts = %v, want %v", report.TrustedStdContracts, want)
		}

		text := FormatVerifyReportText(report)
		if !strings.Contains(text, "Trusted std.* contracts assumed:") || !strings.Contains(text, "std.random.Random.nextBytes") {
			t.Errorf("FormatVerifyReportText missing trusted contracts section:\n%s", text)
		}

		rawJSON, err := RenderVerifyReportJSON(report)
		if err != nil {
			t.Fatalf("RenderVerifyReportJSON failed: %v", err)
		}
		var decoded VerifyReport
		if err := json.Unmarshal(rawJSON, &decoded); err != nil {
			t.Fatalf("JSON unmarshal failed: %v", err)
		}
		if !slices.Equal(decoded.TrustedStdContracts, want) {
			t.Errorf("JSON TrustedStdContracts = %v, want %v", decoded.TrustedStdContracts, want)
		}
	})

	t.Run("pure user caller of l2_proved std.math leaves TrustedStdContracts empty", func(t *testing.T) {
		src := `module app.mathtrust

import std.math.{clampInt32}

pub fn boundedScore(x: Int32) -> Int32
    ensures result >= 0 && result <= 10
{
    return clampInt32(x: x, lo: 0, hi: 10)
}
`
		file, diags := cst.Parse("mathtrust.sheer", src)
		if cst.HasErrors(diags) {
			t.Fatalf("parse failed: %+v", diags)
		}
		report, err := VerifyFiles(ctx, []*sir.FileInput{{RelPath: "mathtrust.sheer", File: file}}, VerifyOptions{
			Solver: DefaultSolverConfig(),
		})
		if err != nil {
			t.Fatalf("VerifyFiles failed: %v", err)
		}
		if !report.Passed {
			t.Fatalf("expected Passed=true, got false:\n%s", FormatVerifyReportText(report))
		}
		if len(report.TrustedStdContracts) != 0 {
			t.Fatalf("expected empty TrustedStdContracts for l2_proved std.math caller, got %v", report.TrustedStdContracts)
		}

		text := FormatVerifyReportText(report)
		if strings.Contains(text, "Trusted std.* contracts assumed:") {
			t.Errorf("unexpected trusted contracts section in text output:\n%s", text)
		}

		rawJSON, err := RenderVerifyReportJSON(report)
		if err != nil {
			t.Fatalf("RenderVerifyReportJSON failed: %v", err)
		}
		if strings.Contains(string(rawJSON), "trustedStdContracts") {
			t.Errorf("expected trustedStdContracts to be omitted from JSON when empty, got:\n%s", string(rawJSON))
		}
	})

	t.Run("caller of l2_runtime_checked op without ensures leaves TrustedStdContracts empty", func(t *testing.T) {
		src := `module app.randnoens

import std.random.{Random}

pub fn roll() -> Int32
    effects { Random }
{
    return Random.nextInt32()
}
`
		file, diags := cst.Parse("randnoens.sheer", src)
		if cst.HasErrors(diags) {
			t.Fatalf("parse failed: %+v", diags)
		}
		prog := sir.CheckFiles(nil, []*sir.FileInput{{RelPath: "randnoens.sheer", File: file}}, sir.CheckOptions{})
		if cst.HasErrors(prog.Diagnostics) {
			t.Fatalf("SIR check failed: %+v", prog.Diagnostics)
		}
		trusted := CollectTrustedStdContracts(prog, vir.LowerOptions{})
		if len(trusted) != 0 {
			t.Fatalf("expected empty TrustedStdContracts for Random.nextInt32() (no ensures), got %v", trusted)
		}
	})

	t.Run("caller of l2_algo_checked function with ensures is disclosed", func(t *testing.T) {
		src := `module app.algotrust

import std.math.{clampInt32}

pub fn boundedScore(x: Int32) -> Int32 {
    return clampInt32(x: x, lo: 0, hi: 10)
}
`
		file, diags := cst.Parse("algotrust.sheer", src)
		if cst.HasErrors(diags) {
			t.Fatalf("parse failed: %+v", diags)
		}
		prog := sir.CheckFiles(nil, []*sir.FileInput{{RelPath: "algotrust.sheer", File: file}}, sir.CheckOptions{})
		if cst.HasErrors(prog.Diagnostics) {
			t.Fatalf("SIR check failed: %+v", prog.Diagnostics)
		}

		synthManifest := &stdembed.VerifyManifest{
			Schema:      stdembed.ExpectedManifestSchema,
			SpecVersion: "0.0.3",
			Modules: []stdembed.ModuleVerifySpec{
				{
					Module:      "std.math",
					File:        "std/math.sheer",
					VerifyLevel: stdembed.VerifyLevelL2AlgoChecked,
					Rationale:   "synthetic algo check",
				},
			},
		}
		trusted := collectTrustedStdContractsWithManifest(prog, vir.LowerOptions{}, synthManifest)
		want := []string{"std.math.clampInt32"}
		if !slices.Equal(trusted, want) {
			t.Fatalf("TrustedStdContracts = %v, want %v", trusted, want)
		}
	})
}

func TestM3AWave0_VerifyLevelL2AlgoCheckedPipeline(t *testing.T) {
	ctx := context.Background()
	realManifest, err := stdembed.LoadVerifyManifest()
	if err != nil {
		t.Fatalf("LoadVerifyManifest failed: %v", err)
	}
	prog := sir.CheckFiles(nil, nil, sir.CheckOptions{})
	if cst.HasErrors(prog.Diagnostics) {
		t.Fatalf("embedded std SIR failed: %+v", prog.Diagnostics)
	}

	t.Run("pure module classified as l2_algo_checked reports l2_algo_checked never verified", func(t *testing.T) {
		cloned := &stdembed.VerifyManifest{
			Schema:      realManifest.Schema,
			SpecVersion: realManifest.SpecVersion,
			Modules:     slices.Clone(realManifest.Modules),
		}
		for i := range cloned.Modules {
			if cloned.Modules[i].Module == "std.math" {
				cloned.Modules[i].VerifyLevel = stdembed.VerifyLevelL2AlgoChecked
				cloned.Modules[i].Rationale = "synthetic wave0 l2_algo_checked test"
			}
		}

		rep, err := verifyEmbeddedStdWith(ctx, Options{Solver: DefaultSolverConfig()}, prog, cloned, time.Now())
		if err != nil {
			t.Fatalf("verifyEmbeddedStdWith failed: %v", err)
		}
		if !rep.Passed {
			t.Fatalf("expected Passed=true for synthetic l2_algo_checked std.math:\n%s", FormatVerifyReportText(rep))
		}
		if rep.StdVerification.AlgoCheckedModules < 1 {
			t.Fatalf("expected AlgoCheckedModules >= 1, got %d", rep.StdVerification.AlgoCheckedModules)
		}
		foundMath := false
		for _, m := range rep.StdVerification.Modules {
			if m.Module == "std.math" {
				foundMath = true
				if m.Status != StdVerifyAlgoChecked {
					t.Fatalf("std.math status = %q, want %q (must NEVER be verified)", m.Status, StdVerifyAlgoChecked)
				}
			}
		}
		if !foundMath {
			t.Fatalf("std.math missing from report")
		}
		text := FormatVerifyReportText(rep)
		if !strings.Contains(text, "l2_algo_checked") {
			t.Errorf("summary text missing l2_algo_checked count:\n%s", text)
		}
	})

	t.Run("host-op module classified as l2_algo_checked fails closed with SHR-STD-MANIFEST-002", func(t *testing.T) {
		cloned := &stdembed.VerifyManifest{
			Schema:      realManifest.Schema,
			SpecVersion: realManifest.SpecVersion,
			Modules:     slices.Clone(realManifest.Modules),
		}
		for i := range cloned.Modules {
			if cloned.Modules[i].Module == "std.random" {
				cloned.Modules[i].VerifyLevel = stdembed.VerifyLevelL2AlgoChecked
				cloned.Modules[i].Rationale = "invalid: has host ops"
			}
		}

		rep, err := verifyEmbeddedStdWith(ctx, Options{Solver: DefaultSolverConfig()}, prog, cloned, time.Now())
		if err != nil {
			t.Fatalf("verifyEmbeddedStdWith failed: %v", err)
		}
		if rep.Passed {
			t.Fatalf("expected Passed=false when host-op module std.random is marked l2_algo_checked")
		}
		foundCode := false
		for _, d := range rep.Diagnostics {
			if d.Code == "SHR-STD-MANIFEST-002" && strings.Contains(d.Message, "std.random") {
				foundCode = true
			}
		}
		if !foundCode {
			t.Fatalf("expected SHR-STD-MANIFEST-002 for std.random, got diagnostics: %+v", rep.Diagnostics)
		}
	})
}
