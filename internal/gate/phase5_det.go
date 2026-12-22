package gate

import (
	"bytes"
	"context"
	"encoding/json"
	"fmt"
	"slices"
	"strings"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/pkg"
	"github.com/sheerlang/sheer/internal/sir"
	"github.com/sheerlang/sheer/internal/spec"
	"github.com/sheerlang/sheer/internal/verify"
	"github.com/sheerlang/sheer/internal/vir"
)

// CheckPhase5Determinism runs all Phase 5 pure-Go anti-drift & determinism
// gates against repoRoot (zero external SMT solver dependency):
//   - SHR-GATE-SPEC-001..002: SpecGraph extraction, @sensitive leak gate,
//     valid JSON, LF-only endings, and double-run byte determinism.
//   - SHR-GATE-VIR-001..002: VIR lowering, TLA+ export, zero VIR errors,
//     LF-only endings, and double-run byte determinism.
//   - SHR-GATE-VERIFY-001: Pure-Go L3 explicit-state model checking of actors,
//     zero L3Refuted/L3DegradedCancelled outcomes, and double-run determinism.
func CheckPhase5Determinism(repoRoot string) []Violation {
	prog, _, err := pkg.CheckDir(repoRoot, pkg.LoadOptions{})
	if err != nil || prog == nil || cst.HasErrors(prog.Diagnostics) {
		// CheckSheerSamples reports SIR and manifest errors; return cleanly.
		return nil
	}
	return checkPhase5DeterminismProgram(prog)
}

func checkPhase5DeterminismProgram(prog *sir.Program) []Violation {
	var vs []Violation
	vs = append(vs, checkSpecDeterminism(prog)...)
	virProg1, virProg2, virVs := checkVIRAndTLADeterminism(prog)
	vs = append(vs, virVs...)
	vs = append(vs, checkL3Determinism(prog, virProg1, virProg2)...)
	return vs
}

func checkSpecDeterminism(prog *sir.Program) []Violation {
	var vs []Violation

	g1, diags1 := spec.Extract(prog, spec.ExtractOptions{})
	if g1 == nil || g1.Schema != spec.SchemaVersion {
		gotSchema := ""
		if g1 != nil {
			gotSchema = g1.Schema
		}
		vs = append(vs, Violation{
			Code:    "SHR-GATE-SPEC-001",
			Check:   "phase5-spec",
			File:    "specgraph.json",
			Message: fmt.Sprintf("unexpected SpecGraph schemaVersion %q (expected %q)", gotSchema, spec.SchemaVersion),
		})
	}
	for _, d := range diags1 {
		if d.Severity != cst.SeverityError {
			continue
		}
		vs = append(vs, Violation{
			Code:    "SHR-GATE-SPEC-001",
			Check:   "phase5-spec",
			File:    d.File,
			Line:    d.Span.Start.Line,
			Message: fmt.Sprintf("spec.Extract diagnostic [%s]: %s", d.Code, d.Message),
		})
	}

	json1, err1 := spec.RenderJSON(g1)
	if err1 != nil {
		vs = append(vs, Violation{
			Code:    "SHR-GATE-SPEC-001",
			Check:   "phase5-spec",
			File:    "specgraph.json",
			Message: fmt.Sprintf("spec.RenderJSON failed: %v", err1),
		})
		return vs
	}
	md1 := spec.RenderMarkdown(g1)

	g2, diags2 := spec.Extract(prog, spec.ExtractOptions{})
	json2, err2 := spec.RenderJSON(g2)
	if err2 != nil {
		vs = append(vs, Violation{
			Code:    "SHR-GATE-SPEC-001",
			Check:   "phase5-spec",
			File:    "specgraph.json",
			Message: fmt.Sprintf("second spec.RenderJSON failed: %v", err2),
		})
		return vs
	}
	md2 := spec.RenderMarkdown(g2)

	if len(diags1) != len(diags2) {
		vs = append(vs, Violation{
			Code:    "SHR-GATE-SPEC-002",
			Check:   "phase5-spec",
			File:    "specgraph.json",
			Message: fmt.Sprintf("non-deterministic spec.Extract diagnostic count across runs: run1=%d, run2=%d", len(diags1), len(diags2)),
		})
	}

	vs = append(vs, checkSpecOutputs(json1, json2, md1, md2)...)
	return vs
}

func checkSpecOutputs(json1, json2 []byte, md1, md2 string) []Violation {
	var vs []Violation

	if !json.Valid(json1) {
		vs = append(vs, Violation{
			Code:    "SHR-GATE-SPEC-001",
			Check:   "phase5-spec",
			File:    "specgraph.json",
			Message: "spec.RenderJSON output is not valid JSON",
		})
	}
	if bytes.Contains(json1, []byte("\r")) {
		vs = append(vs, Violation{
			Code:    "SHR-GATE-SPEC-001",
			Check:   "phase5-spec",
			File:    "specgraph.json",
			Message: `spec.RenderJSON output contains CR (\r); emitted JSON must use LF-only line endings`,
		})
	}
	if strings.Contains(md1, "\r") {
		vs = append(vs, Violation{
			Code:    "SHR-GATE-SPEC-001",
			Check:   "phase5-spec",
			File:    "spec.md",
			Message: `spec.RenderMarkdown output contains CR (\r); emitted Markdown must use LF-only line endings`,
		})
	}

	if !bytes.Equal(json1, json2) {
		vs = append(vs, Violation{
			Code:    "SHR-GATE-SPEC-002",
			Check:   "phase5-spec",
			File:    "specgraph.json",
			Message: "non-deterministic SpecGraph JSON output across two independent spec.Extract + spec.RenderJSON runs",
		})
	}
	if md1 != md2 {
		vs = append(vs, Violation{
			Code:    "SHR-GATE-SPEC-002",
			Check:   "phase5-spec",
			File:    "spec.md",
			Message: "non-deterministic Markdown output across two independent spec.Extract + spec.RenderMarkdown runs",
		})
	}

	return vs
}

func checkVIRAndTLADeterminism(prog *sir.Program) (*vir.Program, *vir.Program, []Violation) {
	vir1 := vir.Lower(prog, vir.LowerOptions{})
	vir2 := vir.Lower(prog, vir.LowerOptions{})
	tla1 := verify.RenderTLA(vir1)
	tla2 := verify.RenderTLA(vir2)
	return vir1, vir2, checkVIRAndTLAOutputs(vir1, vir2, tla1, tla2)
}

func checkVIRAndTLAOutputs(vir1, vir2 *vir.Program, tla1, tla2 []verify.TLAExportFile) []Violation {
	var vs []Violation

	if vir1 == nil {
		return []Violation{{
			Code:    "SHR-GATE-VIR-001",
			Check:   "phase5-vir",
			File:    "vir",
			Message: "vir.Lower returned nil program",
		}}
	}
	if vir2 == nil {
		return []Violation{{
			Code:    "SHR-GATE-VIR-001",
			Check:   "phase5-vir",
			File:    "vir",
			Message: "second vir.Lower returned nil program",
		}}
	}

	for _, d := range vir1.Diagnostics {
		if d.Severity != cst.SeverityError {
			continue
		}
		vs = append(vs, Violation{
			Code:    "SHR-GATE-VIR-001",
			Check:   "phase5-vir",
			File:    d.File,
			Line:    d.Span.Start.Line,
			Message: fmt.Sprintf("vir.Lower diagnostic [%s]: %s", d.Code, d.Message),
		})
	}

	for i, line := range vir1.Preamble {
		if strings.Contains(line, "\r") {
			vs = append(vs, Violation{
				Code:    "SHR-GATE-VIR-001",
				Check:   "phase5-vir",
				File:    fmt.Sprintf("vir:preamble[%d]", i),
				Message: `VIR preamble contains CR (\r); SMT-LIB2 output must use LF-only line endings`,
			})
			break
		}
	}

	for _, vc := range vir1.VCs {
		if vc == nil {
			continue
		}
		if strings.Contains(vc.Script, "\r") {
			vs = append(vs, Violation{
				Code:    "SHR-GATE-VIR-001",
				Check:   "phase5-vir",
				File:    vc.ID,
				Message: `VIR VC script contains CR (\r); SMT-LIB2 output must use LF-only line endings`,
			})
		}
		if strings.Contains(vc.CappedRetryScript, "\r") {
			vs = append(vs, Violation{
				Code:    "SHR-GATE-VIR-001",
				Check:   "phase5-vir",
				File:    vc.ID,
				Message: `VIR VC capped retry script contains CR (\r); SMT-LIB2 output must use LF-only line endings`,
			})
		}
	}

	for _, f := range tla1 {
		if strings.Contains(f.Content, "\r") {
			vs = append(vs, Violation{
				Code:    "SHR-GATE-VIR-001",
				Check:   "phase5-vir",
				File:    f.FileName,
				Message: `rendered TLA+ file contains CR (\r); TLA+ output must use LF-only line endings`,
			})
		}
	}

	if !slices.Equal(vir1.Preamble, vir2.Preamble) {
		vs = append(vs, Violation{
			Code:    "SHR-GATE-VIR-002",
			Check:   "phase5-vir",
			File:    "vir:preamble",
			Message: "non-deterministic SMT-LIB2 preamble across two independent vir.Lower runs",
		})
	}

	if len(vir1.VCs) != len(vir2.VCs) {
		vs = append(vs, Violation{
			Code:    "SHR-GATE-VIR-002",
			Check:   "phase5-vir",
			File:    "vir:vcs",
			Message: fmt.Sprintf("non-deterministic VC count across runs: run1=%d, run2=%d", len(vir1.VCs), len(vir2.VCs)),
		})
	} else {
		for i := range vir1.VCs {
			vc1, vc2 := vir1.VCs[i], vir2.VCs[i]
			if vc1 == nil || vc2 == nil {
				if vc1 != vc2 {
					vs = append(vs, Violation{
						Code:    "SHR-GATE-VIR-002",
						Check:   "phase5-vir",
						File:    fmt.Sprintf("vir:vc[%d]", i),
						Message: "non-deterministic nil VC entry across runs",
					})
				}
				continue
			}
			if vc1.ID != vc2.ID || vc1.Kind != vc2.Kind || vc1.Polarity != vc2.Polarity {
				vs = append(vs, Violation{
					Code:    "SHR-GATE-VIR-002",
					Check:   "phase5-vir",
					File:    vc1.ID,
					Message: fmt.Sprintf("non-deterministic VC metadata at index %d: run1=(%s,%s,%s), run2=(%s,%s,%s)", i, vc1.ID, vc1.Kind, vc1.Polarity, vc2.ID, vc2.Kind, vc2.Polarity),
				})
				continue
			}
			if vc1.Script != vc2.Script {
				vs = append(vs, Violation{
					Code:    "SHR-GATE-VIR-002",
					Check:   "phase5-vir",
					File:    vc1.ID,
					Message: "non-deterministic VC SMT-LIB2 script across two independent vir.Lower runs",
				})
			}
			if vc1.CappedRetryScript != vc2.CappedRetryScript {
				vs = append(vs, Violation{
					Code:    "SHR-GATE-VIR-002",
					Check:   "phase5-vir",
					File:    vc1.ID,
					Message: "non-deterministic VC capped retry SMT-LIB2 script across two independent vir.Lower runs",
				})
			}
		}
	}

	if len(tla1) != len(tla2) {
		vs = append(vs, Violation{
			Code:    "SHR-GATE-VIR-002",
			Check:   "phase5-vir",
			File:    "tla",
			Message: fmt.Sprintf("non-deterministic TLA+ file count across runs: run1=%d, run2=%d", len(tla1), len(tla2)),
		})
	} else {
		for i := range tla1 {
			f1, f2 := tla1[i], tla2[i]
			if f1.FileName != f2.FileName {
				vs = append(vs, Violation{
					Code:    "SHR-GATE-VIR-002",
					Check:   "phase5-vir",
					File:    f1.FileName,
					Message: fmt.Sprintf("non-deterministic TLA+ filename at index %d: run1=%q, run2=%q", i, f1.FileName, f2.FileName),
				})
				continue
			}
			if f1.Content != f2.Content {
				vs = append(vs, Violation{
					Code:    "SHR-GATE-VIR-002",
					Check:   "phase5-vir",
					File:    f1.FileName,
					Message: "non-deterministic TLA+ file content across two independent verify.RenderTLA runs",
				})
			}
		}
	}

	return vs
}

func checkL3Determinism(prog *sir.Program, vir1, vir2 *vir.Program) []Violation {
	if vir1 == nil || vir2 == nil {
		return nil
	}

	opts := verify.DefaultL3Options()
	res1, err1 := verify.RunL3(context.Background(), prog, vir1, opts)
	if err1 != nil {
		return []Violation{{
			Code:    "SHR-GATE-VERIFY-001",
			Check:   "phase5-verify",
			File:    "l3",
			Message: fmt.Sprintf("verify.RunL3 failed: %v", err1),
		}}
	}

	res2, err2 := verify.RunL3(context.Background(), prog, vir2, opts)
	if err2 != nil {
		return []Violation{{
			Code:    "SHR-GATE-VERIFY-001",
			Check:   "phase5-verify",
			File:    "l3",
			Message: fmt.Sprintf("second verify.RunL3 failed: %v", err2),
		}}
	}

	return checkL3Results(len(vir1.Actors), res1, res2)
}

func checkL3Results(actorCount int, res1, res2 []verify.L3ActorResult) []Violation {
	var vs []Violation

	if actorCount > 0 && len(res1) == 0 {
		vs = append(vs, Violation{
			Code:    "SHR-GATE-VERIFY-001",
			Check:   "phase5-verify",
			File:    "l3",
			Message: fmt.Sprintf("verify.RunL3 checked 0 actors when %d actor(s) exist in VIR program", actorCount),
		})
	}

	for _, r := range res1 {
		if r.Status == verify.L3Refuted || r.Status == verify.L3DegradedCancelled {
			vs = append(vs, Violation{
				Code:    "SHR-GATE-VERIFY-001",
				Check:   "phase5-verify",
				File:    r.File,
				Line:    r.Span.Start.Line,
				Message: fmt.Sprintf("L3 actor %s.%s failed with status %q: %s", r.Module, r.Actor, r.Status, r.Detail),
			})
		}
	}

	if len(res1) != len(res2) {
		vs = append(vs, Violation{
			Code:    "SHR-GATE-VERIFY-001",
			Check:   "phase5-verify",
			File:    "l3",
			Message: fmt.Sprintf("non-deterministic L3 actor result count across runs: run1=%d, run2=%d", len(res1), len(res2)),
		})
		return vs
	}

	for i := range res1 {
		a, b := res1[i], res2[i]
		if a.Module != b.Module || a.Actor != b.Actor {
			vs = append(vs, Violation{
				Code:    "SHR-GATE-VERIFY-001",
				Check:   "phase5-verify",
				File:    a.File,
				Line:    a.Span.Start.Line,
				Message: fmt.Sprintf("non-deterministic L3 actor order at index %d: run1=%s.%s, run2=%s.%s", i, a.Module, a.Actor, b.Module, b.Actor),
			})
			continue
		}
		if a.Status != b.Status || a.StatesExplored != b.StatesExplored || a.MaxDepthSeen != b.MaxDepthSeen || a.Detail != b.Detail {
			vs = append(vs, Violation{
				Code:    "SHR-GATE-VERIFY-001",
				Check:   "phase5-verify",
				File:    a.File,
				Line:    a.Span.Start.Line,
				Message: fmt.Sprintf(
					"non-deterministic L3 exploration for %s.%s: run1=(status=%s,states=%d,depth=%d), run2=(status=%s,states=%d,depth=%d)",
					a.Module, a.Actor, a.Status, a.StatesExplored, a.MaxDepthSeen, b.Status, b.StatesExplored, b.MaxDepthSeen,
				),
			})
		}
		if !l3SkippedMethodsEqual(a.SkippedMethods, b.SkippedMethods) {
			vs = append(vs, Violation{
				Code:    "SHR-GATE-VERIFY-001",
				Check:   "phase5-verify",
				File:    a.File,
				Line:    a.Span.Start.Line,
				Message: fmt.Sprintf("non-deterministic L3 skipped methods for %s.%s across runs", a.Module, a.Actor),
			})
		}
	}

	return vs
}

func l3SkippedMethodsEqual(a, b []verify.L3SkippedMethod) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i].Method != b[i].Method || a[i].Reason != b[i].Reason {
			return false
		}
	}
	return true
}
