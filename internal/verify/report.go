package verify

import (
	"bytes"
	"encoding/json"
	"fmt"
	"strings"

	"github.com/sheerlang/sheer/internal/cst"
)

// AssembleVerifyReport combines L2 SMT results, L3 Pure-Go actor model-checking
// results, and static VIR diagnostics into a fail-closed VerifyReport.
//
// Exact fail-closed exit rule:
//   - Passed == true ONLY when:
//     1. zero error-severity diagnostics in virDiags,
//     2. ALL L2 VCs have Status == StatusVerified,
//     3. NO L3 actor has L3Refuted or L3DegradedCancelled, and
//     4. if l3Strict is true: NO L3 actor is degraded (all must be L3Verified);
//     if l3Strict is false: non-cancelled degraded L3 actors are allowed ONLY
//     when all L2 VCs are StatusVerified (already enforced by #2).
func AssembleVerifyReport(
	solverKind SolverKind,
	solverPath string,
	virDiags []cst.Diagnostic,
	l2 []VCResult,
	l3 []L3ActorResult,
	l3Strict bool,
) *VerifyReport {
	if solverKind == "" {
		solverKind = SolverZ3
	}
	l2Copy := make([]VCResult, len(l2))
	copy(l2Copy, l2)

	var l3Copy []L3ActorResult
	if len(l3) > 0 {
		l3Copy = make([]L3ActorResult, len(l3))
		copy(l3Copy, l3)
	}

	var diagCopy []cst.Diagnostic
	if len(virDiags) > 0 {
		diagCopy = make([]cst.Diagnostic, len(virDiags))
		copy(diagCopy, virDiags)
		cst.SortDiagnostics(diagCopy)
	}

	passed := true
	for _, d := range diagCopy {
		if d.Severity == cst.SeverityError {
			passed = false
			break
		}
	}

	var totalMs int64
	for _, vc := range l2Copy {
		totalMs += vc.DurationMs
		if vc.Status != StatusVerified {
			passed = false
		}
	}

	var l3Summary *L3Summary
	if len(l3Copy) > 0 {
		l3Summary = &L3Summary{Total: len(l3Copy)}
	}
	for _, ar := range l3Copy {
		totalMs += ar.DurationMs
		switch {
		case ar.Status == L3Refuted:
			l3Summary.Refuted++
			passed = false
		case ar.Status == L3DegradedCancelled:
			l3Summary.Degraded++
			passed = false
		case ar.Status == L3SkippedDependency:
			// P1-10: In default mode, L2 inductively proves VC-ACTOR-INIT and VC-ACTOR-INV;
			// in --l3-strict mode, skipped dependency actors fail closed (require --verify-deps).
			l3Summary.SkippedDependency++
			if l3Strict {
				passed = false
			}
		case ar.Status.IsDegraded():
			l3Summary.Degraded++
			if l3Strict {
				passed = false
			}
		case ar.Status == L3Verified:
			// Clean L3 proof.
			l3Summary.Verified++
		default:
			// Fail closed on any unrecognized L3 status.
			passed = false
		}
	}

	return &VerifyReport{
		Solver:      solverKind,
		SolverPath:  solverPath,
		L2Results:   l2Copy,
		L3Results:   l3Copy,
		L3Summary:   l3Summary,
		Diagnostics: diagCopy,
		Passed:      passed,
		DurationMs:  totalMs,
	}
}

// FormatVerifyReportText renders a deterministic LF-only human-readable summary
// of an L2 + L3 VerifyReport including counterexamples and actor traces.
func FormatVerifyReportText(r *VerifyReport) string {
	if r == nil {
		return "sheer verify — <nil report>\n"
	}

	var b strings.Builder
	verdict := "FAILED"
	if r.Passed {
		verdict = "PASSED"
	}
	if r.StdVerification != nil {
		fmt.Fprintf(&b, "sheer verify --verify-std (solver=%s) — %s\n", r.Solver, verdict)
		sv := r.StdVerification
		fmt.Fprintf(&b, "Embedded std.* modules: %d total (%d verified, %d l2_algo_checked, %d l2_runtime_checked, %d no_obligations, %d failed)\n",
			sv.TotalModules, sv.ProvedModules, sv.AlgoCheckedModules, sv.RuntimeCheckedModules, sv.NoObligationsModules, sv.FailedModules)
	} else {
		fmt.Fprintf(&b, "sheer verify (solver=%s) — %s\n", r.Solver, verdict)
	}

	// Count L2 statuses.
	var l2Verified, l2Refuted, l2Unknown, l2Timeout, l2Error, l2Unavail int
	for _, vc := range r.L2Results {
		switch vc.Status {
		case StatusVerified:
			l2Verified++
		case StatusRefuted:
			l2Refuted++
		case StatusUnknown:
			l2Unknown++
		case StatusTimeout:
			l2Timeout++
		case StatusSolverError:
			l2Error++
		case StatusToolUnavailable:
			l2Unavail++
		default:
			l2Unknown++
		}
	}
	fmt.Fprintf(&b, "L2 VCs: %d total (%d verified, %d refuted, %d unknown, %d timeout, %d solver_error, %d tool_unavailable)\n",
		len(r.L2Results), l2Verified, l2Refuted, l2Unknown, l2Timeout, l2Error, l2Unavail)

	if r.StdVerification != nil && len(r.StdVerification.Modules) > 0 {
		b.WriteString("\nEmbedded std.* Modules:\n")
		for _, m := range r.StdVerification.Modules {
			if m.HostOpCount > 0 {
				fmt.Fprintf(&b, "  [%s] %s (%s) — %d/%d VCs verified (hostOps=%d, contractedChecked=%d)\n",
					m.Status, m.Module, m.File, m.VCVerified, m.VCTotal, m.HostOpCount, m.ContractedHostOpsChecked)
			} else {
				fmt.Fprintf(&b, "  [%s] %s (%s) — %d/%d VCs verified\n",
					m.Status, m.Module, m.File, m.VCVerified, m.VCTotal)
			}
		}
	}

	if len(r.L3Results) > 0 {
		var l3Verified, l3Refuted, l3Degraded, l3SkippedDep int
		for _, ar := range r.L3Results {
			switch {
			case ar.Status == L3Verified:
				l3Verified++
			case ar.Status == L3Refuted:
				l3Refuted++
			case ar.Status == L3SkippedDependency:
				l3SkippedDep++
			default:
				l3Degraded++
			}
		}
		fmt.Fprintf(&b, "L3 Actors: %d total (%d verified, %d refuted, %d degraded, %d skipped_dependency)\n",
			len(r.L3Results), l3Verified, l3Refuted, l3Degraded, l3SkippedDep)
	}

	if len(r.TrustedStdContracts) > 0 {
		b.WriteString("\nTrusted std.* contracts assumed:\n")
		for _, c := range r.TrustedStdContracts {
			fmt.Fprintf(&b, "  - %s\n", c)
		}
	}

	if len(r.Diagnostics) > 0 {
		b.WriteString("\nDiagnostics:\n")
		for _, d := range r.Diagnostics {
			fmt.Fprintf(&b, "  %s\n", d.String())
		}
	}

	// Detail any non-verified L2 VCs.
	hasL2Fail := false
	for _, vc := range r.L2Results {
		if vc.Status == StatusVerified {
			continue
		}
		if !hasL2Fail {
			b.WriteString("\nL2 Failures:\n")
			hasL2Fail = true
		}
		loc := formatSpanLoc(vc.File, vc.Span)
		pkgTag := ""
		if vc.Package != "" {
			pkgTag = fmt.Sprintf(" [%s]", vc.Package)
		}
		fmt.Fprintf(&b, "  [%s]%s %s (%s) at %s\n", vc.Status, pkgTag, vc.ID, vc.Kind, loc)
		if vc.Message != "" {
			fmt.Fprintf(&b, "    %s\n", vc.Message)
		}
		if vc.Detail != "" {
			fmt.Fprintf(&b, "    detail: %s\n", vc.Detail)
		}
		if len(vc.Witness) > 0 {
			fmt.Fprintf(&b, "    counterexample: %s\n", formatWitnessLine(vc.Witness))
		}
	}

	// Detail L3 actor outcomes and counterexample traces.
	if len(r.L3Results) > 0 {
		b.WriteString("\nL3 Actors:\n")
		for _, ar := range r.L3Results {
			loc := formatSpanLoc(ar.File, ar.Span)
			pkgTag := ""
			if ar.Package != "" {
				pkgTag = fmt.Sprintf(" [%s]", ar.Package)
			}
			fmt.Fprintf(&b, "  [%s]%s %s.%s (states=%d, maxDepth=%d) at %s\n",
				ar.Status, pkgTag, ar.Module, ar.Actor, ar.StatesExplored, ar.MaxDepthSeen, loc)
			if ar.Detail != "" {
				fmt.Fprintf(&b, "    detail: %s\n", ar.Detail)
			}
			for _, sk := range ar.SkippedMethods {
				fmt.Fprintf(&b, "    skipped method `%s`: %s\n", sk.Method, sk.Reason)
			}
			if ar.Status == L3Refuted {
				fmt.Fprintf(&b, "    L3 COUNTEREXAMPLE: actor %s.%s (%d step(s))\n", ar.Module, ar.Actor, len(ar.Trace))
				fmt.Fprintf(&b, "      init:   %s(%s)\n", ar.Actor, strings.Join(ar.InitCtorArgs, ", "))
				if len(ar.InitState) > 0 {
					fmt.Fprintf(&b, "              state { %s }\n", strings.Join(ar.InitState, ", "))
				}
				for _, st := range ar.Trace {
					if st.TrapCode != "" {
						fmt.Fprintf(&b, "      step %d: %s(%s) -> VIOLATION [%s] %s\n",
							st.Step, st.Action, strings.Join(st.Args, ", "), st.TrapCode, st.TrapMessage)
						if len(st.UncommittedState) > 0 {
							fmt.Fprintf(&b, "              uncommitted state { %s }\n", strings.Join(st.UncommittedState, ", "))
						}
					} else {
						fmt.Fprintf(&b, "      step %d: %s(%s)\n", st.Step, st.Action, strings.Join(st.Args, ", "))
						if len(st.StateAfter) > 0 {
							fmt.Fprintf(&b, "              state { %s }\n", strings.Join(st.StateAfter, ", "))
						}
					}
				}
			}
		}
	}

	return ensureLF(b.String())
}

// RenderVerifyReportJSON encodes r into deterministic LF-only pretty JSON.
func RenderVerifyReportJSON(r *VerifyReport) ([]byte, error) {
	if r == nil {
		return nil, fmt.Errorf("RenderVerifyReportJSON: nil report")
	}
	return marshalDeterministicJSON(r)
}

// FormatDiffReportText renders a deterministic LF-only 1-screen P0/P1 audit summary.
func FormatDiffReportText(r *DiffReport) string {
	if r == nil {
		return "sheer diff — <nil report>\n"
	}

	var b strings.Builder
	baseLabel := r.BaseRef
	if baseLabel == "" {
		baseLabel = "<base>"
	}
	headLabel := r.HeadRef
	if headLabel == "" {
		headLabel = "<head>"
	}
	fmt.Fprintf(&b, "sheer diff (%s -> %s, solver=%s) — P0: %d, P1: %d\n",
		baseLabel, headLabel, r.Solver, r.P0Count, r.P1Count)

	if len(r.Diagnostics) > 0 {
		b.WriteString("\nDiagnostics:\n")
		for _, d := range r.Diagnostics {
			fmt.Fprintf(&b, "  %s\n", d.String())
		}
	}

	if len(r.Findings) == 0 {
		b.WriteString("No semantic contract, effect, or wiring changes detected.\n")
		return ensureLF(b.String())
	}

	b.WriteByte('\n')
	for _, f := range r.Findings {
		loc := formatSpanLoc(f.File, f.Span)
		sym := f.Symbol
		if f.Module != "" && f.Module != f.Symbol {
			sym = f.Module + "." + f.Symbol
		}
		if loc != "" {
			fmt.Fprintf(&b, "[%s] %s %s (%s)\n", f.Severity, f.Code, sym, loc)
		} else {
			fmt.Fprintf(&b, "[%s] %s %s\n", f.Severity, f.Code, sym)
		}
		if f.Message != "" {
			fmt.Fprintf(&b, "  %s\n", f.Message)
		}
		if f.Detail != "" {
			fmt.Fprintf(&b, "  detail: %s\n", f.Detail)
		}
		if len(f.Witness) > 0 || (f.WitnessStatus != "" && f.WitnessStatus != WitnessNotApplicable) {
			if len(f.Witness) > 0 {
				fmt.Fprintf(&b, "  witness (%s): %s\n", f.WitnessStatus, formatWitnessLine(f.Witness))
			} else {
				fmt.Fprintf(&b, "  witness: %s\n", f.WitnessStatus)
			}
		}
		if f.BaseOutcome != "" || f.HeadOutcome != "" {
			fmt.Fprintf(&b, "  base: %s | head: %s\n", f.BaseOutcome, f.HeadOutcome)
		}
	}

	return ensureLF(b.String())
}

// RenderDiffReportJSON encodes r into deterministic LF-only pretty JSON.
func RenderDiffReportJSON(r *DiffReport) ([]byte, error) {
	if r == nil {
		return nil, fmt.Errorf("RenderDiffReportJSON: nil report")
	}
	return marshalDeterministicJSON(r)
}

func marshalDeterministicJSON(v any) ([]byte, error) {
	var buf bytes.Buffer
	enc := json.NewEncoder(&buf)
	enc.SetEscapeHTML(false)
	enc.SetIndent("", "  ")
	if err := enc.Encode(v); err != nil {
		return nil, err
	}
	out := bytes.ReplaceAll(buf.Bytes(), []byte("\r\n"), []byte("\n"))
	return out, nil
}

func formatSpanLoc(file string, span cst.Span) string {
	if file != "" && span.Start.Line > 0 {
		return fmt.Sprintf("%s:%d:%d", file, span.Start.Line, span.Start.Column)
	}
	if file != "" {
		return file
	}
	if span.Start.Line > 0 {
		return fmt.Sprintf("%d:%d", span.Start.Line, span.Start.Column)
	}
	return ""
}

func formatWitnessLine(witness []WitnessBinding) string {
	parts := make([]string, len(witness))
	for i, w := range witness {
		name := w.Name
		if name == "" {
			name = w.SMTSym
		}
		parts[i] = fmt.Sprintf("%s = %s", name, w.Display)
	}
	return strings.Join(parts, ", ")
}

func ensureLF(s string) string {
	s = strings.ReplaceAll(s, "\r\n", "\n")
	s = strings.ReplaceAll(s, "\r", "\n")
	return s
}
