package verify

import (
	"context"
	"fmt"
	"time"

	"github.com/sheerlang/sheer/internal/interp"
	"github.com/sheerlang/sheer/internal/sir"
	"github.com/sheerlang/sheer/internal/vir"
)

// L2Options configures the L2 incremental SMT-LIB2 verification orchestrator.
type L2Options struct {
	Solver   SolverConfig
	FailFast bool
}

// RunL2 executes all Verification Conditions in virProg in deterministic order
// over a single persistent incremental SMT-LIB2 solver session.
//
// Fail-closed guarantees:
//   - If OpenSession fails (missing binary, broken shim, invalid preamble), every
//     VC is recorded with the fail-closed error Status and the error is returned.
//   - For VCPolarityUnsat: unsat -> StatusVerified, sat -> StatusRefuted (with
//     decoded WitnessBindings), unknown/timeout/solver_error/tool_unavailable
//     preserved verbatim.
//   - For VCPolaritySat (`VC-VACUITY`, M3 soundness gate): sat is accepted as
//     StatusVerified ONLY when:
//       1. vc.ExactForSat == true, OR
//       2. ConfirmVacuityModel confirms all recursive TypeInvs and contract
//          clauses via internal/interp, OR
//       3. vc.ExactUnderCap == true && vc.CappedRetryScript != "" returns clean
//          `sat` in a fresh (push 1)/(pop 1) frame.
//     Otherwise returns StatusUnknown (NEVER StatusVerified on unconfirmed
//     over-approximated sat, NEVER StatusRefuted on capped unsat).
func RunL2(ctx context.Context, prog *sir.Program, virProg *vir.Program, opts L2Options) ([]VCResult, error) {
	if virProg == nil {
		return nil, nil
	}

	cfg := NormalizeSolverConfig(opts.Solver)
	sess, err := OpenSession(ctx, cfg, virProg.Preamble)
	if err != nil {
		errStatus := ErrorStatus(err)
		results := make([]VCResult, len(virProg.VCs))
		for i, vc := range virProg.VCs {
			results[i] = VCResult{
				ID:           vc.ID,
				Kind:         string(vc.Kind),
				Module:       vc.Module,
				Package:      vc.Package,
				IsDependency: vc.IsDependency,
				Decl:         vc.DeclName,
				File:         vc.File,
				Span:         vc.Span,
				Message:      vc.Message,
				Status:       errStatus,
				Detail:       err.Error(),
			}
		}
		return results, err
	}
	defer func() { _ = sess.Close() }()

	// Lazily initialize the reference interpreter runtime only if M3 Rule #2
	// model confirmation is needed for an inexact VC-VACUITY.
	var rt *interp.Runtime
	rtInit := false
	getRuntime := func() *interp.Runtime {
		if !rtInit {
			rtInit = true
			if prog != nil {
				if r, rerr := interp.New(prog, interp.Options{
					StepLimit: 100_000,
					Context:   ctx,
				}); rerr == nil {
					rt = r
				}
			}
		}
		return rt
	}

	results := make([]VCResult, 0, len(virProg.VCs))
	for _, vc := range virProg.VCs {
		if vc == nil {
			continue
		}
		res := checkSingleVC(ctx, sess, prog, getRuntime, vc)
		results = append(results, res)
		if opts.FailFast && !res.Status.IsPass() {
			break
		}
	}
	return results, nil
}

func checkSingleVC(
	ctx context.Context,
	sess *Session,
	prog *sir.Program,
	getRuntime func() *interp.Runtime,
	vc *vir.VC,
) VCResult {
	start := time.Now()
	res := VCResult{
		ID:           vc.ID,
		Kind:         string(vc.Kind),
		Module:       vc.Module,
		Package:      vc.Package,
		IsDependency: vc.IsDependency,
		Decl:         vc.DeclName,
		File:         vc.File,
		Span:         vc.Span,
		Message:      vc.Message,
	}

	syms := collectUniqueSMTSyms(vc.WitnessSyms)

	if vc.Polarity == vir.VCPolarityUnsat {
		q := sess.CheckQuery(ctx, vc.Script, syms)
		res.DurationMs = time.Since(start).Milliseconds()
		switch {
		case q.Status == StatusSolverError || q.Status == StatusToolUnavailable:
			res.Status = q.Status
			res.Detail = q.ErrorDetail
		case q.RawResult == "unsat":
			res.Status = StatusVerified
		case q.RawResult == "sat":
			res.Status = StatusRefuted
			res.Detail = q.ErrorDetail
			res.Witness = decodeWitnessBindings(vc.WitnessSyms, q.Values, prog)
		case q.Status == StatusTimeout:
			res.Status = StatusTimeout
			res.Detail = q.ErrorDetail
		default:
			res.Status = StatusUnknown
			res.Detail = q.ErrorDetail
		}
		return res
	}

	// -------------------------------------------------------------------------
	// VCPolaritySat (`VC-VACUITY`) — M3 Soundness Gate
	// -------------------------------------------------------------------------
	// Only request (get-value ...) if we might need M3 Rule #2 model confirmation.
	querySyms := syms
	if vc.ExactForSat {
		querySyms = nil
	}
	q := sess.CheckQuery(ctx, vc.Script, querySyms)

	// P0-2 fail-closed: solver error or missing binary never passes VC-VACUITY.
	if q.Status == StatusSolverError || q.Status == StatusToolUnavailable {
		res.Status = q.Status
		res.Detail = q.ErrorDetail
		res.DurationMs = time.Since(start).Milliseconds()
		return res
	}

	// Unconstrained UNSAT proves the contract is genuinely unsatisfiable (vacuous)!
	if q.RawResult == "unsat" {
		res.Status = StatusRefuted
		res.Detail = "contract is unsatisfiable (vacuous)"
		res.DurationMs = time.Since(start).Milliseconds()
		return res
	}

	// Unconstrained SAT: apply M3 Rules #1, #2, #3 strictly.
	if q.RawResult == "sat" {
		// M3 Rule #1: Exact encoding.
		if vc.ExactForSat {
			res.Status = StatusVerified
			res.DurationMs = time.Since(start).Milliseconds()
			return res
		}

		// M3 Rule #2: Model-confirmed via internal/interp.
		if len(q.Values) > 0 || len(vc.WitnessSyms) == 0 {
			bindings := decodeWitnessBindings(vc.WitnessSyms, q.Values, prog)
			if r := getRuntime(); r != nil && ConfirmVacuityModel(ctx, prog, r, vc, bindings) {
				res.Status = StatusVerified
				res.DurationMs = time.Since(start).Milliseconds()
				return res
			}
		}

		// M3 Rule #3: Fully-unrolled capped retry (len <= 2).
		if vc.ExactUnderCap && vc.CappedRetryScript != "" {
			cq := sess.CheckQuery(ctx, vc.CappedRetryScript, nil)
			res.DurationMs = time.Since(start).Milliseconds()
			if cq.Status == StatusSolverError || cq.Status == StatusToolUnavailable {
				res.Status = cq.Status
				res.Detail = cq.ErrorDetail
				return res
			}
			if cq.RawResult == "sat" {
				res.Status = StatusVerified
				return res
			}
			// NEVER claim StatusRefuted from capped unsat, NEVER claim StatusVerified!
			res.Status = StatusUnknown
			res.Detail = fmt.Sprintf("vacuity model unconfirmed and capped retry returned %s (fail-closed)", nonEmptyOr(cq.RawResult, string(cq.Status)))
			return res
		}

		// Fail closed: over-approximated SAT cannot be trusted.
		res.Status = StatusUnknown
		res.Detail = "vacuity model could not be confirmed under exact semantics (M3 fail-closed)"
		res.DurationMs = time.Since(start).Milliseconds()
		return res
	}

	// Unconstrained unknown or timeout: attempt M3 Rule #3 capped retry if exact under cap.
	if (q.Status == StatusUnknown || q.Status == StatusTimeout) && vc.ExactUnderCap && vc.CappedRetryScript != "" {
		cq := sess.CheckQuery(ctx, vc.CappedRetryScript, nil)
		res.DurationMs = time.Since(start).Milliseconds()
		if cq.Status == StatusSolverError || cq.Status == StatusToolUnavailable {
			res.Status = cq.Status
			res.Detail = cq.ErrorDetail
			return res
		}
		if cq.RawResult == "sat" {
			res.Status = StatusVerified
			return res
		}
		// NEVER claim StatusRefuted from capped unsat!
		res.Status = StatusUnknown
		res.Detail = combineDetail(q.ErrorDetail, fmt.Sprintf("capped vacuity retry returned %s (fail-closed)", nonEmptyOr(cq.RawResult, string(cq.Status))))
		return res
	}

	// Preserve unknown / timeout verbatim (fail-closed).
	res.Status = q.Status
	if res.Status == "" {
		res.Status = StatusUnknown
	}
	res.Detail = q.ErrorDetail
	res.DurationMs = time.Since(start).Milliseconds()
	return res
}

func collectUniqueSMTSyms(syms []vir.WitnessSym) []string {
	if len(syms) == 0 {
		return nil
	}
	seen := make(map[string]bool, len(syms))
	out := make([]string, 0, len(syms))
	for _, ws := range syms {
		if ws.SMTSym == "" || seen[ws.SMTSym] {
			continue
		}
		seen[ws.SMTSym] = true
		out = append(out, ws.SMTSym)
	}
	return out
}

func nonEmptyOr(s, fallback string) string {
	if s != "" {
		return s
	}
	return fallback
}
