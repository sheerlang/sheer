package verify

import (
	"errors"
	"fmt"
	"time"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/interp"
)

// Status classifies the outcome of an L2 SMT verification query or VC.
type Status string

const (
	StatusVerified        Status = "verified"
	StatusRefuted         Status = "refuted"
	StatusUnknown         Status = "unknown"
	StatusTimeout         Status = "timeout"
	StatusSolverError     Status = "solver_error"
	StatusToolUnavailable Status = "tool_unavailable"
)

// IsPass reports whether s is a clean proof/verification pass.
func (s Status) IsPass() bool {
	return s == StatusVerified
}

// SolverKind identifies a supported external SMT-LIB2 backend.
type SolverKind string

const (
	SolverZ3   SolverKind = "z3"
	SolverCVC5 SolverKind = "cvc5"
)

// SolverConfig configures an incremental external SMT-LIB2 solver session.
type SolverConfig struct {
	Kind      SolverKind
	Path      string
	VCTimeout time.Duration
	ExtraArgs []string
}

// DefaultSolverConfig returns the default L2 solver configuration (Z3, 5s per VC).
func DefaultSolverConfig() SolverConfig {
	return SolverConfig{
		Kind:      SolverZ3,
		VCTimeout: 5 * time.Second,
	}
}

// SolverError wraps a fail-closed solver lifecycle error with its Status classification.
type SolverError struct {
	Status Status
	Detail string
	Cause  error
}

// Error implements the Go error interface.
func (e *SolverError) Error() string {
	if e == nil {
		return "<nil solver error>"
	}
	if e.Detail != "" && e.Cause != nil {
		return fmt.Sprintf("[%s] %s: %v", e.Status, e.Detail, e.Cause)
	}
	if e.Detail != "" {
		return fmt.Sprintf("[%s] %s", e.Status, e.Detail)
	}
	if e.Cause != nil {
		return fmt.Sprintf("[%s] %v", e.Status, e.Cause)
	}
	return fmt.Sprintf("[%s] solver error", e.Status)
}

// Unwrap returns the underlying cause error if present.
func (e *SolverError) Unwrap() error {
	if e == nil {
		return nil
	}
	return e.Cause
}

// ErrorStatus extracts the Status from a *SolverError, defaulting to StatusSolverError.
func ErrorStatus(err error) Status {
	if err == nil {
		return StatusVerified
	}
	var se *SolverError
	if errors.As(err, &se) && se.Status != "" {
		return se.Status
	}
	return StatusSolverError
}

// QueryResult holds the raw outcome of an incremental SMT-LIB2 query.
type QueryResult struct {
	Status      Status
	RawResult   string
	Values      map[string]*SExpr
	ErrorDetail string
	Duration    time.Duration
}

// WitnessBinding records one counterexample variable binding extracted from an SMT model.
type WitnessBinding struct {
	Name    string       `json:"name"`
	SMTSym  string       `json:"smtSym"`
	RawSMT  string       `json:"rawSmt"`
	Value   interp.Value `json:"-"`
	Display string       `json:"display"`
}

// VCResult records the verification result for a single L2 verification condition.
type VCResult struct {
	ID           string           `json:"id"`
	Kind         string           `json:"kind"`
	Module       string           `json:"module"`
	Package      string           `json:"package,omitempty"`
	IsDependency bool             `json:"isDependency,omitempty"`
	Decl         string           `json:"decl"`
	File         string           `json:"file"`
	Span         cst.Span         `json:"span"`
	Message      string           `json:"message"`
	Status       Status           `json:"status"`
	Detail       string           `json:"detail,omitempty"`
	Witness      []WitnessBinding `json:"witness,omitempty"`
	DurationMs   int64            `json:"durationMs"`
}

// L3Status classifies the outcome of Pure-Go L3 explicit-state model checking for an actor.
type L3Status string

const (
	L3Verified                          L3Status = "verified"
	L3Refuted                           L3Status = "refuted"
	L3SkippedDependency                 L3Status = "l3_skipped_dependency"
	L3DegradedUnboundedEffectDomain     L3Status = "degraded_to_l2_unbounded_effect_domain"
	L3DegradedNonExclusiveOrchestration L3Status = "degraded_to_l2_non_exclusive_orchestration"
	L3DegradedUnboundedDomain           L3Status = "degraded_to_l2_unbounded_domain"
	L3DegradedBoundCap                  L3Status = "degraded_to_l2_bound_cap"
	L3DegradedStepLimit                 L3Status = "degraded_to_l2_step_limit"
	L3DegradedCancelled                 L3Status = "degraded_to_l2_cancelled"
	L3DegradedUnsupportedActorShape     L3Status = "degraded_to_l2_unsupported_actor_shape"
)

// IsDegraded reports whether s is one of the honest L3-to-L2 degradation statuses.
func (s L3Status) IsDegraded() bool {
	switch s {
	case L3DegradedUnboundedEffectDomain,
		L3DegradedNonExclusiveOrchestration,
		L3DegradedUnboundedDomain,
		L3DegradedBoundCap,
		L3DegradedStepLimit,
		L3DegradedCancelled,
		L3DegradedUnsupportedActorShape:
		return true
	default:
		return false
	}
}

// L3TraceStep records one transition in an L3 actor counterexample trace.
type L3TraceStep struct {
	Step             int      `json:"step"`
	Action           string   `json:"action"`
	Args             []string `json:"args,omitempty"`
	StateBefore      []string `json:"stateBefore,omitempty"`
	StateAfter       []string `json:"stateAfter,omitempty"`
	UncommittedState []string `json:"uncommittedState,omitempty"`
	TrapCode         string   `json:"trapCode,omitempty"`
	TrapMessage      string   `json:"trapMessage,omitempty"`
}

// L3SkippedMethod records a non-@exclusive actor method skipped during L3 exploration.
type L3SkippedMethod struct {
	Method string   `json:"method"`
	Span   cst.Span `json:"span"`
	Reason L3Status `json:"reason"`
}

// L3ActorResult records the L3 model checking result for a single actor.
type L3ActorResult struct {
	Module         string            `json:"module"`
	Actor          string            `json:"actor"`
	Package        string            `json:"package,omitempty"`
	IsDependency   bool              `json:"isDependency,omitempty"`
	File           string            `json:"file"`
	Span           cst.Span          `json:"span"`
	Status         L3Status          `json:"status"`
	Detail         string            `json:"detail,omitempty"`
	StatesExplored int               `json:"statesExplored"`
	MaxDepthSeen   int               `json:"maxDepthSeen"`
	InitCtorArgs   []string          `json:"initCtorArgs,omitempty"`
	InitState      []string          `json:"initState,omitempty"`
	Trace          []L3TraceStep     `json:"trace,omitempty"`
	SkippedMethods []L3SkippedMethod `json:"skippedMethods,omitempty"`
	DurationMs     int64             `json:"durationMs"`
}

// L3Summary aggregates counts of L3 actor verification outcomes.
type L3Summary struct {
	Total             int `json:"total"`
	Verified          int `json:"verified"`
	Refuted           int `json:"refuted"`
	Degraded          int `json:"degraded"`
	SkippedDependency int `json:"skippedDependency,omitempty"`
}

// StdVerifyStatus classifies the verification outcome of one embedded std.* module.
type StdVerifyStatus string

const (
	StdStatusVerified         StdVerifyStatus = "verified"
	StdVerifyAlgoChecked      StdVerifyStatus = "l2_algo_checked"
	StdStatusL2RuntimeChecked StdVerifyStatus = "l2_runtime_checked"
	StdStatusNoObligations    StdVerifyStatus = "no_obligations"
	StdStatusFailed           StdVerifyStatus = "failed"
)

// StdModuleVerifyReport records the verification summary for one embedded std.* module.
type StdModuleVerifyReport struct {
	Module                   string          `json:"module"`
	File                     string          `json:"file"`
	VerifyLevel              string          `json:"verifyLevel"`
	Status                   StdVerifyStatus `json:"status"`
	VCTotal                  int             `json:"vcTotal"`
	VCVerified               int             `json:"vcVerified"`
	VCRefuted                int             `json:"vcRefuted"`
	VCUnknown                int             `json:"vcUnknown"`
	Rationale                string          `json:"rationale,omitempty"`
	HostOpCount              int             `json:"hostOpCount"`
	ContractedHostOpsChecked int             `json:"contractedHostOpsChecked"`
}

// StdVerificationReport aggregates verification outcomes for all embedded std.* modules.
type StdVerificationReport struct {
	ManifestSchema        string                  `json:"manifestSchema"`
	SpecVersion           string                  `json:"specVersion"`
	TotalModules          int                     `json:"totalModules"`
	ProvedModules         int                     `json:"provedModules"`
	AlgoCheckedModules    int                     `json:"algoCheckedModules"`
	RuntimeCheckedModules int                     `json:"runtimeCheckedModules"`
	NoObligationsModules  int                     `json:"noObligationsModules"`
	FailedModules         int                     `json:"failedModules"`
	Modules               []StdModuleVerifyReport `json:"modules"`
}

// VerifyReport aggregates L2 SMT and L3 Pure-Go verification results for `sheer verify`.
type VerifyReport struct {
	Solver              SolverKind             `json:"solver"`
	SolverPath          string                 `json:"solverPath,omitempty"`
	L2Results           []VCResult             `json:"l2Results"`
	L3Results           []L3ActorResult        `json:"l3Results,omitempty"`
	L3Summary           *L3Summary             `json:"l3Summary,omitempty"`
	StdVerification     *StdVerificationReport `json:"stdVerification,omitempty"`
	TrustedStdContracts []string               `json:"trustedStdContracts,omitempty"`
	Diagnostics         []cst.Diagnostic       `json:"diagnostics,omitempty"`
	Passed              bool                   `json:"passed"`
	DurationMs          int64                  `json:"durationMs"`
}

// DiffSeverity classifies `sheer diff` findings into P0 (breaking/weakening) and P1 (audit).
type DiffSeverity string

const (
	DiffP0 DiffSeverity = "P0"
	DiffP1 DiffSeverity = "P1"
)

// WitnessStatus classifies interpreter confirmation of an SMT diff counterexample.
type WitnessStatus string

const (
	WitnessConfirmed                  WitnessStatus = "confirmed"
	WitnessConfirmedRuntimeRegression WitnessStatus = "confirmed_runtime_regression"
	WitnessUnconfirmed                WitnessStatus = "unconfirmed"
	WitnessNotApplicable              WitnessStatus = "not_applicable"
)

// DiffFinding represents one semantic contract/effect/wiring finding in `sheer diff`.
type DiffFinding struct {
	Severity      DiffSeverity     `json:"severity"`
	Code          string           `json:"code"`
	Module        string           `json:"module"`
	Symbol        string           `json:"symbol"`
	File          string           `json:"file,omitempty"`
	Span          cst.Span         `json:"span"`
	Message       string           `json:"message"`
	Detail        string           `json:"detail,omitempty"`
	WitnessStatus WitnessStatus    `json:"witnessStatus"`
	Witness       []WitnessBinding `json:"witness,omitempty"`
	BaseOutcome   string           `json:"baseOutcome,omitempty"`
	HeadOutcome   string           `json:"headOutcome,omitempty"`
}

// DiffReport aggregates all findings produced by `sheer diff`.
type DiffReport struct {
	BaseRef     string           `json:"baseRef,omitempty"`
	HeadRef     string           `json:"headRef,omitempty"`
	Solver      SolverKind       `json:"solver"`
	Findings    []DiffFinding    `json:"findings"`
	P0Count     int              `json:"p0Count"`
	P1Count     int              `json:"p1Count"`
	Diagnostics []cst.Diagnostic `json:"diagnostics,omitempty"`
	DurationMs  int64            `json:"durationMs"`
}
