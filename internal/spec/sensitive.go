package spec

import (
	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/sir"
)

// DiagCodeSensitiveLeak is the diagnostic code emitted when @sensitive data
// leaks across a public API boundary.
const DiagCodeSensitiveLeak = sir.DiagCodeSensitiveLeak

// Polarity represents the direction of data flow across a public callable boundary.
type Polarity = sir.Polarity

const (
	// PolarityOutward denotes values flowing out of a public boundary to callers
	// (return values, mut out-parameters, and arguments passed to caller callbacks).
	PolarityOutward = sir.PolarityOutward

	// PolarityInward denotes values flowing into a public boundary from callers
	// (non-mut parameters and callback return values).
	PolarityInward = sir.PolarityInward
)

// ContainsSensitive reports whether t is or transitively contains any @sensitive
// type or field.
func ContainsSensitive(prog *sir.Program, t sir.Type) bool {
	return sir.ContainsSensitive(prog, t)
}

// LeaksAtPolarity reports whether a value of type t can leak @sensitive data
// outward across a public boundary when placed in polarity pol.
func LeaksAtPolarity(prog *sir.Program, t sir.Type, pol Polarity) bool {
	return sir.LeaksAtPolarity(prog, t, pol)
}

// CheckSensitiveBoundaries inspects all production package modules in prog and
// returns deterministically sorted SHR-DOC-SENS-001 diagnostics for every
// @sensitive public-boundary violation.
func CheckSensitiveBoundaries(prog *sir.Program) []cst.Diagnostic {
	return sir.CheckSensitiveBoundaries(prog)
}

func formatTypeName(t sir.Type) string {
	if t == nil {
		return "<unknown>"
	}
	p := sir.Prune(t)
	if p == nil {
		return "<unknown>"
	}
	return p.String()
}
