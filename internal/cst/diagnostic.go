package cst

import (
	"cmp"
	"fmt"
	"slices"
)

// Pos represents a source position within a Sheer file.
// Offset is 0-based (in bytes); Line and Column are 1-based (Column in UTF-8 runes).
type Pos struct {
	Offset int
	Line   int
	Column int
}

// Span represents a half-open source range [Start, End).
type Span struct {
	Start Pos
	End   Pos
}

// Merge returns the smallest span covering both s and other.
func (s Span) Merge(other Span) Span {
	start := s.Start
	if other.Start.Offset < start.Offset {
		start = other.Start
	}
	end := s.End
	if other.End.Offset > end.Offset {
		end = other.End
	}
	return Span{Start: start, End: end}
}

// Severity indicates the severity of a compiler diagnostic.
type Severity int

const (
	SeverityError Severity = iota
	SeverityWarning
)

// String returns the canonical lowercase severity name.
func (s Severity) String() string {
	switch s {
	case SeverityError:
		return "error"
	case SeverityWarning:
		return "warning"
	default:
		return fmt.Sprintf("severity(%d)", int(s))
	}
}

// Diagnostic represents a structured compiler error or warning.
type Diagnostic struct {
	Code     string
	Severity Severity
	File     string
	Span     Span
	Message  string
}

// String formats a diagnostic in canonical compiler output form:
// file:line:col: [CODE] severity: message
func (d Diagnostic) String() string {
	return fmt.Sprintf("%s:%d:%d: [%s] %s: %s",
		d.File,
		d.Span.Start.Line,
		d.Span.Start.Column,
		d.Code,
		d.Severity.String(),
		d.Message,
	)
}

// SortDiagnostics deterministically sorts diagnostics by file, start offset,
// end offset, diagnostic code, message, and severity.
func SortDiagnostics(diags []Diagnostic) {
	slices.SortFunc(diags, func(a, b Diagnostic) int {
		if c := cmp.Compare(a.File, b.File); c != 0 {
			return c
		}
		if c := cmp.Compare(a.Span.Start.Offset, b.Span.Start.Offset); c != 0 {
			return c
		}
		if c := cmp.Compare(a.Span.End.Offset, b.Span.End.Offset); c != 0 {
			return c
		}
		if c := cmp.Compare(a.Code, b.Code); c != 0 {
			return c
		}
		if c := cmp.Compare(a.Message, b.Message); c != 0 {
			return c
		}
		return cmp.Compare(a.Severity, b.Severity)
	})
}

// HasErrors reports whether diags contains at least one SeverityError diagnostic.
func HasErrors(diags []Diagnostic) bool {
	for _, d := range diags {
		if d.Severity == SeverityError {
			return true
		}
	}
	return false
}
