package gate

import (
	"fmt"
	"sort"
)

// Violation represents a single anti-drift gate failure.
type Violation struct {
	Code    string
	Check   string
	File    string
	Line    int
	Message string
}

func (v Violation) String() string {
	if v.Line > 0 {
		return fmt.Sprintf("[%s] %s (%s:%d): %s", v.Code, v.Check, v.File, v.Line, v.Message)
	}
	if v.File != "" {
		return fmt.Sprintf("[%s] %s (%s): %s", v.Code, v.Check, v.File, v.Message)
	}
	return fmt.Sprintf("[%s] %s: %s", v.Code, v.Check, v.Message)
}

// Report aggregates violations from one or more gate checks.
type Report struct {
	Violations []Violation
}

// OK returns true when no violations were found.
func (r Report) OK() bool {
	return len(r.Violations) == 0
}

// Sort orders violations deterministically.
func (r *Report) Sort() {
	sort.Slice(r.Violations, func(i, j int) bool {
		a, b := r.Violations[i], r.Violations[j]
		if a.Check != b.Check {
			return a.Check < b.Check
		}
		if a.File != b.File {
			return a.File < b.File
		}
		if a.Line != b.Line {
			return a.Line < b.Line
		}
		if a.Code != b.Code {
			return a.Code < b.Code
		}
		return a.Message < b.Message
	})
}

// CheckAll runs every anti-drift gate check against root.
func CheckAll(root string) Report {
	var rep Report
	rep.Violations = append(rep.Violations, CheckKeywords(root)...)
	rep.Violations = append(rep.Violations, CheckGoPurity(root)...)
	rep.Violations = append(rep.Violations, CheckProtocolNeutrality(root)...)
	rep.Violations = append(rep.Violations, CheckRetiredLayerIdentifiers(root)...)
	rep.Violations = append(rep.Violations, CheckSIRResolvedRefs(root)...)
	rep.Violations = append(rep.Violations, CheckStdProvenance(root)...)
	rep.Violations = append(rep.Violations, CheckHostABIParity()...)
	rep.Violations = append(rep.Violations, CheckStdAlgoTests(root)...)
	rep.Violations = append(rep.Violations, CheckGitSafety(root)...)
	rep.Violations = append(rep.Violations, CheckSheerSamples(root)...)
	rep.Violations = append(rep.Violations, CheckCodegen(root)...)
	rep.Violations = append(rep.Violations, CheckPhase5Determinism(root)...)
	rep.Sort()
	return rep
}
