package verify

import (
	"fmt"
	"math"
	"strconv"
	"strings"

	"github.com/sheerlang/sheer/internal/interp"
)

func formatSheerValue(v interp.Value) string {
	if v == nil {
		return "<nil>"
	}
	switch val := v.(type) {
	case interp.StringVal:
		return strconv.Quote(string(val))
	case interp.Float64Val:
		f := float64(val)
		if math.IsNaN(f) {
			return "NaN"
		}
		if math.IsInf(f, 1) {
			return "+Inf"
		}
		if math.IsInf(f, -1) {
			return "-Inf"
		}
		if f == 0 {
			if math.Signbit(f) {
				return "-0.0"
			}
			return "0.0"
		}
		return strconv.FormatFloat(f, 'g', -1, 64)
	default:
		return val.String()
	}
}

func formatSheerArgs(args []interp.Value) []string {
	if len(args) == 0 {
		return nil
	}
	out := make([]string, len(args))
	for i, a := range args {
		out[i] = formatSheerValue(a)
	}
	return out
}

func formatNamedFields(fields []interp.NamedField) []string {
	if len(fields) == 0 {
		return nil
	}
	out := make([]string, len(fields))
	for i, f := range fields {
		out[i] = fmt.Sprintf("%s: %s", f.Name, formatSheerValue(f.Val))
	}
	return out
}

// FormatL3Trace renders an L3 counterexample trace in clean human-readable Sheer syntax (LF-only).
func FormatL3Trace(actorName string, ctorArgs []string, steps []L3TraceStep) string {
	var b strings.Builder

	stepCount := len(steps)
	if stepCount == 1 && steps[0].Step == 0 {
		stepCount = 0
	}
	stepWord := "steps"
	if stepCount == 1 {
		stepWord = "step"
	}
	fmt.Fprintf(&b, "L3 COUNTEREXAMPLE: actor %s (%d %s)\n", actorName, stepCount, stepWord)

	// 0-step constructor failure (ctor requires trap or initial state/invariant violation).
	if len(steps) == 1 && steps[0].Step == 0 {
		st := steps[0]
		fmt.Fprintf(&b, "  init:   %s(%s) -> VIOLATION [%s]\n",
			actorName, strings.Join(ctorArgs, ", "), st.TrapCode)
		if len(st.UncommittedState) > 0 {
			fmt.Fprintf(&b, "          uncommitted { %s }\n", strings.Join(st.UncommittedState, ", "))
		}
		if st.TrapMessage != "" {
			fmt.Fprintf(&b, "          %s\n", st.TrapMessage)
		}
		return b.String()
	}

	fmt.Fprintf(&b, "  init:   %s(%s)\n", actorName, strings.Join(ctorArgs, ", "))
	if len(steps) > 0 && len(steps[0].StateBefore) > 0 {
		fmt.Fprintf(&b, "          state { %s }\n", strings.Join(steps[0].StateBefore, ", "))
	}

	for _, st := range steps {
		if st.TrapCode != "" {
			fmt.Fprintf(&b, "  step %d: %s(%s) -> VIOLATION [%s]\n",
				st.Step, st.Action, strings.Join(st.Args, ", "), st.TrapCode)
			if len(st.UncommittedState) > 0 {
				fmt.Fprintf(&b, "          uncommitted { %s }\n", strings.Join(st.UncommittedState, ", "))
			}
			if st.TrapMessage != "" {
				fmt.Fprintf(&b, "          %s\n", st.TrapMessage)
			}
			continue
		}
		fmt.Fprintf(&b, "  step %d: %s(%s)\n", st.Step, st.Action, strings.Join(st.Args, ", "))
		if len(st.StateAfter) > 0 {
			fmt.Fprintf(&b, "          state { %s }\n", strings.Join(st.StateAfter, ", "))
		}
	}

	return b.String()
}
