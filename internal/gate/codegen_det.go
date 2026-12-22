package gate

import (
	"bytes"
	"fmt"
	"go/format"
	"strings"

	"github.com/sheerlang/sheer/internal/codegen"
	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/pkg"
	"github.com/sheerlang/sheer/internal/sir"
)

type codegenTarget struct {
	label string
	opts  codegen.Options
}

var canonicalCodegenTargets = []codegenTarget{
	{
		label: "main:examples.service.hello_cli",
		opts: codegen.Options{
			Mode:       codegen.ModeMain,
			MainModule: "examples.service.hello_cli",
		},
	},
	{
		label: "main:examples.service.http_order_service",
		opts: codegen.Options{
			Mode:       codegen.ModeMain,
			MainModule: "examples.service.http_order_service",
		},
	},
	{
		label: "test",
		opts: codegen.Options{
			Mode: codegen.ModeTest,
		},
	},
}

// CheckCodegen verifies Phase 4 code generation determinism, formatting,
// Go purity, and Go 1.24 in-memory type-checking for the repository's
// canonical targets.
func CheckCodegen(root string) []Violation {
	prog, _, err := pkg.CheckDir(root, pkg.LoadOptions{})
	if err != nil || prog == nil || cst.HasErrors(prog.Diagnostics) {
		// CheckSheerSamples reports SIR and manifest errors; return cleanly.
		return nil
	}

	var vs []Violation
	for _, target := range canonicalCodegenTargets {
		vs = append(vs, checkCodegenTarget(prog, target.label, target.opts)...)
	}
	return vs
}

func checkCodegenTarget(prog *sir.Program, label string, opts codegen.Options) []Violation {
	out1, err1 := codegen.Generate(prog, opts)
	if err1 != nil {
		return []Violation{{
			Code:    "SHR-GATE-CG-001",
			Check:   "codegen",
			File:    label,
			Message: fmt.Sprintf("codegen.Generate failed: %v", err1),
		}}
	}
	if out1 == nil || len(out1.Files) == 0 {
		return []Violation{{
			Code:    "SHR-GATE-CG-001",
			Check:   "codegen",
			File:    label,
			Message: "codegen.Generate returned no files",
		}}
	}

	out2, err2 := codegen.Generate(prog, opts)
	if err2 != nil {
		return []Violation{{
			Code:    "SHR-GATE-CG-001",
			Check:   "codegen",
			File:    label,
			Message: fmt.Sprintf("second codegen.Generate failed: %v", err2),
		}}
	}
	if out2 == nil || len(out2.Files) == 0 {
		return []Violation{{
			Code:    "SHR-GATE-CG-001",
			Check:   "codegen",
			File:    label,
			Message: "second codegen.Generate returned no files",
		}}
	}

	return CheckCodegenOutputs(label, out1, out2)
}

// CheckCodegenOutputs validates two independent codegen.Output values for
// byte-for-byte determinism, LF-only line endings, go/format idempotence
// (SHR-GATE-CG-002), and Go purity + Go 1.24 in-memory go/types checking
// (SHR-GATE-CG-003).
func CheckCodegenOutputs(label string, out1, out2 *codegen.Output) []Violation {
	var vs []Violation

	if out1 == nil || len(out1.Files) == 0 {
		return []Violation{{
			Code:    "SHR-GATE-CG-001",
			Check:   "codegen",
			File:    label,
			Message: "first codegen output has no files",
		}}
	}
	if out2 == nil || len(out2.Files) == 0 {
		return []Violation{{
			Code:    "SHR-GATE-CG-001",
			Check:   "codegen",
			File:    label,
			Message: "second codegen output has no files",
		}}
	}

	if len(out1.Files) != len(out2.Files) {
		vs = append(vs, Violation{
			Code:    "SHR-GATE-CG-002",
			Check:   "codegen",
			File:    label,
			Message: fmt.Sprintf("non-deterministic file count across runs: run1=%d, run2=%d", len(out1.Files), len(out2.Files)),
		})
	} else {
		for i := range out1.Files {
			f1 := out1.Files[i]
			f2 := out2.Files[i]
			if f1.Name != f2.Name {
				vs = append(vs, Violation{
					Code:    "SHR-GATE-CG-002",
					Check:   "codegen",
					File:    qualifyCodegenFile(label, f1.Name),
					Message: fmt.Sprintf("non-deterministic file name at index %d: run1=%q, run2=%q", i, f1.Name, f2.Name),
				})
				continue
			}
			if !bytes.Equal(f1.Content, f2.Content) {
				vs = append(vs, Violation{
					Code:    "SHR-GATE-CG-002",
					Check:   "codegen",
					File:    qualifyCodegenFile(label, f1.Name),
					Message: "non-deterministic file content across two independent codegen.Generate runs",
				})
			}
		}
	}

	for _, f := range out1.Files {
		qname := qualifyCodegenFile(label, f.Name)
		if bytes.Contains(f.Content, []byte("\r")) {
			vs = append(vs, Violation{
				Code:    "SHR-GATE-CG-002",
				Check:   "codegen",
				File:    qname,
				Message: `generated file contains CR (\r); emitted files must use LF-only line endings`,
			})
		}
		if strings.HasSuffix(f.Name, ".go") {
			formatted, fmtErr := format.Source(f.Content)
			if fmtErr != nil {
				vs = append(vs, Violation{
					Code:    "SHR-GATE-CG-002",
					Check:   "codegen",
					File:    qname,
					Message: fmt.Sprintf("go/format.Source failed: %v", fmtErr),
				})
			} else if !bytes.Equal(formatted, f.Content) {
				vs = append(vs, Violation{
					Code:    "SHR-GATE-CG-002",
					Check:   "codegen",
					File:    qname,
					Message: "generated Go file is not gofmt-canonical (go/format.Source is not idempotent)",
				})
			}
		}
	}

	for _, v := range CheckGeneratedGoFiles(out1.Files) {
		v.File = qualifyCodegenFile(label, v.File)
		vs = append(vs, v)
	}

	return vs
}

func qualifyCodegenFile(label, file string) string {
	if label == "" {
		return file
	}
	if file == "" {
		return label
	}
	return label + ":" + file
}
