package sir

import (
	"strings"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/stdembed"
)

// embeddedStdFileInputs loads the compiler-embedded standard library sources
// from internal/stdembed and parses a FRESH CST per Program (L13: CST node
// pointers key per-Program maps such as ExprTypes and ResolvedRefs, so parsed
// CSTs must NEVER be cached or shared across Programs).
func embeddedStdFileInputs() ([]*FileInput, []cst.Diagnostic) {
	files, err := stdembed.Files()
	if err != nil {
		return nil, []cst.Diagnostic{{
			Code:     "SHR-STD-LAYOUT-001",
			Severity: cst.SeverityError,
			File:     "<std>",
			Span:     cst.Span{Start: cst.Pos{Line: 1, Column: 1}, End: cst.Pos{Line: 1, Column: 1}},
			Message:  "failed to load embedded standard library: " + err.Error(),
		}}
	}

	inputs := make([]*FileInput, 0, len(files))
	var diags []cst.Diagnostic

	for _, ef := range files {
		parsed, parseDiags := cst.Parse(ef.VirtualURI, ef.Source)
		if len(parseDiags) > 0 {
			diags = append(diags, parseDiags...)
		}
		if parsed == nil || parsed.Module == nil || len(parsed.Module.Path) == 0 {
			diags = append(diags, cst.Diagnostic{
				Code:     "SHR-STD-LAYOUT-001",
				Severity: cst.SeverityError,
				File:     ef.VirtualURI,
				Span:     cst.Span{Start: cst.Pos{Line: 1, Column: 1}, End: cst.Pos{Line: 1, Column: 1}},
				Message:  "embedded std file " + ef.RelPath + " is missing a valid `module` declaration",
			})
			continue
		}
		gotMod := strings.Join(parsed.Module.Path, ".")
		if gotMod != ef.ModulePath {
			diags = append(diags, cst.Diagnostic{
				Code:     "SHR-STD-LAYOUT-001",
				Severity: cst.SeverityError,
				File:     ef.VirtualURI,
				Span:     parsed.Module.Span,
				Message:  "embedded std file " + ef.RelPath + " declares module `" + gotMod + "`, expected `" + ef.ModulePath + "`",
			})
			continue
		}

		inputs = append(inputs, &FileInput{
			RelPath:     ef.VirtualURI,
			DisplayPath: ef.VirtualURI,
			File:        parsed,
			Package:     "std",
			IsTestFile:  false,
			IsExternal:  false,
			embeddedStd: true,
		})
	}

	return inputs, diags
}
