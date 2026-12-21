package codegen

import (
	"context"
	"fmt"
	"os"
	"path/filepath"
	"strings"

	"github.com/sheerlang/sheer/internal/sir"
)

// BuildOptions configures `codegen.Build`, which generates standalone Pure Go
// 1.24+ sources and optionally compiles them into a static binary.
type BuildOptions struct {
	Options    Options
	OutputPath string // if non-empty, compile a standalone binary to this path
	EmitGoDir  string // if non-empty, persist generated Go sources into this directory
}

// Generate lowers a validated, error-free SIR program into deterministic
// standalone Pure Go 1.24+ source files (`go.mod`, `shr_runtime.go`, optional
// `shr_http_rt.go`, per-module `mNNNN_<slug>_shr.go`, and `shr_main.go`).
func Generate(prog *sir.Program, opts Options) (*Output, error) {
	return generateProgram(prog, opts)
}

// Build generates Go 1.24+ sources for prog, optionally writes them to
// opts.EmitGoDir, and compiles a static binary to opts.OutputPath when requested.
func Build(ctx context.Context, prog *sir.Program, opts BuildOptions) (*Output, error) {
	return buildBinary(ctx, prog, opts)
}

const codegenMarkerFile = ".sheer-codegen"

// WriteOutput writes every generated file in out into dir (creating dir if
// needed) and removes stale `m*_shr.go` / `shr_*.go` files left from earlier emits.
// To protect user directories, WriteOutput refuses to write into a non-empty
// directory that does not contain the `.sheer-codegen` marker file.
func WriteOutput(dir string, out *Output) error {
	if out == nil {
		return fmt.Errorf("codegen: nil output")
	}
	if info, statErr := os.Stat(dir); statErr == nil {
		if !info.IsDir() {
			return fmt.Errorf("codegen: output path %q exists and is not a directory", dir)
		}
		existing, err := os.ReadDir(dir)
		if err != nil {
			return fmt.Errorf("codegen: read output dir %q: %w", dir, err)
		}
		if len(existing) > 0 {
			hasMarker := false
			for _, ent := range existing {
				if !ent.IsDir() && ent.Name() == codegenMarkerFile {
					hasMarker = true
					break
				}
			}
			if !hasMarker {
				return fmt.Errorf("codegen: refusing to write into non-empty directory %q without %s marker", dir, codegenMarkerFile)
			}
		}
	} else if !os.IsNotExist(statErr) {
		return fmt.Errorf("codegen: stat output dir %q: %w", dir, statErr)
	}

	if err := os.MkdirAll(dir, 0o755); err != nil {
		return fmt.Errorf("codegen: create output dir %q: %w", dir, err)
	}

	keep := make(map[string]bool, len(out.Files)+1)
	keep[codegenMarkerFile] = true
	for _, f := range out.Files {
		keep[f.Name] = true
	}

	entries, err := os.ReadDir(dir)
	if err != nil {
		return fmt.Errorf("codegen: read output dir %q: %w", dir, err)
	}
	for _, ent := range entries {
		if ent.IsDir() {
			continue
		}
		name := ent.Name()
		if keep[name] {
			continue
		}
		if (strings.HasPrefix(name, "m") && strings.HasSuffix(name, "_shr.go")) ||
			(strings.HasPrefix(name, "shr_") && strings.HasSuffix(name, ".go")) {
			if rmErr := os.Remove(filepath.Join(dir, name)); rmErr != nil {
				return fmt.Errorf("codegen: remove stale file %q: %w", name, rmErr)
			}
		}
	}

	markerPath := filepath.Join(dir, codegenMarkerFile)
	if err := os.WriteFile(markerPath, []byte("sheer-codegen\n"), 0o644); err != nil {
		return fmt.Errorf("codegen: write %q: %w", markerPath, err)
	}

	for _, f := range out.Files {
		target := filepath.Join(dir, f.Name)
		if err := os.WriteFile(target, f.Content, 0o644); err != nil {
			return fmt.Errorf("codegen: write %q: %w", target, err)
		}
	}
	return nil
}
