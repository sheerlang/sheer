package codegen

import (
	"bytes"
	"context"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"

	"github.com/sheerlang/sheer/internal/sir"
)

func buildBinary(ctx context.Context, prog *sir.Program, opts BuildOptions) (*Output, error) {
	if ctx == nil {
		ctx = context.Background()
	}

	out, err := Generate(prog, opts.Options)
	if err != nil {
		return nil, err
	}

	workDir := opts.EmitGoDir
	if workDir == "" {
		tmpDir, mkErr := os.MkdirTemp("", "sheer-build-*")
		if mkErr != nil {
			return nil, fmt.Errorf("codegen: create temp build dir: %w", mkErr)
		}
		defer os.RemoveAll(tmpDir)
		workDir = tmpDir
	}

	if err := WriteOutput(workDir, out); err != nil {
		return nil, err
	}

	if opts.OutputPath == "" {
		return out, nil
	}

	absOut, err := filepath.Abs(opts.OutputPath)
	if err != nil {
		return nil, fmt.Errorf("codegen: resolve output path %q: %w", opts.OutputPath, err)
	}
	if err := os.MkdirAll(filepath.Dir(absOut), 0o755); err != nil {
		return nil, fmt.Errorf("codegen: create output parent dir for %q: %w", absOut, err)
	}

	cmd := exec.CommandContext(ctx,
		"go", "build",
		"-trimpath",
		"-buildvcs=false",
		"-ldflags=-buildid=",
		"-o", absOut,
		".",
	)
	cmd.Dir = workDir
	cmd.Env = isolatedGoBuildEnv()

	var stdout, stderr bytes.Buffer
	cmd.Stdout = &stdout
	cmd.Stderr = &stderr

	if runErr := cmd.Run(); runErr != nil {
		detail := strings.TrimSpace(stderr.String())
		if detail == "" {
			detail = strings.TrimSpace(stdout.String())
		}
		if detail != "" {
			return nil, fmt.Errorf("codegen: go build failed: %w\n%s", runErr, detail)
		}
		return nil, fmt.Errorf("codegen: go build failed: %w", runErr)
	}

	return out, nil
}

// isolatedGoBuildEnv builds a deterministic, isolated environment for `go build`
// (P1-9: CGO_ENABLED=0, GOWORK=off, GOFLAGS=, GOTOOLCHAIN=local, GOPROXY=off,
// plus GOAMD64=v1 when the effective target GOARCH is amd64).
func isolatedGoBuildEnv() []string {
	effectiveArch := os.Getenv("GOARCH")
	if effectiveArch == "" {
		effectiveArch = runtime.GOARCH
	}

	overrides := map[string]string{
		"CGO_ENABLED": "0",
		"GOWORK":      "off",
		"GOFLAGS":     "",
		"GOTOOLCHAIN": "local",
		"GOPROXY":     "off",
	}
	if effectiveArch == "amd64" {
		overrides["GOAMD64"] = "v1"
	}

	baseEnv := os.Environ()
	out := make([]string, 0, len(baseEnv)+len(overrides))
	for _, entry := range baseEnv {
		eq := strings.IndexByte(entry, '=')
		if eq <= 0 {
			continue
		}
		key := entry[:eq]
		upperKey := strings.ToUpper(key)
		if _, replaced := overrides[upperKey]; replaced {
			continue
		}
		out = append(out, entry)
	}
	// Append overrides in deterministic sorted order.
	overrideOrder := []string{"CGO_ENABLED", "GOAMD64", "GOFLAGS", "GOPROXY", "GOTOOLCHAIN", "GOWORK"}
	for _, k := range overrideOrder {
		if v, ok := overrides[k]; ok {
			out = append(out, k+"="+v)
		}
	}
	return out
}
