package gate

import (
	"os"
	"path/filepath"
	"testing"
)

func TestCheckSIRResolvedRefs(t *testing.T) {
	t.Run("catches direct strings.Join, concat, fmt.Sprintf, local vars, and ModuleByPath indexing", func(t *testing.T) {
		src := `package interp

import (
	"fmt"
	"strings"
)

type Ref struct {
	Module string
}

type Prog struct {
	ModuleByPath map[string]int
}

func (p *Prog) CanonicalModule(m string) int { return 0 }
func (p *Prog) LookupType(m, n string) int   { return 0 }

func bad(prog *Prog, parts []string, a, b string, ref Ref) {
	_ = prog.CanonicalModule(strings.Join(parts, "."))
	_ = prog.LookupType(a+"."+b, "T")
	_ = prog.CanonicalModule(fmt.Sprintf("%s.%s", a, b))
	_ = prog.ModuleByPath[ref.Module]

	joined := strings.Join(parts, ".")
	_ = prog.CanonicalModule(joined)

	var built string
	built = a + "." + b
	_ = prog.LookupType(built, "T")

	grown := a
	grown += "." + b
	_ = prog.CanonicalModule(grown)

	m := prog.ModuleByPath
	_ = m[ref.Module]
}
`
		vs := CheckSIRResolvedRefsFile("internal/interp/bad.go", []byte(src))
		count := 0
		for _, v := range vs {
			if v.Code == "SHR-GATE-SIR-001" && v.Check == "sir-refs" {
				count++
			}
		}
		if count != 8 {
			t.Fatalf("expected 8 SHR-GATE-SIR-001 violations, got %d: %v", count, vs)
		}
	})

	t.Run("allows pre-resolved ref.Module and safe indexing expressions", func(t *testing.T) {
		src := `package interp

type Ref struct {
	Module string
}

type Prog struct{}

func (p *Prog) CanonicalModule(m string) int { return 0 }
func (p *Prog) LookupType(m, n string) int   { return 0 }

func good(prog *Prog, ref Ref, refs []Ref, i int) {
	_ = prog.CanonicalModule(ref.Module)
	_ = prog.LookupType(ref.Module, "T")
	_ = prog.CanonicalModule(refs[i+1].Module)

	modPath := ref.Module
	_ = prog.CanonicalModule(modPath)
	_ = prog.LookupType(modPath, "T")
}
`
		vs := CheckSIRResolvedRefsFile("internal/interp/good.go", []byte(src))
		if len(vs) != 0 {
			t.Fatalf("expected 0 violations for pre-resolved SIR refs, got: %v", vs)
		}
	})

	t.Run("excludes internal/sir/resolve.go, typecheck.go, and *_test.go, allows ModuleByPath inside internal/sir/", func(t *testing.T) {
		tmp := t.TempDir()
		sirDir := filepath.Join(tmp, "internal", "sir")
		interpDir := filepath.Join(tmp, "internal", "interp")
		if err := os.MkdirAll(sirDir, 0o755); err != nil {
			t.Fatalf("mkdir sir: %v", err)
		}
		if err := os.MkdirAll(interpDir, 0o755); err != nil {
			t.Fatalf("mkdir interp: %v", err)
		}

		// Allowed inside internal/sir/types.go (ModuleByPath indexing is allowed in internal/sir/).
		typesSrc := `package sir
type Program struct{ ModuleByPath map[string]int }
func (p *Program) CanonicalModule(m string) int { return p.ModuleByPath[m] }
`
		// Excluded files resolve.go and typecheck.go.
		excludedSrc := `package sir
import "strings"
func f(p *Program, parts []string) { _ = p.CanonicalModule(strings.Join(parts, ".")) }
`
		// Ignored *_test.go in interp.
		testSrc := `package interp
import "strings"
func TestHelper(p interface{ CanonicalModule(string) int }, parts []string) {
	_ = p.CanonicalModule(strings.Join(parts, "."))
}
`
		// Checked non-resolution SIR file link.go must still reject strings.Join into CanonicalModule.
		badLinkSrc := `package sir
import "strings"
func badLink(p *Program, parts []string) {
	_ = p.CanonicalModule(strings.Join(parts, "."))
}
`
		if err := os.WriteFile(filepath.Join(sirDir, "types.go"), []byte(typesSrc), 0o644); err != nil {
			t.Fatalf("write types.go: %v", err)
		}
		if err := os.WriteFile(filepath.Join(sirDir, "resolve.go"), []byte(excludedSrc), 0o644); err != nil {
			t.Fatalf("write resolve.go: %v", err)
		}
		if err := os.WriteFile(filepath.Join(sirDir, "typecheck.go"), []byte(excludedSrc), 0o644); err != nil {
			t.Fatalf("write typecheck.go: %v", err)
		}
		if err := os.WriteFile(filepath.Join(interpDir, "foo_test.go"), []byte(testSrc), 0o644); err != nil {
			t.Fatalf("write foo_test.go: %v", err)
		}
		if err := os.WriteFile(filepath.Join(sirDir, "link.go"), []byte(badLinkSrc), 0o644); err != nil {
			t.Fatalf("write link.go: %v", err)
		}

		vs := CheckSIRResolvedRefs(tmp)
		if len(vs) != 1 {
			t.Fatalf("expected exactly 1 SHR-GATE-SIR-001 violation (only internal/sir/link.go), got %d: %v", len(vs), vs)
		}
		if vs[0].Code != "SHR-GATE-SIR-001" || vs[0].File != "internal/sir/link.go" {
			t.Fatalf("unexpected violation: %+v", vs[0])
		}
	})
}

func TestCheckGitSafety(t *testing.T) {
	t.Run("catches archive/tar import, exec.Command git archive, CommandContext git archive, and helper literal", func(t *testing.T) {
		src := `package verify

import (
	"archive/tar"
	"context"
	"os/exec"
)

var _ = tar.NewReader

func bad(ctx context.Context, gitBin string) {
	_ = exec.Command("git", "archive", "--format=tar", "HEAD")
	_ = exec.CommandContext(ctx, gitBin, "-C", ".", "archive", "HEAD")
	args := []string{"-C", ".", "archive", "HEAD"}
	_ = exec.Command("git", args...)
	const helper = "git archive --format=tar HEAD"
	_ = helper
}
`
		vs := CheckGitSafetyFile("internal/verify/bad.go", []byte(src))
		count := 0
		for _, v := range vs {
			if v.Code == "SHR-GATE-GIT-001" && v.Check == "git-safety" {
				count++
			}
		}
		if count != 5 {
			t.Fatalf("expected 5 SHR-GATE-GIT-001 violations, got %d: %v", count, vs)
		}
	})

	t.Run("allows git ls-tree and cat-file --batch", func(t *testing.T) {
		src := `package verify

import (
	"context"
	"os/exec"
)

func good(ctx context.Context, gitBin, repo, oid string) {
	_ = exec.Command("git", "ls-tree", "-r", "-z", "--full-tree", oid)
	_ = exec.CommandContext(ctx, gitBin, "-C", repo, "cat-file", "--batch")
	_ = exec.Command("git", "--no-replace-objects", "rev-parse", "--verify", oid)
}
`
		vs := CheckGitSafetyFile("internal/verify/good.go", []byte(src))
		if len(vs) != 0 {
			t.Fatalf("expected 0 violations for safe git ls-tree/cat-file commands, got: %v", vs)
		}
	})

	t.Run("scans internal/ and cmd/, excludes internal/gate/ and *_test.go", func(t *testing.T) {
		tmp := t.TempDir()
		gateDir := filepath.Join(tmp, "internal", "gate")
		cmdDir := filepath.Join(tmp, "cmd", "tool")
		if err := os.MkdirAll(gateDir, 0o755); err != nil {
			t.Fatalf("mkdir gate: %v", err)
		}
		if err := os.MkdirAll(cmdDir, 0o755); err != nil {
			t.Fatalf("mkdir cmd: %v", err)
		}

		// Ignored because it lives under internal/gate/.
		gateSrc := `package gate
import "archive/tar"
var _ = tar.NewReader
const s = "git archive"
`
		// Ignored because it is a *_test.go file.
		testSrc := `package main
import "archive/tar"
var _ = tar.NewReader
`
		// Caught because it is a non-test file under cmd/.
		cmdSrc := `package main
import "os/exec"
func main() { _ = exec.Command("git", "archive", "HEAD") }
`
		if err := os.WriteFile(filepath.Join(gateDir, "self.go"), []byte(gateSrc), 0o644); err != nil {
			t.Fatalf("write gate self.go: %v", err)
		}
		if err := os.WriteFile(filepath.Join(cmdDir, "main_test.go"), []byte(testSrc), 0o644); err != nil {
			t.Fatalf("write main_test.go: %v", err)
		}
		if err := os.WriteFile(filepath.Join(cmdDir, "main.go"), []byte(cmdSrc), 0o644); err != nil {
			t.Fatalf("write main.go: %v", err)
		}

		vs := CheckGitSafety(tmp)
		if len(vs) != 1 {
			t.Fatalf("expected exactly 1 SHR-GATE-GIT-001 violation (only cmd/tool/main.go), got %d: %v", len(vs), vs)
		}
		if vs[0].Code != "SHR-GATE-GIT-001" || vs[0].File != "cmd/tool/main.go" {
			t.Fatalf("unexpected violation: %+v", vs[0])
		}
	})
}
