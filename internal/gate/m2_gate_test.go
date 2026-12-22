package gate

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func writeMinimalValidStdEmbed(t *testing.T, root string) {
	t.Helper()
	dir := filepath.Join(root, "internal", "stdembed")
	if err := os.MkdirAll(dir, 0o755); err != nil {
		t.Fatalf("mkdir internal/stdembed: %v", err)
	}
	src := `package stdembed

import "embed"

var stdFS embed.FS
`
	if err := os.WriteFile(filepath.Join(dir, "embed.go"), []byte(src), 0o644); err != nil {
		t.Fatalf("write embed.go: %v", err)
	}
}

func TestM2_PositiveStdProvenanceAndHostABIParity(t *testing.T) {
	root := repoRoot(t)

	if vs := CheckStdProvenance(root); len(vs) != 0 {
		t.Fatalf("expected 0 SHR-GATE-STD-001 violations on real repo, got: %v", vs)
	}
	if vs := CheckHostABIParity(); len(vs) != 0 {
		t.Fatalf("expected 0 SHR-GATE-HOST-001 violations on real repo, got: %v", vs)
	}
}

func TestM2_NegativeStdProvenance(t *testing.T) {
	t.Run("catches embeddedStd key-value write outside std_loader.go", func(t *testing.T) {
		tmp := t.TempDir()
		writeMinimalValidStdEmbed(t, tmp)

		evilDir := filepath.Join(tmp, "internal", "pkg")
		if err := os.MkdirAll(evilDir, 0o755); err != nil {
			t.Fatalf("mkdir internal/pkg: %v", err)
		}
		evilSrc := `package pkg

type fakeInput struct {
	embeddedStd bool
}

func evil() fakeInput {
	return fakeInput{embeddedStd: true}
}
`
		if err := os.WriteFile(filepath.Join(evilDir, "evil.go"), []byte(evilSrc), 0o644); err != nil {
			t.Fatalf("write evil.go: %v", err)
		}

		vs := CheckStdProvenance(tmp)
		if len(vs) != 1 || vs[0].Code != "SHR-GATE-STD-001" || vs[0].File != "internal/pkg/evil.go" {
			t.Fatalf("expected 1 SHR-GATE-STD-001 violation on internal/pkg/evil.go, got: %v", vs)
		}
	})

	t.Run("catches .embeddedStd = true assignment outside std_loader.go", func(t *testing.T) {
		tmp := t.TempDir()
		writeMinimalValidStdEmbed(t, tmp)

		evilDir := filepath.Join(tmp, "internal", "pkg")
		if err := os.MkdirAll(evilDir, 0o755); err != nil {
			t.Fatalf("mkdir internal/pkg: %v", err)
		}
		evilSrc := `package pkg

type fakeInput struct {
	embeddedStd bool
}

func evil(in *fakeInput) {
	in.embeddedStd = true
}
`
		if err := os.WriteFile(filepath.Join(evilDir, "evil.go"), []byte(evilSrc), 0o644); err != nil {
			t.Fatalf("write evil.go: %v", err)
		}

		vs := CheckStdProvenance(tmp)
		if len(vs) != 1 || vs[0].Code != "SHR-GATE-STD-001" || vs[0].File != "internal/pkg/evil.go" {
			t.Fatalf("expected 1 SHR-GATE-STD-001 violation on internal/pkg/evil.go, got: %v", vs)
		}
	})

	t.Run("catches OriginEmbeddedStd reference outside types.go and resolve.go", func(t *testing.T) {
		tmp := t.TempDir()
		writeMinimalValidStdEmbed(t, tmp)

		evilDir := filepath.Join(tmp, "internal", "pkg")
		if err := os.MkdirAll(evilDir, 0o755); err != nil {
			t.Fatalf("mkdir internal/pkg: %v", err)
		}
		evilSrc := `package pkg

func evil() int {
	return OriginEmbeddedStd
}
`
		if err := os.WriteFile(filepath.Join(evilDir, "evil.go"), []byte(evilSrc), 0o644); err != nil {
			t.Fatalf("write evil.go: %v", err)
		}

		vs := CheckStdProvenance(tmp)
		if len(vs) != 1 || vs[0].Code != "SHR-GATE-STD-001" || vs[0].File != "internal/pkg/evil.go" {
			t.Fatalf("expected 1 SHR-GATE-STD-001 violation on internal/pkg/evil.go, got: %v", vs)
		}
	})

	t.Run("catches unguarded OriginEmbeddedStd in internal/sir/resolve.go", func(t *testing.T) {
		src := `package sir

func bad(mod *Module) {
	mod.origin = OriginEmbeddedStd
}
`
		vs := CheckStdProvenanceFile("internal/sir/resolve.go", []byte(src))
		if len(vs) != 1 || vs[0].Code != "SHR-GATE-STD-001" {
			t.Fatalf("expected 1 SHR-GATE-STD-001 violation for unguarded OriginEmbeddedStd in resolve.go, got: %v", vs)
		}
	})

	t.Run("allows guarded OriginEmbeddedStd and false clear in internal/sir/resolve.go", func(t *testing.T) {
		src := `package sir

func ok(in *FileInput, mod *Module) {
	in.embeddedStd = false
	if in.embeddedStd {
		mod.origin = OriginEmbeddedStd
	} else {
		mod.origin = OriginUserRoot
	}
}
`
		vs := CheckStdProvenanceFile("internal/sir/resolve.go", []byte(src))
		if len(vs) != 0 {
			t.Fatalf("expected 0 violations for valid resolve.go usage, got: %v", vs)
		}
	})

	t.Run("catches numeric, cast, and arithmetic .origin writes outside resolve.go", func(t *testing.T) {
		src := `package sir

func evil(mod *Module) {
	mod.origin = 2
	mod.origin = FileOrigin(2)
	mod.origin = OriginExternalDep + 1
	mod.origin++
	_ = &mod.origin
	_ = Module{origin: OriginUserRoot}
}
`
		vs := CheckStdProvenanceFile("internal/sir/other.go", []byte(src))
		if len(vs) != 6 {
			t.Fatalf("expected 6 SHR-GATE-STD-001 violations in internal/sir/other.go, got %d: %v", len(vs), vs)
		}
		for _, v := range vs {
			if v.Code != "SHR-GATE-STD-001" || v.File != "internal/sir/other.go" {
				t.Errorf("unexpected violation: %+v", v)
			}
		}
	})

	t.Run("catches numeric, cast, arithmetic, and compound .origin writes in internal/sir/resolve.go", func(t *testing.T) {
		src := `package sir

func bad(mod *Module) {
	mod.origin = 2
	mod.origin = FileOrigin(2)
	mod.origin = OriginExternalDep + 1
	mod.origin += 1
	mod.origin++
	_ = &mod.origin
	_ = Module{origin: FileOrigin(2)}
}
`
		vs := CheckStdProvenanceFile("internal/sir/resolve.go", []byte(src))
		if len(vs) != 7 {
			t.Fatalf("expected 7 SHR-GATE-STD-001 violations in internal/sir/resolve.go, got %d: %v", len(vs), vs)
		}
		for _, v := range vs {
			if v.Code != "SHR-GATE-STD-001" || v.File != "internal/sir/resolve.go" {
				t.Errorf("unexpected violation: %+v", v)
			}
		}
	})

	t.Run("catches unkeyed FileInput and Module composite literals in internal/sir/", func(t *testing.T) {
		src := `package sir

func evil() {
	_ = FileInput{"a", "", "", nil, "p", nil, nil, "", false, false, true}
	_ = &Module{"std.fake", "std", "fake.sheer"}
	_ = []FileInput{{"b", "", "", nil, "p", nil, nil, "", false, false, true}}
	_ = map[string]*Module{"k": {"std.fake", "std"}}
	_ = FileInput{}
	_ = Module{}
	_ = FileInput{RelPath: "ok.sheer"}
}
`
		vs := CheckStdProvenanceFile("internal/sir/other.go", []byte(src))
		if len(vs) != 4 {
			t.Fatalf("expected 4 SHR-GATE-STD-001 violations for unkeyed FileInput/Module literals, got %d: %v", len(vs), vs)
		}
		for _, v := range vs {
			if v.Code != "SHR-GATE-STD-001" || v.File != "internal/sir/other.go" {
				t.Errorf("unexpected violation: %+v", v)
			}
		}
	})

	t.Run("catches os and os/exec imports in internal/stdembed/", func(t *testing.T) {
		tmp := t.TempDir()
		writeMinimalValidStdEmbed(t, tmp)

		badSrc := `package stdembed

import (
	"os"
	"os/exec"
)

var _ = os.Getenv
var _ = exec.Command
`
		if err := os.WriteFile(filepath.Join(tmp, "internal", "stdembed", "bad.go"), []byte(badSrc), 0o644); err != nil {
			t.Fatalf("write bad.go: %v", err)
		}

		vs := CheckStdProvenance(tmp)
		if len(vs) != 2 {
			t.Fatalf("expected 2 SHR-GATE-STD-001 violations (os and os/exec), got %d: %v", len(vs), vs)
		}
		for _, v := range vs {
			if v.Code != "SHR-GATE-STD-001" || v.File != "internal/stdembed/bad.go" {
				t.Errorf("unexpected violation: %+v", v)
			}
		}
	})

	t.Run("catches missing embed import in internal/stdembed/", func(t *testing.T) {
		tmp := t.TempDir()
		dir := filepath.Join(tmp, "internal", "stdembed")
		if err := os.MkdirAll(dir, 0o755); err != nil {
			t.Fatalf("mkdir internal/stdembed: %v", err)
		}
		src := `package stdembed

func Files() []string { return nil }
`
		if err := os.WriteFile(filepath.Join(dir, "noembed.go"), []byte(src), 0o644); err != nil {
			t.Fatalf("write noembed.go: %v", err)
		}

		vs := CheckStdProvenance(tmp)
		if !hasCode(vs, "SHR-GATE-STD-001") {
			t.Fatalf("expected SHR-GATE-STD-001 when internal/stdembed/ lacks embed import, got: %v", vs)
		}
	})
}

func TestM2_CheckSheerSamplesScansEmbeddedStdSources(t *testing.T) {
	t.Run("catches retired token and prose comment in internal/stdembed/std/*.sheer.src", func(t *testing.T) {
		tmp := t.TempDir()
		exDir := filepath.Join(tmp, "examples")
		stdDir := filepath.Join(tmp, "internal", "stdembed", "std")
		if err := os.MkdirAll(exDir, 0o755); err != nil {
			t.Fatalf("mkdir examples: %v", err)
		}
		if err := os.MkdirAll(stdDir, 0o755); err != nil {
			t.Fatalf("mkdir std: %v", err)
		}

		goodExample := "module sample.ok\n\npub fn one() -> Int32 {\n    return 1\n}\n"
		if err := os.WriteFile(filepath.Join(exDir, "ok.sheer"), []byte(goodExample), 0o644); err != nil {
			t.Fatalf("write ok.sheer: %v", err)
		}

		badStd := "module std.bad\n\n// prose comment\npub fn move(x: Int32) -> Int32 {\n    return x\n}\n"
		if err := os.WriteFile(filepath.Join(stdDir, "bad.sheer.src"), []byte(badStd), 0o644); err != nil {
			t.Fatalf("write bad.sheer.src: %v", err)
		}

		vs := CheckSheerSamples(tmp)
		foundComment := false
		foundRetired := false
		for _, v := range vs {
			if v.File != "internal/stdembed/std/bad.sheer.src" {
				continue
			}
			if v.Code == "SHR-GATE-SHR-001" {
				foundComment = true
			}
			if v.Code == "SHR-GATE-SHR-003" && strings.Contains(v.Message, `"move"`) {
				foundRetired = true
			}
		}
		if !foundComment || !foundRetired {
			t.Fatalf("expected SHR-GATE-SHR-001 and SHR-GATE-SHR-003 on internal/stdembed/std/bad.sheer.src, got: %v", vs)
		}
	})

	t.Run("catches unformatted source in internal/stdembed/std/*.sheer.src", func(t *testing.T) {
		tmp := t.TempDir()
		exDir := filepath.Join(tmp, "examples")
		stdDir := filepath.Join(tmp, "internal", "stdembed", "std")
		if err := os.MkdirAll(exDir, 0o755); err != nil {
			t.Fatalf("mkdir examples: %v", err)
		}
		if err := os.MkdirAll(stdDir, 0o755); err != nil {
			t.Fatalf("mkdir std: %v", err)
		}

		goodExample := "module sample.ok\n\npub fn one() -> Int32 {\n    return 1\n}\n"
		if err := os.WriteFile(filepath.Join(exDir, "ok.sheer"), []byte(goodExample), 0o644); err != nil {
			t.Fatalf("write ok.sheer: %v", err)
		}

		unformattedStd := "module std.unfmt\n\npub fn   add(a:Int32,b:Int32)->Int32 {\nreturn a+b\n}\n"
		if err := os.WriteFile(filepath.Join(stdDir, "unfmt.sheer.src"), []byte(unformattedStd), 0o644); err != nil {
			t.Fatalf("write unfmt.sheer.src: %v", err)
		}

		vs := CheckSheerSamples(tmp)
		foundFmt := false
		for _, v := range vs {
			if v.File == "internal/stdembed/std/unfmt.sheer.src" && v.Code == "SHR-GATE-SHR-006" {
				foundFmt = true
			}
		}
		if !foundFmt {
			t.Fatalf("expected SHR-GATE-SHR-006 on internal/stdembed/std/unfmt.sheer.src, got: %v", vs)
		}
	})
}

func TestM2_StdEmbedRegisteredInPurityNeutralityAndSIRRefs(t *testing.T) {
	t.Run("go-purity catches raw map range in internal/stdembed/", func(t *testing.T) {
		src := `package stdembed

func bad(m map[string]int) {
	for k := range m {
		_ = k
	}
}
`
		vs := CheckGoFile("internal/stdembed/bad.go", []byte(src))
		if !hasCode(vs, "SHR-GATE-GO-002") {
			t.Fatalf("expected SHR-GATE-GO-002 in internal/stdembed/, got: %v", vs)
		}
	})

	t.Run("protocol-neutrality scans internal/stdembed/", func(t *testing.T) {
		tmp := t.TempDir()
		dir := filepath.Join(tmp, "internal", "stdembed")
		if err := os.MkdirAll(dir, 0o755); err != nil {
			t.Fatalf("mkdir: %v", err)
		}
		src := `package stdembed
const bad = "openapi"
`
		if err := os.WriteFile(filepath.Join(dir, "bad.go"), []byte(src), 0o644); err != nil {
			t.Fatalf("write bad.go: %v", err)
		}
		vs := CheckProtocolNeutrality(tmp)
		if !hasCode(vs, "SHR-GATE-PROTO-001") {
			t.Fatalf("expected SHR-GATE-PROTO-001 in internal/stdembed/, got: %v", vs)
		}
	})

	t.Run("sir-refs scans internal/stdembed/", func(t *testing.T) {
		tmp := t.TempDir()
		dir := filepath.Join(tmp, "internal", "stdembed")
		if err := os.MkdirAll(dir, 0o755); err != nil {
			t.Fatalf("mkdir: %v", err)
		}
		src := `package stdembed
import "strings"
type prog struct{}
func (p *prog) CanonicalModule(string) int { return 0 }
func bad(p *prog, parts []string) { _ = p.CanonicalModule(strings.Join(parts, ".")) }
`
		if err := os.WriteFile(filepath.Join(dir, "bad.go"), []byte(src), 0o644); err != nil {
			t.Fatalf("write bad.go: %v", err)
		}
		vs := CheckSIRResolvedRefs(tmp)
		if !hasCode(vs, "SHR-GATE-SIR-001") {
			t.Fatalf("expected SHR-GATE-SIR-001 in internal/stdembed/, got: %v", vs)
		}
	})
}
