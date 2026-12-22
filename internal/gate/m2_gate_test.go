package gate

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/sheerlang/sheer/internal/stdembed"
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

func TestM3A_StdAlgoTestsGate(t *testing.T) {
	t.Run("real repo passes CheckStdAlgoTests", func(t *testing.T) {
		root := repoRoot(t)
		if vs := CheckStdAlgoTests(root); len(vs) != 0 {
			t.Fatalf("expected 0 SHR-GATE-STD-ALGO-001 violations on real repo, got: %v", vs)
		}
	})

	sampleSheerSrc := `module std.encoding.hex

pub struct HexCodec {}

pub fn HexCodec.new() -> HexCodec {
    return HexCodec {}
}

pub fn encode(data: Bytes) -> String {
    return ""
}

pub fn decode(text: String) -> Result<Bytes, String> {
    return Ok(Bytes.new())
}

fn internalHelper() -> Int32 {
    return 0
}
`

	t.Run("missing registry entry produces SHR-GATE-STD-ALGO-001", func(t *testing.T) {
		tmp := t.TempDir()
		manifest := &stdembed.VerifyManifest{
			Schema:      stdembed.ExpectedManifestSchema,
			SpecVersion: "0.0.3",
			Modules: []stdembed.ModuleVerifySpec{
				{
					Module:      "std.encoding.hex",
					File:        "std/encoding/hex.sheer",
					VerifyLevel: stdembed.VerifyLevelL2AlgoChecked,
					Rationale:   "algo checked",
				},
			},
		}
		vs := checkStdAlgoTestsWithManifest(tmp, manifest, map[string]StdAlgoTestSpec{}, func(string) (string, bool) {
			return sampleSheerSrc, true
		})
		if len(vs) != 1 || vs[0].Code != "SHR-GATE-STD-ALGO-001" {
			t.Fatalf("expected 1 SHR-GATE-STD-ALGO-001 violation for missing registry entry, got: %v", vs)
		}
	})

	t.Run("stale reverse-hygiene registry entry produces SHR-GATE-STD-ALGO-001", func(t *testing.T) {
		tmp := t.TempDir()
		manifest := &stdembed.VerifyManifest{
			Schema:      stdembed.ExpectedManifestSchema,
			SpecVersion: "0.0.3",
			Modules: []stdembed.ModuleVerifySpec{
				{
					Module:      "std.math",
					File:        "std/math.sheer",
					VerifyLevel: stdembed.VerifyLevelL2Proved,
				},
			},
		}
		reg := map[string]StdAlgoTestSpec{
			"std.math": {TestFile: "internal/codegen/fake_test.go"},
		}
		vs := checkStdAlgoTestsWithManifest(tmp, manifest, reg, func(string) (string, bool) {
			return sampleSheerSrc, true
		})
		if len(vs) != 1 || vs[0].Code != "SHR-GATE-STD-ALGO-001" {
			t.Fatalf("expected 1 SHR-GATE-STD-ALGO-001 violation for stale registry entry, got: %v", vs)
		}
	})

	t.Run("empty or missing func Test produces SHR-GATE-STD-ALGO-001", func(t *testing.T) {
		tmp := t.TempDir()
		testDir := filepath.Join(tmp, "internal", "codegen")
		if err := os.MkdirAll(testDir, 0o755); err != nil {
			t.Fatalf("mkdir: %v", err)
		}
		emptyPath := filepath.Join(testDir, "empty_test.go")
		if err := os.WriteFile(emptyPath, []byte("   \n"), 0o644); err != nil {
			t.Fatalf("write empty_test.go: %v", err)
		}
		vsEmpty := checkStdAlgoModule(tmp, "std.encoding.hex", sampleSheerSrc, StdAlgoTestSpec{
			TestFile: "internal/codegen/empty_test.go",
		})
		if !hasCode(vsEmpty, "SHR-GATE-STD-ALGO-001") {
			t.Fatalf("expected SHR-GATE-STD-ALGO-001 for empty test file, got: %v", vsEmpty)
		}

		noTestPath := filepath.Join(testDir, "notest_test.go")
		noTestSrc := `package codegen

import "encoding/hex"

var _ = hex.EncodeToString

func helper() {
	_ = "HexCodec.new encode decode"
}
`
		if err := os.WriteFile(noTestPath, []byte(noTestSrc), 0o644); err != nil {
			t.Fatalf("write notest_test.go: %v", err)
		}
		vsNoTest := checkStdAlgoModule(tmp, "std.encoding.hex", sampleSheerSrc, StdAlgoTestSpec{
			TestFile: "internal/codegen/notest_test.go",
		})
		if !hasCode(vsNoTest, "SHR-GATE-STD-ALGO-001") {
			t.Fatalf("expected SHR-GATE-STD-ALGO-001 when func Test...(*testing.T) is missing, got: %v", vsNoTest)
		}
	})

	t.Run("missing oracle import and RFC markers produces SHR-GATE-STD-ALGO-001", func(t *testing.T) {
		tmp := t.TempDir()
		testDir := filepath.Join(tmp, "internal", "codegen")
		if err := os.MkdirAll(testDir, 0o755); err != nil {
			t.Fatalf("mkdir: %v", err)
		}
		noOracleSrc := `package codegen

import "testing"

func TestHex(t *testing.T) {
	_ = "HexCodec.new encode decode"
}
`
		if err := os.WriteFile(filepath.Join(testDir, "nooracle_test.go"), []byte(noOracleSrc), 0o644); err != nil {
			t.Fatalf("write nooracle_test.go: %v", err)
		}
		vs := checkStdAlgoModule(tmp, "std.encoding.hex", sampleSheerSrc, StdAlgoTestSpec{
			TestFile: "internal/codegen/nooracle_test.go",
		})
		if !hasCode(vs, "SHR-GATE-STD-ALGO-001") {
			t.Fatalf("expected SHR-GATE-STD-ALGO-001 when oracle import and RFC markers are missing, got: %v", vs)
		}

		// With RFCMarkers specified but absent from source -> still fails.
		vsMissingMarker := checkStdAlgoModule(tmp, "std.encoding.hex", sampleSheerSrc, StdAlgoTestSpec{
			TestFile:   "internal/codegen/nooracle_test.go",
			RFCMarkers: []string{"RFC 4648"},
		})
		if !hasCode(vsMissingMarker, "SHR-GATE-STD-ALGO-001") {
			t.Fatalf("expected SHR-GATE-STD-ALGO-001 when declared RFC marker is missing, got: %v", vsMissingMarker)
		}
	})

	t.Run("missing exported pub fn coverage produces SHR-GATE-STD-ALGO-001", func(t *testing.T) {
		tmp := t.TempDir()
		testDir := filepath.Join(tmp, "internal", "codegen")
		if err := os.MkdirAll(testDir, 0o755); err != nil {
			t.Fatalf("mkdir: %v", err)
		}
		partialSrc := `package codegen

import (
	"encoding/hex"
	"testing"
)

func TestHexPartial(t *testing.T) {
	_ = hex.EncodeToString(nil)
	_ = "import std.encoding.hex.{HexCodec, encode}\nlet c = HexCodec.new(); let s = encode(b)"
}
`
		if err := os.WriteFile(filepath.Join(testDir, "partial_test.go"), []byte(partialSrc), 0o644); err != nil {
			t.Fatalf("write partial_test.go: %v", err)
		}
		vs := checkStdAlgoModule(tmp, "std.encoding.hex", sampleSheerSrc, StdAlgoTestSpec{
			TestFile: "internal/codegen/partial_test.go",
		})
		if len(vs) != 1 || vs[0].Code != "SHR-GATE-STD-ALGO-001" || !strings.Contains(vs[0].Message, `"decode"`) {
			t.Fatalf("expected 1 SHR-GATE-STD-ALGO-001 violation mentioning missing pub fn decode, got: %v", vs)
		}
	})

	t.Run("Go comments and sibling-module functions do not satisfy per-module Sheer call check", func(t *testing.T) {
		tmp := t.TempDir()
		testDir := filepath.Join(tmp, "internal", "codegen")
		if err := os.MkdirAll(testDir, 0o755); err != nil {
			t.Fatalf("mkdir: %v", err)
		}
		gamedSrc := `package codegen

import (
	"encoding/hex"
	"testing"
)

// HexCodec.new() encode() decode() in a Go comment must not count!
func TestOtherModule(t *testing.T) {
	_ = hex.EncodeToString(nil)
	const other = "import std.encoding.base64.{encode, decode}\nlet s = encode(b); let r = decode(s)"
	_ = other
}

func TestHexMissingDecode(t *testing.T) {
	const src = "import std.encoding.hex.{HexCodec, encode}\nlet c = HexCodec.new(); let s = encode(b)"
	_ = src
}
`
		if err := os.WriteFile(filepath.Join(testDir, "gamed_test.go"), []byte(gamedSrc), 0o644); err != nil {
			t.Fatalf("write gamed_test.go: %v", err)
		}
		vs := checkStdAlgoModule(tmp, "std.encoding.hex", sampleSheerSrc, StdAlgoTestSpec{
			TestFile:             "internal/codegen/gamed_test.go",
			ExpectedOracleImport: "encoding/hex",
		})
		if len(vs) != 1 || vs[0].Code != "SHR-GATE-STD-ALGO-001" || !strings.Contains(vs[0].Message, `"decode"`) {
			t.Fatalf("expected 1 SHR-GATE-STD-ALGO-001 violation rejecting gamed coverage for decode, got: %v", vs)
		}
	})

	t.Run("complete test file with Go oracle import and all pub fn names passes with 0 violations", func(t *testing.T) {
		tmp := t.TempDir()
		testDir := filepath.Join(tmp, "internal", "codegen")
		if err := os.MkdirAll(testDir, 0o755); err != nil {
			t.Fatalf("mkdir: %v", err)
		}
		fullSrc := `package codegen

import (
	"encoding/hex"
	"testing"
)

func TestHexDiff(t *testing.T) {
	_ = hex.EncodeToString(nil)
	const src = "import std.encoding.hex.{HexCodec, encode, decode}\nlet c = HexCodec.new(); let s = encode(b); let r = decode(s)"
	_ = src
}
`
		if err := os.WriteFile(filepath.Join(testDir, "full_test.go"), []byte(fullSrc), 0o644); err != nil {
			t.Fatalf("write full_test.go: %v", err)
		}
		vs := checkStdAlgoModule(tmp, "std.encoding.hex", sampleSheerSrc, StdAlgoTestSpec{
			TestFile:             "internal/codegen/full_test.go",
			ExpectedOracleImport: "encoding/hex",
			OracleNote:           "Go encoding/hex",
		})
		if len(vs) != 0 {
			t.Fatalf("expected 0 violations for complete test file, got: %v", vs)
		}
	})

	t.Run("complete test file with RFCMarkers and all pub fn names passes with 0 violations", func(t *testing.T) {
		tmp := t.TempDir()
		testDir := filepath.Join(tmp, "internal", "codegen")
		if err := os.MkdirAll(testDir, 0o755); err != nil {
			t.Fatalf("mkdir: %v", err)
		}
		rfcSrc := `package codegen

import "testing"

// RFC 4648 Section 10 test vectors.
func TestHexRFC(t *testing.T) {
	const src = "import std.encoding.hex.{HexCodec, encode, decode}\nlet c = HexCodec.new(); let s = encode(b); let r = decode(s)"
	_ = src
}
`
		if err := os.WriteFile(filepath.Join(testDir, "rfc_test.go"), []byte(rfcSrc), 0o644); err != nil {
			t.Fatalf("write rfc_test.go: %v", err)
		}
		vs := checkStdAlgoModule(tmp, "std.encoding.hex", sampleSheerSrc, StdAlgoTestSpec{
			TestFile:   "internal/codegen/rfc_test.go",
			RFCMarkers: []string{"RFC 4648"},
		})
		if len(vs) != 0 {
			t.Fatalf("expected 0 violations for RFC-marked test file, got: %v", vs)
		}
	})
}
