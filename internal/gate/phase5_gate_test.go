package gate

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/pkg"
	"github.com/sheerlang/sheer/internal/verify"
	"github.com/sheerlang/sheer/internal/vir"
)

const testPhase5Manifest = `[package]
name = "gate-phase5-test"
version = "0.0.1"
edition = "2026"

[layers.domain]
paths = ["examples/domain/**"]
allow_std = ["std.text.*", "std.collections.*", "std.encoding.*"]
allow_effects = []

[layers.workflow]
paths = ["examples/workflow/**"]
depends_on = ["domain"]
allow_std = ["std.text.*", "std.collections.*", "std.encoding.*", "std.time.clock.*", "std.random.*"]
allow_effects = ["suspends", "stateful", "self.*", "std.time.clock.*", "std.random.*"]
allow_actors = true

[layers.service]
paths = ["examples/service/**"]
depends_on = ["domain", "workflow"]
allow_std = ["*"]
allow_deps = ["*"]
allow_effects = ["*"]
allow_actors = true
allow_main = true
public_boundary = true
`

func writePhase5TestWorkspace(t *testing.T, relPath, src string) string {
	t.Helper()
	tmp := t.TempDir()
	if err := os.WriteFile(filepath.Join(tmp, "sheer.toml"), []byte(testPhase5Manifest), 0o644); err != nil {
		t.Fatalf("write sheer.toml: %v", err)
	}
	full := filepath.Join(tmp, filepath.FromSlash(relPath))
	if err := os.MkdirAll(filepath.Dir(full), 0o755); err != nil {
		t.Fatalf("mkdir %s: %v", filepath.Dir(full), err)
	}
	if err := os.WriteFile(full, []byte(src), 0o644); err != nil {
		t.Fatalf("write %s: %v", relPath, err)
	}
	prog, _, err := pkg.CheckDir(tmp, pkg.LoadOptions{})
	if err != nil {
		t.Fatalf("expected test workspace to pass SIR check, got err: %v", err)
	}
	if prog == nil || cst.HasErrors(prog.Diagnostics) {
		t.Fatalf("expected test workspace to pass SIR check with 0 errors, got: %v", prog.Diagnostics)
	}
	return tmp
}

func TestPhase5RepoGatesPassClean(t *testing.T) {
	root := repoRoot(t)

	t.Run("CheckProtocolNeutrality passes on repo", func(t *testing.T) {
		vs := CheckProtocolNeutrality(root)
		if len(vs) != 0 {
			for _, v := range vs {
				t.Errorf("unexpected protocol neutrality violation: %s", v.String())
			}
		}
	})

	t.Run("CheckPhase5Determinism passes on repo", func(t *testing.T) {
		vs := CheckPhase5Determinism(root)
		if len(vs) != 0 {
			for _, v := range vs {
				t.Errorf("unexpected Phase 5 determinism violation: %s", v.String())
			}
		}
	})

	t.Run("CheckAll passes with 0 violations on repo", func(t *testing.T) {
		rep := CheckAll(root)
		if !rep.OK() {
			for _, v := range rep.Violations {
				t.Errorf("unexpected CheckAll violation: %s", v.String())
			}
		}
	})
}

func TestProtocolNeutralityNegativeAndTestExclusion(t *testing.T) {
	cases := []struct {
		name string
		src  string
		line int
	}{
		{
			name: "identifier with openapi",
			src:  "package spec\n\nfunc EmitOpenAPI() {}\n",
			line: 3,
		},
		{
			name: "identifier with graphql",
			src:  "package spec\n\nvar GraphQLSchema = 1\n",
			line: 3,
		},
		{
			name: "string literal with swagger",
			src:  "package spec\n\nconst doc = \"export swagger 2.0\"\n",
			line: 3,
		},
		{
			name: "raw string literal with asyncapi",
			src:  "package spec\n\nconst doc = `AsyncAPI spec`\n",
			line: 3,
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			tmp := t.TempDir()
			specDir := filepath.Join(tmp, "internal", "spec")
			if err := os.MkdirAll(specDir, 0o755); err != nil {
				t.Fatalf("mkdir: %v", err)
			}
			badPath := filepath.Join(specDir, "bad.go")
			if err := os.WriteFile(badPath, []byte(tc.src), 0o644); err != nil {
				t.Fatalf("write bad.go: %v", err)
			}
			// Ensure *_test.go files containing forbidden tokens are ignored.
			testPath := filepath.Join(specDir, "bad_test.go")
			testSrc := "package spec\n\nconst ignored = \"openapi graphql swagger asyncapi\"\n"
			if err := os.WriteFile(testPath, []byte(testSrc), 0o644); err != nil {
				t.Fatalf("write bad_test.go: %v", err)
			}

			vs := CheckProtocolNeutrality(tmp)
			if len(vs) != 1 {
				t.Fatalf("expected exactly 1 SHR-GATE-PROTO-001 violation (ignoring *_test.go), got %d: %v", len(vs), vs)
			}
			if vs[0].Code != "SHR-GATE-PROTO-001" {
				t.Fatalf("expected code SHR-GATE-PROTO-001, got %s", vs[0].Code)
			}
			if vs[0].File != "internal/spec/bad.go" {
				t.Fatalf("expected file internal/spec/bad.go, got %q", vs[0].File)
			}
			if vs[0].Line != tc.line {
				t.Fatalf("expected line %d, got %d", tc.line, vs[0].Line)
			}
		})
	}

	t.Run("ignores test files and non-core directories", func(t *testing.T) {
		tmp := t.TempDir()
		specDir := filepath.Join(tmp, "internal", "spec")
		gateDir := filepath.Join(tmp, "internal", "gate")
		if err := os.MkdirAll(specDir, 0o755); err != nil {
			t.Fatalf("mkdir spec: %v", err)
		}
		if err := os.MkdirAll(gateDir, 0o755); err != nil {
			t.Fatalf("mkdir gate: %v", err)
		}
		if err := os.WriteFile(filepath.Join(specDir, "ok_test.go"), []byte("package spec\n\nconst x = \"openapi graphql swagger asyncapi\"\n"), 0o644); err != nil {
			t.Fatalf("write ok_test.go: %v", err)
		}
		if err := os.WriteFile(filepath.Join(gateDir, "checker.go"), []byte("package gate\n\nconst x = \"openapi graphql swagger asyncapi\"\n"), 0o644); err != nil {
			t.Fatalf("write checker.go: %v", err)
		}
		if vs := CheckProtocolNeutrality(tmp); len(vs) != 0 {
			t.Fatalf("expected 0 violations for *_test.go and internal/gate/, got: %v", vs)
		}
	})
}

func TestPhase5GateNegativeSensitiveLeak(t *testing.T) {
	src := `module examples.domain.sensitive_leak

@sensitive
pub type ApiToken(String)

pub fn leakToken(tok: ApiToken) -> ApiToken {
    return tok
}
`
	tmp := t.TempDir()
	if err := os.WriteFile(filepath.Join(tmp, "sheer.toml"), []byte(testPhase5Manifest), 0o644); err != nil {
		t.Fatalf("write sheer.toml: %v", err)
	}
	// Copy spec/keywords.toml from repo root so CheckAll only fails on the @sensitive leak.
	kwSrc, err := os.ReadFile(filepath.Join(repoRoot(t), "spec", "keywords.toml"))
	if err != nil {
		t.Fatalf("read repo spec/keywords.toml: %v", err)
	}
	if err := os.MkdirAll(filepath.Join(tmp, "spec"), 0o755); err != nil {
		t.Fatalf("mkdir spec: %v", err)
	}
	if err := os.WriteFile(filepath.Join(tmp, "spec", "keywords.toml"), kwSrc, 0o644); err != nil {
		t.Fatalf("write spec/keywords.toml: %v", err)
	}

	relPath := "examples/domain/sensitive_leak.sheer"
	full := filepath.Join(tmp, filepath.FromSlash(relPath))
	if err := os.MkdirAll(filepath.Dir(full), 0o755); err != nil {
		t.Fatalf("mkdir %s: %v", filepath.Dir(full), err)
	}
	if err := os.WriteFile(full, []byte(src), 0o644); err != nil {
		t.Fatalf("write %s: %v", relPath, err)
	}

	// 1. pkg.CheckDir must catch [SHR-DOC-SENS-001] directly (P1-3 / Opus M5).
	prog, _, err := pkg.CheckDir(tmp, pkg.LoadOptions{})
	if err != nil {
		t.Fatalf("pkg.CheckDir returned unexpected fatal error: %v", err)
	}
	if prog == nil || !cst.HasErrors(prog.Diagnostics) {
		t.Fatalf("expected pkg.CheckDir to report [SHR-DOC-SENS-001], got: %v", prog)
	}
	foundSIRSens := false
	for _, d := range prog.Diagnostics {
		if d.Severity == cst.SeverityError && d.Code == "SHR-DOC-SENS-001" {
			foundSIRSens = true
			break
		}
	}
	if !foundSIRSens {
		t.Fatalf("expected pkg.CheckDir error diagnostic with code SHR-DOC-SENS-001, got: %v", prog.Diagnostics)
	}

	// 2. CheckSheerSamples must catch the leak as SHR-GATE-SHR-007 referencing [SHR-DOC-SENS-001].
	sampleVs := CheckSheerSamples(tmp)
	foundSampleSens := false
	for _, v := range sampleVs {
		if v.Code == "SHR-GATE-SHR-007" && strings.Contains(v.Message, "[SHR-DOC-SENS-001]") {
			foundSampleSens = true
			break
		}
	}
	if !foundSampleSens {
		t.Fatalf("expected CheckSheerSamples to report SHR-GATE-SHR-007 containing [SHR-DOC-SENS-001], got: %v", sampleVs)
	}

	// 3. Both spec determinism gate on prog and CheckAll(tmp) must reject the workspace fail-closed.
	specVs := checkSpecDeterminism(prog)
	foundSpecSens := false
	for _, v := range specVs {
		if v.Code == "SHR-GATE-SPEC-001" && strings.Contains(v.Message, "SHR-DOC-SENS-001") {
			foundSpecSens = true
			break
		}
	}
	if !foundSpecSens {
		t.Fatalf("expected checkSpecDeterminism(prog) to report SHR-GATE-SPEC-001 referencing SHR-DOC-SENS-001, got: %v", specVs)
	}

	rep := CheckAll(tmp)
	if rep.OK() {
		t.Fatalf("expected CheckAll to reject workspace with @sensitive leak fail-closed, but got 0 violations")
	}
	foundAllSens := false
	for _, v := range rep.Violations {
		if v.Code == "SHR-GATE-SHR-007" && strings.Contains(v.Message, "[SHR-DOC-SENS-001]") {
			foundAllSens = true
			break
		}
	}
	if !foundAllSens {
		t.Fatalf("expected CheckAll violations to include SHR-GATE-SHR-007 referencing [SHR-DOC-SENS-001], got: %v", rep.Violations)
	}
}

func TestPhase5GateNegativeRecursiveContractHelper(t *testing.T) {
	src := `module examples.domain.recursive_contract

fn recHelper(n: Int32) -> Int32 {
    if n <= 1 {
        return 1
    }
    return recHelper(n - 1)
}

pub fn check(x: Int32) -> Int32
    requires recHelper(x) > 0
{
    return x
}
`
	tmp := writePhase5TestWorkspace(t, "examples/domain/recursive_contract.sheer", src)
	vs := CheckPhase5Determinism(tmp)
	if !hasCode(vs, "SHR-GATE-VIR-001") {
		t.Fatalf("expected SHR-GATE-VIR-001 for recursive contract helper, got: %v", vs)
	}
	foundRec := false
	for _, v := range vs {
		if v.Code == "SHR-GATE-VIR-001" && strings.Contains(v.Message, "SHR-VERIFY-CONTRACT-RECURSION") {
			foundRec = true
			break
		}
	}
	if !foundRec {
		t.Fatalf("expected SHR-GATE-VIR-001 violation referencing SHR-VERIFY-CONTRACT-RECURSION, got: %v", vs)
	}
}

func TestPhase5GateNegativeBuggyActorInvariant(t *testing.T) {
	src := `module examples.workflow.bad_actor

pub actor Counter(limit: Int32)
    requires limit >= 1 && limit <= 3
{
    state count: Int32 = 0

    invariant self.count >= 0 && self.count <= limit

    @exclusive
    pub fn badAdd(self, delta: Int32) -> Int32
        requires delta >= 1 && delta <= 2
    {
        self.count = self.count + delta
        return self.count
    }
}
`
	tmp := writePhase5TestWorkspace(t, "examples/workflow/bad_actor.sheer", src)
	vs := CheckPhase5Determinism(tmp)
	if !hasCode(vs, "SHR-GATE-VERIFY-001") {
		t.Fatalf("expected SHR-GATE-VERIFY-001 for buggy @exclusive actor violating invariant, got: %v", vs)
	}
}

func TestPhase5DeterminismHelperEdgeCases(t *testing.T) {
	t.Run("spec invalid JSON, CRLF, and mismatch", func(t *testing.T) {
		vs := checkSpecOutputs([]byte("{bad"), []byte("{bad"), "ok\n", "ok\n")
		if !hasCode(vs, "SHR-GATE-SPEC-001") {
			t.Fatalf("expected SHR-GATE-SPEC-001 for invalid JSON, got: %v", vs)
		}

		vs = checkSpecOutputs([]byte("{}\r\n"), []byte("{}\r\n"), "ok\r\n", "ok\r\n")
		if !hasCode(vs, "SHR-GATE-SPEC-001") {
			t.Fatalf("expected SHR-GATE-SPEC-001 for CRLF, got: %v", vs)
		}

		vs = checkSpecOutputs([]byte(`{"a":1}`), []byte(`{"a":2}`), "md1\n", "md2\n")
		if !hasCode(vs, "SHR-GATE-SPEC-002") {
			t.Fatalf("expected SHR-GATE-SPEC-002 for spec output mismatch, got: %v", vs)
		}
	})

	t.Run("VIR and TLA CRLF and mismatch", func(t *testing.T) {
		v1 := &vir.Program{
			Preamble: []string{"(set-logic ALL)\n"},
			VCs: []*vir.VC{
				{ID: "m.f#0:VC-ENSURES", Kind: vir.VCEnsures, Script: "(assert true)\n"},
			},
		}
		v2 := &vir.Program{
			Preamble: []string{"(set-logic ALL)\n"},
			VCs: []*vir.VC{
				{ID: "m.f#0:VC-ENSURES", Kind: vir.VCEnsures, Script: "(assert false)\n"},
			},
		}
		tla1 := []verify.TLAExportFile{{FileName: "M_A.tla", Content: "---- MODULE M_A ----\r\n"}}
		tla2 := []verify.TLAExportFile{{FileName: "M_A.tla", Content: "---- MODULE M_A ----\n"}}

		vs := checkVIRAndTLAOutputs(v1, v2, tla1, tla2)
		if !hasCode(vs, "SHR-GATE-VIR-001") {
			t.Fatalf("expected SHR-GATE-VIR-001 for CRLF in TLA+, got: %v", vs)
		}
		if !hasCode(vs, "SHR-GATE-VIR-002") {
			t.Fatalf("expected SHR-GATE-VIR-002 for differing VIR/TLA outputs, got: %v", vs)
		}
	})

	t.Run("L3 zero actors checked or differing states explored", func(t *testing.T) {
		vs := checkL3Results(1, nil, nil)
		if !hasCode(vs, "SHR-GATE-VERIFY-001") {
			t.Fatalf("expected SHR-GATE-VERIFY-001 when actors exist but 0 checked, got: %v", vs)
		}

		r1 := []verify.L3ActorResult{{Module: "m", Actor: "A", Status: verify.L3Verified, StatesExplored: 10, MaxDepthSeen: 3}}
		r2 := []verify.L3ActorResult{{Module: "m", Actor: "A", Status: verify.L3Verified, StatesExplored: 11, MaxDepthSeen: 3}}
		vs = checkL3Results(1, r1, r2)
		if !hasCode(vs, "SHR-GATE-VERIFY-001") {
			t.Fatalf("expected SHR-GATE-VERIFY-001 for differing StatesExplored, got: %v", vs)
		}
	})

	t.Run("CheckPhase5Determinism skips cleanly when SIR check fails", func(t *testing.T) {
		tmp := t.TempDir()
		if vs := CheckPhase5Determinism(tmp); len(vs) != 0 {
			t.Fatalf("expected CheckPhase5Determinism to return nil on dir without sheer.toml, got: %v", vs)
		}
	})
}

func TestRetiredLayerIdentifiersGate(t *testing.T) {
	t.Run("catches retired 3-layer identifiers in internal/ and cmd/", func(t *testing.T) {
		cases := []struct {
			name string
			dir  string
			src  string
			line int
		}{
			{
				name: "LayerDomain in internal/spec",
				dir:  filepath.Join("internal", "spec"),
				src:  "package spec\n\nvar x = LayerDomain\n",
				line: 3,
			},
			{
				name: "LayerWorkflow selector in internal/sir",
				dir:  filepath.Join("internal", "sir"),
				src:  "package sir\n\nconst LayerWorkflow = 1\n",
				line: 3,
			},
			{
				name: "LayerService in cmd/sheer",
				dir:  filepath.Join("cmd", "sheer"),
				src:  "package main\n\nfunc f(x any) { _ = LayerService }\n",
				line: 3,
			},
			{
				name: "StdModuleMinLayer in internal/sir",
				dir:  filepath.Join("internal", "sir"),
				src:  "package sir\n\nfunc StdModuleMinLayer(s string) int { return 0 }\n",
				line: 3,
			},
			{
				name: "IsExternalDriverPath in internal/pkg",
				dir:  filepath.Join("internal", "pkg"),
				src:  "package pkg\n\nfunc IsExternalDriverPath(p string) bool { return false }\n",
				line: 3,
			},
			{
				name: "DefaultLayerConfig in internal/sir",
				dir:  filepath.Join("internal", "sir"),
				src:  "package sir\n\nfunc DefaultLayerConfig() {}\n",
				line: 3,
			},
		}

		for _, tc := range cases {
			t.Run(tc.name, func(t *testing.T) {
				tmp := t.TempDir()
				targetDir := filepath.Join(tmp, tc.dir)
				if err := os.MkdirAll(targetDir, 0o755); err != nil {
					t.Fatalf("mkdir: %v", err)
				}
				badPath := filepath.Join(targetDir, "bad.go")
				if err := os.WriteFile(badPath, []byte(tc.src), 0o644); err != nil {
					t.Fatalf("write bad.go: %v", err)
				}
				// Ensure *_test.go and internal/gate/ are excluded.
				testPath := filepath.Join(targetDir, "ok_test.go")
				testSrc := "package testpkg\n\nvar _ = LayerDomain\nvar _ = StdModuleMinLayer\nvar _ = IsExternalDriverPath\n"
				if err := os.WriteFile(testPath, []byte(testSrc), 0o644); err != nil {
					t.Fatalf("write ok_test.go: %v", err)
				}
				gateDir := filepath.Join(tmp, "internal", "gate")
				if err := os.MkdirAll(gateDir, 0o755); err != nil {
					t.Fatalf("mkdir gate: %v", err)
				}
				gateSrc := "package gate\n\nvar _ = LayerDomain\nvar _ = DefaultLayerConfig\n"
				if err := os.WriteFile(filepath.Join(gateDir, "self.go"), []byte(gateSrc), 0o644); err != nil {
					t.Fatalf("write self.go: %v", err)
				}

				vs := CheckRetiredLayerIdentifiers(tmp)
				if len(vs) != 1 {
					t.Fatalf("expected exactly 1 SHR-GATE-LAYER-001 violation, got %d: %v", len(vs), vs)
				}
				if vs[0].Code != "SHR-GATE-LAYER-001" || vs[0].Check != "retired-layers" {
					t.Fatalf("unexpected violation metadata: %+v", vs[0])
				}
				if vs[0].Line != tc.line {
					t.Fatalf("expected line %d, got %d", tc.line, vs[0].Line)
				}
			})
		}
	})

	t.Run("enforces internal/pkg for go-purity and protocol-neutrality", func(t *testing.T) {
		pkgMapSrc := "package pkg\n\nfunc bad(m map[string]int) {\n\tfor k := range m {\n\t\t_ = k\n\t}\n}\n"
		if vs := CheckGoFile("internal/pkg/bad.go", []byte(pkgMapSrc)); !hasCode(vs, "SHR-GATE-GO-002") {
			t.Fatalf("expected SHR-GATE-GO-002 for raw map range in internal/pkg/, got: %v", vs)
		}

		tmp := t.TempDir()
		pkgDir := filepath.Join(tmp, "internal", "pkg")
		if err := os.MkdirAll(pkgDir, 0o755); err != nil {
			t.Fatalf("mkdir internal/pkg: %v", err)
		}
		if err := os.WriteFile(filepath.Join(pkgDir, "proto.go"), []byte("package pkg\n\nconst bad = \"openapi\"\n"), 0o644); err != nil {
			t.Fatalf("write proto.go: %v", err)
		}
		if vs := CheckProtocolNeutrality(tmp); !hasCode(vs, "SHR-GATE-PROTO-001") {
			t.Fatalf("expected SHR-GATE-PROTO-001 for openapi in internal/pkg/, got: %v", vs)
		}
	})
}
