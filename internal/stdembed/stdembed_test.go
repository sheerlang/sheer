package stdembed

import (
	"slices"
	"strings"
	"testing"
	"unicode/utf8"

	"github.com/sheerlang/sheer/internal/cst"
)

func TestEmbeddedFilesDeterminismAndIntegrity(t *testing.T) {
	manifest, err := LoadVerifyManifest()
	if err != nil {
		t.Fatalf("LoadVerifyManifest() failed: %v", err)
	}
	files1, err := Files()
	if err != nil {
		t.Fatalf("Files() failed: %v", err)
	}
	files2, err := Files()
	if err != nil {
		t.Fatalf("second Files() failed: %v", err)
	}
	if len(files1) == 0 || len(files1) != len(manifest.Modules) {
		t.Fatalf("expected embedded std files count (%d) to match manifest modules count (%d) and be > 0", len(files1), len(manifest.Modules))
	}
	if !slices.Equal(files1, files2) {
		t.Fatalf("Files() is not deterministic across calls")
	}

	// Verify defensive copy: mutating returned slice does not affect subsequent calls.
	files1[0].ModulePath = "mutated"
	files3, err := Files()
	if err != nil {
		t.Fatalf("third Files() failed: %v", err)
	}
	if files3[0].ModulePath == "mutated" {
		t.Fatalf("Files() did not return a defensive copy")
	}

	expectedMods := make([]string, len(manifest.Modules))
	for i, spec := range manifest.Modules {
		expectedMods[i] = spec.Module
	}
	gotMods := ModulePaths()
	if !slices.Equal(gotMods, expectedMods) {
		t.Fatalf("ModulePaths() = %v, want %v", gotMods, expectedMods)
	}

	// Core invariant modules must always be present.
	for _, coreMod := range []string{"std.math", "std.random", "std.time.clock", "std.os.io", "std.net.http"} {
		if !slices.Contains(gotMods, coreMod) {
			t.Errorf("core embedded std module %q missing from ModulePaths()", coreMod)
		}
	}

	for _, mod := range expectedMods {
		if !IsKnownStdModule(mod) {
			t.Errorf("IsKnownStdModule(%q) = false, want true", mod)
		}
		if _, ok := FileByModule(mod); !ok {
			t.Errorf("FileByModule(%q) not found", mod)
		}
	}
	if IsKnownStdModule("std.nonexistent") {
		t.Errorf("IsKnownStdModule(std.nonexistent) = true, want false")
	}

	for i, f := range files3 {
		if i > 0 && files3[i-1].RelPath >= f.RelPath {
			t.Errorf("Files() not strictly sorted by RelPath: %q >= %q", files3[i-1].RelPath, f.RelPath)
		}
		if !utf8.ValidString(f.Source) {
			t.Errorf("%s: invalid UTF-8", f.RelPath)
		}
		if strings.IndexByte(f.Source, 0) >= 0 {
			t.Errorf("%s: contains NUL byte", f.RelPath)
		}
		if strings.Contains(f.Source, "\r") {
			t.Errorf("%s: contains CR byte (must be LF-only)", f.RelPath)
		}
		if !strings.HasSuffix(f.EmbedPath, ".sheer.src") {
			t.Errorf("%s: EmbedPath %q must end with .sheer.src", f.RelPath, f.EmbedPath)
		}
		if f.VirtualURI != "<std:"+f.RelPath+">" {
			t.Errorf("%s: VirtualURI = %q, want %q", f.RelPath, f.VirtualURI, "<std:"+f.RelPath+">")
		}
	}
}

func TestEmbeddedFilesParseLintAndFormatIdempotency(t *testing.T) {
	files, err := Files()
	if err != nil {
		t.Fatalf("Files() failed: %v", err)
	}

	for _, f := range files {
		t.Run(f.ModulePath, func(t *testing.T) {
			parsed, diags := cst.LintSource(f.VirtualURI, f.Source)
			if len(diags) != 0 {
				var b strings.Builder
				for _, d := range diags {
					b.WriteString(d.String())
					b.WriteByte('\n')
				}
				t.Fatalf("expected 0 parse/lint diagnostics for %s, got:\n%s", f.RelPath, b.String())
			}
			if parsed == nil || parsed.Module == nil {
				t.Fatalf("%s: missing module declaration", f.RelPath)
			}
			gotMod := strings.Join(parsed.Module.Path, ".")
			if gotMod != f.ModulePath {
				t.Errorf("%s: module header %q != ModulePath %q", f.RelPath, gotMod, f.ModulePath)
			}

			formatted, fmtDiags := cst.FormatSource(f.VirtualURI, f.Source)
			if len(fmtDiags) != 0 {
				t.Fatalf("%s: FormatSource returned diagnostics: %v", f.RelPath, fmtDiags)
			}
			if formatted != f.Source {
				t.Fatalf("%s: embedded source is not canonically formatted:\n--- got (embedded) ---\n%s\n--- want (FormatSource) ---\n%s", f.RelPath, f.Source, formatted)
			}
			formatted2, fmtDiags2 := cst.FormatSource(f.VirtualURI, formatted)
			if len(fmtDiags2) != 0 || formatted2 != formatted {
				t.Fatalf("%s: FormatSource is not idempotent", f.RelPath)
			}
		})
	}
}

func TestVerifyManifestBijectionAndNegativeCases(t *testing.T) {
	manifest, err := LoadVerifyManifest()
	if err != nil {
		t.Fatalf("LoadVerifyManifest() failed: %v", err)
	}
	files, err := Files()
	if err != nil {
		t.Fatalf("Files() failed: %v", err)
	}
	if manifest.Schema != ExpectedManifestSchema {
		t.Errorf("Schema = %q, want %q", manifest.Schema, ExpectedManifestSchema)
	}
	if manifest.SpecVersion != "0.0.3" {
		t.Errorf("SpecVersion = %q, want %q", manifest.SpecVersion, "0.0.3")
	}
	if len(manifest.Modules) == 0 || len(manifest.Modules) != len(files) {
		t.Fatalf("expected manifest module count (%d) to equal embedded Files() count (%d)", len(manifest.Modules), len(files))
	}

	mathSpec, ok := manifest.Lookup("std.math")
	if !ok || mathSpec.VerifyLevel != VerifyLevelL2Proved || mathSpec.File != "std/math.sheer" {
		t.Errorf("unexpected std.math manifest spec: %+v (ok=%v)", mathSpec, ok)
	}
	randSpec, ok := manifest.Lookup("std.random")
	if !ok || randSpec.VerifyLevel != VerifyLevelL2RuntimeChecked || randSpec.Rationale == "" {
		t.Errorf("unexpected std.random manifest spec: %+v (ok=%v)", randSpec, ok)
	}
	for _, spec := range manifest.Modules {
		if spec.VerifyLevel != VerifyLevelL2Proved && strings.TrimSpace(spec.Rationale) == "" {
			t.Errorf("module %q with level %q missing rationale", spec.Module, spec.VerifyLevel)
		}
	}

	baseRaw, err := stdFS.ReadFile(manifestEmbedPath)
	if err != nil {
		t.Fatalf("read raw manifest: %v", err)
	}
	base := string(baseRaw)

	t.Run("l2_algo_checked_valid_with_rationale", func(t *testing.T) {
		withAlgo := strings.Replace(base, `[modules."std.math"]
file = "std/math.sheer"
verify_level = "l2_proved"
`, `[modules."std.math"]
file = "std/math.sheer"
verify_level = "l2_algo_checked"
rationale = "Contracts verified in Z3; algorithmic body validated by external-oracle differential tests."
`, 1)
		parsed, err := ParseVerifyManifest([]byte(withAlgo))
		if err != nil {
			t.Fatalf("expected valid l2_algo_checked manifest to parse, got: %v", err)
		}
		got, ok := parsed.Lookup("std.math")
		if !ok || got.VerifyLevel != VerifyLevelL2AlgoChecked || got.Rationale == "" {
			t.Fatalf("unexpected parsed l2_algo_checked entry: %+v (ok=%v)", got, ok)
		}
	})

	t.Run("missing_rationale_on_l2_algo_checked", func(t *testing.T) {
		noRat := strings.Replace(base, `[modules."std.math"]
file = "std/math.sheer"
verify_level = "l2_proved"
`, `[modules."std.math"]
file = "std/math.sheer"
verify_level = "l2_algo_checked"
`, 1)
		if _, err := ParseVerifyManifest([]byte(noRat)); err == nil || !strings.Contains(err.Error(), "requires a non-empty rationale") {
			t.Fatalf("expected missing rationale error on l2_algo_checked, got: %v", err)
		}
	})

	t.Run("missing_module", func(t *testing.T) {
		trimmed := strings.Replace(base, `[modules."std.math"]
file = "std/math.sheer"
verify_level = "l2_proved"
`, "", 1)
		if _, err := ParseVerifyManifest([]byte(trimmed)); err == nil || !strings.Contains(err.Error(), "SHR-STD-MANIFEST-001") {
			t.Fatalf("expected SHR-STD-MANIFEST-001 for missing module, got: %v", err)
		}
	})

	t.Run("extra_module", func(t *testing.T) {
		extra := base + `
[modules."std.ghost"]
file = "std/ghost.sheer"
verify_level = "l2_proved"
`
		if _, err := ParseVerifyManifest([]byte(extra)); err == nil || !strings.Contains(err.Error(), "SHR-STD-MANIFEST-001") {
			t.Fatalf("expected SHR-STD-MANIFEST-001 for extra module, got: %v", err)
		}
	})

	t.Run("mismatched_file_path", func(t *testing.T) {
		badFile := strings.Replace(base, `file = "std/math.sheer"`, `file = "std/wrong.sheer"`, 1)
		if _, err := ParseVerifyManifest([]byte(badFile)); err == nil || !strings.Contains(err.Error(), "SHR-STD-MANIFEST-001") {
			t.Fatalf("expected SHR-STD-MANIFEST-001 for mismatched file path, got: %v", err)
		}
	})

	t.Run("unknown_verify_level", func(t *testing.T) {
		badLevel := strings.Replace(base, `verify_level = "l2_proved"`, `verify_level = "l99_magic"`, 1)
		if _, err := ParseVerifyManifest([]byte(badLevel)); err == nil || !strings.Contains(err.Error(), "unknown verify_level") {
			t.Fatalf("expected unknown verify_level error, got: %v", err)
		}
	})

	t.Run("missing_rationale_on_runtime_checked", func(t *testing.T) {
		noRat := strings.Replace(base, `[modules."std.math"]
file = "std/math.sheer"
verify_level = "l2_proved"
`, `[modules."std.math"]
file = "std/math.sheer"
verify_level = "l2_runtime_checked"
`, 1)
		if _, err := ParseVerifyManifest([]byte(noRat)); err == nil || !strings.Contains(err.Error(), "requires a non-empty rationale") {
			t.Fatalf("expected missing rationale error, got: %v", err)
		}
	})

	t.Run("missing_rationale_on_no_obligations", func(t *testing.T) {
		noRat := strings.Replace(base, `[modules."std.math"]
file = "std/math.sheer"
verify_level = "l2_proved"
`, `[modules."std.math"]
file = "std/math.sheer"
verify_level = "no_obligations"
`, 1)
		if _, err := ParseVerifyManifest([]byte(noRat)); err == nil || !strings.Contains(err.Error(), "requires a non-empty rationale") {
			t.Fatalf("expected missing rationale error on no_obligations, got: %v", err)
		}
	})

	t.Run("duplicate_section", func(t *testing.T) {
		dup := base + `
[modules."std.math"]
file = "std/math.sheer"
verify_level = "l2_proved"
`
		if _, err := ParseVerifyManifest([]byte(dup)); err == nil || !strings.Contains(err.Error(), "duplicate section") {
			t.Fatalf("expected duplicate section error, got: %v", err)
		}
	})

	t.Run("unknown_key", func(t *testing.T) {
		badKey := strings.Replace(base, `verify_level = "l2_proved"`, "verify_level = \"l2_proved\"\nextra = \"nope\"", 1)
		if _, err := ParseVerifyManifest([]byte(badKey)); err == nil || !strings.Contains(err.Error(), "unknown key") {
			t.Fatalf("expected unknown key error, got: %v", err)
		}
	})

	t.Run("wrong_schema", func(t *testing.T) {
		badSchema := strings.Replace(base, ExpectedManifestSchema, "sheer.other/v9", 1)
		if _, err := ParseVerifyManifest([]byte(badSchema)); err == nil || !strings.Contains(err.Error(), "schema") {
			t.Fatalf("expected schema error, got: %v", err)
		}
	})
}

func TestHostABICompletenessAndLookups(t *testing.T) {
	ops := AllHostABIOps()
	if len(ops) != 18 {
		t.Fatalf("expected 18 closed Host ABI v1 ops, got %d", len(ops))
	}

	// Verify defensive copy.
	ops[0].OpName = "mutated"
	ops2 := AllHostABIOps()
	if ops2[0].OpName == "mutated" {
		t.Fatalf("AllHostABIOps() did not return a defensive copy")
	}

	seenIDs := make(map[HostOpID]bool, len(ops2))
	for i, op := range ops2 {
		wantID := HostOpID(i + 1)
		if op.ID != wantID {
			t.Errorf("ops[%d].ID = %v, want %v", i, op.ID, wantID)
		}
		if seenIDs[op.ID] {
			t.Errorf("duplicate HostOpID %v", op.ID)
		}
		seenIDs[op.ID] = true

		byID, ok := LookupHostABIByID(op.ID)
		if !ok || byID != op {
			t.Errorf("LookupHostABIByID(%v) = (%+v, %v), want %+v", op.ID, byID, ok, op)
		}
		if !IsKnownStdModule(op.Module) {
			t.Errorf("Host ABI op %v references unknown module %q", op.ID, op.Module)
		}
		if !ModuleHasHostBindings(op.Module) {
			t.Errorf("ModuleHasHostBindings(%q) = false, want true", op.Module)
		}

		switch op.Kind {
		case HostBindingEffectOp:
			got, ok := LookupEffectHostOp(op.Module, op.Owner, op.OpName)
			if !ok || got != op {
				t.Errorf("LookupEffectHostOp(%q, %q, %q) = (%+v, %v), want %+v", op.Module, op.Owner, op.OpName, got, ok, op)
			}
			if !IsRootEffectModule(op.Module, op.Owner) {
				t.Errorf("IsRootEffectModule(%q, %q) = false, want true", op.Module, op.Owner)
			}
		case HostBindingImplMethod:
			got, ok := LookupImplHostOp(op.Module, op.Target, op.Owner, op.OpName)
			if !ok || got != op {
				t.Errorf("LookupImplHostOp(%q, %q, %q, %q) = (%+v, %v), want %+v", op.Module, op.Target, op.Owner, op.OpName, got, ok, op)
			}
		case HostBindingAssocFn:
			got, ok := LookupAssocHostOp(op.Module, op.Owner, op.OpName)
			if !ok || got != op {
				t.Errorf("LookupAssocHostOp(%q, %q, %q) = (%+v, %v), want %+v", op.Module, op.Owner, op.OpName, got, ok, op)
			}
		default:
			t.Errorf("unexpected HostBindingKind %v on %v", op.Kind, op.ID)
		}
	}

	if _, ok := LookupHostABIByID(HostOpNone); ok {
		t.Errorf("LookupHostABIByID(HostOpNone) = true, want false")
	}
	if _, ok := LookupHostABIByID(HostOpID(99)); ok {
		t.Errorf("LookupHostABIByID(99) = true, want false")
	}
	if ModuleHasHostBindings("std.math") {
		t.Errorf("ModuleHasHostBindings(std.math) = true, want false")
	}
	if IsRootEffectModule("std.net.http", "Http") {
		t.Errorf("IsRootEffectModule(std.net.http, Http) = true, want false (Http is not a root effect)")
	}
	rb, ok := LookupEffectHostOp("std.random", "Random", "nextBytes")
	if !ok || rb.ID != HostOpRandomNextBytes || !rb.HasContract {
		t.Errorf("expected Random.nextBytes with HasContract=true, got (%+v, %v)", rb, ok)
	}
}
