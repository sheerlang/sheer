package stdembed

import (
	"cmp"
	"fmt"
	"io/fs"
	"slices"
	"strings"
)

// VerifyLevel declares the required verification guarantee for an embedded std.* module.
type VerifyLevel string

const (
	VerifyLevelL2Proved         VerifyLevel = "l2_proved"
	VerifyLevelL2AlgoChecked    VerifyLevel = "l2_algo_checked"
	VerifyLevelL2RuntimeChecked VerifyLevel = "l2_runtime_checked"
	VerifyLevelNoObligations    VerifyLevel = "no_obligations"
)

// ExpectedManifestSchema is the canonical schema string for std/verify_manifest.toml.
const ExpectedManifestSchema = "sheer.std-verify-manifest/v1"

// ModuleVerifySpec records the verification contract for one embedded std.* module.
type ModuleVerifySpec struct {
	Module      string
	File        string
	VerifyLevel VerifyLevel
	Rationale   string
}

// VerifyManifest is the parsed, validated std/verify_manifest.toml document.
type VerifyManifest struct {
	Schema      string
	SpecVersion string
	Modules     []ModuleVerifySpec
}

// Lookup returns the ModuleVerifySpec for modPath if present.
func (m *VerifyManifest) Lookup(modPath string) (ModuleVerifySpec, bool) {
	if m == nil {
		return ModuleVerifySpec{}, false
	}
	idx, found := slices.BinarySearchFunc(m.Modules, modPath, func(spec ModuleVerifySpec, target string) int {
		return cmp.Compare(spec.Module, target)
	})
	if !found {
		return ModuleVerifySpec{}, false
	}
	return m.Modules[idx], true
}

// LoadVerifyManifest reads and strictly validates the embedded std/verify_manifest.toml
// against the embedded Files() set.
func LoadVerifyManifest() (*VerifyManifest, error) {
	raw, err := fs.ReadFile(stdFS, manifestEmbedPath)
	if err != nil {
		return nil, fmt.Errorf("read embedded manifest %q: %w", manifestEmbedPath, err)
	}
	return ParseVerifyManifest(raw)
}

// ParseVerifyManifest strictly parses a std/verify_manifest.toml payload and verifies
// exact 1-to-1 bijection against the embedded Files() set.
func ParseVerifyManifest(data []byte) (*VerifyManifest, error) {
	text, err := normalizeEmbeddedText(manifestEmbedPath, data)
	if err != nil {
		return nil, err
	}

	manifest := &VerifyManifest{}
	seenTopKeys := make(map[string]bool)
	seenSections := make(map[string]bool)
	var curMod *ModuleVerifySpec
	var curModKeys map[string]bool

	lines := strings.Split(text, "\n")
	for i, rawLine := range lines {
		lineNum := i + 1
		line, stripErr := stripTOMLComment(rawLine)
		if stripErr != nil {
			return nil, fmt.Errorf("manifest line %d: %w", lineNum, stripErr)
		}
		line = strings.TrimSpace(line)
		if line == "" {
			continue
		}

		if strings.HasPrefix(line, "[") {
			modName, secErr := parseModuleSectionHeader(line)
			if secErr != nil {
				return nil, fmt.Errorf("manifest line %d: %w", lineNum, secErr)
			}
			if seenSections[modName] {
				return nil, fmt.Errorf("manifest line %d: duplicate section [modules.%q]", lineNum, modName)
			}
			seenSections[modName] = true
			manifest.Modules = append(manifest.Modules, ModuleVerifySpec{Module: modName})
			curMod = &manifest.Modules[len(manifest.Modules)-1]
			curModKeys = make(map[string]bool)
			continue
		}

		key, rawVal, found := strings.Cut(line, "=")
		if !found {
			return nil, fmt.Errorf("manifest line %d: expected key = \"value\"", lineNum)
		}
		key = strings.TrimSpace(key)
		rawVal = strings.TrimSpace(rawVal)
		if key == "" {
			return nil, fmt.Errorf("manifest line %d: empty key", lineNum)
		}
		val, valErr := parseTOMLBasicString(rawVal)
		if valErr != nil {
			return nil, fmt.Errorf("manifest line %d: key %q: %w", lineNum, key, valErr)
		}

		if curMod == nil {
			if seenTopKeys[key] {
				return nil, fmt.Errorf("manifest line %d: duplicate top-level key %q", lineNum, key)
			}
			seenTopKeys[key] = true
			switch key {
			case "schema":
				manifest.Schema = val
			case "spec_version":
				manifest.SpecVersion = val
			default:
				return nil, fmt.Errorf("manifest line %d: unknown top-level key %q", lineNum, key)
			}
			continue
		}

		if curModKeys[key] {
			return nil, fmt.Errorf("manifest line %d: duplicate key %q in [modules.%q]", lineNum, key, curMod.Module)
		}
		curModKeys[key] = true
		switch key {
		case "file":
			curMod.File = val
		case "verify_level":
			curMod.VerifyLevel = VerifyLevel(val)
		case "rationale":
			curMod.Rationale = val
		default:
			return nil, fmt.Errorf("manifest line %d: unknown key %q in [modules.%q]", lineNum, key, curMod.Module)
		}
	}

	if manifest.Schema != ExpectedManifestSchema {
		return nil, fmt.Errorf("manifest schema must be %q, got %q", ExpectedManifestSchema, manifest.Schema)
	}
	if strings.TrimSpace(manifest.SpecVersion) == "" {
		return nil, fmt.Errorf("manifest spec_version must be non-empty")
	}

	slices.SortFunc(manifest.Modules, func(a, b ModuleVerifySpec) int {
		return cmp.Compare(a.Module, b.Module)
	})

	for _, spec := range manifest.Modules {
		if strings.TrimSpace(spec.File) == "" {
			return nil, fmt.Errorf("manifest module %q missing required key \"file\"", spec.Module)
		}
		switch spec.VerifyLevel {
		case VerifyLevelL2Proved:
			// rationale is optional for l2_proved
		case VerifyLevelL2AlgoChecked, VerifyLevelL2RuntimeChecked, VerifyLevelNoObligations:
			if strings.TrimSpace(spec.Rationale) == "" {
				return nil, fmt.Errorf("manifest module %q with verify_level %q requires a non-empty rationale", spec.Module, spec.VerifyLevel)
			}
		default:
			return nil, fmt.Errorf("manifest module %q has unknown verify_level %q", spec.Module, spec.VerifyLevel)
		}
	}

	files, err := Files()
	if err != nil {
		return nil, fmt.Errorf("load embedded files for manifest validation: %w", err)
	}
	if err := validateManifestBijection(manifest, files); err != nil {
		return nil, err
	}
	return manifest, nil
}

func validateManifestBijection(manifest *VerifyManifest, files []EmbeddedFile) error {
	fileByMod := make(map[string]EmbeddedFile, len(files))
	for _, f := range files {
		fileByMod[f.ModulePath] = f
	}
	specByMod := make(map[string]ModuleVerifySpec, len(manifest.Modules))
	for _, spec := range manifest.Modules {
		specByMod[spec.Module] = spec
	}

	// Deterministic check 1: every embedded file must exist in manifest with matching RelPath.
	for _, f := range files {
		spec, ok := specByMod[f.ModulePath]
		if !ok {
			return fmt.Errorf("SHR-STD-MANIFEST-001: embedded std module %q (%s) is missing from verify_manifest.toml", f.ModulePath, f.RelPath)
		}
		if spec.File != f.RelPath {
			return fmt.Errorf("SHR-STD-MANIFEST-001: manifest file for %q is %q, want %q", f.ModulePath, spec.File, f.RelPath)
		}
	}

	// Deterministic check 2: every manifest module must correspond to an embedded file.
	for _, spec := range manifest.Modules {
		if _, ok := fileByMod[spec.Module]; !ok {
			return fmt.Errorf("SHR-STD-MANIFEST-001: manifest declares unknown std module %q not present in embedded std/", spec.Module)
		}
	}
	return nil
}

func stripTOMLComment(line string) (string, error) {
	inString := false
	escaped := false
	for i := 0; i < len(line); i++ {
		c := line[i]
		if inString {
			if escaped {
				escaped = false
				continue
			}
			if c == '\\' {
				escaped = true
				continue
			}
			if c == '"' {
				inString = false
			}
			continue
		}
		if c == '"' {
			inString = true
			continue
		}
		if c == '#' {
			return line[:i], nil
		}
	}
	if inString {
		return "", fmt.Errorf("unterminated string literal")
	}
	return line, nil
}

func parseModuleSectionHeader(line string) (string, error) {
	if !strings.HasPrefix(line, "[") || !strings.HasSuffix(line, "]") {
		return "", fmt.Errorf("invalid section header %q", line)
	}
	inner := strings.TrimSpace(line[1 : len(line)-1])
	const prefix = "modules."
	if !strings.HasPrefix(inner, prefix) {
		return "", fmt.Errorf("unexpected section [%s]; only [modules.\"<module>\"] is supported", inner)
	}
	rawMod := strings.TrimSpace(strings.TrimPrefix(inner, prefix))
	modName, err := parseTOMLBasicString(rawMod)
	if err != nil {
		return "", fmt.Errorf("invalid module key in section [%s]: %w", inner, err)
	}
	if strings.TrimSpace(modName) == "" {
		return "", fmt.Errorf("empty module name in section header")
	}
	return modName, nil
}

func parseTOMLBasicString(raw string) (string, error) {
	if len(raw) < 2 || raw[0] != '"' || raw[len(raw)-1] != '"' {
		return "", fmt.Errorf("expected double-quoted string, got %q", raw)
	}
	var b strings.Builder
	for i := 1; i < len(raw)-1; i++ {
		c := raw[i]
		if c == '"' {
			return "", fmt.Errorf("unexpected unescaped quote inside string %q", raw)
		}
		if c == '\\' {
			i++
			if i >= len(raw)-1 {
				return "", fmt.Errorf("unterminated escape sequence in string %q", raw)
			}
			switch raw[i] {
			case '"':
				b.WriteByte('"')
			case '\\':
				b.WriteByte('\\')
			case 'n':
				b.WriteByte('\n')
			case 'r':
				b.WriteByte('\r')
			case 't':
				b.WriteByte('\t')
			default:
				return "", fmt.Errorf("unsupported escape sequence \\%c in string %q", raw[i], raw)
			}
			continue
		}
		b.WriteByte(c)
	}
	return b.String(), nil
}
