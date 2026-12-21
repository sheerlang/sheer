package sir

import (
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"slices"
	"strings"

	"github.com/sheerlang/sheer/internal/cst"
)

// CheckOptions configures program-level semantic checking.
type CheckOptions struct {
	ExternalInputs []*FileInput // e.g., packages/ext/*.sheer
}

// CheckFiles resolves and type-checks a set of Sheer source files against manifest.
// It populates Program.ExprTypes, Program.ExprEffects, Program.CallTargets,
// Program.WiringEdges, and deterministically sorted Program.Diagnostics.
func CheckFiles(manifest *Manifest, inputs []*FileInput, opts CheckOptions) *Program {
	allInputs := make([]*FileInput, 0, len(opts.ExternalInputs)+len(inputs))
	for _, ext := range opts.ExternalInputs {
		if ext != nil {
			allInputs = append(allInputs, ext)
		}
	}
	for _, in := range inputs {
		if in != nil {
			allInputs = append(allInputs, in)
		}
	}

	prog := ResolveProgram(manifest, allInputs)
	checkProgram(prog)
	checkConstCycles(prog)
	checkPolymorphicRecursion(prog)
	computeRowSCCBoxing(prog)
	checkActorRepresentationAdapt(prog)
	checkProgramLayers(prog)
	prog.Diagnostics = append(prog.Diagnostics, CheckSensitiveBoundaries(prog)...)
	prog.sensitiveChecked = true
	cst.SortDiagnostics(prog.Diagnostics)
	return prog
}

// CheckDir loads sheer.toml from root, discovers all package .sheer files and any
// external packages under <root>/packages, and runs full semantic checking.
func CheckDir(root string, opts CheckOptions) (*Program, error) {
	info, err := os.Stat(root)
	if err != nil {
		return nil, err
	}
	if !info.IsDir() {
		return nil, fmt.Errorf("%q is not a directory", root)
	}

	manifest, manifestDiags := LoadManifest(root)
	if len(manifestDiags) > 0 || manifest == nil {
		prog := NewProgram(manifest)
		prog.Diagnostics = append(prog.Diagnostics, manifestDiags...)
		cst.SortDiagnostics(prog.Diagnostics)
		return prog, nil
	}

	// Discover package .sheer files (skipping .git at any depth, and top-level vendor, testdata, packages).
	var pkgRelPaths []string
	err = filepath.WalkDir(root, func(path string, d fs.DirEntry, walkErr error) error {
		if walkErr != nil {
			return walkErr
		}
		if d.IsDir() {
			if path != root {
				if d.Name() == ".git" {
					return filepath.SkipDir
				}
				relDir, relErr := filepath.Rel(root, path)
				if relErr == nil {
					normDir := normalizeGlobPath(relDir)
					if normDir == "vendor" || normDir == "testdata" || normDir == "packages" {
						return filepath.SkipDir
					}
				}
				// Skip nested packages that contain their own sheer.toml so they do not bleed into root.
				if _, statErr := os.Stat(filepath.Join(path, "sheer.toml")); statErr == nil {
					return filepath.SkipDir
				}
			}
			return nil
		}
		if !strings.HasSuffix(d.Name(), ".sheer") {
			return nil
		}
		rel, relErr := filepath.Rel(root, path)
		if relErr != nil {
			return relErr
		}
		pkgRelPaths = append(pkgRelPaths, normalizeGlobPath(rel))
		return nil
	})
	if err != nil {
		return nil, err
	}
	slices.Sort(pkgRelPaths)

	inputs := make([]*FileInput, 0, len(pkgRelPaths))
	for _, rel := range pkgRelPaths {
		absPath := filepath.Join(root, filepath.FromSlash(rel))
		data, readErr := os.ReadFile(absPath)
		if readErr != nil {
			return nil, readErr
		}
		inputs = append(inputs, &FileInput{
			RelPath:    rel,
			Source:     string(data),
			IsTestFile: IsTestFilePath(rel),
		})
	}

	// Automatically discover external packages under <root>/packages if present.
	seenExtRel := make(map[string]bool, len(opts.ExternalInputs))
	mergedExt := make([]*FileInput, 0, len(opts.ExternalInputs))
	for _, ext := range opts.ExternalInputs {
		if ext == nil {
			continue
		}
		norm := normalizeGlobPath(ext.RelPath)
		seenExtRel[norm] = true
		mergedExt = append(mergedExt, ext)
	}

	packagesDir := filepath.Join(root, "packages")
	if st, statErr := os.Stat(packagesDir); statErr == nil && st.IsDir() {
		var extRelPaths []string
		err = filepath.WalkDir(packagesDir, func(path string, d fs.DirEntry, walkErr error) error {
			if walkErr != nil {
				return walkErr
			}
			if d.IsDir() {
				name := d.Name()
				if name == ".git" || name == "vendor" || name == "testdata" {
					return filepath.SkipDir
				}
				return nil
			}
			if !strings.HasSuffix(d.Name(), ".sheer") {
				return nil
			}
			rel, relErr := filepath.Rel(root, path)
			if relErr != nil {
				return relErr
			}
			extRelPaths = append(extRelPaths, normalizeGlobPath(rel))
			return nil
		})
		if err != nil {
			return nil, err
		}
		slices.Sort(extRelPaths)

		for _, rel := range extRelPaths {
			if seenExtRel[rel] {
				continue
			}
			absPath := filepath.Join(root, filepath.FromSlash(rel))
			data, readErr := os.ReadFile(absPath)
			if readErr != nil {
				return nil, readErr
			}
			mergedExt = append(mergedExt, &FileInput{
				RelPath:    rel,
				Source:     string(data),
				Package:    externalPackageName(rel),
				IsExternal: true,
			})
		}
	}

	mergedOpts := CheckOptions{ExternalInputs: mergedExt}
	return CheckFiles(manifest, inputs, mergedOpts), nil
}

// externalPackageName derives a distinct package identifier for an external file
// under packages/ (e.g. "packages/ext/postgres.sheer" -> "ext.postgres",
// "packages/other/foo.sheer" -> "other.foo").
func externalPackageName(rel string) string {
	norm := normalizeGlobPath(rel)
	trimmed := strings.TrimPrefix(norm, "packages/")
	trimmed = strings.TrimSuffix(trimmed, ".sheer")
	segs := strings.Split(trimmed, "/")
	var clean []string
	for _, s := range segs {
		if s != "" && s != "." {
			clean = append(clean, s)
		}
	}
	if len(clean) >= 2 {
		return clean[0] + "." + clean[1]
	}
	if len(clean) == 1 {
		return clean[0]
	}
	return "ext"
}

// CheckSingleSource is a convenience helper for isolated unit tests without a sheer.toml.
// An empty layer ("") indicates unlayered mode (with PublicBoundary = false).
func CheckSingleSource(filename, src string, layer string, isTest bool, opts CheckOptions) *Program {
	in := &FileInput{
		RelPath:    normalizeGlobPath(filename),
		Source:     src,
		Layer:      layer,
		IsTestFile: isTest || IsTestFilePath(filename),
	}
	return CheckFiles(nil, []*FileInput{in}, opts)
}
