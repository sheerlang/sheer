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
	ExternalInputs []*FileInput     // external dependency source files
	Packages       []*PackageRecord // loaded package records (deterministically sorted by CanonicalName)
	AsDependency   bool             // enforce dependency-mode rules on root (module <ns_root> prefix, no [overrides])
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

	prog := ResolveProgramWithOptions(manifest, allInputs, opts)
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

// CheckDir loads sheer.toml from root, discovers root package .sheer files
// (skipping .git, top-level vendor/testdata, and nested sheer.toml sub-packages),
// and runs full semantic checking. Multi-package workspaces with [dependencies]
// should be checked via internal/pkg.CheckDir.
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

	// Discover root package .sheer files (skipping .git at any depth, top-level
	// vendor/testdata, and nested packages that contain their own sheer.toml).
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
					if normDir == "vendor" || normDir == "testdata" {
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
		norm := normalizeGlobPath(rel)
		if opts.AsDependency && IsTestFilePath(norm) {
			return nil
		}
		pkgRelPaths = append(pkgRelPaths, norm)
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

	return CheckFiles(manifest, inputs, opts), nil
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
