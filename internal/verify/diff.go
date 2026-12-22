package verify

import (
	"cmp"
	"context"
	"crypto/sha256"
	"encoding/hex"
	"errors"
	"fmt"
	"maps"
	"math"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"time"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/interp"
	"github.com/sheerlang/sheer/internal/pkg"
	"github.com/sheerlang/sheer/internal/sir"
	"github.com/sheerlang/sheer/internal/vir"
)

// Canonical `sheer diff` diagnostic codes.
const (
	CodeDiffP0Layers           = "SHR-DIFF-P0-LAYERS"
	CodeDiffP0Deps             = "SHR-DIFF-P0-DEPS"
	CodeDiffP0SignatureBreak   = "SHR-DIFF-P0-SIGNATURE-BREAK"
	CodeDiffP0EffectExpand     = "SHR-DIFF-P0-EFFECT-EXPAND"
	CodeDiffP0Sealed           = "SHR-DIFF-P0-SEALED"
	CodeDiffP0TestMock         = "SHR-DIFF-P0-TEST-MOCK"
	CodeDiffP0ContractWeaken   = "SHR-DIFF-P0-CONTRACT-WEAKEN"
	CodeDiffP0EffectWeaken     = "SHR-DIFF-P0-EFFECT-WEAKEN"
	CodeDiffP0VerifyIncomplete = "SHR-DIFF-P0-VERIFY-INCOMPLETE"

	CodeDiffP1Deps           = "SHR-DIFF-P1-DEPS"
	CodeDiffP1Wiring         = "SHR-DIFF-P1-WIRING"
	CodeDiffP1EffectShrink   = "SHR-DIFF-P1-EFFECT-SHRINK"
	CodeDiffP1NewEffectfulPb = "SHR-DIFF-P1-NEW-EFFECTFUL-PUB"
)

// DiffOptions configures the `sheer diff` semantic audit engine.
type DiffOptions struct {
	Solver      SolverConfig
	FailOnP0    bool
	FailOnP1    bool
	Locked      bool     // Enforce strict lockfile consistency when loading base/head workspaces
	CacheDir    string   // Optional package cache root override (defaults to pkg.ResolveCacheRoot)
	OnlyModules []string // Optional deterministic module filter (e.g. for single-file --git-base diffs)
}

func diffLoadErrorReport(opts DiffOptions, baseRef, headRef string, err error) *DiffReport {
	var pe *pkg.PkgError
	if errors.As(err, &pe) && pe != nil {
		cfg := NormalizeSolverConfig(opts.Solver)
		return &DiffReport{
			BaseRef:     baseRef,
			HeadRef:     headRef,
			Solver:      cfg.Kind,
			Findings:    []DiffFinding{},
			Diagnostics: []cst.Diagnostic{pe.ToDiagnostic()},
		}
	}
	return nil
}

// RunDiffPaths performs a VCS-independent semantic diff between two filesystem
// paths (each a package directory with `sheer.toml` or a single `.sheer` file).
func RunDiffPaths(ctx context.Context, oldPath, newPath string, opts DiffOptions) (*DiffReport, error) {
	loadOpts := pkg.LoadOptions{
		Locked:   opts.Locked,
		CacheDir: opts.CacheDir,
	}
	basePkg, err := LoadProgramFromPathWithOptions(oldPath, loadOpts)
	if err != nil {
		return diffLoadErrorReport(opts, oldPath, newPath, err), fmt.Errorf("load base %q: %w", oldPath, err)
	}
	defer basePkg.Close()

	headPkg, err := LoadProgramFromPathWithOptions(newPath, loadOpts)
	if err != nil {
		return diffLoadErrorReport(opts, oldPath, newPath, err), fmt.Errorf("load head %q: %w", newPath, err)
	}
	defer headPkg.Close()

	report, diffErr := RunDiffPrograms(ctx, basePkg, headPkg, opts)
	if report != nil {
		report.BaseRef = oldPath
		report.HeadRef = newPath
	}
	return report, diffErr
}

// RunDiffGitBase compares a Git ref snapshot against headPath (defaulting to
// repoDir if headPath is empty).
//
// When headPath is a single `.sheer` file:
//   - If the file belongs to a package with an enclosing `sheer.toml`, loads the
//     full package at gitRef and the full working-tree package so all imports
//     resolve cleanly, and filters diff findings strictly to the file's module(s).
//   - If the file is standalone (no enclosing `sheer.toml`), extracts ONLY
//     `<gitRef>:<relPath>` from raw Git objects and compares single-file vs single-file.
func RunDiffGitBase(ctx context.Context, repoDir, gitRef, headPath string, opts DiffOptions) (*DiffReport, error) {
	if strings.TrimSpace(headPath) == "" {
		headPath = repoDir
	}
	loadOpts := pkg.LoadOptions{
		Locked:   opts.Locked,
		CacheDir: opts.CacheDir,
	}

	absHead := canonicalFSPath(headPath)
	info, statErr := os.Stat(absHead)
	if statErr == nil && !info.IsDir() {
		if !strings.HasSuffix(filepath.Base(absHead), ".sheer") {
			return nil, fmt.Errorf("load head %q: expected a directory or `.sheer` file", headPath)
		}
		gitRoot, err := FindGitRepoRoot(filepath.Dir(absHead))
		if err != nil {
			return diffLoadErrorReport(opts, gitRef, headPath, err), fmt.Errorf("resolve git repository for %q: %w", headPath, err)
		}

		if pkgRoot, hasPkg := FindPackageRoot(filepath.Dir(absHead), gitRoot); hasPkg {
			headPkg, err := LoadProgramFromPathWithOptions(pkgRoot, loadOpts)
			if err != nil {
				return diffLoadErrorReport(opts, gitRef, headPath, err), fmt.Errorf("load head package %q: %w", pkgRoot, err)
			}
			defer headPkg.Close()

			targetMods := findModulesForFile(headPkg, absHead)
			if len(targetMods) == 0 {
				if srcBytes, readErr := os.ReadFile(absHead); readErr == nil {
					if parsed, _ := cst.Parse(absHead, string(srcBytes)); parsed != nil && parsed.Module != nil && len(parsed.Module.Path) > 0 {
						targetMods = []string{strings.Join(parsed.Module.Path, ".")}
					}
				}
			}

			basePkg, err := LoadProgramFromGitRefWithOptions(pkgRoot, gitRef, loadOpts)
			if err != nil {
				return diffLoadErrorReport(opts, gitRef, headPath, err), fmt.Errorf("load git base %q: %w", gitRef, err)
			}
			defer basePkg.Close()

			effectiveOpts := opts
			if len(effectiveOpts.OnlyModules) == 0 && len(targetMods) > 0 {
				effectiveOpts.OnlyModules = targetMods
			}
			report, diffErr := RunDiffPrograms(ctx, basePkg, headPkg, effectiveOpts)
			if report != nil {
				report.BaseRef = gitRef
				report.HeadRef = headPath
			}
			return report, diffErr
		}

		// Standalone `.sheer` file without an enclosing `sheer.toml`:
		// extract ONLY `<gitRef>:<relPath>` from raw Git objects and compare single-file vs single-file.
		relPath, err := filepath.Rel(gitRoot, absHead)
		if err != nil {
			return nil, fmt.Errorf("compute relative path of %q within %q: %w", absHead, gitRoot, err)
		}
		relSlash := filepath.ToSlash(relPath)
		basePkg, err := LoadSingleFileFromGitRef(gitRoot, gitRef, relSlash)
		if err != nil {
			return diffLoadErrorReport(opts, gitRef, headPath, err), fmt.Errorf("load git base file %q at %q: %w", relSlash, gitRef, err)
		}
		defer basePkg.Close()

		headPkg, err := LoadProgramFromPathWithOptions(absHead, loadOpts)
		if err != nil {
			return diffLoadErrorReport(opts, gitRef, headPath, err), fmt.Errorf("load head %q: %w", headPath, err)
		}
		defer headPkg.Close()

		report, diffErr := RunDiffPrograms(ctx, basePkg, headPkg, opts)
		if report != nil {
			report.BaseRef = gitRef
			report.HeadRef = headPath
		}
		return report, diffErr
	}

	basePkg, err := LoadProgramFromGitRefWithOptions(repoDir, gitRef, loadOpts)
	if err != nil {
		return diffLoadErrorReport(opts, gitRef, headPath, err), fmt.Errorf("load git base %q: %w", gitRef, err)
	}
	defer basePkg.Close()

	headPkg, err := LoadProgramFromPathWithOptions(headPath, loadOpts)
	if err != nil {
		return diffLoadErrorReport(opts, gitRef, headPath, err), fmt.Errorf("load head %q: %w", headPath, err)
	}
	defer headPkg.Close()

	report, diffErr := RunDiffPrograms(ctx, basePkg, headPkg, opts)
	if report != nil {
		report.BaseRef = gitRef
		report.HeadRef = headPath
	}
	return report, diffErr
}

func findModulesForFile(loaded *LoadedPackage, targetPath string) []string {
	if loaded == nil || loaded.Program == nil || targetPath == "" {
		return nil
	}
	normTarget := strings.ReplaceAll(targetPath, "\\", "/")
	var out []string
	for _, m := range loaded.Program.Modules {
		if m == nil || (m.FilePath == "" && m.SourceRelPath == "") {
			continue
		}
		// Direct match against DisplayPath (including M8 external `<pkg>:<relPath>`).
		if m.FilePath == targetPath || m.FilePath == normTarget {
			out = append(out, m.Path)
			continue
		}
		if m.IsExternal {
			if loaded.Workspace != nil && loaded.Workspace.PackageByNS != nil {
				if extPkg := loaded.Workspace.PackageByNS[m.Package]; extPkg != nil && extPkg.Dir != "" && filepath.IsAbs(extPkg.Dir) && m.SourceRelPath != "" {
					extAbs := filepath.Join(extPkg.Dir, filepath.FromSlash(m.SourceRelPath))
					if sameFSPath(extAbs, targetPath) {
						out = append(out, m.Path)
					}
				}
			}
			continue
		}
		// Root module: resolve package-relative SourceRelPath against loaded.Dir,
		// or fall back to FilePath when already absolute.
		rel := m.SourceRelPath
		if rel == "" {
			rel = m.FilePath
		}
		if filepath.IsAbs(m.FilePath) && sameFSPath(m.FilePath, targetPath) {
			out = append(out, m.Path)
			continue
		}
		if loaded.Dir != "" && rel != "" && !filepath.IsAbs(rel) {
			rootAbs := filepath.Join(loaded.Dir, filepath.FromSlash(rel))
			if sameFSPath(rootAbs, targetPath) {
				out = append(out, m.Path)
				continue
			}
		}
		if loaded.Dir == "" && m.FilePath != "" && sameFSPath(m.FilePath, targetPath) {
			out = append(out, m.Path)
		}
	}
	if loaded.TargetModule != "" && loaded.TargetFile != "" && loaded.Dir != "" {
		targetAbs := filepath.Join(loaded.Dir, filepath.FromSlash(loaded.TargetFile))
		if sameFSPath(targetAbs, targetPath) {
			out = append(out, loaded.TargetModule)
		}
	}
	slices.Sort(out)
	return slices.Compact(out)
}

type relationalTask struct {
	code    string
	module  string
	symbol  string
	file    string
	span    cst.Span
	message string
	res     *vir.DiffVCResult
	wctx    DiffWitnessContext
}

// RunDiffPrograms executes all static P0/P1 diff rules, relational M4 SMT contract
// equivalence/weakening VCs, and 2-stage interpreter witness confirmation.
func RunDiffPrograms(ctx context.Context, basePkg, headPkg *LoadedPackage, opts DiffOptions) (*DiffReport, error) {
	start := time.Now()
	cfg := NormalizeSolverConfig(opts.Solver)
	report := &DiffReport{
		Solver:   cfg.Kind,
		Findings: []DiffFinding{},
	}

	if basePkg == nil || basePkg.Program == nil {
		return report, fmt.Errorf("sheer diff: nil base program")
	}
	if headPkg == nil || headPkg.Program == nil {
		return report, fmt.Errorf("sheer diff: nil head program")
	}

	baseProg := basePkg.Program
	headProg := headPkg.Program

	// Fail closed on any SIR semantic errors in base or head.
	var sirErrs []cst.Diagnostic
	for _, d := range baseProg.Diagnostics {
		if d.Severity == cst.SeverityError {
			sirErrs = append(sirErrs, d)
		}
	}
	for _, d := range headProg.Diagnostics {
		if d.Severity == cst.SeverityError {
			sirErrs = append(sirErrs, d)
		}
	}
	if len(sirErrs) > 0 {
		cst.SortDiagnostics(sirErrs)
		report.Diagnostics = sirErrs
		report.DurationMs = time.Since(start).Milliseconds()
		return report, fmt.Errorf("cannot diff programs with %d semantic error(s)", len(sirErrs))
	}

	var onlyModSet map[string]bool
	if len(opts.OnlyModules) > 0 {
		onlyModSet = make(map[string]bool, len(opts.OnlyModules))
		for _, mp := range opts.OnlyModules {
			if mp != "" {
				onlyModSet[mp] = true
			}
		}
	}

	var findings []DiffFinding
	addFinding := func(f DiffFinding) {
		if f.WitnessStatus == "" {
			f.WitnessStatus = WitnessNotApplicable
		}
		findings = append(findings, f)
	}

	// 1. P0: `[layers]` manifest changes & module layer changes.
	diffLayers(baseProg, headProg, onlyModSet, addFinding)

	// 1b. P0/P1: External package dependencies, `[dependencies]` aliases, `[overrides]`,
	//     and module package-ownership transfers (NEVER filtered by onlyModSet — P0-5, P1-4, C4).
	diffDependencies(baseProg, headProg, addFinding)

	// 2. P0: `@test` mock / test-file handler leaking into production `with` bindings.
	checkTestMockLeaks(headProg, onlyModSet, addFinding)

	// 3. P1: Production `with` handler wiring edge diff.
	diffProductionWiring(baseProg, headProg, onlyModSet, addFinding)

	// 4. P0: `@sealed` effects & transitive closure fingerprinting across ALL non-std source
	//        (including external packages under packages/ext — Opus Review #2 Patch #4).
	diffSealedEffects(baseProg, headProg, onlyModSet, addFinding)

	// 5. Public API signatures, effect rows, new effectful pubs, `@idempotent` removal,
	//    and relational M4 contract VCs.
	diffCtx := vir.BuildDiffContext(baseProg, headProg)
	var tasks []relationalTask
	diffModulesAndDecls(baseProg, headProg, diffCtx, onlyModSet, addFinding, &tasks)

	// Also audit production `impl` effect-row expansion/shrinkage on matched impls.
	diffProductionImplEffects(baseProg, headProg, onlyModSet, addFinding)

	// Propagate any static VIR diagnostics from DiffContext.
	if len(diffCtx.Diagnostics) > 0 {
		report.Diagnostics = append(report.Diagnostics, diffCtx.Diagnostics...)
	}

	// 6. Dispatch all relational VCs over ONE shared SMT-LIB2 session & confirm witnesses.
	var solverErr error
	if len(tasks) > 0 {
		solverErr = runRelationalTasks(ctx, cfg, baseProg, headProg, diffCtx, tasks, addFinding, &report.Diagnostics)
	}

	// 7. Sort deterministically and tally P0 / P1 counts.
	sortDiffFindings(findings)
	if len(report.Diagnostics) > 0 {
		cst.SortDiagnostics(report.Diagnostics)
	}
	report.Findings = findings
	for _, f := range findings {
		if f.Severity == DiffP0 {
			report.P0Count++
		} else if f.Severity == DiffP1 {
			report.P1Count++
		}
	}
	report.DurationMs = time.Since(start).Milliseconds()
	return report, solverErr
}

// -----------------------------------------------------------------------------
// 1. Layers Diff (SHR-DIFF-P0-LAYERS)
// -----------------------------------------------------------------------------

func moduleInFilter(modPath string, onlyModSet map[string]bool) bool {
	return len(onlyModSet) == 0 || onlyModSet[modPath]
}

func formatLayerName(layer string) string {
	if layer == "" {
		return "<unlayered>"
	}
	return layer
}

func sortedUniqueStrings(in []string) []string {
	if len(in) == 0 {
		return nil
	}
	cp := make([]string, len(in))
	copy(cp, in)
	slices.Sort(cp)
	return slices.Compact(cp)
}

func manifestLayersSorted(m *sir.Manifest) (bool, []string, map[string]*sir.LayerRule) {
	if m == nil {
		return false, nil, nil
	}
	byName := make(map[string]*sir.LayerRule, len(m.Layers))
	names := make([]string, 0, len(m.Layers))
	for _, rule := range m.Layers {
		if rule != nil && rule.Name != "" {
			if _, exists := byName[rule.Name]; !exists {
				names = append(names, rule.Name)
			}
			byName[rule.Name] = rule
		}
	}
	if len(byName) == 0 && len(m.LayerByName) > 0 {
		for _, name := range slices.Sorted(maps.Keys(m.LayerByName)) {
			rule := m.LayerByName[name]
			if rule != nil && name != "" {
				byName[name] = rule
				names = append(names, name)
			}
		}
	}
	slices.Sort(names)
	names = slices.Compact(names)
	return m.Layered || len(names) > 0, names, byName
}

func diffLayers(baseProg, headProg *sir.Program, onlyModSet map[string]bool, add func(DiffFinding)) {
	baseLayered, baseNames, baseLayers := manifestLayersSorted(baseProg.Manifest)
	headLayered, headNames, headLayers := manifestLayersSorted(headProg.Manifest)

	manifestFile := "sheer.toml"
	if headProg.Manifest != nil && headProg.Manifest.Path != "" {
		manifestFile = headProg.Manifest.Path
	} else if baseProg.Manifest != nil && baseProg.Manifest.Path != "" {
		manifestFile = baseProg.Manifest.Path
	}

	// P0-5: Manifest-level SHR-DIFF-P0-LAYERS findings are NEVER suppressed by onlyModSet.
	if baseLayered != headLayered {
		var msg, detail string
		if baseLayered && !headLayered {
			msg = "architectural layers disabled in sheer.toml (layered -> unlayered)"
			detail = fmt.Sprintf("removed layers: %v", baseNames)
		} else {
			msg = "architectural layers enabled in sheer.toml (unlayered -> layered)"
			detail = fmt.Sprintf("added layers: %v", headNames)
		}
		add(DiffFinding{
			Severity:      DiffP0,
			Code:          CodeDiffP0Layers,
			Module:        "sheer.toml",
			Symbol:        "[layers]",
			File:          manifestFile,
			Message:       msg,
			Detail:        detail,
			WitnessStatus: WitnessNotApplicable,
		})
	}

	allNames := make([]string, 0, len(baseNames)+len(headNames))
	allNames = append(allNames, baseNames...)
	allNames = append(allNames, headNames...)
	slices.Sort(allNames)
	allNames = slices.Compact(allNames)

	for _, name := range allNames {
		bRule := baseLayers[name]
		hRule := headLayers[name]
		sym := "[layers." + name + "]"

		switch {
		case bRule == nil && hRule != nil:
			add(DiffFinding{
				Severity:      DiffP0,
				Code:          CodeDiffP0Layers,
				Module:        "sheer.toml",
				Symbol:        sym,
				File:          manifestFile,
				Message:       fmt.Sprintf("layer `%s` added in sheer.toml", sym),
				Detail:        fmt.Sprintf("paths: %v", hRule.Paths),
				WitnessStatus: WitnessNotApplicable,
			})
		case bRule != nil && hRule == nil:
			add(DiffFinding{
				Severity:      DiffP0,
				Code:          CodeDiffP0Layers,
				Module:        "sheer.toml",
				Symbol:        sym,
				File:          manifestFile,
				Message:       fmt.Sprintf("layer `%s` removed in sheer.toml", sym),
				Detail:        fmt.Sprintf("paths: %v", bRule.Paths),
				WitnessStatus: WitnessNotApplicable,
			})
		case bRule != nil && hRule != nil:
			var diffs []string
			if !slices.Equal(bRule.Paths, hRule.Paths) {
				diffs = append(diffs, fmt.Sprintf("paths: %v -> %v", bRule.Paths, hRule.Paths))
			}
			if bSet, hSet := sortedUniqueStrings(bRule.DependsOn), sortedUniqueStrings(hRule.DependsOn); !slices.Equal(bSet, hSet) {
				diffs = append(diffs, fmt.Sprintf("depends_on: %v -> %v", bSet, hSet))
			}
			if bSet, hSet := sortedUniqueStrings(bRule.AllowStd), sortedUniqueStrings(hRule.AllowStd); !slices.Equal(bSet, hSet) {
				diffs = append(diffs, fmt.Sprintf("allow_std: %v -> %v", bSet, hSet))
			}
			if bSet, hSet := sortedUniqueStrings(bRule.AllowDeps), sortedUniqueStrings(hRule.AllowDeps); !slices.Equal(bSet, hSet) {
				diffs = append(diffs, fmt.Sprintf("allow_deps: %v -> %v", bSet, hSet))
			}
			if bSet, hSet := sortedUniqueStrings(bRule.AllowEffects), sortedUniqueStrings(hRule.AllowEffects); !slices.Equal(bSet, hSet) {
				diffs = append(diffs, fmt.Sprintf("allow_effects: %v -> %v", bSet, hSet))
			}
			if bRule.AllowEffectDecls != hRule.AllowEffectDecls {
				diffs = append(diffs, fmt.Sprintf("allow_effect_decls: %t -> %t", bRule.AllowEffectDecls, hRule.AllowEffectDecls))
			}
			if bRule.AllowActors != hRule.AllowActors {
				diffs = append(diffs, fmt.Sprintf("allow_actors: %t -> %t", bRule.AllowActors, hRule.AllowActors))
			}
			if bRule.AllowMain != hRule.AllowMain {
				diffs = append(diffs, fmt.Sprintf("allow_main: %t -> %t", bRule.AllowMain, hRule.AllowMain))
			}
			if bRule.PublicBoundary != hRule.PublicBoundary {
				diffs = append(diffs, fmt.Sprintf("public_boundary: %t -> %t", bRule.PublicBoundary, hRule.PublicBoundary))
			}
			if len(diffs) > 0 {
				add(DiffFinding{
					Severity:      DiffP0,
					Code:          CodeDiffP0Layers,
					Module:        "sheer.toml",
					Symbol:        sym,
					File:          manifestFile,
					Message:       fmt.Sprintf("layer `%s` configuration changed in sheer.toml", sym),
					Detail:        strings.Join(diffs, "; "),
					WitnessStatus: WitnessNotApplicable,
				})
			}
		}
	}

	for _, bMod := range userProductionModules(baseProg) {
		if !moduleInFilter(bMod.Path, onlyModSet) {
			continue
		}
		hMod := headProg.CanonicalModule(bMod.Path)
		if hMod == nil || hMod.IsTestFile || hMod.IsExternal || hMod.Package == "std" {
			continue
		}
		if bMod.Layer != hMod.Layer {
			add(DiffFinding{
				Severity:      DiffP0,
				Code:          CodeDiffP0Layers,
				Module:        hMod.Path,
				Symbol:        hMod.Path,
				File:          hMod.FilePath,
				Message:       fmt.Sprintf("module `%s` changed architectural layer (`%s` -> `%s`)", hMod.Path, formatLayerName(bMod.Layer), formatLayerName(hMod.Layer)),
				WitnessStatus: WitnessNotApplicable,
			})
		}
	}
}

// -----------------------------------------------------------------------------
// 1b. Multi-Package Dependencies, [overrides], and Ownership Transfer (P0-5, P1-4, C4)
// -----------------------------------------------------------------------------

func formatPackageRecordSummary(rec *sir.PackageRecord) string {
	if rec == nil {
		return ""
	}
	var parts []string
	if rec.Source != "" {
		parts = append(parts, "source="+rec.Source)
	}
	if rec.Target != "" {
		parts = append(parts, "target="+rec.Target)
	}
	if rec.Subdir != "" {
		parts = append(parts, "subdir="+rec.Subdir)
	}
	if rec.Rev != "" {
		parts = append(parts, "rev="+rec.Rev)
	}
	if rec.ContentHash != "" {
		parts = append(parts, "hash="+rec.ContentHash)
	}
	if rec.ViaParent != "" {
		parts = append(parts, "via_parent="+rec.ViaParent)
	}
	if rec.ViaPath != "" {
		parts = append(parts, "via_path="+rec.ViaPath)
	}
	return strings.Join(parts, ", ")
}

func formatOverrideSpec(ov sir.OverrideSpec) string {
	switch ov.Source {
	case "path":
		return fmt.Sprintf("path=%q", ov.Path)
	case "git":
		var parts []string
		parts = append(parts, fmt.Sprintf("git=%q", ov.Git))
		if ov.Tag != "" {
			parts = append(parts, fmt.Sprintf("tag=%q", ov.Tag))
		}
		if ov.Rev != "" {
			parts = append(parts, fmt.Sprintf("rev=%q", ov.Rev))
		}
		if ov.Subdir != "" {
			parts = append(parts, fmt.Sprintf("subdir=%q", ov.Subdir))
		}
		return strings.Join(parts, ", ")
	default:
		return ov.Source
	}
}

func formatModuleOwner(m *sir.Module) string {
	if m == nil {
		return "<none>"
	}
	if !m.IsExternal {
		if m.Package != "" {
			return fmt.Sprintf("root:%s", m.Package)
		}
		return "root"
	}
	return fmt.Sprintf("dep:%s", m.Package)
}

func diffDependencies(baseProg, headProg *sir.Program, add func(DiffFinding)) {
	manifestFile := "sheer.toml"
	if headProg.Manifest != nil && headProg.Manifest.Path != "" {
		manifestFile = headProg.Manifest.Path
	} else if baseProg.Manifest != nil && baseProg.Manifest.Path != "" {
		manifestFile = baseProg.Manifest.Path
	}

	// 1. Compare external PackageRecords by sorted CanonicalName.
	baseExt := make(map[string]*sir.PackageRecord)
	headExt := make(map[string]*sir.PackageRecord)
	var allPkgNames []string
	for _, rec := range baseProg.Packages {
		if rec == nil || !rec.IsExternal || rec.CanonicalName == "" {
			continue
		}
		baseExt[rec.CanonicalName] = rec
		allPkgNames = append(allPkgNames, rec.CanonicalName)
	}
	for _, rec := range headProg.Packages {
		if rec == nil || !rec.IsExternal || rec.CanonicalName == "" {
			continue
		}
		headExt[rec.CanonicalName] = rec
		allPkgNames = append(allPkgNames, rec.CanonicalName)
	}
	slices.Sort(allPkgNames)
	allPkgNames = slices.Compact(allPkgNames)

	for _, ns := range allPkgNames {
		bRec := baseExt[ns]
		hRec := headExt[ns]
		switch {
		case bRec == nil && hRec != nil:
			add(DiffFinding{
				Severity:      DiffP0,
				Code:          CodeDiffP0Deps,
				Module:        "sheer.toml",
				Symbol:        "+" + ns,
				File:          manifestFile,
				Message:       fmt.Sprintf("external dependency package `%s` added", ns),
				Detail:        formatPackageRecordSummary(hRec),
				WitnessStatus: WitnessNotApplicable,
			})
		case bRec != nil && hRec == nil:
			// P0-5: Dependency removal is ALWAYS P0 (never P1).
			add(DiffFinding{
				Severity:      DiffP0,
				Code:          CodeDiffP0Deps,
				Module:        "sheer.toml",
				Symbol:        "-" + ns,
				File:          manifestFile,
				Message:       fmt.Sprintf("external dependency package `%s` removed", ns),
				Detail:        formatPackageRecordSummary(bRec),
				WitnessStatus: WitnessNotApplicable,
			})
		case bRec != nil && hRec != nil:
			var diffs []string
			if bRec.Source != hRec.Source {
				diffs = append(diffs, fmt.Sprintf("source: %s -> %s", bRec.Source, hRec.Source))
			}
			if bRec.Target != hRec.Target {
				diffs = append(diffs, fmt.Sprintf("target: %s -> %s", bRec.Target, hRec.Target))
			}
			if bRec.Subdir != hRec.Subdir {
				diffs = append(diffs, fmt.Sprintf("subdir: %q -> %q", bRec.Subdir, hRec.Subdir))
			}
			if bRec.Rev != hRec.Rev {
				diffs = append(diffs, fmt.Sprintf("rev: %s -> %s", bRec.Rev, hRec.Rev))
			}
			if bRec.ContentHash != hRec.ContentHash {
				diffs = append(diffs, fmt.Sprintf("content_hash: %s -> %s", bRec.ContentHash, hRec.ContentHash))
			}
			if bRec.ViaParent != hRec.ViaParent {
				diffs = append(diffs, fmt.Sprintf("via_parent: %q -> %q", bRec.ViaParent, hRec.ViaParent))
			}
			if bRec.ViaPath != hRec.ViaPath {
				diffs = append(diffs, fmt.Sprintf("via_path: %q -> %q", bRec.ViaPath, hRec.ViaPath))
			}
			if len(diffs) > 0 {
				add(DiffFinding{
					Severity:      DiffP0,
					Code:          CodeDiffP0Deps,
					Module:        "sheer.toml",
					Symbol:        ns,
					File:          manifestFile,
					Message:       fmt.Sprintf("external dependency package `%s` changed", ns),
					Detail:        strings.Join(diffs, "; "),
					WitnessStatus: WitnessNotApplicable,
				})
			} else {
				bRefs := sortedUniqueStrings(bRec.RequestedRefs)
				hRefs := sortedUniqueStrings(hRec.RequestedRefs)
				if !slices.Equal(bRefs, hRefs) {
					add(DiffFinding{
						Severity:      DiffP1,
						Code:          CodeDiffP1Deps,
						Module:        "sheer.toml",
						Symbol:        ns,
						File:          manifestFile,
						Message:       fmt.Sprintf("external dependency package `%s` requested refs changed (resolved content identical)", ns),
						Detail:        fmt.Sprintf("requested_refs: %v -> %v", bRefs, hRefs),
						WitnessStatus: WitnessNotApplicable,
					})
				}
			}
		}
	}

	// 2. Compare root [dependencies] alias mappings sorted by Alias.
	baseDeps := make(map[string]sir.DepSpec)
	headDeps := make(map[string]sir.DepSpec)
	var allAliases []string
	if baseProg.Manifest != nil {
		for _, d := range baseProg.Manifest.Deps {
			baseDeps[d.Alias] = d
			allAliases = append(allAliases, d.Alias)
		}
	}
	if headProg.Manifest != nil {
		for _, d := range headProg.Manifest.Deps {
			headDeps[d.Alias] = d
			allAliases = append(allAliases, d.Alias)
		}
	}
	slices.Sort(allAliases)
	allAliases = slices.Compact(allAliases)

	for _, alias := range allAliases {
		bDep, bOk := baseDeps[alias]
		hDep, hOk := headDeps[alias]
		sym := "[dependencies." + alias + "]"
		switch {
		case !bOk && hOk:
			add(DiffFinding{
				Severity:      DiffP0,
				Code:          CodeDiffP0Deps,
				Module:        "sheer.toml",
				Symbol:        sym,
				File:          manifestFile,
				Message:       fmt.Sprintf("dependency alias `%s` (-> `%s`) added in sheer.toml", alias, hDep.ExpectedCanonicalName()),
				WitnessStatus: WitnessNotApplicable,
			})
		case bOk && !hOk:
			add(DiffFinding{
				Severity:      DiffP0,
				Code:          CodeDiffP0Deps,
				Module:        "sheer.toml",
				Symbol:        sym,
				File:          manifestFile,
				Message:       fmt.Sprintf("dependency alias `%s` (-> `%s`) removed from sheer.toml", alias, bDep.ExpectedCanonicalName()),
				WitnessStatus: WitnessNotApplicable,
			})
		case bOk && hOk:
			bTarget := bDep.ExpectedCanonicalName()
			hTarget := hDep.ExpectedCanonicalName()
			if bTarget != hTarget {
				add(DiffFinding{
					Severity:      DiffP0,
					Code:          CodeDiffP0Deps,
					Module:        "sheer.toml",
					Symbol:        sym,
					File:          manifestFile,
					Message:       fmt.Sprintf("dependency alias `%s` remapped (`%s` -> `%s`) in sheer.toml", alias, bTarget, hTarget),
					WitnessStatus: WitnessNotApplicable,
				})
			}
		}
	}

	// 3. Compare root [overrides] sorted by CanonicalName (P1-4).
	baseOvs := make(map[string]sir.OverrideSpec)
	headOvs := make(map[string]sir.OverrideSpec)
	var allOverrides []string
	if baseProg.Manifest != nil {
		for _, ov := range baseProg.Manifest.Overrides {
			baseOvs[ov.CanonicalName] = ov
			allOverrides = append(allOverrides, ov.CanonicalName)
		}
	}
	if headProg.Manifest != nil {
		for _, ov := range headProg.Manifest.Overrides {
			headOvs[ov.CanonicalName] = ov
			allOverrides = append(allOverrides, ov.CanonicalName)
		}
	}
	slices.Sort(allOverrides)
	allOverrides = slices.Compact(allOverrides)

	for _, ns := range allOverrides {
		bOv, bOk := baseOvs[ns]
		hOv, hOk := headOvs[ns]
		sym := "[overrides." + ns + "]"
		switch {
		case !bOk && hOk:
			add(DiffFinding{
				Severity:      DiffP0,
				Code:          CodeDiffP0Deps,
				Module:        "sheer.toml",
				Symbol:        sym,
				File:          manifestFile,
				Message:       fmt.Sprintf("dependency override `%s` added in sheer.toml", sym),
				Detail:        formatOverrideSpec(hOv),
				WitnessStatus: WitnessNotApplicable,
			})
		case bOk && !hOk:
			add(DiffFinding{
				Severity:      DiffP0,
				Code:          CodeDiffP0Deps,
				Module:        "sheer.toml",
				Symbol:        sym,
				File:          manifestFile,
				Message:       fmt.Sprintf("dependency override `%s` removed from sheer.toml", sym),
				Detail:        formatOverrideSpec(bOv),
				WitnessStatus: WitnessNotApplicable,
			})
		case bOk && hOk:
			if bOv.Source != hOv.Source || bOv.Path != hOv.Path || bOv.Git != hOv.Git ||
				bOv.Tag != hOv.Tag || bOv.Rev != hOv.Rev || bOv.Subdir != hOv.Subdir {
				add(DiffFinding{
					Severity:      DiffP0,
					Code:          CodeDiffP0Deps,
					Module:        "sheer.toml",
					Symbol:        sym,
					File:          manifestFile,
					Message:       fmt.Sprintf("dependency override `%s` modified in sheer.toml", sym),
					Detail:        fmt.Sprintf("%s -> %s", formatOverrideSpec(bOv), formatOverrideSpec(hOv)),
					WitnessStatus: WitnessNotApplicable,
				})
			}
		}
	}

	// 4. Module package-ownership transfer (P0-5, NEVER suppressed by onlyModSet).
	for _, bMod := range allNonStdProdModules(baseProg) {
		hMod := headProg.CanonicalModule(bMod.Path)
		if hMod == nil || hMod.IsTestFile || hMod.Package == "std" || strings.HasPrefix(hMod.Path, "std.") {
			continue
		}
		if bMod.IsExternal != hMod.IsExternal || bMod.Package != hMod.Package {
			add(DiffFinding{
				Severity:      DiffP0,
				Code:          CodeDiffP0Deps,
				Module:        hMod.Path,
				Symbol:        hMod.Path,
				File:          hMod.FilePath,
				Message:       fmt.Sprintf("module `%s` transferred package ownership (%s -> %s)", hMod.Path, formatModuleOwner(bMod), formatModuleOwner(hMod)),
				WitnessStatus: WitnessNotApplicable,
			})
		}
	}
}

// -----------------------------------------------------------------------------
// 2. Test Mock Leak Check (SHR-DIFF-P0-TEST-MOCK)
// -----------------------------------------------------------------------------

func isTestCallerFn(prog *sir.Program, modPath, callerFn string) bool {
	if prog == nil || modPath == "" || callerFn == "" {
		return false
	}
	m := prog.CanonicalModule(modPath)
	if m == nil {
		return false
	}
	if sig := m.Fns[callerFn]; sig != nil && sig.IsTest {
		return true
	}
	return false
}

func checkTestMockLeaks(headProg *sir.Program, onlyModSet map[string]bool, add func(DiffFinding)) {
	// Check production WiringEdges for handlers originating from test files.
	for _, edge := range headProg.WiringEdges {
		if edge.IsTestFile || !moduleInFilter(edge.Module, onlyModSet) {
			continue
		}
		if isTestCallerFn(headProg, edge.Module, edge.CallerFn) {
			continue
		}
		if isTestOriginHandler(headProg, edge.HandlerType) {
			file := ""
			if m := headProg.CanonicalModule(edge.Module); m != nil {
				file = m.FilePath
			}
			add(DiffFinding{
				Severity:      DiffP0,
				Code:          CodeDiffP0TestMock,
				Module:        edge.Module,
				Symbol:        edge.CallerFn,
				File:          file,
				Span:          edge.Span,
				Message:       fmt.Sprintf("test-only mock/handler `%s` leaks into production `with` binding for `%s`", edge.HandlerType, qualifyName(edge.EffectModule, edge.EffectName)),
				WitnessStatus: WitnessNotApplicable,
			})
		}
	}

	// Also walk AST `WithExpr` bindings in production modules via WithBindingImpls
	// to catch any `@test`-attributed impl or `IsTestFile` impl bound in production code.
	for _, mod := range userProductionModules(headProg) {
		if mod.File == nil || !moduleInFilter(mod.Path, onlyModSet) {
			continue
		}
		walkFileWithBindings(mod.File, func(caller string, wb *cst.WithBinding) {
			implRec := headProg.WithBindingImpls[wb]
			if implRec == nil {
				return
			}
			if implRec.IsTestFile || hasAttr(implDeclAttrs(implRec.Decl), "test") {
				add(DiffFinding{
					Severity:      DiffP0,
					Code:          CodeDiffP0TestMock,
					Module:        mod.Path,
					Symbol:        caller,
					File:          mod.FilePath,
					Span:          wb.Span,
					Message:       fmt.Sprintf("`@test` impl for `%s` leaks into production `with` binding", formatNamedType(implRec.Target)),
					WitnessStatus: WitnessNotApplicable,
				})
			}
		})
	}
}

func isTestOriginHandler(prog *sir.Program, handlerType string) bool {
	if strings.Contains(handlerType, "_test.") {
		return true
	}
	if dot := strings.LastIndexByte(handlerType, '.'); dot > 0 {
		modPath := handlerType[:dot]
		if m := prog.CanonicalModule(modPath); m != nil && m.IsTestFile {
			return true
		}
	}
	return false
}

func implDeclAttrs(d *cst.ImplDecl) []*cst.Attr {
	if d == nil {
		return nil
	}
	return d.Attrs
}

func hasAttr(attrs []*cst.Attr, name string) bool {
	for _, a := range attrs {
		if a != nil && a.Name == name {
			return true
		}
	}
	return false
}

// -----------------------------------------------------------------------------
// 3. Production Wiring Edge Diff (SHR-DIFF-P1-WIRING)
// -----------------------------------------------------------------------------

type wiringEdgeEntry struct {
	key  string
	edge sir.HandlerWiringEdge
	file string
}

func diffProductionWiring(baseProg, headProg *sir.Program, onlyModSet map[string]bool, add func(DiffFinding)) {
	collect := func(prog *sir.Program) ([]wiringEdgeEntry, map[string]int) {
		var list []wiringEdgeEntry
		counts := make(map[string]int)
		for _, e := range prog.WiringEdges {
			if e.IsTestFile || !moduleInFilter(e.Module, onlyModSet) {
				continue
			}
			m := prog.CanonicalModule(e.Module)
			if m != nil && (m.IsTestFile || m.IsExternal || m.Package == "std") {
				continue
			}
			// Skip `@test` functions even when declared inside a non-test `.sheer` file.
			if isTestCallerFn(prog, e.Module, e.CallerFn) {
				continue
			}
			key := fmt.Sprintf("%s|%s|%s|%s|%s|%t", e.Module, e.CallerFn, e.EffectModule, e.EffectName, e.HandlerType, e.IsDerived)
			file := ""
			if m != nil {
				file = m.FilePath
			}
			if counts[key] == 0 {
				list = append(list, wiringEdgeEntry{key: key, edge: e, file: file})
			}
			counts[key]++
		}
		slices.SortFunc(list, func(a, b wiringEdgeEntry) int {
			return cmp.Compare(a.key, b.key)
		})
		return list, counts
	}

	baseList, baseCounts := collect(baseProg)
	headList, headCounts := collect(headProg)

	for _, entry := range headList {
		if headCounts[entry.key] > baseCounts[entry.key] {
			e := entry.edge
			add(DiffFinding{
				Severity:      DiffP1,
				Code:          CodeDiffP1Wiring,
				Module:        e.Module,
				Symbol:        e.CallerFn,
				File:          entry.file,
				Span:          e.Span,
				Message:       fmt.Sprintf("added production `with` wiring `%s -> %s` in `%s`", qualifyName(e.EffectModule, e.EffectName), e.HandlerType, e.CallerFn),
				WitnessStatus: WitnessNotApplicable,
			})
		}
	}
	for _, entry := range baseList {
		if baseCounts[entry.key] > headCounts[entry.key] {
			e := entry.edge
			add(DiffFinding{
				Severity:      DiffP1,
				Code:          CodeDiffP1Wiring,
				Module:        e.Module,
				Symbol:        e.CallerFn,
				File:          entry.file,
				Span:          e.Span,
				Message:       fmt.Sprintf("removed production `with` wiring `%s -> %s` in `%s`", qualifyName(e.EffectModule, e.EffectName), e.HandlerType, e.CallerFn),
				WitnessStatus: WitnessNotApplicable,
			})
		}
	}
}

// -----------------------------------------------------------------------------
// 4. @sealed Effects & Transitive Closure Fingerprinting (SHR-DIFF-P0-SEALED)
//    Includes ALL loaded non-std source (including packages/ext)!
// -----------------------------------------------------------------------------

type sealedImplItem struct {
	key  string
	rec  *sir.ImplRecord
	file string
}

func diffSealedEffects(baseProg, headProg *sir.Program, onlyModSet map[string]bool, add func(DiffFinding)) {
	// Check if any `@sealed` effect dropped `@sealed`.
	for _, bMod := range allNonStdProdModules(baseProg) {
		if !moduleInFilter(bMod.Path, onlyModSet) {
			continue
		}
		for _, tname := range bMod.TypeOrder {
			bTD := bMod.Types[tname]
			if bTD == nil || bTD.Kind != sir.SymEffect || !bTD.Sealed {
				continue
			}
			hTD := headProg.LookupType(bMod.Path, tname)
			if hTD != nil && hTD.Kind == sir.SymEffect && !hTD.Sealed {
				file := bMod.FilePath
				if hMod := headProg.CanonicalModule(bMod.Path); hMod != nil {
					file = hMod.FilePath
				}
				add(DiffFinding{
					Severity:      DiffP0,
					Code:          CodeDiffP0Sealed,
					Module:        bMod.Path,
					Symbol:        tname,
					File:          file,
					Span:          hTD.Span,
					Message:       fmt.Sprintf("`@sealed` attribute removed from effect `%s`", tname),
					WitnessStatus: WitnessNotApplicable,
				})
			}
		}
	}

	collectSealedImpls := func(prog *sir.Program) ([]sealedImplItem, map[string]*sir.ImplRecord) {
		var items []sealedImplItem
		byKey := make(map[string]*sir.ImplRecord)
		for _, mod := range allNonStdProdModules(prog) {
			if !moduleInFilter(mod.Path, onlyModSet) {
				continue
			}
			for _, implRec := range mod.Impls {
				if implRec == nil || implRec.IsTestFile || implRec.Target == nil || implRec.ForType == nil {
					continue
				}
				targetTD := prog.LookupType(implRec.Target.Module, implRec.Target.Name)
				if targetTD == nil || targetTD.Kind != sir.SymEffect || !targetTD.Sealed {
					continue
				}
				key := fmt.Sprintf("%s|impl %s for %s", implRec.Module, formatNamedType(implRec.Target), formatNamedType(implRec.ForType))
				if _, dup := byKey[key]; !dup {
					byKey[key] = implRec
					items = append(items, sealedImplItem{
						key:  key,
						rec:  implRec,
						file: mod.FilePath,
					})
				}
			}
		}
		slices.SortFunc(items, func(a, b sealedImplItem) int {
			return cmp.Compare(a.key, b.key)
		})
		return items, byKey
	}

	baseItems, baseMap := collectSealedImpls(baseProg)
	headItems, headMap := collectSealedImpls(headProg)

	for _, item := range baseItems {
		if headMap[item.key] == nil {
			add(DiffFinding{
				Severity:      DiffP0,
				Code:          CodeDiffP0Sealed,
				Module:        item.rec.Module,
				Symbol:        fmt.Sprintf("impl(%s for %s)", item.rec.Target.Name, item.rec.ForType.Name),
				File:          item.file,
				Span:          item.rec.Span,
				Message:       fmt.Sprintf("production `impl %s for %s` for `@sealed` effect was removed", item.rec.Target.Name, item.rec.ForType.Name),
				WitnessStatus: WitnessNotApplicable,
			})
		}
	}

	for _, item := range headItems {
		baseRec := baseMap[item.key]
		if baseRec == nil {
			add(DiffFinding{
				Severity:      DiffP0,
				Code:          CodeDiffP0Sealed,
				Module:        item.rec.Module,
				Symbol:        fmt.Sprintf("impl(%s for %s)", item.rec.Target.Name, item.rec.ForType.Name),
				File:          item.file,
				Span:          item.rec.Span,
				Message:       fmt.Sprintf("new production `impl %s for %s` added for `@sealed` effect", item.rec.Target.Name, item.rec.ForType.Name),
				WitnessStatus: WitnessNotApplicable,
			})
			continue
		}

		// Both exist: compare transitive canonical fingerprints across ALL loaded non-std modules!
		baseFP := computeSealedTransitiveFingerprint(baseProg, baseRec)
		headFP := computeSealedTransitiveFingerprint(headProg, item.rec)
		if baseFP.hash != headFP.hash {
			changed := diffFingerprintEntries(baseFP.entries, headFP.entries)
			detail := "transitive dependency modified"
			if len(changed) > 0 {
				detail = "changed in transitive closure: " + strings.Join(changed, ", ")
			}
			add(DiffFinding{
				Severity:      DiffP0,
				Code:          CodeDiffP0Sealed,
				Module:        item.rec.Module,
				Symbol:        fmt.Sprintf("impl(%s for %s)", item.rec.Target.Name, item.rec.ForType.Name),
				File:          item.file,
				Span:          item.rec.Span,
				Message:       fmt.Sprintf("production `impl %s for %s` for `@sealed` effect (or its transitive dependencies) changed", item.rec.Target.Name, item.rec.ForType.Name),
				Detail:        detail,
				WitnessStatus: WitnessNotApplicable,
			})
		}
	}
}

type fpEntry struct {
	key  string
	body string
}

type transitiveFingerprint struct {
	entries []fpEntry
	hash    string
}

type fpQueueItem struct {
	key  string
	mod  *sir.Module
	decl cst.Decl
}

// computeSealedTransitiveFingerprint computes a canonical SHA-256 fingerprint of
// implRec plus its entire transitive closure of helper functions, methods, consts,
// referenced nominal types, and nested impls across ALL loaded non-`std` modules
// (including external packages such as `packages/ext/...`).
func computeSealedTransitiveFingerprint(prog *sir.Program, implRec *sir.ImplRecord) transitiveFingerprint {
	visited := make(map[string]bool)
	var queue []fpQueueItem
	var entries []fpEntry

	enqueue := func(key string, mod *sir.Module, decl cst.Decl) {
		if key == "" || mod == nil || decl == nil || mod.Package == "std" || strings.HasPrefix(mod.Path, "std.") {
			return
		}
		if visited[key] {
			return
		}
		visited[key] = true
		queue = append(queue, fpQueueItem{key: key, mod: mod, decl: decl})
	}

	enqueueType := func(modPath, typeName string) {
		if modPath == "" || modPath == "std" || strings.HasPrefix(modPath, "std.") {
			return
		}
		m := prog.CanonicalModule(modPath)
		if m == nil || m.File == nil {
			return
		}
		for _, d := range m.File.Decls {
			switch td := d.(type) {
			case *cst.StructDecl:
				if td.Name == typeName {
					enqueue("type:"+modPath+"."+typeName, m, td)
				}
			case *cst.EnumDecl:
				if td.Name == typeName {
					enqueue("type:"+modPath+"."+typeName, m, td)
				}
			case *cst.TypeDecl:
				if td.Name == typeName {
					enqueue("type:"+modPath+"."+typeName, m, td)
				}
			case *cst.ActorDecl:
				if td.Name == typeName {
					enqueue("type:"+modPath+"."+typeName, m, td)
				}
			case *cst.EffectDecl:
				if td.Name == typeName {
					enqueue("type:"+modPath+"."+typeName, m, td)
				}
			case *cst.InterfaceDecl:
				if td.Name == typeName {
					enqueue("type:"+modPath+"."+typeName, m, td)
				}
			}
		}
	}

	var enqueueSirType func(t sir.Type, depth int)
	enqueueSirType = func(t sir.Type, depth int) {
		if t == nil || depth > 16 {
			return
		}
		t = sir.Prune(t)
		switch v := t.(type) {
		case *sir.NamedType:
			if v.Module != "" {
				enqueueType(v.Module, v.Name)
			}
			for _, a := range v.Args {
				enqueueSirType(a, depth+1)
			}
		case *sir.FnType:
			for _, p := range v.Params {
				enqueueSirType(p.Type, depth+1)
			}
			enqueueSirType(v.Return, depth+1)
		case *sir.DerivedHandleType:
			enqueueSirType(v.Effect, depth+1)
		}
	}

	enqueueFn := func(modPath, recvType, fnName string) {
		if modPath == "" || modPath == "std" || strings.HasPrefix(modPath, "std.") {
			return
		}
		m := prog.CanonicalModule(modPath)
		if m == nil {
			return
		}
		if recvType == "" {
			if sig := m.Fns[fnName]; sig != nil && sig.Decl != nil {
				enqueue("fn:"+modPath+"."+fnName, m, sig.Decl)
			}
			return
		}
		if td := m.Types[recvType]; td != nil {
			for _, meth := range td.Methods {
				if meth != nil && meth.Name == fnName && meth.Decl != nil {
					enqueue("method:"+modPath+"."+recvType+"."+fnName, m, meth.Decl)
				}
			}
		}
	}

	enqueueConst := func(modPath, constName string) {
		if modPath == "" || modPath == "std" || strings.HasPrefix(modPath, "std.") {
			return
		}
		m := prog.CanonicalModule(modPath)
		if m == nil || m.File == nil {
			return
		}
		for _, d := range m.File.Decls {
			if cd, ok := d.(*cst.ConstDecl); ok && cd != nil && cd.Name == constName {
				enqueue("const:"+modPath+"."+constName, m, cd)
			}
		}
	}

	enqueueImpl := func(ir *sir.ImplRecord) {
		if ir == nil || ir.Decl == nil || ir.Target == nil || ir.ForType == nil {
			return
		}
		m := prog.CanonicalModule(ir.Module)
		if m == nil {
			return
		}
		key := fmt.Sprintf("impl:%s:%s:%s", ir.Module, formatNamedType(ir.Target), formatNamedType(ir.ForType))
		enqueue(key, m, ir.Decl)
		enqueueSirType(ir.ForType, 0)
		enqueueSirType(ir.Target, 0)
	}

	// Seed with the `@sealed` impl itself.
	enqueueImpl(implRec)

	// BFS over transitive dependencies.
	for head := 0; head < len(queue); head++ {
		item := queue[head]
		formatted := cst.Format(&cst.File{Decls: []cst.Decl{item.decl}})
		entries = append(entries, fpEntry{key: item.key, body: formatted})

		// Follow nominal types declared in fields/variants/inner/ctor/state of visited type decls.
		switch tdAST := item.decl.(type) {
		case *cst.StructDecl:
			if td := item.mod.Types[tdAST.Name]; td != nil {
				for _, f := range td.Fields {
					if f != nil {
						enqueueSirType(f.Type, 0)
					}
				}
			}
		case *cst.EnumDecl:
			if td := item.mod.Types[tdAST.Name]; td != nil {
				for _, vr := range td.Variants {
					if vr != nil {
						for _, pt := range vr.Payload {
							enqueueSirType(pt, 0)
						}
					}
				}
			}
		case *cst.TypeDecl:
			if td := item.mod.Types[tdAST.Name]; td != nil {
				enqueueSirType(td.InnerType, 0)
			}
		case *cst.ActorDecl:
			if td := item.mod.Types[tdAST.Name]; td != nil {
				for _, cp := range td.CtorParams {
					if cp != nil {
						enqueueSirType(cp.Type, 0)
					}
				}
				for _, sf := range td.States {
					if sf != nil {
						enqueueSirType(sf.Type, 0)
					}
				}
			}
		}

		walkDeclExprs(item.decl, func(e cst.Expr) {
			if et := prog.ExprTypes[e]; et != nil {
				enqueueSirType(et, 0)
			}
			if sig := prog.FnRefSigs[e]; sig != nil {
				enqueueFn(sig.Module, sig.ReceiverType, sig.Name)
			}
			if ir := prog.ExprImpls[e]; ir != nil {
				enqueueImpl(ir)
			}
			if ref := prog.ResolvedRefs[e]; ref != nil {
				switch ref.Kind {
				case sir.RefConst:
					enqueueConst(ref.Module, ref.Name)
				case sir.RefFnValue:
					if ref.Sig != nil {
						enqueueFn(ref.Sig.Module, ref.Sig.ReceiverType, ref.Sig.Name)
					} else {
						enqueueFn(ref.Module, ref.TypeName, ref.Name)
					}
				case sir.RefEnumUnit, sir.RefStructField, sir.RefActorState, sir.RefActorCtorParam:
					if ref.Module != "" && ref.TypeName != "" {
						enqueueType(ref.Module, ref.TypeName)
					}
				}
				if ref.Type != nil {
					enqueueSirType(ref.Type, 0)
				}
			}
			switch node := e.(type) {
			case *cst.CallExpr:
				if res := prog.CallTargets[node]; res != nil {
					enqueueFn(res.Module, res.ReceiverType, res.Name)
					if res.Kind == sir.CallActorCtor || res.Kind == sir.CallVariant {
						enqueueType(res.Module, res.Name)
					}
					if res.ReceiverType != "" {
						enqueueType(res.Module, res.ReceiverType)
					}
					if res.Impl != nil {
						enqueueImpl(res.Impl)
					}
					if res.TargetType != nil {
						enqueueSirType(res.TargetType, 0)
					}
					for _, bw := range res.BoundWitnesses {
						if bw.Impl != nil {
							enqueueImpl(bw.Impl)
						}
					}
				}
			case *cst.StringLit:
				for _, seg := range prog.ResolvedInterps[node] {
					if seg.RootConst != nil && seg.RootConst.Kind == sir.RefConst {
						enqueueConst(seg.RootConst.Module, seg.RootConst.Name)
					}
					for _, fr := range seg.FieldRefs {
						if fr != nil && fr.Module != "" && fr.TypeName != "" {
							enqueueType(fr.Module, fr.TypeName)
						}
					}
					if seg.FinalType != nil {
						enqueueSirType(seg.FinalType, 0)
					}
				}
			case *cst.WithExpr:
				for _, wb := range node.Bindings {
					if ir := prog.WithBindingImpls[wb]; ir != nil {
						enqueueImpl(ir)
					}
				}
			}
		})
	}

	slices.SortFunc(entries, func(a, b fpEntry) int {
		return cmp.Compare(a.key, b.key)
	})

	h := sha256.New()
	for _, e := range entries {
		h.Write([]byte(e.key))
		h.Write([]byte{0})
		h.Write([]byte(e.body))
		h.Write([]byte{0})
	}
	return transitiveFingerprint{
		entries: entries,
		hash:    hex.EncodeToString(h.Sum(nil)),
	}
}

func diffFingerprintEntries(baseEntries, headEntries []fpEntry) []string {
	baseMap := make(map[string]string, len(baseEntries))
	for _, e := range baseEntries {
		baseMap[e.key] = e.body
	}
	headMap := make(map[string]string, len(headEntries))
	for _, e := range headEntries {
		headMap[e.key] = e.body
	}
	var changed []string
	seen := make(map[string]bool)
	for _, e := range baseEntries {
		if hb, ok := headMap[e.key]; !ok || hb != e.body {
			seen[e.key] = true
			changed = append(changed, e.key)
		}
	}
	for _, e := range headEntries {
		if !seen[e.key] {
			if _, ok := baseMap[e.key]; !ok {
				changed = append(changed, e.key)
			}
		}
	}
	slices.Sort(changed)
	return changed
}

// -----------------------------------------------------------------------------
// 5. Public Signatures, Effects, New Effectful Pubs, and Relational VCs
// -----------------------------------------------------------------------------

func diffModulesAndDecls(
	baseProg, headProg *sir.Program,
	diffCtx *vir.DiffContext,
	onlyModSet map[string]bool,
	add func(DiffFinding),
	tasks *[]relationalTask,
) {
	allBaseMods := allNonStdProdModules(baseProg)
	headMods := userProductionModules(headProg)

	compared := make(map[string]bool, len(allBaseMods))

	// Walk all non-std production base modules in deterministic order.
	// CRITICAL (P0-5): Compare (bMod, hMod) semantically NOT ONLY when both are root
	// modules, but ALSO whenever package ownership transferred (dep -> root shadowing,
	// root -> dep extraction, or dep A -> dep B transfer) so contract/effect weakening
	// can NEVER be hidden behind a dependency removal + root shadowing swap!
	for _, bMod := range allBaseMods {
		if !moduleInFilter(bMod.Path, onlyModSet) {
			continue
		}
		hMod := headProg.CanonicalModule(bMod.Path)
		hasHMod := hMod != nil && !hMod.IsTestFile && hMod.Package != "std" && !strings.HasPrefix(hMod.Path, "std.")
		if !hasHMod {
			if !bMod.IsExternal {
				// Entire root module removed: flag every `pub` declaration as signature break.
				reportRemovedModulePubs(bMod, add)
			}
			continue
		}

		transferred := bMod.IsExternal != hMod.IsExternal || bMod.Package != hMod.Package
		if bMod.IsExternal && !transferred {
			// Same external dependency module (no ownership transfer); dependency changes
			// are audited at the package/content-hash level by diffDependencies and
			// transitive `@sealed` closure fingerprinting.
			continue
		}

		compared[bMod.Path] = true
		diffSingleModule(baseProg, headProg, bMod, hMod, diffCtx, add, tasks)
	}

	// Walk newly added root modules in head: flag any new effectful `pub` callables (P1).
	for _, hMod := range headMods {
		if !moduleInFilter(hMod.Path, onlyModSet) {
			continue
		}
		if compared[hMod.Path] {
			continue
		}
		reportNewModuleEffectfulPubs(hMod, add)
	}
}

func reportRemovedModulePubs(bMod *sir.Module, add func(DiffFinding)) {
	for _, tname := range bMod.TypeOrder {
		td := bMod.Types[tname]
		if td != nil && td.Pub {
			add(DiffFinding{
				Severity: DiffP0,
				Code:     CodeDiffP0SignatureBreak,
				Module:   bMod.Path,
				Symbol:   tname,
				File:     bMod.FilePath,
				Span:     td.Span,
				Message:  fmt.Sprintf("public %s `%s` removed (module `%s` deleted)", td.Kind, tname, bMod.Path),
			})
		}
	}
	for _, fname := range bMod.FnOrder {
		sig := bMod.Fns[fname]
		if sig != nil && sig.Pub {
			var span cst.Span
			if sig.Decl != nil {
				span = sig.Decl.Span
			}
			add(DiffFinding{
				Severity: DiffP0,
				Code:     CodeDiffP0SignatureBreak,
				Module:   bMod.Path,
				Symbol:   fname,
				File:     bMod.FilePath,
				Span:     span,
				Message:  fmt.Sprintf("public function `%s` removed (module `%s` deleted)", fname, bMod.Path),
			})
		}
	}
	for _, cname := range bMod.ConstOrder {
		if cd := findConstAST(bMod, cname); cd != nil && cd.Pub {
			add(DiffFinding{
				Severity: DiffP0,
				Code:     CodeDiffP0SignatureBreak,
				Module:   bMod.Path,
				Symbol:   cname,
				File:     bMod.FilePath,
				Span:     cd.Span,
				Message:  fmt.Sprintf("public const `%s` removed (module `%s` deleted)", cname, bMod.Path),
			})
		}
	}
}

func reportNewModuleEffectfulPubs(hMod *sir.Module, add func(DiffFinding)) {
	for _, fname := range hMod.FnOrder {
		sig := hMod.Fns[fname]
		if sig != nil && sig.Pub && sig.Effects != nil && !sig.Effects.IsEmpty() {
			var span cst.Span
			if sig.Decl != nil {
				span = sig.Decl.Span
			}
			add(DiffFinding{
				Severity: DiffP1,
				Code:     CodeDiffP1NewEffectfulPb,
				Module:   hMod.Path,
				Symbol:   fname,
				File:     hMod.FilePath,
				Span:     span,
				Message:  fmt.Sprintf("new public effectful function `%s` with effects %s", fname, sig.Effects.String()),
			})
		}
	}
	for _, tname := range hMod.TypeOrder {
		td := hMod.Types[tname]
		if td == nil || !td.Pub {
			continue
		}
		for _, m := range td.Methods {
			if m != nil && m.Pub && m.Effects != nil && !m.Effects.IsEmpty() {
				var span cst.Span
				if m.Decl != nil {
					span = m.Decl.Span
				}
				add(DiffFinding{
					Severity: DiffP1,
					Code:     CodeDiffP1NewEffectfulPb,
					Module:   hMod.Path,
					Symbol:   tname + "." + m.Name,
					File:     hMod.FilePath,
					Span:     span,
					Message:  fmt.Sprintf("new public effectful method `%s.%s` with effects %s", tname, m.Name, m.Effects.String()),
				})
			}
		}
		for _, op := range td.Ops {
			if op != nil && op.Effects != nil && !op.Effects.IsEmpty() {
				var span cst.Span
				if op.Decl != nil {
					span = op.Decl.Span
				}
				add(DiffFinding{
					Severity: DiffP1,
					Code:     CodeDiffP1NewEffectfulPb,
					Module:   hMod.Path,
					Symbol:   tname + "." + op.Name,
					File:     hMod.FilePath,
					Span:     span,
					Message:  fmt.Sprintf("new public effectful operation `%s.%s` with effects %s", tname, op.Name, op.Effects.String()),
				})
			}
		}
	}
}

func diffSingleModule(
	baseProg, headProg *sir.Program,
	bMod, hMod *sir.Module,
	diffCtx *vir.DiffContext,
	add func(DiffFinding),
	tasks *[]relationalTask,
) {
	// A. Module constants (`pub const`).
	for _, cname := range bMod.ConstOrder {
		bcd := findConstAST(bMod, cname)
		if bcd == nil || !bcd.Pub {
			continue
		}
		hcd := findConstAST(hMod, cname)
		if hcd == nil || !hcd.Pub {
			add(DiffFinding{
				Severity: DiffP0,
				Code:     CodeDiffP0SignatureBreak,
				Module:   bMod.Path,
				Symbol:   cname,
				File:     hMod.FilePath,
				Span:     bcd.Span,
				Message:  fmt.Sprintf("public const `%s` was removed or made private", cname),
			})
			continue
		}
		bt := bMod.Consts[cname]
		ht := hMod.Consts[cname]
		if normalizeTypeStr(bt, nil, nil) != normalizeTypeStr(ht, nil, nil) {
			add(DiffFinding{
				Severity: DiffP0,
				Code:     CodeDiffP0SignatureBreak,
				Module:   hMod.Path,
				Symbol:   cname,
				File:     hMod.FilePath,
				Span:     hcd.Span,
				Message:  fmt.Sprintf("public const `%s` changed type (`%s` -> `%s`)", cname, bt, ht),
			})
			continue
		}
		// P1-5 (Spec §6.2): Changing a `pub const` value is a P0 breaking change!
		if changed, detail := diffPubConstValue(baseProg, bMod, bcd, bt, headProg, hMod, hcd, ht); changed {
			add(DiffFinding{
				Severity: DiffP0,
				Code:     CodeDiffP0SignatureBreak,
				Module:   hMod.Path,
				Symbol:   cname,
				File:     hMod.FilePath,
				Span:     hcd.Span,
				Message:  fmt.Sprintf("public const `%s` changed value", cname),
				Detail:   detail,
			})
		}
	}

	// B. Nominal types (`struct`, `enum`, `type`, `actor`, `effect`, `interface`).
	for _, tname := range bMod.TypeOrder {
		bTD := bMod.Types[tname]
		if bTD == nil || !bTD.Pub {
			continue
		}
		hTD := hMod.Types[tname]
		if hTD == nil || !hTD.Pub {
			add(DiffFinding{
				Severity: DiffP0,
				Code:     CodeDiffP0SignatureBreak,
				Module:   bMod.Path,
				Symbol:   tname,
				File:     hMod.FilePath,
				Span:     bTD.Span,
				Message:  fmt.Sprintf("public %s `%s` was removed or made private", bTD.Kind, tname),
			})
			continue
		}
		if bTD.Kind != hTD.Kind {
			add(DiffFinding{
				Severity: DiffP0,
				Code:     CodeDiffP0SignatureBreak,
				Module:   hMod.Path,
				Symbol:   tname,
				File:     hMod.FilePath,
				Span:     hTD.Span,
				Message:  fmt.Sprintf("public declaration `%s` changed kind (`%s` -> `%s`)", tname, bTD.Kind, hTD.Kind),
			})
			continue
		}
		if bTD.Sensitive && !hTD.Sensitive {
			add(DiffFinding{
				Severity: DiffP0,
				Code:     CodeDiffP0EffectExpand,
				Module:   hMod.Path,
				Symbol:   tname,
				File:     hMod.FilePath,
				Span:     hTD.Span,
				Message:  fmt.Sprintf("`@sensitive` attribute removed from public %s `%s`", hTD.Kind, tname),
			})
		}

		diffTypeDecl(bMod, hMod, bTD, hTD, diffCtx, add, tasks)
	}

	// Check newly added `pub` types in head for new effectful `pub` methods/ops.
	for _, tname := range hMod.TypeOrder {
		hTD := hMod.Types[tname]
		if hTD == nil || !hTD.Pub {
			continue
		}
		bTD := bMod.Types[tname]
		if bTD != nil && bTD.Pub {
			continue
		}
		for _, m := range hTD.Methods {
			if m != nil && m.Pub && m.Effects != nil && !m.Effects.IsEmpty() {
				var span cst.Span
				if m.Decl != nil {
					span = m.Decl.Span
				}
				add(DiffFinding{
					Severity: DiffP1,
					Code:     CodeDiffP1NewEffectfulPb,
					Module:   hMod.Path,
					Symbol:   tname + "." + m.Name,
					File:     hMod.FilePath,
					Span:     span,
					Message:  fmt.Sprintf("new public effectful method `%s.%s` with effects %s", tname, m.Name, m.Effects.String()),
				})
			}
		}
		for _, op := range hTD.Ops {
			if op != nil && op.Effects != nil && !op.Effects.IsEmpty() {
				var span cst.Span
				if op.Decl != nil {
					span = op.Decl.Span
				}
				add(DiffFinding{
					Severity: DiffP1,
					Code:     CodeDiffP1NewEffectfulPb,
					Module:   hMod.Path,
					Symbol:   tname + "." + op.Name,
					File:     hMod.FilePath,
					Span:     span,
					Message:  fmt.Sprintf("new public effectful operation `%s.%s` with effects %s", tname, op.Name, op.Effects.String()),
				})
			}
		}
	}

	// C. Top-level functions (`pub fn`).
	for _, fname := range bMod.FnOrder {
		bSig := bMod.Fns[fname]
		if bSig == nil || !bSig.Pub {
			continue
		}
		hSig := hMod.Fns[fname]
		if hSig == nil || !hSig.Pub {
			var span cst.Span
			if bSig.Decl != nil {
				span = bSig.Decl.Span
			}
			add(DiffFinding{
				Severity: DiffP0,
				Code:     CodeDiffP0SignatureBreak,
				Module:   bMod.Path,
				Symbol:   fname,
				File:     hMod.FilePath,
				Span:     span,
				Message:  fmt.Sprintf("public function `%s` was removed or made private", fname),
			})
			continue
		}
		diffCallable(bMod, hMod, fname, nil, nil, bSig, hSig, false, diffCtx, add, tasks)
	}

	// D. Newly added `pub fn` in head with non-empty effect row -> P1.
	for _, fname := range hMod.FnOrder {
		hSig := hMod.Fns[fname]
		if hSig == nil || !hSig.Pub {
			continue
		}
		bSig := bMod.Fns[fname]
		if bSig != nil && bSig.Pub {
			continue
		}
		if hSig.Effects != nil && !hSig.Effects.IsEmpty() {
			var span cst.Span
			if hSig.Decl != nil {
				span = hSig.Decl.Span
			}
			add(DiffFinding{
				Severity: DiffP1,
				Code:     CodeDiffP1NewEffectfulPb,
				Module:   hMod.Path,
				Symbol:   fname,
				File:     hMod.FilePath,
				Span:     span,
				Message:  fmt.Sprintf("new public effectful function `%s` with effects %s", fname, hSig.Effects.String()),
			})
		}
	}
}

func diffTypeDecl(
	bMod, hMod *sir.Module,
	bTD, hTD *sir.TypeDeclInfo,
	diffCtx *vir.DiffContext,
	add func(DiffFinding),
	tasks *[]relationalTask,
) {
	bTPMap, bRowMap := buildTypeParamMaps(bTD.TypeParams, nil, "__OTP_", "__OROW_")
	hTPMap, hRowMap := buildTypeParamMaps(hTD.TypeParams, nil, "__OTP_", "__OROW_")

	if !typeParamsCompatible(bTD.TypeParams, hTD.TypeParams, bTPMap, hTPMap, bRowMap, hRowMap) {
		add(DiffFinding{
			Severity: DiffP0,
			Code:     CodeDiffP0SignatureBreak,
			Module:   hMod.Path,
			Symbol:   hTD.Name,
			File:     hMod.FilePath,
			Span:     hTD.Span,
			Message:  fmt.Sprintf("public %s `%s` changed generic type/effect parameters", hTD.Kind, hTD.Name),
		})
		return
	}

	switch bTD.Kind {
	case sir.SymStruct:
		// Check pub fields (private fields may change; M4 bridges them in relational VCs).
		for _, bf := range bTD.Fields {
			if bf == nil {
				continue
			}
			var hf *sir.FieldInfo
			for _, cand := range hTD.Fields {
				if cand != nil && cand.Name == bf.Name {
					hf = cand
					break
				}
			}
			if bf.Pub {
				if hf == nil || !hf.Pub {
					add(DiffFinding{
						Severity: DiffP0,
						Code:     CodeDiffP0SignatureBreak,
						Module:   hMod.Path,
						Symbol:   hTD.Name + "." + bf.Name,
						File:     hMod.FilePath,
						Span:     hTD.Span,
						Message:  fmt.Sprintf("public field `%s.%s` was removed or made private", hTD.Name, bf.Name),
					})
					continue
				}
				if normalizeTypeStr(bf.Type, bTPMap, bRowMap) != normalizeTypeStr(hf.Type, hTPMap, hRowMap) {
					add(DiffFinding{
						Severity: DiffP0,
						Code:     CodeDiffP0SignatureBreak,
						Module:   hMod.Path,
						Symbol:   hTD.Name + "." + bf.Name,
						File:     hMod.FilePath,
						Span:     hf.Span,
						Message:  fmt.Sprintf("public field `%s.%s` changed type (`%s` -> `%s`)", hTD.Name, bf.Name, bf.Type, hf.Type),
					})
				}
			}
			if bf.Sensitive && hf != nil && !hf.Sensitive {
				add(DiffFinding{
					Severity: DiffP0,
					Code:     CodeDiffP0EffectExpand,
					Module:   hMod.Path,
					Symbol:   hTD.Name + "." + bf.Name,
					File:     hMod.FilePath,
					Span:     hf.Span,
					Message:  fmt.Sprintf("`@sensitive` attribute removed from field `%s.%s`", hTD.Name, bf.Name),
				})
			}
		}
		// P1-5 (Spec §6.2): Adding a new `pub` field on a `pub struct` breaks struct literals -> P0!
		for _, hf := range hTD.Fields {
			if hf == nil || !hf.Pub {
				continue
			}
			var bf *sir.FieldInfo
			for _, cand := range bTD.Fields {
				if cand != nil && cand.Name == hf.Name {
					bf = cand
					break
				}
			}
			if bf == nil || !bf.Pub {
				add(DiffFinding{
					Severity: DiffP0,
					Code:     CodeDiffP0SignatureBreak,
					Module:   hMod.Path,
					Symbol:   hTD.Name + "." + hf.Name,
					File:     hMod.FilePath,
					Span:     hf.Span,
					Message:  fmt.Sprintf("public field `%s.%s` was added (breaks struct literals)", hTD.Name, hf.Name),
				})
			}
		}

	case sir.SymEnum:
		if len(bTD.Variants) != len(hTD.Variants) {
			add(DiffFinding{
				Severity: DiffP0,
				Code:     CodeDiffP0SignatureBreak,
				Module:   hMod.Path,
				Symbol:   hTD.Name,
				File:     hMod.FilePath,
				Span:     hTD.Span,
				Message:  fmt.Sprintf("public enum `%s` changed variant set", hTD.Name),
			})
		} else {
			for _, bv := range bTD.Variants {
				if bv == nil {
					continue
				}
				var hv *sir.VariantInfo
				for _, cand := range hTD.Variants {
					if cand != nil && cand.Name == bv.Name {
						hv = cand
						break
					}
				}
				if hv == nil {
					add(DiffFinding{
						Severity: DiffP0,
						Code:     CodeDiffP0SignatureBreak,
						Module:   hMod.Path,
						Symbol:   hTD.Name + "." + bv.Name,
						File:     hMod.FilePath,
						Span:     hTD.Span,
						Message:  fmt.Sprintf("public enum variant `%s.%s` was removed", hTD.Name, bv.Name),
					})
					continue
				}
				if len(bv.Payload) != len(hv.Payload) {
					add(DiffFinding{
						Severity: DiffP0,
						Code:     CodeDiffP0SignatureBreak,
						Module:   hMod.Path,
						Symbol:   hTD.Name + "." + bv.Name,
						File:     hMod.FilePath,
						Span:     hv.Span,
						Message:  fmt.Sprintf("public enum variant `%s.%s` changed payload arity (%d -> %d)", hTD.Name, bv.Name, len(bv.Payload), len(hv.Payload)),
					})
					continue
				}
				for i := range bv.Payload {
					if normalizeTypeStr(bv.Payload[i], bTPMap, bRowMap) != normalizeTypeStr(hv.Payload[i], hTPMap, hRowMap) {
						add(DiffFinding{
							Severity: DiffP0,
							Code:     CodeDiffP0SignatureBreak,
							Module:   hMod.Path,
							Symbol:   hTD.Name + "." + bv.Name,
							File:     hMod.FilePath,
							Span:     hv.Span,
							Message:  fmt.Sprintf("public enum variant `%s.%s` payload %d changed type (`%s` -> `%s`)", hTD.Name, bv.Name, i, bv.Payload[i], hv.Payload[i]),
						})
					}
				}
			}
		}

	case sir.SymTypeWrapper:
		if normalizeTypeStr(bTD.InnerType, bTPMap, bRowMap) != normalizeTypeStr(hTD.InnerType, hTPMap, hRowMap) {
			add(DiffFinding{
				Severity: DiffP0,
				Code:     CodeDiffP0SignatureBreak,
				Module:   hMod.Path,
				Symbol:   hTD.Name,
				File:     hMod.FilePath,
				Span:     hTD.Span,
				Message:  fmt.Sprintf("public type wrapper `%s` changed inner type (`%s` -> `%s`)", hTD.Name, bTD.InnerType, hTD.InnerType),
			})
		} else {
			// Bidirectional `<=>` equivalence on `type Name(Inner) where P(value)` (P0-5)!
			b2h, h2b := diffCtx.DiffTypeWhereVCs(hMod.Path, hTD.Name)
			if b2h != nil {
				*tasks = append(*tasks, relationalTask{
					code:    CodeDiffP0ContractWeaken,
					module:  hMod.Path,
					symbol:  hTD.Name,
					file:    hMod.FilePath,
					span:    hTD.Span,
					message: fmt.Sprintf("type `%s` `where` predicate was strengthened (breaks existing `%s.from(...)` callers)", hTD.Name, hTD.Name),
					res:     b2h,
					wctx: DiffWitnessContext{
						Kind:     DiffWitnessTypeWhere,
						Module:   hMod.Path,
						DeclName: hTD.Name,
						Reverse:  false,
					},
				})
			}
			if h2b != nil {
				*tasks = append(*tasks, relationalTask{
					code:    CodeDiffP0ContractWeaken,
					module:  hMod.Path,
					symbol:  hTD.Name,
					file:    hMod.FilePath,
					span:    hTD.Span,
					message: fmt.Sprintf("type `%s` `where` predicate was weakened (breaks existing `%s` consumers)", hTD.Name, hTD.Name),
					res:     h2b,
					wctx: DiffWitnessContext{
						Kind:     DiffWitnessTypeWhere,
						Module:   hMod.Path,
						DeclName: hTD.Name,
						Reverse:  true,
					},
				})
			}
		}

	case sir.SymActor:
		ctorBroken := !checkParamListCompat(hMod.Path, hTD.Name+".ctor", hMod.FilePath, hTD.Span, bTD.CtorParams, hTD.CtorParams, bTPMap, hTPMap, bRowMap, hRowMap, add)
		if !ctorBroken {
			// Bidirectional `<=>` equivalence on actor constructor `requires` (P0-5)!
			b2h, h2b := diffCtx.DiffActorCtorRequiresVCs(hMod.Path, hTD.Name)
			if b2h != nil {
				*tasks = append(*tasks, relationalTask{
					code:    CodeDiffP0ContractWeaken,
					module:  hMod.Path,
					symbol:  hTD.Name + ".ctor",
					file:    hMod.FilePath,
					span:    hTD.Span,
					message: fmt.Sprintf("actor `%s` constructor `requires` was strengthened", hTD.Name),
					res:     b2h,
					wctx: DiffWitnessContext{
						Kind:     DiffWitnessActorCtorRequires,
						Module:   hMod.Path,
						DeclName: hTD.Name + ".ctor",
						Reverse:  false,
					},
				})
			}
			if h2b != nil {
				*tasks = append(*tasks, relationalTask{
					code:    CodeDiffP0ContractWeaken,
					module:  hMod.Path,
					symbol:  hTD.Name + ".ctor",
					file:    hMod.FilePath,
					span:    hTD.Span,
					message: fmt.Sprintf("actor `%s` constructor `requires` was weakened (breaks handle consumer guarantees)", hTD.Name),
					res:     h2b,
					wctx: DiffWitnessContext{
						Kind:     DiffWitnessActorCtorRequires,
						Module:   hMod.Path,
						DeclName: hTD.Name + ".ctor",
						Reverse:  true,
					},
				})
			}
			// Actor `invariant` weakening (`Inv_head => Inv_base`, M6)!
			if invRes := diffCtx.DiffActorInvariantVC(hMod.Path, hTD.Name); invRes != nil {
				*tasks = append(*tasks, relationalTask{
					code:    CodeDiffP0ContractWeaken,
					module:  hMod.Path,
					symbol:  hTD.Name + ".invariant",
					file:    hMod.FilePath,
					span:    hTD.Span,
					message: fmt.Sprintf("actor `%s` `invariant` was weakened", hTD.Name),
					res:     invRes,
					wctx: DiffWitnessContext{
						Kind:     DiffWitnessActorInvariant,
						Module:   hMod.Path,
						DeclName: hTD.Name + ".invariant",
					},
				})
			}
		}

	case sir.SymEffect, sir.SymInterface:
		bOps := bTD.Ops
		hOps := hTD.Ops
		if bTD.Kind == sir.SymInterface {
			bOps = bTD.Methods
			hOps = hTD.Methods
		}
		hOpByName := make(map[string]*sir.FnSig, len(hOps))
		for _, op := range hOps {
			if op != nil {
				hOpByName[op.Name] = op
			}
		}
		bOpByName := make(map[string]*sir.FnSig, len(bOps))
		for _, op := range bOps {
			if op == nil {
				continue
			}
			bOpByName[op.Name] = op
			hop := hOpByName[op.Name]
			fullName := hTD.Name + "." + op.Name
			if hop == nil {
				var span cst.Span
				if op.Decl != nil {
					span = op.Decl.Span
				}
				add(DiffFinding{
					Severity: DiffP0,
					Code:     CodeDiffP0SignatureBreak,
					Module:   hMod.Path,
					Symbol:   fullName,
					File:     hMod.FilePath,
					Span:     span,
					Message:  fmt.Sprintf("public %s operation `%s` was removed", bTD.Kind, fullName),
				})
				continue
			}
			diffCallable(bMod, hMod, fullName, bTD, hTD, op, hop, true, diffCtx, add, tasks)
		}
		for _, hop := range hOps {
			if hop == nil || bOpByName[hop.Name] != nil {
				continue
			}
			// P1-5 (Spec §6.2): Adding an operation on a `pub effect` or `pub interface` breaks existing impls -> P0!
			var span cst.Span
			if hop.Decl != nil {
				span = hop.Decl.Span
			}
			add(DiffFinding{
				Severity: DiffP0,
				Code:     CodeDiffP0SignatureBreak,
				Module:   hMod.Path,
				Symbol:   hTD.Name + "." + hop.Name,
				File:     hMod.FilePath,
				Span:     span,
				Message:  fmt.Sprintf("public %s operation `%s.%s` was added (breaks existing impls)", hTD.Kind, hTD.Name, hop.Name),
			})
		}
		return
	}

	// Methods on struct / enum / type / actor.
	hMethByName := make(map[string]*sir.FnSig, len(hTD.Methods))
	for _, m := range hTD.Methods {
		if m != nil {
			hMethByName[m.Name] = m
		}
	}
	bMethByName := make(map[string]*sir.FnSig, len(bTD.Methods))
	for _, bm := range bTD.Methods {
		if bm == nil {
			continue
		}
		bMethByName[bm.Name] = bm
		if !bm.Pub {
			continue
		}
		hm := hMethByName[bm.Name]
		fullName := hTD.Name + "." + bm.Name
		if hm == nil || !hm.Pub {
			var span cst.Span
			if bm.Decl != nil {
				span = bm.Decl.Span
			}
			add(DiffFinding{
				Severity: DiffP0,
				Code:     CodeDiffP0SignatureBreak,
				Module:   hMod.Path,
				Symbol:   fullName,
				File:     hMod.FilePath,
				Span:     span,
				Message:  fmt.Sprintf("public method `%s` was removed or made private", fullName),
			})
			continue
		}
		diffCallable(bMod, hMod, fullName, bTD, hTD, bm, hm, false, diffCtx, add, tasks)
	}
	for _, hm := range hTD.Methods {
		if hm == nil || !hm.Pub {
			continue
		}
		if bm := bMethByName[hm.Name]; bm != nil && bm.Pub {
			continue
		}
		if hm.Effects != nil && !hm.Effects.IsEmpty() {
			var span cst.Span
			if hm.Decl != nil {
				span = hm.Decl.Span
			}
			add(DiffFinding{
				Severity: DiffP1,
				Code:     CodeDiffP1NewEffectfulPb,
				Module:   hMod.Path,
				Symbol:   hTD.Name + "." + hm.Name,
				File:     hMod.FilePath,
				Span:     span,
				Message:  fmt.Sprintf("new public effectful method `%s.%s` with effects %s", hTD.Name, hm.Name, hm.Effects.String()),
			})
		}
	}
}

func diffCallable(
	bMod, hMod *sir.Module,
	fullName string,
	bOwner, hOwner *sir.TypeDeclInfo,
	bSig, hSig *sir.FnSig,
	isEffectOrIfaceOp bool,
	diffCtx *vir.DiffContext,
	add func(DiffFinding),
	tasks *[]relationalTask,
) {
	var span cst.Span
	if hSig.Decl != nil {
		span = hSig.Decl.Span
	}

	var bOwnerTPs, hOwnerTPs []*sir.TypeParamInfo
	if bOwner != nil {
		bOwnerTPs = bOwner.TypeParams
	}
	if hOwner != nil {
		hOwnerTPs = hOwner.TypeParams
	}

	bTPMap, bRowMap := buildTypeParamMaps(bOwnerTPs, bSig.TypeParams, "__TP_", "__ROW_")
	hTPMap, hRowMap := buildTypeParamMaps(hOwnerTPs, hSig.TypeParams, "__TP_", "__ROW_")

	sigBroken := false
	if !typeParamsCompatible(bSig.TypeParams, hSig.TypeParams, bTPMap, hTPMap, bRowMap, hRowMap) {
		add(DiffFinding{
			Severity: DiffP0,
			Code:     CodeDiffP0SignatureBreak,
			Module:   hMod.Path,
			Symbol:   fullName,
			File:     hMod.FilePath,
			Span:     span,
			Message:  fmt.Sprintf("`%s` changed generic type/effect parameters", fullName),
		})
		sigBroken = true
	}

	if bSig.HasSelf != hSig.HasSelf || bSig.SelfMutable != hSig.SelfMutable {
		add(DiffFinding{
			Severity: DiffP0,
			Code:     CodeDiffP0SignatureBreak,
			Module:   hMod.Path,
			Symbol:   fullName,
			File:     hMod.FilePath,
			Span:     span,
			Message:  fmt.Sprintf("`%s` changed `self` receiver signature", fullName),
		})
		sigBroken = true
	}

	if bSig.IsExclusive && !hSig.IsExclusive {
		add(DiffFinding{
			Severity: DiffP0,
			Code:     CodeDiffP0EffectExpand,
			Module:   hMod.Path,
			Symbol:   fullName,
			File:     hMod.FilePath,
			Span:     span,
			Message:  fmt.Sprintf("`@exclusive` attribute removed from actor method `%s`", fullName),
		})
	}

	bNonSelf := nonSelfParamsOf(bSig)
	hNonSelf := nonSelfParamsOf(hSig)
	if !checkParamListCompat(hMod.Path, fullName, hMod.FilePath, span, bNonSelf, hNonSelf, bTPMap, hTPMap, bRowMap, hRowMap, add) {
		sigBroken = true
	}

	if normalizeTypeStr(bSig.Return, bTPMap, bRowMap) != normalizeTypeStr(hSig.Return, hTPMap, hRowMap) {
		add(DiffFinding{
			Severity: DiffP0,
			Code:     CodeDiffP0SignatureBreak,
			Module:   hMod.Path,
			Symbol:   fullName,
			File:     hMod.FilePath,
			Span:     span,
			Message:  fmt.Sprintf("`%s` changed return type (`%s` -> `%s`)", fullName, bSig.Return, hSig.Return),
		})
		sigBroken = true
	}

	// Compare alpha-normalized effect rows (row vars normalized by declaration index!).
	compareEffectRows(hMod.Path, fullName, hMod.FilePath, span, bSig.Effects, hSig.Effects, bNonSelf, hNonSelf, bRowMap, hRowMap, add)

	// `@idempotent` removal (M6) -> P0!
	if bSig.IsIdempotent && !hSig.IsIdempotent {
		code := CodeDiffP0ContractWeaken
		if isEffectOrIfaceOp {
			code = CodeDiffP0EffectWeaken
		}
		add(DiffFinding{
			Severity: DiffP0,
			Code:     code,
			Module:   hMod.Path,
			Symbol:   fullName,
			File:     hMod.FilePath,
			Span:     span,
			Message:  fmt.Sprintf("`@idempotent` guarantee removed from `%s`", fullName),
		})
	}

	if sigBroken {
		return
	}

	// Build relational contract VCs!
	if isEffectOrIfaceOp {
		reqB2H, reqH2B, ensH2B := diffCtx.DiffEffectOpVCs(hMod.Path, hOwner.Name, hSig.Name, bSig, hSig)
		if reqB2H != nil {
			*tasks = append(*tasks, relationalTask{
				code:    CodeDiffP0EffectWeaken,
				module:  hMod.Path,
				symbol:  fullName,
				file:    hMod.FilePath,
				span:    span,
				message: fmt.Sprintf("operation `%s` precondition was strengthened (base => head failed)", fullName),
				res:     reqB2H,
				wctx: DiffWitnessContext{
					Kind:     DiffWitnessFnRequires,
					Module:   hMod.Path,
					DeclName: fullName,
					BaseSig:  bSig,
					HeadSig:  hSig,
					Reverse:  false,
				},
			})
		}
		if reqH2B != nil {
			*tasks = append(*tasks, relationalTask{
				code:    CodeDiffP0EffectWeaken,
				module:  hMod.Path,
				symbol:  fullName,
				file:    hMod.FilePath,
				span:    span,
				message: fmt.Sprintf("operation `%s` precondition was weakened (head => base failed; effect/interface requires must be equivalent)", fullName),
				res:     reqH2B,
				wctx: DiffWitnessContext{
					Kind:     DiffWitnessFnRequiresReverse,
					Module:   hMod.Path,
					DeclName: fullName,
					BaseSig:  bSig,
					HeadSig:  hSig,
					Reverse:  true,
				},
			})
		}
		if ensH2B != nil {
			*tasks = append(*tasks, relationalTask{
				code:    CodeDiffP0EffectWeaken,
				module:  hMod.Path,
				symbol:  fullName,
				file:    hMod.FilePath,
				span:    span,
				message: fmt.Sprintf("operation `%s` postcondition was weakened (head => base failed)", fullName),
				res:     ensH2B,
				wctx: DiffWitnessContext{
					Kind:     DiffWitnessFnEnsures,
					Module:   hMod.Path,
					DeclName: fullName,
					BaseSig:  bSig,
					HeadSig:  hSig,
				},
			})
		}
		return
	}

	reqRes := diffCtx.DiffFnRequiresVC(bMod.Path, fullName, bSig, hMod.Path, fullName, hSig)
	if reqRes != nil {
		*tasks = append(*tasks, relationalTask{
			code:    CodeDiffP0ContractWeaken,
			module:  hMod.Path,
			symbol:  fullName,
			file:    hMod.FilePath,
			span:    span,
			message: fmt.Sprintf("`%s` precondition was strengthened (base => head failed)", fullName),
			res:     reqRes,
			wctx: DiffWitnessContext{
				Kind:     DiffWitnessFnRequires,
				Module:   hMod.Path,
				DeclName: fullName,
				BaseSig:  bSig,
				HeadSig:  hSig,
				Reverse:  false,
			},
		})
	}
	ensRes := diffCtx.DiffFnEnsuresVC(bMod.Path, fullName, bSig, hMod.Path, fullName, hSig)
	if ensRes != nil {
		*tasks = append(*tasks, relationalTask{
			code:    CodeDiffP0ContractWeaken,
			module:  hMod.Path,
			symbol:  fullName,
			file:    hMod.FilePath,
			span:    span,
			message: fmt.Sprintf("`%s` postcondition was weakened (head => base failed)", fullName),
			res:     ensRes,
			wctx: DiffWitnessContext{
				Kind:     DiffWitnessFnEnsures,
				Module:   hMod.Path,
				DeclName: fullName,
				BaseSig:  bSig,
				HeadSig:  hSig,
			},
		})
	}
}

func diffProductionImplEffects(baseProg, headProg *sir.Program, onlyModSet map[string]bool, add func(DiffFinding)) {
	indexImpls := func(prog *sir.Program) ([]sealedImplItem, map[string]*sir.ImplRecord) {
		var list []sealedImplItem
		m := make(map[string]*sir.ImplRecord)
		for _, mod := range userProductionModules(prog) {
			if !moduleInFilter(mod.Path, onlyModSet) {
				continue
			}
			for _, ir := range mod.Impls {
				if ir == nil || ir.IsTestFile || ir.Target == nil || ir.ForType == nil {
					continue
				}
				key := fmt.Sprintf("%s|impl %s for %s", ir.Module, formatNamedType(ir.Target), formatNamedType(ir.ForType))
				if _, dup := m[key]; !dup {
					m[key] = ir
					list = append(list, sealedImplItem{key: key, rec: ir, file: mod.FilePath})
				}
			}
		}
		slices.SortFunc(list, func(a, b sealedImplItem) int {
			return cmp.Compare(a.key, b.key)
		})
		return list, m
	}

	baseList, _ := indexImpls(baseProg)
	_, headMap := indexImpls(headProg)

	for _, item := range baseList {
		hRec := headMap[item.key]
		if hRec == nil {
			continue
		}
		bRec := item.rec
		sym := fmt.Sprintf("impl(%s for %s)", bRec.Target.Name, bRec.ForType.Name)
		compareEffectRows(hRec.Module, sym, item.file, hRec.Span, bRec.BackgroundEffects, hRec.BackgroundEffects, nil, nil, nil, nil, add)

		hMethByName := make(map[string]*sir.FnSig, len(hRec.Methods))
		for _, hm := range hRec.Methods {
			if hm != nil {
				hMethByName[hm.Name] = hm
			}
		}
		for _, bm := range bRec.Methods {
			if bm == nil {
				continue
			}
			hm := hMethByName[bm.Name]
			if hm == nil {
				continue
			}
			var span cst.Span
			if hm.Decl != nil {
				span = hm.Decl.Span
			}
			_, bRowMap := buildTypeParamMaps(nil, bm.TypeParams, "__TP_", "__ROW_")
			_, hRowMap := buildTypeParamMaps(nil, hm.TypeParams, "__TP_", "__ROW_")
			compareEffectRows(hRec.Module, sym+"."+bm.Name, item.file, span, bm.Effects, hm.Effects, nonSelfParamsOf(bm), nonSelfParamsOf(hm), bRowMap, hRowMap, add)
		}
	}
}

// -----------------------------------------------------------------------------
// 6. Relational SMT Dispatch + 2-Stage Witness Confirmation
// -----------------------------------------------------------------------------

func runRelationalTasks(
	ctx context.Context,
	cfg SolverConfig,
	baseProg, headProg *sir.Program,
	diffCtx *vir.DiffContext,
	tasks []relationalTask,
	add func(DiffFinding),
	outDiags *[]cst.Diagnostic,
) error {
	// Check if any task actually has an SMT VC to dispatch.
	needSolver := false
	for _, t := range tasks {
		if t.res != nil && !t.res.Unbridgeable && t.res.VC != nil {
			needSolver = true
			break
		}
	}

	var sess *Session
	var openErr error
	if needSolver {
		preamble := diffCtx.Preamble()
		sess, openErr = OpenSession(ctx, cfg, preamble)
		if sess != nil {
			defer func() { _ = sess.Close() }()
		}
	}

	// Lazily initialize base and head interpreter runtimes ONLY if an SMT counterexample is found.
	var baseRT, headRT *interp.Runtime
	rtInit := false
	getRuntimes := func() (*interp.Runtime, *interp.Runtime) {
		if !rtInit {
			rtInit = true
			if r, err := interp.New(baseProg, interp.Options{StepLimit: 100_000, Context: ctx}); err == nil {
				baseRT = r
			}
			if r, err := interp.New(headProg, interp.Options{StepLimit: 100_000, Context: ctx}); err == nil {
				headRT = r
			}
		}
		return baseRT, headRT
	}

	for _, t := range tasks {
		if t.res == nil {
			continue
		}
		if len(t.res.Diagnostics) > 0 {
			hasErr := false
			for _, d := range t.res.Diagnostics {
				if d.Severity == cst.SeverityError {
					hasErr = true
				}
			}
			if hasErr {
				add(DiffFinding{
					Severity:      DiffP0,
					Code:          CodeDiffP0VerifyIncomplete,
					Module:        t.module,
					Symbol:        t.symbol,
					File:          t.file,
					Span:          t.span,
					Message:       fmt.Sprintf("contract diff for `%s` could not be verified due to VIR diagnostic(s)", t.symbol),
					Detail:        t.res.Diagnostics[0].Message,
					WitnessStatus: WitnessNotApplicable,
				})
				continue
			}
		}

		if t.res.Unbridgeable {
			add(DiffFinding{
				Severity:      DiffP0,
				Code:          CodeDiffP0VerifyIncomplete,
				Module:        t.module,
				Symbol:        t.symbol,
				File:          t.file,
				Span:          t.span,
				Message:       fmt.Sprintf("contract diff for `%s` is unbridgeable across type-shape change", t.symbol),
				Detail:        t.res.Reason,
				WitnessStatus: WitnessNotApplicable,
			})
			continue
		}

		vc := t.res.VC
		if vc == nil {
			continue
		}

		if openErr != nil {
			add(DiffFinding{
				Severity:      DiffP0,
				Code:          CodeDiffP0VerifyIncomplete,
				Module:        t.module,
				Symbol:        t.symbol,
				File:          t.file,
				Span:          t.span,
				Message:       fmt.Sprintf("relational verification incomplete for `%s` (%s)", t.symbol, ErrorStatus(openErr)),
				Detail:        openErr.Error(),
				WitnessStatus: WitnessNotApplicable,
			})
			continue
		}

		syms := collectUniqueSMTSyms(vc.WitnessSyms)
		q := sess.CheckQuery(ctx, vc.Script, syms)
		if q.Status == StatusSolverError || q.Status == StatusToolUnavailable || q.Status == StatusTimeout || q.Status == StatusUnknown {
			add(DiffFinding{
				Severity:      DiffP0,
				Code:          CodeDiffP0VerifyIncomplete,
				Module:        t.module,
				Symbol:        t.symbol,
				File:          t.file,
				Span:          t.span,
				Message:       fmt.Sprintf("relational verification incomplete for `%s` (%s)", t.symbol, q.Status),
				Detail:        q.ErrorDetail,
				WitnessStatus: WitnessNotApplicable,
			})
			continue
		}

		if q.RawResult == "unsat" {
			continue
		}

		// SAT -> Counterexample found! Decode witness and run 2-stage interpreter confirmation.
		// IMPORTANT (P0-5): unconfirmed witnesses ALWAYS remain P0 and are NEVER suppressed!
		bindings := decodeWitnessBindings(vc.WitnessSyms, q.Values, headProg)
		wctx := t.wctx
		wctx.VC = vc
		wctx.Bindings = bindings

		bRT, hRT := getRuntimes()
		wStatus, baseOut, headOut, wDetail := ConfirmDiffWitness(ctx, baseProg, headProg, bRT, hRT, wctx)
		if wStatus == "" {
			wStatus = WitnessUnconfirmed
		}
		detail := combineDetail(wDetail, q.ErrorDetail)

		add(DiffFinding{
			Severity:      DiffP0,
			Code:          t.code,
			Module:        t.module,
			Symbol:        t.symbol,
			File:          t.file,
			Span:          t.span,
			Message:       t.message,
			Detail:        detail,
			WitnessStatus: wStatus,
			Witness:       bindings,
			BaseOutcome:   baseOut,
			HeadOutcome:   headOut,
		})
	}

	_ = outDiags
	return openErr
}

// -----------------------------------------------------------------------------
// Alpha-Normalization & Parameter / Effect Comparison Helpers
// -----------------------------------------------------------------------------

func buildTypeParamMaps(
	ownerTPs, localTPs []*sir.TypeParamInfo,
	tpPrefix, rowPrefix string,
) (tpMap map[string]string, rowMap map[string]string) {
	tpMap = make(map[string]string)
	rowMap = make(map[string]string)
	tpIdx := 0
	rowIdx := 0
	for _, tp := range ownerTPs {
		if tp == nil {
			continue
		}
		if tp.IsEffectRow {
			rowMap[tp.Name] = "__OROW_" + strconv.Itoa(rowIdx)
			rowIdx++
		} else {
			tpMap[tp.Name] = "__OTP_" + strconv.Itoa(tpIdx)
			tpIdx++
		}
	}
	tpIdx = 0
	rowIdx = 0
	for _, tp := range localTPs {
		if tp == nil {
			continue
		}
		if tp.IsEffectRow {
			rowMap[tp.Name] = rowPrefix + strconv.Itoa(rowIdx)
			rowIdx++
		} else {
			tpMap[tp.Name] = tpPrefix + strconv.Itoa(tpIdx)
			tpIdx++
		}
	}
	return tpMap, rowMap
}

func typeParamsCompatible(
	bTPs, hTPs []*sir.TypeParamInfo,
	bTPMap, hTPMap, bRowMap, hRowMap map[string]string,
) bool {
	var bTypes, hTypes []*sir.TypeParamInfo
	bRows, hRows := 0, 0
	for _, tp := range bTPs {
		if tp == nil {
			continue
		}
		if tp.IsEffectRow {
			bRows++
		} else {
			bTypes = append(bTypes, tp)
		}
	}
	for _, tp := range hTPs {
		if tp == nil {
			continue
		}
		if tp.IsEffectRow {
			hRows++
		} else {
			hTypes = append(hTypes, tp)
		}
	}
	if len(bTypes) != len(hTypes) || bRows != hRows {
		return false
	}
	for i := range bTypes {
		if len(bTypes[i].Bounds) != len(hTypes[i].Bounds) {
			return false
		}
		bBounds := make([]string, len(bTypes[i].Bounds))
		hBounds := make([]string, len(hTypes[i].Bounds))
		for j := range bTypes[i].Bounds {
			bBounds[j] = normalizeTypeStr(bTypes[i].Bounds[j], bTPMap, bRowMap)
			hBounds[j] = normalizeTypeStr(hTypes[i].Bounds[j], hTPMap, hRowMap)
		}
		slices.Sort(bBounds)
		slices.Sort(hBounds)
		if !slices.Equal(bBounds, hBounds) {
			return false
		}
	}
	return true
}

func checkParamListCompat(
	modPath, symbol, file string,
	span cst.Span,
	bParams, hParams []*sir.ParamInfo,
	bTPMap, hTPMap, bRowMap, hRowMap map[string]string,
	add func(DiffFinding),
) bool {
	if len(bParams) != len(hParams) {
		add(DiffFinding{
			Severity: DiffP0,
			Code:     CodeDiffP0SignatureBreak,
			Module:   modPath,
			Symbol:   symbol,
			File:     file,
			Span:     span,
			Message:  fmt.Sprintf("`%s` changed parameter count (%d -> %d)", symbol, len(bParams), len(hParams)),
		})
		return false
	}
	ok := true
	for i := range bParams {
		bp, hp := bParams[i], hParams[i]
		if bp.Mutable != hp.Mutable {
			add(DiffFinding{
				Severity: DiffP0,
				Code:     CodeDiffP0SignatureBreak,
				Module:   modPath,
				Symbol:   symbol,
				File:     file,
				Span:     span,
				Message:  fmt.Sprintf("`%s` parameter %d (`%s`) changed mutability", symbol, i, hp.Name),
			})
			ok = false
		}
		if normalizeTypeStr(bp.Type, bTPMap, bRowMap) != normalizeTypeStr(hp.Type, hTPMap, hRowMap) {
			add(DiffFinding{
				Severity: DiffP0,
				Code:     CodeDiffP0SignatureBreak,
				Module:   modPath,
				Symbol:   symbol,
				File:     file,
				Span:     span,
				Message:  fmt.Sprintf("`%s` parameter %d (`%s`) changed type (`%s` -> `%s`)", symbol, i, hp.Name, bp.Type, hp.Type),
			})
			ok = false
		}
		// Mandatory labeled calls when len(nonSelfParams) >= 2: label rename is P0!
		// When len == 1, positional call syntax allows parameter rename!
		if len(bParams) >= 2 && bp.Name != hp.Name {
			add(DiffFinding{
				Severity: DiffP0,
				Code:     CodeDiffP0SignatureBreak,
				Module:   modPath,
				Symbol:   symbol,
				File:     file,
				Span:     span,
				Message:  fmt.Sprintf("`%s` renamed labeled parameter %d (`%s` -> `%s`)", symbol, i, bp.Name, hp.Name),
			})
			ok = false
		}
	}
	return ok
}

func normalizeTypeStr(t sir.Type, tpMap, rowMap map[string]string) string {
	if t == nil {
		return "Unit"
	}
	t = sir.Prune(t)
	if t == nil {
		return "Unit"
	}
	switch v := t.(type) {
	case *sir.PrimType:
		return v.Kind.String()
	case *sir.TypeParamType:
		if norm, ok := tpMap[v.Name]; ok {
			return norm
		}
		return "TP:" + v.Name
	case *sir.NamedType:
		var b strings.Builder
		if v.Module != "" {
			b.WriteString(v.Module)
			b.WriteByte('.')
		}
		b.WriteString(v.Name)
		if len(v.Args) > 0 {
			b.WriteByte('<')
			for i, a := range v.Args {
				if i > 0 {
					b.WriteString(", ")
				}
				b.WriteString(normalizeTypeStr(a, tpMap, rowMap))
			}
			b.WriteByte('>')
		}
		return b.String()
	case *sir.FnType:
		var b strings.Builder
		b.WriteString("fn(")
		for i, p := range v.Params {
			if i > 0 {
				b.WriteString(", ")
			}
			if p.Mutable {
				b.WriteString("mut ")
			}
			b.WriteString(normalizeTypeStr(p.Type, tpMap, rowMap))
		}
		b.WriteString(")->")
		b.WriteString(normalizeTypeStr(v.Return, tpMap, rowMap))
		atoms := normalizeEffectRow(v.Effects, nil, rowMap)
		if len(atoms) > 0 {
			b.WriteString(" effects {")
			b.WriteString(strings.Join(atoms, ", "))
			b.WriteByte('}')
		}
		return b.String()
	case *sir.DerivedHandleType:
		return "derived<" + normalizeTypeStr(v.Effect, tpMap, rowMap) + ">"
	default:
		return t.String()
	}
}

func normalizeEffectRow(row *sir.EffectRow, params []*sir.ParamInfo, rowMap map[string]string) []string {
	if row == nil || len(row.Atoms) == 0 {
		return nil
	}
	paramIndexByName := make(map[string]int, len(params))
	for i, p := range params {
		if p != nil {
			paramIndexByName[p.Name] = i
		}
	}
	out := make([]string, 0, len(row.Atoms))
	for _, a := range row.Atoms {
		switch a.Kind {
		case sir.AtomNamed:
			out = append(out, qualifyName(a.Module, a.Name))
		case sir.AtomStateful:
			out = append(out, "stateful")
		case sir.AtomSuspends:
			out = append(out, "suspends")
		case sir.AtomUses:
			if idx, ok := paramIndexByName[a.Name]; ok {
				out = append(out, "uses#"+strconv.Itoa(idx))
			} else {
				out = append(out, "uses("+a.Name+")")
			}
		case sir.AtomRowVar:
			if norm, ok := rowMap[a.Name]; ok {
				out = append(out, norm)
			} else {
				out = append(out, a.Name)
			}
		}
	}
	slices.Sort(out)
	return slices.Compact(out)
}

func compareEffectRows(
	modPath, symbol, file string,
	span cst.Span,
	baseRow, headRow *sir.EffectRow,
	baseParams, headParams []*sir.ParamInfo,
	baseRowMap, headRowMap map[string]string,
	add func(DiffFinding),
) {
	bAtoms := normalizeEffectRow(baseRow, baseParams, baseRowMap)
	hAtoms := normalizeEffectRow(headRow, headParams, headRowMap)

	bSet := make(map[string]bool, len(bAtoms))
	for _, a := range bAtoms {
		bSet[a] = true
	}
	hSet := make(map[string]bool, len(hAtoms))
	for _, a := range hAtoms {
		hSet[a] = true
	}

	var added, removed []string
	for _, a := range hAtoms {
		if !bSet[a] {
			added = append(added, a)
		}
	}
	for _, a := range bAtoms {
		if !hSet[a] {
			removed = append(removed, a)
		}
	}

	if len(added) > 0 {
		add(DiffFinding{
			Severity: DiffP0,
			Code:     CodeDiffP0EffectExpand,
			Module:   modPath,
			Symbol:   symbol,
			File:     file,
			Span:     span,
			Message:  fmt.Sprintf("`%s` expanded effect row (added: %s)", symbol, strings.Join(added, ", ")),
			Detail:   fmt.Sprintf("base=%s -> head=%s", formatRowOrEmpty(baseRow), formatRowOrEmpty(headRow)),
		})
	} else if len(removed) > 0 {
		add(DiffFinding{
			Severity: DiffP1,
			Code:     CodeDiffP1EffectShrink,
			Module:   modPath,
			Symbol:   symbol,
			File:     file,
			Span:     span,
			Message:  fmt.Sprintf("`%s` narrowed effect row (removed: %s)", symbol, strings.Join(removed, ", ")),
			Detail:   fmt.Sprintf("base=%s -> head=%s", formatRowOrEmpty(baseRow), formatRowOrEmpty(headRow)),
		})
	}
}

func formatRowOrEmpty(r *sir.EffectRow) string {
	if r == nil {
		return "{}"
	}
	return r.String()
}

// -----------------------------------------------------------------------------
// Module / AST Traversal & Sorting Helpers
// -----------------------------------------------------------------------------

func userProductionModules(prog *sir.Program) []*sir.Module {
	if prog == nil {
		return nil
	}
	var out []*sir.Module
	for _, m := range prog.Modules {
		if m == nil || m.Package == "std" || strings.HasPrefix(m.Path, "std.") || m.IsExternal || m.IsTestFile {
			continue
		}
		out = append(out, m)
	}
	slices.SortFunc(out, func(a, b *sir.Module) int {
		return cmp.Compare(a.Path, b.Path)
	})
	return out
}

func allNonStdProdModules(prog *sir.Program) []*sir.Module {
	if prog == nil {
		return nil
	}
	var out []*sir.Module
	for _, m := range prog.Modules {
		if m == nil || m.Package == "std" || strings.HasPrefix(m.Path, "std.") || m.IsTestFile {
			continue
		}
		out = append(out, m)
	}
	slices.SortFunc(out, func(a, b *sir.Module) int {
		return cmp.Compare(a.Path, b.Path)
	})
	return out
}

func findConstAST(mod *sir.Module, name string) *cst.ConstDecl {
	if mod == nil || mod.File == nil {
		return nil
	}
	for _, d := range mod.File.Decls {
		if cd, ok := d.(*cst.ConstDecl); ok && cd != nil && cd.Name == name {
			return cd
		}
	}
	return nil
}

func qualifyName(mod, name string) string {
	if mod == "" {
		return name
	}
	return mod + "." + name
}

func formatNamedType(nt *sir.NamedType) string {
	if nt == nil {
		return ""
	}
	return nt.String()
}

func sortDiffFindings(findings []DiffFinding) {
	severityRank := func(s DiffSeverity) int {
		if s == DiffP0 {
			return 0
		}
		return 1
	}
	slices.SortFunc(findings, func(a, b DiffFinding) int {
		if c := cmp.Compare(severityRank(a.Severity), severityRank(b.Severity)); c != 0 {
			return c
		}
		if c := cmp.Compare(a.Code, b.Code); c != 0 {
			return c
		}
		if c := cmp.Compare(a.Module, b.Module); c != 0 {
			return c
		}
		if c := cmp.Compare(a.Symbol, b.Symbol); c != 0 {
			return c
		}
		return cmp.Compare(a.Message, b.Message)
	})
}

// walkFileWithBindings visits every *cst.WithBinding inside a CST File, passing
// the enclosing function/method name.
func walkFileWithBindings(file *cst.File, fn func(caller string, wb *cst.WithBinding)) {
	if file == nil {
		return
	}
	for _, d := range file.Decls {
		switch decl := d.(type) {
		case *cst.FnDecl:
			if hasAttr(decl.Attrs, "test") {
				continue
			}
			caller := decl.Name
			if decl.ReceiverType != "" {
				caller = decl.ReceiverType + "." + decl.Name
			}
			walkDeclExprs(decl, func(e cst.Expr) {
				if we, ok := e.(*cst.WithExpr); ok && we != nil {
					for _, b := range we.Bindings {
						if b != nil {
							fn(caller, b)
						}
					}
				}
			})
		case *cst.ActorDecl:
			for _, m := range decl.Methods {
				if m == nil {
					continue
				}
				walkDeclExprs(m, func(e cst.Expr) {
					if we, ok := e.(*cst.WithExpr); ok && we != nil {
						for _, b := range we.Bindings {
							if b != nil {
								fn(decl.Name+"."+m.Name, b)
							}
						}
					}
				})
			}
		case *cst.ImplDecl:
			for _, m := range decl.Methods {
				if m == nil {
					continue
				}
				walkDeclExprs(m, func(e cst.Expr) {
					if we, ok := e.(*cst.WithExpr); ok && we != nil {
						for _, b := range we.Bindings {
							if b != nil {
								fn("impl."+m.Name, b)
							}
						}
					}
				})
			}
		}
	}
}

// walkDeclExprs recursively visits every cst.Expr inside decl.
func walkDeclExprs(decl cst.Decl, visit func(cst.Expr)) {
	if decl == nil {
		return
	}
	switch d := decl.(type) {
	case *cst.FnDecl:
		for _, c := range d.Contracts {
			if c != nil && c.Expr != nil {
				walkExpr(c.Expr, visit)
			}
		}
		if d.Body != nil {
			walkExpr(d.Body, visit)
		}
	case *cst.ConstDecl:
		if d.Value != nil {
			walkExpr(d.Value, visit)
		}
	case *cst.TypeDecl:
		if d.Where != nil {
			walkExpr(d.Where, visit)
		}
	case *cst.ActorDecl:
		for _, rc := range d.Requires {
			if rc != nil && rc.Expr != nil {
				walkExpr(rc.Expr, visit)
			}
		}
		for _, st := range d.States {
			if st != nil && st.Init != nil {
				walkExpr(st.Init, visit)
			}
		}
		for _, inv := range d.Invariants {
			if inv != nil && inv.Expr != nil {
				walkExpr(inv.Expr, visit)
			}
		}
		for _, m := range d.Methods {
			walkDeclExprs(m, visit)
		}
	case *cst.ImplDecl:
		for _, m := range d.Methods {
			walkDeclExprs(m, visit)
		}
	case *cst.EffectDecl:
		for _, op := range d.Ops {
			walkDeclExprs(op, visit)
		}
	case *cst.InterfaceDecl:
		for _, m := range d.Methods {
			walkDeclExprs(m, visit)
		}
	}
}

func walkExpr(e cst.Expr, visit func(cst.Expr)) {
	if e == nil {
		return
	}
	visit(e)
	switch n := e.(type) {
	case *cst.BlockExpr:
		for _, st := range n.Stmts {
			walkStmt(st, visit)
		}
	case *cst.ParenExpr:
		walkExpr(n.Inner, visit)
	case *cst.UnaryExpr:
		walkExpr(n.Operand, visit)
	case *cst.BinaryExpr:
		walkExpr(n.Left, visit)
		walkExpr(n.Right, visit)
	case *cst.RangeExpr:
		walkExpr(n.Start, visit)
		walkExpr(n.End, visit)
	case *cst.CallExpr:
		walkExpr(n.Callee, visit)
		for _, arg := range n.Args {
			if arg != nil {
				walkExpr(arg.Value, visit)
			}
		}
	case *cst.FieldExpr:
		walkExpr(n.X, visit)
	case *cst.IndexExpr:
		walkExpr(n.X, visit)
		walkExpr(n.Index, visit)
	case *cst.TryExpr:
		walkExpr(n.X, visit)
	case *cst.AwaitExpr:
		walkExpr(n.X, visit)
	case *cst.IfExpr:
		walkExpr(n.Cond, visit)
		if n.Then != nil {
			walkExpr(n.Then, visit)
		}
		walkExpr(n.Else, visit)
	case *cst.MatchExpr:
		walkExpr(n.Scrutinee, visit)
		for _, arm := range n.Arms {
			if arm != nil {
				walkExpr(arm.Body, visit)
			}
		}
	case *cst.ClosureExpr:
		walkExpr(n.Body, visit)
	case *cst.ReturnExpr:
		walkExpr(n.Value, visit)
	case *cst.StructLit:
		for _, f := range n.Fields {
			if f != nil {
				walkExpr(f.Value, visit)
			}
		}
	case *cst.ListLit:
		for _, el := range n.Elements {
			walkExpr(el, visit)
		}
	case *cst.WithExpr:
		for _, b := range n.Bindings {
			if b != nil {
				walkExpr(b.Handler, visit)
			}
		}
		if n.Body != nil {
			walkExpr(n.Body, visit)
		}
	case *cst.TaskScopeExpr:
		if n.Body != nil {
			walkExpr(n.Body, visit)
		}
	case *cst.SpawnExpr:
		if n.Body != nil {
			walkExpr(n.Body, visit)
		}
	case *cst.QuantifierExpr:
		walkExpr(n.Domain, visit)
		walkExpr(n.Body, visit)
	}
}

func formatConstExprCanonical(val cst.Expr) string {
	if val == nil {
		return ""
	}
	return strings.TrimSpace(cst.Format(&cst.File{
		Decls: []cst.Decl{
			&cst.ConstDecl{Name: "__c", Value: val},
		},
	}))
}

// diffPubConstValue compares two `pub const` values using transitive constant
// folding first (catching changes via referenced private consts while allowing
// semantically equivalent rewrites like `1000` vs `1_000`), and falls back to
// canonical formatted AST comparison for non-primitive constant expressions.
func diffPubConstValue(
	baseProg *sir.Program, bMod *sir.Module, bcd *cst.ConstDecl, bt sir.Type,
	headProg *sir.Program, hMod *sir.Module, hcd *cst.ConstDecl, ht sir.Type,
) (bool, string) {
	bVal, bOk := foldConstExprForDiff(baseProg, bMod, bcd.Value, bt, 0)
	hVal, hOk := foldConstExprForDiff(headProg, hMod, hcd.Value, ht, 0)
	if bOk && hOk {
		if EncodeCanonicalValue(bVal) != EncodeCanonicalValue(hVal) {
			return true, fmt.Sprintf("%s -> %s", bVal.String(), hVal.String())
		}
		return false, ""
	}

	bFmt := formatConstExprCanonical(bcd.Value)
	hFmt := formatConstExprCanonical(hcd.Value)
	if bFmt != hFmt {
		return true, fmt.Sprintf("%s -> %s", bFmt, hFmt)
	}
	return false, ""
}

func foldConstExprForDiff(prog *sir.Program, mod *sir.Module, expr cst.Expr, typ sir.Type, depth int) (interp.Value, bool) {
	if expr == nil || depth > 32 {
		return nil, false
	}
	if typ == nil && prog != nil {
		typ = prog.ExprTypes[expr]
	}
	typ = sir.Prune(typ)

	switch n := expr.(type) {
	case *cst.ParenExpr:
		return foldConstExprForDiff(prog, mod, n.Inner, typ, depth+1)
	case *cst.BoolLit:
		return interp.BoolVal(n.Value), true
	case *cst.UnitLit:
		return interp.UnitValue, true
	case *cst.StringLit:
		s, ok := parseSimpleStringLit(n)
		if !ok {
			return nil, false
		}
		return interp.StringVal(s), true
	case *cst.IntLit:
		bi, ok := cst.ParseIntLitValue(n.Raw, false)
		if !ok || !bi.IsInt64() {
			return nil, false
		}
		v := bi.Int64()
		if pt, ok := typ.(*sir.PrimType); ok && pt.Kind == sir.PrimInt64 {
			return interp.Int64Val(v), true
		}
		if v < math.MinInt32 || v > math.MaxInt32 {
			return interp.Int64Val(v), true
		}
		return interp.Int32Val(int32(v)), true
	case *cst.FloatLit:
		raw := strings.ReplaceAll(n.Raw, "_", "")
		f, err := strconv.ParseFloat(raw, 64)
		if err != nil {
			return nil, false
		}
		return interp.Float64Val(f), true
	case *cst.UnaryExpr:
		if n.Op == cst.TokMinus {
			if il, isLit := n.Operand.(*cst.IntLit); isLit && il != nil {
				bi, ok := cst.ParseIntLitValue(il.Raw, true)
				if !ok || !bi.IsInt64() {
					return nil, false
				}
				v := bi.Int64()
				if pt, ok := typ.(*sir.PrimType); ok && pt.Kind == sir.PrimInt64 {
					return interp.Int64Val(v), true
				}
				if v < math.MinInt32 || v > math.MaxInt32 {
					return interp.Int64Val(v), true
				}
				return interp.Int32Val(int32(v)), true
			}
		}
		inner, ok := foldConstExprForDiff(prog, mod, n.Operand, typ, depth+1)
		if !ok {
			return nil, false
		}
		switch n.Op {
		case cst.TokBang:
			if bv, ok := inner.(interp.BoolVal); ok {
				return interp.BoolVal(!bool(bv)), true
			}
		case cst.TokMinus:
			switch iv := inner.(type) {
			case interp.Int32Val:
				if int32(iv) == math.MinInt32 {
					return nil, false
				}
				return interp.Int32Val(-int32(iv)), true
			case interp.Int64Val:
				if int64(iv) == math.MinInt64 {
					return nil, false
				}
				return interp.Int64Val(-int64(iv)), true
			case interp.Float64Val:
				return interp.Float64Val(-float64(iv)), true
			}
		}
		return nil, false
	case *cst.BinaryExpr:
		lv, ok1 := foldConstExprForDiff(prog, mod, n.Left, nil, depth+1)
		rv, ok2 := foldConstExprForDiff(prog, mod, n.Right, nil, depth+1)
		if !ok1 || !ok2 {
			return nil, false
		}
		switch a := lv.(type) {
		case interp.Int32Val:
			b, ok := rv.(interp.Int32Val)
			if !ok {
				return nil, false
			}
			ai, bi := int64(a), int64(b)
			var res int64
			switch n.Op {
			case cst.TokPlus:
				res = ai + bi
			case cst.TokMinus:
				res = ai - bi
			case cst.TokStar:
				res = ai * bi
			case cst.TokSlash:
				if bi == 0 {
					return nil, false
				}
				res = ai / bi
			case cst.TokPercent:
				if bi == 0 {
					return nil, false
				}
				res = ai % bi
			case cst.TokEq:
				return interp.BoolVal(ai == bi), true
			case cst.TokNeq:
				return interp.BoolVal(ai != bi), true
			case cst.TokLt:
				return interp.BoolVal(ai < bi), true
			case cst.TokLe:
				return interp.BoolVal(ai <= bi), true
			case cst.TokGt:
				return interp.BoolVal(ai > bi), true
			case cst.TokGe:
				return interp.BoolVal(ai >= bi), true
			default:
				return nil, false
			}
			if res < math.MinInt32 || res > math.MaxInt32 {
				return nil, false
			}
			return interp.Int32Val(int32(res)), true
		case interp.Int64Val:
			b, ok := rv.(interp.Int64Val)
			if !ok {
				return nil, false
			}
			ai, bi := int64(a), int64(b)
			switch n.Op {
			case cst.TokPlus:
				return interp.Int64Val(ai + bi), true
			case cst.TokMinus:
				return interp.Int64Val(ai - bi), true
			case cst.TokStar:
				return interp.Int64Val(ai * bi), true
			case cst.TokSlash:
				if bi == 0 || (ai == math.MinInt64 && bi == -1) {
					return nil, false
				}
				return interp.Int64Val(ai / bi), true
			case cst.TokPercent:
				if bi == 0 || (ai == math.MinInt64 && bi == -1) {
					return nil, false
				}
				return interp.Int64Val(ai % bi), true
			case cst.TokEq:
				return interp.BoolVal(ai == bi), true
			case cst.TokNeq:
				return interp.BoolVal(ai != bi), true
			case cst.TokLt:
				return interp.BoolVal(ai < bi), true
			case cst.TokLe:
				return interp.BoolVal(ai <= bi), true
			case cst.TokGt:
				return interp.BoolVal(ai > bi), true
			case cst.TokGe:
				return interp.BoolVal(ai >= bi), true
			default:
				return nil, false
			}
		case interp.BoolVal:
			b, ok := rv.(interp.BoolVal)
			if !ok {
				return nil, false
			}
			switch n.Op {
			case cst.TokAnd:
				return interp.BoolVal(bool(a) && bool(b)), true
			case cst.TokOr:
				return interp.BoolVal(bool(a) || bool(b)), true
			case cst.TokEq:
				return interp.BoolVal(a == b), true
			case cst.TokNeq:
				return interp.BoolVal(a != b), true
			}
		case interp.StringVal:
			b, ok := rv.(interp.StringVal)
			if !ok {
				return nil, false
			}
			switch n.Op {
			case cst.TokPlus:
				return interp.StringVal(string(a) + string(b)), true
			case cst.TokEq:
				return interp.BoolVal(a == b), true
			case cst.TokNeq:
				return interp.BoolVal(a != b), true
			}
		}
		return nil, false
	case *cst.IdentExpr, *cst.FieldExpr:
		if prog == nil {
			return nil, false
		}
		ref := prog.ResolvedRefs[n]
		if ref == nil || ref.Kind != sir.RefConst {
			return nil, false
		}
		targetMod := prog.CanonicalModule(ref.Module)
		if targetMod == nil {
			return nil, false
		}
		if cd := findConstAST(targetMod, ref.Name); cd != nil {
			return foldConstExprForDiff(prog, targetMod, cd.Value, targetMod.Consts[ref.Name], depth+1)
		}
		return nil, false
	default:
		return nil, false
	}
}

func walkStmt(st cst.Stmt, visit func(cst.Expr)) {
	if st == nil {
		return
	}
	switch s := st.(type) {
	case *cst.LetStmt:
		walkExpr(s.Value, visit)
	case *cst.AssignStmt:
		walkExpr(s.Target, visit)
		walkExpr(s.Value, visit)
	case *cst.ReturnStmt:
		walkExpr(s.Value, visit)
	case *cst.AssertStmt:
		walkExpr(s.Expr, visit)
	case *cst.WhileStmt:
		walkExpr(s.Cond, visit)
		for _, c := range s.Contracts {
			if c != nil && c.Expr != nil {
				walkExpr(c.Expr, visit)
			}
		}
		if s.Body != nil {
			walkExpr(s.Body, visit)
		}
	case *cst.ForStmt:
		walkExpr(s.Iter, visit)
		for _, c := range s.Contracts {
			if c != nil && c.Expr != nil {
				walkExpr(c.Expr, visit)
			}
		}
		if s.Body != nil {
			walkExpr(s.Body, visit)
		}
	case *cst.ExprStmt:
		walkExpr(s.Expr, visit)
	}
}
