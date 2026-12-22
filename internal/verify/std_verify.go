package verify

import (
	"cmp"
	"context"
	"fmt"
	"slices"
	"time"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/sir"
	"github.com/sheerlang/sheer/internal/stdembed"
	"github.com/sheerlang/sheer/internal/vir"
)

// Options configures standalone verification operations such as VerifyEmbeddedStd.
type Options struct {
	Solver SolverConfig
}

type contractedHostOpInfo struct {
	hostOp      stdembed.HostOpID
	owner       string
	hasRequires bool
	hasEnsures  bool
}

type stdModuleInventory struct {
	hostOpCount       int
	unsupportedHostOp []stdembed.HostOpID
	bodyCount         int
	contractCount     int
	contractedHostOps []contractedHostOpInfo
}

// VerifyEmbeddedStd verifies every compiler-embedded `std.*` module against
// `std/verify_manifest.toml` using the real L2 SMT solver (fail-closed on any
// manifest mismatch, SIR/VIR error, solver error/timeout/unknown, refuted VC,
// or missing Host ABI contract VC-VACUITY).
func VerifyEmbeddedStd(ctx context.Context, opts Options) (*VerifyReport, error) {
	start := time.Now()
	solverCfg := NormalizeSolverConfig(opts.Solver)
	resolvedPath, resolveErr := ResolveSolverPath(solverCfg)
	if resolveErr != nil {
		resolvedPath = solverCfg.Path
	}

	var diags []cst.Diagnostic
	allL2 := make([]VCResult, 0)

	manifest, err := stdembed.LoadVerifyManifest()
	if err != nil {
		diags = append(diags, cst.Diagnostic{
			Code:     "SHR-STD-MANIFEST-001",
			Severity: cst.SeverityError,
			File:     "<std:std/verify_manifest.toml>",
			Span:     cst.Span{Start: cst.Pos{Line: 1, Column: 1}, End: cst.Pos{Line: 1, Column: 1}},
			Message:  fmt.Sprintf("failed to load std verification manifest: %v", err),
		})
		cst.SortDiagnostics(diags)
		return &VerifyReport{
			Solver:      solverCfg.Kind,
			SolverPath:  resolvedPath,
			L2Results:   allL2,
			Diagnostics: diags,
			Passed:      false,
			DurationMs:  time.Since(start).Milliseconds(),
		}, nil
	}

	prog := sir.CheckFiles(nil, nil, sir.CheckOptions{})
	return verifyEmbeddedStdWith(ctx, opts, prog, manifest, start)
}

func verifyEmbeddedStdWith(
	ctx context.Context,
	opts Options,
	prog *sir.Program,
	manifest *stdembed.VerifyManifest,
	start time.Time,
) (*VerifyReport, error) {
	solverCfg := NormalizeSolverConfig(opts.Solver)
	resolvedPath, resolveErr := ResolveSolverPath(solverCfg)
	if resolveErr != nil {
		resolvedPath = solverCfg.Path
	}

	var diags []cst.Diagnostic
	allL2 := make([]VCResult, 0)
	var allL3 []L3ActorResult

	if len(prog.Diagnostics) > 0 {
		diags = append(diags, prog.Diagnostics...)
	}

	stdReport := &StdVerificationReport{
		ManifestSchema: manifest.Schema,
		SpecVersion:    manifest.SpecVersion,
	}

	if cst.HasErrors(prog.Diagnostics) {
		cst.SortDiagnostics(diags)
		return &VerifyReport{
			Solver:          solverCfg.Kind,
			SolverPath:      resolvedPath,
			L2Results:       allL2,
			StdVerification: stdReport,
			Diagnostics:     diags,
			Passed:          false,
			DurationMs:      time.Since(start).Milliseconds(),
		}, nil
	}

	// B7 Dependency Monotonicity (SHR-STD-MANIFEST-004): l2_proved modules must
	// never depend on l2_algo_checked or l2_runtime_checked modules.
	monoDiags, monoViolated := collectStdDependencyViolations(prog, manifest)
	if len(monoDiags) > 0 {
		diags = append(diags, monoDiags...)
	}

	// Build deterministic 1-to-1 ordered module list across prog.StdModules and manifest.Modules.
	modByPath := make(map[string]*sir.Module, len(prog.StdModules))
	specByPath := make(map[string]stdembed.ModuleVerifySpec, len(manifest.Modules))
	var modNames []string
	for _, m := range prog.StdModules {
		if m == nil {
			continue
		}
		modByPath[m.Path] = m
		modNames = append(modNames, m.Path)
	}
	for _, sp := range manifest.Modules {
		specByPath[sp.Module] = sp
		modNames = append(modNames, sp.Module)
	}
	slices.Sort(modNames)
	modNames = slices.Compact(modNames)

	var totalRefuted, totalUnknown int
	var totalL2Failed int

	for _, modPath := range modNames {
		mod, hasMod := modByPath[modPath]
		spec, hasSpec := specByPath[modPath]

		if !hasSpec {
			diags = append(diags, cst.Diagnostic{
				Code:     "SHR-STD-MANIFEST-001",
				Severity: cst.SeverityError,
				File:     mod.FilePath,
				Span:     cst.Span{Start: cst.Pos{Line: 1, Column: 1}, End: cst.Pos{Line: 1, Column: 1}},
				Message:  fmt.Sprintf("embedded std module %q is missing from std/verify_manifest.toml", modPath),
			})
			stdReport.Modules = append(stdReport.Modules, StdModuleVerifyReport{
				Module: modPath,
				File:   mod.FilePath,
				Status: StdStatusFailed,
			})
			stdReport.FailedModules++
			continue
		}
		if !hasMod {
			diags = append(diags, cst.Diagnostic{
				Code:     "SHR-STD-MANIFEST-001",
				Severity: cst.SeverityError,
				File:     "<std:std/verify_manifest.toml>",
				Span:     cst.Span{Start: cst.Pos{Line: 1, Column: 1}, End: cst.Pos{Line: 1, Column: 1}},
				Message:  fmt.Sprintf("manifest module %q (%s) was not loaded into prog.StdModules", modPath, spec.File),
			})
			stdReport.Modules = append(stdReport.Modules, StdModuleVerifyReport{
				Module:      modPath,
				File:        spec.File,
				VerifyLevel: string(spec.VerifyLevel),
				Status:      StdStatusFailed,
				Rationale:   spec.Rationale,
			})
			stdReport.FailedModules++
			continue
		}

		modFailed := monoViolated[modPath]
		expectedURI := "<std:" + spec.File + ">"
		if mod.FilePath != expectedURI {
			diags = append(diags, cst.Diagnostic{
				Code:     "SHR-STD-MANIFEST-001",
				Severity: cst.SeverityError,
				File:     mod.FilePath,
				Span:     cst.Span{Start: cst.Pos{Line: 1, Column: 1}, End: cst.Pos{Line: 1, Column: 1}},
				Message:  fmt.Sprintf("embedded std module %q loaded from %q, expected %q per manifest", modPath, mod.FilePath, expectedURI),
			})
			modFailed = true
		}

		inv := inspectStdModule(mod)
		for _, badID := range inv.unsupportedHostOp {
			diags = append(diags, cst.Diagnostic{
				Code:     "SHR-STD-MANIFEST-002",
				Severity: cst.SeverityError,
				File:     mod.FilePath,
				Span:     cst.Span{Start: cst.Pos{Line: 1, Column: 1}, End: cst.Pos{Line: 1, Column: 1}},
				Message:  fmt.Sprintf("embedded std module %q references unsupported Host ABI op %s in VIR", modPath, badID.String()),
			})
			modFailed = true
		}

		lowerOpts := vir.LowerOptions{}
		if spec.VerifyLevel == stdembed.VerifyLevelL2AlgoChecked {
			lowerOpts.ContractsOnly = true
		}
		virProg := vir.LowerStdModule(prog, mod, lowerOpts)
		if len(virProg.Diagnostics) > 0 {
			diags = append(diags, virProg.Diagnostics...)
			if cst.HasErrors(virProg.Diagnostics) {
				modFailed = true
			}
		}

		var modL2 []VCResult
		if len(virProg.VCs) > 0 && !cst.HasErrors(virProg.Diagnostics) {
			l2Res, l2Err := RunL2(ctx, prog, virProg, L2Options{Solver: solverCfg})
			modL2 = l2Res
			allL2 = append(allL2, l2Res...)
			if l2Err != nil {
				modFailed = true
				if len(l2Res) == 0 {
					diags = append(diags, cst.Diagnostic{
						Code:     "SHR-VERIFY-SOLVER",
						Severity: cst.SeverityError,
						File:     mod.FilePath,
						Message:  l2Err.Error(),
					})
				}
			}
		}

		if len(virProg.Actors) > 0 && !cst.HasErrors(virProg.Diagnostics) {
			l3Res, l3Err := RunL3(ctx, prog, virProg, DefaultL3Options())
			allL3 = append(allL3, l3Res...)
			if l3Err != nil {
				modFailed = true
				diags = append(diags, cst.Diagnostic{
					Code:     "SHR-VERIFY-L3",
					Severity: cst.SeverityError,
					File:     mod.FilePath,
					Message:  l3Err.Error(),
				})
			}
			for _, ar := range l3Res {
				if ar.Status != L3Verified {
					modFailed = true
				}
			}
		}

		var vcVerified, vcRefuted, vcUnknown int
		vcTotal := len(virProg.VCs)
		if len(modL2) != vcTotal && vcTotal > 0 {
			modFailed = true
		}
		for _, r := range modL2 {
			switch r.Status {
			case StatusVerified:
				vcVerified++
			case StatusRefuted:
				vcRefuted++
				totalRefuted++
				totalL2Failed++
				modFailed = true
			default:
				vcUnknown++
				totalUnknown++
				totalL2Failed++
				modFailed = true
			}
		}

		l2ByID := make(map[string]VCResult, len(modL2))
		for _, r := range modL2 {
			l2ByID[r.ID] = r
		}

		// B4 anti-vacuity guard: every Host ABI op declaring requires or ensures
		// MUST have emitted VC-VACUITY VC(s), and EVERY emitted VC-VACUITY VC
		// for that Host ABI op (including P implies Q antecedent+consequent
		// vacuity obligations) MUST have Status == StatusVerified.
		contractedChecked := 0
		for _, chop := range inv.contractedHostOps {
			reqVacSeen := !chop.hasRequires
			ensVacSeen := !chop.hasEnsures
			vacCount := 0
			allVacVerified := true
			for _, vc := range virProg.VCs {
				if vc == nil || vc.Kind != vir.VCVacuity || vc.HostOp != chop.hostOp {
					continue
				}
				vacCount++
				res, found := l2ByID[vc.ID]
				if !found || res.Status != StatusVerified {
					allVacVerified = false
					continue
				}
				if vc.Clause != nil {
					if vc.Clause.Kind == cst.ClauseRequires {
						reqVacSeen = true
					} else if vc.Clause.Kind == cst.ClauseEnsures {
						ensVacSeen = true
					}
				}
			}
			if vacCount == 0 || !allVacVerified || !reqVacSeen || !ensVacSeen {
				diags = append(diags, cst.Diagnostic{
					Code:     "SHR-STD-MANIFEST-003",
					Severity: cst.SeverityError,
					File:     mod.FilePath,
					Span:     cst.Span{Start: cst.Pos{Line: 1, Column: 1}, End: cst.Pos{Line: 1, Column: 1}},
					Message:  fmt.Sprintf("contracted Host ABI op %s (%s) in %q did not emit all-verified VC-VACUITY obligation(s)", chop.owner, chop.hostOp.String(), modPath),
				})
				modFailed = true
			} else {
				contractedChecked++
			}
		}

		// Enforce exact 4-level manifest rules (B7).
		var modStatus StdVerifyStatus
		switch spec.VerifyLevel {
		case stdembed.VerifyLevelL2Proved:
			if inv.hostOpCount != 0 {
				diags = append(diags, cst.Diagnostic{
					Code:     "SHR-STD-MANIFEST-002",
					Severity: cst.SeverityError,
					File:     mod.FilePath,
					Span:     cst.Span{Start: cst.Pos{Line: 1, Column: 1}, End: cst.Pos{Line: 1, Column: 1}},
					Message:  fmt.Sprintf("l2_proved module %q must have 0 Host ABI ops, found %d", modPath, inv.hostOpCount),
				})
				modFailed = true
			}
			if vcTotal < 1 {
				diags = append(diags, cst.Diagnostic{
					Code:     "SHR-STD-MANIFEST-002",
					Severity: cst.SeverityError,
					File:     mod.FilePath,
					Span:     cst.Span{Start: cst.Pos{Line: 1, Column: 1}, End: cst.Pos{Line: 1, Column: 1}},
					Message:  fmt.Sprintf("l2_proved module %q must emit >= 1 VC, emitted 0", modPath),
				})
				modFailed = true
			}
			if modFailed {
				modStatus = StdStatusFailed
			} else {
				modStatus = StdStatusVerified
			}

		case stdembed.VerifyLevelL2AlgoChecked:
			if inv.hostOpCount != 0 {
				diags = append(diags, cst.Diagnostic{
					Code:     "SHR-STD-MANIFEST-002",
					Severity: cst.SeverityError,
					File:     mod.FilePath,
					Span:     cst.Span{Start: cst.Pos{Line: 1, Column: 1}, End: cst.Pos{Line: 1, Column: 1}},
					Message:  fmt.Sprintf("l2_algo_checked module %q must have 0 Host ABI ops, found %d", modPath, inv.hostOpCount),
				})
				modFailed = true
			}
			if inv.bodyCount < 1 {
				diags = append(diags, cst.Diagnostic{
					Code:     "SHR-STD-MANIFEST-002",
					Severity: cst.SeverityError,
					File:     mod.FilePath,
					Span:     cst.Span{Start: cst.Pos{Line: 1, Column: 1}, End: cst.Pos{Line: 1, Column: 1}},
					Message:  fmt.Sprintf("l2_algo_checked module %q must define >= 1 function/method body, found 0", modPath),
				})
				modFailed = true
			}
			if modFailed {
				modStatus = StdStatusFailed
			} else {
				// B7: l2_algo_checked modules NEVER report status "verified".
				modStatus = StdVerifyAlgoChecked
			}

		case stdembed.VerifyLevelL2RuntimeChecked:
			if inv.hostOpCount < 1 {
				diags = append(diags, cst.Diagnostic{
					Code:     "SHR-STD-MANIFEST-002",
					Severity: cst.SeverityError,
					File:     mod.FilePath,
					Span:     cst.Span{Start: cst.Pos{Line: 1, Column: 1}, End: cst.Pos{Line: 1, Column: 1}},
					Message:  fmt.Sprintf("l2_runtime_checked module %q must declare >= 1 Host ABI op, found 0", modPath),
				})
				modFailed = true
			}
			if modFailed {
				modStatus = StdStatusFailed
			} else {
				// L7: l2_runtime_checked modules NEVER report status "verified".
				modStatus = StdStatusL2RuntimeChecked
			}

		case stdembed.VerifyLevelNoObligations:
			if inv.hostOpCount != 0 || inv.bodyCount != 0 || inv.contractCount != 0 || vcTotal != 0 {
				diags = append(diags, cst.Diagnostic{
					Code:     "SHR-STD-MANIFEST-002",
					Severity: cst.SeverityError,
					File:     mod.FilePath,
					Span:     cst.Span{Start: cst.Pos{Line: 1, Column: 1}, End: cst.Pos{Line: 1, Column: 1}},
					Message:  fmt.Sprintf("no_obligations module %q must have 0 host ops, 0 bodies, 0 contracts, and 0 VCs (got hostOps=%d, bodies=%d, contracts=%d, vcs=%d)", modPath, inv.hostOpCount, inv.bodyCount, inv.contractCount, vcTotal),
				})
				modFailed = true
			}
			if modFailed {
				modStatus = StdStatusFailed
			} else {
				modStatus = StdStatusNoObligations
			}

		default:
			diags = append(diags, cst.Diagnostic{
				Code:     "SHR-STD-MANIFEST-001",
				Severity: cst.SeverityError,
				File:     mod.FilePath,
				Span:     cst.Span{Start: cst.Pos{Line: 1, Column: 1}, End: cst.Pos{Line: 1, Column: 1}},
				Message:  fmt.Sprintf("module %q has unknown verify_level %q", modPath, spec.VerifyLevel),
			})
			modStatus = StdStatusFailed
		}

		stdReport.Modules = append(stdReport.Modules, StdModuleVerifyReport{
			Module:                   modPath,
			File:                     spec.File,
			VerifyLevel:              string(spec.VerifyLevel),
			Status:                   modStatus,
			VCTotal:                  vcTotal,
			VCVerified:               vcVerified,
			VCRefuted:                vcRefuted,
			VCUnknown:                vcUnknown,
			Rationale:                spec.Rationale,
			HostOpCount:              inv.hostOpCount,
			ContractedHostOpsChecked: contractedChecked,
		})

		switch modStatus {
		case StdStatusVerified:
			stdReport.ProvedModules++
		case StdVerifyAlgoChecked:
			stdReport.AlgoCheckedModules++
		case StdStatusL2RuntimeChecked:
			stdReport.RuntimeCheckedModules++
		case StdStatusNoObligations:
			stdReport.NoObligationsModules++
		default:
			stdReport.FailedModules++
		}
	}

	stdReport.TotalModules = len(stdReport.Modules)
	cst.SortDiagnostics(diags)

	passed := stdReport.FailedModules == 0 &&
		!cst.HasErrors(diags) &&
		totalRefuted == 0 &&
		totalUnknown == 0 &&
		totalL2Failed == 0

	var l3Summary *L3Summary
	if len(allL3) > 0 {
		l3Summary = &L3Summary{Total: len(allL3)}
		for _, ar := range allL3 {
			switch {
			case ar.Status == L3Verified:
				l3Summary.Verified++
			case ar.Status == L3Refuted:
				l3Summary.Refuted++
				passed = false
			default:
				l3Summary.Degraded++
				passed = false
			}
		}
	}

	return &VerifyReport{
		Solver:          solverCfg.Kind,
		SolverPath:      resolvedPath,
		L2Results:       allL2,
		L3Results:       allL3,
		L3Summary:       l3Summary,
		StdVerification: stdReport,
		Diagnostics:     diags,
		Passed:          passed,
		DurationMs:      time.Since(start).Milliseconds(),
	}, nil
}

func inspectStdModule(mod *sir.Module) stdModuleInventory {
	var inv stdModuleInventory
	if mod == nil {
		return inv
	}

	recordSig := func(owner string, sig *sir.FnSig) {
		if sig == nil {
			return
		}
		var hasReq, hasEns bool
		if sig.Decl != nil {
			if sig.Decl.Body != nil {
				inv.bodyCount++
			}
			for _, c := range sig.Decl.Contracts {
				if c == nil {
					continue
				}
				inv.contractCount++
				if c.Kind == cst.ClauseRequires {
					hasReq = true
				} else if c.Kind == cst.ClauseEnsures {
					hasEns = true
				}
			}
		}
		if sig.HostOp != stdembed.HostOpNone {
			inv.hostOpCount++
			if !vir.SupportsHostOp(sig.HostOp) {
				inv.unsupportedHostOp = append(inv.unsupportedHostOp, sig.HostOp)
			}
			if hasReq || hasEns {
				inv.contractedHostOps = append(inv.contractedHostOps, contractedHostOpInfo{
					hostOp:      sig.HostOp,
					owner:       owner,
					hasRequires: hasReq,
					hasEnsures:  hasEns,
				})
			}
		}
	}

	if mod.File != nil {
		for _, decl := range mod.File.Decls {
			switch d := decl.(type) {
			case *cst.TypeDecl:
				if d.Where != nil {
					inv.contractCount++
				}
			case *cst.ActorDecl:
				inv.contractCount += len(d.Requires) + len(d.Invariants)
			}
		}
	}

	for _, tname := range mod.TypeOrder {
		td := mod.Types[tname]
		if td == nil {
			continue
		}
		for _, op := range td.Ops {
			if op != nil {
				recordSig(td.Name+"."+op.Name, op)
			}
		}
		for _, m := range td.Methods {
			if m != nil {
				recordSig(td.Name+"."+m.Name, m)
			}
		}
	}

	for _, fname := range mod.FnOrder {
		sig := mod.Fns[fname]
		if sig != nil {
			recordSig(sig.Name, sig)
		}
	}

	for _, implRec := range mod.Impls {
		if implRec == nil {
			continue
		}
		targetName := ""
		if implRec.Target != nil {
			targetName = implRec.Target.Name
		}
		forName := ""
		if implRec.ForType != nil {
			forName = implRec.ForType.Name
		}
		for _, m := range implRec.Methods {
			if m != nil {
				owner := fmt.Sprintf("impl(%s for %s).%s", targetName, forName, m.Name)
				recordSig(owner, m)
			}
		}
	}

	return inv
}

// checkStdDependencyMonotonicity enforces Opus B7 (SHR-STD-MANIFEST-004):
// every embedded std.* module classified as `l2_proved` MUST NOT import or
// reference any embedded std.* module classified as `l2_algo_checked` or
// `l2_runtime_checked`.
func checkStdDependencyMonotonicity(prog *sir.Program, manifest *stdembed.VerifyManifest) []cst.Diagnostic {
	diags, _ := collectStdDependencyViolations(prog, manifest)
	return diags
}

func collectStdDependencyViolations(prog *sir.Program, manifest *stdembed.VerifyManifest) ([]cst.Diagnostic, map[string]bool) {
	violated := make(map[string]bool)
	if prog == nil || manifest == nil {
		return nil, violated
	}

	specByMod := make(map[string]stdembed.ModuleVerifySpec, len(manifest.Modules))
	for _, sp := range manifest.Modules {
		specByMod[sp.Module] = sp
	}

	stdMods := slices.Clone(prog.StdModules)
	slices.SortFunc(stdMods, func(a, b *sir.Module) int {
		var ap, bp string
		if a != nil {
			ap = a.Path
		}
		if b != nil {
			bp = b.Path
		}
		return cmp.Compare(ap, bp)
	})

	defaultSpan := cst.Span{Start: cst.Pos{Line: 1, Column: 1}, End: cst.Pos{Line: 1, Column: 1}}
	var diags []cst.Diagnostic

	for _, mod := range stdMods {
		if mod == nil {
			continue
		}
		srcSpec, ok := specByMod[mod.Path]
		if !ok || srcSpec.VerifyLevel != stdembed.VerifyLevelL2Proved {
			continue
		}

		seenTarget := make(map[string]bool)
		recordDep := func(targetMod string, span cst.Span) {
			if targetMod == "" || targetMod == mod.Path || seenTarget[targetMod] {
				return
			}
			targetSpec, found := specByMod[targetMod]
			if !found {
				return
			}
			if targetSpec.VerifyLevel != stdembed.VerifyLevelL2AlgoChecked &&
				targetSpec.VerifyLevel != stdembed.VerifyLevelL2RuntimeChecked {
				return
			}
			seenTarget[targetMod] = true
			violated[mod.Path] = true
			if span.Start.Line <= 0 {
				span = defaultSpan
			}
			diags = append(diags, cst.Diagnostic{
				Code:     "SHR-STD-MANIFEST-004",
				Severity: cst.SeverityError,
				File:     mod.FilePath,
				Span:     span,
				Message:  fmt.Sprintf("l2_proved module %s must not depend on %s module %s", mod.Path, targetSpec.VerifyLevel, targetMod),
			})
		}

		for _, imp := range mod.Imports {
			if imp != nil {
				recordDep(imp.SourceModule, imp.Span)
			}
		}

		walkModuleExprs(mod, func(expr cst.Expr) {
			if expr == nil {
				return
			}
			sp := expr.NodeSpan()
			if ce, ok := expr.(*cst.CallExpr); ok && prog.CallTargets != nil {
				if res := prog.CallTargets[ce]; res != nil {
					recordDep(res.Module, sp)
					if res.Sig != nil {
						recordDep(res.Sig.Module, sp)
					}
					if res.Impl != nil {
						recordDep(res.Impl.Module, sp)
					}
					if res.EffectAtom != nil && res.EffectAtom.Kind == sir.AtomNamed {
						recordDep(res.EffectAtom.Module, sp)
					}
				}
			}
			if prog.ResolvedRefs != nil {
				if ref := prog.ResolvedRefs[expr]; ref != nil {
					recordDep(ref.Module, sp)
					if ref.Sig != nil {
						recordDep(ref.Sig.Module, sp)
					}
				}
			}
			if prog.FnRefSigs != nil {
				if sig := prog.FnRefSigs[expr]; sig != nil {
					recordDep(sig.Module, sp)
				}
			}
			if prog.ExprImpls != nil {
				if rec := prog.ExprImpls[expr]; rec != nil {
					recordDep(rec.Module, sp)
				}
			}
			if sl, ok := expr.(*cst.StringLit); ok && prog.ResolvedInterps != nil {
				for _, seg := range prog.ResolvedInterps[sl] {
					if seg.RootConst != nil {
						recordDep(seg.RootConst.Module, sp)
					}
					for _, fr := range seg.FieldRefs {
						if fr != nil {
							recordDep(fr.Module, sp)
						}
					}
				}
			}
		})
	}

	cst.SortDiagnostics(diags)
	return diags, violated
}
