package verify

import (
	"context"
	"slices"
	"sync"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/sir"
	"github.com/sheerlang/sheer/internal/stdembed"
	"github.com/sheerlang/sheer/internal/vir"
)

// VerifyOptions configures end-to-end user program verification (VIR lowering,
// L2 SMT proving, L3 Pure-Go actor model checking, and L5 trust disclosure).
type VerifyOptions struct {
	Solver   SolverConfig
	L3       L3Options
	L3Strict bool
	Lower    vir.LowerOptions
}

var (
	cachedStdManifestOnce sync.Once
	cachedStdManifest     *stdembed.VerifyManifest
)

func loadStdManifestCached() *stdembed.VerifyManifest {
	cachedStdManifestOnce.Do(func() {
		if m, err := stdembed.LoadVerifyManifest(); err == nil {
			cachedStdManifest = m
		}
	})
	return cachedStdManifest
}

// VerifyProgram runs VIR lowering, L2 SMT verification, L3 actor model checking,
// and L5 trusted std.* contract disclosure on a type-checked *sir.Program.
func VerifyProgram(ctx context.Context, prog *sir.Program, opts VerifyOptions) (*VerifyReport, error) {
	solverCfg := NormalizeSolverConfig(opts.Solver)
	resolvedPath, resolveErr := ResolveSolverPath(solverCfg)
	if resolveErr != nil {
		resolvedPath = solverCfg.Path
	}

	if prog == nil {
		return AssembleVerifyReport(solverCfg.Kind, resolvedPath, nil, nil, nil, opts.L3Strict), nil
	}

	if cst.HasErrors(prog.Diagnostics) {
		return AssembleVerifyReport(solverCfg.Kind, resolvedPath, prog.Diagnostics, nil, nil, opts.L3Strict), nil
	}

	virProg := vir.Lower(prog, opts.Lower)

	var allDiags []cst.Diagnostic
	allDiags = append(allDiags, prog.Diagnostics...)
	allDiags = append(allDiags, virProg.Diagnostics...)

	if cst.HasErrors(virProg.Diagnostics) {
		return AssembleVerifyReport(solverCfg.Kind, resolvedPath, allDiags, nil, nil, opts.L3Strict), nil
	}

	l2Results, l2Err := RunL2(ctx, prog, virProg, L2Options{
		Solver: solverCfg,
	})
	if l2Err != nil && len(l2Results) == 0 {
		allDiags = append(allDiags, cst.Diagnostic{
			Code:     "SHR-VERIFY-SOLVER",
			Severity: cst.SeverityError,
			Message:  l2Err.Error(),
		})
	}

	l3Opts := opts.L3
	if l3Opts.MaxStates <= 0 && l3Opts.MaxDepth <= 0 {
		l3Opts = DefaultL3Options()
	}
	l3Results, l3Err := RunL3(ctx, prog, virProg, l3Opts)
	if l3Err != nil {
		allDiags = append(allDiags, cst.Diagnostic{
			Code:     "SHR-VERIFY-L3",
			Severity: cst.SeverityError,
			Message:  l3Err.Error(),
		})
	}

	report := AssembleVerifyReport(solverCfg.Kind, resolvedPath, allDiags, l2Results, l3Results, opts.L3Strict)
	if trusted := CollectTrustedStdContracts(prog, opts.Lower); len(trusted) > 0 {
		report.TrustedStdContracts = trusted
	}
	return report, nil
}

// VerifyFiles type-checks files via SIR and verifies the resulting program.
func VerifyFiles(ctx context.Context, files []*sir.FileInput, opts VerifyOptions) (*VerifyReport, error) {
	prog := sir.CheckFiles(nil, files, sir.CheckOptions{})
	return VerifyProgram(ctx, prog, opts)
}

// VerifyDir loads a Sheer package or single file from dir and verifies it.
func VerifyDir(ctx context.Context, dir string, opts VerifyOptions) (*VerifyReport, error) {
	loaded, err := LoadProgramFromPath(dir)
	if err != nil {
		return nil, err
	}
	defer loaded.Close()
	return VerifyProgram(ctx, loaded.Program, opts)
}

// CollectTrustedStdContracts scans resolved calls in verified non-std modules of
// prog and returns a deterministically sorted, deduplicated list of embedded
// std.* callables ("<targetMod>.<qualifiedName>") whose module has manifest
// verify_level `l2_algo_checked` or `l2_runtime_checked` AND whose declaration
// contains at least one `ensures` clause (Opus L5 Trust Disclosure).
func CollectTrustedStdContracts(prog *sir.Program, opts vir.LowerOptions) []string {
	manifest := loadStdManifestCached()
	return collectTrustedStdContractsWithManifest(prog, opts, manifest)
}

func collectTrustedStdContractsWithManifest(prog *sir.Program, opts vir.LowerOptions, manifest *stdembed.VerifyManifest) []string {
	if prog == nil || manifest == nil || prog.CallTargets == nil {
		return nil
	}

	specByMod := make(map[string]stdembed.ModuleVerifySpec, len(manifest.Modules))
	for _, sp := range manifest.Modules {
		specByMod[sp.Module] = sp
	}

	var verifiedMods []*sir.Module
	if opts.VerifyAll {
		for _, mod := range prog.Modules {
			if mod == nil || mod.File == nil || mod.IsEmbeddedStd() {
				continue
			}
			if mod.IsTestFile && !opts.IncludeTests {
				continue
			}
			verifiedMods = append(verifiedMods, mod)
		}
	} else {
		linked := sir.LinkedModules(prog, sir.LinkOptions{
			IncludeTests: opts.IncludeTests,
			TargetRoots:  opts.TargetModules,
		})
		for _, mod := range linked {
			if mod == nil || mod.File == nil || mod.IsEmbeddedStd() {
				continue
			}
			verifiedMods = append(verifiedMods, mod)
		}
	}

	seen := make(map[string]bool)
	var trusted []string

	for _, mod := range verifiedMods {
		walkModuleExprs(mod, func(expr cst.Expr) {
			ce, ok := expr.(*cst.CallExpr)
			if !ok {
				return
			}
			res := prog.CallTargets[ce]
			if res == nil {
				return
			}
			switch res.Kind {
			case sir.CallFn, sir.CallAssocFn, sir.CallMethod, sir.CallEffectOp, sir.CallInterfaceMethod:
			default:
				return
			}

			sig := res.Sig
			if !sigHasEnsures(sig) {
				return
			}

			targetMod := res.Module
			if targetMod == "" && sig != nil {
				targetMod = sig.Module
			}
			if targetMod == "" {
				return
			}
			tMod := prog.CanonicalModule(targetMod)
			if tMod == nil || !tMod.IsEmbeddedStd() {
				return
			}

			sp, ok := specByMod[targetMod]
			if !ok {
				return
			}
			if sp.VerifyLevel != stdembed.VerifyLevelL2AlgoChecked &&
				sp.VerifyLevel != stdembed.VerifyLevelL2RuntimeChecked {
				return
			}

			recv := res.ReceiverType
			if recv == "" && sig != nil {
				recv = sig.ReceiverType
			}
			name := res.Name
			if name == "" && sig != nil {
				name = sig.Name
			}
			if name == "" {
				return
			}

			var qual string
			if recv != "" {
				qual = targetMod + "." + recv + "." + name
			} else {
				qual = targetMod + "." + name
			}
			if !seen[qual] {
				seen[qual] = true
				trusted = append(trusted, qual)
			}
		})
	}

	if len(trusted) == 0 {
		return nil
	}
	slices.Sort(trusted)
	return trusted
}

func sigHasEnsures(sig *sir.FnSig) bool {
	if sig == nil || sig.Decl == nil {
		return false
	}
	for _, c := range sig.Decl.Contracts {
		if c != nil && c.Kind == cst.ClauseEnsures {
			return true
		}
	}
	return false
}

// walkModuleExprs traverses every expression in mod.File in deterministic source
// order, enabling core verification passes to inspect SIR expression maps without
// raw Go map iteration.
func walkModuleExprs(mod *sir.Module, visit func(cst.Expr)) {
	if mod == nil || mod.File == nil || visit == nil {
		return
	}
	for _, decl := range mod.File.Decls {
		walkModDeclExprs(decl, visit)
	}
}

func walkModDeclExprs(decl cst.Decl, visit func(cst.Expr)) {
	if decl == nil {
		return
	}
	switch d := decl.(type) {
	case *cst.ConstDecl:
		walkModExprNode(d.Value, visit)
	case *cst.TypeDecl:
		walkModExprNode(d.Where, visit)
	case *cst.EffectDecl:
		for _, op := range d.Ops {
			walkModDeclExprs(op, visit)
		}
	case *cst.InterfaceDecl:
		for _, m := range d.Methods {
			walkModDeclExprs(m, visit)
		}
	case *cst.FnDecl:
		for _, cl := range d.Contracts {
			if cl != nil {
				walkModExprNode(cl.Expr, visit)
			}
		}
		walkModBlockExprs(d.Body, visit)
	case *cst.ActorDecl:
		for _, req := range d.Requires {
			if req != nil {
				walkModExprNode(req.Expr, visit)
			}
		}
		for _, st := range d.States {
			if st != nil {
				walkModExprNode(st.Init, visit)
			}
		}
		for _, inv := range d.Invariants {
			if inv != nil {
				walkModExprNode(inv.Expr, visit)
			}
		}
		for _, m := range d.Methods {
			walkModDeclExprs(m, visit)
		}
	case *cst.ImplDecl:
		for _, m := range d.Methods {
			walkModDeclExprs(m, visit)
		}
	}
}

func walkModBlockExprs(blk *cst.BlockExpr, visit func(cst.Expr)) {
	if blk == nil {
		return
	}
	visit(blk)
	for _, st := range blk.Stmts {
		walkModStmtExprs(st, visit)
	}
}

func walkModStmtExprs(st cst.Stmt, visit func(cst.Expr)) {
	if st == nil {
		return
	}
	switch s := st.(type) {
	case *cst.LetStmt:
		walkModExprNode(s.Value, visit)
	case *cst.AssignStmt:
		walkModExprNode(s.Target, visit)
		walkModExprNode(s.Value, visit)
	case *cst.ReturnStmt:
		walkModExprNode(s.Value, visit)
	case *cst.WhileStmt:
		walkModExprNode(s.Cond, visit)
		for _, cl := range s.Contracts {
			if cl != nil {
				walkModExprNode(cl.Expr, visit)
			}
		}
		walkModBlockExprs(s.Body, visit)
	case *cst.ForStmt:
		walkModExprNode(s.Iter, visit)
		for _, cl := range s.Contracts {
			if cl != nil {
				walkModExprNode(cl.Expr, visit)
			}
		}
		walkModBlockExprs(s.Body, visit)
	case *cst.AssertStmt:
		walkModExprNode(s.Expr, visit)
	case *cst.ExprStmt:
		walkModExprNode(s.Expr, visit)
	}
}

func walkModExprNode(expr cst.Expr, visit func(cst.Expr)) {
	if expr == nil {
		return
	}
	visit(expr)
	switch e := expr.(type) {
	case *cst.ParenExpr:
		walkModExprNode(e.Inner, visit)
	case *cst.UnaryExpr:
		walkModExprNode(e.Operand, visit)
	case *cst.BinaryExpr:
		walkModExprNode(e.Left, visit)
		walkModExprNode(e.Right, visit)
	case *cst.RangeExpr:
		walkModExprNode(e.Start, visit)
		walkModExprNode(e.End, visit)
	case *cst.ListLit:
		for _, el := range e.Elements {
			walkModExprNode(el, visit)
		}
	case *cst.StructLit:
		for _, f := range e.Fields {
			if f != nil {
				walkModExprNode(f.Value, visit)
			}
		}
	case *cst.FieldExpr:
		walkModExprNode(e.X, visit)
	case *cst.IndexExpr:
		walkModExprNode(e.X, visit)
		walkModExprNode(e.Index, visit)
	case *cst.CallExpr:
		walkModExprNode(e.Callee, visit)
		for _, a := range e.Args {
			if a != nil {
				walkModExprNode(a.Value, visit)
			}
		}
	case *cst.AwaitExpr:
		walkModExprNode(e.X, visit)
	case *cst.TryExpr:
		walkModExprNode(e.X, visit)
	case *cst.ReturnExpr:
		walkModExprNode(e.Value, visit)
	case *cst.BlockExpr:
		for _, st := range e.Stmts {
			walkModStmtExprs(st, visit)
		}
	case *cst.IfExpr:
		walkModExprNode(e.Cond, visit)
		walkModBlockExprs(e.Then, visit)
		walkModExprNode(e.Else, visit)
	case *cst.MatchExpr:
		walkModExprNode(e.Scrutinee, visit)
		for _, arm := range e.Arms {
			if arm != nil {
				walkModExprNode(arm.Body, visit)
			}
		}
	case *cst.WithExpr:
		for _, b := range e.Bindings {
			if b != nil {
				walkModExprNode(b.Handler, visit)
			}
		}
		walkModBlockExprs(e.Body, visit)
	case *cst.TaskScopeExpr:
		walkModBlockExprs(e.Body, visit)
	case *cst.SpawnExpr:
		walkModBlockExprs(e.Body, visit)
	case *cst.ClosureExpr:
		walkModExprNode(e.Body, visit)
	case *cst.QuantifierExpr:
		walkModExprNode(e.Domain, visit)
		walkModExprNode(e.Body, visit)
	}
}
