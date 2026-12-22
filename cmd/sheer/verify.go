package main

import (
	"context"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"strings"
	"time"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/pkg"
	"github.com/sheerlang/sheer/internal/sir"
	"github.com/sheerlang/sheer/internal/verify"
	"github.com/sheerlang/sheer/internal/vir"
)

func parseSolverKind(raw string) (verify.SolverKind, error) {
	switch strings.ToLower(strings.TrimSpace(raw)) {
	case string(verify.SolverZ3):
		return verify.SolverZ3, nil
	case string(verify.SolverCVC5):
		return verify.SolverCVC5, nil
	default:
		return "", fmt.Errorf("unsupported solver %q (expected \"z3\" or \"cvc5\")", raw)
	}
}

func runVerify(args []string, stdout, stderr io.Writer) int {
	defL3 := verify.DefaultL3Options()

	fsFlags := flag.NewFlagSet("verify", flag.ContinueOnError)
	fsFlags.SetOutput(stderr)
	solverFlag := fsFlags.String("solver", string(verify.SolverZ3), "external SMT-LIB2 solver backend (z3 or cvc5)")
	solverPath := fsFlags.String("solver-path", "", "explicit path to the SMT-LIB2 solver executable")
	vcTimeout := fsFlags.Duration("vc-timeout", 5*time.Second, "per-VC SMT solver timeout (e.g. 5s)")
	l3Strict := fsFlags.Bool("l3-strict", false, "fail if any actor L3 check degrades to L2 or is skipped")
	l3MaxStates := fsFlags.Int("l3-max-states", defL3.MaxStates, "maximum explored states per actor in L3 model checking")
	l3MaxDepth := fsFlags.Int("l3-max-depth", defL3.MaxDepth, "maximum BFS depth per actor in L3 model checking")
	emitTLADir := fsFlags.String("emit-tla", "", "write optional non-authoritative TLA+ (.tla/.cfg) export into this directory")
	jsonOut := fsFlags.Bool("json", false, "emit deterministic JSON verification report")
	includeTests := fsFlags.Bool("include-tests", false, "include *_test.sheer modules in verification")
	verifyDeps := fsFlags.Bool("verify-deps", false, "run L3 actor model checking on linked dependency actors")
	verifyAll := fsFlags.Bool("verify-all", false, "verify all declared dependency modules even if unreferenced by root")
	verifyStd := fsFlags.Bool("verify-std", false, "verify all compiler-embedded std.* modules against std/verify_manifest.toml")
	locked := fsFlags.Bool("locked", false, "enforce strict sheer.lock consistency")
	fsFlags.Usage = func() {
		fmt.Fprintln(stderr, "Usage: sheer verify [flags] [dir-or-file]")
		fmt.Fprintln(stderr, "       sheer verify --verify-std [--solver <z3|cvc5>] [--solver-path <path>] [--vc-timeout <dur>] [--json]")
		fsFlags.PrintDefaults()
	}

	if err := fsFlags.Parse(args); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			return 0
		}
		return 2
	}

	solverKind, err := parseSolverKind(*solverFlag)
	if err != nil {
		fmt.Fprintf(stderr, "sheer verify: %v\n", err)
		return 2
	}
	if *vcTimeout <= 0 {
		fmt.Fprintln(stderr, "sheer verify: --vc-timeout must be positive")
		return 2
	}

	rest := fsFlags.Args()
	if *verifyStd {
		var forbidden []string
		fsFlags.Visit(func(f *flag.Flag) {
			switch f.Name {
			case "verify-std", "solver", "solver-path", "vc-timeout", "json":
				// Permitted with --verify-std.
			default:
				forbidden = append(forbidden, "--"+f.Name)
			}
		})
		if len(forbidden) > 0 {
			fmt.Fprintf(stderr, "sheer verify: --verify-std cannot be combined with %s\n", strings.Join(forbidden, ", "))
			return 2
		}
		if len(rest) > 0 {
			fmt.Fprintln(stderr, "sheer verify: --verify-std does not accept a target path argument")
			return 2
		}

		ctx := context.Background()
		report, stdErr := verify.VerifyEmbeddedStd(ctx, verify.Options{
			Solver: verify.SolverConfig{
				Kind:      solverKind,
				Path:      *solverPath,
				VCTimeout: *vcTimeout,
			},
		})
		if report != nil {
			if writeErr := writeVerifyReport(stdout, report, *jsonOut); writeErr != nil {
				fmt.Fprintf(stderr, "sheer verify: %v\n", writeErr)
				return 1
			}
		} else if stdErr != nil {
			fmt.Fprintf(stderr, "sheer verify: %v\n", stdErr)
			return 1
		}
		if stdErr != nil || report == nil || !report.Passed {
			return 1
		}
		return 0
	}

	if *l3MaxStates <= 0 {
		fmt.Fprintln(stderr, "sheer verify: --l3-max-states must be positive")
		return 2
	}
	if *l3MaxDepth <= 0 {
		fmt.Fprintln(stderr, "sheer verify: --l3-max-depth must be positive")
		return 2
	}

	if len(rest) > 1 {
		fmt.Fprintln(stderr, "sheer verify: expected at most one directory or file path")
		fsFlags.Usage()
		return 2
	}

	target := "."
	if len(rest) == 1 {
		target = rest[0]
	}

	// Per M6: skip *_test.sheer by default unless --include-tests is set or a single *_test.sheer file is explicitly targeted.
	effectiveIncludeTests := *includeTests
	if !effectiveIncludeTests {
		if info, statErr := os.Stat(target); statErr == nil && !info.IsDir() && sir.IsTestFilePath(target) {
			effectiveIncludeTests = true
		}
	}

	loaded, err := verify.LoadProgramFromPathWithOptions(target, pkg.LoadOptions{
		Locked: *locked,
	})
	if err != nil {
		printCmdError(stderr, "verify", err)
		return 1
	}
	defer loaded.Close()

	solverCfg := verify.SolverConfig{
		Kind:      solverKind,
		Path:      *solverPath,
		VCTimeout: *vcTimeout,
	}
	resolvedPath, resolveErr := verify.ResolveSolverPath(solverCfg)
	if resolveErr != nil {
		resolvedPath = *solverPath
	}

	// Fail closed if SIR semantic checking reported any error diagnostics.
	if cst.HasErrors(loaded.Program.Diagnostics) {
		report := verify.AssembleVerifyReport(solverKind, resolvedPath, loaded.Program.Diagnostics, nil, nil, *l3Strict)
		if writeErr := writeVerifyReport(stdout, report, *jsonOut); writeErr != nil {
			fmt.Fprintf(stderr, "sheer verify: %v\n", writeErr)
		}
		return 1
	}

	lowerOpts := vir.LowerOptions{
		IncludeTests: effectiveIncludeTests,
		VerifyDeps:   *verifyDeps,
		VerifyAll:    *verifyAll,
	}
	virProg := vir.Lower(loaded.Program, lowerOpts)

	var allDiags []cst.Diagnostic
	allDiags = append(allDiags, loaded.Program.Diagnostics...)
	allDiags = append(allDiags, virProg.Diagnostics...)

	// Fail closed if VIR lowering reported any error diagnostics.
	if cst.HasErrors(virProg.Diagnostics) {
		report := verify.AssembleVerifyReport(solverKind, resolvedPath, allDiags, nil, nil, *l3Strict)
		if writeErr := writeVerifyReport(stdout, report, *jsonOut); writeErr != nil {
			fmt.Fprintf(stderr, "sheer verify: %v\n", writeErr)
		}
		return 1
	}

	ctx := context.Background()

	l2Results, l2Err := verify.RunL2(ctx, loaded.Program, virProg, verify.L2Options{
		Solver: solverCfg,
	})
	if l2Err != nil && len(l2Results) == 0 {
		allDiags = append(allDiags, cst.Diagnostic{
			Code:     "SHR-VERIFY-SOLVER",
			Severity: cst.SeverityError,
			Message:  l2Err.Error(),
		})
	}

	l3Opts := verify.DefaultL3Options()
	l3Opts.MaxStates = *l3MaxStates
	l3Opts.MaxDepth = *l3MaxDepth
	l3Results, l3Err := verify.RunL3(ctx, loaded.Program, virProg, l3Opts)
	if l3Err != nil {
		allDiags = append(allDiags, cst.Diagnostic{
			Code:     "SHR-VERIFY-L3",
			Severity: cst.SeverityError,
			Message:  l3Err.Error(),
		})
	}

	if *emitTLADir != "" {
		if _, tlaErr := verify.EmitTLA(virProg, *emitTLADir); tlaErr != nil {
			allDiags = append(allDiags, cst.Diagnostic{
				Code:     "SHR-VERIFY-TLA",
				Severity: cst.SeverityError,
				Message:  tlaErr.Error(),
			})
		}
	}

	report := verify.AssembleVerifyReport(solverKind, resolvedPath, allDiags, l2Results, l3Results, *l3Strict)
	report.TrustedStdContracts = verify.CollectTrustedStdContracts(loaded.Program, lowerOpts)
	if writeErr := writeVerifyReport(stdout, report, *jsonOut); writeErr != nil {
		fmt.Fprintf(stderr, "sheer verify: %v\n", writeErr)
		return 1
	}

	if !report.Passed {
		return 1
	}
	return 0
}

func writeVerifyReport(stdout io.Writer, report *verify.VerifyReport, asJSON bool) error {
	if asJSON {
		data, err := verify.RenderVerifyReportJSON(report)
		if err != nil {
			return err
		}
		_, err = stdout.Write(data)
		return err
	}
	_, err := io.WriteString(stdout, verify.FormatVerifyReportText(report))
	return err
}
