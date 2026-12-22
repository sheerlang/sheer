package main

import (
	"context"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"strings"
	"time"

	"github.com/sheerlang/sheer/internal/verify"
)

func runDiff(args []string, stdout, stderr io.Writer) int {
	fsFlags := flag.NewFlagSet("diff", flag.ContinueOnError)
	fsFlags.SetOutput(stderr)
	failOnWeaken := fsFlags.Bool("fail-on-weaken", false, "exit 1 if any P0 breaking/weakening finding is reported")
	failOnP0 := fsFlags.Bool("fail-on-p0", false, "alias for --fail-on-weaken: exit 1 on any P0 finding")
	failOnP1 := fsFlags.Bool("fail-on-p1", false, "exit 1 if any P0 or P1 finding is reported")
	jsonOut := fsFlags.Bool("json", false, "emit deterministic JSON diff report")
	solverFlag := fsFlags.String("solver", string(verify.SolverZ3), "external SMT-LIB2 solver backend (z3 or cvc5)")
	solverPath := fsFlags.String("solver-path", "", "explicit path to the SMT-LIB2 solver executable")
	vcTimeout := fsFlags.Duration("vc-timeout", 5*time.Second, "per-VC SMT solver timeout (e.g. 5s)")
	gitBase := fsFlags.String("git-base", "", "compare a Git ref snapshot against [<head-path>] (mutually exclusive with <old> <new>)")
	locked := fsFlags.Bool("locked", false, "enforce strict sheer.lock consistency")
	fsFlags.Usage = func() {
		fmt.Fprintln(stderr, "Usage:")
		fmt.Fprintln(stderr, "  sheer diff [flags] <old> <new>")
		fmt.Fprintln(stderr, "  sheer diff [flags] --git-base <ref> [<head-path>]")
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
		fmt.Fprintf(stderr, "sheer diff: %v\n", err)
		return 2
	}
	if *vcTimeout <= 0 {
		fmt.Fprintln(stderr, "sheer diff: --vc-timeout must be positive")
		return 2
	}

	hasGitBase := false
	fsFlags.Visit(func(f *flag.Flag) {
		if f.Name == "git-base" {
			hasGitBase = true
		}
	})

	rest := fsFlags.Args()
	if hasGitBase {
		if strings.TrimSpace(*gitBase) == "" {
			fmt.Fprintln(stderr, "sheer diff: --git-base requires a non-empty Git ref")
			fsFlags.Usage()
			return 2
		}
		if len(rest) > 1 {
			fmt.Fprintln(stderr, "sheer diff: --git-base cannot be combined with two positional arguments")
			fsFlags.Usage()
			return 2
		}
	} else {
		if len(rest) != 2 {
			fmt.Fprintln(stderr, "sheer diff: expected exactly two paths (<old> <new>), or use --git-base <ref> [<head-path>]")
			fsFlags.Usage()
			return 2
		}
	}

	failP0 := *failOnWeaken || *failOnP0
	opts := verify.DiffOptions{
		Solver: verify.SolverConfig{
			Kind:      solverKind,
			Path:      *solverPath,
			VCTimeout: *vcTimeout,
		},
		FailOnP0: failP0,
		FailOnP1: *failOnP1,
		Locked:   *locked,
	}

	ctx := context.Background()
	var (
		rep     *verify.DiffReport
		diffErr error
	)

	if hasGitBase {
		headPath := "."
		if len(rest) == 1 {
			headPath = rest[0]
		}
		repoDir := headPath
		if info, statErr := os.Stat(headPath); statErr == nil && !info.IsDir() {
			repoDir = filepath.Dir(headPath)
		}
		rep, diffErr = verify.RunDiffGitBase(ctx, repoDir, *gitBase, headPath, opts)
	} else {
		rep, diffErr = verify.RunDiffPaths(ctx, rest[0], rest[1], opts)
	}

	if rep != nil {
		if writeErr := writeDiffReport(stdout, rep, *jsonOut); writeErr != nil {
			fmt.Fprintf(stderr, "sheer diff: %v\n", writeErr)
			return 1
		}
	}

	if diffErr != nil {
		printCmdError(stderr, "diff", diffErr)
		return 1
	}

	if failP0 && rep.P0Count > 0 {
		return 1
	}
	if *failOnP1 && (rep.P0Count > 0 || rep.P1Count > 0) {
		return 1
	}
	return 0
}

func writeDiffReport(stdout io.Writer, rep *verify.DiffReport, asJSON bool) error {
	if asJSON {
		data, err := verify.RenderDiffReportJSON(rep)
		if err != nil {
			return err
		}
		_, err = stdout.Write(data)
		return err
	}
	_, err := io.WriteString(stdout, verify.FormatDiffReportText(rep))
	return err
}
