package main

import (
	"context"
	"errors"
	"flag"
	"fmt"
	"io"
	"strings"
	"time"

	"github.com/sheerlang/sheer/internal/pkg"
)

const defaultPkgFetchTimeout = 60 * time.Second

func runLock(args []string, stdout, stderr io.Writer) int {
	fsFlags := flag.NewFlagSet("lock", flag.ContinueOnError)
	fsFlags.SetOutput(stderr)
	fetchTimeout := fsFlags.Duration("fetch-timeout", defaultPkgFetchTimeout, "timeout for git network operations (e.g. 60s)")
	fsFlags.Usage = func() {
		fmt.Fprintln(stderr, "Usage: sheer lock [--fetch-timeout <dur>] [dir]")
		fsFlags.PrintDefaults()
	}

	if err := fsFlags.Parse(args); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			return 0
		}
		return 2
	}

	if *fetchTimeout <= 0 {
		fmt.Fprintln(stderr, "sheer lock: --fetch-timeout must be positive")
		return 2
	}

	rest := fsFlags.Args()
	if len(rest) > 1 {
		fmt.Fprintln(stderr, "sheer lock: expected at most one workspace directory")
		fsFlags.Usage()
		return 2
	}

	dir := "."
	if len(rest) == 1 {
		dir = rest[0]
	}

	ctx, cancel := context.WithTimeout(context.Background(), *fetchTimeout)
	defer cancel()

	ws, err := pkg.LockWorkspace(ctx, dir, pkg.LockOptions{})
	if err != nil {
		printCmdError(stderr, "lock", err)
		return 1
	}

	if ws == nil || ws.LockFile == nil || len(ws.LockFile.Packages) == 0 {
		fmt.Fprintln(stdout, "sheer lock: 0 git dependencies (no sheer.lock needed)")
		return 0
	}

	for _, lp := range ws.LockFile.Packages {
		fmt.Fprintf(stdout, "locked %s %s (%s)\n", lp.Name, formatLockedSource(lp), lp.ContentHash)
	}
	fmt.Fprintf(stdout, "sheer lock: wrote sheer.lock (%d git %s)\n", len(ws.LockFile.Packages), pluralPackage(len(ws.LockFile.Packages)))
	return 0
}

func runFetch(args []string, stdout, stderr io.Writer) int {
	fsFlags := flag.NewFlagSet("fetch", flag.ContinueOnError)
	fsFlags.SetOutput(stderr)
	locked := fsFlags.Bool("locked", false, "verify upstream git tag peels match sheer.lock revisions without mutating sheer.lock")
	gitBase := fsFlags.String("git-base", "", "fetch locked git dependencies required by a historical Git ref snapshot")
	fetchTimeout := fsFlags.Duration("fetch-timeout", defaultPkgFetchTimeout, "timeout for git network operations (e.g. 60s)")
	fsFlags.Usage = func() {
		fmt.Fprintln(stderr, "Usage: sheer fetch [--locked] [--git-base <ref>] [--fetch-timeout <dur>] [dir]")
		fsFlags.PrintDefaults()
	}

	if err := fsFlags.Parse(args); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			return 0
		}
		return 2
	}

	if *fetchTimeout <= 0 {
		fmt.Fprintln(stderr, "sheer fetch: --fetch-timeout must be positive")
		return 2
	}

	hasGitBase := false
	fsFlags.Visit(func(f *flag.Flag) {
		if f.Name == "git-base" {
			hasGitBase = true
		}
	})
	if hasGitBase && strings.TrimSpace(*gitBase) == "" {
		fmt.Fprintln(stderr, "sheer fetch: --git-base requires a non-empty Git ref")
		fsFlags.Usage()
		return 2
	}

	rest := fsFlags.Args()
	if len(rest) > 1 {
		fmt.Fprintln(stderr, "sheer fetch: expected at most one workspace directory")
		fsFlags.Usage()
		return 2
	}

	dir := "."
	if len(rest) == 1 {
		dir = rest[0]
	}

	ctx, cancel := context.WithTimeout(context.Background(), *fetchTimeout)
	defer cancel()

	ws, err := pkg.FetchWorkspace(ctx, dir, pkg.FetchOptions{
		Locked:  *locked,
		GitBase: *gitBase,
	})
	if err != nil {
		printCmdError(stderr, "fetch", err)
		return 1
	}

	scope := ""
	if *gitBase != "" {
		scope = fmt.Sprintf(" (%s)", *gitBase)
	}
	if ws == nil || ws.LockFile == nil || len(ws.LockFile.Packages) == 0 {
		fmt.Fprintf(stdout, "sheer fetch%s: 0 git dependencies\n", scope)
		return 0
	}

	for _, lp := range ws.LockFile.Packages {
		fmt.Fprintf(stdout, "fetched %s %s (%s)\n", lp.Name, formatLockedSource(lp), lp.ContentHash)
	}
	fmt.Fprintf(stdout, "sheer fetch%s: verified %d git %s\n", scope, len(ws.LockFile.Packages), pluralPackage(len(ws.LockFile.Packages)))
	return 0
}

func formatLockedSource(lp pkg.LockedPackage) string {
	revShort := lp.Rev
	if len(revShort) > 12 {
		revShort = revShort[:12]
	}
	if lp.Subdir != "" {
		return fmt.Sprintf("%s@%s#%s", lp.URL, revShort, lp.Subdir)
	}
	return fmt.Sprintf("%s@%s", lp.URL, revShort)
}

func pluralPackage(n int) string {
	if n == 1 {
		return "package"
	}
	return "packages"
}
