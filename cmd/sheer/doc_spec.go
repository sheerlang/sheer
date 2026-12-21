package main

import (
	"bytes"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"path/filepath"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/spec"
)

func runDoc(args []string, stdout, stderr io.Writer) int {
	return runDocOrSpec("doc", false, args, stdout, stderr)
}

func runSpec(args []string, stdout, stderr io.Writer) int {
	return runDocOrSpec("spec", true, args, stdout, stderr)
}

func runDocOrSpec(cmdName string, asJSON bool, args []string, stdout, stderr io.Writer) int {
	fsFlags := flag.NewFlagSet(cmdName, flag.ContinueOnError)
	fsFlags.SetOutput(stderr)
	outPath := fsFlags.String("out", "", "write generated specification output to this file instead of stdout")
	includeTests := fsFlags.Bool("include-tests", false, "include *_test.sheer modules in generated specification")
	fsFlags.Usage = func() {
		fmt.Fprintf(stderr, "Usage: sheer %s [--out <file>] [--include-tests] [dir-or-file]\n", cmdName)
		fsFlags.PrintDefaults()
	}

	if err := fsFlags.Parse(args); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			return 0
		}
		return 2
	}

	rest := fsFlags.Args()
	if len(rest) > 1 {
		fmt.Fprintf(stderr, "sheer %s: expected at most one directory or file path\n", cmdName)
		fsFlags.Usage()
		return 2
	}

	target := "."
	if len(rest) == 1 {
		target = rest[0]
	}

	prog, err := loadProgram(target)
	if err != nil {
		fmt.Fprintf(stderr, "sheer %s: %v\n", cmdName, err)
		return 1
	}

	if cst.HasErrors(prog.Diagnostics) {
		for _, d := range prog.Diagnostics {
			if d.Severity == cst.SeverityError {
				fmt.Fprintln(stderr, d.String())
			}
		}
		return 1
	}

	graph, diags := spec.Extract(prog, spec.ExtractOptions{
		IncludeTests: *includeTests,
	})
	for _, d := range diags {
		fmt.Fprintln(stderr, d.String())
	}
	if cst.HasErrors(diags) {
		// Fail closed: do NOT write partial output to stdout or --out.
		return 1
	}

	var outBytes []byte
	if asJSON {
		outBytes, err = spec.RenderJSON(graph)
		if err != nil {
			fmt.Fprintf(stderr, "sheer %s: %v\n", cmdName, err)
			return 1
		}
	} else {
		outBytes = []byte(spec.RenderMarkdown(graph))
	}
	outBytes = normalizeLFBytes(outBytes)

	if *outPath == "" {
		if _, err := stdout.Write(outBytes); err != nil {
			fmt.Fprintf(stderr, "sheer %s: %v\n", cmdName, err)
			return 1
		}
		return 0
	}

	dir := filepath.Dir(*outPath)
	if dir != "" && dir != "." {
		if err := os.MkdirAll(dir, 0o755); err != nil {
			fmt.Fprintf(stderr, "sheer %s: create output directory %q: %v\n", cmdName, dir, err)
			return 1
		}
	}
	if err := os.WriteFile(*outPath, outBytes, 0o644); err != nil {
		fmt.Fprintf(stderr, "sheer %s: write %q: %v\n", cmdName, *outPath, err)
		return 1
	}
	return 0
}

func normalizeLFBytes(b []byte) []byte {
	b = bytes.ReplaceAll(b, []byte("\r\n"), []byte("\n"))
	b = bytes.ReplaceAll(b, []byte("\r"), []byte("\n"))
	return b
}
