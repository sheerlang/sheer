package main

import (
	"context"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"runtime"
	"strings"

	"github.com/sheerlang/sheer/internal/codegen"
	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/sir"
)

func runBuild(args []string, stdout, stderr io.Writer) int {
	_ = stdout
	fsFlags := flag.NewFlagSet("build", flag.ContinueOnError)
	fsFlags.SetOutput(stderr)
	outputPath := fsFlags.String("o", "", "output binary path")
	emitGoDir := fsFlags.String("emit-go", "", "write standalone Go 1.24+ project into this directory")
	modPath := fsFlags.String("module", "", "module path containing pub fn main()")
	fsFlags.Usage = func() {
		fmt.Fprintln(stderr, "Usage: sheer build [-o <output>] [--emit-go <dir>] [--module <mod.path>] [dir-or-file]")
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
		fmt.Fprintln(stderr, "sheer build: expected at most one directory or file path")
		fsFlags.Usage()
		return 2
	}

	target := "."
	if len(rest) == 1 {
		target = rest[0]
	}

	info, statErr := os.Stat(target)
	if statErr != nil {
		fmt.Fprintf(stderr, "sheer build: %v\n", statErr)
		return 1
	}

	prog, err := loadProgram(target)
	if err != nil {
		fmt.Fprintf(stderr, "sheer build: %v\n", err)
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

	outBin := *outputPath
	if *emitGoDir == "" && outBin == "" {
		outBin = defaultBuildOutputPath(target, info.IsDir(), prog, runtime.GOOS)
	}

	_, err = codegen.Build(context.Background(), prog, codegen.BuildOptions{
		Options: codegen.Options{
			Mode:       codegen.ModeMain,
			MainModule: *modPath,
		},
		OutputPath: outBin,
		EmitGoDir:  *emitGoDir,
	})
	if err != nil {
		fmt.Fprintf(stderr, "sheer build: %v\n", err)
		return 1
	}

	return 0
}

func defaultBuildOutputPath(target string, isDir bool, prog *sir.Program, goos string) string {
	name := ""
	if isDir {
		if prog != nil && prog.Manifest != nil && prog.Manifest.PackageName != "" {
			name = prog.Manifest.PackageName
		}
	} else {
		base := filepath.Base(target)
		if strings.HasSuffix(base, ".sheer") {
			name = strings.TrimSuffix(base, ".sheer")
		}
	}
	if name == "" || name == "." || name == ".." || strings.ContainsAny(name, `/\`) {
		name = codegen.DefaultModuleName
	}
	if goos == "windows" {
		name += ".exe"
	}
	return "./" + name
}
