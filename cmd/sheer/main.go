package main

import (
	"context"
	"errors"
	"flag"
	"fmt"
	"io"
	"io/fs"
	"os"
	"path/filepath"
	"sort"
	"strings"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/interp"
	"github.com/sheerlang/sheer/internal/sir"
)

// Version is the semantic version reported by `sheer version`.
const Version = "0.0.1"

func main() {
	os.Exit(run(os.Args[1:], os.Stdin, os.Stdout, os.Stderr))
}

func run(args []string, stdin io.Reader, stdout, stderr io.Writer) int {
	if len(args) == 0 {
		printUsage(stderr)
		return 2
	}

	switch args[0] {
	case "version", "--version", "-version":
		fmt.Fprintf(stdout, "sheer %s\n", Version)
		return 0
	case "help", "--help", "-help", "-h":
		printUsage(stdout)
		return 0
	case "check":
		return runCheck(args[1:], stdout, stderr)
	case "verify":
		return runVerify(args[1:], stdout, stderr)
	case "diff":
		return runDiff(args[1:], stdout, stderr)
	case "doc":
		return runDoc(args[1:], stdout, stderr)
	case "spec":
		return runSpec(args[1:], stdout, stderr)
	case "build":
		return runBuild(args[1:], stdout, stderr)
	case "run":
		return runRun(args[1:], stdin, stdout, stderr)
	case "test":
		return runTest(args[1:], stdout, stderr)
	case "fmt":
		return runFmt(args[1:], stdin, stdout, stderr)
	case "lint":
		return runLint(args[1:], stdin, stdout, stderr)
	default:
		fmt.Fprintf(stderr, "sheer: unknown command %q\n\n", args[0])
		printUsage(stderr)
		return 2
	}
}

func printUsage(w io.Writer) {
	fmt.Fprint(w, `Usage: sheer <command> [flags] [paths...]

Commands:
  check   Run Phase 2 semantic, type, layer, and effect checks on Sheer code
  verify  Run L2 SMT proof verification and L3 Pure-Go actor model checking
  diff    Run semantic contract, effect, and handler-wiring diff audit
  doc     Generate deterministic protocol-neutral Markdown specification docs
  spec    Emit deterministic SpecGraph JSON (sheer.specgraph/v2)
  build   Compile a Sheer package or file into a standalone Go 1.24+ binary or Go source dir
  run     Execute a Sheer package or file entrypoint (pub fn main())
  test    Run isolated Sheer @test functions
  fmt     Format Sheer (.sheer) source files
  lint    Run CST syntax and lint checks on Sheer (.sheer) source files
  version Print the sheer version
  help    Show this help message
`)
}

type inputTarget struct {
	path    string
	isStdin bool
}

func expandTargets(paths []string, allowDefaultDot bool) ([]inputTarget, error) {
	if len(paths) == 0 {
		if !allowDefaultDot {
			return []inputTarget{{path: "<stdin>", isStdin: true}}, nil
		}
		paths = []string{"."}
	}

	var targets []inputTarget
	for _, p := range paths {
		if p == "-" {
			targets = append(targets, inputTarget{path: "<stdin>", isStdin: true})
			continue
		}

		info, err := os.Stat(p)
		if err != nil {
			return nil, err
		}
		if !info.IsDir() {
			targets = append(targets, inputTarget{path: p})
			continue
		}

		var dirFiles []string
		err = filepath.WalkDir(p, func(path string, d fs.DirEntry, walkErr error) error {
			if walkErr != nil {
				return walkErr
			}
			if d.IsDir() {
				return nil
			}
			if strings.HasSuffix(d.Name(), ".sheer") {
				dirFiles = append(dirFiles, path)
			}
			return nil
		})
		if err != nil {
			return nil, err
		}
		sort.Strings(dirFiles)
		for _, f := range dirFiles {
			targets = append(targets, inputTarget{path: f})
		}
	}
	return targets, nil
}

func runFmt(args []string, stdin io.Reader, stdout, stderr io.Writer) int {
	fsFlags := flag.NewFlagSet("fmt", flag.ContinueOnError)
	fsFlags.SetOutput(stderr)
	check := fsFlags.Bool("check", false, "check whether files are already formatted")
	write := fsFlags.Bool("w", false, "write formatted result back to source files")
	fsFlags.Usage = func() {
		fmt.Fprintln(stderr, "Usage: sheer fmt [--check] [-w] [paths...]")
		fsFlags.PrintDefaults()
	}

	if err := fsFlags.Parse(args); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			return 0
		}
		return 2
	}

	if *write && *check {
		fmt.Fprintln(stderr, "sheer fmt: -w and --check cannot be used together")
		return 2
	}

	paths := fsFlags.Args()
	if *write {
		if len(paths) == 0 {
			fmt.Fprintln(stderr, "sheer fmt: -w cannot be used with stdin; specify file or directory paths")
			return 2
		}
		for _, p := range paths {
			if p == "-" {
				fmt.Fprintln(stderr, "sheer fmt: -w cannot be used with stdin ('-')")
				return 2
			}
		}
	}

	targets, err := expandTargets(paths, false)
	if err != nil {
		fmt.Fprintf(stderr, "sheer fmt: %v\n", err)
		return 1
	}

	var stdinContent string
	var stdinRead bool
	hadError := false
	needsFormat := false

	for _, t := range targets {
		var src string
		var perm fs.FileMode = 0o644

		if t.isStdin {
			if !stdinRead {
				data, readErr := io.ReadAll(stdin)
				if readErr != nil {
					fmt.Fprintf(stderr, "sheer fmt: read stdin: %v\n", readErr)
					hadError = true
					continue
				}
				stdinContent = string(data)
				stdinRead = true
			}
			src = stdinContent
		} else {
			info, statErr := os.Stat(t.path)
			if statErr != nil {
				fmt.Fprintf(stderr, "sheer fmt: %v\n", statErr)
				hadError = true
				continue
			}
			perm = info.Mode().Perm()
			data, readErr := os.ReadFile(t.path)
			if readErr != nil {
				fmt.Fprintf(stderr, "sheer fmt: %v\n", readErr)
				hadError = true
				continue
			}
			src = string(data)
		}

		formatted, diags := cst.FormatSource(t.path, src)
		for _, d := range diags {
			fmt.Fprintln(stderr, d.String())
		}
		if cst.HasErrors(diags) {
			hadError = true
			continue
		}

		if *check {
			if formatted != src {
				fmt.Fprintln(stdout, t.path)
				needsFormat = true
			}
			continue
		}

		if *write {
			if formatted != src {
				if writeErr := os.WriteFile(t.path, []byte(formatted), perm); writeErr != nil {
					fmt.Fprintf(stderr, "sheer fmt: %v\n", writeErr)
					hadError = true
				}
			}
			continue
		}

		fmt.Fprint(stdout, formatted)
	}

	if hadError || needsFormat {
		return 1
	}
	return 0
}

func runLint(args []string, stdin io.Reader, stdout, stderr io.Writer) int {
	_ = stdout
	fsFlags := flag.NewFlagSet("lint", flag.ContinueOnError)
	fsFlags.SetOutput(stderr)
	fsFlags.Usage = func() {
		fmt.Fprintln(stderr, "Usage: sheer lint [paths...]")
		fsFlags.PrintDefaults()
	}

	if err := fsFlags.Parse(args); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			return 0
		}
		return 2
	}

	targets, err := expandTargets(fsFlags.Args(), true)
	if err != nil {
		fmt.Fprintf(stderr, "sheer lint: %v\n", err)
		return 1
	}

	var stdinContent string
	var stdinRead bool
	hadError := false

	for _, t := range targets {
		var src string
		if t.isStdin {
			if !stdinRead {
				data, readErr := io.ReadAll(stdin)
				if readErr != nil {
					fmt.Fprintf(stderr, "sheer lint: read stdin: %v\n", readErr)
					hadError = true
					continue
				}
				stdinContent = string(data)
				stdinRead = true
			}
			src = stdinContent
		} else {
			data, readErr := os.ReadFile(t.path)
			if readErr != nil {
				fmt.Fprintf(stderr, "sheer lint: %v\n", readErr)
				hadError = true
				continue
			}
			src = string(data)
		}

		_, diags := cst.LintSource(t.path, src)
		for _, d := range diags {
			fmt.Fprintln(stderr, d.String())
		}
		if cst.HasErrors(diags) {
			hadError = true
		}
	}

	if hadError {
		return 1
	}
	return 0
}

func runCheck(args []string, stdout, stderr io.Writer) int {
	_ = stdout
	fsFlags := flag.NewFlagSet("check", flag.ContinueOnError)
	fsFlags.SetOutput(stderr)
	fsFlags.Usage = func() {
		fmt.Fprintln(stderr, "Usage: sheer check [dir-or-file]")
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
		fmt.Fprintln(stderr, "sheer check: expected at most one directory or file path")
		fsFlags.Usage()
		return 2
	}

	target := "."
	if len(rest) == 1 {
		target = rest[0]
	}

	prog, err := loadProgram(target)
	if err != nil {
		fmt.Fprintf(stderr, "sheer check: %v\n", err)
		return 1
	}

	for _, d := range prog.Diagnostics {
		fmt.Fprintln(stderr, d.String())
	}
	if cst.HasErrors(prog.Diagnostics) {
		return 1
	}
	return 0
}

func runRun(args []string, stdin io.Reader, stdout, stderr io.Writer) int {
	fsFlags := flag.NewFlagSet("run", flag.ContinueOnError)
	fsFlags.SetOutput(stderr)
	modPath := fsFlags.String("module", "", "module path containing pub fn main()")
	fsFlags.Usage = func() {
		fmt.Fprintln(stderr, "Usage: sheer run [--module <mod.path>] [dir-or-file]")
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
		fmt.Fprintln(stderr, "sheer run: expected at most one directory or file path")
		fsFlags.Usage()
		return 2
	}

	target := "."
	if len(rest) == 1 {
		target = rest[0]
	}

	prog, err := loadProgram(target)
	if err != nil {
		fmt.Fprintf(stderr, "sheer run: %v\n", err)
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

	host := interp.NewHostRuntime(interp.HostConfig{
		AllowOS: true,
		Stdin:   stdin,
		Stdout:  stdout,
		Stderr:  stderr,
	})
	rt, err := interp.New(prog, interp.Options{Host: host})
	if err != nil {
		fmt.Fprintf(stderr, "sheer run: %v\n", err)
		return 1
	}

	val, trap := rt.RunMain(context.Background(), *modPath)
	if trap != nil {
		fmt.Fprintln(stderr, trap.Error())
		return 1
	}

	if ev, ok := val.(*interp.EnumVal); ok && ev != nil && ev.EnumName == "Result" && ev.Variant == "Err" {
		if len(ev.Payload) > 0 && ev.Payload[0] != nil {
			fmt.Fprintf(stderr, "error: %s\n", ev.Payload[0].String())
		} else {
			fmt.Fprintln(stderr, "error: Err()")
		}
		return 1
	}

	return 0
}

func runTest(args []string, stdout, stderr io.Writer) int {
	fsFlags := flag.NewFlagSet("test", flag.ContinueOnError)
	fsFlags.SetOutput(stderr)
	filter := fsFlags.String("filter", "", "run only @test functions whose module.name contains this substring")
	fsFlags.Usage = func() {
		fmt.Fprintln(stderr, "Usage: sheer test [--filter <substr>] [dir-or-file]")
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
		fmt.Fprintln(stderr, "sheer test: expected at most one directory or file path")
		fsFlags.Usage()
		return 2
	}

	target := "."
	if len(rest) == 1 {
		target = rest[0]
	}

	prog, err := loadProgram(target)
	if err != nil {
		fmt.Fprintf(stderr, "sheer test: %v\n", err)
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

	rt, err := interp.New(prog, interp.Options{})
	if err != nil {
		fmt.Fprintf(stderr, "sheer test: %v\n", err)
		return 1
	}

	summary := rt.RunTests(context.Background(), *filter)
	if len(summary.Results) == 0 {
		fmt.Fprintln(stdout, "sheer test: 0 tests found")
		return 0
	}

	for _, res := range summary.Results {
		if res.Passed {
			fmt.Fprintf(stdout, "PASS %s.%s\n", res.Module, res.Name)
		} else {
			fmt.Fprintf(stdout, "FAIL %s.%s: %s\n", res.Module, res.Name, res.Trap.Error())
		}
	}
	fmt.Fprintf(stdout, "sheer test: %d passed, %d failed\n", summary.Passed, summary.Failed)
	if summary.Failed > 0 {
		return 1
	}
	return 0
}

func loadProgram(target string) (*sir.Program, error) {
	info, err := os.Stat(target)
	if err != nil {
		return nil, err
	}
	if info.IsDir() {
		return sir.CheckDir(target, sir.CheckOptions{})
	}
	return checkSingleFile(target)
}

func checkSingleFile(path string) (*sir.Program, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}

	absTarget, err := filepath.Abs(path)
	if err != nil {
		return nil, err
	}

	manifestRoot := findManifestRoot(filepath.Dir(absTarget))
	if manifestRoot == "" {
		return sir.CheckSingleSource(path, string(data), "", sir.IsTestFilePath(path), sir.CheckOptions{}), nil
	}

	manifest, manifestDiags := sir.LoadManifest(manifestRoot)
	if len(manifestDiags) > 0 || manifest == nil {
		prog := sir.NewProgram(manifest)
		prog.Diagnostics = append(prog.Diagnostics, manifestDiags...)
		cst.SortDiagnostics(prog.Diagnostics)
		return prog, nil
	}

	extInputs, err := loadExternalPackages(manifestRoot)
	if err != nil {
		return nil, err
	}

	rel, err := filepath.Rel(manifestRoot, absTarget)
	if err != nil {
		rel = path
	}
	rel = filepath.ToSlash(rel)

	isTest := sir.IsTestFilePath(rel)
	layer := ""
	if manifest.Layered {
		if isTest {
			layer, _ = manifest.ClassifyTestFile(rel)
		} else {
			layer, _ = manifest.ClassifyFile(rel)
		}
	}
	in := &sir.FileInput{
		RelPath:    rel,
		Source:     string(data),
		Layer:      layer,
		IsTestFile: isTest,
	}
	return sir.CheckFiles(manifest, []*sir.FileInput{in}, sir.CheckOptions{
		ExternalInputs: extInputs,
	}), nil
}

func findManifestRoot(startDir string) string {
	dir := filepath.Clean(startDir)
	for {
		candidate := filepath.Join(dir, "sheer.toml")
		if st, err := os.Stat(candidate); err == nil && !st.IsDir() {
			return dir
		}
		parent := filepath.Dir(dir)
		if parent == dir {
			return ""
		}
		dir = parent
	}
}

func loadExternalPackages(root string) ([]*sir.FileInput, error) {
	packagesDir := filepath.Join(root, "packages")
	st, err := os.Stat(packagesDir)
	if err != nil {
		if os.IsNotExist(err) {
			return nil, nil
		}
		return nil, err
	}
	if !st.IsDir() {
		return nil, nil
	}

	var relPaths []string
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
		relPaths = append(relPaths, filepath.ToSlash(rel))
		return nil
	})
	if err != nil {
		return nil, err
	}
	sort.Strings(relPaths)

	inputs := make([]*sir.FileInput, 0, len(relPaths))
	for _, rel := range relPaths {
		absPath := filepath.Join(root, filepath.FromSlash(rel))
		data, readErr := os.ReadFile(absPath)
		if readErr != nil {
			return nil, readErr
		}
		inputs = append(inputs, &sir.FileInput{
			RelPath:    rel,
			Source:     string(data),
			Package:    externalPackageName(rel),
			IsExternal: true,
		})
	}
	return inputs, nil
}

func externalPackageName(rel string) string {
	norm := strings.TrimPrefix(filepath.ToSlash(rel), "./")
	norm = strings.TrimPrefix(norm, "/")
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
