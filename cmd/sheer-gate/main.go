package main

import (
	"flag"
	"fmt"
	"os"

	"github.com/sheerlang/sheer/internal/gate"
)

func main() {
	os.Exit(run(os.Args[1:]))
}

func run(args []string) int {
	fs := flag.NewFlagSet("sheer-gate", flag.ContinueOnError)
	root := fs.String("root", ".", "repository root directory")
	if err := fs.Parse(args); err != nil {
		return 2
	}

	sub := "check-all"
	if fs.NArg() > 0 {
		sub = fs.Arg(0)
	}

	var rep gate.Report
	switch sub {
	case "check-all":
		rep = gate.CheckAll(*root)
	case "check-keywords":
		rep.Violations = gate.CheckKeywords(*root)
		rep.Sort()
	case "check-go-purity":
		rep.Violations = gate.CheckGoPurity(*root)
		rep.Sort()
	case "check-sheer-samples":
		rep.Violations = gate.CheckSheerSamples(*root)
		rep.Sort()
	case "check-std-provenance":
		rep.Violations = gate.CheckStdProvenance(*root)
		rep.Sort()
	case "check-host-abi":
		rep.Violations = gate.CheckHostABIParity()
		rep.Sort()
	default:
		fmt.Fprintf(os.Stderr, "unknown subcommand %q (expected: check-all, check-keywords, check-go-purity, check-sheer-samples, check-std-provenance, check-host-abi)\n", sub)
		return 2
	}

	if rep.OK() {
		fmt.Printf("sheer-gate %s: PASS (0 violations)\n", sub)
		return 0
	}

	for _, v := range rep.Violations {
		fmt.Fprintln(os.Stderr, v.String())
	}
	fmt.Fprintf(os.Stderr, "sheer-gate %s: FAIL (%d violation(s))\n", sub, len(rep.Violations))
	return 1
}
