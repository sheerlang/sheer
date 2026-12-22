package codegen_test

import (
	"testing"
)

// Cross-backend (interp + codegen) differential test suite for std.cli.
// Exercises POSIX Utility Syntax Guidelines and GNU getopt conventions:
// long options, short option clustering, attached short option values,
// `--` end-of-options terminator, single `-` stdin positional convention,
// built-in `--help`/`-h` and `--version`/`-V` short-circuiting, strict
// spec validation, repeatability & defaults, deterministic help rendering,
// and all exported query helpers.

func TestM3A_Cli_RealisticBuildSpecAndParsingDiff(t *testing.T) {
	src := `module app.m3a_cli_realistic_diff_test

import std.cli.{
    FlagSpec, OptSpec, PositionalSpec, CliSpec, ParsedArgs,
    validateSpec, parseArgs, renderHelp,
    hasFlag, getOpt, getOptAll, getPositional
}

fn makeSheerBuildSpec() -> CliSpec {
    return CliSpec {
        name: "sheer-build",
        version: "0.0.3",
        summary: "Verify and build Sheer packages deterministically.",
        flags: [
            FlagSpec { long: "verbose", short: "v", help: "Enable verbose diagnostics" },
            FlagSpec { long: "force", short: "f", help: "Rebuild all targets" },
            FlagSpec { long: "locked", short: "", help: "Require sheer.lock to match" },
        ],
        opts: [
            OptSpec {
                long: "output",
                short: "o",
                valueName: "FILE",
                defaultValue: None,
                required: true,
                repeatable: false,
                help: "Output binary path",
            },
            OptSpec {
                long: "format",
                short: "F",
                valueName: "FMT",
                defaultValue: Some("native"),
                required: false,
                repeatable: false,
                help: "Artifact format",
            },
            OptSpec {
                long: "include",
                short: "I",
                valueName: "DIR",
                defaultValue: None,
                required: false,
                repeatable: true,
                help: "Additional search directory",
            },
            OptSpec {
                long: "tag",
                short: "",
                valueName: "",
                defaultValue: Some("dev"),
                required: false,
                repeatable: true,
                help: "Release label",
            },
        ],
        positionals: [
            PositionalSpec { name: "ENTRY", required: true, variadic: false, help: "Entry module path" },
            PositionalSpec { name: "EXTRA", required: false, variadic: true, help: "Additional inputs" },
        ],
    }
}

@test
fn testFullCliSpecLongShortClusteredAndDefaults() {
    let spec = makeSheerBuildSpec()
    assert validateSpec(spec) == Ok(())

    let argv = [
        "-vf",
        "--locked",
        "-oout.bin",
        "-I", "lib/a",
        "-Ilib/b",
        "--include=lib/c",
        "--include=",
        "--tag=rc=1",
        "src/main.sheer",
        "-",
        "extra.sheer",
    ]
    match parseArgs(spec: spec, argv: argv) {
        Ok(p) => {
            assert !p.helpRequested
            assert !p.versionRequested
            assert hasFlag(parsed: p, longName: "verbose")
            assert hasFlag(parsed: p, longName: "force")
            assert hasFlag(parsed: p, longName: "locked")
            assert !hasFlag(parsed: p, longName: "nonexistent")
            assert p.flags.get("verbose") == Some(true)
            assert p.flags.get("force") == Some(true)
            assert p.flags.get("locked") == Some(true)

            assert getOpt(parsed: p, longName: "output") == Some("out.bin")
            assert getOptAll(parsed: p, longName: "output") == ["out.bin"]
            assert getOpt(parsed: p, longName: "format") == Some("native")
            assert getOptAll(parsed: p, longName: "format") == ["native"]
            assert getOpt(parsed: p, longName: "include") == Some("")
            assert getOptAll(parsed: p, longName: "include") == ["lib/a", "lib/b", "lib/c", ""]
            assert getOpt(parsed: p, longName: "tag") == Some("rc=1")
            assert getOptAll(parsed: p, longName: "tag") == ["rc=1"]
            assert getOpt(parsed: p, longName: "missing") == None
            assert getOptAll(parsed: p, longName: "missing") == []

            assert p.positionals == ["src/main.sheer", "-", "extra.sheer"]
            assert getPositional(parsed: p, index: -1) == None
            assert getPositional(parsed: p, index: 0) == Some("src/main.sheer")
            assert getPositional(parsed: p, index: 1) == Some("-")
            assert getPositional(parsed: p, index: 2) == Some("extra.sheer")
            assert getPositional(parsed: p, index: 3) == None
        },
        Err(_) => { assert false },
    }
}

@test
fn testClusteredFlagsWithAttachedAndNextArgShortOpt() {
    let spec = makeSheerBuildSpec()

    match parseArgs(spec: spec, argv: ["-voapp.exe", "--format", "json", "entry.sheer"]) {
        Ok(p) => {
            assert hasFlag(parsed: p, longName: "verbose")
            assert !hasFlag(parsed: p, longName: "force")
            assert !hasFlag(parsed: p, longName: "locked")
            assert getOpt(parsed: p, longName: "output") == Some("app.exe")
            assert getOpt(parsed: p, longName: "format") == Some("json")
            assert getOpt(parsed: p, longName: "tag") == Some("dev")
            assert getOpt(parsed: p, longName: "include") == None
            assert getOptAll(parsed: p, longName: "include") == []
            assert p.positionals == ["entry.sheer"]
        },
        Err(_) => { assert false },
    }

    match parseArgs(spec: spec, argv: ["-vfo", "-", "--format=", "--", "--help", "-v", "-o", "--unknown", "--"]) {
        Ok(p) => {
            assert !p.helpRequested
            assert !p.versionRequested
            assert hasFlag(parsed: p, longName: "verbose")
            assert hasFlag(parsed: p, longName: "force")
            assert getOpt(parsed: p, longName: "output") == Some("-")
            assert getOpt(parsed: p, longName: "format") == Some("")
            assert p.positionals == ["--help", "-v", "-o", "--unknown", "--"]
            assert getPositional(parsed: p, index: 0) == Some("--help")
            assert getPositional(parsed: p, index: 4) == Some("--")
        },
        Err(_) => { assert false },
    }

    match parseArgs(spec: spec, argv: ["-oh", "--verbose", "--verbose", ""]) {
        Ok(p) => {
            assert !p.helpRequested
            assert hasFlag(parsed: p, longName: "verbose")
            assert getOpt(parsed: p, longName: "output") == Some("h")
            assert p.positionals == [""]
            assert getPositional(parsed: p, index: 0) == Some("")
        },
        Err(_) => { assert false },
    }
}

@test
fn testHelpAndVersionShortCircuiting() {
    let spec = makeSheerBuildSpec()

    match parseArgs(spec: spec, argv: ["--help"]) {
        Ok(p) => {
            assert p.helpRequested
            assert !p.versionRequested
            assert !hasFlag(parsed: p, longName: "verbose")
        },
        Err(_) => { assert false },
    }

    match parseArgs(spec: spec, argv: ["-vh"]) {
        Ok(p) => {
            assert p.helpRequested
            assert !p.versionRequested
            assert hasFlag(parsed: p, longName: "verbose")
        },
        Err(_) => { assert false },
    }

    match parseArgs(spec: spec, argv: ["--version"]) {
        Ok(p) => {
            assert !p.helpRequested
            assert p.versionRequested
        },
        Err(_) => { assert false },
    }

    match parseArgs(spec: spec, argv: ["-fV"]) {
        Ok(p) => {
            assert !p.helpRequested
            assert p.versionRequested
            assert hasFlag(parsed: p, longName: "force")
        },
        Err(_) => { assert false },
    }

    let noVerSpec = CliSpec {
        name: "tool",
        version: "",
        summary: "",
        flags: [FlagSpec { long: "quiet", short: "q", help: "Quiet mode" }],
        opts: [],
        positionals: [],
    }
    assert parseArgs(spec: noVerSpec, argv: ["--version"]).isErr()
    assert parseArgs(spec: noVerSpec, argv: ["-V"]).isErr()
    assert parseArgs(spec: noVerSpec, argv: ["-qV"]).isErr()
    match parseArgs(spec: noVerSpec, argv: ["--help"]) {
        Ok(p) => { assert p.helpRequested },
        Err(_) => { assert false },
    }
}
`
	prog := checkSingleTestProg(t, src, "domain", true)
	assertDiffTestProgram(t, prog, nil)
}

func TestM3A_Cli_ValidateSpecAndParseRejectionVectorsDiff(t *testing.T) {
	src := `module app.m3a_cli_rejections_diff_test

import std.cli.{
    FlagSpec, OptSpec, PositionalSpec, CliSpec, ParsedArgs,
    validateSpec, parseArgs,
    hasFlag, getOpt, getOptAll, getPositional
}

fn baseSpec() -> CliSpec {
    return CliSpec {
        name: "demo",
        version: "1.0.0",
        summary: "Demo CLI",
        flags: [FlagSpec { long: "verbose", short: "v", help: "Verbose" }],
        opts: [
            OptSpec {
                long: "out",
                short: "o",
                valueName: "PATH",
                defaultValue: None,
                required: true,
                repeatable: false,
                help: "Output",
            },
        ],
        positionals: [
            PositionalSpec { name: "SRC", required: true, variadic: false, help: "Source" },
            PositionalSpec { name: "DST", required: false, variadic: false, help: "Destination" },
        ],
    }
}

@test
fn testValidateSpecRejectionVectors() {
    assert validateSpec(CliSpec {
        name: "",
        version: "1.0",
        summary: "",
        flags: [],
        opts: [],
        positionals: [],
    }).isErr()

    assert validateSpec(CliSpec {
        name: "a",
        version: "",
        summary: "",
        flags: [FlagSpec { long: "", short: "a", help: "" }],
        opts: [],
        positionals: [],
    }).isErr()

    assert validateSpec(CliSpec {
        name: "a",
        version: "",
        summary: "",
        flags: [FlagSpec { long: "-bad", short: "", help: "" }],
        opts: [],
        positionals: [],
    }).isErr()

    assert validateSpec(CliSpec {
        name: "a",
        version: "",
        summary: "",
        flags: [FlagSpec { long: "_bad", short: "", help: "" }],
        opts: [],
        positionals: [],
    }).isErr()

    assert validateSpec(CliSpec {
        name: "a",
        version: "",
        summary: "",
        flags: [FlagSpec { long: "bad.name", short: "", help: "" }],
        opts: [],
        positionals: [],
    }).isErr()

    assert validateSpec(CliSpec {
        name: "a",
        version: "",
        summary: "",
        flags: [FlagSpec { long: "help", short: "", help: "" }],
        opts: [],
        positionals: [],
    }).isErr()

    assert validateSpec(CliSpec {
        name: "a",
        version: "",
        summary: "",
        flags: [FlagSpec { long: "version", short: "", help: "" }],
        opts: [],
        positionals: [],
    }).isErr()

    assert validateSpec(CliSpec {
        name: "a",
        version: "",
        summary: "",
        flags: [],
        opts: [OptSpec { long: "help", short: "", valueName: "X", defaultValue: None, required: false, repeatable: false, help: "" }],
        positionals: [],
    }).isErr()

    assert validateSpec(CliSpec {
        name: "a",
        version: "",
        summary: "",
        flags: [],
        opts: [OptSpec { long: "version", short: "", valueName: "X", defaultValue: None, required: false, repeatable: false, help: "" }],
        positionals: [],
    }).isErr()

    assert validateSpec(CliSpec {
        name: "a",
        version: "",
        summary: "",
        flags: [
            FlagSpec { long: "dup", short: "a", help: "" },
            FlagSpec { long: "dup", short: "b", help: "" },
        ],
        opts: [],
        positionals: [],
    }).isErr()

    assert validateSpec(CliSpec {
        name: "a",
        version: "",
        summary: "",
        flags: [FlagSpec { long: "same", short: "a", help: "" }],
        opts: [OptSpec { long: "same", short: "b", valueName: "X", defaultValue: None, required: false, repeatable: false, help: "" }],
        positionals: [],
    }).isErr()

    assert validateSpec(CliSpec {
        name: "a",
        version: "",
        summary: "",
        flags: [FlagSpec { long: "ok", short: "ab", help: "" }],
        opts: [],
        positionals: [],
    }).isErr()

    assert validateSpec(CliSpec {
        name: "a",
        version: "",
        summary: "",
        flags: [FlagSpec { long: "ok", short: "-", help: "" }],
        opts: [],
        positionals: [],
    }).isErr()

    assert validateSpec(CliSpec {
        name: "a",
        version: "",
        summary: "",
        flags: [FlagSpec { long: "ok", short: "h", help: "" }],
        opts: [],
        positionals: [],
    }).isErr()

    assert validateSpec(CliSpec {
        name: "a",
        version: "",
        summary: "",
        flags: [FlagSpec { long: "ok", short: "V", help: "" }],
        opts: [],
        positionals: [],
    }).isErr()

    assert validateSpec(CliSpec {
        name: "a",
        version: "",
        summary: "",
        flags: [FlagSpec { long: "one", short: "x", help: "" }],
        opts: [OptSpec { long: "two", short: "x", valueName: "X", defaultValue: None, required: false, repeatable: false, help: "" }],
        positionals: [],
    }).isErr()

    assert validateSpec(CliSpec {
        name: "a",
        version: "",
        summary: "",
        flags: [],
        opts: [OptSpec {
            long: "conflict",
            short: "c",
            valueName: "X",
            defaultValue: Some("d"),
            required: true,
            repeatable: false,
            help: "",
        }],
        positionals: [],
    }).isErr()

    assert validateSpec(CliSpec {
        name: "a",
        version: "",
        summary: "",
        flags: [],
        opts: [],
        positionals: [PositionalSpec { name: "", required: true, variadic: false, help: "" }],
    }).isErr()

    assert validateSpec(CliSpec {
        name: "a",
        version: "",
        summary: "",
        flags: [],
        opts: [],
        positionals: [
            PositionalSpec { name: "FILE", required: true, variadic: false, help: "" },
            PositionalSpec { name: "FILE", required: false, variadic: false, help: "" },
        ],
    }).isErr()

    assert validateSpec(CliSpec {
        name: "a",
        version: "",
        summary: "",
        flags: [],
        opts: [],
        positionals: [
            PositionalSpec { name: "OPT", required: false, variadic: false, help: "" },
            PositionalSpec { name: "REQ", required: true, variadic: false, help: "" },
        ],
    }).isErr()

    assert validateSpec(CliSpec {
        name: "a",
        version: "",
        summary: "",
        flags: [],
        opts: [],
        positionals: [
            PositionalSpec { name: "MANY", required: false, variadic: true, help: "" },
            PositionalSpec { name: "AFTER", required: false, variadic: false, help: "" },
        ],
    }).isErr()

    assert validateSpec(CliSpec {
        name: "a",
        version: "",
        summary: "",
        flags: [],
        opts: [],
        positionals: [
            PositionalSpec { name: "M1", required: false, variadic: true, help: "" },
            PositionalSpec { name: "M2", required: false, variadic: true, help: "" },
        ],
    }).isErr()

    let badSpec = CliSpec {
        name: "",
        version: "1.0",
        summary: "",
        flags: [],
        opts: [],
        positionals: [],
    }
    assert parseArgs(spec: badSpec, argv: ["--help"]).isErr()
}

@test
fn testParseArgsRejectionVectors() {
    let spec = baseSpec()

    assert parseArgs(spec: spec, argv: ["--unknown", "-o", "x", "s"]).isErr()
    assert parseArgs(spec: spec, argv: ["--日本語", "-o", "x", "s"]).isErr()
    assert parseArgs(spec: spec, argv: ["-z", "-o", "x", "s"]).isErr()
    assert parseArgs(spec: spec, argv: ["-vz", "-o", "x", "s"]).isErr()
    assert parseArgs(spec: spec, argv: ["-é", "-o", "x", "s"]).isErr()

    assert parseArgs(spec: spec, argv: ["--verbose=1", "-o", "x", "s"]).isErr()
    assert parseArgs(spec: spec, argv: ["--verbose=", "-o", "x", "s"]).isErr()
    assert parseArgs(spec: spec, argv: ["--help=1"]).isErr()
    assert parseArgs(spec: spec, argv: ["--version=1"]).isErr()

    assert parseArgs(spec: spec, argv: ["--out"]).isErr()
    assert parseArgs(spec: spec, argv: ["-o"]).isErr()
    assert parseArgs(spec: spec, argv: ["-vo"]).isErr()

    assert parseArgs(spec: spec, argv: ["--out", "a", "--out", "b", "s"]).isErr()
    assert parseArgs(spec: spec, argv: ["-o", "a", "--out=b", "s"]).isErr()
    assert parseArgs(spec: spec, argv: ["-oa", "-ob", "s"]).isErr()

    assert parseArgs(spec: spec, argv: ["s"]).isErr()
    assert parseArgs(spec: spec, argv: ["-o", "a"]).isErr()
    assert parseArgs(spec: spec, argv: ["-o", "a", "s", "d", "extra"]).isErr()

    match parseArgs(spec: spec, argv: ["-o", "a", "s", "d"]) {
        Ok(p) => {
            assert !hasFlag(parsed: p, longName: "verbose")
            assert getOpt(parsed: p, longName: "out") == Some("a")
            assert getOptAll(parsed: p, longName: "out") == ["a"]
            assert getPositional(parsed: p, index: 0) == Some("s")
            assert getPositional(parsed: p, index: 1) == Some("d")
            assert getPositional(parsed: p, index: 2) == None
        },
        Err(_) => { assert false },
    }

    let reqVariadic = CliSpec {
        name: "cat",
        version: "",
        summary: "",
        flags: [],
        opts: [],
        positionals: [PositionalSpec { name: "FILES", required: true, variadic: true, help: "Input files" }],
    }
    assert parseArgs(spec: reqVariadic, argv: []).isErr()
    match parseArgs(spec: reqVariadic, argv: ["a.txt", "b.txt"]) {
        Ok(p) => {
            assert p.positionals == ["a.txt", "b.txt"]
        },
        Err(_) => { assert false },
    }
}
`
	prog := checkSingleTestProg(t, src, "domain", true)
	assertDiffTestProgram(t, prog, nil)
}

func TestM3A_Cli_RenderHelpDeterministicExactDiff(t *testing.T) {
	src := `module app.m3a_cli_render_help_diff_test

import std.cli.{
    FlagSpec, OptSpec, PositionalSpec, CliSpec,
    validateSpec, renderHelp
}

@test
fn testRenderHelpFullSpecExactDeterministicOutput() {
    let spec = CliSpec {
        name: "sheer-tool",
        version: "0.0.3",
        summary: "Deterministic Sheer CLI utility.",
        flags: [
            FlagSpec { long: "verbose", short: "v", help: "Enable verbose output" },
            FlagSpec { long: "strict", short: "", help: "Fail on warnings" },
        ],
        opts: [
            OptSpec {
                long: "output",
                short: "o",
                valueName: "FILE",
                defaultValue: None,
                required: true,
                repeatable: false,
                help: "Write output to path",
            },
            OptSpec {
                long: "include",
                short: "I",
                valueName: "DIR",
                defaultValue: None,
                required: false,
                repeatable: true,
                help: "Search directory",
            },
            OptSpec {
                long: "mode",
                short: "",
                valueName: "",
                defaultValue: Some("fast"),
                required: false,
                repeatable: false,
                help: "Execution mode",
            },
        ],
        positionals: [
            PositionalSpec { name: "INPUT", required: true, variadic: false, help: "Primary input" },
            PositionalSpec { name: "EXTRAS", required: false, variadic: true, help: "Extra files" },
        ],
    }
    assert validateSpec(spec) == Ok(())

    let expected =
        "sheer-tool 0.0.3\nDeterministic Sheer CLI utility.\n\nUsage: sheer-tool [OPTIONS] <INPUT> [EXTRAS]...\n\nArguments:\n  <INPUT>      Primary input\n  [EXTRAS]...  Extra files\n\nOptions:\n  -v, --verbose        Enable verbose output\n      --strict         Fail on warnings\n  -o, --output <FILE>  Write output to path [required]\n  -I, --include <DIR>  Search directory [repeatable]\n      --mode <VALUE>   Execution mode [default: fast]\n  -h, --help           Print help\n  -V, --version        Print version\n"
    let rendered = renderHelp(spec)
    assert rendered == expected
    assert renderHelp(spec) == rendered
}

@test
fn testRenderHelpMinimalAndRequiredVariadic() {
    let minimal = CliSpec {
        name: "ping",
        version: "",
        summary: "",
        flags: [],
        opts: [],
        positionals: [],
    }
    assert validateSpec(minimal) == Ok(())
    let expectedMinimal = "ping\n\nUsage: ping [OPTIONS]\n\nOptions:\n  -h, --help  Print help\n"
    assert renderHelp(minimal) == expectedMinimal

    let reqVar = CliSpec {
        name: "sum",
        version: "1.0",
        summary: "",
        flags: [],
        opts: [],
        positionals: [
            PositionalSpec { name: "NUMS", required: true, variadic: true, help: "Numbers to add" },
        ],
    }
    assert validateSpec(reqVar) == Ok(())
    let expectedReqVar =
        "sum 1.0\n\nUsage: sum [OPTIONS] <NUMS>...\n\nArguments:\n  <NUMS>...  Numbers to add\n\nOptions:\n  -h, --help     Print help\n  -V, --version  Print version\n"
    assert renderHelp(reqVar) == expectedReqVar
}
`
	prog := checkSingleTestProg(t, src, "domain", true)
	assertDiffTestProgram(t, prog, nil)
}
