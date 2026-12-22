package codegen_test

import (
	"bytes"
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"

	"github.com/sheerlang/sheer/internal/codegen"
	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/gate"
	"github.com/sheerlang/sheer/internal/sir"
)

func exeName(base string) string {
	if runtime.GOOS == "windows" {
		return base + ".exe"
	}
	return base
}

func checkSingleTestProg(t *testing.T, src string, layer string, isTest bool) *sir.Program {
	t.Helper()
	filePath := "app/main.sheer"
	if isTest {
		filePath = "app/main_test.sheer"
	}
	prog := sir.CheckSingleSource(filePath, src, layer, isTest, sir.CheckOptions{})
	if cst.HasErrors(prog.Diagnostics) {
		var msgs []string
		for _, d := range prog.Diagnostics {
			msgs = append(msgs, d.String())
		}
		t.Fatalf("SIR check failed:\n%s", strings.Join(msgs, "\n"))
	}
	return prog
}

func assertGeneratedOutputPureAndDeterministic(t *testing.T, prog *sir.Program, opts codegen.Options) *codegen.Output {
	t.Helper()
	out1, err := codegen.Generate(prog, opts)
	if err != nil {
		t.Fatalf("Generate run 1 failed: %v", err)
	}
	out2, err := codegen.Generate(prog, opts)
	if err != nil {
		t.Fatalf("Generate run 2 failed: %v", err)
	}
	if len(out1.Files) != len(out2.Files) {
		t.Fatalf("file count mismatch: %d vs %d", len(out1.Files), len(out2.Files))
	}
	for i := range out1.Files {
		f1, f2 := out1.Files[i], out2.Files[i]
		if f1.Name != f2.Name {
			t.Fatalf("filename mismatch at %d: %q vs %q", i, f1.Name, f2.Name)
		}
		if !bytes.Equal(f1.Content, f2.Content) {
			t.Fatalf("non-deterministic output for %s", f1.Name)
		}
		if bytes.Contains(f1.Content, []byte("\r")) {
			t.Fatalf("file %s contains CR bytes; must be LF-only", f1.Name)
		}
		if strings.HasSuffix(f1.Name, ".go") {
			if vs := gate.CheckGoFile("internal/codegen/"+f1.Name, f1.Content); len(vs) > 0 {
				t.Fatalf("gate purity violations in emitted %s: %+v", f1.Name, vs)
			}
		}
	}
	return out1
}

func buildAndRun(t *testing.T, prog *sir.Program, opts codegen.Options, args []string, extraEnv []string) (stdout, stderr string, exitCode int) {
	t.Helper()
	assertGeneratedOutputPureAndDeterministic(t, prog, opts)

	binDir := t.TempDir()
	binPath := filepath.Join(binDir, exeName("sheer_bin"))
	emitDir := filepath.Join(binDir, "src")

	_, err := codegen.Build(context.Background(), prog, codegen.BuildOptions{
		Options:    opts,
		OutputPath: binPath,
		EmitGoDir:  emitDir,
	})
	if err != nil {
		t.Fatalf("codegen.Build failed: %v", err)
	}

	cmd := exec.Command(binPath, args...)
	if len(extraEnv) > 0 {
		cmd.Env = append(os.Environ(), extraEnv...)
	}
	var outBuf, errBuf bytes.Buffer
	cmd.Stdout = &outBuf
	cmd.Stderr = &errBuf
	runErr := cmd.Run()
	if runErr != nil {
		if ee, ok := runErr.(*exec.ExitError); ok {
			exitCode = ee.ExitCode()
		} else {
			t.Fatalf("failed to execute built binary: %v", runErr)
		}
	}
	return outBuf.String(), errBuf.String(), exitCode
}

// -----------------------------------------------------------------------------
// 1. Repo Examples: Determinism, ModeMain (14_hello_cli), ModeTest (13_unit_tests)
// -----------------------------------------------------------------------------

func TestCodegen_RepoExamples_HelloCLIAndUnitTests(t *testing.T) {
	repoRoot := filepath.Join("..", "..")

	t.Run("14_hello_cli_ModeMain", func(t *testing.T) {
		path := filepath.Join(repoRoot, "examples", "service", "14_hello_cli.sheer")
		data, err := os.ReadFile(path)
		if err != nil {
			t.Fatalf("read %s: %v", path, err)
		}
		prog := sir.CheckSingleSource(path, string(data), "", false, sir.CheckOptions{})
		if cst.HasErrors(prog.Diagnostics) {
			t.Fatalf("SIR errors: %+v", prog.Diagnostics)
		}

		stdout, stderr, code := buildAndRun(t, prog, codegen.Options{Mode: codegen.ModeMain}, nil, []string{"SHEER_USER=Antigravity"})
		if code != 0 || stderr != "" {
			t.Fatalf("expected exit 0 / empty stderr, got code=%d stderr=%q stdout=%q", code, stderr, stdout)
		}
		if strings.TrimSpace(stdout) != "Hello, Antigravity!" {
			t.Fatalf("stdout = %q, want %q", strings.TrimSpace(stdout), "Hello, Antigravity!")
		}
	})

	t.Run("13_unit_tests_mocking_ModeTest", func(t *testing.T) {
		path := filepath.Join(repoRoot, "examples", "workflow", "13_unit_tests_mocking_test.sheer")
		data, err := os.ReadFile(path)
		if err != nil {
			t.Fatalf("read %s: %v", path, err)
		}
		prog := sir.CheckSingleSource(path, string(data), "", true, sir.CheckOptions{})
		if cst.HasErrors(prog.Diagnostics) {
			t.Fatalf("SIR errors: %+v", prog.Diagnostics)
		}

		stdout, stderr, code := buildAndRun(t, prog, codegen.Options{Mode: codegen.ModeTest}, nil, nil)
		if code != 0 || stderr != "" {
			t.Fatalf("expected exit 0, got code=%d stderr=%q stdout=%q", code, stderr, stdout)
		}
		if !strings.Contains(stdout, "PASS examples.workflow.unit_tests_mocking_test.testFixedClockCheckout") ||
			!strings.Contains(stdout, "PASS examples.workflow.unit_tests_mocking_test.testStatefulFakeClockCheckout") ||
			!strings.Contains(stdout, "sheer test: 2 passed, 0 failed") {
			t.Fatalf("unexpected test runner output:\n%s", stdout)
		}

		stdoutF, _, codeF := buildAndRun(t, prog, codegen.Options{Mode: codegen.ModeTest}, []string{"--filter", "FixedClock"}, nil)
		if codeF != 0 || !strings.Contains(stdoutF, "sheer test: 1 passed, 0 failed") {
			t.Fatalf("filtered test output unexpected (code=%d):\n%s", codeF, stdoutF)
		}
	})

	t.Run("AllDomainAndWorkflowExamples_GenerateAndCompile", func(t *testing.T) {
		exampleFiles := []struct {
			rel   string
			layer string
		}{
			{"examples/domain/01_types_and_methods.sheer", ""},
			{"examples/domain/02_collections_and_mvs.sheer", ""},
			{"examples/domain/03_generics_and_interface.sheer", ""},
			{"examples/domain/04_contracts_and_loops.sheer", ""},
			{"examples/domain/05_contextual_identifiers.sheer", ""},
			{"examples/domain/06_sensitive_and_doc.sheer", ""},
			{"examples/workflow/07_effects_and_idempotent.sheer", ""},
			{"examples/workflow/08_multi_instance_migration.sheer", ""},
			{"examples/workflow/09_tx_derivation_and_sealed.sheer", ""},
			{"examples/workflow/10_row_polymorphism_retry.sheer", ""},
			{"examples/workflow/11_actor_stock_ledger.sheer", ""},
			{"examples/workflow/12_structured_concurrency.sheer", ""},
		}
		for _, ef := range exampleFiles {
			t.Run(ef.rel, func(t *testing.T) {
				full := filepath.Join(repoRoot, filepath.FromSlash(ef.rel))
				data, err := os.ReadFile(full)
				if err != nil {
					t.Fatalf("read %s: %v", full, err)
				}
				prog := sir.CheckSingleSource(full, string(data), ef.layer, false, sir.CheckOptions{})
				if cst.HasErrors(prog.Diagnostics) {
					t.Fatalf("SIR errors in %s: %+v", ef.rel, prog.Diagnostics)
				}
				_, _, code := buildAndRun(t, prog, codegen.Options{Mode: codegen.ModeTest}, nil, nil)
				if code != 0 {
					t.Fatalf("ModeTest binary for %s exited with %d", ef.rel, code)
				}
			})
		}
	})
}

// -----------------------------------------------------------------------------
// 2. Pure Domain: Arithmetic, Checked Traps, IEEE-754 Float64, ADTs, Interfaces,
//    Refined Types, Topological Consts, Contracts + Lazy old(), Loops, MVS CoW
// -----------------------------------------------------------------------------

func TestCodegen_DomainSemanticsAndTraps(t *testing.T) {
	t.Run("Arithmetic_Float64_ADTs_Interfaces_Consts_Contracts_Loops_MVS", func(t *testing.T) {
		src := `module app

import std.os.io.{Stdio}

const DERIVED: Int32 = BASE + 1
const BASE: Int32 = 41

type Positive(Int32) where value > 0

enum Tree<T> {
    Leaf(T),
    Node(List<Tree<T>>),
}

interface Tag {
    fn tag(self) -> String
}

interface Show {
    fn show(self) -> String
}

struct Item {
    pub id: Int32,
    pub label: String,
}

impl Tag for Item {
    fn tag(self) -> String { return "item" }
}

impl Show for Item {
    fn show(self) -> String { return "${self.label}#${self.id}" }
}

fn showAndTag<T: Tag + Show>(x: T) -> String {
    let t = x.tag()
    let s = x.show()
    return "${t}:${s}"
}

fn forward<U: Ord + Tag + Show>(u: U) -> String {
    return showAndTag(u)
}

fn safeAvg(sum: Int32, n: Int32) -> Int32
    requires n >= 0
    ensures n == 0 || old(sum / n) >= 0
{
    if n == 0 {
        return 0
    }
    return sum / n
}

fn bump(mut x: Int32, delta: Int32) -> Int32
    ensures x == old(x) + delta && result == x
{
    x += delta
    return x
}

fn sumRange(limit: Int32) -> Int32
    requires limit >= 0
    ensures result >= 0
{
    let mut acc = 0
    for i in 0..<limit
        invariant acc >= 0 && i >= 0 && i <= limit
        decreases limit - i
    {
        acc += i
    }
    return acc
}

pub fn main()
    effects { Stdio }
{
    let min32: Int32 = -2147483648
    assert DERIVED == 42
    assert min32 < 0

    let sumF = 0.1 + 0.2
    let nz = -0.0
    let posInf = 1.0 / 0.0
    let negInf = 1.0 / nz
    assert posInf > 0.0
    assert negInf < 0.0
    let a = 1.0000000000000002
    let b = 1.0000000000000002
    let c = -1.0000000000000004
    let noFma = a * b + c
    assert noFma == 0.0

    let t1: Tree<Int32> = Tree.Node([Tree.Leaf(1), Tree.Leaf(2)])
    let t2: Tree<Int32> = Tree.Node([Tree.Leaf(1), Tree.Leaf(2)])
    let t3: Tree<Int32> = Tree.Node([Tree.Leaf(1), Tree.Leaf(3)])
    assert t1 == t2
    assert t1 != t3
    let ts = "${t1}"

    let it = Item { id: 7, label: "ok" }
    let tagged = forward(it)
    assert tagged == "item:ok#7"

    let okPos = Positive.from(9)
    let badPos = Positive.from(0)
    assert match okPos { Ok(p) => p.value() == 9, Err(_) => false }
    assert match badPos { Ok(_) => false, Err(_) => true }

    assert safeAvg(sum: 10, n: 0) == 0
    assert safeAvg(sum: 10, n: 2) == 5

    let mut xs: List<Int32> = [1, 2, 3]
    let snap = xs
    xs.push(4)
    xs[0] = 99
    let wantSnap: List<Int32> = [1, 2, 3]
    let wantXs: List<Int32> = [99, 2, 3, 4]
    assert snap == wantSnap
    assert xs == wantXs
    let mut counter = 10
    let after = bump(x: mut counter, delta: 5)
    assert counter == 15 && after == 15

    let total = sumRange(5)
    assert total == 10
    assert forall k in 0..<4 => k * k >= 0
    assert exists k in xs => k == 99

    Stdio.println("OK:${DERIVED}:${sumF}:${ts}:${tagged}:${total}")
}
`
		prog := checkSingleTestProg(t, src, "", false)
		stdout, stderr, code := buildAndRun(t, prog, codegen.Options{Mode: codegen.ModeMain}, nil, nil)
		if code != 0 || stderr != "" {
			t.Fatalf("failed: code=%d stderr=%q stdout=%q", code, stderr, stdout)
		}
		want := "OK:42:0.30000000000000004:Node([Leaf(1), Leaf(2)]):item:ok#7:10"
		if strings.TrimSpace(stdout) != want {
			t.Fatalf("stdout = %q, want %q", strings.TrimSpace(stdout), want)
		}
	})

	t.Run("CheckedOverflowTrap", func(t *testing.T) {
		src := `module app
pub fn main() {
    let x: Int32 = 2147483647
    let _ = x + 1
}
`
		prog := checkSingleTestProg(t, src, "", false)
		_, stderr, code := buildAndRun(t, prog, codegen.Options{Mode: codegen.ModeMain}, nil, nil)
		if code == 0 || !strings.Contains(stderr, "SHR-TRAP-OVERFLOW") {
			t.Fatalf("expected SHR-TRAP-OVERFLOW exit != 0, got code=%d stderr=%q", code, stderr)
		}
	})

	t.Run("DivZeroTrap", func(t *testing.T) {
		src := `module app
pub fn main() {
    let z: Int32 = 0
    let _ = 10 / z
}
`
		prog := checkSingleTestProg(t, src, "", false)
		_, stderr, code := buildAndRun(t, prog, codegen.Options{Mode: codegen.ModeMain}, nil, nil)
		if code == 0 || !strings.Contains(stderr, "SHR-TRAP-DIVZERO") {
			t.Fatalf("expected SHR-TRAP-DIVZERO exit != 0, got code=%d stderr=%q", code, stderr)
		}
	})

	t.Run("MainResultErrExitsNonZero", func(t *testing.T) {
		src := `module app
pub fn main() -> Result<Unit, String> {
    return Err("bad config")
}
`
		prog := checkSingleTestProg(t, src, "", false)
		_, stderr, code := buildAndRun(t, prog, codegen.Options{Mode: codegen.ModeMain}, nil, nil)
		if code != 1 || strings.TrimSpace(stderr) != "error: bad config" {
			t.Fatalf("expected exit 1 + 'error: bad config', got code=%d stderr=%q", code, stderr)
		}
	})

	t.Run("TestResultErrFailsWithRuntimeTrap", func(t *testing.T) {
		src := `module app_test
@test
fn testReturnsErr() -> Result<Unit, String> {
    return Err("boom")
}
`
		prog := checkSingleTestProg(t, src, "", true)
		stdout, _, code := buildAndRun(t, prog, codegen.Options{Mode: codegen.ModeTest}, nil, nil)
		if code != 1 || !strings.Contains(stdout, "FAIL app_test.testReturnsErr") || !strings.Contains(stdout, "SHR-TRAP-RUNTIME") {
			t.Fatalf("expected FAIL + SHR-TRAP-RUNTIME, got code=%d stdout=%q", code, stdout)
		}
	})
}

// -----------------------------------------------------------------------------
// 3. Effects: Tunneling, Widening, Growing-Row SCC (B5), Op-Level <effects R>
//    (P0-4 & B3), Mode B & Derived Handles (Form-A + Form-B)
// -----------------------------------------------------------------------------

func TestCodegen_EffectsRowPolyWideningSCCAndDerivedHandles(t *testing.T) {
	src := `module app_test

effect Who {
    fn id() -> Int32
}

effect Log {
    fn write(msg: String)
}

effect Wrap {
    fn wrapOp<effects R>(f: fn() -> Int32 effects { R }) -> Int32 effects { R }
}

effect OpRunner {
    fn runOp<effects R>(f: fn() -> Int32 effects { R }) -> Int32 effects { R }
}

effect Db {
    fn beginTx() -> Result<Db, String>
    fn query() -> Int32
}

struct ConstWho { val: Int32 }
impl Who for ConstWho {
    fn id(self) -> Int32 { return self.val }
}

actor LogSink() {
    state entries: List<String> = []
    @exclusive pub fn items(self) -> List<String> { return self.entries }
}
impl Log for LogSink effects { stateful } {
    @exclusive fn write(self, msg: String) {
        self.entries.push(msg)
    }
}

struct LoggingWrap { tag: String }
impl Wrap for LoggingWrap effects { Log } {
    fn wrapOp<effects E>(self, f: fn() -> Int32 effects { E }) -> Int32 effects { Log, E } {
        Log.write("${self.tag}:before")
        let v = f()
        Log.write("${self.tag}:after:${v}")
        return v + 100
    }
}

struct ShadowRunner {}
impl OpRunner for ShadowRunner {
    fn runOp<effects R>(self, f: fn() -> Int32 effects { R }) -> Int32 effects { R } {
        return with { Who: ConstWho { val: 888 } } {
            f()
        }
    }
}

struct MemTx { ans: Int32 }
impl Db for MemTx {
    fn beginTx(self) -> Result<MemTx, String> { return Ok(self) }
    fn query(self) -> Int32 { return self.ans }
}

struct MemPool { seed: Int32 }
impl Db for MemPool {
    fn beginTx(self) -> Result<MemTx, String> { return Ok(MemTx { ans: self.seed * 10 }) }
    fn query(self) -> Int32 { return self.seed }
}

struct FormAPool { seed: Int32 }
impl Db for FormAPool {
    fn beginTx(self) -> Result<Db, String> {
        let tx = MemTx { ans: self.seed * 20 }
        return Ok(tx)
    }
    fn query(self) -> Int32 { return self.seed }
}

fn readViaModeB(d: Db) -> Int32 effects { uses(d) } {
    return d.query()
}

fn runWithShadow<effects E>(op: fn() -> Int32 effects { E }) -> Int32 effects { E } {
    return with { Who: ConstWho { val: 999 } } {
        op()
    }
}

fn widenListAndOption<effects E>(op: fn() -> Int32 effects { E }) -> Int32 effects { Who, E } {
    let fns: List<fn() -> Int32 effects { Who, E }> = [op, () => Who.id()]
    let opt: Option<fn() -> Int32 effects { Who, E }> = Some(op)
    let first = fns[0]
    let second = fns[1]
    let third = match opt {
        Some(f) => f(),
        None => 0,
    }
    return first() + second() + third
}

fn widenTask<effects E>(op: fn() -> Int32 effects { E }) -> Int32 effects { Who, E, suspends } {
    return task scope {
        let t: Task<fn() -> Int32 effects { Who, E }> = spawn { op }
        let f = t.await
        f()
    }
}

struct BoxFn<T> { pub f: T }

fn wrapBoth<effects E>(op: fn() -> Int32 effects { E }) -> BoxFn<fn() -> Int32 effects { Who, E }> {
    return BoxFn {
        f: () => {
            let w = Who.id()
            return w + op()
        }
    }
}

fn rec<effects E>(op: fn() -> Int32 effects { E }, n: Int32) -> Int32 effects { Who, E } {
    if n == 0 {
        return op()
    }
    let b = wrapBoth(op)
    return rec(op: b.f, n: n - 1)
}

@test
fn testTunnelingWideningAndOpLevelRowPoly() {
    let sink = LogSink()
    let got = with { Who: ConstWho { val: 7 }, Log: sink } {
        let tunneled = runWithShadow(() => Who.id())
        assert tunneled == 7

        let widened = widenListAndOption(() => 5)
        assert widened == 17

        let fromTask = widenTask(() => 11).await
        assert fromTask == 11

        let wrapped = with { Wrap: LoggingWrap { tag: "W" } } {
            Wrap.wrapOp(() => Who.id() + 5)
        }
        assert wrapped == 112

        let ran = with { OpRunner: ShadowRunner {} } {
            OpRunner.runOp(() => Who.id())
        }
        assert ran == 7
        wrapped
    }
    assert got == 112
    assert sink.items() == ["W:before", "W:after:12"]
}

@test
fn testGrowingRowSCC() {
    let sum = with { Who: ConstWho { val: 3 } } {
        rec(op: () => 10, n: 4)
    }
    assert sum == 22
}

@test
fn testModeBAndDerivedTxHandlesFormAAndFormB() -> Result<Unit, String> {
    let pool = MemPool { seed: 6 }
    assert readViaModeB(pool) == 6
    let resB = with { Db: pool } {
        let tx = Db.beginTx()?
        let a = tx.query()
        let b = readViaModeB(tx)
        let c = with { Db: tx } { Db.query() }
        Ok(a + b + c)
    }?
    assert resB == 180

    let poolA = FormAPool { seed: 4 }
    let resA = with { Db: poolA } {
        let tx = Db.beginTx()?
        Ok(tx.query())
    }?
    assert resA == 80
    return Ok(())
}
`
	prog := checkSingleTestProg(t, src, "", true)
	stdout, stderr, code := buildAndRun(t, prog, codegen.Options{Mode: codegen.ModeTest}, nil, nil)
	if code != 0 || stderr != "" {
		t.Fatalf("failed: code=%d stderr=%q stdout=%q", code, stderr, stdout)
	}
	if !strings.Contains(stdout, "sheer test: 3 passed, 0 failed") {
		t.Fatalf("unexpected test output:\n%s", stdout)
	}
}

// -----------------------------------------------------------------------------
// 4. Actors (Zero-Poison CoW Rollback + Generic Witness) & Structured Concurrency
// -----------------------------------------------------------------------------

func TestCodegen_ActorsAndStructuredConcurrency(t *testing.T) {
	src := `module app_test

interface Label {
    fn label(self) -> String
}

struct TagItem { pub name: String }
impl Label for TagItem {
    fn label(self) -> String { return "tag:${self.name}" }
}

actor Vault(limit: Int32)
    requires limit > 0
{
    state balance: Int32 = 0

    invariant self.balance >= 0 && self.balance <= limit

    @exclusive
    pub fn deposit(self, amount: Int32) -> Int32
        requires amount > 0
    {
        self.balance += amount
        return self.balance
    }

    @exclusive
    pub fn getBalance(self) -> Int32 {
        return self.balance
    }
}

actor GenericHolder<T: Label>(init: T) {
    state cur: T = init

    @exclusive
    pub fn describe(self) -> String {
        return self.cur.label()
    }
}

@test
fn testGenericActorAndVault() {
    let h = GenericHolder(TagItem { name: "gold" })
    assert h.describe() == "tag:gold"

    let v = Vault(100)
    assert v.deposit(40) == 40
    assert v.getBalance() == 40
}

fn earlyReturnInScope() -> Result<Int32, String>
    effects { suspends }
{
    return task scope {
        let t1 = spawn { Ok(1) }
        let fail: Result<Int32, String> = Err("stop")
        let _ = fail?
        let a = t1.await?
        Ok(a)
    }
}

@test
fn testTaskScopeFanOutAndEarlyReturn() -> Result<Unit, String> {
    let sum = task scope {
        let t1 = spawn { 10 + 20 }
        let t2 = spawn { 5 * 6 }
        t1.await + t2.await
    }
    assert sum == 60

    let early = earlyReturnInScope().await
    assert early == Err("stop")
    return Ok(())
}
`
	prog := checkSingleTestProg(t, src, "", true)
	stdout, stderr, code := buildAndRun(t, prog, codegen.Options{Mode: codegen.ModeTest}, nil, nil)
	if code != 0 || stderr != "" {
		t.Fatalf("failed: code=%d stderr=%q stdout=%q", code, stderr, stdout)
	}
	if !strings.Contains(stdout, "sheer test: 2 passed, 0 failed") {
		t.Fatalf("unexpected test output:\n%s", stdout)
	}

	// Verify actor invariant violation traps with SHR-TRAP-CONTRACT.
	trapSrc := `module app_test
actor Vault(limit: Int32) requires limit > 0 {
    state balance: Int32 = 0
    invariant self.balance >= 0 && self.balance <= limit
    @exclusive pub fn deposit(self, amount: Int32) -> Int32 {
        self.balance += amount
        return self.balance
    }
}
@test
fn testExceedLimitTraps() {
    let v = Vault(10)
    let _ = v.deposit(20)
}
`
	trapProg := checkSingleTestProg(t, trapSrc, "", true)
	trapOut, _, trapCode := buildAndRun(t, trapProg, codegen.Options{Mode: codegen.ModeTest}, nil, nil)
	if trapCode != 1 || !strings.Contains(trapOut, "SHR-TRAP-CONTRACT") {
		t.Fatalf("expected SHR-TRAP-CONTRACT failure, got code=%d out=%q", trapCode, trapOut)
	}

	// Verify task scope root non-cancel trap priority over early return / cancel trap.
	// Synchronize via an @exclusive actor barrier so the child is guaranteed to have
	// entered its body past the spawn cancellation check before the parent returns early
	// (avoiding scheduler-timing flakes on busy CI runners).
	rootTrapSrc := `module app_test
actor StartGate() {
    state started: Bool = false
    @exclusive pub fn markStarted(self) {
        self.started = true
    }
    @exclusive pub fn isStarted(self) -> Bool {
        return self.started
    }
}
@test
fn testChildDivZeroBeatsEarlyReturn() -> Result<Unit, String> {
    let gate = StartGate()
    let _res: Result<Int32, String> = task scope {
        let _child = spawn {
            gate.markStarted()
            let z: Int32 = 0
            1 / z
        }
        while !gate.isStarted() {
        }
        let fail: Result<Int32, String> = Err("early")
        let _ = fail?
        Ok(1)
    }
    return Ok(())
}
`
	rootTrapProg := checkSingleTestProg(t, rootTrapSrc, "", true)
	rootTrapOut, _, rootTrapCode := buildAndRun(t, rootTrapProg, codegen.Options{Mode: codegen.ModeTest}, nil, nil)
	if rootTrapCode != 1 || !strings.Contains(rootTrapOut, "SHR-TRAP-DIVZERO") {
		t.Fatalf("expected SHR-TRAP-DIVZERO root-cause trap priority, got code=%d out=%q", rootTrapCode, rootTrapOut)
	}
}

func TestWriteOutput_MarkerProtection(t *testing.T) {
	src := `module app
pub fn main() {}
`
	prog := checkSingleTestProg(t, src, "", false)
	out, err := codegen.Generate(prog, codegen.Options{Mode: codegen.ModeMain})
	if err != nil {
		t.Fatalf("Generate failed: %v", err)
	}

	// 1. Refuse non-empty user directory without `.sheer-codegen`, leaving files untouched.
	userDir := t.TempDir()
	userGoMod := filepath.Join(userDir, "go.mod")
	userGoFile := filepath.Join(userDir, "my_shr.go")
	if err := os.WriteFile(userGoMod, []byte("module user/pkg\n"), 0o644); err != nil {
		t.Fatalf("write user go.mod: %v", err)
	}
	if err := os.WriteFile(userGoFile, []byte("package main\n// user file\n"), 0o644); err != nil {
		t.Fatalf("write user my_shr.go: %v", err)
	}
	if err := codegen.WriteOutput(userDir, out); err == nil {
		t.Fatalf("expected WriteOutput to refuse non-empty directory without .sheer-codegen marker")
	}
	gotMod, err := os.ReadFile(userGoMod)
	if err != nil || string(gotMod) != "module user/pkg\n" {
		t.Fatalf("user go.mod was modified or removed: %q, err=%v", string(gotMod), err)
	}
	gotFile, err := os.ReadFile(userGoFile)
	if err != nil || string(gotFile) != "package main\n// user file\n" {
		t.Fatalf("user my_shr.go was modified or removed: %q, err=%v", string(gotFile), err)
	}

	// 2. Succeed on empty/new directory and write `.sheer-codegen` marker.
	genDir := filepath.Join(t.TempDir(), "gen")
	if err := codegen.WriteOutput(genDir, out); err != nil {
		t.Fatalf("WriteOutput into new dir failed: %v", err)
	}
	if _, err := os.Stat(filepath.Join(genDir, ".sheer-codegen")); err != nil {
		t.Fatalf("expected .sheer-codegen marker in %s: %v", genDir, err)
	}

	// 3. Subsequent emit into the same generated dir succeeds and prunes stale generated files.
	staleMod := filepath.Join(genDir, "m9999_stale_shr.go")
	staleShr := filepath.Join(genDir, "shr_stale.go")
	if err := os.WriteFile(staleMod, []byte("package main\n"), 0o644); err != nil {
		t.Fatalf("write stale module file: %v", err)
	}
	if err := os.WriteFile(staleShr, []byte("package main\n"), 0o644); err != nil {
		t.Fatalf("write stale shr file: %v", err)
	}
	if err := codegen.WriteOutput(genDir, out); err != nil {
		t.Fatalf("second WriteOutput into marked dir failed: %v", err)
	}
	if _, err := os.Stat(staleMod); !os.IsNotExist(err) {
		t.Fatalf("expected stale %s to be pruned, stat err=%v", staleMod, err)
	}
	if _, err := os.Stat(staleShr); !os.IsNotExist(err) {
		t.Fatalf("expected stale %s to be pruned, stat err=%v", staleShr, err)
	}
	if _, err := os.Stat(filepath.Join(genDir, ".sheer-codegen")); err != nil {
		t.Fatalf("expected .sheer-codegen marker to remain after second emit: %v", err)
	}
}
