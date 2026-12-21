package codegen_test

import (
	"bytes"
	"context"
	"fmt"
	"io"
	"net"
	"net/http"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
	"time"

	"github.com/sheerlang/sheer/internal/codegen"
	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/interp"
	"github.com/sheerlang/sheer/internal/sir"
)

// =============================================================================
// Shared Differential Harness Helpers (Interpreter vs Compiled Go 1.24 Binary)
// =============================================================================

var trapCodeRE = regexp.MustCompile(`SHR-TRAP-[A-Z-]+`)

type parsedBinTestResult struct {
	FullName string
	Passed   bool
	TrapCode string
	Detail   string
}

func parseBinaryTestOutput(t *testing.T, stdout string) ([]parsedBinTestResult, int, int) {
	t.Helper()
	var results []parsedBinTestResult
	passed, failed := -1, -1

	for _, rawLine := range strings.Split(strings.ReplaceAll(stdout, "\r\n", "\n"), "\n") {
		line := strings.TrimSpace(rawLine)
		if line == "" {
			continue
		}
		if strings.HasPrefix(line, "PASS ") {
			name := strings.TrimSpace(strings.TrimPrefix(line, "PASS "))
			results = append(results, parsedBinTestResult{
				FullName: name,
				Passed:   true,
			})
			continue
		}
		if strings.HasPrefix(line, "FAIL ") {
			rest := strings.TrimPrefix(line, "FAIL ")
			colon := strings.Index(rest, ":")
			name := strings.TrimSpace(rest)
			detail := ""
			if colon >= 0 {
				name = strings.TrimSpace(rest[:colon])
				detail = strings.TrimSpace(rest[colon+1:])
			}
			code := trapCodeRE.FindString(detail)
			results = append(results, parsedBinTestResult{
				FullName: name,
				Passed:   false,
				TrapCode: code,
				Detail:   detail,
			})
			continue
		}
		if strings.HasPrefix(line, "sheer test: ") {
			var p, f int
			if _, err := fmt.Sscanf(line, "sheer test: %d passed, %d failed", &p, &f); err == nil {
				passed, failed = p, f
			}
		}
	}
	return results, passed, failed
}

// assertDiffTestProgram runs the EXACT same *sir.Program through BOTH
// interp.Runtime.RunTests and a compiled codegen ModeTest binary, asserting
// exact test-by-test PASS/FAIL & SHR-TRAP-* parity.
//
// expectedTraps maps unqualified test function name (e.g. "testOverflow") OR
// full name ("mod.testOverflow") to its expected TrapCode. Every test NOT listed
// in expectedTraps MUST PASS in both interp and compiled binary.
func assertDiffTestProgram(t *testing.T, prog *sir.Program, expectedTraps map[string]string) {
	t.Helper()

	ctx, cancel := context.WithTimeout(context.Background(), 30*time.Second)
	defer cancel()

	// 1. Run reference interpreter.
	rt, err := interp.New(prog, interp.Options{Context: ctx})
	if err != nil {
		t.Fatalf("interp.New failed: %v", err)
	}
	iSummary := rt.RunTests(ctx, "")

	// 2. Generate (pure + deterministic), compile, and run standalone Go binary.
	stdout, stderr, exitCode := buildAndRun(t, prog, codegen.Options{Mode: codegen.ModeTest}, nil, nil)
	if stderr != "" {
		t.Fatalf("compiled ModeTest binary produced unexpected stderr:\n%s\nstdout:\n%s", stderr, stdout)
	}

	bResults, bPassed, bFailed := parseBinaryTestOutput(t, stdout)
	if bPassed != iSummary.Passed || bFailed != iSummary.Failed {
		t.Fatalf("summary mismatch: interp=(%d passed, %d failed) vs binary=(%d passed, %d failed)\nbinary stdout:\n%s",
			iSummary.Passed, iSummary.Failed, bPassed, bFailed, stdout)
	}

	wantExit := 0
	if iSummary.Failed > 0 {
		wantExit = 1
	}
	if exitCode != wantExit {
		t.Fatalf("exitCode = %d, want %d\nbinary stdout:\n%s", exitCode, wantExit, stdout)
	}

	if len(bResults) != len(iSummary.Results) {
		t.Fatalf("result count mismatch: interp=%d vs binary=%d\nbinary stdout:\n%s",
			len(iSummary.Results), len(bResults), stdout)
	}

	seenExpected := make(map[string]bool)
	for i, ir := range iSummary.Results {
		br := bResults[i]
		iFull := ir.Module + "." + ir.Name
		if br.FullName != iFull {
			t.Errorf("test[%d] name mismatch: interp=%q vs binary=%q", i, iFull, br.FullName)
			continue
		}

		// Exact PASS/FAIL parity between interp and compiled binary.
		if ir.Passed != br.Passed {
			iMsg := "PASS"
			if !ir.Passed && ir.Trap != nil {
				iMsg = "FAIL(" + ir.Trap.Error() + ")"
			}
			bMsg := "PASS"
			if !br.Passed {
				bMsg = "FAIL(" + br.Detail + ")"
			}
			t.Errorf("PARITY MISMATCH on %s: interp=%s vs binary=%s", iFull, iMsg, bMsg)
			continue
		}

		var iCode, iDetail string
		if !ir.Passed && ir.Trap != nil {
			iCode = ir.Trap.Code
			iDetail = strings.ReplaceAll(ir.Trap.Error(), "\r\n", "\n")
		}
		if !ir.Passed && iCode != br.TrapCode {
			t.Errorf("TRAP CODE MISMATCH on %s: interp=%q (%v) vs binary=%q (%s)",
				iFull, iCode, ir.Trap, br.TrapCode, br.Detail)
		}
		if !ir.Passed && iDetail != br.Detail {
			t.Errorf("TRAP DETAIL MISMATCH on %s:\ninterp: %q\nbinary: %q",
				iFull, iDetail, br.Detail)
		}

		// Check against expectedTraps so neither side can silently pass/fail.
		wantCode, isExpectedTrap := expectedTraps[iFull]
		if isExpectedTrap {
			seenExpected[iFull] = true
		} else if wc, ok := expectedTraps[ir.Name]; ok {
			wantCode = wc
			isExpectedTrap = true
			seenExpected[ir.Name] = true
		}

		if isExpectedTrap {
			if ir.Passed {
				t.Errorf("%s: expected BOTH interp and binary to trap with %s, but both PASSED", iFull, wantCode)
			} else if iCode != wantCode || br.TrapCode != wantCode {
				t.Errorf("%s: got trap (interp=%s, binary=%s), want %s", iFull, iCode, br.TrapCode, wantCode)
			}
		} else {
			if !ir.Passed {
				t.Errorf("%s: expected PASS, but BOTH trapped: interp=%v | binary=%s", iFull, ir.Trap, br.Detail)
			}
		}
	}

	for k := range expectedTraps {
		if !seenExpected[k] {
			t.Errorf("expectedTraps entry %q did not match any executed @test", k)
		}
	}
}

// runMainBoth runs a ModeMain *sir.Program through BOTH interp.RunMain and the
// compiled Go binary with exact environment control, asserting exact parity on
// exit code, stdout, and stderr.
func assertDiffMainProgram(
	t *testing.T,
	prog *sir.Program,
	mainModule string,
	env map[string]string,
	unsetKeys []string,
) (stdout, stderr string, exitCode int) {
	t.Helper()

	ctx, cancel := context.WithTimeout(context.Background(), 30*time.Second)
	defer cancel()

	// 1. Run interpreter with isolated HostRuntime.
	var iOut, iErr bytes.Buffer
	iEnv := make(map[string]string, len(env))
	for k, v := range env {
		iEnv[k] = v
	}
	host := interp.NewHostRuntime(interp.HostConfig{
		Env:     iEnv,
		Stdout:  &iOut,
		Stderr:  &iErr,
		AllowOS: false,
	})
	iExit := 0
	rt, initErr := interp.New(prog, interp.Options{Host: host, Context: ctx})
	if initErr != nil {
		iExit = 1
		iErr.WriteString(initErr.Error() + "\n")
	} else {
		ret, trap := rt.RunMain(ctx, mainModule)
		if trap != nil {
			iExit = 1
			iErr.WriteString(trap.Error() + "\n")
		} else if ev, ok := ret.(*interp.EnumVal); ok && ev != nil && ev.Module == "" && ev.EnumName == "Result" && ev.Variant == "Err" {
			iExit = 1
			msg := ""
			if len(ev.Payload) == 1 && ev.Payload[0] != nil {
				msg = ev.Payload[0].String()
			}
			iErr.WriteString("error: " + msg + "\n")
		}
	}

	// 2. Compile and run standalone ModeMain binary.
	opts := codegen.Options{Mode: codegen.ModeMain, MainModule: mainModule}
	assertGeneratedOutputPureAndDeterministic(t, prog, opts)

	binDir := t.TempDir()
	binPath := filepath.Join(binDir, exeName("sheer_main"))
	_, err := codegen.Build(ctx, prog, codegen.BuildOptions{
		Options:    opts,
		OutputPath: binPath,
		EmitGoDir:  filepath.Join(binDir, "src"),
	})
	if err != nil {
		t.Fatalf("codegen.Build(ModeMain) failed: %v", err)
	}

	cmd := exec.CommandContext(ctx, binPath)
	// Strip unsetKeys and any keys overridden in env.
	drop := make(map[string]bool)
	for _, k := range unsetKeys {
		drop[strings.ToUpper(k)] = true
	}
	for k := range env {
		drop[strings.ToUpper(k)] = true
	}
	var procEnv []string
	for _, entry := range os.Environ() {
		eq := strings.IndexByte(entry, '=')
		if eq <= 0 {
			continue
		}
		if drop[strings.ToUpper(entry[:eq])] {
			continue
		}
		procEnv = append(procEnv, entry)
	}
	for k, v := range env {
		procEnv = append(procEnv, k+"="+v)
	}
	cmd.Env = procEnv

	var bOut, bErr bytes.Buffer
	cmd.Stdout = &bOut
	cmd.Stderr = &bErr
	bExit := 0
	if runErr := cmd.Run(); runErr != nil {
		if ee, ok := runErr.(*exec.ExitError); ok {
			bExit = ee.ExitCode()
		} else {
			t.Fatalf("run compiled ModeMain binary: %v", runErr)
		}
	}

	iOutStr := strings.ReplaceAll(iOut.String(), "\r\n", "\n")
	bOutStr := strings.ReplaceAll(bOut.String(), "\r\n", "\n")
	iErrStr := strings.ReplaceAll(iErr.String(), "\r\n", "\n")
	bErrStr := strings.ReplaceAll(bErr.String(), "\r\n", "\n")

	if iExit != bExit {
		t.Fatalf("ModeMain exitCode mismatch: interp=%d vs binary=%d\ninterp stdout=%q stderr=%q\nbinary stdout=%q stderr=%q",
			iExit, bExit, iOutStr, iErrStr, bOutStr, bErrStr)
	}
	if iOutStr != bOutStr {
		t.Fatalf("ModeMain stdout mismatch:\ninterp: %q\nbinary: %q", iOutStr, bOutStr)
	}
	if iErrStr != bErrStr {
		t.Fatalf("ModeMain stderr mismatch:\ninterp: %q\nbinary: %q", iErrStr, bErrStr)
	}
	return bOutStr, bErrStr, bExit
}

func loadRepoInputsWithExtra(t *testing.T, repoRoot string, extra []*sir.FileInput) *sir.Program {
	t.Helper()
	manifest, diags := sir.LoadManifest(repoRoot)
	if len(diags) > 0 || manifest == nil {
		t.Fatalf("LoadManifest(%s) failed: %+v", repoRoot, diags)
	}

	exampleFiles := []struct {
		rel    string
		layer  sir.Layer
		isTest bool
	}{
		{"examples/domain/01_types_and_methods.sheer", sir.LayerDomain, false},
		{"examples/domain/02_collections_and_mvs.sheer", sir.LayerDomain, false},
		{"examples/domain/03_generics_and_interface.sheer", sir.LayerDomain, false},
		{"examples/domain/04_contracts_and_loops.sheer", sir.LayerDomain, false},
		{"examples/domain/05_contextual_identifiers.sheer", sir.LayerDomain, false},
		{"examples/domain/06_sensitive_and_doc.sheer", sir.LayerDomain, false},
		{"examples/workflow/07_effects_and_idempotent.sheer", sir.LayerWorkflow, false},
		{"examples/workflow/08_multi_instance_migration.sheer", sir.LayerWorkflow, false},
		{"examples/workflow/09_tx_derivation_and_sealed.sheer", sir.LayerWorkflow, false},
		{"examples/workflow/10_row_polymorphism_retry.sheer", sir.LayerWorkflow, false},
		{"examples/workflow/11_actor_stock_ledger.sheer", sir.LayerWorkflow, false},
		{"examples/workflow/12_structured_concurrency.sheer", sir.LayerWorkflow, false},
		{"examples/workflow/13_unit_tests_mocking_test.sheer", sir.LayerWorkflow, true},
		{"examples/service/14_hello_cli.sheer", sir.LayerService, false},
		{"examples/service/15_http_order_service.sheer", sir.LayerService, false},
	}

	var inputs []*sir.FileInput
	for _, ef := range exampleFiles {
		full := filepath.Join(repoRoot, filepath.FromSlash(ef.rel))
		data, err := os.ReadFile(full)
		if err != nil {
			t.Fatalf("read %s: %v", full, err)
		}
		inputs = append(inputs, &sir.FileInput{
			RelPath:    ef.rel,
			Source:     string(data),
			Layer:      ef.layer,
			IsTestFile: ef.isTest,
		})
	}
	inputs = append(inputs, extra...)

	extPath := filepath.Join(repoRoot, "packages", "ext", "postgres.sheer")
	extData, err := os.ReadFile(extPath)
	if err != nil {
		t.Fatalf("read %s: %v", extPath, err)
	}
	extInputs := []*sir.FileInput{
		{
			RelPath:    "packages/ext/postgres.sheer",
			Source:     string(extData),
			Package:    "ext",
			Layer:      sir.LayerService,
			IsExternal: true,
		},
	}

	prog := sir.CheckFiles(manifest, inputs, sir.CheckOptions{ExternalInputs: extInputs})
	if cst.HasErrors(prog.Diagnostics) {
		var msgs []string
		for _, d := range prog.Diagnostics {
			msgs = append(msgs, d.String())
		}
		t.Fatalf("SIR CheckFiles failed:\n%s", strings.Join(msgs, "\n"))
	}
	return prog
}

// =============================================================================
// Category 1: All 15 Representative Examples (CheckDir, Batched ModeTest,
//             14_hello_cli ModeMain, 15_http_order_service ModeMain + Loopback)
// =============================================================================

func TestDifferential_Category1_All15Examples(t *testing.T) {
	repoRoot := filepath.Join("..", "..")

	// 1A: Run sir.CheckDir directly on the repository (exercises 13_unit_tests_mocking_test.sheer
	// alongside all 15 examples + sheer.toml + packages/ext/postgres.sheer).
	t.Run("CheckDir_13_UnitTestsMocking", func(t *testing.T) {
		prog, err := sir.CheckDir(repoRoot, sir.CheckOptions{})
		if err != nil {
			t.Fatalf("sir.CheckDir(%s): %v", repoRoot, err)
		}
		if cst.HasErrors(prog.Diagnostics) {
			t.Fatalf("sir.CheckDir diagnostics: %+v", prog.Diagnostics)
		}
		assertDiffTestProgram(t, prog, nil)
	})

	// 1B: Batched ModeTest driver importing & exercising examples 01..12 and
	// 15_http_order_service.handleCreateOrder (plus 13's tests automatically).
	t.Run("BatchedDriver_01_Through_15", func(t *testing.T) {
		driverSrc := `module examples.service.all_examples_diff_test

import std.time.clock.{Clock}
import std.net.http.{HttpRequest, HttpResponse}
import examples.domain.types_and_methods.{DiscountPct, Tier, OrderLine, quoteLine}
import examples.domain.collections_and_mvs.{Wallet, transfer, inspectCollections}
import examples.domain.generics_and_interface.{Codec, Money, Envelope, renderTagged, formatSamplePair}
import examples.domain.contracts_and_loops.{Balance, deposit, sumUpTo, countNonNegative}
import examples.domain.contextual_identifiers.{OrderRecord, summarizeOrder}
import examples.domain.sensitive_and_doc.{ApiToken, PublicCustomer}
import examples.workflow.effects_and_idempotent.{Db as InvDb, submitInvoice}
import examples.workflow.multi_instance_migration.{LedgerEntry, Db as MigDb, migrate}
import examples.workflow.tx_derivation_and_sealed.{Principal, Auth, Db as TxDb, authorizedTransfer}
import examples.workflow.row_polymorphism_retry.{Gateway, Timed, measureSync, withRetry, runRetryExamples}
import examples.workflow.actor_stock_ledger.{Billing, StockLedger as WfLedger}
import examples.workflow.structured_concurrency.{Catalog, Profile, QuoteSummary, fetchQuote, fetchBatchTotal}
import examples.service.http_order_service.{DiscountPct as SvcDiscountPct, Db as OrderDb, StockLedger as SvcLedger, handleCreateOrder}

actor SteppingClock(startMs: Int64) {
    state cur: Int64 = startMs
}
impl Clock for SteppingClock effects { stateful } {
    @exclusive fn nowMillis(self) -> Int64 {
        let v = self.cur
        self.cur += 10
        return v
    }
}

struct FixedClock { nowMs: Int64 }
impl Clock for FixedClock {
    fn nowMillis(self) -> Int64 { return self.nowMs }
}

actor MockInvDb() {
    state nextId: Int64 = 1
    state amounts: Map<Int64, Int32> = Map.new()
}
impl InvDb for MockInvDb effects { stateful } {
    @exclusive fn upsertInvoice(self, idempotencyKey: String, customer: String, amount: Int32, atMs: Int64) -> Result<Int64, String> {
        let _ = idempotencyKey
        let _ = customer
        let _ = atMs
        let id = self.nextId
        self.nextId += 1
        self.amounts.insert(key: id, value: amount)
        return Ok(id)
    }
    @exclusive fn findInvoiceAmount(self, invoiceId: Int64) -> Result<Option<Int32>, String> {
        return Ok(self.amounts.get(invoiceId))
    }
}

actor MockMigDb(seed: List<LedgerEntry>) {
    state stored: List<LedgerEntry> = seed
    @exclusive pub fn count(self) -> Int32 { return self.stored.len() }
}
impl MigDb for MockMigDb effects { stateful } {
    @exclusive fn loadEntries(self, accountId: String) -> Result<List<LedgerEntry>, String> {
        let _ = accountId
        return Ok(self.stored)
    }
    @exclusive fn saveEntries(self, accountId: String, entries: List<LedgerEntry>) -> Result<Int32, String> {
        let _ = accountId
        self.stored = entries
        return Ok(entries.len())
    }
}

struct TestAuth { prefix: String }
impl Auth for TestAuth {
    fn verifyToken(self, token: String) -> Result<Principal, String> {
        if token.startsWith(self.prefix) {
            return Ok(Principal { subject: token, role: "admin" })
        }
        return Err("denied")
    }
}

actor MockTxDb(failTransfer: Bool) {
    state committed: Int32 = 0
    state rolledBack: Int32 = 0
    state log: List<String> = []
    @exclusive pub fn stats(self) -> String {
        let n = self.log.len()
        return "c=${self.committed},r=${self.rolledBack},n=${n}"
    }
}
impl TxDb for MockTxDb effects { stateful } {
    fn beginTx(self) -> Result<MockTxDb, String> { return Ok(self) }
    @exclusive fn commit(self) -> Result<Unit, String> {
        self.committed += 1
        return Ok(())
    }
    @exclusive fn rollback(self) -> Result<Unit, String> {
        self.rolledBack += 1
        return Ok(())
    }
    @exclusive fn recordTransfer(self, actorId: String, fromAccount: String, toAccount: String, amount: Int32) -> Result<Unit, String> {
        if failTransfer {
            return Err("ledger-locked")
        }
        self.log.push("${actorId}:${fromAccount}->${toAccount}:${amount}")
        return Ok(())
    }
}

actor FlakyGateway(failTimes: Int32) {
    state calls: Int32 = 0
    @exclusive pub fn callCount(self) -> Int32 { return self.calls }
}
impl Gateway for FlakyGateway effects { stateful } {
    @exclusive fn checkHealth(self) -> Result<String, String> {
        self.calls += 1
        if self.calls <= failTimes {
            return Err("transient-${self.calls}")
        }
        return Ok("healthy")
    }
}

struct MockBilling { shouldFail: Bool }
impl Billing for MockBilling {
    fn charge(self, customer: String, total: Int32) -> Result<Int64, String> {
        let _ = customer
        if self.shouldFail {
            return Err("declined")
        }
        if total == 600 {
            return Ok(60000)
        }
        return Ok(1)
    }
}

struct MockCatalog { failSku: String }
impl Catalog for MockCatalog {
    fn fetchPrice(self, sku: String) -> Result<Int32, String> {
        if sku == self.failSku {
            return Err("missing:${sku}")
        }
        return Ok(sku.len() * 100)
    }
}
struct MockProfile {}
impl Profile for MockProfile {
    fn fetchTier(self, customerId: String) -> Result<String, String> {
        if customerId == "bad" {
            return Err("unknown-customer")
        }
        return Ok("gold:${customerId}")
    }
}

actor MockOrderDb() {
    state nextId: Int64 = 1
    state failCustomer: String = "fail-db"
}
impl OrderDb for MockOrderDb effects { stateful } {
    @exclusive fn insertOrder(self, customer: String, amount: Int32, atMs: Int64) -> Result<Int64, String> {
        let _ = amount
        let _ = atMs
        if customer == self.failCustomer {
            return Err("db-unavailable")
        }
        let id = self.nextId
        self.nextId += 1
        return Ok(id)
    }
}

@test
fn testEx01_TypesAndMethods() -> Result<Unit, String> {
    let line = OrderLine.create(sku: "PEN", qty: 4, unitPrice: 250)
    assert line.subtotal() == 1000
    let pct = DiscountPct.from(20)?
    assert pct.applyDiscount(1000) == 800
    assert match DiscountPct.from(51) { Ok(_) => false, Err(_) => true }
    assert Tier.Standard.bonusRate() == 5
    assert Tier.Silver.bonusRate() == 5
    assert Tier.Vip(12).bonusRate() == 12
    assert Tier.Vip(99).bonusRate() == 20
    let quoted = quoteLine(tier: Tier.Vip(10), promoPct: 10)?
    assert quoted == 2690
    return Ok(())
}

@test
fn testEx02_CollectionsAndMVS() {
    assert inspectCollections()
    let mut a = Wallet { owner: "a", balance: 100 }
    let mut b = Wallet { owner: "b", balance: 50 }
    let ok1 = transfer(from: mut a, to: mut b, amount: 40)
    assert ok1
    assert a.balance == 60 && b.balance == 90
    let ok2 = transfer(from: mut a, to: mut b, amount: 70)
    assert !ok2
    assert a.balance == 60 && b.balance == 90
}

@test
fn testEx03_GenericsAndInterface() {
    assert formatSamplePair() == "checkout[money.v1]=JPY:1200"
    let m = Money { currency: "USD", cents: 499 }
    let env = Envelope.ofPair(label: "cart", first: m, second: m)
    assert env.items.len() == 2
    assert renderTagged(prefix: "p", item: m) == "p[money.v1]=USD:499"
}

@test
fn testEx04_ContractsAndLoops() {
    let mut bal = Balance { cents: 100 }
    let after = deposit(account: mut bal, delta: 250)
    assert after == 350
    assert bal.cents == 350
    assert sumUpTo(0) == 0
    assert sumUpTo(10) == 45
    assert countNonNegative([-3, 0, 5, -1, 8]) == 3
}

@test
fn testEx05_ContextualIdentifiers() {
    let rec = OrderRecord { type: "limit", state: "open", scope: "global", actor: "bot" }
    assert summarizeOrder(rec) == "limit:open:bot:global:tokyo"
}

@test
fn testEx06_SensitiveAndDoc() -> Result<Unit, String> {
    let bad = ApiToken.from("short")
    assert match bad { Ok(_) => false, Err(_) => true }
    let tok = ApiToken.from("0123456789abcdef")?
    assert tok.value().len() == 16
    let pubCust = PublicCustomer { customerId: "c1", displayName: "Alice" }
    assert pubCust.displayName == "Alice"
    return Ok(())
}

@test
fn testEx07_EffectsAndIdempotent() -> Result<Unit, String> {
    let db = MockInvDb()
    let id = with { Clock: FixedClock { nowMs: 123456 }, InvDb: db } {
        submitInvoice(idempotencyKey: "k1", customer: "alice", amount: 500).await
    }?
    assert id == 1
    let found = with { InvDb: db } {
        InvDb.findInvoiceAmount(1).await
    }?
    assert found == Some(500)
    return Ok(())
}

@test
fn testEx08_MultiInstanceMigration() -> Result<Unit, String> {
    let src = MockMigDb([
        LedgerEntry { entryId: 1, amount: 100 },
        LedgerEntry { entryId: 2, amount: 250 },
    ])
    let dst = MockMigDb([])
    let moved = migrate(src: src, dst: dst, accountId: "acct-1").await?
    assert moved == 2
    assert dst.count() == 2
    return Ok(())
}

@test
fn testEx09_TxDerivationAndSealed() -> Result<Unit, String> {
    let dbOk = MockTxDb(false)
    with { Auth: TestAuth { prefix: "tok-" }, TxDb: dbOk } {
        authorizedTransfer(token: "tok-alice", fromAccount: "A", toAccount: "B", amount: 100).await
    }?
    assert dbOk.stats() == "c=1,r=0,n=1"

    let dbFail = MockTxDb(true)
    let errRes = with { Auth: TestAuth { prefix: "tok-" }, TxDb: dbFail } {
        authorizedTransfer(token: "tok-alice", fromAccount: "A", toAccount: "B", amount: 100).await
    }
    assert errRes == Err("ledger-locked")
    assert dbFail.stats() == "c=0,r=1,n=0"

    let unauth = with { Auth: TestAuth { prefix: "tok-" }, TxDb: dbOk } {
        authorizedTransfer(token: "bad", fromAccount: "A", toAccount: "B", amount: 50).await
    }
    assert unauth == Err("denied")
    return Ok(())
}

@test
fn testEx10_RowPolymorphismRetry() -> Result<Unit, String> {
    let gw = FlakyGateway(2)
    let clk = SteppingClock(1000)
    let out = with { Clock: clk, Gateway: gw } {
        runRetryExamples().await
    }?
    assert out == "healthy:1000:42"
    assert gw.callCount() == 3

    let timed = with { Clock: SteppingClock(500) } {
        measureSync(() => 7 * 6)
    }
    assert timed.value == 42 && timed.elapsedMs == 10
    return Ok(())
}

@test
fn testEx11_ActorStockLedger() -> Result<Unit, String> {
    let ledger = WfLedger(5)
    assert ledger.availableQty() == 5

    let okReceipt = with { Billing: MockBilling { shouldFail: false } } {
        ledger.reserveAndCharge(customer: "alice", qty: 3, unitPrice: 200).await
    }?
    assert okReceipt == 60000
    assert ledger.availableQty() == 2

    let failReceipt = with { Billing: MockBilling { shouldFail: true } } {
        ledger.reserveAndCharge(customer: "bob", qty: 2, unitPrice: 100).await
    }
    assert failReceipt == Err("declined")
    assert ledger.availableQty() == 2
    return Ok(())
}

@test
fn testEx12_StructuredConcurrency() -> Result<Unit, String> {
    let q = with { Catalog: MockCatalog { failSku: "X" }, Profile: MockProfile {} } {
        fetchQuote(customerId: "u1", sku: "BOOK").await
    }?
    assert q.tier == "gold:u1" && q.price == 400

    let failQ = with { Catalog: MockCatalog { failSku: "BAD" }, Profile: MockProfile {} } {
        fetchQuote(customerId: "u1", sku: "BAD").await
    }
    assert failQ == Err("missing:BAD")

    let total = with { Catalog: MockCatalog { failSku: "X" } } {
        fetchBatchTotal(["AA", "BBB", "CCCC"]).await
    }?
    assert total == 900
    return Ok(())
}

@test
fn testEx15_HandleCreateOrder() -> Result<Unit, String> {
    let ledger = SvcLedger(2)
    let promo = SvcDiscountPct.from(10)?
    let db = MockOrderDb()

    let req1 = HttpRequest { method: "POST", path: "/orders", body: "alice", headers: Map.new() }
    let reqFail = HttpRequest { method: "POST", path: "/orders", body: "fail-db", headers: Map.new() }
    let req2 = HttpRequest { method: "POST", path: "/orders", body: "bob", headers: Map.new() }
    let req3 = HttpRequest { method: "POST", path: "/orders", body: "charlie", headers: Map.new() }

    let r1 = with { Clock: FixedClock { nowMs: 100 }, OrderDb: db } {
        handleCreateOrder(ledger: ledger, promo: promo, req: req1).await
    }
    assert r1.status == 201 && r1.contentType == "application/json" && r1.body == "{\"id\":1}"

    let rFail = with { Clock: FixedClock { nowMs: 200 }, OrderDb: db } {
        handleCreateOrder(ledger: ledger, promo: promo, req: reqFail).await
    }
    assert rFail.status == 503 && rFail.body == "{\"error\":\"db-unavailable\"}"

    let r2 = with { Clock: FixedClock { nowMs: 300 }, OrderDb: db } {
        handleCreateOrder(ledger: ledger, promo: promo, req: req2).await
    }
    assert r2.status == 201 && r2.body == "{\"id\":2}"

    let r3 = with { Clock: FixedClock { nowMs: 400 }, OrderDb: db } {
        handleCreateOrder(ledger: ledger, promo: promo, req: req3).await
    }
    assert r3.status == 409 && r3.body == "{\"error\":\"insufficient\"}"
    return Ok(())
}
`
		prog := loadRepoInputsWithExtra(t, repoRoot, []*sir.FileInput{
			{
				RelPath:    "examples/service/all_examples_diff_test.sheer",
				Source:     driverSrc,
				Layer:      sir.LayerService,
				IsTestFile: true,
			},
		})
		assertDiffTestProgram(t, prog, nil)
	})

	// 1C: Standalone ModeMain differential test on 14_hello_cli.sheer (set & unset env).
	t.Run("14_HelloCLI_ModeMain_Parity", func(t *testing.T) {
		path := filepath.Join(repoRoot, "examples", "service", "14_hello_cli.sheer")
		data, err := os.ReadFile(path)
		if err != nil {
			t.Fatalf("read %s: %v", path, err)
		}
		prog := sir.CheckSingleSource(path, string(data), sir.LayerService, false, sir.CheckOptions{})
		if cst.HasErrors(prog.Diagnostics) {
			t.Fatalf("SIR errors: %+v", prog.Diagnostics)
		}

		outSet, errSet, codeSet := assertDiffMainProgram(t, prog, "", map[string]string{"SHEER_USER": "alice"}, nil)
		if codeSet != 0 || errSet != "" || outSet != "Hello, alice!\n" {
			t.Fatalf("SHEER_USER=alice: got code=%d out=%q err=%q", codeSet, outSet, errSet)
		}

		outUnset, errUnset, codeUnset := assertDiffMainProgram(t, prog, "", nil, []string{"SHEER_USER"})
		if codeUnset != 0 || errUnset != "" || outUnset != "Hello, world!\n" {
			t.Fatalf("SHEER_USER unset: got code=%d out=%q err=%q", codeUnset, outUnset, errUnset)
		}
	})

	// 1D-1: Standalone ModeMain differential test on 15_http_order_service.sheer (missing DATABASE_URL).
	t.Run("15_HttpOrderService_MissingEnv_ModeMain_Parity", func(t *testing.T) {
		prog := loadRepoInputsWithExtra(t, repoRoot, nil)
		out, stderr, code := assertDiffMainProgram(t, prog, "examples.service.http_order_service", nil, []string{"DATABASE_URL"})
		if code != 1 || out != "" || !strings.Contains(stderr, "error: ") || !strings.Contains(stderr, "DATABASE_URL") {
			t.Fatalf("missing DATABASE_URL: got code=%d out=%q stderr=%q", code, out, stderr)
		}
	})

	// 1D-2: Real loopback HttpServer.default() ModeMain binary test exercising
	// real net/http POST & GET requests + actor Zero-Poison rollback + clean shutdown.
	t.Run("15_HttpServer_Loopback_RealNetHTTP_And_ZeroPoison", func(t *testing.T) {
		loopbackSrc := `module examples.service.loopback_http_app

import std.time.clock.{Clock}
import std.os.env.{Env}
import std.os.io.{Stdio}
import std.os.net.{Net}
import std.net.http.{Http, HttpRequest, HttpResponse, HttpServer}
import examples.service.http_order_service.{DiscountPct, Db, StockLedger, handleCreateOrder}

actor MemOrderDb() {
    state nextId: Int64 = 1
}

impl Db for MemOrderDb effects { stateful } {
    @exclusive fn insertOrder(self, customer: String, amount: Int32, atMs: Int64) -> Result<Int64, String> {
        let _ = amount
        let _ = atMs
        if customer == "fail-db" {
            return Err("db-down")
        }
        let id = self.nextId
        self.nextId += 1
        return Ok(id)
    }
}

actor PoisonProbe() {
    state count: Int32 = 10

    invariant self.count >= 0 && self.count <= 20

    @exclusive pub fn getCount(self) -> Int32 {
        return self.count
    }

    @exclusive pub fn bodyTrap(self) -> Int32 {
        self.count = 15
        let z: Int32 = 0
        return 1 / z
    }

    @exclusive pub fn invariantTrap(self) -> Int32 {
        self.count = 99
        return self.count
    }

    @exclusive pub fn ensuresTrap(self) -> Int32
        ensures result == old(self.count) + 5
    {
        self.count = 12
        return self.count
    }
}

pub fn main() -> Result<Unit, String>
    effects { Clock, Env, Net, Stdio, stateful, suspends }
{
    let addr = Env.get("LISTEN_ADDR")?
    let promo = DiscountPct.from(10)?
    let ledger = StockLedger(2)
    let db = MemOrderDb()
    let probe = PoisonProbe()

    return with {
        Db: db,
        Http: HttpServer.default(),
    } {
        task scope {
            let _srv = spawn {
                Http.listen(
                    addr: addr,
                    handler: (req) => {
                        if req.method == "GET" && req.path == "/health" {
                            return HttpResponse { status: 200, contentType: "text/plain", body: "ok" }
                        }
                        if req.method == "GET" && req.path == "/probe" {
                            let c = probe.getCount()
                            return HttpResponse { status: 200, contentType: "text/plain", body: "count=${c}" }
                        }
                        if req.method == "POST" && req.path == "/probe-body-trap" {
                            let _ = probe.bodyTrap()
                            return HttpResponse { status: 200, contentType: "text/plain", body: "unreachable" }
                        }
                        if req.method == "POST" && req.path == "/probe-inv-trap" {
                            let _ = probe.invariantTrap()
                            return HttpResponse { status: 200, contentType: "text/plain", body: "unreachable" }
                        }
                        if req.method == "POST" && req.path == "/probe-ens-trap" {
                            let _ = probe.ensuresTrap()
                            return HttpResponse { status: 200, contentType: "text/plain", body: "unreachable" }
                        }
                        if req.method == "POST" && req.path == "/orders" {
                            return handleCreateOrder(ledger: ledger, promo: promo, req: req).await
                        }
                        return HttpResponse { status: 404, contentType: "text/plain", body: "not-found" }
                    },
                ).await
            }
            let _ = Stdio.readLine().await
            return Ok(())
        }
    }
}
`
		prog := loadRepoInputsWithExtra(t, repoRoot, []*sir.FileInput{
			{
				RelPath:    "examples/service/loopback_http_app.sheer",
				Source:     loopbackSrc,
				Layer:      sir.LayerService,
				IsTestFile: false,
			},
		})

		ctx, cancel := context.WithTimeout(context.Background(), 30*time.Second)
		defer cancel()

		opts := codegen.Options{Mode: codegen.ModeMain, MainModule: "examples.service.loopback_http_app"}
		assertGeneratedOutputPureAndDeterministic(t, prog, opts)

		binDir := t.TempDir()
		binPath := filepath.Join(binDir, exeName("loopback_http"))
		_, err := codegen.Build(ctx, prog, codegen.BuildOptions{
			Options:    opts,
			OutputPath: binPath,
			EmitGoDir:  filepath.Join(binDir, "src"),
		})
		if err != nil {
			t.Fatalf("codegen.Build(loopback_http): %v", err)
		}

		// Pick an ephemeral free loopback port.
		ln, err := net.Listen("tcp", "127.0.0.1:0")
		if err != nil {
			t.Fatalf("allocate ephemeral port: %v", err)
		}
		addr := ln.Addr().String()
		_ = ln.Close()

		cmd := exec.CommandContext(ctx, binPath)
		cmd.Env = append(os.Environ(), "LISTEN_ADDR="+addr)
		stdinPipe, err := cmd.StdinPipe()
		if err != nil {
			t.Fatalf("stdin pipe: %v", err)
		}
		var outBuf, errBuf bytes.Buffer
		cmd.Stdout = &outBuf
		cmd.Stderr = &errBuf
		if err := cmd.Start(); err != nil {
			t.Fatalf("start loopback server: %v", err)
		}
		defer func() {
			_ = stdinPipe.Close()
			if cmd.Process != nil {
				_ = cmd.Process.Kill()
			}
		}()

		client := &http.Client{Timeout: 3 * time.Second}
		baseURL := "http://" + addr

		// Poll /health until server is listening.
		var healthResp *http.Response
		deadline := time.Now().Add(5 * time.Second)
		for time.Now().Before(deadline) {
			resp, reqErr := client.Get(baseURL + "/health")
			if reqErr == nil {
				healthResp = resp
				break
			}
			time.Sleep(25 * time.Millisecond)
		}
		if healthResp == nil {
			t.Fatalf("server did not start listening on %s; stdout=%q stderr=%q", addr, outBuf.String(), errBuf.String())
		}
		healthBody, _ := io.ReadAll(healthResp.Body)
		_ = healthResp.Body.Close()
		if healthResp.StatusCode != 200 || string(healthBody) != "ok" || !strings.HasPrefix(healthResp.Header.Get("Content-Type"), "text/plain") {
			t.Fatalf("GET /health: status=%d ct=%q body=%q", healthResp.StatusCode, healthResp.Header.Get("Content-Type"), string(healthBody))
		}

		doReq := func(method, path, body string) (int, string, string) {
			t.Helper()
			req, rErr := http.NewRequestWithContext(ctx, method, baseURL+path, strings.NewReader(body))
			if rErr != nil {
				t.Fatalf("NewRequest %s %s: %v", method, path, rErr)
			}
			resp, rErr := client.Do(req)
			if rErr != nil {
				t.Fatalf("Do %s %s: %v", method, path, rErr)
			}
			defer resp.Body.Close()
			b, _ := io.ReadAll(resp.Body)
			return resp.StatusCode, resp.Header.Get("Content-Type"), string(b)
		}

		// Order 1 -> 201
		st, ct, body := doReq("POST", "/orders", "alice")
		if st != 201 || !strings.HasPrefix(ct, "application/json") || body != `{"id":1}` {
			t.Fatalf("POST /orders alice: st=%d ct=%q body=%q", st, ct, body)
		}
		// Order fail-db -> 503 + Saga release
		st, ct, body = doReq("POST", "/orders", "fail-db")
		if st != 503 || !strings.HasPrefix(ct, "application/json") || body != `{"error":"db-down"}` {
			t.Fatalf("POST /orders fail-db: st=%d ct=%q body=%q", st, ct, body)
		}
		// Order 2 -> 201 (capacity still available because Saga released!)
		st, ct, body = doReq("POST", "/orders", "bob")
		if st != 201 || !strings.HasPrefix(ct, "application/json") || body != `{"id":2}` {
			t.Fatalf("POST /orders bob: st=%d ct=%q body=%q", st, ct, body)
		}
		// Order 3 -> 409 Conflict (capacity=2 exhausted)
		st, ct, body = doReq("POST", "/orders", "charlie")
		if st != 409 || !strings.HasPrefix(ct, "application/json") || body != `{"error":"insufficient"}` {
			t.Fatalf("POST /orders charlie: st=%d ct=%q body=%q", st, ct, body)
		}

		// Zero-Poison actor rollback verification across 3 distinct trap kinds!
		st, _, body = doReq("POST", "/probe-body-trap", "")
		if st != 500 || !strings.Contains(body, "SHR-TRAP-DIVZERO") {
			t.Fatalf("bodyTrap: st=%d body=%q", st, body)
		}
		st, _, body = doReq("GET", "/probe", "")
		if st != 200 || body != "count=10" {
			t.Fatalf("after bodyTrap, expected rollback to count=10, got st=%d body=%q", st, body)
		}

		st, _, body = doReq("POST", "/probe-inv-trap", "")
		if st != 500 || !strings.Contains(body, "SHR-TRAP-CONTRACT") {
			t.Fatalf("invariantTrap: st=%d body=%q", st, body)
		}
		st, _, body = doReq("GET", "/probe", "")
		if st != 200 || body != "count=10" {
			t.Fatalf("after invariantTrap, expected rollback to count=10, got st=%d body=%q", st, body)
		}

		st, _, body = doReq("POST", "/probe-ens-trap", "")
		if st != 500 || !strings.Contains(body, "SHR-TRAP-CONTRACT") {
			t.Fatalf("ensuresTrap: st=%d body=%q", st, body)
		}
		st, _, body = doReq("GET", "/probe", "")
		if st != 200 || body != "count=10" {
			t.Fatalf("after ensuresTrap, expected rollback to count=10, got st=%d body=%q", st, body)
		}

		// Trigger clean shutdown via stdin and verify exit code 0!
		_, _ = io.WriteString(stdinPipe, "quit\n")
		_ = stdinPipe.Close()
		if err := cmd.Wait(); err != nil {
			t.Fatalf("expected clean exit 0 on shutdown, got err=%v stdout=%q stderr=%q", err, outBuf.String(), errBuf.String())
		}
		if errBuf.String() != "" {
			t.Fatalf("expected empty stderr on clean shutdown, got %q", errBuf.String())
		}
	})
}

// =============================================================================
// Category 2: Arithmetic, Float64 & Evaluation Order Parity (P0-6, P0-7)
// =============================================================================

func TestDifferential_Category2_ArithmeticFloat64AndEvalOrder(t *testing.T) {
	src := `module diff.cat2_test

struct Counter {
    pub val: Int32,
}

struct IntPair {
    pub left: Int32,
    pub right: Int32,
}

struct CounterPair {
    pub c: Counter,
    pub n: Int32,
}

fn addPair(a: Int32, b: Int32) -> Int32 {
    return a * 10 + b
}

fn bumpSelfAndArg(mut self: Counter, mut arg: Int32) -> Int32 {
    self.val += 10
    arg += 1
    return self.val * 100 + arg
}

fn takeTwoMut(mut a: Int32, mut b: Int32) -> Int32 {
    a += 3
    b += 7
    return a * 100 + b
}

fn addMutAndVal(mut a: Int32, b: Int32) -> Int32 {
    a += b
    return a
}

@test
fn testMinLiteralsAndSignedBoundary() {
    let min32: Int32 = -2147483648
    let max32: Int32 = 2147483647
    let min64: Int64 = -9223372036854775808
    let max64: Int64 = 9223372036854775807

    assert min32 + 1 == -2147483647
    assert max32 - 1 == 2147483646
    assert min32 + max32 == -1
    assert "${min32}" == "-2147483648"
    assert "${max32}" == "2147483647"

    assert min64 + 1 == -9223372036854775807
    assert max64 - 1 == 9223372036854775806
    assert min64 + max64 == -1
    assert "${min64}" == "-9223372036854775808"
    assert "${max64}" == "9223372036854775807"
}

@test
fn testIEEE754Float64AndAntiFMA() {
    let sum = 0.1 + 0.2
    assert "${sum}" == "0.30000000000000004"

    let posZero = 0.0
    let negZero = -0.0
    assert negZero == posZero

    let posInf = 1.0 / posZero
    let negInf = 1.0 / negZero
    let nan = 0.0 / 0.0

    assert posInf > 0.0 && posInf == posInf
    assert negInf < 0.0 && negInf == negInf
    assert posInf != negInf
    assert "${posInf}" == "+Inf"
    assert "${negInf}" == "-Inf"
    assert "${nan}" == "NaN"

    assert nan != nan
    assert !(nan == nan)
    assert !(nan < 0.0)
    assert !(nan > 0.0)
    assert !(nan <= 0.0)
    assert !(nan >= 0.0)

    let x = 1.0000000000000002
    let y = 1.0000000000000002
    let z = -1.0000000000000004
    let res = x * y + z
    assert res == 0.0
}

@test
fn testEvaluationOrderLeftToRightAndCompoundAssign() {
    let mut x = 1
    let r1 = addPair(a: x, b: if true {
        x = 5
        x
    } else {
        0
    })
    assert r1 == 15
    assert x == 5

    let mut y = 1
    let r2 = y + (if true {
        y = 5
        y
    } else {
        0
    })
    assert r2 == 6
    assert y == 5

    let mut a = 1
    a += if true {
        a = 10
        5
    } else {
        0
    }
    assert a == 15

    let mut xs: List<Int32> = [10, 20]
    let mut idx = 0
    xs[idx] += if true {
        idx = 1
        xs[0] = 100
        5
    } else {
        0
    }
    assert xs[0] == 105 && xs[1] == 20 && idx == 1

    let mut c = Counter { val: 2 }
    let mut n = 4
    let r3 = c.bumpSelfAndArg(mut n)
    assert r3 == 1205 && c.val == 12 && n == 5

    let mut p = 10
    let mut q = 20
    let r4 = takeTwoMut(a: mut p, b: mut q)
    assert r4 == 1327 && p == 13 && q == 27

    let mut pair = IntPair { left: 1, right: 2 }
    let r5 = addMutAndVal(a: mut pair.left, b: if true {
        pair.right = 99
        5
    } else {
        0
    })
    assert r5 == 6 && pair.left == 6 && pair.right == 99

    let mut cp = CounterPair { c: Counter { val: 1 }, n: 4 }
    let r6 = cp.c.bumpSelfAndArg(mut cp.n)
    assert r6 == 1105 && cp.c.val == 11 && cp.n == 5
}

@test
fn testI32AddOverflow() {
    let x: Int32 = 2147483647
    let _ = x + 1
}
@test
fn testI32SubOverflow() {
    let x: Int32 = -2147483648
    let _ = x - 1
}
@test
fn testI32DivOverflow() {
    let x: Int32 = -2147483648
    let d: Int32 = -1
    let _ = x / d
}
@test
fn testI32ModOverflow() {
    let x: Int32 = -2147483648
    let d: Int32 = -1
    let _ = x % d
}
@test
fn testI32NegOverflow() {
    let x: Int32 = -2147483648
    let _ = -x
}
@test
fn testI32MulOverflow() {
    let x: Int32 = 2147483647
    let _ = x * 2
}

@test
fn testI64AddOverflow() {
    let x: Int64 = 9223372036854775807
    let _ = x + 1
}
@test
fn testI64SubOverflow() {
    let x: Int64 = -9223372036854775808
    let _ = x - 1
}
@test
fn testI64DivOverflow() {
    let x: Int64 = -9223372036854775808
    let d: Int64 = -1
    let _ = x / d
}
@test
fn testI64ModOverflow() {
    let x: Int64 = -9223372036854775808
    let d: Int64 = -1
    let _ = x % d
}
@test
fn testI64NegOverflow() {
    let x: Int64 = -9223372036854775808
    let _ = -x
}
@test
fn testI64MulOverflow() {
    let x: Int64 = 9223372036854775807
    let _ = x * 2
}

@test
fn testI32DivZero() {
    let z: Int32 = 0
    let _ = 10 / z
}
@test
fn testI32ModZero() {
    let z: Int32 = 0
    let _ = 10 % z
}
@test
fn testI32MinDivZero() {
    let m: Int32 = -2147483648
    let z: Int32 = 0
    let _ = m / z
}
@test
fn testI64DivZero() {
    let z: Int64 = 0
    let _ = 10 / z
}
@test
fn testI64ModZero() {
    let z: Int64 = 0
    let _ = 10 % z
}
`
	prog := checkSingleTestProg(t, src, sir.LayerWorkflow, true)
	assertDiffTestProgram(t, prog, map[string]string{
		"testI32AddOverflow": interp.TrapOverflow,
		"testI32SubOverflow": interp.TrapOverflow,
		"testI32DivOverflow": interp.TrapOverflow,
		"testI32ModOverflow": interp.TrapOverflow,
		"testI32NegOverflow": interp.TrapOverflow,
		"testI32MulOverflow": interp.TrapOverflow,
		"testI64AddOverflow": interp.TrapOverflow,
		"testI64SubOverflow": interp.TrapOverflow,
		"testI64DivOverflow": interp.TrapOverflow,
		"testI64ModOverflow": interp.TrapOverflow,
		"testI64NegOverflow": interp.TrapOverflow,
		"testI64MulOverflow": interp.TrapOverflow,
		"testI32DivZero":     interp.TrapDivZero,
		"testI32ModZero":     interp.TrapDivZero,
		"testI32MinDivZero":  interp.TrapDivZero,
		"testI64DivZero":     interp.TrapDivZero,
		"testI64ModZero":     interp.TrapDivZero,
	})
}

// =============================================================================
// Category 3: MVS CoW, Recursive ADTs, TypeRep & Specialized impl Parity (P0-9, B6)
// =============================================================================

func TestDifferential_Category3_MVSRecursiveADTsTypeRepAndSpecializedImpl(t *testing.T) {
	src := `module diff.cat3_test

interface Show {
    fn show(self) -> String
}

struct Box<T> {
    pub val: T,
}

impl Show for Box<Int32> {
    fn show(self) -> String { return "BoxI32(${self.val})" }
}

impl Show for Box<String> {
    fn show(self) -> String { return "BoxStr(${self.val})" }
}

impl Show for Result<Int32, String> {
    fn show(self) -> String {
        return match self {
            Ok(v) => "ResI32:Ok(${v})",
            Err(e) => "ResI32:Err(${e})",
        }
    }
}

impl Show for Result<Bool, String> {
    fn show(self) -> String {
        return match self {
            Ok(v) => "ResBool:Ok(${v})",
            Err(e) => "ResBool:Err(${e})",
        }
    }
}

fn renderShow<T: Show>(x: T) -> String {
    return x.show()
}

fn fmtAny<T>(x: T) -> String {
    return "${x}"
}

fn nothing<T>() -> Option<T> {
    return None
}

fn checkSameEntries<V>(a: Map<String, V>, b: Map<String, V>) -> Bool {
    return a.sameEntries(b)
}

fn ltOrd<T: Ord>(a: T, b: T) -> Bool {
    return a < b
}

struct Node<T> {
    pub v: T,
    pub next: Option<Node<T>>,
}

enum Tree<T> {
    Leaf(T),
    Branch(List<Tree<T>>),
}

struct Nested {
    pub nums: List<Int32>,
    pub tags: Set<String>,
    pub kv: Map<String, Int32>,
}

actor Cache<T: Show + Eq>(init: T) {
    state cur: T = init

    @exclusive
    pub fn showAndFormat(self) -> String {
        let s = self.cur.show()
        return "${s}|${self.cur}"
    }

    @exclusive
    pub fn isEqualTo(self, other: T) -> Bool {
        return self.cur == other
    }

    pub fn describeNonExclusive(self) -> String
        effects { stateful }
    {
        return self.showAndFormat()
    }
}

@test
fn testMVSCoWNestedIsolationAndWithCapacity() {
    let mut xs: List<Int32> = List.withCapacity(16)
    xs.push(1)
    xs.push(2)
    let mut tags: Set<String> = Set.new()
    tags.insert("a")
    let mut kv: Map<String, Int32> = Map.new()
    kv.insert(key: "k1", value: 10)

    let mut orig = Nested { nums: xs, tags: tags, kv: kv }
    let snap = orig

    orig.nums.push(3)
    orig.nums[0] = 99
    orig.tags.insert("b")
    orig.kv.insert(key: "k2", value: 20)

    assert snap.nums == [1, 2]
    assert orig.nums == [99, 2, 3]
    assert snap.tags.len() == 1 && orig.tags.len() == 2
    assert snap.kv.len() == 1 && orig.kv.len() == 2
}

@test
fn testMapSetOrderEqualityAndGenericSameEntries() {
    let mut m1: Map<String, Int32> = Map.new()
    m1.insert(key: "a", value: 1)
    m1.insert(key: "b", value: 2)

    let mut m2: Map<String, Int32> = Map.new()
    m2.insert(key: "b", value: 2)
    m2.insert(key: "a", value: 1)

    assert m1 != m2
    assert m1.sameEntries(m2)
    assert checkSameEntries(a: m1, b: m2)

    let mut m3: Map<String, Int32> = Map.new()
    m3.insert(key: "a", value: 1)
    m3.insert(key: "b", value: 999)
    assert !checkSameEntries(a: m1, b: m3)

    let mut mf1: Map<String, fn(Int32) -> Int32> = Map.new()
    mf1.insert(key: "f", value: (x) => x + 1)
    let mut mf2: Map<String, fn(Int32) -> Int32> = Map.new()
    mf2.insert(key: "f", value: (x) => x + 1)
    assert !checkSameEntries(a: mf1, b: mf2)

    let mut s1: Set<String> = Set.new()
    s1.insert("x")
    s1.insert("y")
    let mut s2: Set<String> = Set.new()
    s2.insert("y")
    s2.insert("x")
    assert s1 != s2
    assert s1.sameElements(s2)
}

@test
fn testRecursiveADTsEqualityOrderingAndInterpolation() {
    let n1: Node<Int32> = Node { v: 1, next: Some(Node { v: 2, next: None }) }
    let n1Copy: Node<Int32> = Node { v: 1, next: Some(Node { v: 2, next: None }) }
    let n2: Node<Int32> = Node { v: 1, next: Some(Node { v: 3, next: None }) }
    let nShort: Node<Int32> = Node { v: 1, next: None }

    assert n1 == n1Copy
    assert n1 != n2
    assert ltOrd(a: nShort, b: n1)
    assert ltOrd(a: n1, b: n2)
    assert !ltOrd(a: n2, b: n1)
    assert "${n1}" == "Node { v: 1, next: Some(Node { v: 2, next: None }) }"

    let t1: Tree<Int32> = Tree.Branch([Tree.Leaf(1), Tree.Branch([Tree.Leaf(2), Tree.Leaf(3)])])
    let t1Copy: Tree<Int32> = Tree.Branch([Tree.Leaf(1), Tree.Branch([Tree.Leaf(2), Tree.Leaf(3)])])
    let t2: Tree<Int32> = Tree.Branch([Tree.Leaf(1), Tree.Branch([Tree.Leaf(2), Tree.Leaf(4)])])
    let tLeaf: Tree<Int32> = Tree.Leaf(99)

    assert t1 == t1Copy
    assert t1 != t2
    assert ltOrd(a: tLeaf, b: t1)
    assert ltOrd(a: t1, b: t2)
    assert "${t1}" == "Branch([Leaf(1), Branch([Leaf(2), Leaf(3)])])"
}

@test
fn testUnboundedGenericInterpolationFnValueAndSpecializedImpls() {
    assert fmtAny(42) == "42"
    assert fmtAny("hi") == "hi"
    let inc: fn(Int32) -> Int32 = (x) => x + 1
    assert fmtAny(inc) == "<fn>"

    let bi = Box { val: 7 }
    let bs = Box { val: "ok" }
    assert bi.show() == "BoxI32(7)"
    assert bs.show() == "BoxStr(ok)"
    assert renderShow(bi) == "BoxI32(7)"
    assert renderShow(bs) == "BoxStr(ok)"

    let ri: Result<Int32, String> = Ok(9)
    let rb: Result<Bool, String> = Ok(true)
    assert ri.show() == "ResI32:Ok(9)"
    assert rb.show() == "ResBool:Ok(true)"
    assert renderShow(ri) == "ResI32:Ok(9)"
    assert renderShow(rb) == "ResBool:Ok(true)"

    let f: fn() -> Option<Int32> = nothing
    assert f() == None
    assert fmtAny(f) == "<fn>"
}

@test
fn testGenericActorWithInterfaceBoundForwardsTypeRepAndWitness() {
    let ci = Cache(Box { val: 5 })
    assert ci.showAndFormat() == "BoxI32(5)|Box { val: 5 }"
    assert ci.describeNonExclusive() == "BoxI32(5)|Box { val: 5 }"
    assert ci.isEqualTo(Box { val: 5 })
    assert !ci.isEqualTo(Box { val: 6 })

    let cs = Cache(Box { val: "hello" })
    assert cs.showAndFormat() == "BoxStr(hello)|Box { val: hello }"
    assert cs.isEqualTo(Box { val: "hello" })
}
`
	prog := checkSingleTestProg(t, src, sir.LayerWorkflow, true)
	assertDiffTestProgram(t, prog, nil)

	// Bytes CoW + slice + compact + indexing differential check via ModeMain with Fs.
	t.Run("Bytes_MVS_CoW_Slice_Compact_Parity", func(t *testing.T) {
		bytesSrc := `module diff.bytes_main

import std.os.env.{Env}
import std.os.fs.{Fs}
import std.os.io.{Stdio}

struct Holder {
    pub raw: Bytes,
}

pub fn main() -> Result<Unit, String>
    effects { Env, Fs, Stdio, suspends }
{
    let path = Env.get("BYTES_FILE")?
    let b = Fs.readBytes(path).await?
    let mut h = Holder { raw: b }
    let snap = h
    h.raw = b.slice(1..<4).compact()
    let b0 = snap.raw[0]
    let b1 = h.raw[0]
    let l1 = snap.raw.len()
    let l2 = h.raw.len()
    assert l1 == 6 && l2 == 3 && b0 == 97 && b1 == 98
    Stdio.println("BYTES:${l1}:${l2}:${b0}:${b1}")
    return Ok(())
}
`
		tmpDir := t.TempDir()
		sampleFile := filepath.Join(tmpDir, "sample.bin")
		if err := os.WriteFile(sampleFile, []byte("abcdef"), 0o644); err != nil {
			t.Fatalf("write sample.bin: %v", err)
		}
		bProg := checkSingleTestProg(t, bytesSrc, sir.LayerService, false)

		ctx, cancel := context.WithTimeout(context.Background(), 30*time.Second)
		defer cancel()

		var iOut, iErr bytes.Buffer
		host := interp.NewHostRuntime(interp.HostConfig{
			Env:     map[string]string{"BYTES_FILE": sampleFile},
			Stdout:  &iOut,
			Stderr:  &iErr,
			AllowOS: true,
		})
		rt, err := interp.New(bProg, interp.Options{Host: host, Context: ctx})
		if err != nil {
			t.Fatalf("interp.New: %v", err)
		}
		if _, trap := rt.RunMain(ctx, ""); trap != nil {
			t.Fatalf("interp.RunMain trap: %v", trap)
		}

		bOut, bErr, bCode := buildAndRun(t, bProg, codegen.Options{Mode: codegen.ModeMain}, nil, []string{"BYTES_FILE=" + sampleFile})
		if bCode != 0 || bErr != "" {
			t.Fatalf("binary failed: code=%d stderr=%q stdout=%q", bCode, bErr, bOut)
		}
		if strings.ReplaceAll(iOut.String(), "\r\n", "\n") != strings.ReplaceAll(bOut, "\r\n", "\n") {
			t.Fatalf("Bytes stdout mismatch: interp=%q vs binary=%q", iOut.String(), bOut)
		}
		if strings.TrimSpace(bOut) != "BYTES:6:3:97:98" {
			t.Fatalf("unexpected Bytes stdout: %q", bOut)
		}
	})
}

// =============================================================================
// Category 4: Effect Row Polymorphism, Widening, Row SCC & Op-Level <effects R>
//             Torture Suite (P0-1..P0-4, B2, B3)
// =============================================================================

func TestDifferential_Category4_EffectRowPolyWideningSCCAndOpLevel(t *testing.T) {
	src := `module diff.cat4_test

pub effect Who {
    fn name() -> String
}
struct W { label: String }
impl Who for W {
    fn name(self) -> String { return self.label }
}

pub effect Tag {
    fn tag() -> String
}
struct T { label: String }
impl Tag for T {
    fn tag(self) -> String { return self.label }
}

pub effect Wrap {
    fn wrapOp<effects R>(f: fn() -> String effects { R }) -> (fn() -> String effects { R })
}
struct WrapImpl {}
impl Wrap for WrapImpl {
    fn wrapOp<effects R>(self, f: fn() -> String effects { R }) -> (fn() -> String effects { R }) {
        return () => f()
    }
}

pub effect OpRunner {
    fn runOp<effects R>(op: fn() -> String effects { R }, f: fn() -> String effects { Who, R }) -> String effects { R }
}
struct OpRunnerRenamedImpl {
    tag: String,
}
impl OpRunner for OpRunnerRenamedImpl {
    fn runOp<effects S>(self, op: fn() -> String effects { S }, f: fn() -> String effects { Who, S }) -> String effects { S } {
        let _ = op()
        return with { Who: W { label: self.tag } } { f() }
    }
}

actor Runner(tag: String) {
    pub fn invoke<effects R>(self, op: fn() -> String effects { R }, f: fn() -> String effects { Who, R }) -> String effects { R } {
        let _ = op()
        return with { Who: W { label: tag } } { f() }
    }
}

fn applyE<effects E>(x: fn() -> String effects { E }) -> String effects { E } { return x() }
fn wrapBoth<effects E>(op: fn() -> String effects { E }) -> (fn() -> String effects { Who, E }) {
    return () => {
        let a = Who.name()
        let b = op()
        "${a}|${b}"
    }
}
fn idWho(f: fn() -> String effects { Who }) -> (fn() -> String effects { Who }) { return f }
fn idWhoArg(f: fn(fn() -> String effects { Who }) -> String effects { Who }) -> (fn(fn() -> String effects { Who }) -> String effects { Who }) {
    return f
}
fn idMixed<effects E>(f: fn() -> String effects { Who, E }) -> (fn() -> String effects { Who, E }) { return f }
fn idCur(f: fn() -> (fn() -> String effects { Who }) effects { Who }) -> (fn() -> (fn() -> String effects { Who }) effects { Who }) {
    return f
}
fn runG<effects G>(f: fn() -> String effects { G }) -> String effects { G } { return f() }

fn hostI1<effects E>(
    op: fn() -> String effects { E },
    k: fn(fn() -> String effects { E }) -> (fn() -> String effects { Who }),
) -> String effects { E } {
    let b = () => op()
    let c = k(b)
    return with { Who: W { label: "INNER" } } { c() }
}

fn hostI2<effects E>(
    op: fn() -> String effects { E },
    k: fn(fn() -> String effects { E }) -> (fn() -> String effects { Who }),
) -> String effects { E } {
    let b = () => {
        let d = () => op()
        return with { Who: W { label: "INNER2" } } { d() }
    }
    let c = k(b)
    return with { Who: W { label: "INNER1" } } { c() }
}

fn hostI3<effects E>(
    op: fn() -> String effects { E },
    k: fn(fn() -> String effects { E }) -> (fn() -> String effects { Who }),
) -> String effects { E } {
    let b = () => op()
    let c = k(b)
    let r1 = with { Who: W { label: "INNER" } } { b() }
    let r2 = with { Who: W { label: "INNER" } } { c() }
    return "${r1}|${r2}"
}

fn hostI4<effects E>(
    op: fn() -> String effects { E },
    k: fn(fn() -> String effects { E }) -> (fn() -> String effects { Who }),
) -> String effects { Who, E } {
    let b = () => op()
    let c = k(b)
    return c()
}

fn makeHostClosureI4<effects E>(
    op: fn() -> String effects { E },
    k: fn(fn() -> String effects { E }) -> (fn() -> String effects { Who }),
) -> (fn() -> String effects { Who }) {
    let b = () => op()
    return k(b)
}

fn hostI5<effects E>(
    op: fn() -> String effects { E },
    k: fn(fn() -> String effects { E }) -> (fn() -> String effects { Who }),
) -> String effects { E } {
    let b = () => op()
    let c = k(b)
    let c2 = () => c()
    return with { Who: W { label: "INNER" } } { c2() }
}

fn hostI6<effects E>(
    op: fn() -> String effects { E },
    k: fn(fn(fn() -> String effects { E }) -> String effects { E }) -> (fn(fn() -> String effects { Who }) -> String effects { Who }),
) -> String effects { E } {
    let _ = op
    let g: fn(fn() -> String effects { E }) -> String effects { E } = applyE
    let c = k(g)
    return with { Who: W { label: "INNER" } } { c(() => Who.name()) }
}

fn innerI7<effects F, effects E>(
    op: fn() -> String effects { F },
    k: fn(fn() -> String effects { F }) -> (fn() -> String effects { Who, E }),
) -> String effects { E } {
    let b = () => op()
    let c = k(b)
    return with { Who: W { label: "INNER" } } { c() }
}

fn outerI7<effects E>(op: fn() -> String effects { E }) -> String effects { E } {
    let wb = wrapBoth(op)
    return innerI7(op: wb, k: (g: fn() -> String effects { Who, E }) => idMixed(g))
}

fn hostI8<effects E>(
    op: fn() -> String effects { E },
    k: fn(fn() -> (fn() -> String effects { E }) effects { E }) -> (fn() -> (fn() -> String effects { Who }) effects { Who }),
) -> String effects { E } {
    let b = () => {
        let _ = op()
        return () => op()
    }
    let c = k(b)
    let d = with { Who: W { label: "INNER1" } } { c() }
    return with { Who: W { label: "INNER2" } } { d() }
}

@test
fn testI1ThroughI8Passing() {
    let r = with { Who: W { label: "OUTER" } } {
        let v1 = hostI1(op: () => Who.name(), k: idWho)
        let v2 = hostI2(op: () => Who.name(), k: idWho)
        let v3 = hostI3(op: () => Who.name(), k: idWho)
        let v4Same = hostI4(op: () => Who.name(), k: idWho)
        let v5 = hostI5(op: () => Who.name(), k: idWho)
        let v6 = hostI6(op: () => Who.name(), k: idWhoArg)
        let v7 = outerI7(() => Who.name())
        let v8 = hostI8(op: () => Who.name(), k: idCur)
        "${v1};${v2};${v3};${v4Same};${v5};${v6};${v7};${v8}"
    }
    assert r == "INNER;INNER1;OUTER|INNER;OUTER;INNER;INNER;INNER|OUTER;INNER2"

    let c4 = with { Who: W { label: "CONSTRUCT" } } {
        makeHostClosureI4(op: () => Who.name(), k: idWho)
    }
    let v4Call = with { Who: W { label: "DYNAMIC" } } { c4() }
    assert v4Call == "DYNAMIC"
}

struct FnBox<T> { pub f: T }

fn runMixed<effects R>(
    op: fn() -> String effects { R },
    c: fn() -> String effects { Who, R },
) -> String effects { R } {
    let _ = op()
    return with { Who: W { label: "INNER" } } { c() }
}

fn hostJ1J2<effects E>(
    op: fn() -> String effects { E },
    k: fn(fn() -> String effects { E }) -> (fn() -> String effects { Who }),
) -> String effects { E } {
    let b = () => op()
    let c = k(b)
    let a = with { Who: W { label: "A" } } { c() }
    let z = with { Who: W { label: "B" } } { c() }
    return "${a}|${z}"
}

fn hostJ3<effects E>(
    flag: Bool,
    op: fn() -> String effects { E },
    k: fn(fn() -> String effects { E }) -> (fn() -> String effects { Who }),
) -> String effects { E } {
    let b = () => op()
    let cLet: fn() -> String effects { Who, E } = k(b)
    let pLet: fn() -> String effects { Who, E } = () => op()
    let rLet1 = with { Who: W { label: "INNER" } } { cLet() }
    let rLet2 = with { Who: W { label: "INNER" } } { pLet() }

    let cIf = if flag { k(b) } else { () => op() }
    let rIf = with { Who: W { label: "INNER" } } { cIf() }

    let mut m: fn() -> String effects { Who, E } = () => op()
    m = k(b)
    let rAssign = with { Who: W { label: "INNER" } } { m() }

    let cBox: fn() -> String effects { Who, E } = k(b)
    let bx: FnBox<fn() -> String effects { Who, E }> = FnBox { f: cBox }
    let rBox = with { Who: W { label: "INNER" } } { bx.f() }

    let opt: Option<fn() -> String effects { Who, E }> = Some(k(b))
    let rOpt = match opt { Some(f) => with { Who: W { label: "INNER" } } { f() }, None => "N" }

    let res: Result<fn() -> String effects { Who, E }, String> = Ok(k(b))
    let rRes = match res { Ok(f) => with { Who: W { label: "INNER" } } { f() }, Err(e) => e }

    let rArg = runMixed(op: op, c: k(b))
    return "${rLet1}|${rLet2}|${rIf}|${rAssign}|${rBox}|${rOpt}|${rRes}|${rArg}"
}

@test
fn testJ1J2J3() {
    let r = with { Who: W { label: "OUTER" } } {
        let a = hostJ1J2(op: () => Who.name(), k: idWho)
        let b = hostJ3(flag: true, op: () => Who.name(), k: idWho)
        let c = hostJ3(flag: false, op: () => Who.name(), k: idWho)
        "${a}::${b}::${c}"
    }
    assert r == "A|B::INNER|OUTER|INNER|INNER|INNER|INNER|INNER|INNER::INNER|OUTER|OUTER|INNER|INNER|INNER|INNER|INNER"
}

fn hostR3<effects E>(flag: Bool, op: fn() -> String effects { E }) -> String effects { E } {
    let mk = () => () => op()
    let mk2 = () => {
        let _ = op()
        return () => op()
    }
    let c = if flag { mk } else { mk2 }
    let d: fn() -> String effects { Who, E } = c()
    return with { Who: W { label: "INNER" } } { d() }
}

fn buildR4<effects R>(op: fn() -> String effects { R }, mk: fn() -> (fn() -> String effects { R }) effects { R }) -> String effects { R } {
    let _ = op()
    let d: fn() -> String effects { Who, R } = mk()
    return with { Who: W { label: "INNER" } } { d() }
}

fn seqTwoRowsR10<effects A, effects B>(
    a: fn() -> String effects { A },
    mk: fn() -> (fn() -> String effects { B }) effects { A, B },
) -> String effects { A, B } {
    let _ = a()
    let d: fn() -> String effects { Who, B } = mk()
    return with { Who: W { label: "INNER" } } { d() }
}

fn hostR5R6R7R8<effects E>(op: fn() -> String effects { E }) -> String effects { E } {
    let w5: fn() -> (fn() -> String effects { E }) effects { E } = () => () => op()
    let d5: fn() -> String effects { Who, E } = w5()
    let r5 = with { Who: W { label: "INNER" } } { d5() }

    let mk6 = () => {
        let _ = Who.name()
        return () => op()
    }
    let w6: fn() -> (fn() -> String effects { E }) effects { Who, E } = mk6
    let d6: fn() -> String effects { Who, E } = with { Who: W { label: "INNER" } } { w6() }
    let r6 = with { Who: W { label: "INNER" } } { d6() }

    let g7: fn(fn() -> String effects { E }) -> (fn() -> String effects { E }) effects { E } = (x) => () => x()
    let d7: fn() -> String effects { Who, E } = g7(op)
    let r7 = with { Who: W { label: "INNER" } } { d7() }

    let xs8: List<fn() -> (fn() -> String effects { E }) effects { E }> = [() => () => op()]
    let r8 = match xs8.get(0) {
        Some(m) => {
            let d8: fn() -> String effects { Who, E } = m()
            with { Who: W { label: "INNER" } } { d8() }
        },
        None => "NONE",
    }

    let r4 = buildR4(op: op, mk: () => () => op())
    let r10 = seqTwoRowsR10(a: op, mk: () => () => op())
    return "${r4}|${r5}|${r6}|${r7}|${r8}|${r10}"
}

fn hostT0T1<effects E>(
    op: fn() -> String effects { E },
    k2: fn(fn() -> (fn() -> String effects { E }) effects { E }) -> (fn() -> (fn() -> String effects { E }) effects { Who }),
) -> String effects { E } {
    let b = () => {
        let a = op()
        return () => {
            let z = op()
            return "${a}|${z}"
        }
    }
    let cCtl = k2(b)
    let dCtl: fn() -> String effects { Who, E } = with { Who: W { label: "INNER" } } { cCtl() }
    let rCtl = with { Who: W { label: "INNER2" } } { dCtl() }

    let cWid: fn() -> (fn() -> String effects { E }) effects { Who, E } = k2(b)
    let dWid: fn() -> String effects { Who, E } = with { Who: W { label: "INNER" } } { cWid() }
    let rWid = with { Who: W { label: "INNER2" } } { dWid() }

    return "${rCtl}::${rWid}"
}

@test
fn testR3ThroughR10AndT0T1() {
    let out = with { Who: W { label: "OUTER" } } {
        let r3a = hostR3(flag: true, op: () => Who.name())
        let r3b = hostR3(flag: false, op: () => Who.name())
        let rest = hostR5R6R7R8(() => Who.name())
        let t01 = hostT0T1(op: () => Who.name(), k2: idCur)
        "${r3a}|${r3b};${rest};${t01}"
    }
    assert out == "OUTER|OUTER;OUTER|OUTER|OUTER|OUTER|OUTER|OUTER;INNER|OUTER::INNER|OUTER"
}

fn hostS1ThroughS5<effects E>(
    op: fn() -> String effects { E },
    k: fn(fn() -> String effects { E }) -> (fn() -> String effects { Who }),
) -> String effects { suspends, E } {
    let b = () => op()

    let s1Fn: fn() -> String effects { Who, E } = k(b)
    let s1Box: FnBox<fn() -> String effects { Who, E }> = FnBox { f: s1Fn }
    let rBox = with { Who: W { label: "B_IN" } } { (s1Box.f)() }

    let mut m: Map<String, fn() -> String effects { Who, E }> = Map.new()
    m.insert(key: "a", value: k(b))
    let rMap = match m.get("a") {
        Some(c) => with { Who: W { label: "INNER" } } { c() },
        None => "N",
    }

    let mut xs: List<fn() -> String effects { Who, E }> = [() => op()]
    xs[0] = k(b)
    let rIdx = match xs.get(0) {
        Some(c) => with { Who: W { label: "INNER" } } { c() },
        None => "N",
    }

    let gOk: fn() -> Result<fn() -> String effects { Who, E }, String> = () => {
        let r: Result<fn() -> String effects { Who }, String> = Ok(k(b))
        let f = r?
        return Ok(f)
    }
    let rTryOk = match gOk() {
        Ok(c) => with { Who: W { label: "OK_IN" } } { c() },
        Err(e) => e,
    }

    let gErr: fn() -> Result<String, fn() -> String effects { Who, E }> = () => {
        let r: Result<String, fn() -> String effects { Who }> = Err(k(b))
        let v = r?
        return Ok(v)
    }
    let rTryErr = match gErr() {
        Ok(s) => s,
        Err(c) => with { Who: W { label: "ERR_IN" } } { c() },
    }

    let mk2: fn() -> (fn() -> (fn() -> String effects { Who })) = () => () => k(b)
    let w2: fn() -> (fn() -> (fn() -> String effects { Who, E })) = mk2
    let c2 = w2()()
    let rNested = with { Who: W { label: "INNER" } } { c2() }

    let runner = Runner("M_IN")
    let rMethod = runner.invoke(op: op, f: k(b))
    let rEffOp = with { OpRunner: OpRunnerRenamedImpl { tag: "E_IN" } } {
        OpRunner.runOp(op: op, f: k(b))
    }

    let cPoly: fn() -> String effects { Who, E } = k(b)
    let rPoly = with { Who: W { label: "P_IN" } } { runG(cPoly) }

    let rSpawn = task scope {
        let t: Task<fn() -> String effects { Who, E }> = spawn { k(b) }
        let cSp = t.await
        with { Who: W { label: "SP_IN" } } { cSp() }
    }

    return "${rBox}|${rMap}|${rIdx}|${rTryOk}|${rTryErr}|${rNested}|${rMethod}|${rEffOp}|${rPoly}|${rSpawn}"
}

@test
fn testS1ThroughS5AndOpLevelB3() {
    let out = with { Who: W { label: "OUTER" } } {
        hostS1ThroughS5(op: () => Who.name(), k: idWho).await
    }
    assert out == "B_IN|INNER|INNER|OK_IN|ERR_IN|INNER|M_IN|E_IN|P_IN|SP_IN"
}

fn innerWiden<effects R>(f: fn() -> String effects { Who, R }) -> String effects { R } {
    return with { Who: W { label: "INNER" } } { f() }
}
fn hostDirect<effects E>(op: fn() -> String effects { E }) -> String effects { E } {
    let a = innerWiden(op)
    let b = innerWiden(() => op())
    let d1: fn() -> String effects { Who, E } = op
    let c = with { Who: W { label: "INNER" } } { d1() }
    let d2: fn() -> String effects { Who, E } = () => op()
    let d = with { Who: W { label: "INNER" } } { d2() }
    return "${a}|${b}|${c}|${d}"
}

@test
fn testDirectOpWidenVsEtaExpanded() {
    let out = with { Who: W { label: "OUTER" } } { hostDirect(() => Who.name()) }
    assert out == "OUTER|OUTER|OUTER|OUTER"
}

fn both<effects R>(
    a: fn() -> String effects { R },
    b: fn() -> String effects { R },
) -> String effects { R } {
    let x = a()
    let y = b()
    return "${x}|${y}"
}

fn callerB2<effects E>(f: fn() -> String effects { E }) -> String effects { Who, E } {
    let g: fn() -> String effects { Who, E } = () => {
        let w = Who.name()
        let e = f()
        "${w}+${e}"
    }
    return @why("override Who inside callerB2") with { Who: W { label: "B2_IN" } } {
        both(a: f, b: g)
    }
}

fn twoB2<effects A, effects B>(
    a: fn() -> String effects { A },
    b: fn() -> String effects { B },
) -> String effects { A, B } {
    let x = a()
    let y = b()
    return "${x}/${y}"
}

@test
fn testOpusB2UnifiedAndDuplicateRows() {
    let r1 = with { Who: W { label: "OUTER" } } {
        callerB2(() => Who.name())
    }
    assert r1 == "OUTER|B2_IN+OUTER"

    let r2 = with { Who: W { label: "W_OUT" }, Tag: T { label: "T_OUT" } } {
        callerB2(() => Tag.tag())
    }
    assert r2 == "T_OUT|B2_IN+T_OUT"

    let r3 = with { Who: W { label: "SAME" } } {
        twoB2(a: () => Who.name(), b: () => Who.name())
    }
    assert r3 == "SAME/SAME"
}

fn recGrowing<effects E>(op: fn() -> String effects { E }, n: Int32) -> String effects { E } {
    if n == 0 {
        return op()
    }
    let w = wrapBoth(op)
    return with { Who: W { label: "R${n}" } } {
        recGrowing(op: w, n: n - 1)
    }
}

fn loopE<effects E>(op: fn() -> String effects { E }, n: Int32) -> String effects { E } {
    if n == 0 {
        return op()
    }
    return with { Who: W { label: "L${n}" } } {
        loopE(op: op, n: n - 1)
    }
}

@test
fn testGrowingRowSCCAndNonGrowingRecursion() {
    let rGrow = with { Who: W { label: "OUTER" } } {
        recGrowing(op: () => Who.name(), n: 2)
    }
    assert rGrow == "R1|R2|OUTER"

    let rLoop = with { Who: W { label: "OUTER" } } {
        loopE(op: () => Who.name(), n: 3)
    }
    assert rLoop == "OUTER"
}

@test
fn testOpLevelWrapOpEscape() {
    let wrapped = with { Who: W { label: "WRAP" }, Wrap: WrapImpl {} } {
        Wrap.wrapOp(() => Who.name())
    }
    let res = with { Who: W { label: "CALL" } } {
        wrapped()
    }
    assert res == "CALL"
}

pub effect Store {
    fn beginTx() -> Result<Store, String>
    fn read(key: String) -> Int32
        requires key.len() > 0
        ensures result >= 0
}

struct MemTx { tag: String, val: Int32 }
impl Store for MemTx {
    fn beginTx(self) -> Result<MemTx, String> { return Ok(self) }
    fn read(self, key: String) -> Int32 {
        let _ = key
        return self.val
    }
}

struct FormBPool { base: Int32 }
impl Store for FormBPool {
    fn beginTx(self) -> Result<MemTx, String> { return Ok(MemTx { tag: "formB", val: self.base * 10 }) }
    fn read(self, key: String) -> Int32 {
        let _ = key
        return self.base
    }
}

struct FormAPool { base: Int32 }
impl Store for FormAPool {
    fn beginTx(self) -> Result<Store, String> {
        let tx = MemTx { tag: "formA", val: self.base * 20 }
        return Ok(tx)
    }
    fn read(self, key: String) -> Int32 {
        let _ = key
        return self.base
    }
}

actor AuditLog() {
    state entries: List<String> = []
    @exclusive pub fn append(self, s: String) { self.entries.push(s) }
    @exclusive pub fn items(self) -> List<String> { return self.entries }
}

struct LoggingStore {
    log: AuditLog,
}
impl Store for LoggingStore effects { Store, stateful } {
    fn beginTx(self) -> Result<Store, String> effects { Store, stateful } {
        self.log.append("beginTx")
        return Store.beginTx()
    }
    fn read(self, key: String) -> Int32 effects { Store, stateful } {
        self.log.append("read:${key}")
        return Store.read(key)
    }
}

fn copyViaModeB(src: Store, dst: Store) -> Int32 effects { uses(src), uses(dst) } {
    return src.read("a") + dst.read("b")
}

@test
fn testModeBFormAFormBAndDecoratorPassThrough() -> Result<Unit, String> {
    let s1 = FormBPool { base: 3 }
    let s2 = FormAPool { base: 4 }
    assert copyViaModeB(src: s1, dst: s2) == 7

    let vB = with { Store: s1 } {
        let tx = Store.beginTx()?
        Ok(tx.read("k"))
    }?
    assert vB == 30

    let vA = with { Store: s2 } {
        let tx = Store.beginTx()?
        Ok(tx.read("k"))
    }?
    assert vA == 80

    let audit = AuditLog()
    let vDec = with { Store: s1 } {
        @why("decorator wrapping Store")
        with { Store: LoggingStore { log: audit } } {
            let tx = Store.beginTx()?
            let direct = Store.read("direct")
            let fromTx = tx.read("viaTx")
            Ok(direct + fromTx)
        }
    }?
    assert vDec == 33
    assert audit.items() == ["beginTx", "read:direct"]
    return Ok(())
}

@test
fn testEffectBoundaryRequiresTrap() {
    let s = FormBPool { base: 5 }
    with { Store: s } {
        let _ = Store.read("")
    }
}

@test
fn testEffectBoundaryEnsuresTrap() {
    let s = FormBPool { base: -7 }
    with { Store: s } {
        let _ = Store.read("ok")
    }
}
`
	prog := checkSingleTestProg(t, src, sir.LayerWorkflow, true)
	assertDiffTestProgram(t, prog, map[string]string{
		"testEffectBoundaryRequiresTrap": interp.TrapContract,
		"testEffectBoundaryEnsuresTrap":  interp.TrapContract,
	})
}

// =============================================================================
// Category 5: Concurrency, Actors, Contracts, Depth 1024, Lazy old()/Range,
//             Const-Init Trap & Reproducible Binary Check (P1-1..P1-6)
// =============================================================================

func TestDifferential_Category5_ConcurrencyActorsContractsDepthAndDeterminism(t *testing.T) {
	t.Run("TaskScope_Actors_Depth1024_LazyOld_HugeRange", func(t *testing.T) {
		src := `module diff.cat5_test

effect Hop {
    fn dec(n: Int32) -> Int32
    fn run<effects R>(f: fn() -> Int32 effects { R }) -> Int32 effects { R }
}

struct HopImpl {}
impl Hop for HopImpl {
    fn dec(self, n: Int32) -> Int32 {
        return n - 1
    }
    fn run<effects R>(self, f: fn() -> Int32 effects { R }) -> Int32 effects { R } {
        return f()
    }
}

fn depthDirect(n: Int32) -> Int32 {
    if n == 0 {
        return 0
    }
    return depthDirect(n - 1) + 1
}

fn depthEff(n: Int32) -> Int32 effects { Hop } {
    if n == 0 {
        return 0
    }
    let next = Hop.dec(n)
    return depthEff(next) + 1
}

fn depthEffOpRec(n: Int32) -> Int32 effects { Hop } {
    if n == 0 {
        return 0
    }
    return Hop.run(() => depthEffOpRec(n - 1)) + 1
}

fn safeAvgLazyOld(sum: Int32, n: Int32) -> Int32
    requires n >= 0
    ensures n == 0 || old(sum / n) >= 0
{
    if n == 0 {
        return 0
    }
    return sum / n
}

fn checkForallAndMatchEnsures(xs: List<Int32>) -> Result<Int32, String>
    ensures match result {
        Ok(total) => total >= 0 && forall i in 0..<xs.len() => xs[i] >= 0,
        Err(_) => exists i in 0..<xs.len() => xs[i] < 0,
    }
{
    let mut sum = 0
    for x in xs {
        if x < 0 {
            return Err("negative")
        }
        sum += x
    }
    return Ok(sum)
}

actor SafeVault(limit: Int32) requires limit > 0 {
    state bal: Int32 = 10
    invariant self.bal >= 0 && self.bal <= limit

    @exclusive pub fn divZeroInBody(self) -> Int32 {
        self.bal = 12
        let z: Int32 = 0
        return 1 / z
    }

    @exclusive pub fn violateInvariant(self) -> Int32 {
        self.bal = limit + 5
        return self.bal
    }

    @exclusive pub fn violateEnsures(self) -> Int32
        ensures result == old(self.bal) + 1
    {
        self.bal += 2
        return self.bal
    }
}

@test
fn testDepth1022Passes() {
    assert depthDirect(1022) == 1022
}

@test
fn testDepth1023TrapsStackOverflow() {
    let _ = depthDirect(1023)
}

@test
fn testEffectOpNoDoubleCount_1022Passes() {
    let r = with { Hop: HopImpl {} } {
        depthEff(1022)
    }
    assert r == 1022
}

@test
fn testEffectOpNoDoubleCount_1023TrapsStackOverflow() {
    let _ = with { Hop: HopImpl {} } {
        depthEff(1023)
    }
}

@test
fn testEffectOpRecNoDoubleCount_340Passes() {
    let r = with { Hop: HopImpl {} } {
        depthEffOpRec(340)
    }
    assert r == 340
}

@test
fn testEffectOpRecNoDoubleCount_341TrapsStackOverflow() {
    let _ = with { Hop: HopImpl {} } {
        depthEffOpRec(341)
    }
}

@test
fn testLazyOldAndEnsuresForallMatch() -> Result<Unit, String> {
    assert safeAvgLazyOld(sum: 100, n: 0) == 0
    assert safeAvgLazyOld(sum: 100, n: 4) == 25
    let okSum = checkForallAndMatchEnsures([1, 2, 3])?
    assert okSum == 6
    assert checkForallAndMatchEnsures([1, -2, 3]) == Err("negative")
    return Ok(())
}

fn findInHugeRange(big: Int64) -> Int64 {
    for i in 0..<big {
        if i == 7 {
            return i
        }
    }
    return -1
}

@test
fn testLazyHugeInt64RangeEarlyReturnAndExists() {
    let big: Int64 = 9000000000000000000
    assert findInHugeRange(big) == 7
    assert exists k in 0..<big => k == 42
}

fn earlyReturnCancelsInfiniteSibling() -> Result<Int32, String>
    effects { suspends }
{
    return task scope {
        let _spin = spawn {
            let mut i = 0
            while true {
                i += 1
            }
            i
        }
        let err: Result<Int32, String> = Err("cancelled-ok")
        let _ = err?
        Ok(0)
    }
}

@test
fn testTaskScopeEarlyReturnCancelsInfiniteLoopSibling() {
    let r = earlyReturnCancelsInfiniteSibling().await
    assert r == Err("cancelled-ok")
}

@test
fn testTaskScopeSiblingInfiniteLoopCancelledByDivZero() {
    let _ = task scope {
        let _spin = spawn {
            let mut i = 0
            while true {
                i += 1
            }
            i
        }
        let _boom = spawn {
            let z: Int32 = 0
            1 / z
        }
        _boom.await + _spin.await
    }
}

fn childDivZeroBeatsEarlyReturnHelper() -> Result<Int32, String>
    effects { suspends }
{
    return task scope {
        let _boom = spawn {
            let z: Int32 = 0
            1 / z
        }
        let _spin = spawn {
            let mut k = 0
            while true {
                k += 1
            }
            k
        }
        let _ = _boom.await
        let err: Result<Int32, String> = Err("early")
        let _ = err?
        Ok(1)
    }
}

@test
fn testTaskScopeRootTrapBeatsEarlyReturnAndCancel() {
    let _ = childDivZeroBeatsEarlyReturnHelper().await
}

@test
fn testActorBodyTrap() {
    let v = SafeVault(50)
    let _ = v.divZeroInBody()
}

@test
fn testActorInvariantTrap() {
    let v = SafeVault(50)
    let _ = v.violateInvariant()
}

@test
fn testActorEnsuresTrap() {
    let v = SafeVault(50)
    let _ = v.violateEnsures()
}
`
		prog := checkSingleTestProg(t, src, sir.LayerWorkflow, true)
		assertDiffTestProgram(t, prog, map[string]string{
			"testDepth1023TrapsStackOverflow":                   interp.TrapStackOverflow,
			"testEffectOpNoDoubleCount_1023TrapsStackOverflow":  interp.TrapStackOverflow,
			"testEffectOpRecNoDoubleCount_341TrapsStackOverflow": interp.TrapStackOverflow,
			"testTaskScopeSiblingInfiniteLoopCancelledByDivZero": interp.TrapDivZero,
			"testTaskScopeRootTrapBeatsEarlyReturnAndCancel":     interp.TrapDivZero,
			"testActorBodyTrap":                                 interp.TrapDivZero,
			"testActorInvariantTrap":                            interp.TrapContract,
			"testActorEnsuresTrap":                              interp.TrapContract,
		})
	})

	// Topological const-init trap parity (`failed to initialize const` + SHR-TRAP-DIVZERO).
	t.Run("TopologicalConstInitTrapParity", func(t *testing.T) {
		src := `module diff.const_trap

const A: Int32 = B + 1
const B: Int32 = 10 / C
const C: Int32 = 0

pub fn main() {
    let _ = A
}
`
		prog := checkSingleTestProg(t, src, sir.LayerService, false)
		_, stderr, code := assertDiffMainProgram(t, prog, "", nil, nil)
		if code != 1 {
			t.Fatalf("expected exit 1, got %d", code)
		}
		if !strings.Contains(stderr, "failed to initialize const") || !strings.Contains(stderr, "SHR-TRAP-DIVZERO") {
			t.Fatalf("expected const init + SHR-TRAP-DIVZERO in stderr, got %q", stderr)
		}
	})

	// Reproducible binary check: building the exact same program twice into two
	// separate output paths produces byte-for-byte identical binaries!
	t.Run("ReproducibleBinaryByteForByteIdentical", func(t *testing.T) {
		src := `module diff.repro

import std.os.io.{Stdio}

const ANSWER: Int32 = 42

pub fn main() effects { Stdio } {
    Stdio.println("repro:${ANSWER}")
}
`
		prog := checkSingleTestProg(t, src, sir.LayerService, false)
		opts := codegen.Options{Mode: codegen.ModeMain}
		assertGeneratedOutputPureAndDeterministic(t, prog, opts)

		dir1 := t.TempDir()
		dir2 := t.TempDir()
		bin1 := filepath.Join(dir1, exeName("repro_a"))
		bin2 := filepath.Join(dir2, exeName("repro_b"))

		ctx, cancel := context.WithTimeout(context.Background(), 30*time.Second)
		defer cancel()

		if _, err := codegen.Build(ctx, prog, codegen.BuildOptions{Options: opts, OutputPath: bin1}); err != nil {
			t.Fatalf("build 1 failed: %v", err)
		}
		if _, err := codegen.Build(ctx, prog, codegen.BuildOptions{Options: opts, OutputPath: bin2}); err != nil {
			t.Fatalf("build 2 failed: %v", err)
		}

		b1, err := os.ReadFile(bin1)
		if err != nil {
			t.Fatalf("read bin1: %v", err)
		}
		b2, err := os.ReadFile(bin2)
		if err != nil {
			t.Fatalf("read bin2: %v", err)
		}
		if !bytes.Equal(b1, b2) {
			t.Fatalf("reproducible binary mismatch: len(bin1)=%d vs len(bin2)=%d (bytes differ)", len(b1), len(b2))
		}
	})
}

// =============================================================================
// Category 7: Phase 4 Opus Audit #1 Regression Differential Suite
//             (P0-1..P0-4, P1-1..P1-5, P2-1..P2-4)
// =============================================================================

func TestDifferential_Category7_Audit1Regressions(t *testing.T) {
	// P0-1: On-demand memoized const initialization across functions, cross-module
	// functions, and string interpolation.
	t.Run("P0_1_OnDemandConstInit", func(t *testing.T) {
		manifest := &sir.Manifest{
			PackageName: "const_ondemand",
			Layers: sir.LayerConfig{
				Domain: []string{"**/*.sheer"},
			},
		}
		modA := `module a.first

import b.second.{getRemote}

const VIA_LOCAL_FN: Int32 = getLocal()
const VIA_INTERP: String = "x${LATER_NUM}"
const VIA_REMOTE_FN: Int32 = getRemote()
const LATER_NUM: Int32 = 42

fn getLocal() -> Int32 {
    return LATER_NUM
}

@test
fn testOnDemandConstInit() {
    assert VIA_LOCAL_FN == 42
    assert VIA_REMOTE_FN == 21
    assert VIA_INTERP == "x42"
}
`
		modB := `module b.second

pub const REMOTE_VAL: Int32 = 21

pub fn getRemote() -> Int32 {
    return REMOTE_VAL
}
`
		prog := sir.CheckFiles(manifest, []*sir.FileInput{
			{RelPath: "a/first_test.sheer", Source: modA, Layer: sir.LayerDomain, IsTestFile: true},
			{RelPath: "b/second.sheer", Source: modB, Layer: sir.LayerDomain, IsTestFile: false},
		}, sir.CheckOptions{})
		if cst.HasErrors(prog.Diagnostics) {
			t.Fatalf("SIR errors: %+v", prog.Diagnostics)
		}
		assertDiffTestProgram(t, prog, nil)
	})

	// P2-3: Exact const-init trap text parity (no double trap prefix, exact failing
	// top-level const name in chain).
	t.Run("P2_3_ConstInitTrapExactParity", func(t *testing.T) {
		src := `module diff.const_chain_trap

const A: Int32 = readB()
const B: Int32 = 10 / C
const C: Int32 = 0

fn readB() -> Int32 {
    return B
}

pub fn main() {
    let _ = A
}
`
		prog := checkSingleTestProg(t, src, sir.LayerService, false)
		_, stderr, code := assertDiffMainProgram(t, prog, "", nil, nil)
		if code != 1 {
			t.Fatalf("expected exit 1, got %d", code)
		}
		if !strings.HasPrefix(stderr, "failed to initialize const diff.const_chain_trap.A: ") {
			t.Fatalf("expected stderr to start with exact const A prefix, got %q", stderr)
		}
		if strings.Count(stderr, "SHR-TRAP-DIVZERO") != 1 {
			t.Fatalf("expected exactly one SHR-TRAP-DIVZERO marker (no double prefix), got %q", stderr)
		}
	})

	// P0-2: Generic interface bound method calls (concrete arg, distinct type param U,
	// and same-named type param T).
	t.Run("P0_2_GenericInterfaceBoundMethods", func(t *testing.T) {
		src := `module diff.generic_iface_test

interface Codec<T> {
    fn enc(self, x: T) -> String
    fn id(self, x: T) -> T
}

struct IntCodec {}
impl Codec<Int32> for IntCodec {
    fn enc(self, x: Int32) -> String { return "i:${x}" }
    fn id(self, x: Int32) -> Int32 { return x + 1 }
}

struct StrCodec {}
impl Codec<String> for StrCodec {
    fn enc(self, x: String) -> String { return "s:${x}" }
    fn id(self, x: String) -> String { return "${x}!" }
}

fn rtConcrete<C: Codec<Int32>>(c: C, v: Int32) -> String {
    let v2 = c.id(v)
    return c.enc(v2)
}

fn rtDistinct<U, C: Codec<U>>(v: U, c: C) -> String {
    let v2 = c.id(v)
    return c.enc(v2)
}

fn rtSameName<T, C: Codec<T>>(v: T, c: C) -> String {
    let v2 = c.id(v)
    return c.enc(v2)
}

@test
fn testGenericInterfaceBounds() {
    let ic = IntCodec {}
    let sc = StrCodec {}
    let n1: Int32 = 41
    let n2: Int32 = 9
    let n3: Int32 = 99
    assert rtConcrete(c: ic, v: n1) == "i:42"
    assert rtDistinct(v: n2, c: ic) == "i:10"
    assert rtDistinct(v: "hi", c: sc) == "s:hi!"
    assert rtSameName(v: n3, c: ic) == "i:100"
    assert rtSameName(v: "ok", c: sc) == "s:ok!"
}
`
		prog := checkSingleTestProg(t, src, sir.LayerDomain, true)
		assertDiffTestProgram(t, prog, nil)
	})

	// P0-3: Effect row inside nominal / struct type argument (all 3 Opus cases).
	t.Run("P0_3_EffectRowInsideNominalStructArg", func(t *testing.T) {
		src := `module diff.row_in_struct_test

effect Who {
    fn who() -> String
}

effect Tag {
    fn tag() -> String
}

effect BoxRunner {
    fn bx<effects R>(b: FnBox<fn() -> String effects { R }>) -> String effects { R }
}

struct WhoImpl { name: String }
impl Who for WhoImpl {
    fn who(self) -> String { return self.name }
}

struct TagImpl { label: String }
impl Tag for TagImpl {
    fn tag(self) -> String { return self.label }
}

struct RunnerImpl {}
impl BoxRunner for RunnerImpl {
    fn bx<effects R>(self, b: FnBox<fn() -> String effects { R }>) -> String effects { R } {
        let f = b.f
        let res = f()
        return "[${res}]"
    }
}

struct FnBox<T> {
    f: T,
}

fn runBox<effects R>(b: FnBox<fn() -> String effects { Who, R }>) -> String
    effects { Who, R }
{
    let f = b.f
    return f()
}

fn grow<effects E>(b: FnBox<fn() -> String effects { E }>, n: Int32) -> String
    effects { E }
{
    if n <= 0 {
        let f = b.f
        return f()
    }
    return with { Tag: TagImpl { label: "d${n}" } } {
        let next: FnBox<fn() -> String effects { Tag, E }> = FnBox {
            f: () => {
                let prev = b.f
                let t = Tag.tag()
                let p = prev()
                return "${t}:${p}"
            }
        }
        grow(b: next, n: n - 1)
    }
}

@test
fn testRunBoxWithRowSubst() {
    let out = with { Who: WhoImpl { name: "alice" }, Tag: TagImpl { label: "v1" } } {
        let b: FnBox<fn() -> String effects { Who, Tag }> = FnBox {
            f: () => {
                let w = Who.who()
                let t = Tag.tag()
                return "${w}/${t}"
            }
        }
        runBox(b)
    }
    assert out == "alice/v1"
}

@test
fn testGrowBoxedRecursiveRow() {
    let base: FnBox<fn() -> String> = FnBox {
        f: () => "base"
    }
    let out = grow(b: base, n: 3)
    assert out == "d1:d2:d3:base"
}

@test
fn testEffectOpBoxedFnBox() {
    let out = with { BoxRunner: RunnerImpl {}, Tag: TagImpl { label: "t9" } } {
        let b: FnBox<fn() -> String effects { Tag }> = FnBox {
            f: () => Tag.tag()
        }
        BoxRunner.bx(b)
    }
    assert out == "[t9]"
}
`
		prog := checkSingleTestProg(t, src, sir.LayerWorkflow, true)
		assertDiffTestProgram(t, prog, nil)
	})

	// P0-4, P1-1, P1-2: OR-pattern bindings, all diverging sub-expression positions,
	// and wildcard-only match.
	t.Run("P0_4_P1_1_P1_2_PatternsAndDivergingExprs", func(t *testing.T) {
		src := `module diff.patterns_diverging_test

enum Pair {
    C(Int32, String),
    Other,
}

struct S {
    a: Int32,
    b: Int32,
}

fn g(a: Int32, b: Int32) -> Int32 {
    return a + b
}

fn orResult(r: Result<Int32, Int32>) -> Int32 {
    return match r {
        Ok(v) | Err(v) => v,
    }
}

fn orEnum(p: Pair) -> Int32 {
    return match p {
        Pair.C(1, s) | Pair.C(2, s) => s.len(),
        _ => 0,
    }
}

fn wildcardOnly(x: Int32) -> Int32 {
    return match x {
        _ => 1,
    }
}

fn divLet(c: Bool) -> Int32 {
    let x = if c { return 1 } else { return 2 }
    return x
}

fn divBin(c: Bool) -> Int32 {
    return 1 + (if c { return 3 } else { return 4 })
}

fn divAnd(b: Bool) -> Bool {
    return b && (return true)
}

fn divOr(b: Bool) -> Bool {
    return b || (return false)
}

fn divCall(c: Bool) -> Int32 {
    return g(a: 1, b: if c { return 3 } else { return 4 })
}

fn divList() -> List<Int32> {
    return [1, return [4]]
}

fn divStruct() -> S {
    return S { a: 1, b: return S { a: 9, b: 8 } }
}

fn divIfCond() -> Int32 {
    if (return 5) {
        return 6
    } else {
        return 7
    }
}

fn divNested() -> Int32 {
    return (return 11)
}

fn divIndex() -> Int32 {
    let xs = [10, 20]
    return xs[return 13]
}

@test
fn testOrPatternBindingsAndWildcard() {
    assert orResult(Ok(7)) == 7
    assert orResult(Err(9)) == 9
    assert orEnum(Pair.C(1, "abc")) == 3
    assert orEnum(Pair.C(2, "hello")) == 5
    assert orEnum(Pair.C(3, "no")) == 0
    assert orEnum(Pair.Other) == 0
    assert wildcardOnly(123) == 1
}

@test
fn testDivergingSubExpressions() {
    assert divLet(true) == 1
    assert divLet(false) == 2
    assert divBin(true) == 3
    assert divBin(false) == 4
    assert divAnd(true) == true
    assert divAnd(false) == false
    assert divOr(true) == true
    assert divOr(false) == false
    assert divCall(true) == 3
    assert divCall(false) == 4
    assert divList() == [4]
    let s = divStruct()
    assert s.a == 9 && s.b == 8
    assert divIfCond() == 5
    assert divNested() == 11
    assert divIndex() == 13
}
`
		prog := checkSingleTestProg(t, src, sir.LayerDomain, true)
		assertDiffTestProgram(t, prog, nil)
	})

	// P1-3, P1-4, P2-1, P2-2: Refined `Type.from` fn-ref, effect op `mut` + `ensures`,
	// stack-overflow call-site location parity, and exact `decreases` trap messages.
	t.Run("P1_3_P1_4_P2_1_P2_2_Parity", func(t *testing.T) {
		src := `module diff.audit_parity_test

type Pct(Int32) where value >= 0 && value <= 100

effect CounterEff {
    fn addMut(mut x: Int32, delta: Int32) -> Int32
        ensures x == old(x) + delta && result == x
}

struct GoodCounter {}
impl CounterEff for GoodCounter {
    fn addMut(self, mut x: Int32, delta: Int32) -> Int32 {
        x += delta
        return x
    }
}

struct BadCounter {}
impl CounterEff for BadCounter {
    fn addMut(self, mut x: Int32, delta: Int32) -> Int32 {
        let _ = delta
        x += 1
        return x
    }
}

fn dive(n: Int32) -> Int32 {
    if n <= 0 { return 0 } else { return dive(n - 1) }
}

@test
fn testRefinedFromFnRef() {
    let p = Pct.from
    let ok = p(20)
    let bad = p(150)
    assert match ok { Ok(v) => v.value() == 20, Err(_) => false }
    assert match bad { Ok(_) => false, Err(msg) => msg == "refinement constraint failed for Pct" }
}

@test
fn testEffectOpMutEnsuresPass() {
    let out = with { CounterEff: GoodCounter {} } {
        let mut v = 10
        let r = CounterEff.addMut(x: mut v, delta: 5)
        assert v == 15
        r
    }
    assert out == 15
}

@test
fn testEffectOpMutEnsuresTrap() {
    let _ = with { CounterEff: BadCounter {} } {
        let mut v = 10
        CounterEff.addMut(x: mut v, delta: 5)
    }
}

@test
fn testStackOverflowCallSiteLocation() {
    assert dive(1022) == 0
    let _ = dive(1023)
}

@test
fn testDecreasesNegativeExactMessage() {
    let mut i = -1
    while i < 5
        decreases i
    {
        i += 1
    }
}

@test
fn testDecreasesNonDecreasingExactMessage() {
    let mut i = 3
    while i > 0
        decreases i
    {
        let _ = i
    }
}
`
		prog := checkSingleTestProg(t, src, sir.LayerWorkflow, true)
		assertDiffTestProgram(t, prog, map[string]string{
			"testEffectOpMutEnsuresTrap":           interp.TrapContract,
			"testStackOverflowCallSiteLocation":    interp.TrapStackOverflow,
			"testDecreasesNegativeExactMessage":    interp.TrapContract,
			"testDecreasesNonDecreasingExactMessage": interp.TrapContract,
		})
	})

	// P2-4: Random.nextBytes(-1) exact trap location & message parity in ModeMain.
	t.Run("P2_4_RandomNextBytesNegativeTrapLocation", func(t *testing.T) {
		src := `module diff.random_neg

import std.random.{Random}

pub fn main() effects { Random } {
    let _ = Random.nextBytes(-1)
}
`
		prog := checkSingleTestProg(t, src, sir.LayerService, false)
		_, stderr, code := assertDiffMainProgram(t, prog, "", nil, nil)
		if code != 1 {
			t.Fatalf("expected exit 1, got %d", code)
		}
		if !strings.Contains(stderr, "app/main.sheer:6:") || !strings.Contains(stderr, "SHR-TRAP-BOUNDS") {
			t.Fatalf("expected call-site location app/main.sheer:6:... + SHR-TRAP-BOUNDS, got %q", stderr)
		}
	})

	// Phase 4 Audit #2 regressions: P0-A (struct field closure calls under shadowing with),
	// P2-A (T.from / x.value depth parity at 1024), P2-B (List.withCapacity FnRef trap location).
	t.Run("Audit2_P0A_StructFieldClosureCalls_P2A_WrapperDepth_P2B_WithCapFnRef", func(t *testing.T) {
		src := `module diff.audit2_regressions

pub effect Tag {
    fn tag() -> String
}

struct T {
    label: String,
}

impl Tag for T {
    fn tag(self) -> String {
        return self.label
    }
}

struct Svc<F> {
    pub run: F,
}

struct Box1<F> {
    pub f: F,
}

struct OuterBox<F> {
    pub f: Box1<F>,
}

fn callDirectArg<effects E>(s: Svc<fn(Int32) -> String effects { E }>) -> String effects { E } {
    return with { Tag: T { label: "internal" } } { s.run(1) }
}

fn callDirectZero<effects E>(b: Box1<fn() -> String effects { E }>) -> String effects { E } {
    return with { Tag: T { label: "internal" } } { b.f() }
}

fn callParen<effects E>(b: Box1<fn() -> String effects { E }>) -> String effects { E } {
    return with { Tag: T { label: "internal" } } { (b.f)() }
}

fn callNestedField<effects E>(b: OuterBox<fn() -> String effects { E }>) -> String effects { E } {
    return with { Tag: T { label: "internal" } } { b.f.f() }
}

@test
fn testP0A_StructFieldClosureCallsUnderShadowingWith() {
    let r1 = with { Tag: T { label: "caller" } } {
        callDirectArg(Svc { run: (n) => {
            let t = Tag.tag()
            return "${t}:${n}"
        } })
    }
    let r2 = with { Tag: T { label: "caller" } } {
        callDirectZero(Box1 { f: () => Tag.tag() })
    }
    let r3 = with { Tag: T { label: "caller" } } {
        callParen(Box1 { f: () => Tag.tag() })
    }
    let r4 = with { Tag: T { label: "caller" } } {
        callNestedField(OuterBox { f: Box1 { f: () => Tag.tag() } })
    }
    assert r1 == "caller:1"
    assert r2 == "caller"
    assert r3 == "caller"
    assert r4 == "caller"
}

type PlainQ(Int32)

fn checkPositive(n: Int32) -> Bool {
    return n >= 0
}

type CheckedQ(Int32) where checkPositive(value)

fn divePlainWrapper(n: Int32) -> Int32 {
    if n == 0 {
        let r = PlainQ.from(7)
        let q = match r {
            Ok(v) => v.value(),
            Err(_) => -1,
        }
        let p = PlainQ.from
        let q2 = match p(9) {
            Ok(v) => v.value(),
            Err(_) => -1,
        }
        return q + q2
    }
    return divePlainWrapper(n - 1)
}

fn diveCheckedWrapper(n: Int32) -> Int32 {
    if n == 0 {
        let r = CheckedQ.from(7)
        return match r {
            Ok(v) => v.value(),
            Err(_) => -1,
        }
    }
    return diveCheckedWrapper(n - 1)
}

@test
fn testP2A_PlainWrapperAtMaxDepthPassesBoth() {
    assert divePlainWrapper(1022) == 16
}

@test
fn testP2A_CheckedWrapperWhereOverflowParity() {
    assert diveCheckedWrapper(1020) == 7
    let _ = diveCheckedWrapper(1021)
}

@test
fn testP2A_CheckedWrapperDirectOverflowParity() {
    let _ = diveCheckedWrapper(1022)
}

@test
fn testP2B_ListWithCapacityFnRefCallSiteLocation() {
    let g: fn(Int32) -> List<Int32> = List.withCapacity
    let _ = g(-1)
}
`
		prog := checkSingleTestProg(t, src, sir.LayerWorkflow, true)
		assertDiffTestProgram(t, prog, map[string]string{
			"testP2A_CheckedWrapperWhereOverflowParity":  interp.TrapStackOverflow,
			"testP2A_CheckedWrapperDirectOverflowParity": interp.TrapStackOverflow,
			"testP2B_ListWithCapacityFnRefCallSiteLocation": interp.TrapBounds,
		})
	})
}
