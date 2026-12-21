package interp

import (
	"bytes"
	"context"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/sheerlang/sheer/internal/sir"
)

func loadExampleProgram(t *testing.T, relPaths ...string) *sir.Program {
	t.Helper()
	repoRoot := filepath.Join("..", "..")
	var inputs []*sir.FileInput
	var extInputs []*sir.FileInput

	for _, rel := range relPaths {
		abs := filepath.Join(repoRoot, filepath.FromSlash(rel))
		data, err := os.ReadFile(abs)
		if err != nil {
			t.Fatalf("read %s: %v", rel, err)
		}
		if strings.HasPrefix(rel, "packages/") {
			extInputs = append(extInputs, &sir.FileInput{
				RelPath:    rel,
				Source:     string(data),
				Package:    "ext.postgres",
				IsExternal: true,
			})
			continue
		}
		layer := sir.LayerService
		switch {
		case strings.HasPrefix(rel, "examples/domain/"):
			layer = sir.LayerDomain
		case strings.HasPrefix(rel, "examples/workflow/"):
			layer = sir.LayerWorkflow
		case strings.HasPrefix(rel, "examples/service/"):
			layer = sir.LayerService
		}
		inputs = append(inputs, &sir.FileInput{
			RelPath:    rel,
			Source:     string(data),
			Layer:      layer,
			IsTestFile: sir.IsTestFilePath(rel),
		})
	}

	prog := sir.CheckFiles(nil, inputs, sir.CheckOptions{ExternalInputs: extInputs})
	if len(prog.Diagnostics) > 0 {
		var msgs []string
		for _, d := range prog.Diagnostics {
			msgs = append(msgs, d.String())
		}
		t.Fatalf("unexpected SIR diagnostics for %v:\n%s", relPaths, strings.Join(msgs, "\n"))
	}
	return prog
}

func checkSingleRuntime(t *testing.T, filename, src string, layer sir.Layer, isTest bool, opts Options) *Runtime {
	t.Helper()
	prog := sir.CheckSingleSource(filename, src, layer, isTest, sir.CheckOptions{})
	rt, err := New(prog, opts)
	if err != nil {
		t.Fatalf("New runtime failed for %s: %v", filename, err)
	}
	return rt
}

// -----------------------------------------------------------------------------
// Representative Examples End-to-End Execution
// -----------------------------------------------------------------------------

func TestExample01TypesAndMethods(t *testing.T) {
	prog := loadExampleProgram(t, "examples/domain/01_types_and_methods.sheer")
	rt, err := New(prog, Options{})
	if err != nil {
		t.Fatalf("New: %v", err)
	}

	tierVip := &EnumVal{
		Module:   "examples.domain.types_and_methods",
		EnumName: "Tier",
		Variant:  "Vip",
		Payload:  []Value{Int32Val(10)},
	}
	got, trap := rt.EvalFunction(context.Background(), "examples.domain.types_and_methods", "quoteLine", []Value{tierVip, Int32Val(20)}, nil)
	if trap != nil {
		t.Fatalf("unexpected trap: %v", trap)
	}
	want := NewOk(Int32Val(2390))
	if !EqualValues(got, want) {
		t.Fatalf("quoteLine(Tier.Vip(10), 20) = %s, want %s", got, want)
	}
}

func TestExample02CollectionsAndMVS(t *testing.T) {
	prog := loadExampleProgram(t, "examples/domain/02_collections_and_mvs.sheer")
	rt, err := New(prog, Options{})
	if err != nil {
		t.Fatalf("New: %v", err)
	}

	got, trap := rt.EvalFunction(context.Background(), "examples.domain.collections_and_mvs", "inspectCollections", nil, nil)
	if trap != nil {
		t.Fatalf("unexpected trap: %v", trap)
	}
	if !EqualValues(got, TrueValue) {
		t.Fatalf("inspectCollections() = %s, want true", got)
	}
}

func TestExample03GenericsAndInterface(t *testing.T) {
	prog := loadExampleProgram(t, "examples/domain/03_generics_and_interface.sheer")
	rt, err := New(prog, Options{})
	if err != nil {
		t.Fatalf("New: %v", err)
	}

	got, trap := rt.EvalFunction(context.Background(), "examples.domain.generics_and_interface", "formatSamplePair", nil, nil)
	if trap != nil {
		t.Fatalf("unexpected trap: %v", trap)
	}
	want := StringVal("checkout[money.v1]=JPY:1200")
	if !EqualValues(got, want) {
		t.Fatalf("formatSamplePair() = %s, want %s", got, want)
	}
}

func TestExample04ContractsAndLoops(t *testing.T) {
	prog := loadExampleProgram(t, "examples/domain/04_contracts_and_loops.sheer")
	rt, err := New(prog, Options{})
	if err != nil {
		t.Fatalf("New: %v", err)
	}

	gotSum, trap := rt.EvalFunction(context.Background(), "examples.domain.contracts_and_loops", "sumUpTo", []Value{Int32Val(10)}, nil)
	if trap != nil {
		t.Fatalf("sumUpTo trap: %v", trap)
	}
	if !EqualValues(gotSum, Int32Val(45)) {
		t.Fatalf("sumUpTo(10) = %s, want 45", gotSum)
	}

	listArg := &ListVal{Elems: []Value{Int32Val(-1), Int32Val(0), Int32Val(5), Int32Val(-3), Int32Val(2)}}
	gotCount, trap := rt.EvalFunction(context.Background(), "examples.domain.contracts_and_loops", "countNonNegative", []Value{listArg}, nil)
	if trap != nil {
		t.Fatalf("countNonNegative trap: %v", trap)
	}
	if !EqualValues(gotCount, Int32Val(3)) {
		t.Fatalf("countNonNegative([-1, 0, 5, -3, 2]) = %s, want 3", gotCount)
	}
}

func TestExample05ContextualIdentifiers(t *testing.T) {
	prog := loadExampleProgram(t, "examples/domain/05_contextual_identifiers.sheer")
	rt, err := New(prog, Options{})
	if err != nil {
		t.Fatalf("New: %v", err)
	}

	order := &StructVal{
		Module: "examples.domain.contextual_identifiers",
		Name:   "OrderRecord",
		Fields: []NamedField{
			{Name: "type", Val: StringVal("purchase")},
			{Name: "state", Val: StringVal("paid")},
			{Name: "scope", Val: StringVal("retail")},
			{Name: "actor", Val: StringVal("checkout")},
		},
	}
	got, trap := rt.EvalFunction(context.Background(), "examples.domain.contextual_identifiers", "summarizeOrder", []Value{order}, nil)
	if trap != nil {
		t.Fatalf("summarizeOrder trap: %v", trap)
	}
	want := StringVal("purchase:paid:checkout:retail:tokyo")
	if !EqualValues(got, want) {
		t.Fatalf("summarizeOrder() = %s, want %s", got, want)
	}
}

func TestExample06SensitiveAndDoc(t *testing.T) {
	prog := loadExampleProgram(t, "examples/domain/06_sensitive_and_doc.sheer")
	rt, err := New(prog, Options{})
	if err != nil {
		t.Fatalf("New: %v", err)
	}

	secret := &StructVal{
		Module: "examples.domain.sensitive_and_doc",
		Name:   "CustomerSecret",
		Fields: []NamedField{
			{Name: "customerId", Val: StringVal("CUST-42")},
			{Name: "displayName", Val: StringVal("Alice")},
			{Name: "passwordHash", Val: StringVal("sha256:secret")},
			{Name: "taxId", Val: StringVal("123-45-6789")},
		},
	}
	got, trap := rt.EvalFunction(context.Background(), "examples.domain.sensitive_and_doc", "toPublicSummary", []Value{secret}, nil)
	if trap != nil {
		t.Fatalf("toPublicSummary trap: %v", trap)
	}
	want := &StructVal{
		Module: "examples.domain.sensitive_and_doc",
		Name:   "PublicCustomer",
		Fields: []NamedField{
			{Name: "customerId", Val: StringVal("CUST-42")},
			{Name: "displayName", Val: StringVal("Alice")},
		},
	}
	if !EqualValues(got, want) {
		t.Fatalf("toPublicSummary() = %s, want %s", got, want)
	}
}

func TestExample13UnitTestsMocking(t *testing.T) {
	prog := loadExampleProgram(t, "examples/workflow/13_unit_tests_mocking_test.sheer")
	// Even if a HostRuntime is passed in Options, RunTests MUST ignore it and enforce zero host effects.
	rt, err := New(prog, Options{Host: DeterministicHostRuntime()})
	if err != nil {
		t.Fatalf("New: %v", err)
	}

	summary := rt.RunTests(context.Background(), "")
	if summary.Passed != 2 || summary.Failed != 0 || len(summary.Results) != 2 {
		for _, r := range summary.Results {
			t.Logf("test %s.%s passed=%v trap=%v", r.Module, r.Name, r.Passed, r.Trap)
		}
		t.Fatalf("RunTests summary: passed=%d failed=%d total=%d, want 2/0/2", summary.Passed, summary.Failed, len(summary.Results))
	}
	if summary.Results[0].Name != "testFixedClockCheckout" || summary.Results[1].Name != "testStatefulFakeClockCheckout" {
		t.Fatalf("unexpected deterministic test order: %s, %s", summary.Results[0].Name, summary.Results[1].Name)
	}
}

func TestExample14HelloCLI(t *testing.T) {
	prog := loadExampleProgram(t, "examples/service/14_hello_cli.sheer")

	t.Run("with SHEER_USER env", func(t *testing.T) {
		var stdout bytes.Buffer
		host := NewHostRuntime(HostConfig{
			Env:    map[string]string{"SHEER_USER": "Sheer"},
			Stdout: &stdout,
		})
		rt, err := New(prog, Options{Host: host})
		if err != nil {
			t.Fatalf("New: %v", err)
		}
		got, trap := rt.RunMain(context.Background(), "")
		if trap != nil {
			t.Fatalf("RunMain trap: %v", trap)
		}
		if !EqualValues(got, UnitValue) {
			t.Fatalf("RunMain return = %s, want ()", got)
		}
		if stdout.String() != "Hello, Sheer!\n" {
			t.Fatalf("stdout = %q, want %q", stdout.String(), "Hello, Sheer!\n")
		}
	})

	t.Run("with empty env", func(t *testing.T) {
		var stdout bytes.Buffer
		host := NewHostRuntime(HostConfig{
			Env:    map[string]string{},
			Stdout: &stdout,
		})
		rt, err := New(prog, Options{Host: host})
		if err != nil {
			t.Fatalf("New: %v", err)
		}
		_, trap := rt.RunMain(context.Background(), "")
		if trap != nil {
			t.Fatalf("RunMain trap: %v", trap)
		}
		if stdout.String() != "Hello, world!\n" {
			t.Fatalf("stdout = %q, want %q", stdout.String(), "Hello, world!\n")
		}
	})
}

func TestExample15HTTPOrderService(t *testing.T) {
	prog := loadExampleProgram(t, "examples/service/15_http_order_service.sheer", "packages/ext/postgres.sheer")

	host := NewHostRuntime(HostConfig{
		Env: map[string]string{"DATABASE_URL": "postgres://test"},
		NowMillis: func() int64 {
			return 1700000000000
		},
		HTTPTestRequests: []HTTPRequest{
			{Method: "POST", Path: "/orders", Body: "alice"},
		},
	})
	rt, err := New(prog, Options{Host: host})
	if err != nil {
		t.Fatalf("New: %v", err)
	}

	got, trap := rt.RunMain(context.Background(), "examples.service.http_order_service")
	if trap != nil {
		t.Fatalf("RunMain trap: %v", trap)
	}
	wantRet := NewOk(UnitValue)
	if !EqualValues(got, wantRet) {
		t.Fatalf("RunMain return = %s, want %s", got, wantRet)
	}

	resps := host.CollectedHTTPResponses()
	if len(resps) != 1 {
		t.Fatalf("collected %d HTTP responses, want 1", len(resps))
	}
	if resps[0].Status != 201 || resps[0].ContentType != "application/json" || resps[0].Body != `{"id":1}` {
		t.Fatalf("HTTP response = %+v, want status=201 ct=application/json body={\"id\":1}", resps[0])
	}
}

// -----------------------------------------------------------------------------
// Normative Evaluator Semantics Tests
// -----------------------------------------------------------------------------

func TestModeBAndDerivedTxHandles(t *testing.T) {
	src := `module test.derived_tx_test

pub effect Db {
    fn beginTx() -> Result<Db, String>
        effects { suspends }
    fn commit() -> Result<Unit, String>
        effects { suspends }
    fn write(key: String) -> Result<Int32, String>
        effects { suspends }
}

actor MemStore() {
    state writeCount: Int32 = 0
    state commits: Int32 = 0

    invariant self.writeCount >= 0 && self.commits >= 0

    @exclusive
    pub fn snapshot(self) -> Int32 {
        return self.writeCount * 10 + self.commits
    }
}

impl Db for MemStore
    effects { stateful }
{
    @exclusive
    fn beginTx(self) -> Result<MemStore, String> {
        return Ok(self)
    }

    @exclusive
    fn commit(self) -> Result<Unit, String> {
        self.commits += 1
        return Ok(())
    }

    @exclusive
    fn write(self, key: String) -> Result<Int32, String> {
        let _ = key
        self.writeCount += 1
        return Ok(self.writeCount)
    }
}

fn migratePair(src: Db, dst: Db) -> Result<Int32, String>
    effects { uses(src), uses(dst), suspends }
{
    let a = src.write("k1").await?
    let b = with { Db: dst } {
        let tx = Db.beginTx().await?
        let w = tx.write("k2").await?
        let _ = tx.commit().await?
        Ok(w)
    }?
    return Ok(a + b)
}

@test
fn testDerivedAndModeB() {
    let s1 = MemStore()
    let s2 = MemStore()
    let sum = migratePair(src: s1, dst: s2).await
    assert sum == Ok(2)
    assert s1.snapshot() == 10
    assert s2.snapshot() == 11
}
`
	rt := checkSingleRuntime(t, "derived_tx_test.sheer", src, sir.LayerWorkflow, true, Options{})
	summary := rt.RunTests(context.Background(), "")
	if summary.Passed != 1 || summary.Failed != 0 {
		t.Fatalf("testDerivedAndModeB failed: %+v", summary.Results)
	}
}

func TestDecoratorLexicalBackgroundNoRecursion(t *testing.T) {
	src := `module test.decorator_test

pub effect Counter {
    fn next() -> Int32
}

struct BaseCounter {
    base: Int32,
}

impl Counter for BaseCounter {
    fn next(self) -> Int32 {
        return self.base
    }
}

struct OffsetDecorator {
    delta: Int32,
}

impl Counter for OffsetDecorator
    effects { Counter }
{
    fn next(self) -> Int32
        effects { Counter }
    {
        return Counter.next() + self.delta
    }
}

@test
fn testDecoratorCapturesOuterEffect() {
    let val = with { Counter: BaseCounter { base: 100 } } {
        with { Counter: OffsetDecorator { delta: 23 } } {
            Counter.next()
        }
    }
    assert val == 123
}
`
	rt := checkSingleRuntime(t, "decorator_test.sheer", src, sir.LayerWorkflow, true, Options{})
	summary := rt.RunTests(context.Background(), "")
	if summary.Passed != 1 || summary.Failed != 0 {
		t.Fatalf("testDecoratorCapturesOuterEffect failed: %+v", summary.Results)
	}
}

func TestActorAtomicCommitZeroPoison(t *testing.T) {
	src := `module test.actor_poison_test

actor Vault(limit: Int32)
    requires limit >= 1
{
    state balance: Int32 = 10

    invariant self.balance >= 0 && self.balance <= limit

    @exclusive
    pub fn badWithdraw(self, amount: Int32) -> Int32 {
        self.balance -= amount
        return self.balance
    }

    @exclusive
    pub fn read(self) -> Int32 {
        return self.balance
    }
}

pub fn makeVault() -> Vault {
    return Vault(100)
}

pub fn withdrawFrom(v: Vault, amount: Int32) -> Int32
    effects { stateful }
{
    return v.badWithdraw(amount)
}

pub fn readVault(v: Vault) -> Int32
    effects { stateful }
{
    return v.read()
}
`
	rt := checkSingleRuntime(t, "actor_poison_test.sheer", src, sir.LayerWorkflow, false, Options{})
	v, trap := rt.EvalFunction(context.Background(), "test.actor_poison_test", "makeVault", nil, nil)
	if trap != nil {
		t.Fatalf("makeVault trap: %v", trap)
	}

	// Over-withdrawing violates invariant (self.balance >= 0), MUST trap with TrapContract...
	_, trap = rt.EvalFunction(context.Background(), "test.actor_poison_test", "withdrawFrom", []Value{v, Int32Val(25)}, nil)
	if trap == nil || trap.Code != TrapContract {
		t.Fatalf("expected TrapContract on invariant violation, got %v", trap)
	}

	// ...AND leave the actor unpoisoned with its original state (10) intact!
	bal, trap := rt.EvalFunction(context.Background(), "test.actor_poison_test", "readVault", []Value{v}, nil)
	if trap != nil {
		t.Fatalf("readVault after failed transition trapped: %v", trap)
	}
	if !EqualValues(bal, Int32Val(10)) {
		t.Fatalf("actor state after rolled-back transition = %s, want 10", bal)
	}
}

func TestStructuredConcurrencyFanOutAndCancellation(t *testing.T) {
	src := `module test.concurrency_test

pub effect Prices {
    fn fetch(sku: String) -> Result<Int32, String>
        effects { suspends }
}

struct MockPrices {}

impl Prices for MockPrices {
    fn fetch(self, sku: String) -> Result<Int32, String> {
        return match sku {
            "A" => Ok(100),
            "B" => Ok(250),
            "C" => Ok(50),
            _ => Err("missing:${sku}"),
        }
    }
}

fn sumSkus(skus: List<String>) -> Result<Int32, String>
    effects { Prices, suspends }
{
    return task scope {
        let mut tasks: List<Task<Result<Int32, String>>> = List.new()
        for sku in skus {
            let h = spawn {
                Prices.fetch(sku).await
            }
            tasks.push(h)
        }
        let mut total = 0
        for t in tasks {
            let p = t.await?
            total += p
        }
        Ok(total)
    }
}

@test
fn testFanOutSuccessAndFailure() {
    let okRes = with { Prices: MockPrices {} } {
        sumSkus(["A", "B", "C"]).await
    }
    assert okRes == Ok(400)

    let errRes = with { Prices: MockPrices {} } {
        sumSkus(["A", "NOPE", "C"]).await
    }
    assert errRes == Err("missing:NOPE")
}
`
	rt := checkSingleRuntime(t, "concurrency_test.sheer", src, sir.LayerWorkflow, true, Options{})
	summary := rt.RunTests(context.Background(), "")
	if summary.Passed != 1 || summary.Failed != 0 {
		t.Fatalf("testFanOutSuccessAndFailure failed: %+v", summary.Results)
	}
}

func TestArithmeticTrapsAndMinIntLiterals(t *testing.T) {
	src := `module test.arith_traps

pub const NEG_MIN32: Int32 = -2147483648
pub const NEG_MIN64: Int64 = -9223372036854775808

pub fn getMin32() -> Int32 {
    return NEG_MIN32
}

pub fn getMin64() -> Int64 {
    return NEG_MIN64
}

pub fn addOverflow(a: Int32, b: Int32) -> Int32 {
    return a + b
}

pub fn divZero(a: Int32, b: Int32) -> Int32 {
    return a / b
}

pub fn spinForever() -> Int32 {
    let mut x = 0
    while x >= 0 {
        x += 0
    }
    return x
}
`
	rt := checkSingleRuntime(t, "arith_traps.sheer", src, sir.LayerDomain, false, Options{StepLimit: 500})

	v32, trap := rt.EvalFunction(context.Background(), "test.arith_traps", "getMin32", nil, nil)
	if trap != nil || !EqualValues(v32, Int32Val(-2147483648)) {
		t.Fatalf("getMin32 = (%v, %v), want -2147483648", v32, trap)
	}
	v64, trap := rt.EvalFunction(context.Background(), "test.arith_traps", "getMin64", nil, nil)
	if trap != nil || !EqualValues(v64, Int64Val(-9223372036854775808)) {
		t.Fatalf("getMin64 = (%v, %v), want -9223372036854775808", v64, trap)
	}

	_, trap = rt.EvalFunction(context.Background(), "test.arith_traps", "addOverflow", []Value{Int32Val(2147483647), Int32Val(1)}, nil)
	if trap == nil || trap.Code != TrapOverflow {
		t.Fatalf("expected TrapOverflow, got %v", trap)
	}

	_, trap = rt.EvalFunction(context.Background(), "test.arith_traps", "divZero", []Value{Int32Val(10), Int32Val(0)}, nil)
	if trap == nil || trap.Code != TrapDivZero {
		t.Fatalf("expected TrapDivZero, got %v", trap)
	}

	_, trap = rt.EvalFunction(context.Background(), "test.arith_traps", "spinForever", nil, nil)
	if trap == nil || trap.Code != TrapStepLimit {
		t.Fatalf("expected TrapStepLimit, got %v", trap)
	}
}

func TestEffectBoundaryEnsuresContractAndQuantifiers(t *testing.T) {
	src := `module test.contracts_boundary_test

pub effect IdGen {
    fn nextId() -> Int32
        ensures result >= 1
}

struct BrokenGen {}

impl IdGen for BrokenGen {
    fn nextId(self) -> Int32 {
        return 0
    }
}

pub fn callBrokenGen() -> Int32 {
    return with { IdGen: BrokenGen {} } {
        IdGen.nextId()
    }
}

pub fn allPositive(xs: List<Int32>) -> Bool
    ensures result == (forall x in xs => x > 0)
{
    for x in xs {
        if x <= 0 {
            return false
        }
    }
    return true
}
`
	rt := checkSingleRuntime(t, "contracts_boundary_test.sheer", src, sir.LayerWorkflow, false, Options{})

	// Effect boundary ensures MUST trap when impl violates effect postcondition!
	_, trap := rt.EvalFunction(context.Background(), "test.contracts_boundary_test", "callBrokenGen", nil, nil)
	if trap == nil || trap.Code != TrapContract {
		t.Fatalf("expected TrapContract for violated effect ensures, got %v", trap)
	}

	// Quantifier in ensures evaluates cleanly.
	got, trap := rt.EvalFunction(context.Background(), "test.contracts_boundary_test", "allPositive",
		[]Value{&ListVal{Elems: []Value{Int32Val(1), Int32Val(2), Int32Val(3)}}}, nil)
	if trap != nil || !EqualValues(got, TrueValue) {
		t.Fatalf("allPositive([1,2,3]) = (%v, %v), want true", got, trap)
	}
}
