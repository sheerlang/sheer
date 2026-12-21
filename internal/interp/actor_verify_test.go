package interp_test

import (
	"context"
	"os"
	"path/filepath"
	"testing"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/interp"
	"github.com/sheerlang/sheer/internal/sir"
)

func mustCompileSingle(t *testing.T, src string) (*sir.Program, *interp.Runtime) {
	t.Helper()
	dir := t.TempDir()
	manifest := "[package]\nname = \"test\"\nversion = \"0.0.1\"\n\n[layers.workflow]\npaths = [\"src/**\"]\nallow_effects = [\"*\"]\nallow_actors = true\n"
	if err := os.WriteFile(filepath.Join(dir, "sheer.toml"), []byte(manifest), 0o644); err != nil {
		t.Fatalf("write sheer.toml: %v", err)
	}
	srcDir := filepath.Join(dir, "src")
	if err := os.MkdirAll(srcDir, 0o755); err != nil {
		t.Fatalf("mkdir src: %v", err)
	}
	if err := os.WriteFile(filepath.Join(srcDir, "verify_test.sheer"), []byte(src), 0o644); err != nil {
		t.Fatalf("write verify_test.sheer: %v", err)
	}
	prog, err := sir.CheckDir(dir, sir.CheckOptions{})
	if err != nil {
		t.Fatalf("sir.CheckDir failed: %v", err)
	}
	if cst.HasErrors(prog.Diagnostics) {
		for _, d := range prog.Diagnostics {
			t.Logf("diag: %s", d.String())
		}
		t.Fatalf("unexpected SIR errors")
	}
	rt, err := interp.New(prog, interp.Options{})
	if err != nil {
		t.Fatalf("interp.New failed: %v", err)
	}
	return prog, rt
}

func TestActorVerifyHooks_RequiresVsBodyTrapAndUncommittedState(t *testing.T) {
	src := `module test.actor_verify

fn positiveOnly(x: Int32) -> Int32
    requires x > 0
{
    return x
}

pub actor Vault(limit: Int32)
    requires limit >= 1 && limit <= 10
{
    state bal: Int32 = 0

    invariant self.bal >= 0 && self.bal <= limit

    @exclusive
    pub fn deposit(self, amt: Int32) -> Int32
        requires amt >= 1
    {
        self.bal += amt
        return self.bal
    }

    @exclusive
    pub fn badHelperCall(self, amt: Int32) -> Int32
        requires amt >= 0
    {
        let y = positiveOnly(amt)
        self.bal += y
        return self.bal
    }

    @exclusive
    pub fn brokenRequiresHelper(self, amt: Int32) -> Int32
        requires positiveOnly(amt) > 0
    {
        return self.bal
    }
}
`
	prog, rt := mustCompileSingle(t, src)
	ctx := context.Background()

	// 1. CheckActorCtorRequires: false vs true.
	ok, trap := rt.CheckActorCtorRequires(ctx, "test.actor_verify", "Vault", nil, []interp.Value{interp.Int32Val(0)})
	if trap != nil || ok {
		t.Fatalf("expected (false, nil) for cap=0, got (%v, %v)", ok, trap)
	}
	ok, trap = rt.CheckActorCtorRequires(ctx, "test.actor_verify", "Vault", nil, []interp.Value{interp.Int32Val(5)})
	if trap != nil || !ok {
		t.Fatalf("expected (true, nil) for cap=5, got (%v, %v)", ok, trap)
	}

	// 2. InstantiateActor + CloneActorAtState.
	ah, trap := rt.InstantiateActor(ctx, "test.actor_verify", "Vault", nil, []interp.Value{interp.Int32Val(5)})
	if trap != nil || ah == nil {
		t.Fatalf("InstantiateActor failed: %v", trap)
	}
	mod := prog.CanonicalModule("test.actor_verify")
	td := mod.Types["Vault"]
	findMethod := func(name string) *sir.FnSig {
		for _, m := range td.Methods {
			if m.Name == name {
				return m
			}
		}
		t.Fatalf("method %s not found", name)
		return nil
	}
	depositSig := findMethod("deposit")
	badHelperSig := findMethod("badHelperCall")
	brokenReqSig := findMethod("brokenRequiresHelper")

	// 3. Disabled action (requires cleanly false) -> (false, nil).
	ok, trap = rt.CheckActorActionRequires(ctx, ah, "test.actor_verify", depositSig, []interp.Value{interp.Int32Val(0)})
	if trap != nil || ok {
		t.Fatalf("expected disabled action (false, nil), got (%v, %v)", ok, trap)
	}

	// 4. Helper contract trap inside requires -> (false, TrapContract), NOT disabled!
	ok, trap = rt.CheckActorActionRequires(ctx, ah, "test.actor_verify", brokenReqSig, []interp.Value{interp.Int32Val(0)})
	if ok || trap == nil || trap.Code != interp.TrapContract {
		t.Fatalf("expected TrapContract inside requires helper, got (%v, %v)", ok, trap)
	}

	// 5. Enabled action whose body traps on a helper's requires -> EvalActorExclusiveAction returns TrapContract!
	ok, trap = rt.CheckActorActionRequires(ctx, ah, "test.actor_verify", badHelperSig, []interp.Value{interp.Int32Val(0)})
	if !ok || trap != nil {
		t.Fatalf("expected badHelperCall requires to be enabled, got (%v, %v)", ok, trap)
	}
	_, _, _, trap = rt.EvalActorExclusiveAction(ctx, ah, "test.actor_verify", badHelperSig, []interp.Value{interp.Int32Val(0)})
	if trap == nil || trap.Code != interp.TrapContract {
		t.Fatalf("expected TrapContract from body helper call, got %v", trap)
	}

	// 6. Successful transition commits state; overflowing invariant returns uncommitted state while preserving Zero Poison!
	clone := rt.CloneActorAtState(ah, ah.CloneState())
	ret, committed, uncommitted, trap := rt.EvalActorExclusiveAction(ctx, clone, "test.actor_verify", depositSig, []interp.Value{interp.Int32Val(4)})
	if trap != nil || uncommitted != nil {
		t.Fatalf("expected clean deposit(4), got trap=%v uncommitted=%v", trap, uncommitted)
	}
	if ret != interp.Int32Val(4) || len(committed) != 1 || committed[0].Val != interp.Int32Val(4) {
		t.Fatalf("unexpected committed state: ret=%v committed=%v", ret, committed)
	}
	// Original actor must remain unaffected by clone mutation.
	if ah.CloneState()[0].Val != interp.Int32Val(0) {
		t.Fatalf("clone mutated original actor state")
	}

	// Now deposit(3) -> working bal=7 violates invariant bal <= 5!
	_, committed2, uncommitted2, trap := rt.EvalActorExclusiveAction(ctx, clone, "test.actor_verify", depositSig, []interp.Value{interp.Int32Val(3)})
	if trap == nil || trap.Code != interp.TrapContract {
		t.Fatalf("expected invariant TrapContract, got %v", trap)
	}
	if len(committed2) != 1 || committed2[0].Val != interp.Int32Val(4) {
		t.Fatalf("Zero Poison violated: committed state became %v", committed2)
	}
	if len(uncommitted2) != 1 || uncommitted2[0].Val != interp.Int32Val(7) {
		t.Fatalf("expected uncommitted bal=7, got %v", uncommitted2)
	}
}

func TestActorVerifyHooks_EvalFunctionWithMut_EvalContractClause_EvalTypeFrom(t *testing.T) {
	src := `module test.mut_and_clause

pub type Pct(Int32) where value >= 0 && value <= 50

pub fn bump(mut x: Int32, d: Int32) -> Int32
    requires x >= 0 && d >= 0 && x <= 100 && d <= 100
    ensures x == old(x) + d && result == x
{
    x += d
    return x
}
`
	prog, rt := mustCompileSingle(t, src)
	ctx := context.Background()

	ret, _, finalArgs, trap := rt.EvalFunctionWithMut(ctx, "test.mut_and_clause", "bump", nil, []interp.Value{interp.Int32Val(10), interp.Int32Val(5)}, nil)
	if trap != nil {
		t.Fatalf("EvalFunctionWithMut failed: %v", trap)
	}
	if ret != interp.Int32Val(15) || len(finalArgs) != 2 || finalArgs[0] != interp.Int32Val(15) {
		t.Fatalf("unexpected mut results: ret=%v finalArgs=%v", ret, finalArgs)
	}

	// EvalContractClause on `ensures` clause with old(x) = 10, post x = 15, result = 15.
	sig := prog.CanonicalModule("test.mut_and_clause").Fns["bump"]
	var ensClause *cst.ContractClause
	for _, c := range sig.Decl.Contracts {
		if c.Kind == cst.ClauseEnsures {
			ensClause = c
			break
		}
	}
	passed, trap := rt.EvalContractClause(
		ctx,
		"test.mut_and_clause",
		ensClause,
		[]interp.EnvSlot{
			{Name: "x", Val: interp.Int32Val(15)},
			{Name: "d", Val: interp.Int32Val(5)},
			{Name: "result", Val: interp.Int32Val(15)},
		},
		[]interp.EnvSlot{
			{Name: "x", Val: interp.Int32Val(10)},
			{Name: "d", Val: interp.Int32Val(5)},
		},
		nil, nil, nil, nil,
	)
	if trap != nil || !passed {
		t.Fatalf("expected EvalContractClause=true, got (%v, %v)", passed, trap)
	}

	// EvalTypeFrom: valid vs invalid.
	okVal, trap := rt.EvalTypeFrom(ctx, "test.mut_and_clause", "Pct", nil, interp.Int32Val(25))
	if trap != nil {
		t.Fatalf("EvalTypeFrom(25) trapped: %v", trap)
	}
	if ev, ok := okVal.(*interp.EnumVal); !ok || ev.Variant != "Ok" {
		t.Fatalf("expected Ok(Pct(25)), got %v", okVal)
	}
	errVal, trap := rt.EvalTypeFrom(ctx, "test.mut_and_clause", "Pct", nil, interp.Int32Val(99))
	if trap != nil {
		t.Fatalf("EvalTypeFrom(99) trapped: %v", trap)
	}
	if ev, ok := errVal.(*interp.EnumVal); !ok || ev.Variant != "Err" {
		t.Fatalf("expected Err for 99, got %v", errVal)
	}
}

func TestDepthLimit_SpawnAndOld(t *testing.T) {
	src := `module test.depth_limit

pub fn sp(n: Int32) -> Int32
    effects { suspends }
{
    if n == 0 {
        return task scope {
            let h = spawn { 2 }
            h.await
        }
    }
    return sp(n - 1).await
}

pub fn ol(n: Int32) -> Int32
    ensures n > 0 || old(n) == 0
{
    if n == 0 {
        return 1
    }
    return ol(n - 1)
}
`
	_, rt := mustCompileSingle(t, src)
	ctx := context.Background()

	// Direct EvalFunction starts at depth 0, so sp(1022) reaches n=0 at depth 1023
	// (spawn depth 1024 <= 1024, succeeds) and sp(1023) reaches n=0 at depth 1024
	// (spawn depth 1025 > 1024 -> TrapStackOverflow).
	if _, trap := rt.EvalFunction(ctx, "test.depth_limit", "sp", []interp.Value{interp.Int32Val(1022)}, nil); trap != nil {
		t.Fatalf("expected sp(1022) to succeed at depth 1024, got %v", trap)
	}
	if _, trap := rt.EvalFunction(ctx, "test.depth_limit", "sp", []interp.Value{interp.Int32Val(1023)}, nil); trap == nil || trap.Code != interp.TrapStackOverflow {
		t.Fatalf("expected TrapStackOverflow on sp(1023), got %v", trap)
	}

	// Same boundary for `old(n)` inside `ensures`.
	if _, trap := rt.EvalFunction(ctx, "test.depth_limit", "ol", []interp.Value{interp.Int32Val(1022)}, nil); trap != nil {
		t.Fatalf("expected ol(1022) to succeed at depth 1024, got %v", trap)
	}
	if _, trap := rt.EvalFunction(ctx, "test.depth_limit", "ol", []interp.Value{interp.Int32Val(1023)}, nil); trap == nil || trap.Code != interp.TrapStackOverflow {
		t.Fatalf("expected TrapStackOverflow on ol(1023), got %v", trap)
	}
}
