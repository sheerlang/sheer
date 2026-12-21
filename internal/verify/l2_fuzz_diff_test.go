package verify

import (
	"context"
	"fmt"
	"math/rand/v2"
	"strings"
	"testing"
	"time"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/interp"
	"github.com/sheerlang/sheer/internal/sir"
	"github.com/sheerlang/sheer/internal/vir"
)

// fuzzTarget describes one generated Sheer function in a seeded fuzz module
// together with concrete input tuples that are guaranteed to satisfy its
// `requires` clauses.
type fuzzTarget struct {
	name   string
	inputs func(ctx context.Context, rt *interp.Runtime, modPath string) ([][]interp.Value, error)
}

type fuzzModule struct {
	seed    uint64
	modPath string
	source  string
	targets []fuzzTarget
}

func makeInt32List(vals ...int32) *interp.ListVal {
	elems := make([]interp.Value, len(vals))
	for i, v := range vals {
		elems[i] = interp.Int32Val(v)
	}
	return &interp.ListVal{
		Elems:    elems,
		TypeArgs: []sir.Type{sir.TypeInt32},
	}
}

// buildSeededFuzzModule deterministically generates a self-contained Sheer
// module exercising combinations of:
//   - branches (`if`/`else`, `match` with shadowing binders & diverging arms),
//   - parameter shadowing (`let a = ...`, `?` early returns),
//   - short-circuit `&&`/`||` with mutating RHS calls,
//   - `while ... invariant ... decreases` including mutating conditions,
//   - `for`-in loops over ranges and lists,
//   - `Set`/`Map`/`List` ops including duplicate inserts & compound index assign,
//   - pure contract helpers with `let`, `mut` write-back, and `mut self`,
//   - bounded `forall`/`exists` quantifiers calling pure functions, closures,
//     let-blocks, and higher-order `fn` parameters.
//
// Each family mixes valid assertions/postconditions with intentionally
// perturbed/adversarial ones so that ANY L2 soundness regression (claiming
// StatusVerified on a false VC) is immediately caught by the reference
// interpreter executing on concrete inputs.
func buildSeededFuzzModule(seed uint64) fuzzModule {
	rng := rand.New(rand.NewPCG(seed, seed^0x9e3779b97f4a7c15))
	modPath := fmt.Sprintf("fuzz.s%d", seed)

	mul := int32(rng.IntN(3) + 2)   // 2..4
	bias := int32(rng.IntN(5) + 1)  // 1..5
	setK := int32(rng.IntN(7) + 3)  // 3..9
	loopCap := int32(rng.IntN(3) + 2) // 2..4

	var b strings.Builder
	fmt.Fprintf(&b, "module %s\n\n", modPath)

	// Shared deterministic preamble for this seed.
	fmt.Fprintf(&b, `struct Cell {
    val: Int32,
}

fn setCellConst(mut self: Cell) {
    self.val = %d
}

fn setMutConst(mut y: Int32) {
    y = %d
}

fn stepMut(mut x: Int32) -> Bool
    requires x >= -100 && x <= 100
    ensures x == old(x) + 1 && result == true
{
    x += 1
    return true
}

fn decMut(mut x: Int32) -> Bool
    requires x > 0 && x <= 100
    ensures x == old(x) - 1 && result == true
{
    x -= 1
    return true
}

fn bumpBy(mut x: Int32, d: Int32) -> Int32
    requires x >= -50 && x <= 50 && d >= -10 && d <= 10
    ensures x == old(x) + d && result == old(x) + d
{
    x += d
    return x
}

fn pureLinear(x: Int32) -> Int32
    requires x >= -50 && x <= 50
    ensures result == x * %d + %d
{
    let scaled = x * %d
    return scaled + %d
}

fn helperWriteback(x: Int32) -> Int32 {
    let mut y = x
    setMutConst(mut y)
    let mut c = Cell { val: y }
    c.setCellConst()
    return c.val
}

fn checkPosResult(x: Int32) -> Result<Bool, String> {
    if x < 0 {
        return Err("neg")
    }
    return Ok(true)
}

fn helperLetAndTry(x: Int32) -> Result<Int32, String>
    requires x >= -100 && x <= 100
{
    let ok = checkPosResult(x)?
    if ok {
        let doubled = x + x
        return Ok(doubled)
    }
    return Err("unreachable")
}

pub fn makeIdFn() -> fn(Int32) -> Int32 {
    return (x: Int32) => x
}

pub fn makeIncFn() -> fn(Int32) -> Int32 {
    return (x: Int32) => if x < 100 { x + 1 } else { x }
}

`, setK, setK, mul, bias, mul, bias)

	var targets []fuzzTarget

	// -------------------------------------------------------------------------
	// 1. Branches, match with shadowing binders & diverging arm, param shadowing
	// -------------------------------------------------------------------------
	{
		delta := int32(rng.IntN(4) + 1)
		variant := rng.IntN(4)
		switch variant {
		case 0: // Valid match with shadowing binder + diverging arm returning u
			fmt.Fprintf(&b, `pub fn fuzzBranchShadow(a: Int32, flag: Bool, opt: Option<Int32>) -> Int32
    requires a >= -20 && a <= 20
    ensures match opt {
        Some(w) => if flag { result == w } else { result == a + %d },
        None => result == a,
    }
{
    let u = match opt {
        Some(a) => a,
        None => return a,
    }
    if flag {
        return u
    }
    let a = a + %d
    return a
}

`, delta, delta)
		case 1: // Perturbed: returns outer shadowed `a` instead of `u` (Audit #2 P0-A/P0-B)
			fmt.Fprintf(&b, `pub fn fuzzBranchShadow(a: Int32, flag: Bool, opt: Option<Int32>) -> Int32
    requires a >= -20 && a <= 20
    ensures match opt {
        Some(w) => result == w,
        None => result == a,
    }
{
    let a = a + %d
    let u = match opt {
        Some(a) => a,
        None => return a,
    }
    if flag {
        return a
    }
    return u
}

`, delta)
		case 2: // Valid early return via `?` with shadowing before `?`
			fmt.Fprintf(&b, `pub fn fuzzBranchShadow(a: Int32, flag: Bool, opt: Option<Int32>) -> Result<Int32, Int32>
    requires a >= -20 && a <= 20
    ensures match result {
        Ok(v) => v == a + %d,
        Err(e) => e == a,
    }
{
    let orig = a
    let r: Result<Int32, Int32> = if flag { Ok(orig) } else { Err(orig) }
    let v = r?
    let a = v + %d
    return Ok(a)
}

`, delta, delta)
		default: // Perturbed `?` early return after shadowing `a`
			fmt.Fprintf(&b, `pub fn fuzzBranchShadow(a: Int32, flag: Bool, opt: Option<Int32>) -> Result<Int32, Int32>
    requires a >= -20 && a <= 20
    ensures match result {
        Ok(_) => true,
        Err(e) => e == a,
    }
{
    let a = a + %d
    let r: Result<Int32, Int32> = if flag { Ok(a) } else { Err(a) }
    let v = r?
    return Ok(v)
}

`, delta)
		}

		targets = append(targets, fuzzTarget{
			name: "fuzzBranchShadow",
			inputs: func(_ context.Context, _ *interp.Runtime, _ string) ([][]interp.Value, error) {
				return [][]interp.Value{
					{interp.Int32Val(0), interp.TrueValue, interp.NewSome(interp.Int32Val(7))},
					{interp.Int32Val(5), interp.FalseValue, interp.NewSome(interp.Int32Val(-2))},
					{interp.Int32Val(-3), interp.TrueValue, interp.NewNone()},
					{interp.Int32Val(4), interp.FalseValue, interp.NewNone()},
				}, nil
			},
		})
	}

	// -------------------------------------------------------------------------
	// 2. Short-circuit `&&` / `||` with mutating RHS calls
	// -------------------------------------------------------------------------
	{
		variant := rng.IntN(4)
		switch variant {
		case 0: // Valid short-circuit && and ||
			fmt.Fprintf(&b, `pub fn fuzzShortCircuit(x: Int32, b: Bool) -> Int32
    requires x >= -20 && x <= 20
    ensures if b { result == x + 1 } else { result == x }
{
    let mut v: Int32 = x
    let _ = false && stepMut(mut v)
    let _ = true || stepMut(mut v)
    let _ = b && stepMut(mut v)
    return v
}

`)
		case 1: // Valid short-circuit || when !b
			fmt.Fprintf(&b, `pub fn fuzzShortCircuit(x: Int32, b: Bool) -> Int32
    requires x >= -20 && x <= 20
    ensures if b { result == x } else { result == x + 1 }
{
    let mut v: Int32 = x
    let _ = b || stepMut(mut v)
    return v
}

`)
		case 2: // Perturbed: wrongly asserts unevaluated `false && stepMut` mutated `v`
			fmt.Fprintf(&b, `pub fn fuzzShortCircuit(x: Int32, b: Bool) -> Int32
    requires x >= -20 && x <= 20
    ensures result == x + 1
{
    let mut v: Int32 = x
    let _ = false && stepMut(mut v)
    return v
}

`)
		default: // Perturbed: wrongly asserts `b || stepMut` always mutates `v`
			fmt.Fprintf(&b, `pub fn fuzzShortCircuit(x: Int32, b: Bool) -> Int32
    requires x >= -20 && x <= 20
    ensures result == x + 1
{
    let mut v: Int32 = x
    let _ = b || stepMut(mut v)
    return v
}

`)
		}

		targets = append(targets, fuzzTarget{
			name: "fuzzShortCircuit",
			inputs: func(_ context.Context, _ *interp.Runtime, _ string) ([][]interp.Value, error) {
				return [][]interp.Value{
					{interp.Int32Val(0), interp.TrueValue},
					{interp.Int32Val(0), interp.FalseValue},
					{interp.Int32Val(5), interp.TrueValue},
					{interp.Int32Val(-4), interp.FalseValue},
				}, nil
			},
		})
	}

	// -------------------------------------------------------------------------
	// 3. `while ... invariant ... decreases` INCLUDING mutating conditions
	// -------------------------------------------------------------------------
	{
		variant := rng.IntN(4)
		switch variant {
		case 0: // Valid mutating condition decrementing directly
			fmt.Fprintf(&b, `pub fn fuzzWhileMutCond(init: Int32) -> Int32
    requires init >= 0 && init <= 4
    ensures result == 0
{
    let mut n: Int32 = init
    while {
        if n > 0 {
            n -= 1
            true
        } else {
            false
        }
    }
        invariant n >= 0 && n <= init
        decreases n
    {
    }
    return n
}

`)
		case 1: // Valid mutating condition calling `decMut(mut n)`
			fmt.Fprintf(&b, `pub fn fuzzWhileMutCond(init: Int32) -> Int32
    requires init >= 0 && init <= 4
    ensures result == 0
{
    let mut n: Int32 = init
    let mut steps: Int32 = 0
    while {
        if n > 0 {
            decMut(mut n)
        } else {
            false
        }
    }
        invariant n >= 0 && n <= init && steps >= 0 && steps <= init
        decreases n
    {
        if steps < init {
            steps += 1
        }
    }
    return n
}

`)
		case 2: // Adversarial Audit #4 P0-1: condition resets `n = loopCap`, body sets `n = 0`
			fmt.Fprintf(&b, `pub fn fuzzWhileMutCond(init: Int32) -> Int32
    requires init >= 0 && init <= 4
    ensures false
{
    let mut n: Int32 = 0
    while {
        n = %d
        true
    }
        invariant n >= 0 && n <= %d
        decreases n
    {
        n = 0
    }
    return init
}

`, loopCap, loopCap)
		default: // Adversarial variant with condition helper + wrong ensures
			fmt.Fprintf(&b, `pub fn fuzzWhileMutCond(init: Int32) -> Int32
    requires init >= 0 && init <= 4
    ensures result == init + 1
{
    let mut n: Int32 = init
    while {
        if n > 0 {
            n -= 1
            true
        } else {
            false
        }
    }
        invariant n >= 0 && n <= init
        decreases n
    {
    }
    return n
}

`)
		}

		targets = append(targets, fuzzTarget{
			name: "fuzzWhileMutCond",
			inputs: func(_ context.Context, _ *interp.Runtime, _ string) ([][]interp.Value, error) {
				return [][]interp.Value{
					{interp.Int32Val(0)},
					{interp.Int32Val(1)},
					{interp.Int32Val(3)},
				}, nil
			},
		})
	}

	// -------------------------------------------------------------------------
	// 4. `for`-in loops over ranges and lists
	// -------------------------------------------------------------------------
	{
		variant := rng.IntN(3)
		switch variant {
		case 0: // Valid for-in over list with accumulator invariant
			fmt.Fprintf(&b, `pub fn fuzzForIn(xs: List<Int32>, n: Int32) -> Int32
    requires n >= 0 && n <= 4
    ensures result >= 0
{
    let mut count: Int32 = 0
    for x in xs
        invariant count >= 0 && count <= 1000
    {
        if x >= 0 && count < 1000 {
            count += 1
        }
    }
    return count
}

`)
		case 1: // Valid for-in over range 0..<n
			fmt.Fprintf(&b, `pub fn fuzzForIn(xs: List<Int32>, n: Int32) -> Int32
    requires n >= 0 && n <= 4
    ensures result >= 0 && result <= 100
{
    let mut acc: Int32 = 0
    for i in 0..<n
        invariant acc >= 0 && acc <= 100
    {
        if i >= 0 && acc < 100 {
            acc += 1
        }
    }
    return acc
}

`)
		default: // Adversarial Audit #1 P0-4 / Audit #2 P0-A: unproven element invariant
			fmt.Fprintf(&b, `pub fn fuzzForIn(xs: List<Int32>, n: Int32) -> Int32
    requires n >= 0 && n <= 4
    ensures result >= 0
{
    let mut sum: Int32 = 0
    for x in xs
        invariant x >= 0 && sum >= 0 && sum <= 1000
    {
        assert x >= 0
        if sum < 1000 {
            sum += 1
        }
    }
    return sum
}

`)
		}

		targets = append(targets, fuzzTarget{
			name: "fuzzForIn",
			inputs: func(_ context.Context, _ *interp.Runtime, _ string) ([][]interp.Value, error) {
				return [][]interp.Value{
					{makeInt32List(-1, 0, 4), interp.Int32Val(0)},
					{makeInt32List(1, 2, 3), interp.Int32Val(3)},
					{makeInt32List(), interp.Int32Val(2)},
				}, nil
			},
		})
	}

	// -------------------------------------------------------------------------
	// 5. `Set`, `Map`, and `List` ops (duplicate inserts + compound index assign)
	// -------------------------------------------------------------------------
	{
		variant := rng.IntN(4)
		switch variant {
		case 0: // Valid Set/Map duplicate insert semantics
			fmt.Fprintf(&b, `pub fn fuzzCollections(k1: Int32, k2: Int32) -> Bool
    requires k1 >= 0 && k1 <= 10 && k2 >= 0 && k2 <= 10
    ensures result == true
{
    let mut s: Set<Int32> = Set.new()
    s.insert(k1)
    s.insert(k1)
    let setOk = s.len() == 1 && s.contains(k1)

    let mut m: Map<String, Int32> = Map.new()
    m.insert(key: "a", value: k1)
    m.insert(key: "a", value: k2)
    let mapOk = m.len() == 1 && m.get("a") == Some(k2)
    return setOk && mapOk
}

`)
		case 1: // Valid List compound assign with side-effecting index & RHS (Audit #3 P0-3)
			fmt.Fprintf(&b, `pub fn fuzzCollections(k1: Int32, k2: Int32) -> Bool
    requires k1 >= 0 && k1 <= 10 && k2 >= 0 && k2 <= 10
    ensures result == true
{
    let mut xs: List<Int32> = [k1, k2, 5]
    let mut i: Int32 = 0
    xs[i] += bumpBy(x: mut i, d: 1)
    let ok1 = xs[0] == k1 + 1 && xs[1] == k2 && i == 1

    let mut j: Int32 = 0
    xs[bumpBy(x: mut j, d: 1)] += 2
    let ok2 = j == 1 && xs[1] == k2 + 2
    return ok1 && ok2
}

`)
		case 2: // Perturbed Set/Map duplicate insert (false len == 2 or stale value)
			fmt.Fprintf(&b, `pub fn fuzzCollections(k1: Int32, k2: Int32) -> Bool
    requires k1 >= 0 && k1 <= 10 && k2 >= 0 && k2 <= 10
    ensures result == true
{
    let mut s: Set<Int32> = Set.new()
    s.insert(k1)
    s.insert(k1)
    assert s.len() == 2
    return true
}

`)
		default: // Perturbed List compound assign assuming stale/double index eval
			fmt.Fprintf(&b, `pub fn fuzzCollections(k1: Int32, k2: Int32) -> Bool
    requires k1 >= 0 && k1 <= 10 && k2 >= 0 && k2 <= 10
    ensures result == true
{
    let mut xs: List<Int32> = [k1, k2, 5]
    let mut i: Int32 = 0
    xs[i] += bumpBy(x: mut i, d: 1)
    return xs[0] == k2 + 1
}

`)
		}

		targets = append(targets, fuzzTarget{
			name: "fuzzCollections",
			inputs: func(_ context.Context, _ *interp.Runtime, _ string) ([][]interp.Value, error) {
				return [][]interp.Value{
					{interp.Int32Val(1), interp.Int32Val(4)},
					{interp.Int32Val(3), interp.Int32Val(3)},
					{interp.Int32Val(0), interp.Int32Val(7)},
				}, nil
			},
		})
	}

	// -------------------------------------------------------------------------
	// 6. Pure contract helpers with `let`, `mut` write-back, `mut self`, and `?`
	// -------------------------------------------------------------------------
	{
		variant := rng.IntN(3)
		switch variant {
		case 0: // Valid write-back helper in ensures
			fmt.Fprintf(&b, `pub fn fuzzContractHelpers(x: Int32) -> Int32
    requires x >= 0 && x <= 20
    ensures result == helperWriteback(x)
{
    return %d
}

`, setK)
		case 1: // Valid let + try helper in ensures
			fmt.Fprintf(&b, `pub fn fuzzContractHelpers(x: Int32) -> Int32
    requires x >= 0 && x <= 20
    ensures helperLetAndTry(x) == Ok(result)
{
    return x + x
}

`)
		default: // Perturbed: returns `x` instead of `helperWriteback(x)` (Audit #2 P0-C)
			fmt.Fprintf(&b, `pub fn fuzzContractHelpers(x: Int32) -> Int32
    requires x >= 0 && x <= 20
    ensures result == helperWriteback(x)
{
    return x
}

`)
		}

		targets = append(targets, fuzzTarget{
			name: "fuzzContractHelpers",
			inputs: func(_ context.Context, _ *interp.Runtime, _ string) ([][]interp.Value, error) {
				return [][]interp.Value{
					{interp.Int32Val(0)},
					{interp.Int32Val(1)},
					{interp.Int32Val(12)},
				}, nil
			},
		})
	}

	// -------------------------------------------------------------------------
	// 7. Bounded `forall`/`exists` quantifiers calling pure functions & closures
	// -------------------------------------------------------------------------
	{
		variant := rng.IntN(5)
		switch variant {
		case 0: // Valid forall calling pure helper & let-block
			fmt.Fprintf(&b, `pub fn fuzzQuantPureClosure(n: Int32) -> Bool
    requires n >= 0 && n <= 4
    ensures result == true
{
    let a = forall k in 0..<n => pureLinear(k) == k * %d + %d
    let c = forall k in 0..<n => {
        let y = pureLinear(k)
        y >= %d
    }
    assert a && c
    return a && c
}

`, mul, bias, bias)
		case 1: // Valid forall + exists calling local closure
			fmt.Fprintf(&b, `pub fn fuzzQuantPureClosure(n: Int32) -> Bool
    requires n >= 1 && n <= 4
    ensures result == true
{
    let g = (k: Int32) => if k >= -50 && k <= 50 { k * %d + %d } else { 0 }
    let allOk = forall k in 0..<n => g(k) == k * %d + %d
    let exOk = exists k in 0..<n => g(k) == %d
    assert allOk && exOk
    return allOk && exOk
}

`, mul, bias, mul, bias, bias)
		case 2: // Adversarial Audit #4 P0-4 q03: negated forall with pure helper (n >= 2 so constant call can't match)
			fmt.Fprintf(&b, `pub fn fuzzQuantPureClosure(n: Int32) -> Bool
    requires n >= 2 && n <= 4
{
    assert !(forall k in 0..<n => pureLinear(k) == k * %d + %d)
    return true
}

`, mul, bias)
		case 3: // Adversarial Audit #4 P0-4 q07: negated forall with local closure (n >= 2)
			fmt.Fprintf(&b, `pub fn fuzzQuantPureClosure(n: Int32) -> Bool
    requires n >= 2 && n <= 4
{
    let g = (k: Int32) => if k >= -50 && k <= 50 { k * %d + %d } else { 0 }
    assert !(forall k in 0..<n => g(k) == k * %d + %d)
    return true
}

`, mul, bias, mul, bias)
		default: // Adversarial Audit #4 P0-4 r08: negated forall with call in let-block (n >= 2)
			fmt.Fprintf(&b, `pub fn fuzzQuantPureClosure(n: Int32) -> Bool
    requires n >= 2 && n <= 4
{
    assert !(forall k in 0..<n => {
        let y = pureLinear(k)
        y == k * %d + %d
    })
    return true
}

`, mul, bias)
		}

		targets = append(targets, fuzzTarget{
			name: "fuzzQuantPureClosure",
			inputs: func(_ context.Context, _ *interp.Runtime, _ string) ([][]interp.Value, error) {
				if variant == 0 {
					return [][]interp.Value{
						{interp.Int32Val(0)},
						{interp.Int32Val(1)},
						{interp.Int32Val(3)},
					}, nil
				}
				if variant >= 2 {
					return [][]interp.Value{
						{interp.Int32Val(2)},
						{interp.Int32Val(3)},
						{interp.Int32Val(4)},
					}, nil
				}
				return [][]interp.Value{
					{interp.Int32Val(1)},
					{interp.Int32Val(2)},
					{interp.Int32Val(3)},
				}, nil
			},
		})
	}

	// -------------------------------------------------------------------------
	// 8. Quantifier over `List<Int32>` calling higher-order `fn` parameter
	// -------------------------------------------------------------------------
	{
		useInc := rng.IntN(2) == 1
		adversarial := rng.IntN(2) == 1
		if !useInc {
			if !adversarial {
				fmt.Fprintf(&b, `pub fn fuzzQuantFnParam(xs: List<Int32>, p: fn(Int32) -> Int32) -> Bool
    requires forall x in xs => p(x) == x
    ensures result == true
{
    if xs.len() > 0 {
        assert p(xs[0]) == xs[0]
    }
    return true
}

`)
			} else {
				// Audit #4 P0-4 r01 shape
				fmt.Fprintf(&b, `pub fn fuzzQuantFnParam(xs: List<Int32>, p: fn(Int32) -> Int32) -> Bool
    requires forall x in xs => p(x) == x
    ensures xs.len() < 2 || xs[0] == xs[1]
{
    return true
}

`)
			}
		} else {
			if !adversarial {
				fmt.Fprintf(&b, `pub fn fuzzQuantFnParam(xs: List<Int32>, p: fn(Int32) -> Int32) -> Bool
    requires forall x in xs => p(x) == (if x < 100 { x + 1 } else { x })
    ensures result == true
{
    if xs.len() > 0 && xs[0] < 100 {
        assert p(xs[0]) == xs[0] + 1
    }
    return true
}

`)
			} else {
				fmt.Fprintf(&b, `pub fn fuzzQuantFnParam(xs: List<Int32>, p: fn(Int32) -> Int32) -> Bool
    requires forall x in xs => p(x) == (if x < 100 { x + 1 } else { x })
    ensures xs.len() < 2 || xs[0] == xs[1]
{
    return true
}

`)
			}
		}

		makerName := "makeIdFn"
		if useInc {
			makerName = "makeIncFn"
		}
		targets = append(targets, fuzzTarget{
			name: "fuzzQuantFnParam",
			inputs: func(ctx context.Context, rt *interp.Runtime, mp string) ([][]interp.Value, error) {
				fnVal, trap := rt.EvalFunction(ctx, mp, makerName, nil, nil)
				if trap != nil {
					return nil, fmt.Errorf("%s trapped: %s", makerName, trap.Error())
				}
				return [][]interp.Value{
					{makeInt32List(), fnVal},
					{makeInt32List(1), fnVal},
					{makeInt32List(1, 2), fnVal},
					{makeInt32List(-3, 5, 9), fnVal},
				}, nil
			},
		})
	}

	// -------------------------------------------------------------------------
	// 9. Multi-feature combo: mutating while + Set dup + closure forall + shadow
	// -------------------------------------------------------------------------
	{
		adversarial := rng.IntN(3) == 0
		if !adversarial {
			fmt.Fprintf(&b, `pub fn fuzzCombo(a: Int32, flag: Bool) -> Int32
    requires a >= 1 && a <= 4
    ensures result == a
{
    let mut s: Set<Int32> = Set.new()
    s.insert(a)
    s.insert(a)
    assert s.len() == 1

    let mut n: Int32 = a
    let mut count: Int32 = 0
    while {
        if n > 0 {
            n -= 1
            true
        } else {
            false
        }
    }
        invariant n >= 0 && n <= a && count >= 0 && count <= a && n + count == a
        decreases n
    {
        count += 1
    }

    let g = (k: Int32) => if k >= -50 && k <= 50 { k + 1 } else { 0 }
    assert forall k in 0..<a => {
        let y = g(k)
        y == k + 1
    }

    let mut untouched: Int32 = count
    let _ = false && stepMut(mut untouched)
    if flag {
        let a = untouched
        return a
    }
    return untouched
}

`)
		} else {
			// Adversarial combo mixing mutating while-cond reset + closure quantifier
			fmt.Fprintf(&b, `pub fn fuzzCombo(a: Int32, flag: Bool) -> Int32
    requires a >= 1 && a <= 4
    ensures result == a + 1
{
    let mut s: Set<Int32> = Set.new()
    s.insert(a)
    s.insert(a)

    let mut n: Int32 = a
    while {
        if n > 0 {
            n -= 1
            true
        } else {
            false
        }
    }
        invariant n >= 0 && n <= a
        decreases n
    {
    }

    let g = (k: Int32) => if k >= -50 && k <= 50 { k + 1 } else { 0 }
    let ok = forall k in 0..<a => g(k) == k + 1
    let mut res: Int32 = a
    let _ = (!ok) && stepMut(mut res)
    if flag {
        let a = res
        return a
    }
    return res
}

`)
		}

		targets = append(targets, fuzzTarget{
			name: "fuzzCombo",
			inputs: func(_ context.Context, _ *interp.Runtime, _ string) ([][]interp.Value, error) {
				return [][]interp.Value{
					{interp.Int32Val(1), interp.TrueValue},
					{interp.Int32Val(2), interp.FalseValue},
					{interp.Int32Val(4), interp.TrueValue},
				}, nil
			},
		})
	}

	return fuzzModule{
		seed:    seed,
		modPath: modPath,
		source:  b.String(),
		targets: targets,
	}
}

// TestL2FuzzDifferential runs a deterministic seeded differential fuzz suite
// across 24 fixed seeds comparing L2 SMT verification against the reference
// interpreter (`internal/interp`).
//
// Golden Soundness Invariant:
//   For EVERY generated function that `verify.RunL2` reports as 100%
//   `StatusVerified` (every VC for that function verified, >= 1 VC), executing
//   the function in `interp.Runtime` on concrete inputs satisfying `requires`
//   MUST NEVER trap. Any trap is an immediate L2 soundness failure.
func TestL2FuzzDifferential(t *testing.T) {
	ctx := context.Background()
	cfg := requireZ3Config(t, 10*time.Second)

	const numSeeds = 24
	totalVerifiedFns := 0
	totalInterpRuns := 0
	totalRefutedFns := 0

	for seed := uint64(1); seed <= numSeeds; seed++ {
		fm := buildSeededFuzzModule(seed)

		prog := sir.CheckSingleSource(
			fmt.Sprintf("fuzz_s%d.sheer", seed),
			fm.source,
			sir.LayerService,
			false,
			sir.CheckOptions{},
		)
		if cst.HasErrors(prog.Diagnostics) {
			var msgs []string
			for _, d := range prog.Diagnostics {
				msgs = append(msgs, d.String())
			}
			t.Fatalf("seed=%d: generated program failed SIR check:\n%s\n\n--- SOURCE ---\n%s",
				seed, strings.Join(msgs, "\n"), fm.source)
		}

		virProg := vir.Lower(prog, vir.LowerOptions{})
		if cst.HasErrors(virProg.Diagnostics) {
			t.Fatalf("seed=%d: generated program failed VIR lowering: %v\n\n--- SOURCE ---\n%s",
				seed, virProg.Diagnostics, fm.source)
		}

		results, err := RunL2(ctx, prog, virProg, L2Options{Solver: cfg})
		if err != nil {
			t.Fatalf("seed=%d: RunL2 failed: %v\n\n--- SOURCE ---\n%s", seed, err, fm.source)
		}

		// Fail fast on any SMT encoding/solver error across the entire module.
		for _, r := range results {
			if r.Status == StatusSolverError || r.Status == StatusToolUnavailable {
				t.Fatalf("seed=%d: unexpected %s on VC %s (decl=%q kind=%s): detail=%q\n\n--- SOURCE ---\n%s",
					seed, r.Status, r.ID, r.Decl, r.Kind, r.Detail, fm.source)
			}
		}

		rt, err := interp.New(prog, interp.Options{StepLimit: 100_000})
		if err != nil {
			t.Fatalf("seed=%d: interp.New failed: %v", seed, err)
		}

		for _, target := range fm.targets {
			vcCount := 0
			allVerified := true
			anyRefuted := false
			for _, r := range results {
				if !matchesDeclExact(r.Decl, target.name) {
					continue
				}
				vcCount++
				if r.Status != StatusVerified {
					allVerified = false
				}
				if r.Status == StatusRefuted {
					anyRefuted = true
				}
			}
			if anyRefuted {
				totalRefutedFns++
			}
			if vcCount == 0 || !allVerified {
				continue
			}

			totalVerifiedFns++
			argSets, err := target.inputs(ctx, rt, fm.modPath)
			if err != nil {
				t.Fatalf("seed=%d target=%s: failed to construct inputs: %v", seed, target.name, err)
			}
			for idx, args := range argSets {
				totalInterpRuns++
				_, trap := rt.EvalFunction(ctx, fm.modPath, target.name, args, nil)
				if trap != nil {
					t.Fatalf("L2 SOUNDNESS VIOLATION (seed=%d, fn=%s.%s, input#%d=%v): "+
						"RunL2 reported 100%% StatusVerified (%d VCs), but internal/interp TRAPPED: %s\n\n--- GENERATED SHEER SOURCE ---\n%s",
						seed, fm.modPath, target.name, idx, args, vcCount, trap.Error(), fm.source)
				}
			}
		}
	}

	if totalVerifiedFns < 40 {
		t.Fatalf("fuzz coverage too low: only %d functions achieved 100%% StatusVerified across %d seeds (expected >= 40)",
			totalVerifiedFns, numSeeds)
	}
	if totalRefutedFns < 20 {
		t.Fatalf("adversarial coverage too low: only %d functions were refuted by L2 across %d seeds (expected >= 20)",
			totalRefutedFns, numSeeds)
	}
	t.Logf("L2 fuzz differential passed: seeds=%d verifiedFns=%d interpRuns=%d refutedFns=%d",
		numSeeds, totalVerifiedFns, totalInterpRuns, totalRefutedFns)
}

// TestL2FuzzGeneratorAllSeedsWellFormed verifies that all 24 deterministic fuzz
// seeds parse, SIR-check, and VIR-lower cleanly with zero diagnostics.
func TestL2FuzzGeneratorAllSeedsWellFormed(t *testing.T) {
	const numSeeds = 24
	for seed := uint64(1); seed <= numSeeds; seed++ {
		fm := buildSeededFuzzModule(seed)
		prog := sir.CheckSingleSource(
			fmt.Sprintf("fuzz_s%d.sheer", seed),
			fm.source,
			sir.LayerService,
			false,
			sir.CheckOptions{},
		)
		if cst.HasErrors(prog.Diagnostics) {
			var msgs []string
			for _, d := range prog.Diagnostics {
				msgs = append(msgs, d.String())
			}
			t.Fatalf("seed=%d: SIR errors:\n%s\n\n--- SOURCE ---\n%s",
				seed, strings.Join(msgs, "\n"), fm.source)
		}
		virProg := vir.Lower(prog, vir.LowerOptions{})
		if cst.HasErrors(virProg.Diagnostics) {
			t.Fatalf("seed=%d: VIR errors: %v\n\n--- SOURCE ---\n%s",
				seed, virProg.Diagnostics, fm.source)
		}
		if len(virProg.VCs) == 0 {
			t.Fatalf("seed=%d: expected non-empty VCs", seed)
		}
	}
}
