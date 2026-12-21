package sir

import (
	"testing"
)

func TestAudit4QuantifierPurity(t *testing.T) {
	rejectCases := []struct {
		name     string
		layer    Layer
		src      string
		wantCode string
	}{
		{
			name:  "compound_assign_in_forall",
			layer: LayerDomain,
			src: `module test.audit4.quant_assign
pub fn bad() -> Bool {
    let mut i = 0
    return forall k in 0..<3 => {
        i += 1
        k >= 0
    }
}
`,
			wantCode: "SHR-CONTRACT-IMPURE",
		},
		{
			name:  "simple_assign_in_exists",
			layer: LayerDomain,
			src: `module test.audit4.quant_assign_exists
pub fn bad() -> Bool {
    let mut i = 0
    return exists k in 0..<3 => {
        i = k
        k == 1
    }
}
`,
			wantCode: "SHR-CONTRACT-IMPURE",
		},
		{
			name:  "q01_mut_arg_call_in_forall",
			layer: LayerDomain,
			src: `module test.audit4.quant_mut_arg
pub fn bump(mut x: Int32) {
    x += 1
}
pub fn bad() -> Bool {
    let mut i = 0
    return forall k in 0..<3 => {
        bump(mut i)
        k >= 0
    }
}
`,
			wantCode: "SHR-CONTRACT-IMPURE",
		},
		{
			name:  "r06_set_insert_in_forall",
			layer: LayerDomain,
			src: `module test.audit4.quant_set_insert
pub fn bad() -> Bool {
    let mut s: Set<Int32> = Set.new()
    return forall k in 0..<3 => {
        s.insert(1)
        k >= 0
    }
}
`,
			wantCode: "SHR-CONTRACT-IMPURE",
		},
		{
			name:  "list_push_in_forall",
			layer: LayerDomain,
			src: `module test.audit4.quant_list_push
pub fn bad() -> Bool {
    let mut xs: List<Int32> = List.new()
    return forall k in 0..<3 => {
        xs.push(k)
        k >= 0
    }
}
`,
			wantCode: "SHR-CONTRACT-IMPURE",
		},
		{
			name:  "user_mut_self_method_in_forall",
			layer: LayerDomain,
			src: `module test.audit4.quant_mut_self
pub struct Boxed {
    pub v: Int32,
}
pub fn inc(mut self: Boxed) {
    self.v += 1
}
pub fn bad() -> Bool {
    let mut b = Boxed { v: 0 }
    return forall k in 0..<3 => {
        b.inc()
        k >= 0
    }
}
`,
			wantCode: "SHR-CONTRACT-IMPURE",
		},
		{
			name:  "return_in_forall",
			layer: LayerDomain,
			src: `module test.audit4.quant_return
pub fn bad() -> Bool {
    return forall k in 0..<3 => {
        if k == 1 {
            return false
        }
        k >= 0
    }
}
`,
			wantCode: "SHR-CONTRACT-IMPURE",
		},
		{
			name:  "try_result_in_forall",
			layer: LayerDomain,
			src: `module test.audit4.quant_try_res
pub fn bad(r: Result<Int32, String>) -> Result<Bool, String> {
    let ok = forall k in 0..<3 => {
        let v = r?
        v >= k
    }
    return Ok(ok)
}
`,
			wantCode: "SHR-CONTRACT-IMPURE",
		},
		{
			name:  "try_option_in_forall",
			layer: LayerDomain,
			src: `module test.audit4.quant_try_opt
pub fn bad(o: Option<Int32>) -> Option<Bool> {
    let ok = forall k in 0..<3 => {
        let v = o?
        v >= k
    }
    return Some(ok)
}
`,
			wantCode: "SHR-CONTRACT-IMPURE",
		},
		{
			name:  "effect_call_in_forall",
			layer: LayerWorkflow,
			src: `module test.audit4.quant_effect
import std.time.clock.{Clock}
pub fn bad() -> Bool
    effects { Clock }
{
    return forall k in 0..<3 => Clock.nowMillis() >= 0
}
`,
			wantCode: "SHR-CONTRACT-IMPURE",
		},
		{
			name:  "actor_state_assign_in_forall",
			layer: LayerWorkflow,
			src: `module test.audit4.quant_actor_state
pub actor Counter() {
    state n: Int32 = 0

    @exclusive
    pub fn bad(self) -> Bool {
        return forall k in 0..<3 => {
            self.n += 1
            k >= 0
        }
    }
}
`,
			wantCode: "SHR-CONTRACT-IMPURE",
		},
	}

	for _, tc := range rejectCases {
		t.Run(tc.name, func(t *testing.T) {
			prog := CheckFiles(nil, []*FileInput{{
				RelPath: "test.sheer",
				Layer:   tc.layer,
				Source:  tc.src,
			}}, CheckOptions{})
			assertHasDiagCode(t, prog, tc.wantCode)
		})
	}

	allowCases := []struct {
		name  string
		layer Layer
		src   string
	}{
		{
			name:  "pure_let_block_in_forall",
			layer: LayerDomain,
			src: `module test.audit4.quant_pure_let
pub fn good(n: Int32) -> Bool
    requires n >= 0 && n <= 100
{
    return forall i in 0..<n => {
        let y = i + 1
        y > 0
    }
}
`,
		},
		{
			name:  "pure_helper_with_local_mut_called_from_forall",
			layer: LayerDomain,
			src: `module test.audit4.quant_pure_helper
pub fn dbl(x: Int32) -> Int32
    requires x >= 0 && x <= 100
{
    let mut acc = x
    acc += x
    return acc
}
pub fn good(n: Int32) -> Bool
    requires n >= 0 && n <= 100
{
    return forall i in 0..<n => {
        let y = dbl(i)
        y == i * 2
    }
}
`,
		},
	}

	for _, tc := range allowCases {
		t.Run(tc.name, func(t *testing.T) {
			prog := CheckFiles(nil, []*FileInput{{
				RelPath: "test.sheer",
				Layer:   tc.layer,
				Source:  tc.src,
			}}, CheckOptions{})
			assertZeroDiagnostics(t, prog)
		})
	}
}
