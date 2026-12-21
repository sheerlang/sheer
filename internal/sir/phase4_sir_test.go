package sir

import (
	"strings"
	"testing"

	"github.com/sheerlang/sheer/internal/cst"
)

func checkTestSrc(t *testing.T, src string) *Program {
	t.Helper()
	return CheckSingleSource("app/main.sheer", src, LayerService, false, CheckOptions{})
}

func assertNoErrors(t *testing.T, prog *Program) {
	t.Helper()
	if cst.HasErrors(prog.Diagnostics) {
		var msgs []string
		for _, d := range prog.Diagnostics {
			msgs = append(msgs, d.Code+": "+d.Message)
		}
		t.Fatalf("expected zero errors, got:\n%s", strings.Join(msgs, "\n"))
	}
}

func assertHasErrorCode(t *testing.T, prog *Program, code string) {
	t.Helper()
	for _, d := range prog.Diagnostics {
		if strings.HasPrefix(d.Code, "SHR-PARSE-") {
			t.Fatalf("unexpected parse error %s: %s", d.Code, d.Message)
		}
	}
	if !hasDiagCode(prog.Diagnostics, code) {
		var msgs []string
		for _, d := range prog.Diagnostics {
			msgs = append(msgs, d.Code+": "+d.Message)
		}
		t.Fatalf("expected diagnostic %s, got:\n%s", code, strings.Join(msgs, "\n"))
	}
}

func assertTypeClean(t *testing.T, label string, typ Type, allowedRows map[string]bool) {
	t.Helper()
	if typ == nil {
		return
	}
	switch v := typ.(type) {
	case *InferVar:
		t.Fatalf("%s contains surviving *InferVar %s", label, v.String())
	case *neverType:
		t.Fatalf("%s contains surviving *neverType", label)
	case *NamedType:
		for _, a := range v.Args {
			assertTypeClean(t, label, a, allowedRows)
		}
	case *FnType:
		for _, p := range v.Params {
			assertTypeClean(t, label, p.Type, allowedRows)
		}
		assertTypeClean(t, label, v.Return, allowedRows)
		assertRowClean(t, label, v.Effects, allowedRows)
	case *DerivedHandleType:
		assertRowClean(t, label, v.Provenance, allowedRows)
	}
}

func assertRowClean(t *testing.T, label string, row *EffectRow, allowedRows map[string]bool) {
	t.Helper()
	if row == nil {
		return
	}
	for _, a := range row.Atoms {
		if a.Kind == AtomRowVar {
			if strings.HasPrefix(a.Name, "$row#") {
				t.Fatalf("%s contains internal fresh row var %q", label, a.Name)
			}
			if !allowedRows[a.Name] {
				t.Fatalf("%s contains undeclared free row var %q", label, a.Name)
			}
		}
	}
}

// -----------------------------------------------------------------------------
// 1. B1: SHR-TYPE-ROWPARAM on Nominal Declarations
// -----------------------------------------------------------------------------

func TestPhase4_NominalRowParamRejected(t *testing.T) {
	cases := []struct {
		name string
		src  string
	}{
		{
			name: "struct_Retry_laundering",
			src: `module app
struct Retry<effects E> {
	f: fn() -> Int32 effects { E }
}
`,
		},
		{
			name: "enum_row_param",
			src: `module app
enum Box<effects E> {
	Hold(fn() -> Int32 effects { E })
}
`,
		},
		{
			name: "type_wrapper_row_param",
			src: `module app
type Callback<effects E>(fn() -> Int32 effects { E })
`,
		},
		{
			name: "actor_row_param",
			src: `module app
actor Runner<effects E>(f: fn() -> Int32 effects { E }) {
	state cur: fn() -> Int32 effects { E } = f
}
`,
		},
		{
			name: "interface_row_param",
			src: `module app
interface Handler<effects E> {
	fn tag(self) -> Int32
}
`,
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			prog := checkTestSrc(t, tc.src)
			assertHasErrorCode(t, prog, "SHR-TYPE-ROWPARAM")
		})
	}
}

func TestPhase4_RowParamAllowedOnFnMethodAndEffectOp(t *testing.T) {
	src := `module app

effect Logger {
	fn wrap<effects R>(f: fn() -> Int32 effects { R }) -> Int32 effects { R }
}

struct Tool {
	x: Int32
}

fn run<effects R>(self: Tool, f: fn() -> Int32 effects { R }) -> Int32 effects { R } {
	return f()
}

fn top<effects R>(f: fn() -> Int32 effects { R }) -> Int32 effects { R } {
	return f()
}
`
	prog := checkTestSrc(t, src)
	assertNoErrors(t, prog)
}

// -----------------------------------------------------------------------------
// 2. P0-9: SHR-EFFECT-OP-TYPEPARAM & SHR-IFACE-METHOD-TYPEPARAM
// -----------------------------------------------------------------------------

func TestPhase4_EffectOpAndInterfaceMethodTypeParams(t *testing.T) {
	t.Run("effect_op_rejects_data_type_param", func(t *testing.T) {
		src := `module app
effect Store {
	fn put<T>(v: T) -> Unit
}
`
		prog := checkTestSrc(t, src)
		assertHasErrorCode(t, prog, "SHR-EFFECT-OP-TYPEPARAM")
	})

	t.Run("effect_op_allows_row_param", func(t *testing.T) {
		src := `module app
effect Tx {
	fn run<effects R>(f: fn() -> Int32 effects { R }) -> Int32 effects { R }
}
`
		prog := checkTestSrc(t, src)
		assertNoErrors(t, prog)
	})

	t.Run("iface_method_rejects_data_type_param", func(t *testing.T) {
		src := `module app
interface Mapper {
	fn convert<U>(self, x: U) -> U
}
`
		prog := checkTestSrc(t, src)
		assertHasErrorCode(t, prog, "SHR-IFACE-METHOD-TYPEPARAM")
	})

	t.Run("iface_method_rejects_row_param", func(t *testing.T) {
		src := `module app
interface Runner {
	fn call<effects R>(self, f: fn() -> Int32) -> Int32
}
`
		prog := checkTestSrc(t, src)
		assertHasErrorCode(t, prog, "SHR-IFACE-METHOD-TYPEPARAM")
	})

	t.Run("iface_decl_allows_data_type_param", func(t *testing.T) {
		src := `module app
interface Codec<T> {
	fn decode(self) -> T
}
`
		prog := checkTestSrc(t, src)
		assertNoErrors(t, prog)
	})
}

// -----------------------------------------------------------------------------
// 3. SHR-TYPE-POLYREC: Polymorphic Data Type Recursion
// -----------------------------------------------------------------------------

func TestPhase4_PolymorphicRecursion(t *testing.T) {
	t.Run("reject_fn_nest_Option", func(t *testing.T) {
		src := `module app
fn nest<T>(x: T, n: Int32) -> Int32 {
	if n == 0 {
		return 0
	}
	return nest(x: Some(x), n: n - 1)
}
`
		prog := checkTestSrc(t, src)
		assertHasErrorCode(t, prog, "SHR-TYPE-POLYREC")
	})

	t.Run("reject_enum_Perfect", func(t *testing.T) {
		src := `module app
enum Perfect<T> {
	Leaf(T),
	Node(Option<Perfect<Option<T>>>),
}
`
		prog := checkTestSrc(t, src)
		assertHasErrorCode(t, prog, "SHR-TYPE-POLYREC")
	})

	t.Run("reject_mutual_fn_polyrec", func(t *testing.T) {
		src := `module app
fn f1<T>(x: T, n: Int32) -> Int32 {
	if n == 0 {
		return 0
	}
	return f2(y: Some(x), n: n - 1)
}

fn f2<U>(y: U, n: Int32) -> Int32 {
	if n == 0 {
		return 0
	}
	return f1(x: y, n: n - 1)
}
`
		prog := checkTestSrc(t, src)
		assertHasErrorCode(t, prog, "SHR-TYPE-POLYREC")
	})

	t.Run("allow_enum_Tree", func(t *testing.T) {
		src := `module app
enum Tree<T> {
	Leaf(T),
	Node(List<Tree<T>>),
}
`
		prog := checkTestSrc(t, src)
		assertNoErrors(t, prog)
	})

	t.Run("allow_fn_swap_cycle_weight_0", func(t *testing.T) {
		src := `module app
fn swap<A, B>(a: A, b: B, n: Int32) -> Int32 {
	if n == 0 {
		return 0
	}
	return swap(a: b, b: a, n: n - 1)
}
`
		prog := checkTestSrc(t, src)
		assertNoErrors(t, prog)
	})
}

// -----------------------------------------------------------------------------
// 4. B5: Row-Variable SCC Boxing Computation
// -----------------------------------------------------------------------------

func TestPhase4_RowSCCBoxing(t *testing.T) {
	src := `module app

effect Who {
	fn id() -> Int32
}

struct Wrap<T> {
	pub f: T
}

fn wrapBoth<effects E>(op: fn() -> Int32 effects { E }) -> Wrap<fn() -> Int32 effects { Who, E }> {
	return Wrap {
		f: () => {
			let _ = Who.id()
			return op()
		}
	}
}

fn rec<effects E>(op: fn() -> Int32 effects { E }, n: Int32) -> Int32 effects { Who, E } {
	if n == 0 {
		return op()
	}
	let w = wrapBoth(op)
	return rec(op: w.f, n: n - 1)
}

fn loopE<effects E>(op: fn() -> Int32 effects { E }, n: Int32) -> Int32 effects { E } {
	if n == 0 {
		return op()
	}
	return loopE(op: op, n: n - 1)
}
`
	prog := checkTestSrc(t, src)
	assertNoErrors(t, prog)

	var foundRecCall, foundWrapCall, foundLoopCall bool
	mod := prog.ModuleByPath["app"]
	for _, fnName := range mod.FnOrder {
		sig := mod.Fns[fnName]
		if sig == nil || sig.Decl == nil || sig.Decl.Body == nil {
			continue
		}
		walkBlockAST(sig.Decl.Body, nil, func(e cst.Expr) {
			call, ok := e.(*cst.CallExpr)
			if !ok {
				return
			}
			res := prog.CallTargets[call]
			if res == nil || res.Kind != CallFn {
				return
			}
			switch res.Name {
			case "rec":
				foundRecCall = true
				if len(res.RowInstantiations) != 1 {
					t.Fatalf("expected 1 row inst on rec call, got %d", len(res.RowInstantiations))
				}
				if !res.RowInstantiations[0].Boxed {
					t.Fatalf("expected rec(op: wrapBoth(op), ...) RowInstantiation.Boxed == true, got false (row=%s)",
						res.RowInstantiations[0].Row.String())
				}
			case "wrapBoth":
				foundWrapCall = true
				if len(res.RowInstantiations) != 1 {
					t.Fatalf("expected 1 row inst on wrapBoth call, got %d", len(res.RowInstantiations))
				}
				if res.RowInstantiations[0].Boxed {
					t.Fatalf("expected wrapBoth(op) RowInstantiation.Boxed == false, got true")
				}
			case "loopE":
				foundLoopCall = true
				if len(res.RowInstantiations) != 1 {
					t.Fatalf("expected 1 row inst on loopE call, got %d", len(res.RowInstantiations))
				}
				if res.RowInstantiations[0].Boxed {
					t.Fatalf("expected loopE(op: op, ...) RowInstantiation.Boxed == false, got true")
				}
			}
		})
	}
	if !foundRecCall || !foundWrapCall || !foundLoopCall {
		t.Fatalf("missing expected calls: rec=%v wrapBoth=%v loopE=%v", foundRecCall, foundWrapCall, foundLoopCall)
	}
}

// -----------------------------------------------------------------------------
// 5. B4: SHR-TYPE-ACTOR-ADAPT (All 4 Opus Rejection Cases + Positive Lone-Row)
// -----------------------------------------------------------------------------

func TestPhase4_ActorRepresentationAdapt(t *testing.T) {
	t.Run("reject_field_label_mismatch_Who_R_vs_Who_E", func(t *testing.T) {
		src := `module app
effect Who {
	fn id() -> Int32
}
actor Holder<T>(init: T) {
	state cur: T = init
	@exclusive pub fn get(self) -> T { return self.cur }
}
fn callee<effects R>(h: Holder<fn() -> Int32 effects { Who, R }>) -> Int32 effects { Who, R, stateful } {
	let f = h.get()
	return f()
}
fn caller<effects E>(h: Holder<fn() -> Int32 effects { Who, E }>) -> Int32 effects { Who, E, stateful } {
	return callee(h)
}
`
		prog := checkTestSrc(t, src)
		assertHasErrorCode(t, prog, "SHR-TYPE-ACTOR-ADAPT")
	})

	t.Run("reject_return_direction_Who_R_with_empty_R", func(t *testing.T) {
		src := `module app
effect Who {
	fn id() -> Int32
}
actor Holder<T>(init: T) {
	state cur: T = init
	@exclusive pub fn get(self) -> T { return self.cur }
}
fn mk<effects R>(cb: fn() -> Int32 effects { R }) -> Holder<fn() -> Int32 effects { Who, R }> {
	let f: fn() -> Int32 effects { Who, R } = () => {
		let _ = Who.id()
		return cb()
	}
	return Holder(f)
}
fn caller() -> Int32 effects { Who, stateful } {
	let h = mk(() => 1)
	let f = h.get()
	return f()
}
`
		prog := checkTestSrc(t, src)
		assertHasErrorCode(t, prog, "SHR-TYPE-ACTOR-ADAPT")
	})

	t.Run("reject_effect_op_boxed_R", func(t *testing.T) {
		src := `module app
effect Who {
	fn id() -> Int32
}
actor Holder<T>(init: T) {
	state cur: T = init
	@exclusive pub fn get(self) -> T { return self.cur }
}
effect Reg {
	fn put<effects R>(h: Holder<fn() -> Int32 effects { R }>) -> Unit
}
fn caller(h: Holder<fn() -> Int32 effects { Who }>) -> Unit effects { Reg } {
	Reg.put(h)
}
`
		prog := checkTestSrc(t, src)
		assertHasErrorCode(t, prog, "SHR-TYPE-ACTOR-ADAPT")
	})

	t.Run("reject_fn_returning_Holder_with_Who_R", func(t *testing.T) {
		src := `module app
effect Who {
	fn id() -> Int32
}
actor Holder<T>(init: T) {
	state cur: T = init
	@exclusive pub fn get(self) -> T { return self.cur }
}
fn mkFn<effects R>(cb: fn() -> Int32 effects { R }) -> fn() -> Holder<fn() -> Int32 effects { Who, R }> {
	return () => {
		let f: fn() -> Int32 effects { Who, R } = () => {
			let _ = Who.id()
			return cb()
		}
		return Holder(f)
	}
}
fn caller() -> Int32 effects { Who, stateful } {
	let g = mkFn(() => 1)
	let h = g()
	let f = h.get()
	return f()
}
`
		prog := checkTestSrc(t, src)
		assertHasErrorCode(t, prog, "SHR-TYPE-ACTOR-ADAPT")
	})

	t.Run("allow_pure_lone_row_E_to_R", func(t *testing.T) {
		src := `module app
effect Who {
	fn id() -> Int32
}
actor Holder<T>(init: T) {
	state cur: T = init
	@exclusive pub fn get(self) -> T { return self.cur }
}
fn callee<effects R>(h: Holder<fn() -> Int32 effects { R }>) -> Int32 effects { R, stateful } {
	let f = h.get()
	return f()
}
fn caller<effects E>(h: Holder<fn() -> Int32 effects { E }>) -> Int32 effects { E, stateful } {
	return callee(h)
}
fn concrete(h: Holder<fn() -> Int32 effects { Who }>) -> Int32 effects { Who, stateful } {
	return callee(h)
}
`
		prog := checkTestSrc(t, src)
		assertNoErrors(t, prog)
	})
}

// -----------------------------------------------------------------------------
// 6. Metadata, Finalization, Scrubbing, Witnesses, Diverges, Impls
// -----------------------------------------------------------------------------

func TestPhase4_MetadataAndFinalization(t *testing.T) {
	t.Run("TypeInstantiations_BoundWitnesses_FnRefs_and_NoSurvivingInferVars", func(t *testing.T) {
		src := `module app

interface Show {
	fn show(self) -> String
}

interface Tag {
	fn tag(self) -> Int32
}

struct Item {
	pub id: Int32
}

impl Show for Item {
	fn show(self) -> String { return "item" }
}

impl Tag for Item {
	fn tag(self) -> Int32 { return self.id }
}

fn count<T>(n: Int32) -> Int32 {
	return n
}

fn wrap<T>(x: T) -> Option<T> {
	return Some(x)
}

fn makeItem() -> Item {
	return Item { id: 7 }
}

fn fromId(n: Int32) -> Item {
	return Item { id: n }
}

fn showAndTag<T: Eq + Show + Ord + Tag>(x: T) -> Int32 {
	let _ = x.show()
	return x.tag()
}

fn forward<U: Ord + Tag + Show>(u: U) -> Int32 {
	return showAndTag(u)
}

fn poly<effects E>(f: fn() -> Int32 effects { E }) -> Int32 effects { E } {
	return f()
}

fn caller<E>(x: E) -> E {
	let g = poly
	let _ = g
	return x
}

fn demo(b: Bool) -> Int32 {
	let xs = []
	let n = None
	let w = wrap
	let s = showAndTag
	let _ = xs
	let _ = n
	let _ = w
	let it = Item { id: 1 }
	let _ = s(it)
	let _ = count(3)
	let _ = forward(it)
	let v = if b {
		return 1
	} else {
		5
	}
	return v
}
`
		prog := checkTestSrc(t, src)
		assertNoErrors(t, prog)

		mod := prog.ModuleByPath["app"]

		// Verify zero surviving InferVars, neverType, $row#, or undeclared AtomRowVars
		// across all ExprTypes, LetTypes, CallTargets, FnRefTypeInsts, FnRefRowInsts.
		for _, fnName := range mod.FnOrder {
			sig := mod.Fns[fnName]
			if sig == nil || sig.Decl == nil || sig.Decl.Body == nil {
				continue
			}
			allowed := make(map[string]bool)
			for _, tp := range sig.TypeParams {
				if tp != nil && tp.IsEffectRow {
					allowed[tp.Name] = true
				}
			}
			walkBlockAST(sig.Decl.Body, func(st cst.Stmt) {
				if ls, ok := st.(*cst.LetStmt); ok {
					assertTypeClean(t, "LetTypes("+fnName+")", prog.LetTypes[ls], allowed)
				}
			}, func(e cst.Expr) {
				assertTypeClean(t, "ExprTypes("+fnName+")", prog.ExprTypes[e], allowed)
				assertRowClean(t, "ExprEffects("+fnName+")", prog.ExprEffects[e], allowed)
				if call, ok := e.(*cst.CallExpr); ok {
					if res := prog.CallTargets[call]; res != nil {
						assertTypeClean(t, "CallTargets.TargetType("+fnName+")", res.TargetType, allowed)
						for _, ti := range res.TypeInstantiations {
							assertTypeClean(t, "CallTargets.TypeInst("+fnName+")", ti, allowed)
						}
						for _, ri := range res.RowInstantiations {
							assertRowClean(t, "CallTargets.RowInst("+fnName+")", ri.Row, allowed)
						}
					}
				}
				for _, ti := range prog.FnRefTypeInsts[e] {
					assertTypeClean(t, "FnRefTypeInsts("+fnName+")", ti, allowed)
				}
				for _, ri := range prog.FnRefRowInsts[e] {
					assertRowClean(t, "FnRefRowInsts("+fnName+")", ri.Row, allowed)
				}
			})
		}

		// Verify count(3) TypeInstantiations == [Unit].
		var foundCount, foundForwardCall, foundShowCall, foundTagCall, foundWrapRef, foundShowRef, foundDivergingIf bool
		walkBlockAST(mod.Fns["demo"].Decl.Body, nil, func(e cst.Expr) {
			if call, ok := e.(*cst.CallExpr); ok {
				res := prog.CallTargets[call]
				if res == nil {
					return
				}
				if res.Kind == CallFn && res.Name == "count" {
					foundCount = true
					if len(res.TypeInstantiations) != 1 || !res.TypeInstantiations[0].Equal(TypeUnit) {
						t.Fatalf("expected count(3) TypeInstantiations == [Unit], got %v", res.TypeInstantiations)
					}
				}
				if res.Kind == CallFn && res.Name == "forward" {
					foundForwardCall = true
					if len(res.BoundWitnesses) != 2 {
						t.Fatalf("expected 2 BoundWitnesses on forward(it), got %d", len(res.BoundWitnesses))
					}
					if res.BoundWitnesses[0].Bound.Name != "Tag" || res.BoundWitnesses[0].Impl == nil || res.BoundWitnesses[0].BoundIndex != 0 {
						t.Fatalf("unexpected witness[0] on forward(it): %+v", res.BoundWitnesses[0])
					}
					if res.BoundWitnesses[1].Bound.Name != "Show" || res.BoundWitnesses[1].Impl == nil || res.BoundWitnesses[1].BoundIndex != 1 {
						t.Fatalf("unexpected witness[1] on forward(it): %+v", res.BoundWitnesses[1])
					}
				}
			}
			if id, ok := e.(*cst.IdentExpr); ok {
				if id.Name == "wrap" && prog.FnRefSigs[id] != nil {
					foundWrapRef = true
					insts := prog.FnRefTypeInsts[id]
					if len(insts) != 1 || !insts[0].Equal(TypeUnit) {
						t.Fatalf("expected wrap FnRefTypeInsts == [Unit], got %v", insts)
					}
				}
				if id.Name == "showAndTag" && prog.FnRefSigs[id] != nil {
					foundShowRef = true
					ws := prog.FnRefWitnesses[id]
					if len(ws) != 2 || ws[0].Impl == nil || ws[1].Impl == nil {
						t.Fatalf("expected 2 concrete FnRefWitnesses on showAndTag ref, got %+v", ws)
					}
				}
			}
			if ife, ok := e.(*cst.IfExpr); ok {
				foundDivergingIf = true
				if !prog.ExprDiverges[ife.Then] {
					t.Fatalf("expected Then block of `if b { return 1 } else { 5 }` to have ExprDiverges == true")
				}
				if !prog.ExprTypes[ife.Then].Equal(TypeUnit) {
					t.Fatalf("expected Then block ExprTypes == Unit, got %s", prog.ExprTypes[ife.Then].String())
				}
				if prog.ExprDiverges[ife] {
					t.Fatalf("expected IfExpr itself NOT to diverge")
				}
				if !prog.ExprTypes[ife].Equal(TypeInt32) {
					t.Fatalf("expected IfExpr ExprTypes == Int32, got %s", prog.ExprTypes[ife].String())
				}
			}
		})

		// Verify BoundParamName / BoundIndex on TypeParamType CallInterfaceMethod inside showAndTag.
		walkBlockAST(mod.Fns["showAndTag"].Decl.Body, nil, func(e cst.Expr) {
			call, ok := e.(*cst.CallExpr)
			if !ok {
				return
			}
			res := prog.CallTargets[call]
			if res == nil || res.Kind != CallInterfaceMethod {
				return
			}
			if res.Name == "show" {
				foundShowCall = true
				if res.Impl != nil || res.BoundParamName != "T" || res.BoundIndex != 0 {
					t.Fatalf("expected x.show() bound witness (T, 0, nil impl), got (%q, %d, %v)",
						res.BoundParamName, res.BoundIndex, res.Impl)
				}
			}
			if res.Name == "tag" {
				foundTagCall = true
				if res.Impl != nil || res.BoundParamName != "T" || res.BoundIndex != 1 {
					t.Fatalf("expected x.tag() bound witness (T, 1, nil impl), got (%q, %d, %v)",
						res.BoundParamName, res.BoundIndex, res.Impl)
				}
			}
		})

		// Verify forwarded BoundWitnesses inside forward<U: Ord + Tag + Show> calling showAndTag(u).
		var foundForwardedWitness bool
		walkBlockAST(mod.Fns["forward"].Decl.Body, nil, func(e cst.Expr) {
			call, ok := e.(*cst.CallExpr)
			if !ok {
				return
			}
			res := prog.CallTargets[call]
			if res == nil || res.Kind != CallFn || res.Name != "showAndTag" {
				return
			}
			foundForwardedWitness = true
			if len(res.BoundWitnesses) != 2 {
				t.Fatalf("expected 2 forwarded BoundWitnesses on showAndTag(u), got %d", len(res.BoundWitnesses))
			}
			// showAndTag has T: Eq + Show(0) + Ord + Tag(1); forward has U: Ord + Tag(0) + Show(1).
			w0 := res.BoundWitnesses[0]
			w1 := res.BoundWitnesses[1]
			if w0.Impl != nil || w0.TypeParam != "T" || w0.BoundIndex != 0 || w0.FromParam != "U" || w0.FromIndex != 1 {
				t.Fatalf("unexpected forwarded witness[0]: %+v", w0)
			}
			if w1.Impl != nil || w1.TypeParam != "T" || w1.BoundIndex != 1 || w1.FromParam != "U" || w1.FromIndex != 0 {
				t.Fatalf("unexpected forwarded witness[1]: %+v", w1)
			}
		})

		// Verify caller<E>(x: E) scrubbed AtomRowVar("E") from `let g = poly`.
		var foundPolyRefInDataE bool
		walkBlockAST(mod.Fns["caller"].Decl.Body, nil, func(e cst.Expr) {
			if id, ok := e.(*cst.IdentExpr); ok && id.Name == "poly" {
				foundPolyRefInDataE = true
				rinsts := prog.FnRefRowInsts[id]
				if len(rinsts) != 1 || !rinsts[0].Row.IsEmpty() {
					t.Fatalf("expected poly FnRefRowInsts in caller<E> to scrub E to {}, got %+v", rinsts)
				}
			}
		})

		if !foundCount || !foundForwardCall || !foundShowCall || !foundTagCall ||
			!foundWrapRef || !foundShowRef || !foundDivergingIf || !foundForwardedWitness || !foundPolyRefInDataE {
			t.Fatalf("missing assertions: count=%v forward=%v show=%v tag=%v wrapRef=%v showRef=%v divIf=%v fwdW=%v polyRef=%v",
				foundCount, foundForwardCall, foundShowCall, foundTagCall,
				foundWrapRef, foundShowRef, foundDivergingIf, foundForwardedWitness, foundPolyRefInDataE)
		}
	})

	t.Run("DefaultedUnitChecksDeferredInterfaceBound", func(t *testing.T) {
		src := `module app
interface Show {
	fn show(self) -> String
}
fn needShow<T: Show>() -> Int32 {
	return 1
}
fn caller() -> Int32 {
	return needShow()
}
`
		prog := checkTestSrc(t, src)
		assertHasErrorCode(t, prog, "SHR-TYPE-BOUND")
	})

	t.Run("WithBindingImpls_ExprImpls_SelfReturnImpls", func(t *testing.T) {
		src := `module app

effect Db {
	fn ping() -> Int32
	fn beginTx() -> Result<Db, String>
}

struct PgPool {
	pub id: Int32
}

struct PgTx {
	pub id: Int32
}

struct FormAPool {
	pub id: Int32
}

impl Db for PgTx {
	fn ping(self) -> Int32 { return self.id }
	fn beginTx(self) -> Result<Db, String> { return Err("nested") }
}

impl Db for PgPool {
	fn ping(self) -> Int32 { return self.id }
	fn beginTx(self) -> Result<PgTx, String> {
		return Ok(PgTx { id: self.id + 1 })
	}
}

impl Db for FormAPool {
	fn ping(self) -> Int32 { return self.id }
	fn beginTx(self) -> Result<Db, String> {
		let tx = PgTx { id: self.id + 2 }
		return Ok(tx)
	}
}

fn useModeB(d: Db) -> Int32 effects { uses(d) } {
	return with { Db: d } {
		Db.ping()
	}
}

fn runner() -> Result<Int32, String> {
	let pool = PgPool { id: 10 }
	let _ = useModeB(pool)
	let v = with { Db: pool } {
		let tx = Db.beginTx()?
		let _ = useModeB(tx)
		with { Db: tx } {
			Db.ping()
		}
	}
	return Ok(v)
}
`
		prog := checkTestSrc(t, src)
		assertNoErrors(t, prog)

		mod := prog.ModuleByPath["app"]

		// 1. SelfReturnImpls: Form-B PgPool.beginTx populated; Form-A FormAPool.beginTx absent.
		var foundFormB, checkedFormA bool
		for _, imp := range mod.Impls {
			for _, m := range imp.Methods {
				if m.Name != "beginTx" {
					continue
				}
				if imp.ForType.Name == "PgPool" {
					foundFormB = true
					sub := prog.SelfReturnImpls[m]
					if sub == nil || sub.ForType.Name != "PgTx" {
						t.Fatalf("expected SelfReturnImpls[PgPool.beginTx] -> PgTx, got %v", sub)
					}
				}
				if imp.ForType.Name == "FormAPool" {
					checkedFormA = true
					if prog.SelfReturnImpls[m] != nil {
						t.Fatalf("expected Form-A FormAPool.beginTx NOT in SelfReturnImpls, got %v", prog.SelfReturnImpls[m])
					}
					// Form-A concrete payload `tx` inside `Ok(tx)` must be in ExprImpls!
					var foundFormAPayload bool
					walkBlockAST(m.Decl.Body, nil, func(e cst.Expr) {
						if id, ok := e.(*cst.IdentExpr); ok && id.Name == "tx" {
							if rec := prog.ExprImpls[id]; rec != nil && rec.ForType.Name == "PgTx" {
								foundFormAPayload = true
							}
						}
					})
					if !foundFormAPayload {
						t.Fatalf("expected Form-A Ok(tx) concrete payload expr in ExprImpls")
					}
				}
			}
		}
		if !foundFormB || !checkedFormA {
			t.Fatalf("expected both Form-B (%v) and Form-A (%v) impls checked", foundFormB, checkedFormA)
		}

		// 2. WithBindingImpls: concrete `with { Db: pool }` has impl; Mode B `with { Db: d }` and derived `with { Db: tx }` are nil.
		var foundConcreteWith, foundDerivedWith, foundModeBWith bool
		walkBlockAST(mod.Fns["useModeB"].Decl.Body, nil, func(e cst.Expr) {
			if w, ok := e.(*cst.WithExpr); ok {
				for _, b := range w.Bindings {
					foundModeBWith = true
					if prog.WithBindingImpls[b] != nil {
						t.Fatalf("expected Mode B pass-through with binding to have nil WithBindingImpls, got %v", prog.WithBindingImpls[b])
					}
				}
			}
		})
		var foundConcreteModeBArg, foundDerivedModeBArg bool
		walkBlockAST(mod.Fns["runner"].Decl.Body, nil, func(e cst.Expr) {
			if w, ok := e.(*cst.WithExpr); ok {
				for _, b := range w.Bindings {
					if id, ok := b.Handler.(*cst.IdentExpr); ok {
						if id.Name == "pool" {
							foundConcreteWith = true
							if rec := prog.WithBindingImpls[b]; rec == nil || rec.ForType.Name != "PgPool" {
								t.Fatalf("expected concrete with { Db: pool } -> PgPool impl, got %v", rec)
							}
						}
						if id.Name == "tx" {
							foundDerivedWith = true
							if prog.WithBindingImpls[b] != nil {
								t.Fatalf("expected derived with { Db: tx } to have nil WithBindingImpls, got %v", prog.WithBindingImpls[b])
							}
						}
					}
				}
			}
			if call, ok := e.(*cst.CallExpr); ok {
				if res := prog.CallTargets[call]; res != nil && res.Kind == CallFn && res.Name == "useModeB" && len(call.Args) == 1 {
					if id, ok := call.Args[0].Value.(*cst.IdentExpr); ok {
						if id.Name == "pool" {
							foundConcreteModeBArg = true
							if rec := prog.ExprImpls[id]; rec == nil || rec.ForType.Name != "PgPool" {
								t.Fatalf("expected Mode B concrete arg `pool` -> PgPool impl in ExprImpls, got %v", rec)
							}
						}
						if id.Name == "tx" {
							foundDerivedModeBArg = true
							if prog.ExprImpls[id] != nil {
								t.Fatalf("expected Mode B derived arg `tx` to have nil ExprImpls, got %v", prog.ExprImpls[id])
							}
						}
					}
				}
			}
		})
		if !foundConcreteWith || !foundDerivedWith || !foundModeBWith || !foundConcreteModeBArg || !foundDerivedModeBArg {
			t.Fatalf("missing impl assertions: concreteWith=%v derivedWith=%v modeBWith=%v concreteArg=%v derivedArg=%v",
				foundConcreteWith, foundDerivedWith, foundModeBWith, foundConcreteModeBArg, foundDerivedModeBArg)
		}
	})

	t.Run("AssocFnRefMetadata", func(t *testing.T) {
		src := `module app
struct Box<T> {
	pub val: T
}
fn Box.make<T>(v: T) -> Box<T> {
	return Box { val: v }
}
fn demo() -> Box<Int32> {
	let f = Box.make
	return f(42)
}
`
		prog := checkTestSrc(t, src)
		assertNoErrors(t, prog)

		mod := prog.ModuleByPath["app"]
		var foundAssocRef bool
		walkBlockAST(mod.Fns["demo"].Decl.Body, nil, func(e cst.Expr) {
			if fe, ok := e.(*cst.FieldExpr); ok && fe.Field == "make" {
				foundAssocRef = true
				if sig := prog.FnRefSigs[fe]; sig == nil || sig.Name != "make" {
					t.Fatalf("expected FnRefSigs[Box.make] -> make, got %v", sig)
				}
				insts := prog.FnRefTypeInsts[fe]
				if len(insts) != 1 || !insts[0].Equal(TypeInt32) {
					t.Fatalf("expected FnRefTypeInsts[Box.make] == [Int32], got %v", insts)
				}
			}
		})
		if !foundAssocRef {
			t.Fatalf("expected to find Box.make FieldExpr")
		}
	})
}
