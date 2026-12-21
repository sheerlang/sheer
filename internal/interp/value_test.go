package interp

import (
	"bytes"
	"context"
	"math"
	"strings"
	"testing"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/sir"
)

func TestCheckedArithmeticInt32(t *testing.T) {
	// Valid boundary operations
	if v, trap := CheckedAddInt32(math.MaxInt32, 0); trap != nil || v != math.MaxInt32 {
		t.Fatalf("MaxInt32 + 0 = (%d, %v), want (%d, nil)", v, trap, math.MaxInt32)
	}
	if v, trap := CheckedSubInt32(math.MinInt32, -1); trap != nil || v != math.MinInt32+1 {
		t.Fatalf("MinInt32 - -1 = (%d, %v)", v, trap)
	}
	if v, trap := CheckedNegInt32(math.MaxInt32); trap != nil || v != -math.MaxInt32 {
		t.Fatalf("-MaxInt32 = (%d, %v)", v, trap)
	}
	if v, trap := CheckedDivInt32(-7, 2); trap != nil || v != -3 {
		t.Fatalf("-7 / 2 = (%d, %v)", v, trap)
	}
	if v, trap := CheckedModInt32(-7, 2); trap != nil || v != -1 {
		t.Fatalf("-7 %% 2 = (%d, %v)", v, trap)
	}

	// Overflow traps
	overflowCases := []struct {
		name string
		fn   func() (int32, *TrapError)
	}{
		{"MaxInt32 + 1", func() (int32, *TrapError) { return CheckedAddInt32(math.MaxInt32, 1) }},
		{"MinInt32 + -1", func() (int32, *TrapError) { return CheckedAddInt32(math.MinInt32, -1) }},
		{"MinInt32 - 1", func() (int32, *TrapError) { return CheckedSubInt32(math.MinInt32, 1) }},
		{"0 - MinInt32", func() (int32, *TrapError) { return CheckedSubInt32(0, math.MinInt32) }},
		{"MaxInt32 * 2", func() (int32, *TrapError) { return CheckedMulInt32(math.MaxInt32, 2) }},
		{"MinInt32 * -1", func() (int32, *TrapError) { return CheckedMulInt32(math.MinInt32, -1) }},
		{"MinInt32 / -1", func() (int32, *TrapError) { return CheckedDivInt32(math.MinInt32, -1) }},
		{"MinInt32 % -1", func() (int32, *TrapError) { return CheckedModInt32(math.MinInt32, -1) }},
		{"-MinInt32", func() (int32, *TrapError) { return CheckedNegInt32(math.MinInt32) }},
	}
	for _, tc := range overflowCases {
		t.Run(tc.name, func(t *testing.T) {
			_, trap := tc.fn()
			if trap == nil || trap.Code != TrapOverflow {
				t.Fatalf("%s: got trap %v, want %s", tc.name, trap, TrapOverflow)
			}
		})
	}

	// Division/modulo by zero traps
	if _, trap := CheckedDivInt32(42, 0); trap == nil || trap.Code != TrapDivZero {
		t.Fatalf("42 / 0: got trap %v, want %s", trap, TrapDivZero)
	}
	if _, trap := CheckedModInt32(42, 0); trap == nil || trap.Code != TrapDivZero {
		t.Fatalf("42 %% 0: got trap %v, want %s", trap, TrapDivZero)
	}
}

func TestCheckedArithmeticInt64(t *testing.T) {
	// Valid boundary operations
	if v, trap := CheckedAddInt64(math.MinInt64, math.MaxInt64); trap != nil || v != -1 {
		t.Fatalf("MinInt64 + MaxInt64 = (%d, %v), want (-1, nil)", v, trap)
	}
	if v, trap := CheckedSubInt64(-1, math.MinInt64); trap != nil || v != math.MaxInt64 {
		t.Fatalf("-1 - MinInt64 = (%d, %v), want (%d, nil)", v, trap, int64(math.MaxInt64))
	}
	if v, trap := CheckedMulInt64(math.MinInt64, 0); trap != nil || v != 0 {
		t.Fatalf("MinInt64 * 0 = (%d, %v), want (0, nil)", v, trap)
	}
	if v, trap := CheckedMulInt64(0, math.MinInt64); trap != nil || v != 0 {
		t.Fatalf("0 * MinInt64 = (%d, %v), want (0, nil)", v, trap)
	}
	if v, trap := CheckedMulInt64(math.MinInt64, 1); trap != nil || v != math.MinInt64 {
		t.Fatalf("MinInt64 * 1 = (%d, %v)", v, trap)
	}
	if v, trap := CheckedNegInt64(math.MaxInt64); trap != nil || v != -math.MaxInt64 {
		t.Fatalf("-MaxInt64 = (%d, %v)", v, trap)
	}

	// Overflow traps
	overflowCases := []struct {
		name string
		fn   func() (int64, *TrapError)
	}{
		{"MaxInt64 + 1", func() (int64, *TrapError) { return CheckedAddInt64(math.MaxInt64, 1) }},
		{"1 + MaxInt64", func() (int64, *TrapError) { return CheckedAddInt64(1, math.MaxInt64) }},
		{"MinInt64 + -1", func() (int64, *TrapError) { return CheckedAddInt64(math.MinInt64, -1) }},
		{"MinInt64 - 1", func() (int64, *TrapError) { return CheckedSubInt64(math.MinInt64, 1) }},
		{"0 - MinInt64", func() (int64, *TrapError) { return CheckedSubInt64(0, math.MinInt64) }},
		{"-2 - MaxInt64", func() (int64, *TrapError) { return CheckedSubInt64(-2, math.MaxInt64) }},
		{"MinInt64 * -1", func() (int64, *TrapError) { return CheckedMulInt64(math.MinInt64, -1) }},
		{"-1 * MinInt64", func() (int64, *TrapError) { return CheckedMulInt64(-1, math.MinInt64) }},
		{"MaxInt64 * 2", func() (int64, *TrapError) { return CheckedMulInt64(math.MaxInt64, 2) }},
		{"MinInt64 / -1", func() (int64, *TrapError) { return CheckedDivInt64(math.MinInt64, -1) }},
		{"MinInt64 % -1", func() (int64, *TrapError) { return CheckedModInt64(math.MinInt64, -1) }},
		{"-MinInt64", func() (int64, *TrapError) { return CheckedNegInt64(math.MinInt64) }},
	}
	for _, tc := range overflowCases {
		t.Run(tc.name, func(t *testing.T) {
			_, trap := tc.fn()
			if trap == nil || trap.Code != TrapOverflow {
				t.Fatalf("%s: got trap %v, want %s", tc.name, trap, TrapOverflow)
			}
		})
	}

	// Division/modulo by zero traps
	if _, trap := CheckedDivInt64(99, 0); trap == nil || trap.Code != TrapDivZero {
		t.Fatalf("99 / 0: got trap %v, want %s", trap, TrapDivZero)
	}
	if _, trap := CheckedModInt64(99, 0); trap == nil || trap.Code != TrapDivZero {
		t.Fatalf("99 %% 0: got trap %v, want %s", trap, TrapDivZero)
	}
}

func TestFloat64IEEEEquality(t *testing.T) {
	nan := Float64Val(math.NaN())
	negZero := Float64Val(math.Copysign(0, -1))
	posZero := Float64Val(0.0)
	posInf := Float64Val(math.Inf(1))
	negInf := Float64Val(math.Inf(-1))

	if EqualValues(nan, nan) {
		t.Fatalf("expected NaN != NaN under IEEE-754")
	}
	if !EqualValues(negZero, posZero) {
		t.Fatalf("expected -0.0 == 0.0 under IEEE-754")
	}
	if !EqualValues(posInf, posInf) {
		t.Fatalf("expected +Inf == +Inf")
	}
	if EqualValues(posInf, negInf) {
		t.Fatalf("expected +Inf != -Inf")
	}

	// Transitively inside List/Struct
	listNaN1 := &ListVal{Elems: []Value{nan}}
	listNaN2 := &ListVal{Elems: []Value{nan}}
	if EqualValues(listNaN1, listNaN2) {
		t.Fatalf("expected List[NaN] != List[NaN]")
	}
}

func TestMVSCloneAndCoWIsolation(t *testing.T) {
	span := cst.Span{}

	// List CoW isolation (even with pre-allocated capacity!)
	baseVal, trap := EvalPreludeAssocFn("List", "withCapacity", []Value{Int32Val(8)}, span)
	if trap != nil {
		t.Fatalf("List.withCapacity failed: %v", trap)
	}
	baseVal, _, trap = EvalPreludeMethod(baseVal, "push", []Value{Int32Val(10)}, span)
	if trap != nil {
		t.Fatalf("push 10 failed: %v", trap)
	}
	baseVal, _, trap = EvalPreludeMethod(baseVal, "push", []Value{Int32Val(20)}, span)
	if trap != nil {
		t.Fatalf("push 20 failed: %v", trap)
	}
	snapshot := baseVal.Clone()

	// Mutate base via push & index-assign; snapshot must remain untouched.
	baseVal, _, trap = EvalPreludeMethod(baseVal, "push", []Value{Int32Val(30)}, span)
	if trap != nil {
		t.Fatalf("push 30 failed: %v", trap)
	}
	baseVal, trap = EvalIndexAssign(baseVal, Int32Val(0), Int32Val(999), span)
	if trap != nil {
		t.Fatalf("index assign failed: %v", trap)
	}

	snapList := snapshot.(*ListVal)
	baseList := baseVal.(*ListVal)
	if len(snapList.Elems) != 2 || !EqualValues(snapList.Elems[0], Int32Val(10)) {
		t.Fatalf("snapshot mutated! got %v", snapList)
	}
	if len(baseList.Elems) != 3 || !EqualValues(baseList.Elems[0], Int32Val(999)) {
		t.Fatalf("unexpected base list: %v", baseList)
	}

	// Map CoW isolation
	mVal, _ := EvalPreludeAssocFn("Map", "new", nil, span)
	mVal, _, _ = EvalPreludeMethod(mVal, "insert", []Value{StringVal("a"), Int32Val(1)}, span)
	mSnap := mVal.Clone()
	mVal, _, _ = EvalPreludeMethod(mVal, "insert", []Value{StringVal("b"), Int32Val(2)}, span)
	mVal, _, _ = EvalPreludeMethod(mVal, "insert", []Value{StringVal("a"), Int32Val(99)}, span)

	if len(mSnap.(*MapVal).Entries) != 1 {
		t.Fatalf("map snapshot length changed: %v", mSnap)
	}
	if v, ok := mSnap.(*MapVal).Get(StringVal("a")); !ok || !EqualValues(v, Int32Val(1)) {
		t.Fatalf("map snapshot value changed: got (%v, %v)", v, ok)
	}
	if v, ok := mVal.(*MapVal).Get(StringVal("a")); !ok || !EqualValues(v, Int32Val(99)) {
		t.Fatalf("updated map value wrong: got (%v, %v)", v, ok)
	}

	// Set CoW isolation
	sVal, _ := EvalPreludeAssocFn("Set", "new", nil, span)
	sVal, _, _ = EvalPreludeMethod(sVal, "insert", []Value{StringVal("urgent")}, span)
	sSnap := sVal.Clone()
	sVal, _, _ = EvalPreludeMethod(sVal, "insert", []Value{StringVal("vip")}, span)
	if len(sSnap.(*SetVal).Elems) != 1 || len(sVal.(*SetVal).Elems) != 2 {
		t.Fatalf("set CoW isolation failed: snap=%v cur=%v", sSnap, sVal)
	}

	// Struct deep CoW isolation
	wallet := &StructVal{
		Module: "app",
		Name:   "Wallet",
		Fields: []NamedField{
			{Name: "owner", Val: StringVal("alice")},
			{Name: "tags", Val: &ListVal{Elems: []Value{StringVal("primary")}}},
		},
	}
	walletSnap := wallet.Clone().(*StructVal)
	wallet.SetField("owner", StringVal("bob"))
	tagsField, _ := wallet.GetField("tags")
	tagsField.(*ListVal).Elems[0] = StringVal("mutated")

	snapOwner, _ := walletSnap.GetField("owner")
	snapTags, _ := walletSnap.GetField("tags")
	if !EqualValues(snapOwner, StringVal("alice")) || !EqualValues(snapTags.(*ListVal).Elems[0], StringVal("primary")) {
		t.Fatalf("struct snapshot mutated: %v", walletSnap)
	}

	// Bytes CoW isolation
	origBytes := &BytesVal{Data: []byte{1, 2, 3, 4}}
	bytesSnap := origBytes.Clone().(*BytesVal)
	updatedBytes, trap := EvalIndexAssign(origBytes, Int32Val(1), Int32Val(42), span)
	if trap != nil {
		t.Fatalf("bytes index assign failed: %v", trap)
	}
	if bytesSnap.Data[1] != 2 || origBytes.Data[1] != 2 || updatedBytes.(*BytesVal).Data[1] != 42 {
		t.Fatalf("bytes CoW isolation failed: orig=%v snap=%v updated=%v", origBytes.Data, bytesSnap.Data, updatedBytes.(*BytesVal).Data)
	}

	// Reference handles (ActorHandle, ClosureVal, TaskVal) return self on Clone
	actor := &ActorHandle{
		Module: "app",
		Name:   "Ledger",
		State:  []NamedField{{Name: "available", Val: Int32Val(10)}},
	}
	if actor.Clone() != actor {
		t.Fatalf("ActorHandle.Clone() must return self")
	}
	stateCopy := actor.CloneState()
	stateCopy[0].Val = Int32Val(999)
	if !EqualValues(actor.State[0].Val, Int32Val(10)) {
		t.Fatalf("ActorHandle.CloneState() did not isolate state")
	}
	closure := &ClosureVal{}
	if closure.Clone() != closure {
		t.Fatalf("ClosureVal.Clone() must return self")
	}
	task := &TaskVal{Done: make(chan struct{})}
	if task.Clone() != task {
		t.Fatalf("TaskVal.Clone() must return self")
	}
}

func TestInsertionOrderedMapAndSetSemantics(t *testing.T) {
	span := cst.Span{}

	// Mirrors examples/domain/02_collections_and_mvs.sheer
	var left Value = &MapVal{}
	left, _, _ = EvalPreludeMethod(left, "insert", []Value{StringVal("alpha"), Int32Val(1)}, span)
	left, _, _ = EvalPreludeMethod(left, "insert", []Value{StringVal("beta"), Int32Val(2)}, span)

	var right Value = &MapVal{}
	right, _, _ = EvalPreludeMethod(right, "insert", []Value{StringVal("beta"), Int32Val(2)}, span)
	right, _, _ = EvalPreludeMethod(right, "insert", []Value{StringVal("alpha"), Int32Val(1)}, span)

	if EqualValues(left, right) {
		t.Fatalf("expected insertion-order-sensitive Map equality to report left != right")
	}
	if !MapSameEntries(left.(*MapVal), right.(*MapVal)) {
		t.Fatalf("expected MapSameEntries(left, right) == true")
	}
	_, sameRet, trap := EvalPreludeMethod(left, "sameEntries", []Value{right}, span)
	if trap != nil || !EqualValues(sameRet, TrueValue) {
		t.Fatalf("left.sameEntries(right) = (%v, %v), want (true, nil)", sameRet, trap)
	}

	// Updating existing key preserves its original insertion position
	left, _, _ = EvalPreludeMethod(left, "insert", []Value{StringVal("alpha"), Int32Val(10)}, span)
	entries := left.(*MapVal).Entries
	if len(entries) != 2 || !EqualValues(entries[0].Key, StringVal("alpha")) || !EqualValues(entries[0].Val, Int32Val(10)) {
		t.Fatalf("updating existing key did not preserve order: %v", left)
	}

	// Removing key preserves relative order of remaining entries
	left, _, _ = EvalPreludeMethod(left, "insert", []Value{StringVal("gamma"), Int32Val(3)}, span)
	left, removedOpt, trap := EvalPreludeMethod(left, "remove", []Value{StringVal("beta")}, span)
	if trap != nil || !EqualValues(removedOpt, NewSome(Int32Val(2))) {
		t.Fatalf("remove beta = (%v, %v), want Some(2)", removedOpt, trap)
	}
	entries = left.(*MapVal).Entries
	if len(entries) != 2 || !EqualValues(entries[0].Key, StringVal("alpha")) || !EqualValues(entries[1].Key, StringVal("gamma")) {
		t.Fatalf("map order after remove wrong: %v", left)
	}

	// Set insertion-order-sensitive EqualValues vs SetSameElements
	var tagsA Value = &SetVal{}
	tagsA, _, _ = EvalPreludeMethod(tagsA, "insert", []Value{StringVal("urgent")}, span)
	tagsA, _, _ = EvalPreludeMethod(tagsA, "insert", []Value{StringVal("vip")}, span)
	// Duplicate insert is a no-op
	tagsA, _, _ = EvalPreludeMethod(tagsA, "insert", []Value{StringVal("urgent")}, span)
	if len(tagsA.(*SetVal).Elems) != 2 {
		t.Fatalf("duplicate set insert changed length: %v", tagsA)
	}

	var tagsB Value = &SetVal{}
	tagsB, _, _ = EvalPreludeMethod(tagsB, "insert", []Value{StringVal("vip")}, span)
	tagsB, _, _ = EvalPreludeMethod(tagsB, "insert", []Value{StringVal("urgent")}, span)

	if EqualValues(tagsA, tagsB) {
		t.Fatalf("expected insertion-order-sensitive Set equality to report tagsA != tagsB")
	}
	if !SetSameElements(tagsA.(*SetVal), tagsB.(*SetVal)) {
		t.Fatalf("expected SetSameElements(tagsA, tagsB) == true")
	}
	_, setSameRet, trap := EvalPreludeMethod(tagsA, "sameElements", []Value{tagsB}, span)
	if trap != nil || !EqualValues(setSameRet, TrueValue) {
		t.Fatalf("tagsA.sameElements(tagsB) = (%v, %v), want (true, nil)", setSameRet, trap)
	}

	// Set remove preserves relative order
	tagsA, _, _ = EvalPreludeMethod(tagsA, "insert", []Value{StringVal("gold")}, span)
	tagsA, removedBool, trap := EvalPreludeMethod(tagsA, "remove", []Value{StringVal("vip")}, span)
	if trap != nil || !EqualValues(removedBool, TrueValue) {
		t.Fatalf("set remove vip = (%v, %v), want (true, nil)", removedBool, trap)
	}
	if len(tagsA.(*SetVal).Elems) != 2 || !EqualValues(tagsA.(*SetVal).Elems[0], StringVal("urgent")) || !EqualValues(tagsA.(*SetVal).Elems[1], StringVal("gold")) {
		t.Fatalf("set order after remove wrong: %v", tagsA)
	}
}

func TestBoundsTrapsAndPreludeMethods(t *testing.T) {
	span := cst.Span{}

	// Negative capacity trap
	if _, trap := EvalPreludeAssocFn("List", "withCapacity", []Value{Int32Val(-1)}, span); trap == nil || trap.Code != TrapBounds {
		t.Fatalf("List.withCapacity(-1): got trap %v, want %s", trap, TrapBounds)
	}

	// HttpServer.default()
	srv, trap := EvalPreludeAssocFn("HttpServer", "default", nil, span)
	if trap != nil {
		t.Fatalf("HttpServer.default() failed: %v", trap)
	}
	sv, ok := srv.(*StructVal)
	if !ok || sv.Module != "std.net.http" || sv.Name != "HttpServer" {
		t.Fatalf("unexpected HttpServer.default() value: %#v", srv)
	}

	// List index, get, slice, compact bounds
	list := &ListVal{Elems: []Value{Int32Val(10), Int32Val(20), Int32Val(30)}}
	if v, trap := EvalIndex(list, Int32Val(1), span); trap != nil || !EqualValues(v, Int32Val(20)) {
		t.Fatalf("list[1] = (%v, %v), want (20, nil)", v, trap)
	}
	if _, trap := EvalIndex(list, Int32Val(-1), span); trap == nil || trap.Code != TrapBounds {
		t.Fatalf("list[-1]: got %v, want %s", trap, TrapBounds)
	}
	if _, trap := EvalIndex(list, Int32Val(3), span); trap == nil || trap.Code != TrapBounds {
		t.Fatalf("list[3]: got %v, want %s", trap, TrapBounds)
	}
	if _, trap := EvalIndexAssign(list, Int32Val(3), Int32Val(0), span); trap == nil || trap.Code != TrapBounds {
		t.Fatalf("list[3] = 0: got %v, want %s", trap, TrapBounds)
	}

	// List.get returns Option without trapping
	if _, ret, trap := EvalPreludeMethod(list, "get", []Value{Int32Val(2)}, span); trap != nil || !EqualValues(ret, NewSome(Int32Val(30))) {
		t.Fatalf("list.get(2) = (%v, %v), want Some(30)", ret, trap)
	}
	if _, ret, trap := EvalPreludeMethod(list, "get", []Value{Int32Val(99)}, span); trap != nil || !EqualValues(ret, NewNone()) {
		t.Fatalf("list.get(99) = (%v, %v), want None", ret, trap)
	}

	// List.slice valid and out-of-bounds
	_, sliced, trap := EvalPreludeMethod(list, "slice", []Value{&RangeVal{Start: 1, End: 3}}, span)
	if trap != nil || !EqualValues(sliced, &ListVal{Elems: []Value{Int32Val(20), Int32Val(30)}}) {
		t.Fatalf("list.slice(1..<3) = (%v, %v)", sliced, trap)
	}
	for _, bad := range []*RangeVal{{Start: -1, End: 2}, {Start: 2, End: 1}, {Start: 0, End: 4}} {
		if _, _, trap := EvalPreludeMethod(list, "slice", []Value{bad}, span); trap == nil || trap.Code != TrapBounds {
			t.Fatalf("list.slice(%v): got %v, want %s", bad, trap, TrapBounds)
		}
	}

	// Bytes index, slice, compact bounds
	bs := &BytesVal{Data: []byte{65, 66, 67}}
	if v, trap := EvalIndex(bs, Int32Val(0), span); trap != nil || !EqualValues(v, Int32Val(65)) {
		t.Fatalf("bytes[0] = (%v, %v), want (65, nil)", v, trap)
	}
	if _, trap := EvalIndex(bs, Int32Val(3), span); trap == nil || trap.Code != TrapBounds {
		t.Fatalf("bytes[3]: got %v, want %s", trap, TrapBounds)
	}
	if _, trap := EvalIndexAssign(bs, Int32Val(0), Int32Val(256), span); trap == nil || trap.Code != TrapBounds {
		t.Fatalf("bytes[0] = 256: got %v, want %s", trap, TrapBounds)
	}
	_, bsSlice, trap := EvalPreludeMethod(bs, "slice", []Value{&RangeVal{Start: 1, End: 3}}, span)
	if trap != nil || !EqualValues(bsSlice, &BytesVal{Data: []byte{66, 67}}) {
		t.Fatalf("bytes.slice(1..<3) = (%v, %v)", bsSlice, trap)
	}
	if _, _, trap := EvalPreludeMethod(bs, "slice", []Value{&RangeVal{Start: 0, End: 4}}, span); trap == nil || trap.Code != TrapBounds {
		t.Fatalf("bytes.slice(0..<4): got %v, want %s", trap, TrapBounds)
	}

	// String methods and raw String() interpolation behavior
	s := StringVal("  hello sheer  ")
	if s.String() != "  hello sheer  " {
		t.Fatalf("StringVal.String() must return raw unquoted content, got %q", s.String())
	}
	_, trimmed, _ := EvalPreludeMethod(s, "trim", nil, span)
	if !EqualValues(trimmed, StringVal("hello sheer")) {
		t.Fatalf("trim = %v", trimmed)
	}
	_, starts, _ := EvalPreludeMethod(trimmed, "startsWith", []Value{StringVal("hello")}, span)
	_, contains, _ := EvalPreludeMethod(trimmed, "contains", []Value{StringVal("sheer")}, span)
	_, slen, _ := EvalPreludeMethod(trimmed, "len", nil, span)
	_, empty, _ := EvalPreludeMethod(StringVal(""), "isEmpty", nil, span)
	if !EqualValues(starts, TrueValue) || !EqualValues(contains, TrueValue) || !EqualValues(slen, Int32Val(11)) || !EqualValues(empty, TrueValue) {
		t.Fatalf("unexpected String method results: starts=%v contains=%v len=%v empty=%v", starts, contains, slen, empty)
	}
}

func TestHostRuntimeRootAllowlistAndDeterministicOps(t *testing.T) {
	var stdout, stderr bytes.Buffer
	stdin := strings.NewReader("first line\r\nsecond line\n")
	tick := int64(1700000000100)

	host := NewHostRuntime(HostConfig{
		Env:     map[string]string{"SHEER_USER": "alice"},
		Stdout:  &stdout,
		Stderr:  &stderr,
		Stdin:   stdin,
		AllowOS: false,
		NowMillis: func() int64 {
			tick += 10
			return tick
		},
		RandomSeed:      42,
		UseSeededRandom: true,
		MemFS: []NamedFile{
			{Path: "config/app.txt", Data: []byte("hello-fs")},
		},
		HTTPTestRequests: []HTTPRequest{
			{
				Method:  "POST",
				Path:    "/orders",
				Body:    "alice",
				Headers: []HTTPHeader{{Key: "X-Req", Value: "1"}},
			},
		},
	})

	// 1. Root effect allowlist
	allowed := [][2]string{
		{"std.os.env", "Env"},
		{"std.os.io", "Stdio"},
		{"std.os.fs", "Fs"},
		{"std.os.net", "Net"},
		{"std.time.clock", "Clock"},
		{"std.random", "Random"},
	}
	for _, pair := range allowed {
		h, ok := host.RootHandler(pair[0], pair[1])
		if !ok || h == nil || h.HostOp == nil {
			t.Fatalf("expected RootHandler(%q, %q) to be allowed", pair[0], pair[1])
		}
	}

	rejected := [][2]string{
		{"std.net.http", "Http"},
		{"app.order_service", "Db"},
		{"std.os.env", "Other"},
		{"", "Env"},
	}
	for _, pair := range rejected {
		if h, ok := host.RootHandler(pair[0], pair[1]); ok || h != nil {
			t.Fatalf("expected RootHandler(%q, %q) to be rejected, got %#v", pair[0], pair[1], h)
		}
	}

	ctx := context.Background()

	// 2. Env
	envH, _ := host.RootHandler("std.os.env", "Env")
	if v, trap := envH.HostOp(ctx, "get", []Value{StringVal("SHEER_USER")}); trap != nil || !EqualValues(v, NewOk(StringVal("alice"))) {
		t.Fatalf("Env.get(SHEER_USER) = (%v, %v)", v, trap)
	}
	if v, trap := envH.HostOp(ctx, "get", []Value{StringVal("MISSING")}); trap != nil || v.(*EnumVal).Variant != "Err" {
		t.Fatalf("Env.get(MISSING) = (%v, %v), want Err", v, trap)
	}

	// 3. Stdio
	ioH, _ := host.RootHandler("std.os.io", "Stdio")
	if _, trap := ioH.HostOp(ctx, "print", []Value{StringVal("Hi, ")}); trap != nil {
		t.Fatalf("Stdio.print trap: %v", trap)
	}
	if _, trap := ioH.HostOp(ctx, "println", []Value{StringVal("alice!")}); trap != nil {
		t.Fatalf("Stdio.println trap: %v", trap)
	}
	if _, trap := ioH.HostOp(ctx, "eprintln", []Value{StringVal("warn")}); trap != nil {
		t.Fatalf("Stdio.eprintln trap: %v", trap)
	}
	if stdout.String() != "Hi, alice!\n" || stderr.String() != "warn\n" {
		t.Fatalf("unexpected stdio output: stdout=%q stderr=%q", stdout.String(), stderr.String())
	}
	if line1, trap := ioH.HostOp(ctx, "readLine", nil); trap != nil || !EqualValues(line1, NewOk(StringVal("first line"))) {
		t.Fatalf("readLine 1 = (%v, %v)", line1, trap)
	}
	if line2, trap := ioH.HostOp(ctx, "readLine", nil); trap != nil || !EqualValues(line2, NewOk(StringVal("second line"))) {
		t.Fatalf("readLine 2 = (%v, %v)", line2, trap)
	}
	if eofRes, trap := ioH.HostOp(ctx, "readLine", nil); trap != nil || eofRes.(*EnumVal).Variant != "Err" {
		t.Fatalf("readLine EOF = (%v, %v), want Err", eofRes, trap)
	}

	// 4. Clock
	clockH, _ := host.RootHandler("std.time.clock", "Clock")
	if t1, trap := clockH.HostOp(ctx, "nowMillis", nil); trap != nil || !EqualValues(t1, Int64Val(1700000000110)) {
		t.Fatalf("Clock.nowMillis 1 = (%v, %v)", t1, trap)
	}
	if t2, trap := clockH.HostOp(ctx, "nowMillis", nil); trap != nil || !EqualValues(t2, Int64Val(1700000000120)) {
		t.Fatalf("Clock.nowMillis 2 = (%v, %v)", t2, trap)
	}

	// 5. Random determinism (same seed -> identical sequence)
	randH1, _ := host.RootHandler("std.random", "Random")
	host2 := NewHostRuntime(HostConfig{AllowOS: false, RandomSeed: 42, UseSeededRandom: true})
	randH2, _ := host2.RootHandler("std.random", "Random")

	r1a, _ := randH1.HostOp(ctx, "nextInt32", nil)
	r2a, _ := randH2.HostOp(ctx, "nextInt32", nil)
	r1b, _ := randH1.HostOp(ctx, "nextInt64", nil)
	r2b, _ := randH2.HostOp(ctx, "nextInt64", nil)
	r1c, _ := randH1.HostOp(ctx, "nextBytes", []Value{Int32Val(16)})
	r2c, _ := randH2.HostOp(ctx, "nextBytes", []Value{Int32Val(16)})
	if !EqualValues(r1a, r2a) || !EqualValues(r1b, r2b) || !EqualValues(r1c, r2c) {
		t.Fatalf("seeded Random not deterministic: (%v,%v) (%v,%v) (%v,%v)", r1a, r2a, r1b, r2b, r1c, r2c)
	}
	if _, trap := randH1.HostOp(ctx, "nextBytes", []Value{Int32Val(-1)}); trap == nil || trap.Code != TrapBounds {
		t.Fatalf("Random.nextBytes(-1): got %v, want %s", trap, TrapBounds)
	}

	// 6. MemFS
	fsH, _ := host.RootHandler("std.os.fs", "Fs")
	if v, trap := fsH.HostOp(ctx, "exists", []Value{StringVal("config/app.txt")}); trap != nil || !EqualValues(v, NewOk(TrueValue)) {
		t.Fatalf("Fs.exists = (%v, %v)", v, trap)
	}
	if v, trap := fsH.HostOp(ctx, "readText", []Value{StringVal("config/app.txt")}); trap != nil || !EqualValues(v, NewOk(StringVal("hello-fs"))) {
		t.Fatalf("Fs.readText = (%v, %v)", v, trap)
	}
	if v, trap := fsH.HostOp(ctx, "writeText", []Value{StringVal("out/log.txt"), StringVal("saved")}); trap != nil || !EqualValues(v, NewOk(UnitValue)) {
		t.Fatalf("Fs.writeText = (%v, %v)", v, trap)
	}
	if v, trap := fsH.HostOp(ctx, "readBytes", []Value{StringVal("out/log.txt")}); trap != nil || !EqualValues(v, NewOk(&BytesVal{Data: []byte("saved")})) {
		t.Fatalf("Fs.readBytes = (%v, %v)", v, trap)
	}

	// 7. HTTPServerHandler deterministic test mode
	httpH := host.HTTPServerHandler(func(_ context.Context, _ Value, args []Value) (Value, *TrapError) {
		req, ok := ValueToHTTPRequest(args[0])
		if !ok {
			t.Fatalf("failed to decode HttpRequest")
		}
		return HTTPResponseToValue(HTTPResponse{
			Status:      201,
			ContentType: "application/json",
			Body:        `{"customer":"` + req.Body + `"}`,
		}), nil
	})
	res, trap := httpH.HostOp(ctx, "listen", []Value{StringVal(":8080"), &ClosureVal{}})
	if trap != nil || !EqualValues(res, NewOk(UnitValue)) {
		t.Fatalf("Http.listen test mode = (%v, %v)", res, trap)
	}
	collected := host.CollectedHTTPResponses()
	if len(collected) != 1 || collected[0].Status != 201 || collected[0].Body != `{"customer":"alice"}` {
		t.Fatalf("unexpected HTTPTestResponses: %#v", collected)
	}

	// 8. Cancellation check on suspending ops
	cancelCtx, cancel := context.WithCancel(context.Background())
	cancel()
	if _, trap := fsH.HostOp(cancelCtx, "readText", []Value{StringVal("config/app.txt")}); trap == nil || trap.Code != TrapCancelled {
		t.Fatalf("cancelled Fs.readText: got %v, want %s", trap, TrapCancelled)
	}

	// 9. EffectEnv persistent chain & lexical shadowing
	rootEnv := (&EffectEnv{}).Extend([]EffectBinding{
		{EffectMod: "std.time.clock", EffectName: "Clock", Handler: clockH},
	})
	shadowClock := &HandlerVal{EffectMod: "std.time.clock", EffectName: "Clock"}
	childEnv := rootEnv.Extend([]EffectBinding{
		{EffectMod: "std.time.clock", EffectName: "Clock", Handler: shadowClock},
	})
	if h, ok := childEnv.Lookup("std.time.clock", "Clock"); !ok || h != shadowClock {
		t.Fatalf("childEnv.Lookup did not return shadowed handler")
	}
	if h, ok := rootEnv.Lookup("std.time.clock", "Clock"); !ok || h != clockH {
		t.Fatalf("rootEnv was mutated by childEnv.Extend")
	}
}

func TestClosureValUniformString(t *testing.T) {
	anon := &ClosureVal{}
	named := &ClosureVal{FnRef: &sir.FnSig{Name: "plain"}}
	if got := anon.String(); got != "<fn>" {
		t.Fatalf("anonymous ClosureVal.String() = %q, want %q", got, "<fn>")
	}
	if got := named.String(); got != "<fn>" {
		t.Fatalf("named ClosureVal.String() = %q, want %q", got, "<fn>")
	}
}
