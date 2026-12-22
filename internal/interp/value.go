package interp

import (
	"bytes"
	"cmp"
	"context"
	"fmt"
	"math"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/sir"
)

// -----------------------------------------------------------------------------
// Trap Codes & TrapError
// -----------------------------------------------------------------------------

const (
	TrapOverflow        = "SHR-TRAP-OVERFLOW"
	TrapDivZero         = "SHR-TRAP-DIVZERO"
	TrapBounds          = "SHR-TRAP-BOUNDS"
	TrapContract        = "SHR-TRAP-CONTRACT"
	TrapUnhandledEffect = "SHR-TRAP-UNHANDLED-EFFECT"
	TrapCancelled       = "SHR-TRAP-CANCELLED"
	TrapStepLimit       = "SHR-TRAP-STEP-LIMIT"
	TrapStackOverflow   = "SHR-TRAP-STACK-OVERFLOW"
	TrapRuntime         = "SHR-TRAP-RUNTIME"
)

// TrapError represents a deterministic runtime safety trap in Sheer execution.
type TrapError struct {
	Code    string
	File    string
	Span    cst.Span
	Message string
}

// Error implements the Go error interface in canonical Sheer diagnostic form.
func (e *TrapError) Error() string {
	if e == nil {
		return "<nil trap>"
	}
	if e.File != "" && e.Span.Start.Line > 0 {
		return fmt.Sprintf("%s:%d:%d: [%s] trap: %s",
			e.File, e.Span.Start.Line, e.Span.Start.Column, e.Code, e.Message)
	}
	if e.Span.Start.Line > 0 {
		return fmt.Sprintf("%d:%d: [%s] trap: %s",
			e.Span.Start.Line, e.Span.Start.Column, e.Code, e.Message)
	}
	return fmt.Sprintf("[%s] trap: %s", e.Code, e.Message)
}

// NewTrap constructs a TrapError with the given code, span, and message.
func NewTrap(code string, span cst.Span, msg string) *TrapError {
	return &TrapError{
		Code:    code,
		Span:    span,
		Message: msg,
	}
}

// WithLocation returns a TrapError with File/Span populated if missing.
func (e *TrapError) WithLocation(file string, span cst.Span) *TrapError {
	if e == nil {
		return nil
	}
	cp := *e
	if cp.File == "" {
		cp.File = file
	}
	if cp.Span.Start.Line == 0 && span.Start.Line > 0 {
		cp.Span = span
	}
	return &cp
}

// -----------------------------------------------------------------------------
// Value Interface & MVS Value Types
// -----------------------------------------------------------------------------

// Value is implemented by every runtime value in the Sheer reference interpreter.
type Value interface {
	valueMarker()
	Clone() Value   // Deep/CoW value copy for MVS (ActorHandle, ClosureVal, TaskVal return self)
	String() string // Human-readable / string-interpolation formatting (`"${val}"`)
}

func cloneVal(v Value) Value {
	if v == nil {
		return nil
	}
	return v.Clone()
}

// UnitVal represents the Sheer `Unit` (`()`) singleton value.
type UnitVal struct{}

// UnitValue is the singleton Unit runtime value.
var UnitValue = UnitVal{}

func (UnitVal) valueMarker()   {}
func (UnitVal) Clone() Value   { return UnitValue }
func (UnitVal) String() string { return "()" }

// BoolVal represents a Sheer `Bool` value.
type BoolVal bool

// Canonical Bool singleton values.
const (
	TrueValue  = BoolVal(true)
	FalseValue = BoolVal(false)
)

func (BoolVal) valueMarker() {}
func (v BoolVal) Clone() Value {
	return v
}
func (v BoolVal) String() string {
	if v {
		return "true"
	}
	return "false"
}

// Int32Val represents a checked 32-bit signed integer.
type Int32Val int32

func (Int32Val) valueMarker()   {}
func (v Int32Val) Clone() Value { return v }
func (v Int32Val) String() string {
	return strconv.FormatInt(int64(v), 10)
}

// Int64Val represents a checked 64-bit signed integer.
type Int64Val int64

func (Int64Val) valueMarker()   {}
func (v Int64Val) Clone() Value { return v }
func (v Int64Val) String() string {
	return strconv.FormatInt(int64(v), 10)
}

// Float64Val represents an IEEE-754 64-bit floating-point number.
type Float64Val float64

func (Float64Val) valueMarker()   {}
func (v Float64Val) Clone() Value { return v }
func (v Float64Val) String() string {
	return strconv.FormatFloat(float64(v), 'g', -1, 64)
}

// StringVal represents an immutable UTF-8 string.
type StringVal string

func (StringVal) valueMarker()   {}
func (v StringVal) Clone() Value { return v }
func (v StringVal) String() string {
	return string(v)
}

// interpBytesBuf is a pointer-shared backing buffer for BytesVal using a
// monotonic atomic CAS watermark for lock-free unique-append CoW.
// len(data) == cap(data) is always fixed; data is never resliced via append.
type interpBytesBuf struct {
	claimed atomic.Int64
	data    []byte
}

// BytesVal represents a Managed Value Semantics byte buffer.
// When buf != nil, Data is always the three-index slice view buf.data[off:off+ln:off+ln].
type BytesVal struct {
	Data []byte
	buf  *interpBytesBuf
	off  int
	ln   int
}

func newBytesBuf(capacity int) *interpBytesBuf {
	if capacity <= 0 {
		return nil
	}
	return &interpBytesBuf{
		data: make([]byte, capacity),
	}
}

func makeBytesFromBuf(buf *interpBytesBuf, off, ln int) *BytesVal {
	var view []byte
	if buf != nil && ln > 0 {
		view = buf.data[off : off+ln : off+ln]
	}
	return &BytesVal{
		Data: view,
		buf:  buf,
		off:  off,
		ln:   ln,
	}
}

// NewBytesVal allocates a freshly owned BytesVal backed by a fixed-capacity
// interpBytesBuf copied from src.
func NewBytesVal(src []byte) *BytesVal {
	if len(src) == 0 {
		return &BytesVal{}
	}
	buf := newBytesBuf(len(src))
	copy(buf.data, src)
	buf.claimed.Store(int64(len(src)))
	return makeBytesFromBuf(buf, 0, len(src))
}

func (v *BytesVal) view() []byte {
	if v == nil {
		return nil
	}
	if v.buf != nil {
		return v.buf.data[v.off : v.off+v.ln : v.off+v.ln]
	}
	return v.Data
}

func (*BytesVal) valueMarker() {}
func (v *BytesVal) Clone() Value {
	if v == nil {
		return &BytesVal{}
	}
	if v.buf != nil {
		return makeBytesFromBuf(v.buf, v.off, v.ln)
	}
	if len(v.Data) == 0 {
		return &BytesVal{}
	}
	return NewBytesVal(v.Data)
}
func (v *BytesVal) String() string {
	if v == nil {
		return "Bytes[]"
	}
	data := v.view()
	var b strings.Builder
	b.WriteString("Bytes[")
	for i, bt := range data {
		if i > 0 {
			b.WriteString(", ")
		}
		b.WriteString(strconv.FormatUint(uint64(bt), 10))
	}
	b.WriteByte(']')
	return b.String()
}

// RangeVal represents a half-open integer range `Start..<End`.
type RangeVal struct {
	Start   int64
	End     int64
	IsInt64 bool
}

func (*RangeVal) valueMarker() {}
func (v *RangeVal) Clone() Value {
	if v == nil {
		return &RangeVal{}
	}
	return &RangeVal{Start: v.Start, End: v.End, IsInt64: v.IsInt64}
}
func (v *RangeVal) String() string {
	if v == nil {
		return "0..<0"
	}
	return fmt.Sprintf("%d..<%d", v.Start, v.End)
}

func cloneTypeArgs(args []sir.Type) []sir.Type {
	if len(args) == 0 {
		return nil
	}
	cp := make([]sir.Type, len(args))
	copy(cp, args)
	return cp
}

// interpListBuf is a pointer-shared backing buffer for ListVal using a
// monotonic atomic CAS watermark for lock-free unique-append CoW.
// len(data) == cap(data) is always fixed; data is never resliced via append.
type interpListBuf struct {
	claimed atomic.Int64
	data    []Value
}

// ListVal represents an MVS ordered list value (`List<T>`).
// When buf != nil, Elems is always the three-index slice view buf.data[off:off+ln:off+ln].
type ListVal struct {
	Elems    []Value
	TypeArgs []sir.Type
	buf      *interpListBuf
	off      int
	ln       int
}

func newListBuf(capacity int) *interpListBuf {
	if capacity <= 0 {
		return nil
	}
	return &interpListBuf{
		data: make([]Value, capacity),
	}
}

func makeListFromBuf(buf *interpListBuf, off, ln int, typeArgs []sir.Type) *ListVal {
	var view []Value
	if buf != nil && ln > 0 {
		view = buf.data[off : off+ln : off+ln]
	}
	return &ListVal{
		Elems:    view,
		TypeArgs: cloneTypeArgs(typeArgs),
		buf:      buf,
		off:      off,
		ln:       ln,
	}
}

// NewListVal allocates a freshly owned ListVal backed by a fixed-capacity
// interpListBuf containing cloned copies of elems.
func NewListVal(elems []Value, typeArgs []sir.Type) *ListVal {
	if len(elems) == 0 {
		return &ListVal{TypeArgs: cloneTypeArgs(typeArgs)}
	}
	buf := newListBuf(len(elems))
	for i, elem := range elems {
		buf.data[i] = cloneVal(elem)
	}
	buf.claimed.Store(int64(len(elems)))
	return makeListFromBuf(buf, 0, len(elems), typeArgs)
}

func (v *ListVal) view() []Value {
	if v == nil {
		return nil
	}
	if v.buf != nil {
		return v.buf.data[v.off : v.off+v.ln : v.off+v.ln]
	}
	return v.Elems
}

func (*ListVal) valueMarker() {}
func (v *ListVal) Clone() Value {
	if v == nil {
		return &ListVal{}
	}
	if v.buf != nil {
		return makeListFromBuf(v.buf, v.off, v.ln, v.TypeArgs)
	}
	if len(v.Elems) == 0 {
		return &ListVal{TypeArgs: cloneTypeArgs(v.TypeArgs)}
	}
	return NewListVal(v.Elems, v.TypeArgs)
}
func (v *ListVal) String() string {
	if v == nil {
		return "[]"
	}
	elems := v.view()
	var b strings.Builder
	b.WriteByte('[')
	for i, elem := range elems {
		if i > 0 {
			b.WriteString(", ")
		}
		if elem == nil {
			b.WriteString("<nil>")
		} else {
			b.WriteString(elem.String())
		}
	}
	b.WriteByte(']')
	return b.String()
}

// MapEntry stores a single key/value pair inside an insertion-ordered MapVal.
type MapEntry struct {
	Key Value
	Val Value
}

// newMapEntryStructVal constructs a Prelude `MapEntry<K, V>` runtime struct value.
func newMapEntryStructVal(key, val Value, mapTypeArgs []sir.Type) *StructVal {
	return &StructVal{
		Module:   "",
		Name:     "MapEntry",
		TypeArgs: cloneTypeArgs(mapTypeArgs),
		Fields: []NamedField{
			{Name: "key", Val: cloneVal(key)},
			{Name: "value", Val: cloneVal(val)},
		},
	}
}

func nextBucketCount(n int) int {
	if n <= 0 {
		return 0
	}
	capBuckets := 8
	for n*4 > capBuckets*3 && capBuckets < (1<<30) {
		capBuckets <<= 1
	}
	return capBuckets
}

// MapVal represents a strictly insertion-ordered MVS map (`Map<K, V>`).
// Entries is always 100% dense live entries in exact insertion order (zero tombstones),
// paired with a power-of-2 SipHash-2-4 bucket index for O(1) expected lookup.
type MapVal struct {
	Entries  []MapEntry
	TypeArgs []sir.Type
	buckets  []int32
	next     []int32
}

func (v *MapVal) rebuildIndex() {
	n := len(v.Entries)
	if n == 0 {
		v.buckets = nil
		v.next = nil
		return
	}
	numBuckets := nextBucketCount(n)
	buckets := make([]int32, numBuckets)
	for i := range buckets {
		buckets[i] = -1
	}
	next := make([]int32, n)
	mask := uint64(numBuckets - 1)
	for i := 0; i < n; i++ {
		b := hashValueRoot(v.Entries[i].Key) & mask
		next[i] = buckets[b]
		buckets[b] = int32(i)
	}
	v.buckets = buckets
	v.next = next
}

func (v *MapVal) lookupIndex(key Value) int {
	if v == nil || len(v.Entries) == 0 {
		return -1
	}
	if len(v.buckets) > 0 && len(v.next) == len(v.Entries) {
		mask := uint64(len(v.buckets) - 1)
		b := hashValueRoot(key) & mask
		for idx := v.buckets[b]; idx >= 0; idx = v.next[idx] {
			if EqualValues(v.Entries[idx].Key, key) {
				return int(idx)
			}
		}
		return -1
	}
	// Read-only linear fallback for externally constructed literals (&MapVal{Entries: ...}).
	for i := range v.Entries {
		if EqualValues(v.Entries[i].Key, key) {
			return i
		}
	}
	return -1
}

func (*MapVal) valueMarker() {}
func (v *MapVal) Clone() Value {
	if v == nil {
		return &MapVal{}
	}
	if len(v.Entries) == 0 {
		return &MapVal{TypeArgs: cloneTypeArgs(v.TypeArgs)}
	}
	cp := make([]MapEntry, len(v.Entries))
	for i, e := range v.Entries {
		cp[i] = MapEntry{
			Key: cloneVal(e.Key),
			Val: cloneVal(e.Val),
		}
	}
	out := &MapVal{
		Entries:  cp,
		TypeArgs: cloneTypeArgs(v.TypeArgs),
	}
	if len(v.buckets) > 0 && len(v.next) == len(v.Entries) {
		out.buckets = make([]int32, len(v.buckets))
		copy(out.buckets, v.buckets)
		out.next = make([]int32, len(v.next))
		copy(out.next, v.next)
	} else {
		out.rebuildIndex()
	}
	return out
}
func (v *MapVal) String() string {
	if v == nil {
		return "Map{}"
	}
	var b strings.Builder
	b.WriteString("Map{")
	for i, e := range v.Entries {
		if i > 0 {
			b.WriteString(", ")
		}
		if e.Key == nil {
			b.WriteString("<nil>")
		} else {
			b.WriteString(e.Key.String())
		}
		b.WriteString(": ")
		if e.Val == nil {
			b.WriteString("<nil>")
		} else {
			b.WriteString(e.Val.String())
		}
	}
	b.WriteByte('}')
	return b.String()
}

// Insert updates an existing key in place (preserving its original insertion order)
// or appends a new entry at the end.
func (v *MapVal) Insert(key, val Value) {
	if len(v.Entries) > 0 && (len(v.buckets) == 0 || len(v.next) != len(v.Entries)) {
		v.rebuildIndex()
	}
	h := hashValueRoot(key)
	if len(v.buckets) > 0 {
		mask := uint64(len(v.buckets) - 1)
		for idx := v.buckets[h&mask]; idx >= 0; idx = v.next[idx] {
			if EqualValues(v.Entries[idx].Key, key) {
				v.Entries[idx].Val = cloneVal(val)
				return
			}
		}
	}
	newIdx := int32(len(v.Entries))
	v.Entries = append(v.Entries, MapEntry{
		Key: cloneVal(key),
		Val: cloneVal(val),
	})
	if len(v.buckets) == 0 || len(v.Entries)*4 > len(v.buckets)*3 {
		v.rebuildIndex()
		return
	}
	b := h & uint64(len(v.buckets)-1)
	v.next = append(v.next, v.buckets[b])
	v.buckets[b] = newIdx
}

// Get looks up key by structural equality in O(1) expected time and returns a cloned value copy.
func (v *MapVal) Get(key Value) (Value, bool) {
	idx := v.lookupIndex(key)
	if idx < 0 {
		return nil, false
	}
	return cloneVal(v.Entries[idx].Val), true
}

// ContainsKey reports whether key exists in the map in O(1) expected time.
func (v *MapVal) ContainsKey(key Value) bool {
	return v.lookupIndex(key) >= 0
}

// Remove deletes key while preserving the exact insertion order of all remaining entries
// (dense compaction with zero tombstones).
func (v *MapVal) Remove(key Value) (Value, bool) {
	if v == nil || len(v.Entries) == 0 {
		return nil, false
	}
	idx := v.lookupIndex(key)
	if idx < 0 {
		return nil, false
	}
	removed := cloneVal(v.Entries[idx].Val)
	out := make([]MapEntry, len(v.Entries)-1)
	copy(out, v.Entries[:idx])
	copy(out[idx:], v.Entries[idx+1:])
	v.Entries = out
	v.rebuildIndex()
	return removed, true
}

// SetVal represents a strictly insertion-ordered MVS set (`Set<T>`).
// Elems is always 100% dense live elements in exact insertion order (zero tombstones),
// paired with a power-of-2 SipHash-2-4 bucket index for O(1) expected lookup.
type SetVal struct {
	Elems    []Value
	TypeArgs []sir.Type
	buckets  []int32
	next     []int32
}

func (v *SetVal) rebuildIndex() {
	n := len(v.Elems)
	if n == 0 {
		v.buckets = nil
		v.next = nil
		return
	}
	numBuckets := nextBucketCount(n)
	buckets := make([]int32, numBuckets)
	for i := range buckets {
		buckets[i] = -1
	}
	next := make([]int32, n)
	mask := uint64(numBuckets - 1)
	for i := 0; i < n; i++ {
		b := hashValueRoot(v.Elems[i]) & mask
		next[i] = buckets[b]
		buckets[b] = int32(i)
	}
	v.buckets = buckets
	v.next = next
}

func (v *SetVal) lookupIndex(val Value) int {
	if v == nil || len(v.Elems) == 0 {
		return -1
	}
	if len(v.buckets) > 0 && len(v.next) == len(v.Elems) {
		mask := uint64(len(v.buckets) - 1)
		b := hashValueRoot(val) & mask
		for idx := v.buckets[b]; idx >= 0; idx = v.next[idx] {
			if EqualValues(v.Elems[idx], val) {
				return int(idx)
			}
		}
		return -1
	}
	// Read-only linear fallback for externally constructed literals (&SetVal{Elems: ...}).
	for i := range v.Elems {
		if EqualValues(v.Elems[i], val) {
			return i
		}
	}
	return -1
}

func (*SetVal) valueMarker() {}
func (v *SetVal) Clone() Value {
	if v == nil {
		return &SetVal{}
	}
	if len(v.Elems) == 0 {
		return &SetVal{TypeArgs: cloneTypeArgs(v.TypeArgs)}
	}
	cp := make([]Value, len(v.Elems))
	for i, elem := range v.Elems {
		cp[i] = cloneVal(elem)
	}
	out := &SetVal{
		Elems:    cp,
		TypeArgs: cloneTypeArgs(v.TypeArgs),
	}
	if len(v.buckets) > 0 && len(v.next) == len(v.Elems) {
		out.buckets = make([]int32, len(v.buckets))
		copy(out.buckets, v.buckets)
		out.next = make([]int32, len(v.next))
		copy(out.next, v.next)
	} else {
		out.rebuildIndex()
	}
	return out
}
func (v *SetVal) String() string {
	if v == nil {
		return "Set{}"
	}
	var b strings.Builder
	b.WriteString("Set{")
	for i, elem := range v.Elems {
		if i > 0 {
			b.WriteString(", ")
		}
		if elem == nil {
			b.WriteString("<nil>")
		} else {
			b.WriteString(elem.String())
		}
	}
	b.WriteByte('}')
	return b.String()
}

// Insert appends val if it is not already present; otherwise it is a no-op.
func (v *SetVal) Insert(val Value) {
	if len(v.Elems) > 0 && (len(v.buckets) == 0 || len(v.next) != len(v.Elems)) {
		v.rebuildIndex()
	}
	h := hashValueRoot(val)
	if len(v.buckets) > 0 {
		mask := uint64(len(v.buckets) - 1)
		for idx := v.buckets[h&mask]; idx >= 0; idx = v.next[idx] {
			if EqualValues(v.Elems[idx], val) {
				return
			}
		}
	}
	newIdx := int32(len(v.Elems))
	v.Elems = append(v.Elems, cloneVal(val))
	if len(v.buckets) == 0 || len(v.Elems)*4 > len(v.buckets)*3 {
		v.rebuildIndex()
		return
	}
	b := h & uint64(len(v.buckets)-1)
	v.next = append(v.next, v.buckets[b])
	v.buckets[b] = newIdx
}

// Contains reports whether val is present in the set in O(1) expected time.
func (v *SetVal) Contains(val Value) bool {
	return v.lookupIndex(val) >= 0
}

// Remove deletes val while preserving the exact relative order of remaining elements
// (dense compaction with zero tombstones).
func (v *SetVal) Remove(val Value) bool {
	if v == nil || len(v.Elems) == 0 {
		return false
	}
	idx := v.lookupIndex(val)
	if idx < 0 {
		return false
	}
	out := make([]Value, len(v.Elems)-1)
	copy(out, v.Elems[:idx])
	copy(out[idx:], v.Elems[idx+1:])
	v.Elems = out
	v.rebuildIndex()
	return true
}

// NamedField stores a single named field value in deterministic slice order.
type NamedField struct {
	Name string
	Val  Value
}

// StructVal represents a nominal Sheer `struct` value.
type StructVal struct {
	Module   string
	Name     string
	TypeArgs []sir.Type
	Fields   []NamedField
}

func (*StructVal) valueMarker() {}
func (v *StructVal) Clone() Value {
	if v == nil {
		return &StructVal{}
	}
	cp := make([]NamedField, len(v.Fields))
	for i, f := range v.Fields {
		cp[i] = NamedField{Name: f.Name, Val: cloneVal(f.Val)}
	}
	return &StructVal{
		Module:   v.Module,
		Name:     v.Name,
		TypeArgs: cloneTypeArgs(v.TypeArgs),
		Fields:   cp,
	}
}
func (v *StructVal) String() string {
	if v == nil {
		return "<nil struct>"
	}
	var b strings.Builder
	b.WriteString(v.Name)
	b.WriteString(" { ")
	for i, f := range v.Fields {
		if i > 0 {
			b.WriteString(", ")
		}
		b.WriteString(f.Name)
		b.WriteString(": ")
		if f.Val == nil {
			b.WriteString("<nil>")
		} else {
			b.WriteString(f.Val.String())
		}
	}
	b.WriteString(" }")
	return b.String()
}

// GetField retrieves a field value by name.
func (v *StructVal) GetField(name string) (Value, bool) {
	if v == nil {
		return nil, false
	}
	for _, f := range v.Fields {
		if f.Name == name {
			return f.Val, true
		}
	}
	return nil, false
}

// SetField updates an existing field in place (cloning the assigned value).
func (v *StructVal) SetField(name string, val Value) bool {
	if v == nil {
		return false
	}
	for i := range v.Fields {
		if v.Fields[i].Name == name {
			v.Fields[i].Val = cloneVal(val)
			return true
		}
	}
	return false
}

// EnumVal represents a nominal Sheer `enum` variant value.
type EnumVal struct {
	Module   string
	EnumName string
	TypeArgs []sir.Type
	Variant  string
	Payload  []Value
}

func (*EnumVal) valueMarker() {}
func (v *EnumVal) Clone() Value {
	if v == nil {
		return &EnumVal{}
	}
	var cp []Value
	if len(v.Payload) > 0 {
		cp = make([]Value, len(v.Payload))
		for i, p := range v.Payload {
			cp[i] = cloneVal(p)
		}
	}
	return &EnumVal{
		Module:   v.Module,
		EnumName: v.EnumName,
		TypeArgs: cloneTypeArgs(v.TypeArgs),
		Variant:  v.Variant,
		Payload:  cp,
	}
}
func (v *EnumVal) String() string {
	if v == nil {
		return "<nil enum>"
	}
	if len(v.Payload) == 0 {
		return v.Variant
	}
	var b strings.Builder
	b.WriteString(v.Variant)
	b.WriteByte('(')
	for i, p := range v.Payload {
		if i > 0 {
			b.WriteString(", ")
		}
		if p == nil {
			b.WriteString("<nil>")
		} else {
			b.WriteString(p.String())
		}
	}
	b.WriteByte(')')
	return b.String()
}

// NewOk constructs a Prelude `Result.Ok(v)` value.
func NewOk(v Value) *EnumVal {
	return &EnumVal{
		EnumName: "Result",
		Variant:  "Ok",
		Payload:  []Value{cloneVal(v)},
	}
}

// NewErr constructs a Prelude `Result.Err(v)` value.
func NewErr(v Value) *EnumVal {
	return &EnumVal{
		EnumName: "Result",
		Variant:  "Err",
		Payload:  []Value{cloneVal(v)},
	}
}

// NewSome constructs a Prelude `Option.Some(v)` value.
func NewSome(v Value) *EnumVal {
	return &EnumVal{
		EnumName: "Option",
		Variant:  "Some",
		Payload:  []Value{cloneVal(v)},
	}
}

// NewNone constructs a Prelude `Option.None` value.
func NewNone() *EnumVal {
	return &EnumVal{
		EnumName: "Option",
		Variant:  "None",
	}
}

// WrappedVal represents a nominal refined wrapper type (`type Name(Inner) where ...`).
type WrappedVal struct {
	Module   string
	TypeName string
	TypeArgs []sir.Type
	Inner    Value
}

func (*WrappedVal) valueMarker() {}
func (v *WrappedVal) Clone() Value {
	if v == nil {
		return &WrappedVal{}
	}
	return &WrappedVal{
		Module:   v.Module,
		TypeName: v.TypeName,
		TypeArgs: cloneTypeArgs(v.TypeArgs),
		Inner:    cloneVal(v.Inner),
	}
}
func (v *WrappedVal) String() string {
	if v == nil {
		return "<nil wrapped>"
	}
	if v.Inner == nil {
		return v.TypeName + "(<nil>)"
	}
	return fmt.Sprintf("%s(%s)", v.TypeName, v.Inner.String())
}

// EnvSlot holds a single named local binding in an interpreter frame or closure capture.
type EnvSlot struct {
	Name    string
	Val     Value
	Mutable bool
}

// RowComponent is one symbolic piece of a row parameter's instantiation:
// either a concrete named effect (`!IsRowVar`), or a reference to an enclosing
// generic frame's row parameter (`IsRowVar`). Components are never flattened
// into concrete atoms at instantiation time.
type RowComponent struct {
	IsRowVar   bool
	EffectMod  string
	EffectName string
	Owner      *evalFrame        // when IsRowVar: the frame owning the referenced row var
	RowName    string            // when IsRowVar: the row var name in Owner
	OwnerEntry *RowEvidenceEntry // when IsRowVar: immutable pointer to Owner's symbolic entry
}

// RowEvidenceEntry binds a callee effect row variable `<effects Name>` to its
// exact symbolic instantiation and resolved handler chain for an activation.
// Entries are immutable once constructed and passed by pointer.
type RowEvidenceEntry struct {
	Name        string         // row parameter name in Owner (e.g. "E")
	Owner       *evalFrame     // exact frame that declared this row variable
	Components  []RowComponent // exact symbolic components from SIR RowInstantiation
	ResolvedEnv *EffectEnv     // resolved handlers for this activation
}

// TypeArgBinding binds a generic type parameter name to its concrete runtime SIR type.
type TypeArgBinding struct {
	Name string
	Type sir.Type
}

// paramCoercion records a contravariant widening coercion on a closure parameter
// applied when a function value is widened to a type introducing row variables.
type paramCoercion struct {
	paramIndex int
	rowEnv     []*RowEvidenceEntry
	actual     sir.Type
	expected   sir.Type
}

// returnCoercion records a covariant widening coercion on a closure return value
// applied when a function value is widened to a type introducing row variables.
type returnCoercion struct {
	rowEnv   []*RowEvidenceEntry
	actual   sir.Type
	expected sir.Type
}

// wideningStep records one covariant effect-row widening adapter applied to a
// ClosureVal when widened from a smaller effect row `from` to a larger row
// introducing row variables not present in `from`. Evaluated outermost-first
// at call time, mirroring Go 1.24+ widening adapter closures without mutating
// the closure's captured RowEnv.
type wideningStep struct {
	from   *sir.FnType
	rowEnv []*RowEvidenceEntry
}

// ClosureVal represents a first-class closure or named function value.
// Closures only capture immutable value snapshots, so Clone returns self.
type ClosureVal struct {
	Params          []*cst.ClosureParam
	Body            cst.Expr
	Captured        []*EnvSlot
	SelfVal         Value
	Module          *sir.Module
	FnRef           *sir.FnSig
	RowEnv          []*RowEvidenceEntry
	TypeEnv         []TypeArgBinding
	StaticFnType    *sir.FnType
	WideningSteps   []wideningStep
	ParamCoercions  []paramCoercion
	ReturnCoercions []returnCoercion
}

func (*ClosureVal) valueMarker()   {}
func (v *ClosureVal) Clone() Value { return v }
func (v *ClosureVal) String() string {
	return "<fn>"
}

// EffectBinding maps a qualified effect name to a concrete runtime handler.
type EffectBinding struct {
	EffectMod  string
	EffectName string
	Handler    *HandlerVal
}

// EffectEnv is an immutable persistent chain of scoped effect handler bindings.
type EffectEnv struct {
	Bindings []EffectBinding
	Parent   *EffectEnv
}

// Lookup searches the lexical effect chain from innermost to outermost.
func (e *EffectEnv) Lookup(mod, name string) (*HandlerVal, bool) {
	for cur := e; cur != nil; cur = cur.Parent {
		for _, b := range cur.Bindings {
			if b.EffectMod == mod && b.EffectName == name {
				return b.Handler, true
			}
		}
	}
	return nil, false
}

// Extend returns a new persistent EffectEnv prepending a defensive copy of bindings.
func (e *EffectEnv) Extend(bindings []EffectBinding) *EffectEnv {
	cp := make([]EffectBinding, len(bindings))
	copy(cp, bindings)
	return &EffectEnv{
		Bindings: cp,
		Parent:   e,
	}
}

func lookupRowEntry(entries []*RowEvidenceEntry, name string) *RowEvidenceEntry {
	for i := len(entries) - 1; i >= 0; i-- {
		if entries[i] != nil && entries[i].Name == name {
			return entries[i]
		}
	}
	return nil
}

func lookupRowEnv(entries []*RowEvidenceEntry, name string) *EffectEnv {
	if entry := lookupRowEntry(entries, name); entry != nil {
		return entry.ResolvedEnv
	}
	return nil
}

// mergeEffectEnvs returns a new persistent EffectEnv with overlay bindings layered
// on top of base so overlay shadows base while preserving overlay's internal order.
func mergeEffectEnvs(base, overlay *EffectEnv) *EffectEnv {
	if overlay == nil {
		return base
	}
	if base == nil {
		return overlay
	}
	var layers []*EffectEnv
	for cur := overlay; cur != nil; cur = cur.Parent {
		layers = append(layers, cur)
	}
	res := base
	for i := len(layers) - 1; i >= 0; i-- {
		if len(layers[i].Bindings) > 0 {
			res = res.Extend(layers[i].Bindings)
		}
	}
	return res
}

// HostOpFunc executes a built-in host effect operation.
type HostOpFunc func(ctx context.Context, opName string, args []Value) (Value, *TrapError)

// HandlerVal represents a bound effect handler (either a Sheer `impl` with
// statically captured background effects, or a built-in host operation handler).
type HandlerVal struct {
	EffectMod  string
	EffectName string
	Concrete   Value
	Impl       *sir.ImplRecord
	ImplMod    *sir.Module
	CapturedBg *EffectEnv
	Host       *HostRuntime
	HostOp     HostOpFunc
}

func (*HandlerVal) valueMarker() {}
func (v *HandlerVal) Clone() Value {
	if v == nil {
		return nil
	}
	return &HandlerVal{
		EffectMod:  v.EffectMod,
		EffectName: v.EffectName,
		Concrete:   cloneVal(v.Concrete),
		Impl:       v.Impl,
		ImplMod:    v.ImplMod,
		CapturedBg: v.CapturedBg,
		Host:       v.Host,
		HostOp:     v.HostOp,
	}
}
func (v *HandlerVal) String() string {
	if v == nil {
		return "<nil handler>"
	}
	if v.EffectMod != "" {
		return fmt.Sprintf("<handler %s.%s>", v.EffectMod, v.EffectName)
	}
	return fmt.Sprintf("<handler %s>", v.EffectName)
}

// ActorHandle represents a shared capability handle to a Leaf-Only `@exclusive` actor.
// Actor handles are reference capabilities, so Clone returns self.
type ActorHandle struct {
	Mu         sync.Mutex
	Module     string
	Name       string
	TypeArgs   []sir.Type
	CtorParams []NamedField
	State      []NamedField
	Decl       *cst.ActorDecl
	SirInfo    *sir.TypeDeclInfo
	Mod        *sir.Module
}

func (*ActorHandle) valueMarker()   {}
func (v *ActorHandle) Clone() Value { return v }
func (v *ActorHandle) String() string {
	if v == nil {
		return "<nil actor>"
	}
	return fmt.Sprintf("<actor %s>", v.Name)
}

// CloneState returns a deep-cloned working copy of the actor's state fields
// for atomic-commit `@exclusive` transitions. The caller must hold a.Mu.
func (v *ActorHandle) CloneState() []NamedField {
	if v == nil || len(v.State) == 0 {
		return nil
	}
	cp := make([]NamedField, len(v.State))
	for i, f := range v.State {
		cp[i] = NamedField{Name: f.Name, Val: cloneVal(f.Val)}
	}
	return cp
}

// TaskVal represents a non-escaping `Task<T>` handle inside a `task scope`.
// Task handles are shared handles, so Clone returns self.
type TaskVal struct {
	Done   chan struct{}
	Cancel context.CancelFunc
	Val    Value
	Trap   *TrapError

	// Optional race-free covariant widening wrapper around Inner.
	Inner       *TaskVal
	WideningRow []*RowEvidenceEntry
	ActualType  sir.Type
	ExpectType  sir.Type
}

func (*TaskVal) valueMarker()   {}
func (v *TaskVal) Clone() Value { return v }
func (v *TaskVal) String() string {
	return "<task>"
}

// -----------------------------------------------------------------------------
// Structural Equality & Order-Insensitive Collection Comparison (Spec §3.2)
// -----------------------------------------------------------------------------

// EqualValues implements Sheer's normative structural `==` semantics (spec §3.2):
//   - IEEE-754 `==` for Float64 (`NaN == NaN` is false, `-0.0 == 0.0` is true)
//   - Insertion-order-sensitive structural equality for MapVal and SetVal
//   - Field-wise / payload-wise structural equality for nominal data types
func EqualValues(a, b Value) bool {
	if a == nil && b == nil {
		return true
	}
	if a == nil || b == nil {
		return false
	}

	switch va := a.(type) {
	case UnitVal:
		_, ok := b.(UnitVal)
		return ok
	case BoolVal:
		vb, ok := b.(BoolVal)
		return ok && va == vb
	case Int32Val:
		vb, ok := b.(Int32Val)
		return ok && va == vb
	case Int64Val:
		vb, ok := b.(Int64Val)
		return ok && va == vb
	case Float64Val:
		vb, ok := b.(Float64Val)
		return ok && float64(va) == float64(vb)
	case StringVal:
		vb, ok := b.(StringVal)
		return ok && va == vb
	case *BytesVal:
		vb, ok := b.(*BytesVal)
		if !ok {
			return false
		}
		if va == nil && vb == nil {
			return true
		}
		if va == nil || vb == nil {
			return false
		}
		return bytes.Equal(va.view(), vb.view())
	case *RangeVal:
		vb, ok := b.(*RangeVal)
		if !ok {
			return false
		}
		if va == nil && vb == nil {
			return true
		}
		if va == nil || vb == nil {
			return false
		}
		return va.Start == vb.Start && va.End == vb.End && va.IsInt64 == vb.IsInt64
	case *ListVal:
		// Opus L1: NEVER short-circuit by pointer/buf/off/len identity because
		// elements may contain Float64 NaN (NaN == NaN must remain false).
		vb, ok := b.(*ListVal)
		if !ok {
			return false
		}
		ae := va.view()
		be := vb.view()
		if len(ae) != len(be) {
			return false
		}
		for i := range ae {
			if !EqualValues(ae[i], be[i]) {
				return false
			}
		}
		return true
	case *MapVal:
		vb, ok := b.(*MapVal)
		if !ok {
			return false
		}
		var ae, be []MapEntry
		if va != nil {
			ae = va.Entries
		}
		if vb != nil {
			be = vb.Entries
		}
		if len(ae) != len(be) {
			return false
		}
		for i := range ae {
			if !EqualValues(ae[i].Key, be[i].Key) || !EqualValues(ae[i].Val, be[i].Val) {
				return false
			}
		}
		return true
	case *SetVal:
		vb, ok := b.(*SetVal)
		if !ok {
			return false
		}
		var ae, be []Value
		if va != nil {
			ae = va.Elems
		}
		if vb != nil {
			be = vb.Elems
		}
		if len(ae) != len(be) {
			return false
		}
		for i := range ae {
			if !EqualValues(ae[i], be[i]) {
				return false
			}
		}
		return true
	case *StructVal:
		vb, ok := b.(*StructVal)
		if !ok {
			return false
		}
		if va == nil && vb == nil {
			return true
		}
		if va == nil || vb == nil {
			return false
		}
		if va.Module != vb.Module || va.Name != vb.Name || len(va.Fields) != len(vb.Fields) {
			return false
		}
		for i := range va.Fields {
			fa := va.Fields[i]
			if vb.Fields[i].Name == fa.Name {
				if !EqualValues(fa.Val, vb.Fields[i].Val) {
					return false
				}
				continue
			}
			otherVal, found := vb.GetField(fa.Name)
			if !found || !EqualValues(fa.Val, otherVal) {
				return false
			}
		}
		return true
	case *EnumVal:
		vb, ok := b.(*EnumVal)
		if !ok {
			return false
		}
		if va == nil && vb == nil {
			return true
		}
		if va == nil || vb == nil {
			return false
		}
		if va.Module != vb.Module || va.EnumName != vb.EnumName || va.Variant != vb.Variant {
			return false
		}
		if len(va.Payload) != len(vb.Payload) {
			return false
		}
		for i := range va.Payload {
			if !EqualValues(va.Payload[i], vb.Payload[i]) {
				return false
			}
		}
		return true
	case *WrappedVal:
		vb, ok := b.(*WrappedVal)
		if !ok {
			return false
		}
		if va == nil && vb == nil {
			return true
		}
		if va == nil || vb == nil {
			return false
		}
		return va.Module == vb.Module && va.TypeName == vb.TypeName && EqualValues(va.Inner, vb.Inner)
	default:
		return false
	}
}

// MapSameEntries compares two maps for order-insensitive entry equality.
func MapSameEntries(a, b *MapVal) bool {
	var ae, be []MapEntry
	if a != nil {
		ae = a.Entries
	}
	if b != nil {
		be = b.Entries
	}
	if len(ae) != len(be) {
		return false
	}
	if len(ae) == 0 {
		return true
	}
	matched := make([]bool, len(be))
	hasIdx := b != nil && len(b.buckets) > 0 && len(b.next) == len(be)
	var mask uint64
	if hasIdx {
		mask = uint64(len(b.buckets) - 1)
	}
	for _, ea := range ae {
		found := false
		if hasIdx {
			bucket := hashValueRoot(ea.Key) & mask
			for j := b.buckets[bucket]; j >= 0; j = b.next[j] {
				if matched[j] {
					continue
				}
				if EqualValues(ea.Key, be[j].Key) && EqualValues(ea.Val, be[j].Val) {
					matched[j] = true
					found = true
					break
				}
			}
		} else {
			for j, eb := range be {
				if matched[j] {
					continue
				}
				if EqualValues(ea.Key, eb.Key) && EqualValues(ea.Val, eb.Val) {
					matched[j] = true
					found = true
					break
				}
			}
		}
		if !found {
			return false
		}
	}
	return true
}

// SetSameElements compares two sets for order-insensitive element equality.
func SetSameElements(a, b *SetVal) bool {
	var ae, be []Value
	if a != nil {
		ae = a.Elems
	}
	if b != nil {
		be = b.Elems
	}
	if len(ae) != len(be) {
		return false
	}
	if len(ae) == 0 {
		return true
	}
	matched := make([]bool, len(be))
	hasIdx := b != nil && len(b.buckets) > 0 && len(b.next) == len(be)
	var mask uint64
	if hasIdx {
		mask = uint64(len(b.buckets) - 1)
	}
	for _, ea := range ae {
		found := false
		if hasIdx {
			bucket := hashValueRoot(ea) & mask
			for j := b.buckets[bucket]; j >= 0; j = b.next[j] {
				if matched[j] {
					continue
				}
				if EqualValues(ea, be[j]) {
					matched[j] = true
					found = true
					break
				}
			}
		} else {
			for j, eb := range be {
				if matched[j] {
					continue
				}
				if EqualValues(ea, eb) {
					matched[j] = true
					found = true
					break
				}
			}
		}
		if !found {
			return false
		}
	}
	return true
}

// CompareValues implements Sheer's derived structural total order (`Ord`) across
// primitives, refined wrappers, structs, enums, and collections.
// Returns (cmp, true) when values are comparable (-1, 0, +1), or (0, false) for
// incomparable types or Float64 NaN.
func CompareValues(prog *sir.Program, a, b Value) (int, bool) {
	if a == nil || b == nil {
		return 0, false
	}
	switch va := a.(type) {
	case UnitVal:
		_, ok := b.(UnitVal)
		return 0, ok
	case BoolVal:
		vb, ok := b.(BoolVal)
		if !ok {
			return 0, false
		}
		if va == vb {
			return 0, true
		}
		if !va {
			return -1, true
		}
		return 1, true
	case Int32Val:
		vb, ok := b.(Int32Val)
		if !ok {
			return 0, false
		}
		return cmp.Compare(va, vb), true
	case Int64Val:
		vb, ok := b.(Int64Val)
		if !ok {
			return 0, false
		}
		return cmp.Compare(va, vb), true
	case Float64Val:
		vb, ok := b.(Float64Val)
		if !ok {
			return 0, false
		}
		fa, fb := float64(va), float64(vb)
		if math.IsNaN(fa) || math.IsNaN(fb) {
			return 0, false
		}
		if fa < fb {
			return -1, true
		}
		if fa > fb {
			return 1, true
		}
		return 0, true
	case StringVal:
		vb, ok := b.(StringVal)
		if !ok {
			return 0, false
		}
		return cmp.Compare(va, vb), true
	case *BytesVal:
		vb, ok := b.(*BytesVal)
		if !ok {
			return 0, false
		}
		return bytes.Compare(va.view(), vb.view()), true
	case *RangeVal:
		vb, ok := b.(*RangeVal)
		if !ok || va == nil || vb == nil {
			return 0, false
		}
		if c := cmp.Compare(va.Start, vb.Start); c != 0 {
			return c, true
		}
		return cmp.Compare(va.End, vb.End), true
	case *WrappedVal:
		vb, ok := b.(*WrappedVal)
		if !ok || va == nil || vb == nil {
			return 0, false
		}
		if va.Module != vb.Module || va.TypeName != vb.TypeName {
			return 0, false
		}
		return CompareValues(prog, va.Inner, vb.Inner)
	case *StructVal:
		vb, ok := b.(*StructVal)
		if !ok || va == nil || vb == nil {
			return 0, false
		}
		if va.Module != vb.Module || va.Name != vb.Name || len(va.Fields) != len(vb.Fields) {
			return 0, false
		}
		for i := range va.Fields {
			fa := va.Fields[i]
			var otherVal Value
			if vb.Fields[i].Name == fa.Name {
				otherVal = vb.Fields[i].Val
			} else {
				var found bool
				otherVal, found = vb.GetField(fa.Name)
				if !found {
					return 0, false
				}
			}
			c, ok := CompareValues(prog, fa.Val, otherVal)
			if !ok {
				return 0, false
			}
			if c != 0 {
				return c, true
			}
		}
		return 0, true
	case *EnumVal:
		vb, ok := b.(*EnumVal)
		if !ok || va == nil || vb == nil {
			return 0, false
		}
		if va.Module != vb.Module || va.EnumName != vb.EnumName {
			return 0, false
		}
		if va.Variant != vb.Variant {
			idxA := enumVariantOrder(prog, va.Module, va.EnumName, va.Variant)
			idxB := enumVariantOrder(prog, vb.Module, vb.EnumName, vb.Variant)
			if idxA >= 0 && idxB >= 0 {
				return cmp.Compare(idxA, idxB), true
			}
			return cmp.Compare(va.Variant, vb.Variant), true
		}
		minLen := len(va.Payload)
		if len(vb.Payload) < minLen {
			minLen = len(vb.Payload)
		}
		for i := 0; i < minLen; i++ {
			c, ok := CompareValues(prog, va.Payload[i], vb.Payload[i])
			if !ok {
				return 0, false
			}
			if c != 0 {
				return c, true
			}
		}
		return cmp.Compare(len(va.Payload), len(vb.Payload)), true
	case *ListVal:
		vb, ok := b.(*ListVal)
		if !ok {
			return 0, false
		}
		ae := va.view()
		be := vb.view()
		minLen := len(ae)
		if len(be) < minLen {
			minLen = len(be)
		}
		for i := 0; i < minLen; i++ {
			c, ok := CompareValues(prog, ae[i], be[i])
			if !ok {
				return 0, false
			}
			if c != 0 {
				return c, true
			}
		}
		return cmp.Compare(len(ae), len(be)), true
	case *SetVal:
		vb, ok := b.(*SetVal)
		if !ok {
			return 0, false
		}
		var ae, be []Value
		if va != nil {
			ae = va.Elems
		}
		if vb != nil {
			be = vb.Elems
		}
		minLen := len(ae)
		if len(be) < minLen {
			minLen = len(be)
		}
		for i := 0; i < minLen; i++ {
			c, ok := CompareValues(prog, ae[i], be[i])
			if !ok {
				return 0, false
			}
			if c != 0 {
				return c, true
			}
		}
		return cmp.Compare(len(ae), len(be)), true
	case *MapVal:
		vb, ok := b.(*MapVal)
		if !ok {
			return 0, false
		}
		var ae, be []MapEntry
		if va != nil {
			ae = va.Entries
		}
		if vb != nil {
			be = vb.Entries
		}
		minLen := len(ae)
		if len(be) < minLen {
			minLen = len(be)
		}
		for i := 0; i < minLen; i++ {
			ck, ok := CompareValues(prog, ae[i].Key, be[i].Key)
			if !ok {
				return 0, false
			}
			if ck != 0 {
				return ck, true
			}
			cv, ok := CompareValues(prog, ae[i].Val, be[i].Val)
			if !ok {
				return 0, false
			}
			if cv != 0 {
				return cv, true
			}
		}
		return cmp.Compare(len(ae), len(be)), true
	default:
		return 0, false
	}
}

func enumVariantOrder(prog *sir.Program, mod, enumName, variant string) int {
	if mod == "" {
		switch enumName {
		case "Option":
			switch variant {
			case "None":
				return 0
			case "Some":
				return 1
			}
		case "Result":
			switch variant {
			case "Ok":
				return 0
			case "Err":
				return 1
			}
		}
	}
	if prog != nil {
		if td := prog.LookupType(mod, enumName); td != nil {
			for i, v := range td.Variants {
				if v != nil && v.Name == variant {
					return i
				}
			}
		}
	}
	return -1
}

// -----------------------------------------------------------------------------
// Checked Integer Arithmetic Helpers (Spec §1.4 — Always Enabled)
// -----------------------------------------------------------------------------

// CheckedAddInt32 adds two Int32 values, trapping with TrapOverflow on overflow.
func CheckedAddInt32(a, b int32) (int32, *TrapError) {
	sum := int64(a) + int64(b)
	if sum < math.MinInt32 || sum > math.MaxInt32 {
		return 0, &TrapError{
			Code:    TrapOverflow,
			Message: fmt.Sprintf("Int32 addition overflow: %d + %d", a, b),
		}
	}
	return int32(sum), nil
}

// CheckedSubInt32 subtracts two Int32 values, trapping with TrapOverflow on overflow.
func CheckedSubInt32(a, b int32) (int32, *TrapError) {
	diff := int64(a) - int64(b)
	if diff < math.MinInt32 || diff > math.MaxInt32 {
		return 0, &TrapError{
			Code:    TrapOverflow,
			Message: fmt.Sprintf("Int32 subtraction overflow: %d - %d", a, b),
		}
	}
	return int32(diff), nil
}

// CheckedMulInt32 multiplies two Int32 values, trapping with TrapOverflow on overflow.
func CheckedMulInt32(a, b int32) (int32, *TrapError) {
	prod := int64(a) * int64(b)
	if prod < math.MinInt32 || prod > math.MaxInt32 {
		return 0, &TrapError{
			Code:    TrapOverflow,
			Message: fmt.Sprintf("Int32 multiplication overflow: %d * %d", a, b),
		}
	}
	return int32(prod), nil
}

// CheckedDivInt32 divides two Int32 values, trapping on zero divisor or MinInt32 / -1.
func CheckedDivInt32(a, b int32) (int32, *TrapError) {
	if b == 0 {
		return 0, &TrapError{
			Code:    TrapDivZero,
			Message: fmt.Sprintf("Int32 division by zero: %d / 0", a),
		}
	}
	if a == math.MinInt32 && b == -1 {
		return 0, &TrapError{
			Code:    TrapOverflow,
			Message: "Int32 division overflow: -2147483648 / -1",
		}
	}
	return a / b, nil
}

// CheckedModInt32 computes Int32 remainder, trapping on zero divisor or MinInt32 % -1.
func CheckedModInt32(a, b int32) (int32, *TrapError) {
	if b == 0 {
		return 0, &TrapError{
			Code:    TrapDivZero,
			Message: fmt.Sprintf("Int32 remainder by zero: %d %% 0", a),
		}
	}
	if a == math.MinInt32 && b == -1 {
		return 0, &TrapError{
			Code:    TrapOverflow,
			Message: "Int32 remainder overflow: -2147483648 % -1",
		}
	}
	return a % b, nil
}

// CheckedNegInt32 negates an Int32 value, trapping on -MinInt32.
func CheckedNegInt32(a int32) (int32, *TrapError) {
	if a == math.MinInt32 {
		return 0, &TrapError{
			Code:    TrapOverflow,
			Message: "Int32 negation overflow: -(-2147483648)",
		}
	}
	return -a, nil
}

// CheckedAddInt64 adds two Int64 values, trapping with TrapOverflow on overflow.
func CheckedAddInt64(a, b int64) (int64, *TrapError) {
	if (b > 0 && a > math.MaxInt64-b) || (b < 0 && a < math.MinInt64-b) {
		return 0, &TrapError{
			Code:    TrapOverflow,
			Message: fmt.Sprintf("Int64 addition overflow: %d + %d", a, b),
		}
	}
	return a + b, nil
}

// CheckedSubInt64 subtracts two Int64 values, trapping with TrapOverflow on overflow.
func CheckedSubInt64(a, b int64) (int64, *TrapError) {
	if (b < 0 && a > math.MaxInt64+b) || (b > 0 && a < math.MinInt64+b) {
		return 0, &TrapError{
			Code:    TrapOverflow,
			Message: fmt.Sprintf("Int64 subtraction overflow: %d - %d", a, b),
		}
	}
	return a - b, nil
}

// CheckedMulInt64 multiplies two Int64 values, trapping with TrapOverflow on overflow.
func CheckedMulInt64(a, b int64) (int64, *TrapError) {
	if a == 0 || b == 0 {
		return 0, nil
	}
	if (a == math.MinInt64 && b == -1) || (b == math.MinInt64 && a == -1) {
		return 0, &TrapError{
			Code:    TrapOverflow,
			Message: fmt.Sprintf("Int64 multiplication overflow: %d * %d", a, b),
		}
	}
	res := a * b
	if res/b != a {
		return 0, &TrapError{
			Code:    TrapOverflow,
			Message: fmt.Sprintf("Int64 multiplication overflow: %d * %d", a, b),
		}
	}
	return res, nil
}

// CheckedDivInt64 divides two Int64 values, trapping on zero divisor or MinInt64 / -1.
func CheckedDivInt64(a, b int64) (int64, *TrapError) {
	if b == 0 {
		return 0, &TrapError{
			Code:    TrapDivZero,
			Message: fmt.Sprintf("Int64 division by zero: %d / 0", a),
		}
	}
	if a == math.MinInt64 && b == -1 {
		return 0, &TrapError{
			Code:    TrapOverflow,
			Message: "Int64 division overflow: -9223372036854775808 / -1",
		}
	}
	return a / b, nil
}

// CheckedModInt64 computes Int64 remainder, trapping on zero divisor or MinInt64 % -1.
func CheckedModInt64(a, b int64) (int64, *TrapError) {
	if b == 0 {
		return 0, &TrapError{
			Code:    TrapDivZero,
			Message: fmt.Sprintf("Int64 remainder by zero: %d %% 0", a),
		}
	}
	if a == math.MinInt64 && b == -1 {
		return 0, &TrapError{
			Code:    TrapOverflow,
			Message: "Int64 remainder overflow: -9223372036854775808 % -1",
		}
	}
	return a % b, nil
}

// CheckedNegInt64 negates an Int64 value, trapping on -MinInt64.
func CheckedNegInt64(a int64) (int64, *TrapError) {
	if a == math.MinInt64 {
		return 0, &TrapError{
			Code:    TrapOverflow,
			Message: "Int64 negation overflow: -(-9223372036854775808)",
		}
	}
	return -a, nil
}
