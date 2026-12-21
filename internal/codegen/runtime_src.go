package codegen

import (
	"fmt"
	"go/format"
	"slices"
	"strings"
)

// RuntimeFiles emits the deterministic, gofmt-formatted, LF-only Pure Go 1.24+
// runtime files (`shr_runtime.go`, plus `shr_http_rt.go` when includeHTTP is true).
func RuntimeFiles(includeHTTP bool) []GeneratedFile {
	files := []GeneratedFile{
		{
			Name:    "shr_runtime.go",
			Content: formatRuntimeGo("shr_runtime.go", buildCoreRuntimeRaw()),
		},
	}
	if includeHTTP {
		files = append(files, GeneratedFile{
			Name:    "shr_http_rt.go",
			Content: formatRuntimeGo("shr_http_rt.go", buildHTTPRuntimeRaw()),
		})
	}
	return files
}

// RuntimeSource returns the formatted LF-only Go 1.24+ runtime source as a
// single `package main` file. When includeHTTP is false, it is identical to
// RuntimeFiles(false)[0].Content; when includeHTTP is true, it contains both
// core runtime and HTTP host server definitions with merged imports.
func RuntimeSource(includeHTTP bool) []byte {
	if !includeHTTP {
		return formatRuntimeGo("shr_runtime.go", buildCoreRuntimeRaw())
	}
	return formatRuntimeGo("shr_runtime.go", buildCombinedRuntimeRaw())
}

func formatRuntimeGo(name, raw string) []byte {
	normalized := strings.ReplaceAll(raw, "\r\n", "\n")
	formatted, err := format.Source([]byte(normalized))
	if err != nil {
		panic(fmt.Sprintf("codegen: invalid generated runtime source %s: %v", name, err))
	}
	out := strings.ReplaceAll(string(formatted), "\r\n", "\n")
	return []byte(out)
}

var coreRuntimeImports = []string{
	`"bufio"`,
	`"bytes"`,
	`"cmp"`,
	`"context"`,
	`cryptorand "crypto/rand"`,
	`"encoding/binary"`,
	`"errors"`,
	`"fmt"`,
	`"io"`,
	`"math"`,
	`"net"`,
	`"os"`,
	`"path/filepath"`,
	`"strconv"`,
	`"strings"`,
	`"sync"`,
	`"sync/atomic"`,
	`"time"`,
	`"unicode/utf8"`,
}

var httpRuntimeImports = []string{
	`"context"`,
	`"errors"`,
	`"io"`,
	`"maps"`,
	`"net"`,
	`"net/http"`,
	`"slices"`,
	`"strings"`,
	`"sync"`,
	`"time"`,
}

func buildImportBlock(imports []string) string {
	sorted := make([]string, len(imports))
	copy(sorted, imports)
	slices.Sort(sorted)
	sorted = slices.Compact(sorted)
	var b strings.Builder
	b.WriteString("package main\n\nimport (\n")
	for _, imp := range sorted {
		b.WriteByte('\t')
		b.WriteString(imp)
		b.WriteByte('\n')
	}
	b.WriteString(")\n\n")
	return b.String()
}

func buildCoreRuntimeRaw() string {
	return buildImportBlock(coreRuntimeImports) + coreRuntimeBody
}

func buildHTTPRuntimeRaw() string {
	return buildImportBlock(httpRuntimeImports) + httpRuntimeBody
}

func buildCombinedRuntimeRaw() string {
	merged := make([]string, 0, len(coreRuntimeImports)+len(httpRuntimeImports))
	merged = append(merged, coreRuntimeImports...)
	merged = append(merged, httpRuntimeImports...)
	return buildImportBlock(merged) + coreRuntimeBody + "\n" + httpRuntimeBody
}

const coreRuntimeBody = `
// -----------------------------------------------------------------------------
// Trap Codes, Spans, Traps & Execution Context
// -----------------------------------------------------------------------------

const (
	shrTrapOverflow        = "SHR-TRAP-OVERFLOW"
	shrTrapDivZero         = "SHR-TRAP-DIVZERO"
	shrTrapBounds          = "SHR-TRAP-BOUNDS"
	shrTrapContract        = "SHR-TRAP-CONTRACT"
	shrTrapUnhandledEffect = "SHR-TRAP-UNHANDLED-EFFECT"
	shrTrapCancelled       = "SHR-TRAP-CANCELLED"
	shrTrapStepLimit       = "SHR-TRAP-STEP-LIMIT"
	shrTrapStackOverflow   = "SHR-TRAP-STACK-OVERFLOW"
	shrTrapRuntime         = "SHR-TRAP-RUNTIME"

	shrMaxCallDepth    = 1024
	shrMaxListCapacity = 16 * 1024 * 1024
	shrMaxRandomBytes  = 64 * 1024 * 1024
)

type shrSpan struct {
	File string
	Line int
	Col  int
}

type shrTrapError struct {
	Code    string
	Span    shrSpan
	Message string
}

func (e *shrTrapError) Error() string {
	if e == nil {
		return "<nil trap>"
	}
	if e.Span.File != "" && e.Span.Line > 0 {
		return fmt.Sprintf("%s:%d:%d: [%s] trap: %s", e.Span.File, e.Span.Line, e.Span.Col, e.Code, e.Message)
	}
	if e.Span.Line > 0 {
		return fmt.Sprintf("%d:%d: [%s] trap: %s", e.Span.Line, e.Span.Col, e.Code, e.Message)
	}
	return fmt.Sprintf("[%s] trap: %s", e.Code, e.Message)
}

func (e *shrTrapError) withLocation(sp shrSpan) *shrTrapError {
	if e == nil {
		return nil
	}
	cp := *e
	if cp.Span.File == "" && sp.File != "" {
		cp.Span.File = sp.File
	}
	if cp.Span.Line == 0 && sp.Line > 0 {
		cp.Span.Line = sp.Line
		cp.Span.Col = sp.Col
	}
	return &cp
}

type shrTrapPanic struct {
	err *shrTrapError
}

func shrThrow(code string, sp shrSpan, msg string) {
	panic(shrTrapPanic{err: &shrTrapError{
		Code:    code,
		Span:    sp,
		Message: msg,
	}})
}

func shrThrowErr(err *shrTrapError) {
	if err == nil {
		err = &shrTrapError{Code: shrTrapRuntime, Message: "nil trap"}
	}
	panic(shrTrapPanic{err: err})
}

func shrCatchTrap(fn func()) (trap *shrTrapError) {
	defer func() {
		if r := recover(); r != nil {
			if tp, ok := r.(shrTrapPanic); ok {
				trap = tp.err
			} else {
				panic(r)
			}
		}
	}()
	fn()
	return nil
}

func shrCheckContract(cond bool, sp shrSpan, msg string) {
	if !cond {
		shrThrow(shrTrapContract, sp, msg)
	}
}

type shrCtx struct {
	ctx       context.Context
	depth     int
	steps     *atomic.Int64
	stepLimit int64
	callSpan  shrSpan
}

func shrRootCtx(ctx context.Context, stepLimit int64) shrCtx {
	if ctx == nil {
		ctx = context.Background()
	}
	return shrCtx{
		ctx:       ctx,
		depth:     0,
		steps:     &atomic.Int64{},
		stepLimit: stepLimit,
	}
}

func (c shrCtx) context() context.Context {
	if c.ctx == nil {
		return context.Background()
	}
	return c.ctx
}

func (c shrCtx) withContext(ctx context.Context) shrCtx {
	if ctx == nil {
		ctx = context.Background()
	}
	c.ctx = ctx
	return c
}

func (c shrCtx) at(sp shrSpan) shrCtx {
	c.callSpan = sp
	return c
}

func (c shrCtx) spanOr(fallback shrSpan) shrSpan {
	if c.callSpan.Line > 0 {
		return c.callSpan
	}
	return fallback
}

func (c shrCtx) enter(sp shrSpan) shrCtx {
	if c.callSpan.Line > 0 {
		sp = c.callSpan
	}
	c.callSpan = shrSpan{}
	if c.ctx != nil && c.ctx.Err() != nil {
		shrThrow(shrTrapCancelled, sp, fmt.Sprintf("execution cancelled: %v", c.ctx.Err()))
	}
	nextDepth := c.depth + 1
	if nextDepth > shrMaxCallDepth {
		shrThrow(shrTrapStackOverflow, sp, fmt.Sprintf("maximum call depth %d exceeded", shrMaxCallDepth))
	}
	c.depth = nextDepth
	return c
}

func (c shrCtx) step(sp shrSpan) {
	if c.ctx != nil && c.ctx.Err() != nil {
		shrThrow(shrTrapCancelled, sp, fmt.Sprintf("execution cancelled: %v", c.ctx.Err()))
	}
	if c.stepLimit > 0 && c.steps != nil {
		if c.steps.Add(1) > c.stepLimit {
			shrThrow(shrTrapStepLimit, sp, fmt.Sprintf("step limit %d exceeded", c.stepLimit))
		}
	}
}

func (c shrCtx) withRequestCtx(ctx context.Context) shrCtx {
	if ctx == nil {
		ctx = context.Background()
	}
	return shrCtx{
		ctx:       ctx,
		depth:     0,
		steps:     c.steps,
		stepLimit: c.stepLimit,
	}
}

// -----------------------------------------------------------------------------
// Checked Int32 / Int64 Arithmetic & IEEE-754 Float64 Helpers
// -----------------------------------------------------------------------------

func shrAddI32(a, b int32, sp shrSpan) int32 {
	sum := int64(a) + int64(b)
	if sum < math.MinInt32 || sum > math.MaxInt32 {
		shrThrow(shrTrapOverflow, sp, fmt.Sprintf("Int32 addition overflow: %d + %d", a, b))
	}
	return int32(sum)
}

func shrSubI32(a, b int32, sp shrSpan) int32 {
	diff := int64(a) - int64(b)
	if diff < math.MinInt32 || diff > math.MaxInt32 {
		shrThrow(shrTrapOverflow, sp, fmt.Sprintf("Int32 subtraction overflow: %d - %d", a, b))
	}
	return int32(diff)
}

func shrMulI32(a, b int32, sp shrSpan) int32 {
	prod := int64(a) * int64(b)
	if prod < math.MinInt32 || prod > math.MaxInt32 {
		shrThrow(shrTrapOverflow, sp, fmt.Sprintf("Int32 multiplication overflow: %d * %d", a, b))
	}
	return int32(prod)
}

func shrDivI32(a, b int32, sp shrSpan) int32 {
	if b == 0 {
		shrThrow(shrTrapDivZero, sp, fmt.Sprintf("Int32 division by zero: %d / 0", a))
	}
	if a == math.MinInt32 && b == -1 {
		shrThrow(shrTrapOverflow, sp, "Int32 division overflow: -2147483648 / -1")
	}
	return a / b
}

func shrModI32(a, b int32, sp shrSpan) int32 {
	if b == 0 {
		shrThrow(shrTrapDivZero, sp, fmt.Sprintf("Int32 remainder by zero: %d %% 0", a))
	}
	if a == math.MinInt32 && b == -1 {
		shrThrow(shrTrapOverflow, sp, "Int32 remainder overflow: -2147483648 % -1")
	}
	return a % b
}

func shrNegI32(a int32, sp shrSpan) int32 {
	if a == math.MinInt32 {
		shrThrow(shrTrapOverflow, sp, "Int32 negation overflow: -(-2147483648)")
	}
	return -a
}

func shrAddI64(a, b int64, sp shrSpan) int64 {
	if (b > 0 && a > math.MaxInt64-b) || (b < 0 && a < math.MinInt64-b) {
		shrThrow(shrTrapOverflow, sp, fmt.Sprintf("Int64 addition overflow: %d + %d", a, b))
	}
	return a + b
}

func shrSubI64(a, b int64, sp shrSpan) int64 {
	if (b < 0 && a > math.MaxInt64+b) || (b > 0 && a < math.MinInt64+b) {
		shrThrow(shrTrapOverflow, sp, fmt.Sprintf("Int64 subtraction overflow: %d - %d", a, b))
	}
	return a - b
}

func shrMulI64(a, b int64, sp shrSpan) int64 {
	if a == 0 || b == 0 {
		return 0
	}
	if (a == math.MinInt64 && b == -1) || (b == math.MinInt64 && a == -1) {
		shrThrow(shrTrapOverflow, sp, fmt.Sprintf("Int64 multiplication overflow: %d * %d", a, b))
	}
	res := a * b
	if res/b != a {
		shrThrow(shrTrapOverflow, sp, fmt.Sprintf("Int64 multiplication overflow: %d * %d", a, b))
	}
	return res
}

func shrDivI64(a, b int64, sp shrSpan) int64 {
	if b == 0 {
		shrThrow(shrTrapDivZero, sp, fmt.Sprintf("Int64 division by zero: %d / 0", a))
	}
	if a == math.MinInt64 && b == -1 {
		shrThrow(shrTrapOverflow, sp, "Int64 division overflow: -9223372036854775808 / -1")
	}
	return a / b
}

func shrModI64(a, b int64, sp shrSpan) int64 {
	if b == 0 {
		shrThrow(shrTrapDivZero, sp, fmt.Sprintf("Int64 remainder by zero: %d %% 0", a))
	}
	if a == math.MinInt64 && b == -1 {
		shrThrow(shrTrapOverflow, sp, "Int64 remainder overflow: -9223372036854775808 % -1")
	}
	return a % b
}

func shrNegI64(a int64, sp shrSpan) int64 {
	if a == math.MinInt64 {
		shrThrow(shrTrapOverflow, sp, "Int64 negation overflow: -(-9223372036854775808)")
	}
	return -a
}

func shrF64(v float64) float64 {
	return v
}

func shrNegZero() float64 {
	return math.Copysign(0, -1)
}

func shrFmtF64(v float64) string {
	return strconv.FormatFloat(v, 'g', -1, 64)
}

func shrCheckedLenI32(n int, sp shrSpan, kind string) int32 {
	if n > math.MaxInt32 {
		shrThrow(shrTrapOverflow, sp, fmt.Sprintf("%s length %d overflows Int32", kind, n))
	}
	return int32(n)
}

// -----------------------------------------------------------------------------
// String Built-ins
// -----------------------------------------------------------------------------

func shrStringLen(s string, sp shrSpan) int32 {
	return shrCheckedLenI32(len(s), sp, "String")
}

func shrStringIsEmpty(s string) bool {
	return len(s) == 0
}

func shrStringSlice(s string, r shrRangeI32, sp shrSpan) string {
	if r.start < 0 || r.end < r.start || int64(r.end) > int64(len(s)) {
		shrThrow(shrTrapBounds, sp, fmt.Sprintf("String.slice range %d..<%d out of bounds for length %d", r.start, r.end, len(s)))
	}
	return s[r.start:r.end]
}

func shrStringContains(s, sub string) bool {
	return strings.Contains(s, sub)
}

func shrStringStartsWith(s, prefix string) bool {
	return strings.HasPrefix(s, prefix)
}

func shrStringEndsWith(s, suffix string) bool {
	return strings.HasSuffix(s, suffix)
}

func shrStringTrim(s string) string {
	return strings.TrimSpace(s)
}

func shrStringSplit(s, sep string) shrList[string] {
	return shrList[string]{elems: strings.Split(s, sep)}
}

func shrStringToUpper(s string) string {
	return strings.ToUpper(s)
}

func shrStringToLower(s string) string {
	return strings.ToLower(s)
}

func shrStringToBytes(s string) shrBytes {
	if len(s) == 0 {
		return shrBytes{}
	}
	out := make([]byte, len(s))
	copy(out, s)
	return shrBytes{data: out}
}

func shrStringFromUtf8(b shrBytes) shrResult[string, string] {
	if !utf8.Valid(b.data) {
		return shrErr[string, string]("invalid UTF-8 bytes")
	}
	return shrOk[string, string](string(b.data))
}

// -----------------------------------------------------------------------------
// Universal Type Representation
// -----------------------------------------------------------------------------

type shrUnit struct{}

type shrTypeRep[T any] struct {
	eq  func(T, T) bool
	cmp func(T, T) int
	str func(T) string
}

var shrRepUnit = &shrTypeRep[shrUnit]{
	eq:  func(shrUnit, shrUnit) bool { return true },
	cmp: func(shrUnit, shrUnit) int { return 0 },
	str: func(shrUnit) string { return "()" },
}

var shrRepBool = &shrTypeRep[bool]{
	eq: func(a, b bool) bool { return a == b },
	cmp: func(a, b bool) int {
		if a == b {
			return 0
		}
		if !a {
			return -1
		}
		return 1
	},
	str: func(a bool) string {
		if a {
			return "true"
		}
		return "false"
	},
}

var shrRepI32 = &shrTypeRep[int32]{
	eq:  func(a, b int32) bool { return a == b },
	cmp: cmp.Compare[int32],
	str: func(a int32) string { return strconv.FormatInt(int64(a), 10) },
}

var shrRepI64 = &shrTypeRep[int64]{
	eq:  func(a, b int64) bool { return a == b },
	cmp: cmp.Compare[int64],
	str: func(a int64) string { return strconv.FormatInt(a, 10) },
}

var shrRepF64 = &shrTypeRep[float64]{
	eq: func(a, b float64) bool { return a == b },
	cmp: func(a, b float64) int {
		if a < b {
			return -1
		}
		if a > b {
			return 1
		}
		return 0
	},
	str: shrFmtF64,
}

var shrRepString = &shrTypeRep[string]{
	eq:  func(a, b string) bool { return a == b },
	cmp: cmp.Compare[string],
	str: func(a string) string { return a },
}

var shrRepBytes = &shrTypeRep[shrBytes]{
	eq:  func(a, b shrBytes) bool { return a.eq(b) },
	cmp: func(a, b shrBytes) int { return a.cmp(b) },
	str: func(a shrBytes) string { return a.str() },
}

var shrRepRangeI32 = &shrTypeRep[shrRangeI32]{
	eq: func(a, b shrRangeI32) bool { return a.start == b.start && a.end == b.end },
	cmp: func(a, b shrRangeI32) int {
		if c := cmp.Compare(a.start, b.start); c != 0 {
			return c
		}
		return cmp.Compare(a.end, b.end)
	},
	str: func(a shrRangeI32) string { return a.str() },
}

var shrRepRangeI64 = &shrTypeRep[shrRangeI64]{
	eq: func(a, b shrRangeI64) bool { return a.start == b.start && a.end == b.end },
	cmp: func(a, b shrRangeI64) int {
		if c := cmp.Compare(a.start, b.start); c != 0 {
			return c
		}
		return cmp.Compare(a.end, b.end)
	},
	str: func(a shrRangeI64) string { return a.str() },
}

func shrRepList[T any](elem *shrTypeRep[T]) *shrTypeRep[shrList[T]] {
	return &shrTypeRep[shrList[T]]{
		eq:  func(a, b shrList[T]) bool { return a.eq(b, elem) },
		cmp: func(a, b shrList[T]) int { return a.cmp(b, elem) },
		str: func(a shrList[T]) string { return a.str(elem) },
	}
}

func shrRepMap[K, V any](kRep *shrTypeRep[K], vRep *shrTypeRep[V]) *shrTypeRep[shrMap[K, V]] {
	return &shrTypeRep[shrMap[K, V]]{
		eq:  func(a, b shrMap[K, V]) bool { return a.eq(b, kRep, vRep) },
		cmp: func(a, b shrMap[K, V]) int { return a.cmp(b, kRep, vRep) },
		str: func(a shrMap[K, V]) string { return a.str(kRep, vRep) },
	}
}

func shrRepSet[T any](elem *shrTypeRep[T]) *shrTypeRep[shrSet[T]] {
	return &shrTypeRep[shrSet[T]]{
		eq:  func(a, b shrSet[T]) bool { return a.eq(b, elem) },
		cmp: func(a, b shrSet[T]) int { return a.cmp(b, elem) },
		str: func(a shrSet[T]) string { return a.str(elem) },
	}
}

func shrRepOption[T any](inner *shrTypeRep[T]) *shrTypeRep[shrOption[T]] {
	return &shrTypeRep[shrOption[T]]{
		eq:  func(a, b shrOption[T]) bool { return a.eq(b, inner) },
		cmp: func(a, b shrOption[T]) int { return a.cmp(b, inner) },
		str: func(a shrOption[T]) string { return a.str(inner) },
	}
}

func shrRepResult[T, E any](okRep *shrTypeRep[T], errRep *shrTypeRep[E]) *shrTypeRep[shrResult[T, E]] {
	return &shrTypeRep[shrResult[T, E]]{
		eq:  func(a, b shrResult[T, E]) bool { return a.eq(b, okRep, errRep) },
		cmp: func(a, b shrResult[T, E]) int { return a.cmp(b, okRep, errRep) },
		str: func(a shrResult[T, E]) string { return a.str(okRep, errRep) },
	}
}

func shrRepFn[F any]() *shrTypeRep[F] {
	return &shrTypeRep[F]{
		eq:  func(F, F) bool { return false },
		cmp: func(F, F) int { return 0 },
		str: func(F) string { return "<fn>" },
	}
}

func shrRepOpaque[T any](label string) *shrTypeRep[T] {
	return &shrTypeRep[T]{
		eq:  func(T, T) bool { return false },
		cmp: func(T, T) int { return 0 },
		str: func(T) string { return label },
	}
}

// -----------------------------------------------------------------------------
// MVS CoW Value Types (Backing Slices Are Never Mutated In Place)
// -----------------------------------------------------------------------------

type shrRangeI32 struct {
	start int32
	end   int32
}

func (r shrRangeI32) str() string {
	return fmt.Sprintf("%d..<%d", r.start, r.end)
}

type shrRangeI64 struct {
	start int64
	end   int64
}

func (r shrRangeI64) str() string {
	return fmt.Sprintf("%d..<%d", r.start, r.end)
}

type shrBytes struct {
	data []byte
}

func shrBytesNew() shrBytes {
	return shrBytes{}
}

func shrBytesFromList(l shrList[int32], sp shrSpan) shrBytes {
	if len(l.elems) == 0 {
		return shrBytes{}
	}
	out := make([]byte, len(l.elems))
	for i, v := range l.elems {
		if v < 0 || v > 255 {
			shrThrow(shrTrapBounds, sp, fmt.Sprintf("Bytes element value %d out of range 0..255", v))
		}
		out[i] = byte(v)
	}
	return shrBytes{data: out}
}

func (b shrBytes) len(sp shrSpan) int32 {
	return shrCheckedLenI32(len(b.data), sp, "Bytes")
}

func (b shrBytes) isEmpty() bool {
	return len(b.data) == 0
}

func (b shrBytes) get(idx int32) shrOption[int32] {
	if idx < 0 || int(idx) >= len(b.data) {
		return shrNone[int32]()
	}
	return shrSome(int32(b.data[int(idx)]))
}

func (b shrBytes) index(idx int64, sp shrSpan) int32 {
	if idx < 0 || idx >= int64(len(b.data)) {
		shrThrow(shrTrapBounds, sp, fmt.Sprintf("Bytes index %d out of bounds for length %d", idx, len(b.data)))
	}
	return int32(b.data[int(idx)])
}

func (b shrBytes) set(idx int64, val int32, sp shrSpan) shrBytes {
	if idx < 0 || idx >= int64(len(b.data)) {
		shrThrow(shrTrapBounds, sp, fmt.Sprintf("Bytes index %d out of bounds for length %d", idx, len(b.data)))
	}
	if val < 0 || val > 255 {
		shrThrow(shrTrapBounds, sp, fmt.Sprintf("Bytes element value %d out of range 0..255", val))
	}
	next := make([]byte, len(b.data))
	copy(next, b.data)
	next[int(idx)] = byte(val)
	return shrBytes{data: next}
}

func (b shrBytes) push(val int32, sp shrSpan) shrBytes {
	if val < 0 || val > 255 {
		shrThrow(shrTrapBounds, sp, fmt.Sprintf("Bytes element value %d out of range 0..255", val))
	}
	next := make([]byte, len(b.data)+1)
	copy(next, b.data)
	next[len(b.data)] = byte(val)
	return shrBytes{data: next}
}

func (b shrBytes) concat(other shrBytes) shrBytes {
	if len(b.data) == 0 && len(other.data) == 0 {
		return shrBytes{}
	}
	next := make([]byte, len(b.data)+len(other.data))
	copy(next, b.data)
	copy(next[len(b.data):], other.data)
	return shrBytes{data: next}
}

func (b shrBytes) slice(r shrRangeI32, sp shrSpan) shrBytes {
	if r.start < 0 || r.end < r.start || int64(r.end) > int64(len(b.data)) {
		shrThrow(shrTrapBounds, sp, fmt.Sprintf("Bytes.slice range %d..<%d out of bounds for length %d", r.start, r.end, len(b.data)))
	}
	out := make([]byte, r.end-r.start)
	copy(out, b.data[r.start:r.end])
	return shrBytes{data: out}
}

func (b shrBytes) compact() shrBytes {
	out := make([]byte, len(b.data))
	copy(out, b.data)
	return shrBytes{data: out}
}

func (b shrBytes) toString() shrResult[string, string] {
	return shrStringFromUtf8(b)
}

func (b shrBytes) eq(other shrBytes) bool {
	return bytes.Equal(b.data, other.data)
}

func (b shrBytes) cmp(other shrBytes) int {
	return bytes.Compare(b.data, other.data)
}

func (b shrBytes) str() string {
	var sb strings.Builder
	sb.WriteString("Bytes[")
	for i, bt := range b.data {
		if i > 0 {
			sb.WriteString(", ")
		}
		sb.WriteString(strconv.FormatUint(uint64(bt), 10))
	}
	sb.WriteByte(']')
	return sb.String()
}

type shrOption[T any] struct {
	val *T
}

func shrNone[T any]() shrOption[T] {
	return shrOption[T]{}
}

func shrSome[T any](v T) shrOption[T] {
	cp := v
	return shrOption[T]{val: &cp}
}

func (o shrOption[T]) isSome() bool {
	return o.val != nil
}

func (o shrOption[T]) isNone() bool {
	return o.val == nil
}

func (o shrOption[T]) unwrap(sp shrSpan) T {
	if o.val == nil {
		shrThrow(shrTrapRuntime, sp, "unwrap called on None")
	}
	return *o.val
}

func (o shrOption[T]) eq(other shrOption[T], inner *shrTypeRep[T]) bool {
	if o.val == nil && other.val == nil {
		return true
	}
	if o.val == nil || other.val == nil {
		return false
	}
	return inner.eq(*o.val, *other.val)
}

func (o shrOption[T]) cmp(other shrOption[T], inner *shrTypeRep[T]) int {
	if o.val == nil && other.val == nil {
		return 0
	}
	if o.val == nil {
		return -1
	}
	if other.val == nil {
		return 1
	}
	return inner.cmp(*o.val, *other.val)
}

func (o shrOption[T]) str(inner *shrTypeRep[T]) string {
	if o.val == nil {
		return "None"
	}
	return "Some(" + inner.str(*o.val) + ")"
}

type shrResult[T any, E any] struct {
	isOk bool
	ok   *T
	err  *E
}

func shrOk[T, E any](v T) shrResult[T, E] {
	cp := v
	return shrResult[T, E]{isOk: true, ok: &cp}
}

func shrErr[T, E any](e E) shrResult[T, E] {
	cp := e
	return shrResult[T, E]{isOk: false, err: &cp}
}

func (r shrResult[T, E]) okVal() T {
	if r.ok != nil {
		return *r.ok
	}
	var zero T
	return zero
}

func (r shrResult[T, E]) errVal() E {
	if r.err != nil {
		return *r.err
	}
	var zero E
	return zero
}

func (r shrResult[T, E]) eq(other shrResult[T, E], okRep *shrTypeRep[T], errRep *shrTypeRep[E]) bool {
	if r.isOk != other.isOk {
		return false
	}
	if r.isOk {
		return okRep.eq(r.okVal(), other.okVal())
	}
	return errRep.eq(r.errVal(), other.errVal())
}

func (r shrResult[T, E]) cmp(other shrResult[T, E], okRep *shrTypeRep[T], errRep *shrTypeRep[E]) int {
	if r.isOk && !other.isOk {
		return -1
	}
	if !r.isOk && other.isOk {
		return 1
	}
	if r.isOk {
		return okRep.cmp(r.okVal(), other.okVal())
	}
	return errRep.cmp(r.errVal(), other.errVal())
}

func (r shrResult[T, E]) str(okRep *shrTypeRep[T], errRep *shrTypeRep[E]) string {
	if r.isOk {
		return "Ok(" + okRep.str(r.okVal()) + ")"
	}
	return "Err(" + errRep.str(r.errVal()) + ")"
}

type shrList[T any] struct {
	elems []T
}

func shrListNew[T any]() shrList[T] {
	return shrList[T]{}
}

func shrListOf[T any](elems ...T) shrList[T] {
	if len(elems) == 0 {
		return shrList[T]{}
	}
	cp := make([]T, len(elems))
	copy(cp, elems)
	return shrList[T]{elems: cp}
}

func shrListWithCapacity[T any](capVal int32, sp shrSpan) shrList[T] {
	if capVal < 0 || int64(capVal) > shrMaxListCapacity {
		shrThrow(shrTrapBounds, sp, fmt.Sprintf("List.withCapacity capacity out of bounds: %d", capVal))
	}
	return shrList[T]{elems: make([]T, 0, int(capVal))}
}

func (l shrList[T]) len(sp shrSpan) int32 {
	return shrCheckedLenI32(len(l.elems), sp, "List")
}

func (l shrList[T]) isEmpty() bool {
	return len(l.elems) == 0
}

func (l shrList[T]) get(idx int32) shrOption[T] {
	if idx < 0 || int(idx) >= len(l.elems) {
		return shrNone[T]()
	}
	return shrSome(l.elems[int(idx)])
}

func (l shrList[T]) index(idx int64, sp shrSpan) T {
	if idx < 0 || idx >= int64(len(l.elems)) {
		shrThrow(shrTrapBounds, sp, fmt.Sprintf("List index %d out of bounds for length %d", idx, len(l.elems)))
	}
	return l.elems[int(idx)]
}

func (l shrList[T]) setIndex(idx int64, val T, sp shrSpan) shrList[T] {
	if idx < 0 || idx >= int64(len(l.elems)) {
		shrThrow(shrTrapBounds, sp, fmt.Sprintf("List index %d out of bounds for length %d", idx, len(l.elems)))
	}
	next := make([]T, len(l.elems))
	copy(next, l.elems)
	next[int(idx)] = val
	return shrList[T]{elems: next}
}

func (l shrList[T]) push(v T) shrList[T] {
	next := make([]T, len(l.elems)+1)
	copy(next, l.elems)
	next[len(l.elems)] = v
	return shrList[T]{elems: next}
}

func (l shrList[T]) pop() (shrList[T], shrOption[T]) {
	if len(l.elems) == 0 {
		return l, shrNone[T]()
	}
	last := l.elems[len(l.elems)-1]
	next := make([]T, len(l.elems)-1)
	copy(next, l.elems[:len(l.elems)-1])
	return shrList[T]{elems: next}, shrSome(last)
}

func (l shrList[T]) concat(other shrList[T]) shrList[T] {
	if len(l.elems) == 0 && len(other.elems) == 0 {
		return shrList[T]{}
	}
	next := make([]T, len(l.elems)+len(other.elems))
	copy(next, l.elems)
	copy(next[len(l.elems):], other.elems)
	return shrList[T]{elems: next}
}

func (l shrList[T]) slice(r shrRangeI32, sp shrSpan) shrList[T] {
	if r.start < 0 || r.end < r.start || int64(r.end) > int64(len(l.elems)) {
		shrThrow(shrTrapBounds, sp, fmt.Sprintf("List.slice range %d..<%d out of bounds for length %d", r.start, r.end, len(l.elems)))
	}
	out := make([]T, r.end-r.start)
	copy(out, l.elems[r.start:r.end])
	return shrList[T]{elems: out}
}

func (l shrList[T]) compact() shrList[T] {
	out := make([]T, len(l.elems))
	copy(out, l.elems)
	return shrList[T]{elems: out}
}

func (l shrList[T]) contains(v T, rep *shrTypeRep[T]) bool {
	for _, e := range l.elems {
		if rep.eq(e, v) {
			return true
		}
	}
	return false
}

func (l shrList[T]) eq(other shrList[T], rep *shrTypeRep[T]) bool {
	if len(l.elems) != len(other.elems) {
		return false
	}
	for i := range l.elems {
		if !rep.eq(l.elems[i], other.elems[i]) {
			return false
		}
	}
	return true
}

func (l shrList[T]) cmp(other shrList[T], rep *shrTypeRep[T]) int {
	minLen := len(l.elems)
	if len(other.elems) < minLen {
		minLen = len(other.elems)
	}
	for i := 0; i < minLen; i++ {
		if c := rep.cmp(l.elems[i], other.elems[i]); c != 0 {
			return c
		}
	}
	return cmp.Compare(len(l.elems), len(other.elems))
}

func (l shrList[T]) str(rep *shrTypeRep[T]) string {
	var sb strings.Builder
	sb.WriteByte('[')
	for i, e := range l.elems {
		if i > 0 {
			sb.WriteString(", ")
		}
		sb.WriteString(rep.str(e))
	}
	sb.WriteByte(']')
	return sb.String()
}

type shrMapEntry[K, V any] struct {
	key K
	val V
}

type shrMap[K, V any] struct {
	entries []shrMapEntry[K, V]
}

func shrMapNew[K, V any]() shrMap[K, V] {
	return shrMap[K, V]{}
}

func (m shrMap[K, V]) len(sp shrSpan) int32 {
	return shrCheckedLenI32(len(m.entries), sp, "Map")
}

func (m shrMap[K, V]) isEmpty() bool {
	return len(m.entries) == 0
}

func (m shrMap[K, V]) get(k K, kRep *shrTypeRep[K]) shrOption[V] {
	for _, e := range m.entries {
		if kRep.eq(e.key, k) {
			return shrSome(e.val)
		}
	}
	return shrNone[V]()
}

func (m shrMap[K, V]) containsKey(k K, kRep *shrTypeRep[K]) bool {
	for _, e := range m.entries {
		if kRep.eq(e.key, k) {
			return true
		}
	}
	return false
}

func (m shrMap[K, V]) insert(k K, v V, kRep *shrTypeRep[K]) shrMap[K, V] {
	for i := range m.entries {
		if kRep.eq(m.entries[i].key, k) {
			next := make([]shrMapEntry[K, V], len(m.entries))
			copy(next, m.entries)
			next[i].val = v
			return shrMap[K, V]{entries: next}
		}
	}
	next := make([]shrMapEntry[K, V], len(m.entries)+1)
	copy(next, m.entries)
	next[len(m.entries)] = shrMapEntry[K, V]{key: k, val: v}
	return shrMap[K, V]{entries: next}
}

func (m shrMap[K, V]) remove(k K, kRep *shrTypeRep[K]) (shrMap[K, V], shrOption[V]) {
	for i := range m.entries {
		if kRep.eq(m.entries[i].key, k) {
			removed := m.entries[i].val
			next := make([]shrMapEntry[K, V], 0, len(m.entries)-1)
			next = append(next, m.entries[:i]...)
			next = append(next, m.entries[i+1:]...)
			return shrMap[K, V]{entries: next}, shrSome(removed)
		}
	}
	return m, shrNone[V]()
}

func (m shrMap[K, V]) keys() shrList[K] {
	if len(m.entries) == 0 {
		return shrList[K]{}
	}
	out := make([]K, len(m.entries))
	for i, e := range m.entries {
		out[i] = e.key
	}
	return shrList[K]{elems: out}
}

func (m shrMap[K, V]) values() shrList[V] {
	if len(m.entries) == 0 {
		return shrList[V]{}
	}
	out := make([]V, len(m.entries))
	for i, e := range m.entries {
		out[i] = e.val
	}
	return shrList[V]{elems: out}
}

func (m shrMap[K, V]) sameEntries(other shrMap[K, V], kRep *shrTypeRep[K], vRep *shrTypeRep[V]) bool {
	if len(m.entries) != len(other.entries) {
		return false
	}
	matched := make([]bool, len(other.entries))
	for _, ea := range m.entries {
		found := false
		for j, eb := range other.entries {
			if matched[j] {
				continue
			}
			if kRep.eq(ea.key, eb.key) && vRep.eq(ea.val, eb.val) {
				matched[j] = true
				found = true
				break
			}
		}
		if !found {
			return false
		}
	}
	return true
}

func (m shrMap[K, V]) eq(other shrMap[K, V], kRep *shrTypeRep[K], vRep *shrTypeRep[V]) bool {
	if len(m.entries) != len(other.entries) {
		return false
	}
	for i := range m.entries {
		if !kRep.eq(m.entries[i].key, other.entries[i].key) || !vRep.eq(m.entries[i].val, other.entries[i].val) {
			return false
		}
	}
	return true
}

func (m shrMap[K, V]) cmp(other shrMap[K, V], kRep *shrTypeRep[K], vRep *shrTypeRep[V]) int {
	minLen := len(m.entries)
	if len(other.entries) < minLen {
		minLen = len(other.entries)
	}
	for i := 0; i < minLen; i++ {
		if ck := kRep.cmp(m.entries[i].key, other.entries[i].key); ck != 0 {
			return ck
		}
		if cv := vRep.cmp(m.entries[i].val, other.entries[i].val); cv != 0 {
			return cv
		}
	}
	return cmp.Compare(len(m.entries), len(other.entries))
}

func (m shrMap[K, V]) str(kRep *shrTypeRep[K], vRep *shrTypeRep[V]) string {
	var sb strings.Builder
	sb.WriteString("Map{")
	for i, e := range m.entries {
		if i > 0 {
			sb.WriteString(", ")
		}
		sb.WriteString(kRep.str(e.key))
		sb.WriteString(": ")
		sb.WriteString(vRep.str(e.val))
	}
	sb.WriteByte('}')
	return sb.String()
}

type shrSet[T any] struct {
	elems []T
}

func shrSetNew[T any]() shrSet[T] {
	return shrSet[T]{}
}

func (s shrSet[T]) len(sp shrSpan) int32 {
	return shrCheckedLenI32(len(s.elems), sp, "Set")
}

func (s shrSet[T]) isEmpty() bool {
	return len(s.elems) == 0
}

func (s shrSet[T]) contains(v T, rep *shrTypeRep[T]) bool {
	for _, e := range s.elems {
		if rep.eq(e, v) {
			return true
		}
	}
	return false
}

func (s shrSet[T]) insert(v T, rep *shrTypeRep[T]) shrSet[T] {
	for _, e := range s.elems {
		if rep.eq(e, v) {
			return s
		}
	}
	next := make([]T, len(s.elems)+1)
	copy(next, s.elems)
	next[len(s.elems)] = v
	return shrSet[T]{elems: next}
}

func (s shrSet[T]) remove(v T, rep *shrTypeRep[T]) (shrSet[T], bool) {
	for i, e := range s.elems {
		if rep.eq(e, v) {
			next := make([]T, 0, len(s.elems)-1)
			next = append(next, s.elems[:i]...)
			next = append(next, s.elems[i+1:]...)
			return shrSet[T]{elems: next}, true
		}
	}
	return s, false
}

func (s shrSet[T]) toList() shrList[T] {
	if len(s.elems) == 0 {
		return shrList[T]{}
	}
	out := make([]T, len(s.elems))
	copy(out, s.elems)
	return shrList[T]{elems: out}
}

func (s shrSet[T]) union(other shrSet[T], rep *shrTypeRep[T]) shrSet[T] {
	out := make([]T, len(s.elems), len(s.elems)+len(other.elems))
	copy(out, s.elems)
	res := shrSet[T]{elems: out}
	for _, e := range other.elems {
		if !res.contains(e, rep) {
			res.elems = append(res.elems, e)
		}
	}
	return res
}

func (s shrSet[T]) intersection(other shrSet[T], rep *shrTypeRep[T]) shrSet[T] {
	var out []T
	for _, e := range s.elems {
		if other.contains(e, rep) {
			out = append(out, e)
		}
	}
	return shrSet[T]{elems: out}
}

func (s shrSet[T]) difference(other shrSet[T], rep *shrTypeRep[T]) shrSet[T] {
	var out []T
	for _, e := range s.elems {
		if !other.contains(e, rep) {
			out = append(out, e)
		}
	}
	return shrSet[T]{elems: out}
}

func (s shrSet[T]) sameElements(other shrSet[T], rep *shrTypeRep[T]) bool {
	if len(s.elems) != len(other.elems) {
		return false
	}
	matched := make([]bool, len(other.elems))
	for _, ea := range s.elems {
		found := false
		for j, eb := range other.elems {
			if matched[j] {
				continue
			}
			if rep.eq(ea, eb) {
				matched[j] = true
				found = true
				break
			}
		}
		if !found {
			return false
		}
	}
	return true
}

func (s shrSet[T]) eq(other shrSet[T], rep *shrTypeRep[T]) bool {
	if len(s.elems) != len(other.elems) {
		return false
	}
	for i := range s.elems {
		if !rep.eq(s.elems[i], other.elems[i]) {
			return false
		}
	}
	return true
}

func (s shrSet[T]) cmp(other shrSet[T], rep *shrTypeRep[T]) int {
	minLen := len(s.elems)
	if len(other.elems) < minLen {
		minLen = len(other.elems)
	}
	for i := 0; i < minLen; i++ {
		if c := rep.cmp(s.elems[i], other.elems[i]); c != 0 {
			return c
		}
	}
	return cmp.Compare(len(s.elems), len(other.elems))
}

func (s shrSet[T]) str(rep *shrTypeRep[T]) string {
	var sb strings.Builder
	sb.WriteString("Set{")
	for i, e := range s.elems {
		if i > 0 {
			sb.WriteString(", ")
		}
		sb.WriteString(rep.str(e))
	}
	sb.WriteByte('}')
	return sb.String()
}

// -----------------------------------------------------------------------------
// Structured Concurrency (task scope / spawn / Covariant Task<T>)
// -----------------------------------------------------------------------------

type shrTaskHandle interface {
	shrWaitDone()
	shrTaskTrap() *shrTrapError
	shrForeignPanic() (any, bool)
}

type shrTask[T any] struct {
	done         chan struct{}
	val          T
	trap         *shrTrapError
	foreignPanic any
	hasForeign   bool

	// Non-blocking covariant widening adapter fields (zero goroutines spawned).
	waitFn func(ctx context.Context, sp shrSpan) (T, *shrTrapError, any, bool)
	base   shrTaskHandle
}

func (t *shrTask[T]) rootHandle() shrTaskHandle {
	if t == nil {
		return nil
	}
	if t.base != nil {
		return t.base
	}
	return t
}

func (t *shrTask[T]) shrWaitDone() {
	if t == nil {
		return
	}
	if t.base != nil {
		t.base.shrWaitDone()
		return
	}
	<-t.done
}

func (t *shrTask[T]) shrTaskTrap() *shrTrapError {
	if t == nil {
		return nil
	}
	if t.base != nil {
		return t.base.shrTaskTrap()
	}
	return t.trap
}

func (t *shrTask[T]) shrForeignPanic() (any, bool) {
	if t == nil {
		return nil, false
	}
	if t.base != nil {
		return t.base.shrForeignPanic()
	}
	return t.foreignPanic, t.hasForeign
}

func (t *shrTask[T]) awaitRaw(ctx context.Context, sp shrSpan) (T, *shrTrapError, any, bool) {
	var zero T
	if t == nil {
		return zero, &shrTrapError{Code: shrTrapRuntime, Span: sp, Message: "await on nil task"}, nil, false
	}
	if t.waitFn != nil {
		return t.waitFn(ctx, sp)
	}
	if ctx != nil && ctx.Done() != nil {
		select {
		case <-t.done:
		case <-ctx.Done():
			return zero, &shrTrapError{
				Code:    shrTrapCancelled,
				Span:    sp,
				Message: fmt.Sprintf("await cancelled: %v", ctx.Err()),
			}, nil, false
		}
	} else {
		<-t.done
	}
	if t.hasForeign {
		return zero, nil, t.foreignPanic, true
	}
	if t.trap != nil {
		return zero, t.trap, nil, false
	}
	return t.val, nil, nil, false
}

type shrTaskScope struct {
	ctx    context.Context
	cancel context.CancelFunc
	mu     sync.Mutex
	tasks  []shrTaskHandle
}

func (s *shrTaskScope) register(t shrTaskHandle) {
	s.mu.Lock()
	s.tasks = append(s.tasks, t)
	s.mu.Unlock()
}

func (s *shrTaskScope) snapshotTasks() []shrTaskHandle {
	s.mu.Lock()
	out := make([]shrTaskHandle, len(s.tasks))
	copy(out, s.tasks)
	s.mu.Unlock()
	return out
}

func shrSpawn[T any](c shrCtx, scope *shrTaskScope, sp shrSpan, fn func(shrCtx) T) *shrTask[T] {
	if scope == nil {
		shrThrow(shrTrapRuntime, sp, "` + "`spawn` used outside `task scope`" + `")
	}
	childCtx := shrCtx{
		ctx:       scope.ctx,
		depth:     c.depth + 1,
		steps:     c.steps,
		stepLimit: c.stepLimit,
	}
	t := &shrTask[T]{
		done: make(chan struct{}),
	}
	scope.register(t)

	go func() {
		defer close(t.done)
		defer func() {
			if r := recover(); r != nil {
				if tp, ok := r.(shrTrapPanic); ok {
					t.trap = tp.err
				} else {
					t.foreignPanic = r
					t.hasForeign = true
				}
				scope.cancel()
			}
		}()
		if childCtx.depth > shrMaxCallDepth {
			shrThrow(shrTrapStackOverflow, sp, fmt.Sprintf("maximum call depth %d exceeded", shrMaxCallDepth))
		}
		t.val = fn(childCtx)
	}()

	return t
}

func shrAwaitTask[T any](c shrCtx, t *shrTask[T], sp shrSpan) T {
	v, trap, fp, hasFP := t.awaitRaw(c.context(), sp)
	if hasFP {
		panic(fp)
	}
	if trap != nil {
		shrThrowErr(trap)
	}
	return v
}

func shrAdaptTask[S, D any](src *shrTask[S], convert func(S) D) *shrTask[D] {
	return &shrTask[D]{
		base: src.rootHandle(),
		waitFn: func(ctx context.Context, sp shrSpan) (D, *shrTrapError, any, bool) {
			v, trap, fp, hasFP := src.awaitRaw(ctx, sp)
			if hasFP || trap != nil {
				var zero D
				return zero, trap, fp, hasFP
			}
			return convert(v), nil, nil, false
		},
	}
}

func shrRunTaskScope[T, OuterRet any](
	c shrCtx,
	body func(shrCtx, *shrTaskScope) (val T, earlyRet OuterRet, hasEarlyRet bool),
) (val T, earlyRet OuterRet, hasEarlyRet bool) {
	scopeCtx, cancel := context.WithCancel(c.context())
	scope := &shrTaskScope{
		ctx:    scopeCtx,
		cancel: cancel,
	}
	bodyCtx := c.withContext(scopeCtx)

	var (
		bodyVal        T
		bodyEarly      OuterRet
		bodyHasEarly   bool
		bodyTrap       *shrTrapError
		bodyForeign    any
		hasBodyForeign bool
	)

	func() {
		defer func() {
			if r := recover(); r != nil {
				if tp, ok := r.(shrTrapPanic); ok {
					bodyTrap = tp.err
				} else {
					bodyForeign = r
					hasBodyForeign = true
				}
			}
		}()
		bodyVal, bodyEarly, bodyHasEarly = body(bodyCtx, scope)
	}()

	if hasBodyForeign || bodyTrap != nil || bodyHasEarly {
		cancel()
	}

	var (
		firstForeign         any
		hasChildForeign      bool
		firstRealChildTrap   *shrTrapError
		firstCancelChildTrap *shrTrapError
	)
	for _, t := range scope.snapshotTasks() {
		t.shrWaitDone()
		if fp, ok := t.shrForeignPanic(); ok {
			if !hasChildForeign {
				firstForeign = fp
				hasChildForeign = true
			}
			continue
		}
		if trap := t.shrTaskTrap(); trap != nil {
			if trap.Code == shrTrapCancelled {
				if firstCancelChildTrap == nil {
					firstCancelChildTrap = trap
				}
			} else if firstRealChildTrap == nil {
				firstRealChildTrap = trap
			}
		}
	}
	cancel()

	// Never swallow foreign Go panics.
	if hasBodyForeign {
		panic(bodyForeign)
	}
	if hasChildForeign {
		panic(firstForeign)
	}

	// Exact Phase 3 priority: root non-cancel trap > early return > cancel trap > body value.
	if bodyTrap != nil {
		if bodyTrap.Code == shrTrapCancelled && firstRealChildTrap != nil {
			shrThrowErr(firstRealChildTrap)
		}
		shrThrowErr(bodyTrap)
	}
	if firstRealChildTrap != nil {
		shrThrowErr(firstRealChildTrap)
	}
	if bodyHasEarly {
		var zeroVal T
		return zeroVal, bodyEarly, true
	}
	if firstCancelChildTrap != nil {
		shrThrowErr(firstCancelChildTrap)
	}
	var zeroEarly OuterRet
	return bodyVal, zeroEarly, false
}

// -----------------------------------------------------------------------------
// Host Runtime for Sheer's 6 Standard Root Effects
// (Env, Stdio, Fs, Net, Clock, Random)
// -----------------------------------------------------------------------------

func shrCheckCancelled(c shrCtx, sp shrSpan) {
	if c.ctx != nil && c.ctx.Err() != nil {
		shrThrow(shrTrapCancelled, sp, fmt.Sprintf("task cancelled: %v", c.ctx.Err()))
	}
}

type shrHostEnv struct {
	mu  sync.Mutex
	env map[string]string
}

func shrNewHostEnv() *shrHostEnv {
	return &shrHostEnv{}
}

func (h *shrHostEnv) get(_ shrCtx, _ shrSpan, name string) shrResult[string, string] {
	if h != nil {
		h.mu.Lock()
		envMap := h.env
		h.mu.Unlock()
		if envMap != nil {
			if val, ok := envMap[name]; ok {
				return shrOk[string, string](val)
			}
			return shrErr[string, string](fmt.Sprintf("environment variable %q not set", name))
		}
	}
	if val, ok := os.LookupEnv(name); ok {
		return shrOk[string, string](val)
	}
	return shrErr[string, string](fmt.Sprintf("environment variable %q not set", name))
}

type shrStdinLineResult struct {
	line string
	err  error
}

type shrHostStdio struct {
	mu          sync.Mutex
	stdout      io.Writer
	stderr      io.Writer
	stdin       io.Reader
	stdinOnce   sync.Once
	stdinLineCh chan shrStdinLineResult
}

func shrNewHostStdio() *shrHostStdio {
	return &shrHostStdio{
		stdout: os.Stdout,
		stderr: os.Stderr,
		stdin:  os.Stdin,
	}
}

func shrTrimLineEnding(line string) string {
	line = strings.TrimSuffix(line, "\n")
	line = strings.TrimSuffix(line, "\r")
	return line
}

func (h *shrHostStdio) ensureStdinReader() <-chan shrStdinLineResult {
	h.stdinOnce.Do(func() {
		r := h.stdin
		if r == nil {
			r = os.Stdin
		}
		br := bufio.NewReader(r)
		h.stdinLineCh = make(chan shrStdinLineResult)
		go func() {
			defer close(h.stdinLineCh)
			for {
				line, err := br.ReadString('\n')
				if err != nil {
					if len(line) > 0 {
						h.stdinLineCh <- shrStdinLineResult{line: shrTrimLineEnding(line)}
					}
					if !errors.Is(err, io.EOF) {
						h.stdinLineCh <- shrStdinLineResult{err: err}
					}
					return
				}
				h.stdinLineCh <- shrStdinLineResult{line: shrTrimLineEnding(line)}
			}
		}()
	})
	return h.stdinLineCh
}

func (h *shrHostStdio) println(_ shrCtx, sp shrSpan, line string) shrUnit {
	h.mu.Lock()
	w := h.stdout
	if w == nil {
		w = os.Stdout
	}
	_, err := io.WriteString(w, line+"\n")
	h.mu.Unlock()
	if err != nil {
		shrThrow(shrTrapRuntime, sp, fmt.Sprintf("Stdio.println write failed: %v", err))
	}
	return shrUnit{}
}

func (h *shrHostStdio) print(_ shrCtx, sp shrSpan, text string) shrUnit {
	h.mu.Lock()
	w := h.stdout
	if w == nil {
		w = os.Stdout
	}
	_, err := io.WriteString(w, text)
	h.mu.Unlock()
	if err != nil {
		shrThrow(shrTrapRuntime, sp, fmt.Sprintf("Stdio.print write failed: %v", err))
	}
	return shrUnit{}
}

func (h *shrHostStdio) eprintln(_ shrCtx, sp shrSpan, line string) shrUnit {
	h.mu.Lock()
	w := h.stderr
	if w == nil {
		w = os.Stderr
	}
	_, err := io.WriteString(w, line+"\n")
	h.mu.Unlock()
	if err != nil {
		shrThrow(shrTrapRuntime, sp, fmt.Sprintf("Stdio.eprintln write failed: %v", err))
	}
	return shrUnit{}
}

func (h *shrHostStdio) readLine(c shrCtx, sp shrSpan) shrResult[string, string] {
	shrCheckCancelled(c, sp)
	ch := h.ensureStdinReader()
	ctx := c.context()
	var (
		res shrStdinLineResult
		ok  bool
	)
	if ctx.Done() == nil {
		res, ok = <-ch
	} else {
		select {
		case <-ctx.Done():
			shrThrow(shrTrapCancelled, sp, "execution cancelled: "+ctx.Err().Error())
		case res, ok = <-ch:
		}
	}
	if !ok {
		if ctx.Err() != nil {
			shrThrow(shrTrapCancelled, sp, "execution cancelled: "+ctx.Err().Error())
		}
		return shrErr[string, string]("EOF")
	}
	if res.err != nil {
		if ctx.Err() != nil {
			shrThrow(shrTrapCancelled, sp, "execution cancelled: "+ctx.Err().Error())
		}
		return shrErr[string, string](res.err.Error())
	}
	return shrOk[string, string](res.line)
}

type shrHostFs struct {
	root string
}

func shrNewHostFs() *shrHostFs {
	return &shrHostFs{}
}

func (h *shrHostFs) resolvePath(p string) (string, error) {
	if h == nil || h.root == "" {
		return p, nil
	}
	rootAbs, err := filepath.Abs(h.root)
	if err != nil {
		return "", err
	}
	joined := filepath.Join(rootAbs, filepath.FromSlash(p))
	targetAbs, err := filepath.Abs(joined)
	if err != nil {
		return "", err
	}
	rel, err := filepath.Rel(rootAbs, targetAbs)
	if err != nil {
		return "", err
	}
	if rel == ".." || strings.HasPrefix(rel, ".."+string(filepath.Separator)) {
		return "", fmt.Errorf("path %q escapes root", p)
	}
	return targetAbs, nil
}

func (h *shrHostFs) readText(c shrCtx, sp shrSpan, path string) shrResult[string, string] {
	shrCheckCancelled(c, sp)
	resolved, err := h.resolvePath(path)
	if err != nil {
		return shrErr[string, string](err.Error())
	}
	data, err := os.ReadFile(resolved)
	if err != nil {
		return shrErr[string, string](err.Error())
	}
	return shrOk[string, string](string(data))
}

func (h *shrHostFs) writeText(c shrCtx, sp shrSpan, path string, content string) shrResult[shrUnit, string] {
	shrCheckCancelled(c, sp)
	resolved, err := h.resolvePath(path)
	if err != nil {
		return shrErr[shrUnit, string](err.Error())
	}
	if err := os.WriteFile(resolved, []byte(content), 0o644); err != nil {
		return shrErr[shrUnit, string](err.Error())
	}
	return shrOk[shrUnit, string](shrUnit{})
}

func (h *shrHostFs) readBytes(c shrCtx, sp shrSpan, path string) shrResult[shrBytes, string] {
	shrCheckCancelled(c, sp)
	resolved, err := h.resolvePath(path)
	if err != nil {
		return shrErr[shrBytes, string](err.Error())
	}
	data, err := os.ReadFile(resolved)
	if err != nil {
		return shrErr[shrBytes, string](err.Error())
	}
	return shrOk[shrBytes, string](shrBytes{data: data})
}

func (h *shrHostFs) writeBytes(c shrCtx, sp shrSpan, path string, content shrBytes) shrResult[shrUnit, string] {
	shrCheckCancelled(c, sp)
	resolved, err := h.resolvePath(path)
	if err != nil {
		return shrErr[shrUnit, string](err.Error())
	}
	if err := os.WriteFile(resolved, content.data, 0o644); err != nil {
		return shrErr[shrUnit, string](err.Error())
	}
	return shrOk[shrUnit, string](shrUnit{})
}

func (h *shrHostFs) exists(c shrCtx, sp shrSpan, path string) shrResult[bool, string] {
	shrCheckCancelled(c, sp)
	resolved, err := h.resolvePath(path)
	if err != nil {
		return shrErr[bool, string](err.Error())
	}
	_, err = os.Stat(resolved)
	if err == nil {
		return shrOk[bool, string](true)
	}
	if os.IsNotExist(err) {
		return shrOk[bool, string](false)
	}
	return shrErr[bool, string](err.Error())
}

type shrHostNet struct{}

func shrNewHostNet() *shrHostNet {
	return &shrHostNet{}
}

func (h *shrHostNet) connect(c shrCtx, sp shrSpan, addr string) shrResult[shrUnit, string] {
	shrCheckCancelled(c, sp)
	dialCtx := c.context()
	var d net.Dialer
	conn, err := d.DialContext(dialCtx, "tcp", addr)
	if err != nil {
		if dialCtx.Err() != nil {
			shrThrow(shrTrapCancelled, sp, "execution cancelled: "+dialCtx.Err().Error())
		}
		return shrErr[shrUnit, string](err.Error())
	}
	_ = conn.Close()
	if dialCtx.Err() != nil {
		shrThrow(shrTrapCancelled, sp, "execution cancelled: "+dialCtx.Err().Error())
	}
	return shrOk[shrUnit, string](shrUnit{})
}

func (h *shrHostNet) send(c shrCtx, sp shrSpan, addr string, payload shrBytes) shrResult[shrBytes, string] {
	shrCheckCancelled(c, sp)
	dialCtx := c.context()
	var d net.Dialer
	conn, err := d.DialContext(dialCtx, "tcp", addr)
	if err != nil {
		if dialCtx.Err() != nil {
			shrThrow(shrTrapCancelled, sp, "execution cancelled: "+dialCtx.Err().Error())
		}
		return shrErr[shrBytes, string](err.Error())
	}
	defer conn.Close()
	if dialCtx.Done() != nil {
		stop := context.AfterFunc(dialCtx, func() {
			_ = conn.Close()
		})
		defer stop()
	}
	if deadline, ok := dialCtx.Deadline(); ok {
		_ = conn.SetDeadline(deadline)
	}
	if _, err := conn.Write(payload.data); err != nil {
		if dialCtx.Err() != nil {
			shrThrow(shrTrapCancelled, sp, "execution cancelled: "+dialCtx.Err().Error())
		}
		return shrErr[shrBytes, string](err.Error())
	}
	if tc, ok := conn.(*net.TCPConn); ok {
		_ = tc.CloseWrite()
	}
	resp, err := io.ReadAll(conn)
	if err != nil {
		if dialCtx.Err() != nil {
			shrThrow(shrTrapCancelled, sp, "execution cancelled: "+dialCtx.Err().Error())
		}
		return shrErr[shrBytes, string](err.Error())
	}
	if dialCtx.Err() != nil {
		shrThrow(shrTrapCancelled, sp, "execution cancelled: "+dialCtx.Err().Error())
	}
	return shrOk[shrBytes, string](shrBytes{data: resp})
}

type shrHostClock struct {
	nowFn func() int64
}

func shrNewHostClock() *shrHostClock {
	return &shrHostClock{}
}

func (h *shrHostClock) nowMillis(_ shrCtx, _ shrSpan) int64 {
	if h != nil && h.nowFn != nil {
		return h.nowFn()
	}
	return time.Now().UnixMilli()
}

type shrHostRandom struct{}

func shrNewHostRandom() *shrHostRandom {
	return &shrHostRandom{}
}

func (h *shrHostRandom) nextInt32(_ shrCtx, sp shrSpan) int32 {
	var buf [4]byte
	if _, err := io.ReadFull(cryptorand.Reader, buf[:]); err != nil {
		shrThrow(shrTrapRuntime, sp, fmt.Sprintf("Random.nextInt32 failed: %v", err))
	}
	return int32(binary.LittleEndian.Uint32(buf[:]))
}

func (h *shrHostRandom) nextInt64(_ shrCtx, sp shrSpan) int64 {
	var buf [8]byte
	if _, err := io.ReadFull(cryptorand.Reader, buf[:]); err != nil {
		shrThrow(shrTrapRuntime, sp, fmt.Sprintf("Random.nextInt64 failed: %v", err))
	}
	return int64(binary.LittleEndian.Uint64(buf[:]))
}

func (h *shrHostRandom) nextBytes(_ shrCtx, sp shrSpan, length int32) shrBytes {
	if length < 0 {
		shrThrow(shrTrapBounds, sp, fmt.Sprintf("Random.nextBytes negative length: %d", length))
	}
	if length > shrMaxRandomBytes {
		shrThrow(shrTrapBounds, sp, fmt.Sprintf("Random.nextBytes requested byte count %d exceeds safe limit %d", length, shrMaxRandomBytes))
	}
	out := make([]byte, int(length))
	if len(out) > 0 {
		if _, err := io.ReadFull(cryptorand.Reader, out); err != nil {
			shrThrow(shrTrapRuntime, sp, fmt.Sprintf("Random.nextBytes failed: %v", err))
		}
	}
	return shrBytes{data: out}
}
`

const httpRuntimeBody = `
// -----------------------------------------------------------------------------
// Standard HTTP Server Adapter (std.net.http.HttpServer)
// -----------------------------------------------------------------------------

type shrHttpRequest struct {
	Method  string
	Path    string
	Body    string
	Headers shrMap[string, string]
}

type shrHttpResponse struct {
	Status      int32
	ContentType string
	Body        string
}

type shrHostHttpServer struct {
	onListen func(addr string)
}

var shrRepHttpRequest = &shrTypeRep[shrHttpRequest]{
	eq: func(a, b shrHttpRequest) bool {
		return a.Method == b.Method && a.Path == b.Path && a.Body == b.Body && a.Headers.eq(b.Headers, shrRepString, shrRepString)
	},
	cmp: func(shrHttpRequest, shrHttpRequest) int { return 0 },
	str: func(a shrHttpRequest) string {
		return "HttpRequest { method: " + a.Method + ", path: " + a.Path + ", body: " + a.Body + ", headers: " + a.Headers.str(shrRepString, shrRepString) + " }"
	},
}

var shrRepHttpResponse = &shrTypeRep[shrHttpResponse]{
	eq: func(a, b shrHttpResponse) bool {
		return a.Status == b.Status && a.ContentType == b.ContentType && a.Body == b.Body
	},
	cmp: func(a, b shrHttpResponse) int {
		if c := shrRepI32.cmp(a.Status, b.Status); c != 0 {
			return c
		}
		if c := shrRepString.cmp(a.ContentType, b.ContentType); c != 0 {
			return c
		}
		return shrRepString.cmp(a.Body, b.Body)
	},
	str: func(a shrHttpResponse) string {
		return "HttpResponse { status: " + shrRepI32.str(a.Status) + ", contentType: " + a.ContentType + ", body: " + a.Body + " }"
	},
}

var shrRepHttpServer = &shrTypeRep[*shrHostHttpServer]{
	eq:  func(*shrHostHttpServer, *shrHostHttpServer) bool { return true },
	cmp: func(*shrHostHttpServer, *shrHostHttpServer) int { return 0 },
	str: func(*shrHostHttpServer) string { return "HttpServer {  }" },
}

func shrNewHostHttpServer() *shrHostHttpServer {
	return &shrHostHttpServer{}
}

func (h *shrHostHttpServer) listen(
	c shrCtx,
	sp shrSpan,
	addr string,
	handler func(shrCtx, shrHttpRequest) shrHttpResponse,
) shrResult[shrUnit, string] {
	shrCheckCancelled(c, sp)
	if handler == nil {
		shrThrow(shrTrapRuntime, sp, "Http.listen callback is nil")
	}

	ln, err := net.Listen("tcp", addr)
	if err != nil {
		return shrErr[shrUnit, string](err.Error())
	}
	defer ln.Close()

	if h != nil && h.onListen != nil {
		h.onListen(ln.Addr().String())
	}

	baseCtx := c.context()

	var (
		handlerMu      sync.Mutex
		handlersClosed bool
		handlerWG      sync.WaitGroup
	)

	srv := &http.Server{
		BaseContext: func(net.Listener) context.Context {
			return baseCtx
		},
		Handler: http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			handlerMu.Lock()
			if handlersClosed || r.Context().Err() != nil {
				handlerMu.Unlock()
				http.Error(w, "service shutting down", http.StatusServiceUnavailable)
				return
			}
			handlerWG.Add(1)
			handlerMu.Unlock()
			defer handlerWG.Done()

			bodyBytes, _ := io.ReadAll(r.Body)
			_ = r.Body.Close()

			handlerMu.Lock()
			closing := handlersClosed || r.Context().Err() != nil
			handlerMu.Unlock()
			if closing {
				http.Error(w, "service shutting down", http.StatusServiceUnavailable)
				return
			}

			headers := shrMapNew[string, string]()
			for _, k := range slices.Sorted(maps.Keys(r.Header)) {
				headers = headers.insert(k, strings.Join(r.Header[k], ", "), shrRepString)
			}
			req := shrHttpRequest{
				Method:  r.Method,
				Path:    r.URL.Path,
				Body:    string(bodyBytes),
				Headers: headers,
			}

			reqCtx := c.withRequestCtx(r.Context())
			var resp shrHttpResponse
			var trap *shrTrapError
			func() {
				defer func() {
					if rec := recover(); rec != nil {
						if tp, ok := rec.(shrTrapPanic); ok {
							trap = tp.err
						} else {
							panic(rec)
						}
					}
				}()
				resp = handler(reqCtx, req)
			}()
			if trap != nil {
				http.Error(w, trap.Error(), http.StatusInternalServerError)
				return
			}

			if resp.ContentType != "" {
				w.Header().Set("Content-Type", resp.ContentType)
			}
			status := int(resp.Status)
			if status < 100 || status > 599 {
				status = http.StatusInternalServerError
			}
			w.WriteHeader(status)
			_, _ = io.WriteString(w, resp.Body)
		}),
	}

	serveDone := make(chan struct{})
	shutdownDone := make(chan struct{})
	if baseCtx.Done() != nil {
		go func() {
			defer close(shutdownDone)
			select {
			case <-baseCtx.Done():
				handlerMu.Lock()
				handlersClosed = true
				handlerMu.Unlock()
				shutCtx, cancel := context.WithTimeout(context.Background(), 5*time.Second)
				defer cancel()
				if err := srv.Shutdown(shutCtx); err != nil {
					_ = srv.Close()
				}
			case <-serveDone:
			}
		}()
	} else {
		close(shutdownDone)
	}

	serveErr := srv.Serve(ln)
	close(serveDone)
	<-shutdownDone
	handlerMu.Lock()
	handlersClosed = true
	handlerMu.Unlock()
	handlerWG.Wait()

	if serveErr == nil || errors.Is(serveErr, http.ErrServerClosed) {
		return shrOk[shrUnit, string](shrUnit{})
	}
	return shrErr[shrUnit, string](serveErr.Error())
}
`
