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
	`"math/bits"`,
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

	shrMaxCallDepth     = 1024
	shrMaxListCapacity  = 16 * 1024 * 1024
	shrMaxBytesCapacity = 64 * 1024 * 1024
	shrMaxRandomBytes   = 64 * 1024 * 1024

	shrCanonNaNBits uint64 = 0x7FF8000000000000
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
// Int32 / Int64 Wrapping, Bitwise, Conversion & Float64 IEEE-754 Built-ins
// -----------------------------------------------------------------------------

func shrI32WrappingAdd(a, b int32) int32 { return int32(uint32(a) + uint32(b)) }
func shrI32WrappingSub(a, b int32) int32 { return int32(uint32(a) - uint32(b)) }
func shrI32WrappingMul(a, b int32) int32 { return int32(uint32(a) * uint32(b)) }
func shrI32ToF64(a int32) float64        { return float64(a) }
func shrI32BitAnd(a, b int32) int32      { return a & b }
func shrI32BitOr(a, b int32) int32       { return a | b }
func shrI32BitXor(a, b int32) int32      { return a ^ b }
func shrI32BitNot(a int32) int32         { return ^a }

func shrI32Shl(a, n int32, sp shrSpan) int32 {
	if n < 0 || n >= 32 {
		shrThrow(shrTrapBounds, sp, fmt.Sprintf("Int32.shl shift count %d out of bounds (must be 0..<32)", n))
	}
	return int32(uint32(a) << uint(n))
}

func shrI32ShrU(a, n int32, sp shrSpan) int32 {
	if n < 0 || n >= 32 {
		shrThrow(shrTrapBounds, sp, fmt.Sprintf("Int32.shrU shift count %d out of bounds (must be 0..<32)", n))
	}
	return int32(uint32(a) >> uint(n))
}

func shrI32ShrS(a, n int32, sp shrSpan) int32 {
	if n < 0 || n >= 32 {
		shrThrow(shrTrapBounds, sp, fmt.Sprintf("Int32.shrS shift count %d out of bounds (must be 0..<32)", n))
	}
	return a >> uint(n)
}

func shrI32Rotl(a, n int32, sp shrSpan) int32 {
	if n < 0 || n >= 32 {
		shrThrow(shrTrapBounds, sp, fmt.Sprintf("Int32.rotl shift count %d out of bounds (must be 0..<32)", n))
	}
	return int32(bits.RotateLeft32(uint32(a), int(n)))
}

func shrI32Rotr(a, n int32, sp shrSpan) int32 {
	if n < 0 || n >= 32 {
		shrThrow(shrTrapBounds, sp, fmt.Sprintf("Int32.rotr shift count %d out of bounds (must be 0..<32)", n))
	}
	return int32(bits.RotateLeft32(uint32(a), -int(n)))
}

func shrI32TruncFrom(v int64) int32 { return int32(v) }

func shrI32TryFrom(v int64) shrOption[int32] {
	if v < math.MinInt32 || v > math.MaxInt32 {
		return shrNone[int32]()
	}
	return shrSome(int32(v))
}

func shrI64WrappingAdd(a, b int64) int64 { return int64(uint64(a) + uint64(b)) }
func shrI64WrappingSub(a, b int64) int64 { return int64(uint64(a) - uint64(b)) }
func shrI64WrappingMul(a, b int64) int64 { return int64(uint64(a) * uint64(b)) }

func shrI64MulHiU(a, b int64) int64 {
	hi, _ := bits.Mul64(uint64(a), uint64(b))
	return int64(hi)
}

func shrI64ToF64(a int64) float64   { return float64(a) }
func shrI64BitAnd(a, b int64) int64 { return a & b }
func shrI64BitOr(a, b int64) int64  { return a | b }
func shrI64BitXor(a, b int64) int64 { return a ^ b }
func shrI64BitNot(a int64) int64    { return ^a }

func shrI64Shl(a int64, n int32, sp shrSpan) int64 {
	if n < 0 || n >= 64 {
		shrThrow(shrTrapBounds, sp, fmt.Sprintf("Int64.shl shift count %d out of bounds (must be 0..<64)", n))
	}
	return int64(uint64(a) << uint(n))
}

func shrI64ShrU(a int64, n int32, sp shrSpan) int64 {
	if n < 0 || n >= 64 {
		shrThrow(shrTrapBounds, sp, fmt.Sprintf("Int64.shrU shift count %d out of bounds (must be 0..<64)", n))
	}
	return int64(uint64(a) >> uint(n))
}

func shrI64ShrS(a int64, n int32, sp shrSpan) int64 {
	if n < 0 || n >= 64 {
		shrThrow(shrTrapBounds, sp, fmt.Sprintf("Int64.shrS shift count %d out of bounds (must be 0..<64)", n))
	}
	return a >> uint(n)
}

func shrI64Rotl(a int64, n int32, sp shrSpan) int64 {
	if n < 0 || n >= 64 {
		shrThrow(shrTrapBounds, sp, fmt.Sprintf("Int64.rotl shift count %d out of bounds (must be 0..<64)", n))
	}
	return int64(bits.RotateLeft64(uint64(a), int(n)))
}

func shrI64Rotr(a int64, n int32, sp shrSpan) int64 {
	if n < 0 || n >= 64 {
		shrThrow(shrTrapBounds, sp, fmt.Sprintf("Int64.rotr shift count %d out of bounds (must be 0..<64)", n))
	}
	return int64(bits.RotateLeft64(uint64(a), -int(n)))
}

func shrI64FromI32(v int32) int64         { return int64(v) }
func shrI64FromI32Unsigned(v int32) int64 { return int64(uint32(v)) }
func shrI64FromHiLo(hi, lo int32) int64 {
	return int64((uint64(uint32(hi)) << 32) | uint64(uint32(lo)))
}

func shrF64ToBits(f float64) int64 {
	if math.IsNaN(f) {
		return int64(shrCanonNaNBits)
	}
	return int64(math.Float64bits(f))
}

func shrF64FromBits(b int64) float64 {
	f := math.Float64frombits(uint64(b))
	if math.IsNaN(f) {
		return math.Float64frombits(shrCanonNaNBits)
	}
	return f
}

func shrF64IsNaN(f float64) bool      { return math.IsNaN(f) }
func shrF64IsInfinite(f float64) bool { return math.IsInf(f, 0) }
func shrF64IsFinite(f float64) bool   { return !math.IsNaN(f) && !math.IsInf(f, 0) }

// -----------------------------------------------------------------------------
// String Built-ins
// -----------------------------------------------------------------------------

func shrStringLen(s string, sp shrSpan) int32 {
	return shrCheckedLenI32(len(s), sp, "String")
}

func shrStringIsEmpty(s string) bool {
	return len(s) == 0
}

func shrStringByteAt(s string, idx int32, sp shrSpan) int32 {
	if idx < 0 || int64(idx) >= int64(len(s)) {
		shrThrow(shrTrapBounds, sp, fmt.Sprintf("String.byteAt index %d out of bounds for length %d", idx, len(s)))
	}
	return int32(s[int(idx)])
}

func shrStringGetByte(s string, idx int32) shrOption[int32] {
	if idx < 0 || int64(idx) >= int64(len(s)) {
		return shrNone[int32]()
	}
	return shrSome(int32(s[int(idx)]))
}

func shrIsUtf8Boundary(s string, idx int) bool {
	return idx == 0 || idx == len(s) || (s[idx]&0xC0) != 0x80
}

func shrStringSlice(s string, r shrRangeI32, sp shrSpan) string {
	if r.start < 0 || r.end < r.start || int64(r.end) > int64(len(s)) {
		shrThrow(shrTrapBounds, sp, fmt.Sprintf("String.slice range %d..<%d out of bounds for length %d", r.start, r.end, len(s)))
	}
	if !shrIsUtf8Boundary(s, int(r.start)) || !shrIsUtf8Boundary(s, int(r.end)) {
		shrThrow(shrTrapBounds, sp, fmt.Sprintf("String.slice range %d..<%d does not lie on UTF-8 scalar boundaries", r.start, r.end))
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

func shrStringIndexOf(s, sub string, sp shrSpan) shrOption[int32] {
	idx := strings.Index(s, sub)
	if idx < 0 {
		return shrNone[int32]()
	}
	return shrSome(shrCheckedLenI32(idx, sp, "String"))
}

func shrStringSplit(s, sep string, sp shrSpan) shrList[string] {
	if sep == "" {
		shrThrow(shrTrapBounds, sp, "String.split: empty separator")
	}
	parts := strings.Split(s, sep)
	if len(parts) > math.MaxInt32 {
		shrThrow(shrTrapOverflow, sp, fmt.Sprintf("String.split result length %d overflows Int32", len(parts)))
	}
	return shrListFromOwned(parts)
}

func shrStringReplace(s, oldStr, newStr string, sp shrSpan) string {
	if oldStr == "" {
		shrThrow(shrTrapBounds, sp, "String.replace: empty old substring")
	}
	return strings.ReplaceAll(s, oldStr, newStr)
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
	return shrBytesFromOwned(out)
}

func shrStringFromUtf8(b shrBytes) shrResult[string, string] {
	view := b.sliceView()
	if !utf8.Valid(view) {
		return shrErr[string, string]("invalid UTF-8 byte sequence")
	}
	return shrOk[string, string](string(view))
}

func shrSanitizeUTF8(s string) string {
	if utf8.ValidString(s) {
		return s
	}
	return strings.ToValidUTF8(s, "\uFFFD")
}

// -----------------------------------------------------------------------------
// Per-Process CSPRNG-Seeded SipHash-2-4 Hasher (Pure Go, Zero unsafe)
// -----------------------------------------------------------------------------

var (
	shrHashK0 uint64
	shrHashK1 uint64
)

func init() {
	var seed [16]byte
	if _, err := io.ReadFull(cryptorand.Reader, seed[:]); err != nil {
		panic(fmt.Sprintf("sheer runtime: failed to initialize SipHash seed: %v", err))
	}
	shrHashK0 = binary.LittleEndian.Uint64(seed[0:8])
	shrHashK1 = binary.LittleEndian.Uint64(seed[8:16])
}

type shrHasher struct {
	v0, v1, v2, v3 uint64
	tail           uint64
	ntail          uint
	total          uint64
}

func shrNewHasher() shrHasher {
	return shrHasher{
		v0: shrHashK0 ^ 0x736f6d6570736575,
		v1: shrHashK1 ^ 0x646f72616e646f6d,
		v2: shrHashK0 ^ 0x6c7967656e657261,
		v3: shrHashK1 ^ 0x7465646279746573,
	}
}

func (h *shrHasher) sipRound() {
	h.v0 += h.v1
	h.v1 = bits.RotateLeft64(h.v1, 13)
	h.v1 ^= h.v0
	h.v0 = bits.RotateLeft64(h.v0, 32)
	h.v2 += h.v3
	h.v3 = bits.RotateLeft64(h.v3, 16)
	h.v3 ^= h.v2
	h.v0 += h.v3
	h.v3 = bits.RotateLeft64(h.v3, 21)
	h.v3 ^= h.v0
	h.v2 += h.v1
	h.v1 = bits.RotateLeft64(h.v1, 17)
	h.v1 ^= h.v2
	h.v2 = bits.RotateLeft64(h.v2, 32)
}

func (h *shrHasher) block(m uint64) {
	h.v3 ^= m
	h.sipRound()
	h.sipRound()
	h.v0 ^= m
}

func (h *shrHasher) writeByte(b byte) {
	h.tail |= uint64(b) << (8 * h.ntail)
	h.ntail++
	h.total++
	if h.ntail == 8 {
		h.block(h.tail)
		h.tail = 0
		h.ntail = 0
	}
}

func (h *shrHasher) writeUint32(v uint32) {
	var buf [4]byte
	binary.LittleEndian.PutUint32(buf[:], v)
	h.writeRaw(buf[:])
}

func (h *shrHasher) writeUint64(v uint64) {
	if h.ntail == 0 {
		h.total += 8
		h.block(v)
		return
	}
	var buf [8]byte
	binary.LittleEndian.PutUint64(buf[:], v)
	h.writeRaw(buf[:])
}

func (h *shrHasher) writeRaw(p []byte) {
	h.total += uint64(len(p))
	for len(p) > 0 && h.ntail != 0 {
		h.tail |= uint64(p[0]) << (8 * h.ntail)
		h.ntail++
		p = p[1:]
		if h.ntail == 8 {
			h.block(h.tail)
			h.tail = 0
			h.ntail = 0
		}
	}
	for len(p) >= 8 {
		m := binary.LittleEndian.Uint64(p[:8])
		h.block(m)
		p = p[8:]
	}
	for _, b := range p {
		h.tail |= uint64(b) << (8 * h.ntail)
		h.ntail++
	}
}

func (h *shrHasher) writeBytes(p []byte) {
	h.writeUint64(uint64(len(p)))
	h.writeRaw(p)
}

func (h *shrHasher) writeString(s string) {
	h.writeUint64(uint64(len(s)))
	for i := 0; i < len(s); {
		if h.ntail == 0 && i+8 <= len(s) {
			m := uint64(s[i]) |
				uint64(s[i+1])<<8 |
				uint64(s[i+2])<<16 |
				uint64(s[i+3])<<24 |
				uint64(s[i+4])<<32 |
				uint64(s[i+5])<<40 |
				uint64(s[i+6])<<48 |
				uint64(s[i+7])<<56
			h.total += 8
			h.block(m)
			i += 8
			continue
		}
		h.writeByte(s[i])
		i++
	}
}

func (h *shrHasher) sum64() uint64 {
	b := h.tail | (h.total << 56)
	h.v3 ^= b
	h.sipRound()
	h.sipRound()
	h.v0 ^= b
	h.v2 ^= 0xff
	h.sipRound()
	h.sipRound()
	h.sipRound()
	h.sipRound()
	return h.v0 ^ h.v1 ^ h.v2 ^ h.v3
}

func shrHashVal[T any](v T, rep *shrTypeRep[T]) uint64 {
	h := shrNewHasher()
	rep.hash(&h, v)
	return h.sum64()
}

// -----------------------------------------------------------------------------
// Universal Type Representation
// -----------------------------------------------------------------------------

type shrUnit struct{}

type shrTypeRep[T any] struct {
	eq   func(T, T) bool
	cmp  func(T, T) int
	str  func(T) string
	hash func(*shrHasher, T)
}

var shrRepUnit = &shrTypeRep[shrUnit]{
	eq:   func(shrUnit, shrUnit) bool { return true },
	cmp:  func(shrUnit, shrUnit) int { return 0 },
	str:  func(shrUnit) string { return "()" },
	hash: func(h *shrHasher, _ shrUnit) { h.writeByte(0) },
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
	hash: func(h *shrHasher, a bool) {
		if a {
			h.writeByte(1)
		} else {
			h.writeByte(0)
		}
	},
}

var shrRepI32 = &shrTypeRep[int32]{
	eq:   func(a, b int32) bool { return a == b },
	cmp:  cmp.Compare[int32],
	str:  func(a int32) string { return strconv.FormatInt(int64(a), 10) },
	hash: func(h *shrHasher, a int32) { h.writeUint32(uint32(a)) },
}

var shrRepI64 = &shrTypeRep[int64]{
	eq:   func(a, b int64) bool { return a == b },
	cmp:  cmp.Compare[int64],
	str:  func(a int64) string { return strconv.FormatInt(a, 10) },
	hash: func(h *shrHasher, a int64) { h.writeUint64(uint64(a)) },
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
	hash: func(h *shrHasher, a float64) {
		if a == 0 {
			h.writeUint64(0)
			return
		}
		if math.IsNaN(a) {
			h.writeUint64(shrCanonNaNBits)
			return
		}
		h.writeUint64(math.Float64bits(a))
	},
}

var shrRepString = &shrTypeRep[string]{
	eq:   func(a, b string) bool { return a == b },
	cmp:  cmp.Compare[string],
	str:  func(a string) string { return a },
	hash: func(h *shrHasher, a string) { h.writeString(a) },
}

var shrRepBytes = &shrTypeRep[shrBytes]{
	eq:   func(a, b shrBytes) bool { return a.eq(b) },
	cmp:  func(a, b shrBytes) int { return a.cmp(b) },
	str:  func(a shrBytes) string { return a.str() },
	hash: func(h *shrHasher, a shrBytes) { a.hash(h) },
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
	hash: func(h *shrHasher, a shrRangeI32) {
		h.writeUint32(uint32(a.start))
		h.writeUint32(uint32(a.end))
	},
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
	hash: func(h *shrHasher, a shrRangeI64) {
		h.writeUint64(uint64(a.start))
		h.writeUint64(uint64(a.end))
	},
}

func shrRepList[T any](elem *shrTypeRep[T]) *shrTypeRep[shrList[T]] {
	return &shrTypeRep[shrList[T]]{
		eq:   func(a, b shrList[T]) bool { return a.eq(b, elem) },
		cmp:  func(a, b shrList[T]) int { return a.cmp(b, elem) },
		str:  func(a shrList[T]) string { return a.str(elem) },
		hash: func(h *shrHasher, a shrList[T]) { a.hash(h, elem) },
	}
}

func shrRepMap[K, V any](kRep *shrTypeRep[K], vRep *shrTypeRep[V]) *shrTypeRep[shrMap[K, V]] {
	return &shrTypeRep[shrMap[K, V]]{
		eq:   func(a, b shrMap[K, V]) bool { return a.eq(b, kRep, vRep) },
		cmp:  func(a, b shrMap[K, V]) int { return a.cmp(b, kRep, vRep) },
		str:  func(a shrMap[K, V]) string { return a.str(kRep, vRep) },
		hash: func(h *shrHasher, a shrMap[K, V]) { a.hash(h, kRep, vRep) },
	}
}

func shrRepMapEntry[K, V any](kRep *shrTypeRep[K], vRep *shrTypeRep[V]) *shrTypeRep[shrMapEntry[K, V]] {
	return &shrTypeRep[shrMapEntry[K, V]]{
		eq: func(a, b shrMapEntry[K, V]) bool {
			return kRep.eq(a.shrD_key, b.shrD_key) && vRep.eq(a.shrD_value, b.shrD_value)
		},
		cmp: func(a, b shrMapEntry[K, V]) int {
			if c := kRep.cmp(a.shrD_key, b.shrD_key); c != 0 {
				return c
			}
			return vRep.cmp(a.shrD_value, b.shrD_value)
		},
		str: func(a shrMapEntry[K, V]) string {
			return "MapEntry { key: " + kRep.str(a.shrD_key) + ", value: " + vRep.str(a.shrD_value) + " }"
		},
		hash: func(h *shrHasher, a shrMapEntry[K, V]) {
			kRep.hash(h, a.shrD_key)
			vRep.hash(h, a.shrD_value)
		},
	}
}

func shrRepSet[T any](elem *shrTypeRep[T]) *shrTypeRep[shrSet[T]] {
	return &shrTypeRep[shrSet[T]]{
		eq:   func(a, b shrSet[T]) bool { return a.eq(b, elem) },
		cmp:  func(a, b shrSet[T]) int { return a.cmp(b, elem) },
		str:  func(a shrSet[T]) string { return a.str(elem) },
		hash: func(h *shrHasher, a shrSet[T]) { a.hash(h, elem) },
	}
}

func shrRepOption[T any](inner *shrTypeRep[T]) *shrTypeRep[shrOption[T]] {
	return &shrTypeRep[shrOption[T]]{
		eq:   func(a, b shrOption[T]) bool { return a.eq(b, inner) },
		cmp:  func(a, b shrOption[T]) int { return a.cmp(b, inner) },
		str:  func(a shrOption[T]) string { return a.str(inner) },
		hash: func(h *shrHasher, a shrOption[T]) { a.hash(h, inner) },
	}
}

func shrRepResult[T, E any](okRep *shrTypeRep[T], errRep *shrTypeRep[E]) *shrTypeRep[shrResult[T, E]] {
	return &shrTypeRep[shrResult[T, E]]{
		eq:   func(a, b shrResult[T, E]) bool { return a.eq(b, okRep, errRep) },
		cmp:  func(a, b shrResult[T, E]) int { return a.cmp(b, okRep, errRep) },
		str:  func(a shrResult[T, E]) string { return a.str(okRep, errRep) },
		hash: func(h *shrHasher, a shrResult[T, E]) { a.hash(h, okRep, errRep) },
	}
}

func shrRepFn[F any]() *shrTypeRep[F] {
	return &shrTypeRep[F]{
		eq:   func(F, F) bool { return false },
		cmp:  func(F, F) int { return 0 },
		str:  func(F) string { return "<fn>" },
		hash: func(h *shrHasher, _ F) { h.writeByte(0) },
	}
}

func shrRepOpaque[T any](label string) *shrTypeRep[T] {
	return &shrTypeRep[T]{
		eq:   func(T, T) bool { return false },
		cmp:  func(T, T) int { return 0 },
		str:  func(T) string { return label },
		hash: func(h *shrHasher, _ T) { h.writeByte(0) },
	}
}

// -----------------------------------------------------------------------------
// MVS CoW Value Types (CAS Unique-Append Watermark CoW + Dense SipHash Tables)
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

type shrSliceBuf[T any] struct {
	claimed atomic.Int64
	data    []T
}

func shrGrowCap(curLen, needLen int) int {
	c := int64(8)
	if d := int64(curLen) * 2; d > c {
		c = d
	}
	if int64(needLen) > c {
		c = int64(needLen)
	}
	if c > math.MaxInt32 {
		c = math.MaxInt32
	}
	return int(c)
}

type shrBytes struct {
	buf *shrSliceBuf[byte]
	off int
	ln  int
}

func shrBytesNew() shrBytes {
	return shrBytes{}
}

func shrBytesFromOwned(s []byte) shrBytes {
	if len(s) == 0 {
		return shrBytes{}
	}
	b := &shrSliceBuf[byte]{data: s}
	b.claimed.Store(int64(len(s)))
	return shrBytes{buf: b, off: 0, ln: len(s)}
}

func shrBytesWithCapacity(capVal int32, sp shrSpan) shrBytes {
	if capVal < 0 || int64(capVal) > shrMaxBytesCapacity {
		shrThrow(shrTrapBounds, sp, fmt.Sprintf("Bytes.withCapacity capacity out of bounds: %d", capVal))
	}
	if capVal == 0 {
		return shrBytes{}
	}
	b := &shrSliceBuf[byte]{data: make([]byte, int(capVal))}
	return shrBytes{buf: b, off: 0, ln: 0}
}

func shrBytesFromList(l shrList[int32]) shrResult[shrBytes, string] {
	view := l.sliceView()
	if len(view) == 0 {
		return shrOk[shrBytes, string](shrBytes{})
	}
	out := make([]byte, len(view))
	for i, v := range view {
		if v < 0 || v > 255 {
			return shrErr[shrBytes, string]("byte value out of range 0..255")
		}
		out[i] = byte(v)
	}
	return shrOk[shrBytes, string](shrBytesFromOwned(out))
}

func (b shrBytes) sliceView() []byte {
	if b.buf == nil || b.ln <= 0 {
		return nil
	}
	return b.buf.data[b.off : b.off+b.ln]
}

func (b shrBytes) len(sp shrSpan) int32 {
	return shrCheckedLenI32(b.ln, sp, "Bytes")
}

func (b shrBytes) isEmpty() bool {
	return b.ln == 0
}

func (b shrBytes) get(idx int32) shrOption[int32] {
	view := b.sliceView()
	if idx < 0 || int(idx) >= len(view) {
		return shrNone[int32]()
	}
	return shrSome(int32(view[int(idx)]))
}

func (b shrBytes) byteAt(idx int32, sp shrSpan) int32 {
	view := b.sliceView()
	if idx < 0 || int64(idx) >= int64(len(view)) {
		shrThrow(shrTrapBounds, sp, fmt.Sprintf("Bytes.byteAt index %d out of bounds for length %d", idx, len(view)))
	}
	return int32(view[int(idx)])
}

func (b shrBytes) index(idx int64, sp shrSpan) int32 {
	view := b.sliceView()
	if idx < 0 || idx >= int64(len(view)) {
		shrThrow(shrTrapBounds, sp, fmt.Sprintf("Bytes index %d out of bounds for length %d", idx, len(view)))
	}
	return int32(view[int(idx)])
}

func (b shrBytes) set(idx int64, val int32, sp shrSpan) shrBytes {
	view := b.sliceView()
	if idx < 0 || idx >= int64(len(view)) {
		shrThrow(shrTrapBounds, sp, fmt.Sprintf("Bytes index %d out of bounds for length %d", idx, len(view)))
	}
	if val < 0 || val > 255 {
		shrThrow(shrTrapBounds, sp, fmt.Sprintf("Bytes element value %d out of range 0..255", val))
	}
	next := make([]byte, len(view))
	copy(next, view)
	next[int(idx)] = byte(val)
	return shrBytesFromOwned(next)
}

func (b shrBytes) push(val int32, sp shrSpan) shrBytes {
	if val < 0 || val > 255 {
		shrThrow(shrTrapBounds, sp, fmt.Sprintf("Bytes.push value %d out of range 0..255", val))
	}
	newLen64 := int64(b.ln) + 1
	if newLen64 > math.MaxInt32 {
		shrThrow(shrTrapOverflow, sp, "Bytes.push length overflows Int32")
	}
	bt := byte(val)
	end := int64(b.off) + int64(b.ln)
	newEnd := end + 1
	if b.buf != nil && newEnd <= int64(len(b.buf.data)) && b.buf.claimed.CompareAndSwap(end, newEnd) {
		b.buf.data[int(end)] = bt
		return shrBytes{buf: b.buf, off: b.off, ln: b.ln + 1}
	}
	newLen := int(newLen64)
	newCap := shrGrowCap(b.ln, newLen)
	raw := make([]byte, newCap)
	if b.buf != nil && b.ln > 0 {
		copy(raw, b.buf.data[b.off:b.off+b.ln])
	}
	raw[b.ln] = bt
	nb := &shrSliceBuf[byte]{data: raw}
	nb.claimed.Store(int64(newLen))
	return shrBytes{buf: nb, off: 0, ln: newLen}
}

func (b shrBytes) appendWithOp(other shrBytes, opName string, sp shrSpan) shrBytes {
	otherView := other.sliceView()
	addLen := len(otherView)
	if addLen == 0 {
		return b
	}
	newLen64 := int64(b.ln) + int64(addLen)
	if newLen64 > math.MaxInt32 {
		shrThrow(shrTrapOverflow, sp, fmt.Sprintf("%s length %d overflows Int32", opName, newLen64))
	}
	end := int64(b.off) + int64(b.ln)
	newEnd := end + int64(addLen)
	if b.buf != nil && newEnd <= int64(len(b.buf.data)) && b.buf.claimed.CompareAndSwap(end, newEnd) {
		copy(b.buf.data[int(end):int(newEnd)], otherView)
		return shrBytes{buf: b.buf, off: b.off, ln: b.ln + addLen}
	}
	newLen := int(newLen64)
	newCap := shrGrowCap(b.ln, newLen)
	raw := make([]byte, newCap)
	if b.buf != nil && b.ln > 0 {
		copy(raw, b.buf.data[b.off:b.off+b.ln])
	}
	copy(raw[b.ln:], otherView)
	nb := &shrSliceBuf[byte]{data: raw}
	nb.claimed.Store(int64(newLen))
	return shrBytes{buf: nb, off: 0, ln: newLen}
}

func (b shrBytes) append(other shrBytes, sp shrSpan) shrBytes {
	return b.appendWithOp(other, "Bytes.append", sp)
}

func (b shrBytes) concat(other shrBytes, sp shrSpan) shrBytes {
	return b.appendWithOp(other, "Bytes.concat", sp)
}

func (b shrBytes) slice(r shrRangeI32, sp shrSpan) shrBytes {
	if r.start < 0 || r.end < r.start || int64(r.end) > int64(b.ln) {
		shrThrow(shrTrapBounds, sp, fmt.Sprintf("Bytes.slice range %d..<%d out of bounds for length %d", r.start, r.end, b.ln))
	}
	newLen := int(r.end - r.start)
	if newLen == 0 {
		return shrBytes{}
	}
	return shrBytes{buf: b.buf, off: b.off + int(r.start), ln: newLen}
}

func (b shrBytes) compact() shrBytes {
	if b.buf == nil || b.ln == 0 {
		return shrBytes{}
	}
	out := make([]byte, b.ln)
	copy(out, b.buf.data[b.off:b.off+b.ln])
	return shrBytesFromOwned(out)
}

func (b shrBytes) toString() shrResult[string, string] {
	return shrStringFromUtf8(b)
}

func (b shrBytes) eq(other shrBytes) bool {
	return bytes.Equal(b.sliceView(), other.sliceView())
}

func (b shrBytes) cmp(other shrBytes) int {
	return bytes.Compare(b.sliceView(), other.sliceView())
}

func (b shrBytes) hash(h *shrHasher) {
	h.writeBytes(b.sliceView())
}

func (b shrBytes) str() string {
	var sb strings.Builder
	sb.WriteString("Bytes[")
	for i, bt := range b.sliceView() {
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

func (o shrOption[T]) unwrapOr(fallback T) T {
	if o.val != nil {
		return *o.val
	}
	return fallback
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

func (o shrOption[T]) hash(h *shrHasher, inner *shrTypeRep[T]) {
	if o.val == nil {
		h.writeByte(0)
		return
	}
	h.writeByte(1)
	inner.hash(h, *o.val)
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

func (r shrResult[T, E]) isErr() bool {
	return !r.isOk
}

func (r shrResult[T, E]) okOpt() shrOption[T] {
	if r.isOk {
		return shrSome(r.okVal())
	}
	return shrNone[T]()
}

func (r shrResult[T, E]) errOpt() shrOption[E] {
	if !r.isOk {
		return shrSome(r.errVal())
	}
	return shrNone[E]()
}

func (r shrResult[T, E]) unwrapOr(fallback T) T {
	if r.isOk {
		return r.okVal()
	}
	return fallback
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

func (r shrResult[T, E]) hash(h *shrHasher, okRep *shrTypeRep[T], errRep *shrTypeRep[E]) {
	if r.isOk {
		h.writeByte(1)
		okRep.hash(h, r.okVal())
		return
	}
	h.writeByte(0)
	errRep.hash(h, r.errVal())
}

func (r shrResult[T, E]) str(okRep *shrTypeRep[T], errRep *shrTypeRep[E]) string {
	if r.isOk {
		return "Ok(" + okRep.str(r.okVal()) + ")"
	}
	return "Err(" + errRep.str(r.errVal()) + ")"
}

type shrList[T any] struct {
	buf *shrSliceBuf[T]
	off int
	ln  int
}

func shrListNew[T any]() shrList[T] {
	return shrList[T]{}
}

func shrListFromOwned[T any](s []T) shrList[T] {
	if len(s) == 0 {
		return shrList[T]{}
	}
	b := &shrSliceBuf[T]{data: s}
	b.claimed.Store(int64(len(s)))
	return shrList[T]{buf: b, off: 0, ln: len(s)}
}

func shrListOf[T any](elems ...T) shrList[T] {
	if len(elems) == 0 {
		return shrList[T]{}
	}
	cp := make([]T, len(elems))
	copy(cp, elems)
	return shrListFromOwned(cp)
}

func shrListWithCapacity[T any](capVal int32, sp shrSpan) shrList[T] {
	if capVal < 0 || int64(capVal) > shrMaxListCapacity {
		shrThrow(shrTrapBounds, sp, fmt.Sprintf("List.withCapacity capacity out of bounds: %d", capVal))
	}
	if capVal == 0 {
		return shrList[T]{}
	}
	b := &shrSliceBuf[T]{data: make([]T, int(capVal))}
	return shrList[T]{buf: b, off: 0, ln: 0}
}

func (l shrList[T]) sliceView() []T {
	if l.buf == nil || l.ln <= 0 {
		return nil
	}
	return l.buf.data[l.off : l.off+l.ln]
}

func (l shrList[T]) len(sp shrSpan) int32 {
	return shrCheckedLenI32(l.ln, sp, "List")
}

func (l shrList[T]) isEmpty() bool {
	return l.ln == 0
}

func (l shrList[T]) get(idx int32) shrOption[T] {
	view := l.sliceView()
	if idx < 0 || int(idx) >= len(view) {
		return shrNone[T]()
	}
	return shrSome(view[int(idx)])
}

func (l shrList[T]) index(idx int64, sp shrSpan) T {
	view := l.sliceView()
	if idx < 0 || idx >= int64(len(view)) {
		shrThrow(shrTrapBounds, sp, fmt.Sprintf("List index %d out of bounds for length %d", idx, len(view)))
	}
	return view[int(idx)]
}

func (l shrList[T]) setIndex(idx int64, val T, sp shrSpan) shrList[T] {
	view := l.sliceView()
	if idx < 0 || idx >= int64(len(view)) {
		shrThrow(shrTrapBounds, sp, fmt.Sprintf("List index %d out of bounds for length %d", idx, len(view)))
	}
	next := make([]T, len(view))
	copy(next, view)
	next[int(idx)] = val
	return shrListFromOwned(next)
}

func (l shrList[T]) push(v T, sp shrSpan) shrList[T] {
	newLen64 := int64(l.ln) + 1
	if newLen64 > math.MaxInt32 {
		shrThrow(shrTrapOverflow, sp, "List.push length overflows Int32")
	}
	end := int64(l.off) + int64(l.ln)
	newEnd := end + 1
	if l.buf != nil && newEnd <= int64(len(l.buf.data)) && l.buf.claimed.CompareAndSwap(end, newEnd) {
		l.buf.data[int(end)] = v
		return shrList[T]{buf: l.buf, off: l.off, ln: l.ln + 1}
	}
	newLen := int(newLen64)
	newCap := shrGrowCap(l.ln, newLen)
	raw := make([]T, newCap)
	if l.buf != nil && l.ln > 0 {
		copy(raw, l.buf.data[l.off:l.off+l.ln])
	}
	raw[l.ln] = v
	nb := &shrSliceBuf[T]{data: raw}
	nb.claimed.Store(int64(newLen))
	return shrList[T]{buf: nb, off: 0, ln: newLen}
}

func (l shrList[T]) pop() (shrList[T], shrOption[T]) {
	if l.buf == nil || l.ln == 0 {
		return l, shrNone[T]()
	}
	last := l.buf.data[l.off+l.ln-1]
	if l.ln == 1 {
		return shrList[T]{}, shrSome(last)
	}
	return shrList[T]{buf: l.buf, off: l.off, ln: l.ln - 1}, shrSome(last)
}

func (l shrList[T]) appendWithOp(other shrList[T], opName string, sp shrSpan) shrList[T] {
	otherView := other.sliceView()
	addLen := len(otherView)
	if addLen == 0 {
		return l
	}
	newLen64 := int64(l.ln) + int64(addLen)
	if newLen64 > math.MaxInt32 {
		shrThrow(shrTrapOverflow, sp, fmt.Sprintf("%s length %d overflows Int32", opName, newLen64))
	}
	end := int64(l.off) + int64(l.ln)
	newEnd := end + int64(addLen)
	if l.buf != nil && newEnd <= int64(len(l.buf.data)) && l.buf.claimed.CompareAndSwap(end, newEnd) {
		copy(l.buf.data[int(end):int(newEnd)], otherView)
		return shrList[T]{buf: l.buf, off: l.off, ln: l.ln + addLen}
	}
	newLen := int(newLen64)
	newCap := shrGrowCap(l.ln, newLen)
	raw := make([]T, newCap)
	if l.buf != nil && l.ln > 0 {
		copy(raw, l.buf.data[l.off:l.off+l.ln])
	}
	copy(raw[l.ln:], otherView)
	nb := &shrSliceBuf[T]{data: raw}
	nb.claimed.Store(int64(newLen))
	return shrList[T]{buf: nb, off: 0, ln: newLen}
}

func (l shrList[T]) append(other shrList[T], sp shrSpan) shrList[T] {
	return l.appendWithOp(other, "List.append", sp)
}

func (l shrList[T]) concat(other shrList[T], sp shrSpan) shrList[T] {
	return l.appendWithOp(other, "List.concat", sp)
}

func (l shrList[T]) clear() shrList[T] {
	return shrList[T]{}
}

func (l shrList[T]) slice(r shrRangeI32, sp shrSpan) shrList[T] {
	if r.start < 0 || r.end < r.start || int64(r.end) > int64(l.ln) {
		shrThrow(shrTrapBounds, sp, fmt.Sprintf("List.slice range %d..<%d out of bounds for length %d", r.start, r.end, l.ln))
	}
	newLen := int(r.end - r.start)
	if newLen == 0 {
		return shrList[T]{}
	}
	return shrList[T]{buf: l.buf, off: l.off + int(r.start), ln: newLen}
}

func (l shrList[T]) compact() shrList[T] {
	if l.buf == nil || l.ln == 0 {
		return shrList[T]{}
	}
	out := make([]T, l.ln)
	copy(out, l.buf.data[l.off:l.off+l.ln])
	return shrListFromOwned(out)
}

func (l shrList[T]) contains(v T, rep *shrTypeRep[T]) bool {
	for _, e := range l.sliceView() {
		if rep.eq(e, v) {
			return true
		}
	}
	return false
}

func (l shrList[T]) eq(other shrList[T], rep *shrTypeRep[T]) bool {
	if l.ln != other.ln {
		return false
	}
	a := l.sliceView()
	b := other.sliceView()
	for i := range a {
		if !rep.eq(a[i], b[i]) {
			return false
		}
	}
	return true
}

func (l shrList[T]) cmp(other shrList[T], rep *shrTypeRep[T]) int {
	a := l.sliceView()
	b := other.sliceView()
	minLen := len(a)
	if len(b) < minLen {
		minLen = len(b)
	}
	for i := 0; i < minLen; i++ {
		if c := rep.cmp(a[i], b[i]); c != 0 {
			return c
		}
	}
	return cmp.Compare(len(a), len(b))
}

func (l shrList[T]) hash(h *shrHasher, rep *shrTypeRep[T]) {
	view := l.sliceView()
	h.writeUint64(uint64(len(view)))
	for _, e := range view {
		rep.hash(h, e)
	}
}

func (l shrList[T]) str(rep *shrTypeRep[T]) string {
	var sb strings.Builder
	sb.WriteByte('[')
	for i, e := range l.sliceView() {
		if i > 0 {
			sb.WriteString(", ")
		}
		sb.WriteString(rep.str(e))
	}
	sb.WriteByte(']')
	return sb.String()
}

// Prelude MapEntry<K, V> struct.
type shrMapEntry[K, V any] struct {
	shrD_key   K
	shrD_value V
}

func shrBucketCount(n int) int {
	bc := 8
	for bc*3/4 < n && bc < (1<<30) {
		bc <<= 1
	}
	return bc
}

func shrAllocBuckets(size int) []int32 {
	b := make([]int32, size)
	for i := range b {
		b[i] = -1
	}
	return b
}

func shrCloneBuckets(b []int32) []int32 {
	if len(b) == 0 {
		return nil
	}
	out := make([]int32, len(b))
	copy(out, b)
	return out
}

type shrMapSlot[K, V any] struct {
	hash uint64
	next int32
	key  K
	val  V
}

type shrMap[K, V any] struct {
	slots   []shrMapSlot[K, V]
	buckets []int32
}

func shrMapNew[K, V any]() shrMap[K, V] {
	return shrMap[K, V]{}
}

func shrRebuildMapBuckets[K, V any](slots []shrMapSlot[K, V]) []int32 {
	if len(slots) == 0 {
		return nil
	}
	bc := shrBucketCount(len(slots))
	buckets := shrAllocBuckets(bc)
	mask := uint64(bc - 1)
	for i := range slots {
		b := int(slots[i].hash & mask)
		slots[i].next = buckets[b]
		buckets[b] = int32(i)
	}
	return buckets
}

func (m shrMap[K, V]) findIndex(k K, h uint64, kRep *shrTypeRep[K]) int {
	if len(m.slots) == 0 {
		return -1
	}
	if len(m.buckets) == 0 {
		for i := range m.slots {
			if m.slots[i].hash == h && kRep.eq(m.slots[i].key, k) {
				return i
			}
		}
		return -1
	}
	mask := uint64(len(m.buckets) - 1)
	for idx := m.buckets[int(h&mask)]; idx >= 0; idx = m.slots[idx].next {
		if m.slots[idx].hash == h && kRep.eq(m.slots[idx].key, k) {
			return int(idx)
		}
	}
	return -1
}

func (m shrMap[K, V]) len(sp shrSpan) int32 {
	return shrCheckedLenI32(len(m.slots), sp, "Map")
}

func (m shrMap[K, V]) isEmpty() bool {
	return len(m.slots) == 0
}

func (m shrMap[K, V]) get(k K, kRep *shrTypeRep[K]) shrOption[V] {
	if len(m.slots) == 0 {
		return shrNone[V]()
	}
	h := shrHashVal(k, kRep)
	if idx := m.findIndex(k, h, kRep); idx >= 0 {
		return shrSome(m.slots[idx].val)
	}
	return shrNone[V]()
}

func (m shrMap[K, V]) containsKey(k K, kRep *shrTypeRep[K]) bool {
	if len(m.slots) == 0 {
		return false
	}
	h := shrHashVal(k, kRep)
	return m.findIndex(k, h, kRep) >= 0
}

func (m shrMap[K, V]) insert(k K, v V, kRep *shrTypeRep[K]) shrMap[K, V] {
	h := shrHashVal(k, kRep)
	if idx := m.findIndex(k, h, kRep); idx >= 0 {
		nextSlots := make([]shrMapSlot[K, V], len(m.slots))
		copy(nextSlots, m.slots)
		nextSlots[idx].val = v
		return shrMap[K, V]{slots: nextSlots, buckets: shrCloneBuckets(m.buckets)}
	}
	newLen := len(m.slots) + 1
	nextSlots := make([]shrMapSlot[K, V], newLen)
	copy(nextSlots, m.slots)
	newIdx := newLen - 1
	nextSlots[newIdx] = shrMapSlot[K, V]{hash: h, next: -1, key: k, val: v}
	var nextBuckets []int32
	if len(m.buckets) == 0 || newLen > (len(m.buckets)*3)/4 {
		nextBuckets = shrRebuildMapBuckets(nextSlots)
	} else {
		nextBuckets = shrCloneBuckets(m.buckets)
		mask := uint64(len(nextBuckets) - 1)
		b := int(h & mask)
		nextSlots[newIdx].next = nextBuckets[b]
		nextBuckets[b] = int32(newIdx)
	}
	return shrMap[K, V]{slots: nextSlots, buckets: nextBuckets}
}

func (m shrMap[K, V]) remove(k K, kRep *shrTypeRep[K]) (shrMap[K, V], shrOption[V]) {
	if len(m.slots) == 0 {
		return m, shrNone[V]()
	}
	h := shrHashVal(k, kRep)
	idx := m.findIndex(k, h, kRep)
	if idx < 0 {
		return m, shrNone[V]()
	}
	removed := m.slots[idx].val
	if len(m.slots) == 1 {
		return shrMap[K, V]{}, shrSome(removed)
	}
	nextSlots := make([]shrMapSlot[K, V], 0, len(m.slots)-1)
	nextSlots = append(nextSlots, m.slots[:idx]...)
	nextSlots = append(nextSlots, m.slots[idx+1:]...)
	nextBuckets := shrRebuildMapBuckets(nextSlots)
	return shrMap[K, V]{slots: nextSlots, buckets: nextBuckets}, shrSome(removed)
}

func (m shrMap[K, V]) keys() shrList[K] {
	if len(m.slots) == 0 {
		return shrList[K]{}
	}
	out := make([]K, len(m.slots))
	for i := range m.slots {
		out[i] = m.slots[i].key
	}
	return shrListFromOwned(out)
}

func (m shrMap[K, V]) values() shrList[V] {
	if len(m.slots) == 0 {
		return shrList[V]{}
	}
	out := make([]V, len(m.slots))
	for i := range m.slots {
		out[i] = m.slots[i].val
	}
	return shrListFromOwned(out)
}

func (m shrMap[K, V]) entries() shrList[shrMapEntry[K, V]] {
	if len(m.slots) == 0 {
		return shrList[shrMapEntry[K, V]]{}
	}
	out := make([]shrMapEntry[K, V], len(m.slots))
	for i := range m.slots {
		out[i] = shrMapEntry[K, V]{
			shrD_key:   m.slots[i].key,
			shrD_value: m.slots[i].val,
		}
	}
	return shrListFromOwned(out)
}

func (m shrMap[K, V]) sameEntries(other shrMap[K, V], kRep *shrTypeRep[K], vRep *shrTypeRep[V]) bool {
	if len(m.slots) != len(other.slots) {
		return false
	}
	for i := range m.slots {
		j := other.findIndex(m.slots[i].key, m.slots[i].hash, kRep)
		if j < 0 || !vRep.eq(m.slots[i].val, other.slots[j].val) {
			return false
		}
	}
	return true
}

func (m shrMap[K, V]) eq(other shrMap[K, V], kRep *shrTypeRep[K], vRep *shrTypeRep[V]) bool {
	if len(m.slots) != len(other.slots) {
		return false
	}
	for i := range m.slots {
		if !kRep.eq(m.slots[i].key, other.slots[i].key) || !vRep.eq(m.slots[i].val, other.slots[i].val) {
			return false
		}
	}
	return true
}

func (m shrMap[K, V]) cmp(other shrMap[K, V], kRep *shrTypeRep[K], vRep *shrTypeRep[V]) int {
	minLen := len(m.slots)
	if len(other.slots) < minLen {
		minLen = len(other.slots)
	}
	for i := 0; i < minLen; i++ {
		if ck := kRep.cmp(m.slots[i].key, other.slots[i].key); ck != 0 {
			return ck
		}
		if cv := vRep.cmp(m.slots[i].val, other.slots[i].val); cv != 0 {
			return cv
		}
	}
	return cmp.Compare(len(m.slots), len(other.slots))
}

func (m shrMap[K, V]) hash(h *shrHasher, kRep *shrTypeRep[K], vRep *shrTypeRep[V]) {
	h.writeUint64(uint64(len(m.slots)))
	for i := range m.slots {
		kRep.hash(h, m.slots[i].key)
		vRep.hash(h, m.slots[i].val)
	}
}

func (m shrMap[K, V]) str(kRep *shrTypeRep[K], vRep *shrTypeRep[V]) string {
	var sb strings.Builder
	sb.WriteString("Map{")
	for i := range m.slots {
		if i > 0 {
			sb.WriteString(", ")
		}
		sb.WriteString(kRep.str(m.slots[i].key))
		sb.WriteString(": ")
		sb.WriteString(vRep.str(m.slots[i].val))
	}
	sb.WriteByte('}')
	return sb.String()
}

type shrSetSlot[T any] struct {
	hash uint64
	next int32
	val  T
}

type shrSet[T any] struct {
	slots   []shrSetSlot[T]
	buckets []int32
}

func shrSetNew[T any]() shrSet[T] {
	return shrSet[T]{}
}

func shrRebuildSetBuckets[T any](slots []shrSetSlot[T]) []int32 {
	if len(slots) == 0 {
		return nil
	}
	bc := shrBucketCount(len(slots))
	buckets := shrAllocBuckets(bc)
	mask := uint64(bc - 1)
	for i := range slots {
		b := int(slots[i].hash & mask)
		slots[i].next = buckets[b]
		buckets[b] = int32(i)
	}
	return buckets
}

func (s shrSet[T]) findIndex(v T, h uint64, rep *shrTypeRep[T]) int {
	if len(s.slots) == 0 {
		return -1
	}
	if len(s.buckets) == 0 {
		for i := range s.slots {
			if s.slots[i].hash == h && rep.eq(s.slots[i].val, v) {
				return i
			}
		}
		return -1
	}
	mask := uint64(len(s.buckets) - 1)
	for idx := s.buckets[int(h&mask)]; idx >= 0; idx = s.slots[idx].next {
		if s.slots[idx].hash == h && rep.eq(s.slots[idx].val, v) {
			return int(idx)
		}
	}
	return -1
}

func (s shrSet[T]) len(sp shrSpan) int32 {
	return shrCheckedLenI32(len(s.slots), sp, "Set")
}

func (s shrSet[T]) isEmpty() bool {
	return len(s.slots) == 0
}

func (s shrSet[T]) contains(v T, rep *shrTypeRep[T]) bool {
	if len(s.slots) == 0 {
		return false
	}
	h := shrHashVal(v, rep)
	return s.findIndex(v, h, rep) >= 0
}

func (s shrSet[T]) insert(v T, rep *shrTypeRep[T]) shrSet[T] {
	h := shrHashVal(v, rep)
	if s.findIndex(v, h, rep) >= 0 {
		return s
	}
	newLen := len(s.slots) + 1
	nextSlots := make([]shrSetSlot[T], newLen)
	copy(nextSlots, s.slots)
	newIdx := newLen - 1
	nextSlots[newIdx] = shrSetSlot[T]{hash: h, next: -1, val: v}
	var nextBuckets []int32
	if len(s.buckets) == 0 || newLen > (len(s.buckets)*3)/4 {
		nextBuckets = shrRebuildSetBuckets(nextSlots)
	} else {
		nextBuckets = shrCloneBuckets(s.buckets)
		mask := uint64(len(nextBuckets) - 1)
		b := int(h & mask)
		nextSlots[newIdx].next = nextBuckets[b]
		nextBuckets[b] = int32(newIdx)
	}
	return shrSet[T]{slots: nextSlots, buckets: nextBuckets}
}

func (s shrSet[T]) remove(v T, rep *shrTypeRep[T]) (shrSet[T], bool) {
	if len(s.slots) == 0 {
		return s, false
	}
	h := shrHashVal(v, rep)
	idx := s.findIndex(v, h, rep)
	if idx < 0 {
		return s, false
	}
	if len(s.slots) == 1 {
		return shrSet[T]{}, true
	}
	nextSlots := make([]shrSetSlot[T], 0, len(s.slots)-1)
	nextSlots = append(nextSlots, s.slots[:idx]...)
	nextSlots = append(nextSlots, s.slots[idx+1:]...)
	nextBuckets := shrRebuildSetBuckets(nextSlots)
	return shrSet[T]{slots: nextSlots, buckets: nextBuckets}, true
}

func (s shrSet[T]) toList() shrList[T] {
	if len(s.slots) == 0 {
		return shrList[T]{}
	}
	out := make([]T, len(s.slots))
	for i := range s.slots {
		out[i] = s.slots[i].val
	}
	return shrListFromOwned(out)
}

func (s shrSet[T]) union(other shrSet[T], rep *shrTypeRep[T]) shrSet[T] {
	res := s
	for i := range other.slots {
		res = res.insert(other.slots[i].val, rep)
	}
	return res
}

func (s shrSet[T]) intersection(other shrSet[T], rep *shrTypeRep[T]) shrSet[T] {
	res := shrSetNew[T]()
	for i := range s.slots {
		if other.findIndex(s.slots[i].val, s.slots[i].hash, rep) >= 0 {
			res = res.insert(s.slots[i].val, rep)
		}
	}
	return res
}

func (s shrSet[T]) difference(other shrSet[T], rep *shrTypeRep[T]) shrSet[T] {
	res := shrSetNew[T]()
	for i := range s.slots {
		if other.findIndex(s.slots[i].val, s.slots[i].hash, rep) < 0 {
			res = res.insert(s.slots[i].val, rep)
		}
	}
	return res
}

func (s shrSet[T]) sameElements(other shrSet[T], rep *shrTypeRep[T]) bool {
	if len(s.slots) != len(other.slots) {
		return false
	}
	for i := range s.slots {
		if other.findIndex(s.slots[i].val, s.slots[i].hash, rep) < 0 {
			return false
		}
	}
	return true
}

func (s shrSet[T]) eq(other shrSet[T], rep *shrTypeRep[T]) bool {
	if len(s.slots) != len(other.slots) {
		return false
	}
	for i := range s.slots {
		if !rep.eq(s.slots[i].val, other.slots[i].val) {
			return false
		}
	}
	return true
}

func (s shrSet[T]) cmp(other shrSet[T], rep *shrTypeRep[T]) int {
	minLen := len(s.slots)
	if len(other.slots) < minLen {
		minLen = len(other.slots)
	}
	for i := 0; i < minLen; i++ {
		if c := rep.cmp(s.slots[i].val, other.slots[i].val); c != 0 {
			return c
		}
	}
	return cmp.Compare(len(s.slots), len(other.slots))
}

func (s shrSet[T]) hash(h *shrHasher, rep *shrTypeRep[T]) {
	h.writeUint64(uint64(len(s.slots)))
	for i := range s.slots {
		rep.hash(h, s.slots[i].val)
	}
}

func (s shrSet[T]) str(rep *shrTypeRep[T]) string {
	var sb strings.Builder
	sb.WriteString("Set{")
	for i := range s.slots {
		if i > 0 {
			sb.WriteString(", ")
		}
		sb.WriteString(rep.str(s.slots[i].val))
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
				if !utf8.ValidString(val) {
					return shrErr[string, string]("invalid UTF-8 byte sequence")
				}
				return shrOk[string, string](val)
			}
			return shrErr[string, string](fmt.Sprintf("environment variable %q not set", name))
		}
	}
	if val, ok := os.LookupEnv(name); ok {
		if !utf8.ValidString(val) {
			return shrErr[string, string]("invalid UTF-8 byte sequence")
		}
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
		return shrErr[string, string](shrSanitizeUTF8(res.err.Error()))
	}
	if !utf8.ValidString(res.line) {
		return shrErr[string, string]("invalid UTF-8 byte sequence")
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
		return shrErr[string, string](shrSanitizeUTF8(err.Error()))
	}
	data, err := os.ReadFile(resolved)
	if err != nil {
		return shrErr[string, string](shrSanitizeUTF8(err.Error()))
	}
	if !utf8.Valid(data) {
		return shrErr[string, string]("invalid UTF-8 byte sequence")
	}
	return shrOk[string, string](string(data))
}

func (h *shrHostFs) writeText(c shrCtx, sp shrSpan, path string, content string) shrResult[shrUnit, string] {
	shrCheckCancelled(c, sp)
	resolved, err := h.resolvePath(path)
	if err != nil {
		return shrErr[shrUnit, string](shrSanitizeUTF8(err.Error()))
	}
	if err := os.WriteFile(resolved, []byte(content), 0o644); err != nil {
		return shrErr[shrUnit, string](shrSanitizeUTF8(err.Error()))
	}
	return shrOk[shrUnit, string](shrUnit{})
}

func (h *shrHostFs) readBytes(c shrCtx, sp shrSpan, path string) shrResult[shrBytes, string] {
	shrCheckCancelled(c, sp)
	resolved, err := h.resolvePath(path)
	if err != nil {
		return shrErr[shrBytes, string](shrSanitizeUTF8(err.Error()))
	}
	data, err := os.ReadFile(resolved)
	if err != nil {
		return shrErr[shrBytes, string](shrSanitizeUTF8(err.Error()))
	}
	return shrOk[shrBytes, string](shrBytesFromOwned(data))
}

func (h *shrHostFs) writeBytes(c shrCtx, sp shrSpan, path string, content shrBytes) shrResult[shrUnit, string] {
	shrCheckCancelled(c, sp)
	resolved, err := h.resolvePath(path)
	if err != nil {
		return shrErr[shrUnit, string](shrSanitizeUTF8(err.Error()))
	}
	if err := os.WriteFile(resolved, content.sliceView(), 0o644); err != nil {
		return shrErr[shrUnit, string](shrSanitizeUTF8(err.Error()))
	}
	return shrOk[shrUnit, string](shrUnit{})
}

func (h *shrHostFs) exists(c shrCtx, sp shrSpan, path string) shrResult[bool, string] {
	shrCheckCancelled(c, sp)
	resolved, err := h.resolvePath(path)
	if err != nil {
		return shrErr[bool, string](shrSanitizeUTF8(err.Error()))
	}
	_, err = os.Stat(resolved)
	if err == nil {
		return shrOk[bool, string](true)
	}
	if os.IsNotExist(err) {
		return shrOk[bool, string](false)
	}
	return shrErr[bool, string](shrSanitizeUTF8(err.Error()))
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
		return shrErr[shrUnit, string](shrSanitizeUTF8(err.Error()))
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
		return shrErr[shrBytes, string](shrSanitizeUTF8(err.Error()))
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
	if _, err := conn.Write(payload.sliceView()); err != nil {
		if dialCtx.Err() != nil {
			shrThrow(shrTrapCancelled, sp, "execution cancelled: "+dialCtx.Err().Error())
		}
		return shrErr[shrBytes, string](shrSanitizeUTF8(err.Error()))
	}
	if tc, ok := conn.(*net.TCPConn); ok {
		_ = tc.CloseWrite()
	}
	resp, err := io.ReadAll(conn)
	if err != nil {
		if dialCtx.Err() != nil {
			shrThrow(shrTrapCancelled, sp, "execution cancelled: "+dialCtx.Err().Error())
		}
		return shrErr[shrBytes, string](shrSanitizeUTF8(err.Error()))
	}
	if dialCtx.Err() != nil {
		shrThrow(shrTrapCancelled, sp, "execution cancelled: "+dialCtx.Err().Error())
	}
	return shrOk[shrBytes, string](shrBytesFromOwned(resp))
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
	return shrBytesFromOwned(out)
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
	hash: func(h *shrHasher, a shrHttpRequest) {
		h.writeString(a.Method)
		h.writeString(a.Path)
		h.writeString(a.Body)
		a.Headers.hash(h, shrRepString, shrRepString)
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
	hash: func(h *shrHasher, a shrHttpResponse) {
		h.writeUint32(uint32(a.Status))
		h.writeString(a.ContentType)
		h.writeString(a.Body)
	},
}

var shrRepHttpServer = &shrTypeRep[*shrHostHttpServer]{
	eq:   func(*shrHostHttpServer, *shrHostHttpServer) bool { return true },
	cmp:  func(*shrHostHttpServer, *shrHostHttpServer) int { return 0 },
	str:  func(*shrHostHttpServer) string { return "HttpServer {  }" },
	hash: func(h *shrHasher, _ *shrHostHttpServer) { h.writeByte(0) },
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
		return shrErr[shrUnit, string](shrSanitizeUTF8(err.Error()))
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
				headers = headers.insert(shrSanitizeUTF8(k), shrSanitizeUTF8(strings.Join(r.Header[k], ", ")), shrRepString)
			}
			req := shrHttpRequest{
				Method:  shrSanitizeUTF8(r.Method),
				Path:    shrSanitizeUTF8(r.URL.Path),
				Body:    shrSanitizeUTF8(string(bodyBytes)),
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
	return shrErr[shrUnit, string](shrSanitizeUTF8(serveErr.Error()))
}
`
