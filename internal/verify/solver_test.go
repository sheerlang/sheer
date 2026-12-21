package verify

import (
	"context"
	"math"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/sheerlang/sheer/internal/interp"
	"github.com/sheerlang/sheer/internal/sir"
)

func TestBuildSolverArgs(t *testing.T) {
	z3Args, err := BuildSolverArgs(SolverConfig{
		Kind:      SolverZ3,
		VCTimeout: 2500 * time.Millisecond,
	})
	if err != nil {
		t.Fatalf("BuildSolverArgs(z3) failed: %v", err)
	}
	wantZ3 := []string{"-in", "-smt2", "-t:2500"}
	if !slices.Equal(z3Args, wantZ3) {
		t.Fatalf("unexpected Z3 args: got %v, want %v", z3Args, wantZ3)
	}

	cvc5Args, err := BuildSolverArgs(SolverConfig{
		Kind:      SolverCVC5,
		VCTimeout: 3 * time.Second,
	})
	if err != nil {
		t.Fatalf("BuildSolverArgs(cvc5) failed: %v", err)
	}
	wantCVC5 := []string{
		"--lang", "smt2",
		"--incremental",
		"--produce-models",
		"--strings-exp",
		"--dt-nested-rec",
		"--tlimit-per=3000",
	}
	if !slices.Equal(cvc5Args, wantCVC5) {
		t.Fatalf("unexpected cvc5 args: got %v, want %v", cvc5Args, wantCVC5)
	}

	if _, err := BuildSolverArgs(SolverConfig{Kind: SolverKind("unknown_solver")}); ErrorStatus(err) != StatusToolUnavailable {
		t.Fatalf("expected StatusToolUnavailable for unknown solver, got %v (%v)", ErrorStatus(err), err)
	}
}

func TestOpenSessionMissingBinaryReturnsToolUnavailable(t *testing.T) {
	missingPath := filepath.Join(t.TempDir(), "nonexistent_z3_binary_xyz")
	sess, err := OpenSession(context.Background(), SolverConfig{
		Kind:      SolverZ3,
		Path:      missingPath,
		VCTimeout: 2 * time.Second,
	}, nil)
	if sess != nil {
		_ = sess.Close()
		t.Fatalf("expected nil session for missing binary")
	}
	if ErrorStatus(err) != StatusToolUnavailable {
		t.Fatalf("expected StatusToolUnavailable, got %v (err=%v)", ErrorStatus(err), err)
	}
}

func requireZ3Config(t *testing.T, timeout time.Duration) SolverConfig {
	t.Helper()
	cfg := SolverConfig{
		Kind:      SolverZ3,
		VCTimeout: timeout,
	}
	if _, err := ResolveSolverPath(cfg); err != nil {
		t.Fatalf("Z3 binary is required for solver session tests: %v", err)
	}
	return cfg
}

func TestZ3SessionHandshakePushPopAndGetValue(t *testing.T) {
	ctx := context.Background()
	cfg := requireZ3Config(t, 5*time.Second)

	preamble := []string{
		`(declare-datatypes ((ShrUnit 0)) (((mk_unit))))`,
		`(define-fun shr_in_i32 ((x Int)) Bool (and (<= (- 2147483648) x) (<= x 2147483647)))`,
	}

	sess, err := OpenSession(ctx, cfg, preamble)
	if err != nil {
		t.Fatalf("OpenSession failed: %v", err)
	}
	defer func() { _ = sess.Close() }()

	// Query 1: valid UNSAT proof using preamble helper.
	q1 := sess.CheckQuery(ctx, `
		(declare-const x Int)
		(assert (shr_in_i32 x))
		(assert (> x 2147483647))
	`, nil)
	if q1.Status != StatusVerified || q1.RawResult != "unsat" {
		t.Fatalf("Query 1 expected StatusVerified/unsat, got %+v", q1)
	}

	// Query 2: SAT query with get-value (also verifies `x` from Query 1 was popped cleanly).
	q2 := sess.CheckQuery(ctx, `
		(declare-const x Int)
		(declare-const s String)
		(declare-const f Float64)
		(assert (= x (- 17)))
		(assert (= s "hi\u{0a}there"))
		(assert (fp.isNaN f))
	`, []string{"x", "s", "f"})
	if q2.Status != StatusRefuted || q2.RawResult != "sat" {
		t.Fatalf("Query 2 expected StatusRefuted/sat, got %+v", q2)
	}
	if len(q2.Values) != 3 {
		t.Fatalf("expected 3 witness values, got %d (%v)", len(q2.Values), q2.Values)
	}

	vx, ok := DecodeSMTValue(q2.Values["x"], sir.TypeInt32, nil)
	if !ok || vx != interp.Int32Val(-17) {
		t.Fatalf("unexpected decoded x: (%#v, %v)", vx, ok)
	}
	vs, ok := DecodeSMTValue(q2.Values["s"], sir.TypeString, nil)
	if !ok || vs != interp.StringVal("hi\nthere") {
		t.Fatalf("unexpected decoded s: (%#v, %v)", vs, ok)
	}
	vf, ok := DecodeSMTValue(q2.Values["f"], sir.TypeFloat64, nil)
	if !ok || !math.IsNaN(float64(vf.(interp.Float64Val))) {
		t.Fatalf("unexpected decoded f: (%#v, %v)", vf, ok)
	}

	// Query 3: Verify -0.0 round-trip via Z3 model decoding.
	q3 := sess.CheckQuery(ctx, `
		(declare-const z Float64)
		(assert (fp.isZero z))
		(assert (fp.isNegative z))
	`, []string{"z"})
	if q3.Status != StatusRefuted {
		t.Fatalf("Query 3 expected StatusRefuted, got %+v", q3)
	}
	vz, ok := DecodeSMTValue(q3.Values["z"], sir.TypeFloat64, nil)
	if !ok {
		t.Fatalf("failed to decode -0.0 from Z3 model: %v", q3.Values["z"])
	}
	fz := float64(vz.(interp.Float64Val))
	if fz != 0 || !math.Signbit(fz) {
		t.Fatalf("expected -0.0 from Z3 model, got %v (signbit=%v)", fz, math.Signbit(fz))
	}

	if sess.RespawnCount() != 0 {
		t.Fatalf("expected 0 respawns on clean session, got %d", sess.RespawnCount())
	}

	// Double Close is safe, and subsequent queries fail closed with StatusSolverError.
	if err := sess.Close(); err != nil {
		t.Fatalf("first Close failed: %v", err)
	}
	if err := sess.Close(); err != nil {
		t.Fatalf("second Close failed: %v", err)
	}
	afterClose := sess.CheckQuery(ctx, `(assert false)`, nil)
	if afterClose.Status != StatusSolverError {
		t.Fatalf("expected StatusSolverError after Close, got %+v", afterClose)
	}
}

// TestZ3SessionP02ErrorFollowedBySatFailsClosedAndRespawns is the mandatory P0-2 regression test:
// An undeclared symbol causes Z3 to emit `(error ...)` followed by `sat` (on empty assertions).
// Session MUST return StatusSolverError (never StatusRefuted/StatusVerified) AND respawn cleanly
// so the next valid query succeeds on the same Session.
func TestZ3SessionP02ErrorFollowedBySatFailsClosedAndRespawns(t *testing.T) {
	ctx := context.Background()
	cfg := requireZ3Config(t, 5*time.Second)

	preamble := []string{
		`(define-fun shr_pos ((x Int)) Bool (> x 0))`,
	}
	sess, err := OpenSession(ctx, cfg, preamble)
	if err != nil {
		t.Fatalf("OpenSession failed: %v", err)
	}
	defer func() { _ = sess.Close() }()

	// Undeclared symbol: Z3 prints `(error "line ... unknown constant undeclared_sym_p02")`
	// and then executes `(check-sat)` which prints `sat`!
	badRes := sess.CheckQuery(ctx, `(assert (= undeclared_sym_p02 1))`, nil)
	if badRes.Status != StatusSolverError {
		t.Fatalf("P0-2 violation: expected StatusSolverError for undeclared symbol + sat, got %+v", badRes)
	}
	if !strings.Contains(badRes.ErrorDetail, "error") {
		t.Fatalf("expected solver error detail to include error S-expr, got %q", badRes.ErrorDetail)
	}
	if sess.RespawnCount() < 1 {
		t.Fatalf("expected clean respawn after StatusSolverError, RespawnCount=%d", sess.RespawnCount())
	}

	// The respawned session MUST have replayed preamble and handle subsequent valid queries cleanly.
	goodUnsat := sess.CheckQuery(ctx, `
		(declare-const a Int)
		(assert (shr_pos a))
		(assert (<= a 0))
	`, nil)
	if goodUnsat.Status != StatusVerified || goodUnsat.RawResult != "unsat" {
		t.Fatalf("expected post-respawn valid UNSAT query to pass, got %+v", goodUnsat)
	}

	goodSat := sess.CheckQuery(ctx, `
		(declare-const b Int)
		(assert (shr_pos b))
		(assert (= b 42))
	`, []string{"b"})
	if goodSat.Status != StatusRefuted || goodSat.RawResult != "sat" {
		t.Fatalf("expected post-respawn valid SAT query to return StatusRefuted, got %+v", goodSat)
	}
	vb, ok := DecodeSMTValue(goodSat.Values["b"], sir.TypeInt32, nil)
	if !ok || vb != interp.Int32Val(42) {
		t.Fatalf("unexpected post-respawn witness b: (%#v, %v)", vb, ok)
	}
}

func TestZ3SessionBrokenPreambleReturnsSolverError(t *testing.T) {
	ctx := context.Background()
	cfg := requireZ3Config(t, 5*time.Second)

	// Phase A (`shr-probe`) succeeds, Phase B (`shr-ready`) MUST fail closed with StatusSolverError.
	sess, err := OpenSession(ctx, cfg, []string{
		`(declare-const bad_preamble_sym UndefinedSortXYZ)`,
	})
	if sess != nil {
		_ = sess.Close()
		t.Fatalf("expected nil session on broken preamble")
	}
	if ErrorStatus(err) != StatusSolverError {
		t.Fatalf("expected StatusSolverError for broken preamble, got %v (err=%v)", ErrorStatus(err), err)
	}
}

func buildFakeTimeoutSolver(t *testing.T) string {
	t.Helper()
	dir := t.TempDir()
	srcPath := filepath.Join(dir, "fake_solver.go")
	binName := "fake_solver"
	if runtime.GOOS == "windows" {
		binName += ".exe"
	}
	binPath := filepath.Join(dir, binName)

	const fakeSrc = `package main

import (
	"bufio"
	"fmt"
	"os"
	"strings"
	"time"
)

func main() {
	scanner := bufio.NewScanner(os.Stdin)
	buf := make([]byte, 0, 64*1024)
	scanner.Buffer(buf, 1024*1024)
	w := bufio.NewWriter(os.Stdout)

	hang := false
	softTimeout := false

	for scanner.Scan() {
		line := strings.TrimSpace(scanner.Text())
		switch {
		case strings.Contains(line, "(echo \"shr-probe\")"):
			_, _ = fmt.Fprintln(w, "shr-probe")
			_ = w.Flush()
		case strings.Contains(line, "(echo \"shr-ready\")"):
			_, _ = fmt.Fprintln(w, "shr-ready")
			_ = w.Flush()
		case strings.Contains(line, "(push 1)"):
			hang = false
			softTimeout = false
		case strings.Contains(line, "(= __hang 1)"):
			hang = true
		case strings.Contains(line, "(= __soft_timeout 1)"):
			softTimeout = true
		case line == "(check-sat)":
			if hang {
				time.Sleep(10 * time.Second)
				return
			}
			if softTimeout {
				_, _ = fmt.Fprintln(w, "unknown")
			} else {
				_, _ = fmt.Fprintln(w, "unsat")
			}
			_ = w.Flush()
		case line == "(get-info :reason-unknown)":
			_, _ = fmt.Fprintln(w, "(:reason-unknown \"timeout\")")
			_ = w.Flush()
		case strings.Contains(line, "(echo \"shr-vc-check\")"):
			_, _ = fmt.Fprintln(w, "shr-vc-check")
			_ = w.Flush()
		case strings.Contains(line, "(echo \"shr-vc-reason\")"):
			_, _ = fmt.Fprintln(w, "shr-vc-reason")
			_ = w.Flush()
		case strings.Contains(line, "(echo \"shr-vc-pop\")"):
			hang = false
			softTimeout = false
			_, _ = fmt.Fprintln(w, "shr-vc-pop")
			_ = w.Flush()
		}
	}
}
`
	if err := os.WriteFile(srcPath, []byte(fakeSrc), 0o600); err != nil {
		t.Fatalf("write fake_solver.go: %v", err)
	}
	cmd := exec.Command("go", "build", "-o", binPath, srcPath)
	cmd.Env = append(os.Environ(), "CGO_ENABLED=0")
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("build fake_solver failed: %v\n%s", err, string(out))
	}
	return binPath
}

func TestZ3SessionTimeoutAndCleanRespawn(t *testing.T) {
	ctx := context.Background()
	fakeBin := buildFakeTimeoutSolver(t)
	cfg := SolverConfig{
		Kind:      SolverZ3,
		Path:      fakeBin,
		VCTimeout: 100 * time.Millisecond,
	}

	sess, err := OpenSession(ctx, cfg, []string{
		`(define-fun shr_double ((x Int)) Int (* 2 x))`,
	})
	if err != nil {
		t.Fatalf("OpenSession(fake_solver) failed: %v", err)
	}
	defer func() { _ = sess.Close() }()

	// 1. Go-side hard deadline kill + process-tree termination + clean respawn.
	hangQuery := `
		(declare-const __hang Int)
		(assert (= __hang 1))
	`
	res := sess.CheckQuery(ctx, hangQuery, nil)
	if res.Status != StatusTimeout {
		t.Fatalf("expected StatusTimeout on hanging query, got %+v", res)
	}
	if sess.RespawnCount() < 1 {
		t.Fatalf("expected clean respawn after hard timeout, RespawnCount=%d", sess.RespawnCount())
	}

	// Verify the respawned session executes a subsequent valid query cleanly.
	followUp := sess.CheckQuery(ctx, `
		(declare-const x Int)
		(assert (= (shr_double x) 10))
		(assert (not (= x 5)))
	`, nil)
	if followUp.Status != StatusVerified || followUp.RawResult != "unsat" {
		t.Fatalf("expected clean post-timeout query to succeed, got %+v", followUp)
	}

	// 2. Solver-reported soft timeout (`unknown` + `:reason-unknown "timeout"`) -> StatusTimeout + clean respawn.
	respawnsBefore := sess.RespawnCount()
	softQuery := `
		(declare-const __soft_timeout Int)
		(assert (= __soft_timeout 1))
	`
	softRes := sess.CheckQuery(ctx, softQuery, nil)
	if softRes.Status != StatusTimeout {
		t.Fatalf("expected StatusTimeout on solver-reported timeout, got %+v", softRes)
	}
	if sess.RespawnCount() <= respawnsBefore {
		t.Fatalf("expected clean respawn after solver-reported timeout, before=%d after=%d", respawnsBefore, sess.RespawnCount())
	}

	followUp2 := sess.CheckQuery(ctx, `(assert false)`, nil)
	if followUp2.Status != StatusVerified || followUp2.RawResult != "unsat" {
		t.Fatalf("expected clean post-soft-timeout query to succeed, got %+v", followUp2)
	}
}
