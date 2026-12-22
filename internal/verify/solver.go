package verify

import (
	"bufio"
	"bytes"
	"context"
	"errors"
	"fmt"
	"io"
	"os/exec"
	"strings"
	"sync"
	"time"
)

const (
	sentinelProbe   = "shr-probe"
	sentinelReady   = "shr-ready"
	sentinelVCCheck = "shr-vc-check"
	sentinelVCModel = "shr-vc-model"
	sentinelVCPop   = "shr-vc-pop"
	sentinelReason  = "shr-vc-reason"
)

type stderrBuffer struct {
	mu  sync.Mutex
	buf bytes.Buffer
}

func (b *stderrBuffer) Write(p []byte) (int, error) {
	b.mu.Lock()
	defer b.mu.Unlock()
	return b.buf.Write(p)
}

func (b *stderrBuffer) Drain() string {
	b.mu.Lock()
	defer b.mu.Unlock()
	s := strings.TrimSpace(b.buf.String())
	b.buf.Reset()
	return s
}

type solverProcess struct {
	cmd        *exec.Cmd
	stdin      io.WriteCloser
	stdinBuf   *bufio.Writer
	stdout     io.ReadCloser
	stdoutBuf  *bufio.Reader
	stderr     io.ReadCloser
	stderrBuf  *stderrBuffer
	stderrDone chan struct{}
	killOnce   sync.Once
}

func (p *solverProcess) kill() {
	if p == nil {
		return
	}
	p.killOnce.Do(func() {
		killProcessTree(p.cmd, p.stdin, p.stdout, p.stderr)
		if p.stderrDone != nil {
			select {
			case <-p.stderrDone:
			case <-time.After(150 * time.Millisecond):
			}
		}
	})
}

func (p *solverProcess) writeCommand(s string) error {
	if p == nil || p.stdinBuf == nil {
		return errors.New("solver process is not running")
	}
	if _, err := p.stdinBuf.WriteString(s); err != nil {
		return err
	}
	if len(s) == 0 || s[len(s)-1] != '\n' {
		if err := p.stdinBuf.WriteByte('\n'); err != nil {
			return err
		}
	}
	return p.stdinBuf.Flush()
}

type readSentinelResult struct {
	exprs []*SExpr
	err   error
}

func (p *solverProcess) readUntil(ctx context.Context, timeout time.Duration, sentinel string) ([]*SExpr, bool, error) {
	ch := make(chan readSentinelResult, 1)
	go func() {
		exprs, err := ReadUntilSentinel(p.stdoutBuf, sentinel)
		ch <- readSentinelResult{exprs: exprs, err: err}
	}()

	var timerC <-chan time.Time
	var timer *time.Timer
	if timeout > 0 {
		timer = time.NewTimer(timeout)
		defer timer.Stop()
		timerC = timer.C
	}

	select {
	case res := <-ch:
		return res.exprs, false, res.err
	case <-timerC:
		p.kill()
		<-ch
		return nil, true, context.DeadlineExceeded
	case <-ctx.Done():
		p.kill()
		<-ch
		return nil, true, ctx.Err()
	}
}

// Session manages a hardened persistent incremental SMT-LIB2 solver subprocess.
type Session struct {
	mu            sync.Mutex
	cfg           SolverConfig
	resolvedPath  string
	preamble      []string
	proc          *solverProcess
	closed        bool
	respawns      int
	queriesInProc int
}

// NormalizeSolverConfig fills defaults on cfg (Z3, 5s timeout).
func NormalizeSolverConfig(cfg SolverConfig) SolverConfig {
	if cfg.Kind == "" {
		cfg.Kind = SolverZ3
	}
	if cfg.VCTimeout <= 0 {
		cfg.VCTimeout = 5 * time.Second
	}
	return cfg
}

// BuildSolverArgs constructs the canonical incremental SMT-LIB2 invocation flags.
func BuildSolverArgs(cfg SolverConfig) ([]string, error) {
	cfg = NormalizeSolverConfig(cfg)
	timeoutMs := int64(cfg.VCTimeout / time.Millisecond)
	if timeoutMs < 1 {
		timeoutMs = 1
	}

	var args []string
	switch cfg.Kind {
	case SolverZ3:
		args = []string{
			"-in",
			"-smt2",
			fmt.Sprintf("-t:%d", timeoutMs),
		}
	case SolverCVC5:
		args = []string{
			"--lang", "smt2",
			"--incremental",
			"--produce-models",
			"--strings-exp",
			"--dt-nested-rec",
			fmt.Sprintf("--tlimit-per=%d", timeoutMs),
		}
	default:
		return nil, &SolverError{
			Status: StatusToolUnavailable,
			Detail: fmt.Sprintf("unsupported SMT solver kind %q", cfg.Kind),
		}
	}
	if len(cfg.ExtraArgs) > 0 {
		args = append(args, cfg.ExtraArgs...)
	}
	return args, nil
}

// ResolveSolverPath locates the solver executable (resolving Windows mise shims when possible).
func ResolveSolverPath(cfg SolverConfig) (string, error) {
	cfg = NormalizeSolverConfig(cfg)
	if cfg.Kind != SolverZ3 && cfg.Kind != SolverCVC5 {
		return "", &SolverError{
			Status: StatusToolUnavailable,
			Detail: fmt.Sprintf("unsupported SMT solver kind %q", cfg.Kind),
		}
	}
	if cfg.Path != "" {
		return cfg.Path, nil
	}
	lookedUp, err := exec.LookPath(string(cfg.Kind))
	if err != nil {
		return "", &SolverError{
			Status: StatusToolUnavailable,
			Detail: fmt.Sprintf("solver binary %q not found in PATH", cfg.Kind),
			Cause:  err,
		}
	}
	return resolveSolverPathOS(cfg.Kind, lookedUp), nil
}

// OpenSession starts a persistent SMT-LIB2 solver process and executes the
// fail-closed two-phase handshake (Phase A binary probe + Phase B preamble validation).
func OpenSession(ctx context.Context, cfg SolverConfig, preamble []string) (*Session, error) {
	cfg = NormalizeSolverConfig(cfg)
	binPath, err := ResolveSolverPath(cfg)
	if err != nil {
		return nil, err
	}
	args, err := BuildSolverArgs(cfg)
	if err != nil {
		return nil, err
	}
	preambleCopy := make([]string, len(preamble))
	copy(preambleCopy, preamble)

	proc, err := startAndHandshake(ctx, cfg, binPath, args, preambleCopy)
	if err != nil {
		return nil, err
	}
	return &Session{
		cfg:          cfg,
		resolvedPath: binPath,
		preamble:     preambleCopy,
		proc:         proc,
	}, nil
}

func startAndHandshake(ctx context.Context, cfg SolverConfig, binPath string, args []string, preamble []string) (*solverProcess, error) {
	cmd := exec.Command(binPath, args...)
	configureSolverCmd(cmd)

	stdinPipe, err := cmd.StdinPipe()
	if err != nil {
		return nil, &SolverError{
			Status: StatusToolUnavailable,
			Detail: fmt.Sprintf("failed to open stdin pipe for %q", binPath),
			Cause:  err,
		}
	}
	stdoutPipe, err := cmd.StdoutPipe()
	if err != nil {
		_ = stdinPipe.Close()
		return nil, &SolverError{
			Status: StatusToolUnavailable,
			Detail: fmt.Sprintf("failed to open stdout pipe for %q", binPath),
			Cause:  err,
		}
	}
	stderrPipe, err := cmd.StderrPipe()
	if err != nil {
		_ = stdinPipe.Close()
		_ = stdoutPipe.Close()
		return nil, &SolverError{
			Status: StatusToolUnavailable,
			Detail: fmt.Sprintf("failed to open stderr pipe for %q", binPath),
			Cause:  err,
		}
	}

	if err := cmd.Start(); err != nil {
		_ = stdinPipe.Close()
		_ = stdoutPipe.Close()
		_ = stderrPipe.Close()
		return nil, &SolverError{
			Status: StatusToolUnavailable,
			Detail: fmt.Sprintf("failed to start solver %q", binPath),
			Cause:  err,
		}
	}

	proc := &solverProcess{
		cmd:        cmd,
		stdin:      stdinPipe,
		stdinBuf:   bufio.NewWriter(stdinPipe),
		stdout:     stdoutPipe,
		stdoutBuf:  bufio.NewReader(stdoutPipe),
		stderr:     stderrPipe,
		stderrBuf:  &stderrBuffer{},
		stderrDone: make(chan struct{}),
	}
	go func() {
		defer close(proc.stderrDone)
		_, _ = io.Copy(proc.stderrBuf, stderrPipe)
	}()

	handshakeTimeout := cfg.VCTimeout + 2*time.Second
	if handshakeTimeout < 5*time.Second {
		handshakeTimeout = 5 * time.Second
	}

	// Phase A: Binary Probe. Any failure before shr-probe -> StatusToolUnavailable.
	probeCmd := "(set-option :print-success false)\n(set-option :produce-models true)\n(echo \"" + sentinelProbe + "\")\n"
	if err := proc.writeCommand(probeCmd); err != nil {
		proc.kill()
		return nil, &SolverError{
			Status: StatusToolUnavailable,
			Detail: combineDetail("failed to write solver probe", proc.stderrBuf.Drain()),
			Cause:  err,
		}
	}
	probeExprs, timedOut, readErr := proc.readUntil(ctx, handshakeTimeout, sentinelProbe)
	if timedOut || readErr != nil {
		proc.kill()
		return nil, &SolverError{
			Status: StatusToolUnavailable,
			Detail: combineDetail("solver probe failed before "+sentinelProbe, proc.stderrBuf.Drain()),
			Cause:  readErr,
		}
	}
	probeStderr := proc.stderrBuf.Drain()
	if probeStderr != "" {
		proc.kill()
		return nil, &SolverError{
			Status: StatusToolUnavailable,
			Detail: "solver emitted stderr during probe: " + probeStderr,
		}
	}
	for _, ex := range probeExprs {
		if ex.IsError() || !ex.IsAtom("success") {
			proc.kill()
			return nil, &SolverError{
				Status: StatusToolUnavailable,
				Detail: "unexpected solver response during probe: " + formatSExprList(probeExprs),
			}
		}
	}

	// Phase B: Preamble Validation. Any error/stderr/unexpected token/EOF -> StatusSolverError.
	var sb strings.Builder
	sb.WriteString("(set-logic ALL)\n")
	for _, line := range preamble {
		if line == "" {
			continue
		}
		sb.WriteString(line)
		if line[len(line)-1] != '\n' {
			sb.WriteByte('\n')
		}
	}
	sb.WriteString("(echo \"" + sentinelReady + "\")\n")
	if err := proc.writeCommand(sb.String()); err != nil {
		proc.kill()
		return nil, &SolverError{
			Status: StatusSolverError,
			Detail: combineDetail("failed to write solver preamble", proc.stderrBuf.Drain()),
			Cause:  err,
		}
	}
	readyExprs, timedOut, readErr := proc.readUntil(ctx, handshakeTimeout, sentinelReady)
	if timedOut || readErr != nil {
		proc.kill()
		return nil, &SolverError{
			Status: StatusSolverError,
			Detail: combineDetail("solver preamble validation failed before "+sentinelReady, proc.stderrBuf.Drain()),
			Cause:  readErr,
		}
	}
	readyStderr := proc.stderrBuf.Drain()
	if readyStderr != "" {
		proc.kill()
		return nil, &SolverError{
			Status: StatusSolverError,
			Detail: "solver emitted stderr during preamble: " + readyStderr,
		}
	}
	if len(readyExprs) > 0 {
		proc.kill()
		return nil, &SolverError{
			Status: StatusSolverError,
			Detail: "solver returned error or unexpected output during preamble: " + formatSExprList(readyExprs),
		}
	}

	return proc, nil
}

// ResolvedPath returns the resolved solver binary path used by this session.
func (s *Session) ResolvedPath() string {
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.resolvedPath
}

// Kind returns the SolverKind configured for this session.
func (s *Session) Kind() SolverKind {
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.cfg.Kind
}

// RespawnCount returns how many times the session has restarted its solver subprocess.
func (s *Session) RespawnCount() int {
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.respawns
}

// Close terminates the solver process tree cleanly. Safe to call multiple times.
func (s *Session) Close() error {
	s.mu.Lock()
	defer s.mu.Unlock()
	s.closed = true
	if s.proc != nil {
		s.proc.kill()
		s.proc = nil
	}
	return nil
}

func (s *Session) respawnLocked(ctx context.Context) error {
	if s.proc != nil {
		s.proc.kill()
		s.proc = nil
	}
	if s.closed {
		return &SolverError{
			Status: StatusSolverError,
			Detail: "solver session is closed",
		}
	}
	args, err := BuildSolverArgs(s.cfg)
	if err != nil {
		return err
	}
	proc, err := startAndHandshake(ctx, s.cfg, s.resolvedPath, args, s.preamble)
	if err != nil {
		return err
	}
	s.proc = proc
	s.respawns++
	s.queriesInProc = 0
	return nil
}

func (s *Session) killAndRespawnAfterFailureLocked(callerCtx context.Context) {
	if s.proc != nil {
		s.proc.kill()
		s.proc = nil
	}
	if s.closed {
		return
	}
	if errors.Is(callerCtx.Err(), context.Canceled) {
		// Caller explicitly cancelled; defer respawn until next CheckQuery if any.
		return
	}
	respawnTimeout := s.cfg.VCTimeout + 2*time.Second
	if respawnTimeout < 5*time.Second {
		respawnTimeout = 5 * time.Second
	}
	rctx, cancel := context.WithTimeout(context.Background(), respawnTimeout)
	defer cancel()
	_ = s.respawnLocked(rctx)
}

// CheckQuery runs script inside an isolated incremental `(push 1)` / `(pop 1)` frame.
// Any `(error ...)` token, non-empty stderr, unexpected stdout token, crash, or timeout
// fails closed, kills the solver process tree, and respawns a clean session.
// If a timeout occurs on a reused incremental process (`queriesInProc > 0`), the exact
// same query is retried once on the freshly respawned clean process to eliminate
// order-dependent incremental solver state leakage while preserving strict fail-closed soundness.
func (s *Session) CheckQuery(ctx context.Context, script string, getValueSyms []string) QueryResult {
	s.mu.Lock()
	defer s.mu.Unlock()

	wasReused := s.queriesInProc > 0
	res := s.checkQueryOnceLocked(ctx, script, getValueSyms)
	if wasReused && res.Status == StatusTimeout && ctx.Err() == nil && !s.closed {
		res = s.checkQueryOnceLocked(ctx, script, getValueSyms)
	}
	return res
}

func (s *Session) checkQueryOnceLocked(ctx context.Context, script string, getValueSyms []string) QueryResult {
	start := time.Now()
	if s.closed {
		return QueryResult{
			Status:      StatusSolverError,
			ErrorDetail: "solver session is closed",
			Duration:    time.Since(start),
		}
	}
	if s.proc == nil {
		if err := s.respawnLocked(ctx); err != nil {
			return QueryResult{
				Status:      ErrorStatus(err),
				ErrorDetail: err.Error(),
				Duration:    time.Since(start),
			}
		}
	}
	s.queriesInProc++

	hardTimeout := s.cfg.VCTimeout + 500*time.Millisecond
	if hardTimeout < 500*time.Millisecond {
		hardTimeout = 500 * time.Millisecond
	}
	auxTimeout := 2 * time.Second
	if s.cfg.VCTimeout > auxTimeout {
		auxTimeout = s.cfg.VCTimeout
	}

	var cmdBuf strings.Builder
	cmdBuf.WriteString("(push 1)\n")
	if script != "" {
		cmdBuf.WriteString(script)
		if script[len(script)-1] != '\n' {
			cmdBuf.WriteByte('\n')
		}
	}
	cmdBuf.WriteString("(check-sat)\n")
	cmdBuf.WriteString("(echo \"" + sentinelVCCheck + "\")\n")

	if err := s.proc.writeCommand(cmdBuf.String()); err != nil {
		detail := combineDetail("failed to write query to solver: "+err.Error(), s.proc.stderrBuf.Drain())
		s.killAndRespawnAfterFailureLocked(ctx)
		return QueryResult{
			Status:      StatusSolverError,
			ErrorDetail: detail,
			Duration:    time.Since(start),
		}
	}

	exprs, timedOut, readErr := s.proc.readUntil(ctx, hardTimeout, sentinelVCCheck)
	if timedOut {
		detail := "solver query timed out"
		if readErr != nil {
			detail = detail + ": " + readErr.Error()
		}
		s.killAndRespawnAfterFailureLocked(ctx)
		return QueryResult{
			Status:      StatusTimeout,
			ErrorDetail: detail,
			Duration:    time.Since(start),
		}
	}

	stderrText := s.proc.stderrBuf.Drain()
	if readErr != nil {
		s.proc.kill()
		moreStderr := s.proc.stderrBuf.Drain()
		detail := combineDetail("solver read failed: "+readErr.Error(), combineDetail(stderrText, moreStderr))
		s.killAndRespawnAfterFailureLocked(ctx)
		return QueryResult{
			Status:      StatusSolverError,
			ErrorDetail: detail,
			Duration:    time.Since(start),
		}
	}

	if stderrText != "" {
		s.killAndRespawnAfterFailureLocked(ctx)
		return QueryResult{
			Status:      StatusSolverError,
			ErrorDetail: "solver emitted stderr: " + stderrText,
			Duration:    time.Since(start),
		}
	}

	// Strict P0-2 rule: stdout MUST be exactly one bare atom in {"sat", "unsat", "unknown"}.
	if len(exprs) != 1 || exprs[0] == nil || exprs[0].Kind != SExprAtom || exprs[0].Quoted {
		s.killAndRespawnAfterFailureLocked(ctx)
		return QueryResult{
			Status:      StatusSolverError,
			ErrorDetail: "unexpected solver check-sat output: " + formatSExprList(exprs),
			Duration:    time.Since(start),
		}
	}

	rawStatus := exprs[0].Value
	if rawStatus != "sat" && rawStatus != "unsat" && rawStatus != "unknown" {
		s.killAndRespawnAfterFailureLocked(ctx)
		return QueryResult{
			Status:      StatusSolverError,
			ErrorDetail: "invalid solver check-sat status: " + formatSExprList(exprs),
			Duration:    time.Since(start),
		}
	}

	switch rawStatus {
	case "unsat":
		if err := s.sendPopLocked(ctx, auxTimeout); err != nil {
			s.killAndRespawnAfterFailureLocked(ctx)
		}
		return QueryResult{
			Status:    StatusVerified,
			RawResult: "unsat",
			Duration:  time.Since(start),
		}

	case "unknown":
		status := StatusUnknown
		reasonDetail, reasonErr := s.queryReasonUnknownLocked(ctx, auxTimeout)
		if reasonErr != nil {
			s.killAndRespawnAfterFailureLocked(ctx)
			return QueryResult{
				Status:      StatusUnknown,
				RawResult:   "unknown",
				ErrorDetail: reasonErr.Error(),
				Duration:    time.Since(start),
			}
		}
		if isTimeoutReason(reasonDetail) {
			status = StatusTimeout
			s.killAndRespawnAfterFailureLocked(ctx)
		} else if err := s.sendPopLocked(ctx, auxTimeout); err != nil {
			s.killAndRespawnAfterFailureLocked(ctx)
		}
		return QueryResult{
			Status:      status,
			RawResult:   "unknown",
			ErrorDetail: reasonDetail,
			Duration:    time.Since(start),
		}

	default: // "sat"
		res := QueryResult{
			Status:    StatusRefuted,
			RawResult: "sat",
		}
		if len(getValueSyms) > 0 {
			vals, valErr := s.queryGetValuesLocked(ctx, auxTimeout, getValueSyms)
			if valErr != nil {
				res.ErrorDetail = valErr.Error()
				s.killAndRespawnAfterFailureLocked(ctx)
				res.Duration = time.Since(start)
				return res
			}
			res.Values = vals
		}
		if err := s.sendPopLocked(ctx, auxTimeout); err != nil {
			s.killAndRespawnAfterFailureLocked(ctx)
		}
		res.Duration = time.Since(start)
		return res
	}
}

func (s *Session) queryGetValuesLocked(ctx context.Context, timeout time.Duration, syms []string) (map[string]*SExpr, error) {
	var sb strings.Builder
	sb.WriteString("(get-value (")
	for i, sym := range syms {
		if i > 0 {
			sb.WriteByte(' ')
		}
		sb.WriteString(sym)
	}
	sb.WriteString("))\n")
	sb.WriteString("(echo \"" + sentinelVCModel + "\")\n")

	if err := s.proc.writeCommand(sb.String()); err != nil {
		return nil, fmt.Errorf("get-value write failed: %w", err)
	}
	exprs, timedOut, readErr := s.proc.readUntil(ctx, timeout, sentinelVCModel)
	if timedOut {
		return nil, fmt.Errorf("get-value timed out: %w", readErr)
	}
	stderrText := s.proc.stderrBuf.Drain()
	if readErr != nil {
		return nil, fmt.Errorf("get-value read failed: %s", combineDetail(readErr.Error(), stderrText))
	}
	if stderrText != "" {
		return nil, fmt.Errorf("get-value emitted stderr: %s", stderrText)
	}
	if len(exprs) != 1 || exprs[0] == nil || exprs[0].Kind != SExprList || exprs[0].IsError() {
		return nil, fmt.Errorf("get-value returned error or unexpected output: %s", formatSExprList(exprs))
	}

	values := make(map[string]*SExpr, len(exprs[0].List))
	for _, pair := range exprs[0].List {
		if pair == nil || pair.Kind != SExprList || len(pair.List) != 2 {
			return nil, fmt.Errorf("malformed get-value pair: %s", pair.String())
		}
		key := pair.List[0]
		if key == nil || key.Kind != SExprAtom {
			return nil, fmt.Errorf("malformed get-value key: %s", key.String())
		}
		values[key.Value] = pair.List[1]
	}
	return values, nil
}

func (s *Session) queryReasonUnknownLocked(ctx context.Context, timeout time.Duration) (string, error) {
	cmd := "(get-info :reason-unknown)\n(echo \"" + sentinelReason + "\")\n"
	if err := s.proc.writeCommand(cmd); err != nil {
		return "", err
	}
	exprs, timedOut, readErr := s.proc.readUntil(ctx, timeout, sentinelReason)
	if timedOut || readErr != nil {
		return "", readErr
	}
	stderrText := s.proc.stderrBuf.Drain()
	if stderrText != "" {
		return "", errors.New(stderrText)
	}
	for _, ex := range exprs {
		if ex.IsError() {
			return "", errors.New(ex.ErrorMessage())
		}
	}
	if len(exprs) == 1 && exprs[0] != nil && exprs[0].Kind == SExprList && len(exprs[0].List) >= 2 {
		val := exprs[0].List[1]
		if val != nil {
			if val.Kind == SExprString || val.Kind == SExprAtom {
				return val.Value, nil
			}
			return val.String(), nil
		}
	}
	return formatSExprList(exprs), nil
}

func (s *Session) sendPopLocked(ctx context.Context, timeout time.Duration) error {
	cmd := "(pop 1)\n(echo \"" + sentinelVCPop + "\")\n"
	if err := s.proc.writeCommand(cmd); err != nil {
		return err
	}
	exprs, timedOut, readErr := s.proc.readUntil(ctx, timeout, sentinelVCPop)
	if timedOut {
		return fmt.Errorf("pop timed out: %w", readErr)
	}
	stderrText := s.proc.stderrBuf.Drain()
	if readErr != nil {
		return readErr
	}
	if stderrText != "" {
		return errors.New("pop emitted stderr: " + stderrText)
	}
	if len(exprs) > 0 {
		return errors.New("pop returned unexpected output: " + formatSExprList(exprs))
	}
	return nil
}

func isTimeoutReason(reason string) bool {
	lower := strings.ToLower(strings.TrimSpace(reason))
	return lower == "timeout" ||
		lower == "canceled" ||
		lower == "cancelled" ||
		lower == "resourceout" ||
		strings.Contains(lower, "timeout")
}

func combineDetail(a, b string) string {
	a = strings.TrimSpace(a)
	b = strings.TrimSpace(b)
	if a == "" {
		return b
	}
	if b == "" {
		return a
	}
	return a + "; " + b
}

func formatSExprList(exprs []*SExpr) string {
	if len(exprs) == 0 {
		return "<empty>"
	}
	parts := make([]string, len(exprs))
	for i, e := range exprs {
		parts[i] = e.String()
	}
	return strings.Join(parts, " ")
}
