package interp

import (
	"bytes"
	"context"
	"io"
	"net"
	"net/http"
	"os"
	"path/filepath"
	"sync"
	"sync/atomic"
	"testing"
	"time"
	"unicode/utf8"
)

type syncBuffer struct {
	mu  sync.Mutex
	buf bytes.Buffer
}

func (b *syncBuffer) Write(p []byte) (int, error) {
	b.mu.Lock()
	defer b.mu.Unlock()
	return b.buf.Write(p)
}

func (b *syncBuffer) String() string {
	b.mu.Lock()
	defer b.mu.Unlock()
	return b.buf.String()
}

func TestHostNetSendCancelsImmediatelyAgainstSilentPeer(t *testing.T) {
	ln, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatalf("listen silent peer: %v", err)
	}
	defer ln.Close()

	peerDone := make(chan struct{})
	var peerConnsMu sync.Mutex
	var peerConns []net.Conn
	go func() {
		defer close(peerDone)
		conn, err := ln.Accept()
		if err != nil {
			return
		}
		peerConnsMu.Lock()
		peerConns = append(peerConns, conn)
		peerConnsMu.Unlock()
		// Intentionally stay silent until the test cleans up.
	}()
	t.Cleanup(func() {
		_ = ln.Close()
		<-peerDone
		peerConnsMu.Lock()
		for _, c := range peerConns {
			_ = c.Close()
		}
		peerConnsMu.Unlock()
	})

	host := NewHostRuntime(HostConfig{AllowOS: true})
	netHandler, ok := host.RootHandler("std.os.net", "Net")
	if !ok {
		t.Fatalf("expected RootHandler for std.os.net.Net")
	}

	ctx, cancel := context.WithCancel(context.Background())
	timer := time.AfterFunc(30*time.Millisecond, cancel)
	defer timer.Stop()
	defer cancel()

	start := time.Now()
	val, trap := netHandler.HostOp(ctx, "send", []Value{
		StringVal(ln.Addr().String()),
		&BytesVal{Data: []byte("hello silent peer")},
	})
	elapsed := time.Since(start)

	if trap == nil {
		t.Fatalf("expected TrapCancelled from Net.send on cancelled ctx, got value %v", val)
	}
	if trap.Code != TrapCancelled {
		t.Fatalf("expected trap code %s, got %s (%s)", TrapCancelled, trap.Code, trap.Message)
	}
	if elapsed >= 300*time.Millisecond {
		t.Fatalf("Net.send took %v to unblock after cancellation, want < 300ms", elapsed)
	}
}

func TestHostHTTPListenGracefulShutdownWaitsForInFlightHandler(t *testing.T) {
	host := NewHostRuntime(HostConfig{AllowOS: true})
	addrCh := make(chan string, 1)
	host.onHTTPListen = func(addr string) {
		addrCh <- addr
	}

	handlerStarted := make(chan struct{})
	var handlerCtxCancelled atomic.Bool
	var handlerFinished atomic.Bool

	invoke := func(reqCtx context.Context, _ Value, _ []Value) (Value, *TrapError) {
		close(handlerStarted)
		select {
		case <-reqCtx.Done():
			handlerCtxCancelled.Store(true)
		case <-time.After(2 * time.Second):
			return HTTPResponseToValue(HTTPResponse{Status: 504, ContentType: "text/plain", Body: "timeout"}), nil
		}
		// Simulate non-trivial post-cancellation handler teardown to verify
		// Http.listen waits for srv.Shutdown to drain all in-flight handlers.
		time.Sleep(40 * time.Millisecond)
		handlerFinished.Store(true)
		return HTTPResponseToValue(HTTPResponse{Status: 200, ContentType: "text/plain", Body: "drained"}), nil
	}

	httpHandler := host.HTTPServerHandler(invoke)
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()

	type listenResult struct {
		val  Value
		trap *TrapError
	}
	listenDone := make(chan listenResult, 1)
	go func() {
		v, tr := httpHandler.HostOp(ctx, "listen", []Value{StringVal("127.0.0.1:0"), UnitValue})
		listenDone <- listenResult{val: v, trap: tr}
	}()

	var addr string
	select {
	case addr = <-addrCh:
	case <-time.After(2 * time.Second):
		t.Fatalf("timed out waiting for Http.listen to bind")
	}

	clientDone := make(chan error, 1)
	go func() {
		client := &http.Client{Timeout: 2 * time.Second}
		resp, err := client.Get("http://" + addr + "/slow")
		if err == nil {
			_, _ = io.ReadAll(resp.Body)
			_ = resp.Body.Close()
		}
		clientDone <- err
	}()

	select {
	case <-handlerStarted:
	case <-time.After(2 * time.Second):
		t.Fatalf("timed out waiting for in-flight HTTP handler to start")
	}

	cancel()

	select {
	case res := <-listenDone:
		if res.trap != nil {
			t.Fatalf("expected clean shutdown from Http.listen, got trap %v", res.trap)
		}
		if !EqualValues(res.val, NewOk(UnitValue)) {
			t.Fatalf("expected Ok(()) from Http.listen, got %v", res.val)
		}
		if !handlerCtxCancelled.Load() {
			t.Fatalf("expected request context to be cancelled via Server.BaseContext")
		}
		if !handlerFinished.Load() {
			t.Fatalf("Http.listen returned before in-flight HTTP handler finished (orphan handler goroutine)")
		}
	case <-time.After(2 * time.Second):
		t.Fatalf("timed out waiting for Http.listen graceful shutdown")
	}

	select {
	case <-clientDone:
	case <-time.After(2 * time.Second):
		t.Fatalf("timed out waiting for HTTP client goroutine to exit")
	}
}

func TestHostHTTPListenInvalidStatusNormalizedTo500(t *testing.T) {
	t.Run("live HTTP server maps out-of-range status to 500", func(t *testing.T) {
		host := NewHostRuntime(HostConfig{AllowOS: true})
		addrCh := make(chan string, 1)
		host.onHTTPListen = func(addr string) {
			addrCh <- addr
		}

		invoke := func(_ context.Context, _ Value, args []Value) (Value, *TrapError) {
			req, ok := ValueToHTTPRequest(args[0])
			if !ok {
				return HTTPResponseToValue(HTTPResponse{Status: 400, Body: "bad req"}), nil
			}
			if req.Path == "/low" {
				return HTTPResponseToValue(HTTPResponse{Status: 50, ContentType: "text/plain", Body: "too low"}), nil
			}
			return HTTPResponseToValue(HTTPResponse{Status: 700, ContentType: "text/plain", Body: "too high"}), nil
		}

		httpHandler := host.HTTPServerHandler(invoke)
		ctx, cancel := context.WithCancel(context.Background())
		listenDone := make(chan struct{})
		go func() {
			defer close(listenDone)
			_, _ = httpHandler.HostOp(ctx, "listen", []Value{StringVal("127.0.0.1:0"), UnitValue})
		}()
		t.Cleanup(func() {
			cancel()
			<-listenDone
		})

		var addr string
		select {
		case addr = <-addrCh:
		case <-time.After(2 * time.Second):
			t.Fatalf("timed out waiting for Http.listen to bind")
		}

		client := &http.Client{Timeout: 2 * time.Second}
		for _, path := range []string{"/high", "/low"} {
			resp, err := client.Get("http://" + addr + path)
			if err != nil {
				t.Fatalf("GET %s failed: %v", path, err)
			}
			_, _ = io.ReadAll(resp.Body)
			_ = resp.Body.Close()
			if resp.StatusCode != http.StatusInternalServerError {
				t.Fatalf("GET %s status = %d, want 500 (never 200)", path, resp.StatusCode)
			}
		}
	})

	t.Run("HTTPTestRequests mode maps out-of-range status to 500", func(t *testing.T) {
		host := NewHostRuntime(HostConfig{
			HTTPTestRequests: []HTTPRequest{
				{Method: "GET", Path: "/high"},
				{Method: "GET", Path: "/low"},
			},
		})
		invoke := func(_ context.Context, _ Value, args []Value) (Value, *TrapError) {
			req, _ := ValueToHTTPRequest(args[0])
			if req.Path == "/low" {
				return HTTPResponseToValue(HTTPResponse{Status: 0, ContentType: "text/plain", Body: "zero"}), nil
			}
			return HTTPResponseToValue(HTTPResponse{Status: 700, ContentType: "text/plain", Body: "high"}), nil
		}
		httpHandler := host.HTTPServerHandler(invoke)
		val, trap := httpHandler.HostOp(context.Background(), "listen", []Value{StringVal("127.0.0.1:0"), UnitValue})
		if trap != nil {
			t.Fatalf("unexpected trap in HTTPTestRequests mode: %v", trap)
		}
		if !EqualValues(val, NewOk(UnitValue)) {
			t.Fatalf("expected Ok(()), got %v", val)
		}
		resps := host.CollectedHTTPResponses()
		if len(resps) != 2 {
			t.Fatalf("expected 2 responses, got %d", len(resps))
		}
		for i, resp := range resps {
			if resp.Status != http.StatusInternalServerError {
				t.Fatalf("response[%d].Status = %d, want 500", i, resp.Status)
			}
		}
	})
}

func TestHostHTTPListenDroppedRequestReturns503(t *testing.T) {
	host := NewHostRuntime(HostConfig{AllowOS: true})
	addrCh := make(chan string, 1)
	host.onHTTPListen = func(addr string) {
		addrCh <- addr
	}

	var callbackInvoked atomic.Bool
	invoke := func(_ context.Context, _ Value, _ []Value) (Value, *TrapError) {
		callbackInvoked.Store(true)
		return HTTPResponseToValue(HTTPResponse{
			Status:      200,
			ContentType: "text/plain",
			Body:        "should not run",
		}), nil
	}

	httpHandler := host.HTTPServerHandler(invoke)
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()

	type listenResult struct {
		val  Value
		trap *TrapError
	}
	listenDone := make(chan listenResult, 1)
	go func() {
		v, tr := httpHandler.HostOp(ctx, "listen", []Value{StringVal("127.0.0.1:0"), UnitValue})
		listenDone <- listenResult{val: v, trap: tr}
	}()

	var addr string
	select {
	case addr = <-addrCh:
	case <-time.After(2 * time.Second):
		t.Fatalf("timed out waiting for Http.listen to bind")
	}

	pr, pw := io.Pipe()
	bodyReadStarted := make(chan struct{})
	sr := &signalingReader{r: pr, ch: bodyReadStarted}

	transport := &http.Transport{
		// Keep ExpectContinueTimeout > test wait timeout so signalingReader.Read
		// only runs after the server's io.ReadAll(r.Body) sends 100 Continue.
		ExpectContinueTimeout: 5 * time.Second,
	}
	defer transport.CloseIdleConnections()

	type clientResult struct {
		status int
		err    error
	}
	clientDone := make(chan clientResult, 1)
	go func() {
		req, err := http.NewRequest(http.MethodPost, "http://"+addr+"/drop", sr)
		if err != nil {
			clientDone <- clientResult{err: err}
			return
		}
		req.Header.Set("Expect", "100-continue")
		client := &http.Client{
			Timeout:   5 * time.Second,
			Transport: transport,
		}
		resp, err := client.Do(req)
		if err != nil {
			clientDone <- clientResult{err: err}
			return
		}
		_, _ = io.ReadAll(resp.Body)
		_ = resp.Body.Close()
		clientDone <- clientResult{status: resp.StatusCode}
	}()
	t.Cleanup(func() {
		_ = pw.Close()
		_ = pr.Close()
	})

	// Wait until the server enters io.ReadAll(r.Body) and replies with 100 Continue,
	// which causes the HTTP client to begin reading from sr.
	select {
	case <-bodyReadStarted:
	case res := <-clientDone:
		t.Fatalf("HTTP client exited before reading body: status=%d err=%v", res.status, res.err)
	case <-time.After(2 * time.Second):
		t.Fatalf("timed out waiting for server to begin reading request body")
	}

	// Cancel the listener context while the handler is blocked inside io.ReadAll(r.Body),
	// then close the pipe writer so io.ReadAll finishes with r.Context().Err() != nil.
	cancel()
	_ = pw.Close()

	select {
	case res := <-clientDone:
		if res.err != nil {
			t.Fatalf("HTTP POST failed: %v", res.err)
		}
		if res.status != http.StatusServiceUnavailable {
			t.Fatalf("dropped request status = %d, want %d (Service Unavailable)", res.status, http.StatusServiceUnavailable)
		}
	case <-time.After(2 * time.Second):
		t.Fatalf("timed out waiting for HTTP client response")
	}

	if callbackInvoked.Load() {
		t.Fatalf("Sheer callback was invoked for a request dropped during shutdown")
	}

	select {
	case res := <-listenDone:
		if res.trap != nil {
			t.Fatalf("expected clean shutdown from Http.listen, got trap %v", res.trap)
		}
		if !EqualValues(res.val, NewOk(UnitValue)) {
			t.Fatalf("expected Ok(()) from Http.listen, got %v", res.val)
		}
	case <-time.After(2 * time.Second):
		t.Fatalf("timed out waiting for Http.listen graceful shutdown")
	}
}

func TestHostStdioReadLineDoesNotBlockPrintlnAndCancels(t *testing.T) {
	pr, pw := io.Pipe()
	t.Cleanup(func() {
		_ = pw.Close()
		_ = pr.Close()
	})

	var out syncBuffer
	host := NewHostRuntime(HostConfig{
		Stdin:  pr,
		Stdout: &out,
	})
	stdio, ok := host.RootHandler("std.os.io", "Stdio")
	if !ok {
		t.Fatalf("expected RootHandler for std.os.io.Stdio")
	}

	readCtx, cancelRead := context.WithCancel(context.Background())
	defer cancelRead()

	type readResult struct {
		val  Value
		trap *TrapError
	}
	readDone := make(chan readResult, 1)
	go func() {
		v, tr := stdio.HostOp(readCtx, "readLine", nil)
		readDone <- readResult{val: v, trap: tr}
	}()

	// Give the readLine goroutine a brief moment to enter blocking ReadString('\n').
	time.Sleep(20 * time.Millisecond)

	printStart := time.Now()
	val, trap := stdio.HostOp(context.Background(), "println", []Value{StringVal("hi")})
	printElapsed := time.Since(printStart)
	if trap != nil {
		t.Fatalf("Stdio.println unexpected trap: %v", trap)
	}
	if !EqualValues(val, UnitValue) {
		t.Fatalf("Stdio.println returned %v, want ()", val)
	}
	if printElapsed >= 100*time.Millisecond {
		t.Fatalf("Stdio.println took %v while readLine was blocked, want < 100ms", printElapsed)
	}
	if got := out.String(); got != "hi\n" {
		t.Fatalf("stdout = %q, want %q", got, "hi\n")
	}

	// Cancel readLine context and assert immediate TrapCancelled.
	cancelStart := time.Now()
	cancelRead()
	select {
	case res := <-readDone:
		cancelElapsed := time.Since(cancelStart)
		if res.trap == nil {
			t.Fatalf("expected TrapCancelled from readLine, got value %v", res.val)
		}
		if res.trap.Code != TrapCancelled {
			t.Fatalf("expected trap code %s, got %s (%s)", TrapCancelled, res.trap.Code, res.trap.Message)
		}
		if cancelElapsed >= 200*time.Millisecond {
			t.Fatalf("readLine took %v to cancel, want < 200ms", cancelElapsed)
		}
	case <-time.After(1 * time.Second):
		t.Fatalf("timed out waiting for cancelled Stdio.readLine to unblock")
	}
}

type signalingReader struct {
	r    io.Reader
	once sync.Once
	ch   chan struct{}
}

func (s *signalingReader) Read(p []byte) (int, error) {
	s.once.Do(func() { close(s.ch) })
	return s.r.Read(p)
}

func TestHostStdioCancelledReadLinePreservesNextLine(t *testing.T) {
	for iter := 0; iter < 10; iter++ {
		pr, pw := io.Pipe()
		readStarted := make(chan struct{})
		sr := &signalingReader{r: pr, ch: readStarted}

		host := NewHostRuntime(HostConfig{
			Stdin: sr,
		})
		stdio, ok := host.RootHandler("std.os.io", "Stdio")
		if !ok {
			t.Fatalf("iter %d: expected RootHandler for std.os.io.Stdio", iter)
		}

		ctx1, cancel1 := context.WithCancel(context.Background())
		type readResult struct {
			val  Value
			trap *TrapError
		}
		childDone := make(chan readResult, 1)
		go func() {
			v, tr := stdio.HostOp(ctx1, "readLine", nil)
			childDone <- readResult{val: v, trap: tr}
		}()

		select {
		case <-readStarted:
		case <-time.After(1 * time.Second):
			cancel1()
			_ = pw.Close()
			_ = pr.Close()
			t.Fatalf("iter %d: timed out waiting for persistent stdin reader to start", iter)
		}

		cancel1()
		select {
		case res := <-childDone:
			if res.trap == nil {
				_ = pw.Close()
				_ = pr.Close()
				t.Fatalf("iter %d: expected TrapCancelled from cancelled readLine, got value %v", iter, res.val)
			}
			if res.trap.Code != TrapCancelled {
				_ = pw.Close()
				_ = pr.Close()
				t.Fatalf("iter %d: expected trap code %s, got %s (%s)", iter, TrapCancelled, res.trap.Code, res.trap.Message)
			}
		case <-time.After(1 * time.Second):
			_ = pw.Close()
			_ = pr.Close()
			t.Fatalf("iter %d: timed out waiting for cancelled readLine", iter)
		}

		writeErrCh := make(chan error, 1)
		go func() {
			_, err := io.WriteString(pw, "line1\nline2\n")
			_ = pw.Close()
			writeErrCh <- err
		}()

		// Wait until the pipe write finishes so the persistent reader has already
		// read "line1\nline2\n" before the parent calls Stdio.readLine().
		select {
		case err := <-writeErrCh:
			if err != nil {
				_ = pr.Close()
				t.Fatalf("iter %d: pipe write failed: %v", iter, err)
			}
		case <-time.After(1 * time.Second):
			_ = pr.Close()
			t.Fatalf("iter %d: timed out writing lines to stdin pipe", iter)
		}

		val1, trap1 := stdio.HostOp(context.Background(), "readLine", nil)
		if trap1 != nil {
			_ = pr.Close()
			t.Fatalf("iter %d: first parent readLine unexpected trap: %v", iter, trap1)
		}
		if !EqualValues(val1, NewOk(StringVal("line1"))) {
			_ = pr.Close()
			t.Fatalf("iter %d: first parent readLine = %v, want Ok(\"line1\")", iter, val1)
		}

		val2, trap2 := stdio.HostOp(context.Background(), "readLine", nil)
		if trap2 != nil {
			_ = pr.Close()
			t.Fatalf("iter %d: second parent readLine unexpected trap: %v", iter, trap2)
		}
		if !EqualValues(val2, NewOk(StringVal("line2"))) {
			_ = pr.Close()
			t.Fatalf("iter %d: second parent readLine = %v, want Ok(\"line2\")", iter, val2)
		}

		val3, trap3 := stdio.HostOp(context.Background(), "readLine", nil)
		if trap3 != nil {
			_ = pr.Close()
			t.Fatalf("iter %d: EOF readLine unexpected trap: %v", iter, trap3)
		}
		if !EqualValues(val3, NewErr(StringVal("EOF"))) {
			_ = pr.Close()
			t.Fatalf("iter %d: EOF readLine = %v, want Err(\"EOF\")", iter, val3)
		}

		_ = pr.Close()
	}
}

func TestHostRandomNextBytesBounds(t *testing.T) {
	host := DeterministicHostRuntime()
	rnd, ok := host.RootHandler("std.random", "Random")
	if !ok {
		t.Fatalf("expected RootHandler for std.random.Random")
	}

	if _, trap := rnd.HostOp(context.Background(), "nextBytes", []Value{Int32Val(-1)}); trap == nil || trap.Code != TrapBounds {
		t.Fatalf("expected TrapBounds for negative count, got %v", trap)
	}
	if _, trap := rnd.HostOp(context.Background(), "nextBytes", []Value{Int32Val(maxRandomBytes + 1)}); trap == nil || trap.Code != TrapBounds {
		t.Fatalf("expected TrapBounds for excessive count, got %v", trap)
	}
	val, trap := rnd.HostOp(context.Background(), "nextBytes", []Value{Int32Val(16)})
	if trap != nil {
		t.Fatalf("unexpected trap for valid nextBytes(16): %v", trap)
	}
	bv, ok := val.(*BytesVal)
	if !ok || len(bv.Data) != 16 {
		t.Fatalf("expected 16-byte BytesVal, got %v", val)
	}
}

func TestHostUTF8Boundaries(t *testing.T) {
	const wantInvalidUTF8Err = "invalid UTF-8 byte sequence"
	ctx := context.Background()

	t.Run("Fs.readText MemFS rejects invalid UTF-8 and accepts valid UTF-8", func(t *testing.T) {
		host := NewHostRuntime(HostConfig{
			AllowOS: false,
			MemFS: []NamedFile{
				{Path: "bad.txt", Data: []byte{0xFF, 0xFE, 0x41}},
				{Path: "good.txt", Data: []byte("こんにちは")},
			},
		})
		fsH, ok := host.RootHandler("std.os.fs", "Fs")
		if !ok {
			t.Fatalf("expected RootHandler for std.os.fs.Fs")
		}
		badVal, trap := fsH.HostOp(ctx, "readText", []Value{StringVal("bad.txt")})
		if trap != nil {
			t.Fatalf("unexpected trap on invalid UTF-8 MemFS readText: %v", trap)
		}
		if !EqualValues(badVal, NewErr(StringVal(wantInvalidUTF8Err))) {
			t.Fatalf("MemFS bad.txt = %v, want Err(%q)", badVal, wantInvalidUTF8Err)
		}
		goodVal, trap := fsH.HostOp(ctx, "readText", []Value{StringVal("good.txt")})
		if trap != nil {
			t.Fatalf("unexpected trap on valid UTF-8 MemFS readText: %v", trap)
		}
		if !EqualValues(goodVal, NewOk(StringVal("こんにちは"))) {
			t.Fatalf("MemFS good.txt = %v, want Ok(\"こんにちは\")", goodVal)
		}
	})

	t.Run("Fs.readText OS file rejects invalid UTF-8 and accepts valid UTF-8", func(t *testing.T) {
		dir := t.TempDir()
		if err := os.WriteFile(filepath.Join(dir, "bad.txt"), []byte{0xFF, 0xFE, 0x41}, 0o644); err != nil {
			t.Fatalf("write bad.txt: %v", err)
		}
		if err := os.WriteFile(filepath.Join(dir, "good.txt"), []byte("こんにちは"), 0o644); err != nil {
			t.Fatalf("write good.txt: %v", err)
		}
		host := NewHostRuntime(HostConfig{
			AllowOS: true,
			FSRoot:  dir,
		})
		fsH, ok := host.RootHandler("std.os.fs", "Fs")
		if !ok {
			t.Fatalf("expected RootHandler for std.os.fs.Fs")
		}
		badVal, trap := fsH.HostOp(ctx, "readText", []Value{StringVal("bad.txt")})
		if trap != nil {
			t.Fatalf("unexpected trap on invalid UTF-8 OS readText: %v", trap)
		}
		if !EqualValues(badVal, NewErr(StringVal(wantInvalidUTF8Err))) {
			t.Fatalf("OS bad.txt = %v, want Err(%q)", badVal, wantInvalidUTF8Err)
		}
		goodVal, trap := fsH.HostOp(ctx, "readText", []Value{StringVal("good.txt")})
		if trap != nil {
			t.Fatalf("unexpected trap on valid UTF-8 OS readText: %v", trap)
		}
		if !EqualValues(goodVal, NewOk(StringVal("こんにちは"))) {
			t.Fatalf("OS good.txt = %v, want Ok(\"こんにちは\")", goodVal)
		}
	})

	t.Run("Stdio.readLine rejects invalid UTF-8 and accepts valid UTF-8", func(t *testing.T) {
		host := NewHostRuntime(HostConfig{
			Stdin: bytes.NewReader([]byte{0xFF, '\n', 'o', 'k', '\n'}),
		})
		stdio, ok := host.RootHandler("std.os.io", "Stdio")
		if !ok {
			t.Fatalf("expected RootHandler for std.os.io.Stdio")
		}
		v1, trap := stdio.HostOp(ctx, "readLine", nil)
		if trap != nil {
			t.Fatalf("unexpected trap on invalid UTF-8 readLine: %v", trap)
		}
		if !EqualValues(v1, NewErr(StringVal(wantInvalidUTF8Err))) {
			t.Fatalf("readLine 1 = %v, want Err(%q)", v1, wantInvalidUTF8Err)
		}
		v2, trap := stdio.HostOp(ctx, "readLine", nil)
		if trap != nil {
			t.Fatalf("unexpected trap on valid UTF-8 readLine: %v", trap)
		}
		if !EqualValues(v2, NewOk(StringVal("ok"))) {
			t.Fatalf("readLine 2 = %v, want Ok(\"ok\")", v2)
		}
	})

	t.Run("Env.get rejects invalid UTF-8 and accepts valid UTF-8", func(t *testing.T) {
		host := NewHostRuntime(HostConfig{
			Env: map[string]string{
				"BAD_UTF8":  "\xff\xfe",
				"GOOD_UTF8": "hello-世界",
			},
		})
		envH, ok := host.RootHandler("std.os.env", "Env")
		if !ok {
			t.Fatalf("expected RootHandler for std.os.env.Env")
		}
		badVal, trap := envH.HostOp(ctx, "get", []Value{StringVal("BAD_UTF8")})
		if trap != nil {
			t.Fatalf("unexpected trap on invalid UTF-8 Env.get: %v", trap)
		}
		if !EqualValues(badVal, NewErr(StringVal(wantInvalidUTF8Err))) {
			t.Fatalf("Env.get(BAD_UTF8) = %v, want Err(%q)", badVal, wantInvalidUTF8Err)
		}
		goodVal, trap := envH.HostOp(ctx, "get", []Value{StringVal("GOOD_UTF8")})
		if trap != nil {
			t.Fatalf("unexpected trap on valid UTF-8 Env.get: %v", trap)
		}
		if !EqualValues(goodVal, NewOk(StringVal("hello-世界"))) {
			t.Fatalf("Env.get(GOOD_UTF8) = %v, want Ok(\"hello-世界\")", goodVal)
		}
	})

	t.Run("HTTPRequestToValue sanitizes invalid UTF-8 to U+FFFD", func(t *testing.T) {
		rawReq := HTTPRequest{
			Method: "PO\xffST",
			Path:   "/bad/\xfe/path",
			Body:   "pre\xff\xfepost",
			Headers: []HTTPHeader{
				{Key: "X-\xff-Key", Value: "val-\xfe-end"},
			},
		}
		sv := HTTPRequestToValue(rawReq)
		got, ok := ValueToHTTPRequest(sv)
		if !ok {
			t.Fatalf("ValueToHTTPRequest returned false")
		}
		if !utf8.ValidString(got.Method) || got.Method != "PO\uFFFDST" {
			t.Fatalf("sanitized Method = %q, want %q", got.Method, "PO\uFFFDST")
		}
		if !utf8.ValidString(got.Path) || got.Path != "/bad/\uFFFD/path" {
			t.Fatalf("sanitized Path = %q, want %q", got.Path, "/bad/\uFFFD/path")
		}
		if !utf8.ValidString(got.Body) || got.Body != "pre\uFFFDpost" {
			t.Fatalf("sanitized Body = %q, want %q", got.Body, "pre\uFFFDpost")
		}
		if len(got.Headers) != 1 {
			t.Fatalf("expected 1 header, got %d", len(got.Headers))
		}
		if !utf8.ValidString(got.Headers[0].Key) || got.Headers[0].Key != "X-\uFFFD-Key" {
			t.Fatalf("sanitized Header Key = %q, want %q", got.Headers[0].Key, "X-\uFFFD-Key")
		}
		if !utf8.ValidString(got.Headers[0].Value) || got.Headers[0].Value != "val-\uFFFD-end" {
			t.Fatalf("sanitized Header Value = %q, want %q", got.Headers[0].Value, "val-\uFFFD-end")
		}
	})
}
