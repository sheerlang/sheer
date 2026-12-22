package interp

import (
	"bufio"
	"bytes"
	"context"
	cryptorand "crypto/rand"
	"encoding/binary"
	"errors"
	"fmt"
	"io"
	"maps"
	mathrand "math/rand/v2"
	"net"
	"net/http"
	"os"
	pathpkg "path"
	"path/filepath"
	"slices"
	"strings"
	"sync"
	"time"
	"unicode/utf8"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/stdembed"
)

type hostOpCallbackInvoker func(ctx context.Context, cb Value, args []Value) (Value, *TrapError)

type hostOpHandlerFunc func(h *HostRuntime, ctx context.Context, args []Value, invokeCallback hostOpCallbackInvoker) (Value, *TrapError)

// hostOpHandlers is the single source of truth for closed Host ABI v1 dispatch
// in the reference interpreter. Both SupportsHostOp and InvokeHostOp read from
// this fixed-size array indexed directly by stdembed.HostOpID.
var hostOpHandlers = [stdembed.HostOpHttpServerDefault + 1]hostOpHandlerFunc{
	stdembed.HostOpEnvGet: func(h *HostRuntime, ctx context.Context, args []Value, _ hostOpCallbackInvoker) (Value, *TrapError) {
		return h.execEnvGet(ctx, args)
	},
	stdembed.HostOpStdioPrintln: func(h *HostRuntime, ctx context.Context, args []Value, _ hostOpCallbackInvoker) (Value, *TrapError) {
		return h.execStdioPrintln(ctx, args)
	},
	stdembed.HostOpStdioPrint: func(h *HostRuntime, ctx context.Context, args []Value, _ hostOpCallbackInvoker) (Value, *TrapError) {
		return h.execStdioPrint(ctx, args)
	},
	stdembed.HostOpStdioEprintln: func(h *HostRuntime, ctx context.Context, args []Value, _ hostOpCallbackInvoker) (Value, *TrapError) {
		return h.execStdioEprintln(ctx, args)
	},
	stdembed.HostOpStdioReadLine: func(h *HostRuntime, ctx context.Context, args []Value, _ hostOpCallbackInvoker) (Value, *TrapError) {
		return h.execStdioReadLine(ctx, args)
	},
	stdembed.HostOpFsReadText: func(h *HostRuntime, ctx context.Context, args []Value, _ hostOpCallbackInvoker) (Value, *TrapError) {
		return h.execFsRead(ctx, "readText", true, args)
	},
	stdembed.HostOpFsWriteText: func(h *HostRuntime, ctx context.Context, args []Value, _ hostOpCallbackInvoker) (Value, *TrapError) {
		return h.execFsWriteText(ctx, args)
	},
	stdembed.HostOpFsReadBytes: func(h *HostRuntime, ctx context.Context, args []Value, _ hostOpCallbackInvoker) (Value, *TrapError) {
		return h.execFsRead(ctx, "readBytes", false, args)
	},
	stdembed.HostOpFsWriteBytes: func(h *HostRuntime, ctx context.Context, args []Value, _ hostOpCallbackInvoker) (Value, *TrapError) {
		return h.execFsWriteBytes(ctx, args)
	},
	stdembed.HostOpFsExists: func(h *HostRuntime, ctx context.Context, args []Value, _ hostOpCallbackInvoker) (Value, *TrapError) {
		return h.execFsExists(ctx, args)
	},
	stdembed.HostOpNetConnect: func(h *HostRuntime, ctx context.Context, args []Value, _ hostOpCallbackInvoker) (Value, *TrapError) {
		return h.execNetConnect(ctx, args)
	},
	stdembed.HostOpNetSend: func(h *HostRuntime, ctx context.Context, args []Value, _ hostOpCallbackInvoker) (Value, *TrapError) {
		return h.execNetSend(ctx, args)
	},
	stdembed.HostOpClockNowMillis: func(h *HostRuntime, ctx context.Context, args []Value, _ hostOpCallbackInvoker) (Value, *TrapError) {
		return h.execClockNowMillis(ctx, args)
	},
	stdembed.HostOpRandomNextInt32: func(h *HostRuntime, ctx context.Context, args []Value, _ hostOpCallbackInvoker) (Value, *TrapError) {
		return h.execRandomNextInt32(ctx, args)
	},
	stdembed.HostOpRandomNextInt64: func(h *HostRuntime, ctx context.Context, args []Value, _ hostOpCallbackInvoker) (Value, *TrapError) {
		return h.execRandomNextInt64(ctx, args)
	},
	stdembed.HostOpRandomNextBytes: func(h *HostRuntime, ctx context.Context, args []Value, _ hostOpCallbackInvoker) (Value, *TrapError) {
		return h.execRandomNextBytes(ctx, args)
	},
	stdembed.HostOpHttpServerListen: func(h *HostRuntime, ctx context.Context, args []Value, invokeCallback hostOpCallbackInvoker) (Value, *TrapError) {
		return h.execHTTPListen(ctx, args, invokeCallback)
	},
	stdembed.HostOpHttpServerDefault: func(_ *HostRuntime, _ context.Context, args []Value, _ hostOpCallbackInvoker) (Value, *TrapError) {
		return evalHTTPServerDefault(args)
	},
}

// SupportsHostOp reports whether the reference interpreter implements the
// closed Host ABI v1 operation identified by id.
func SupportsHostOp(id stdembed.HostOpID) bool {
	return id > stdembed.HostOpNone && int(id) < len(hostOpHandlers) && hostOpHandlers[id] != nil
}

func sanitizeUTF8(s string) string {
	if utf8.ValidString(s) {
		return s
	}
	return strings.ToValidUTF8(s, "\uFFFD")
}

// NamedFile represents an in-memory file entry for deterministic Fs testing.
type NamedFile struct {
	Path string
	Data []byte
}

// HTTPHeader represents a single deterministic HTTP header key/value pair.
type HTTPHeader struct {
	Key   string
	Value string
}

// HTTPRequest mirrors `std.net.http.HttpRequest` for Go host interop and tests.
type HTTPRequest struct {
	Method  string
	Path    string
	Body    string
	Headers []HTTPHeader
}

// HTTPResponse mirrors `std.net.http.HttpResponse` for Go host interop and tests.
type HTTPResponse struct {
	Status      int32
	ContentType string
	Body        string
}

// HTTPRequestToValue converts an HTTPRequest into a Sheer `std.net.http.HttpRequest` StructVal.
func HTTPRequestToValue(req HTTPRequest) *StructVal {
	headers := &MapVal{}
	for _, h := range req.Headers {
		headers.Insert(StringVal(sanitizeUTF8(h.Key)), StringVal(sanitizeUTF8(h.Value)))
	}
	return &StructVal{
		Module: "std.net.http",
		Name:   "HttpRequest",
		Fields: []NamedField{
			{Name: "method", Val: StringVal(sanitizeUTF8(req.Method))},
			{Name: "path", Val: StringVal(sanitizeUTF8(req.Path))},
			{Name: "body", Val: StringVal(sanitizeUTF8(req.Body))},
			{Name: "headers", Val: headers},
		},
	}
}

// ValueToHTTPRequest converts a Sheer `std.net.http.HttpRequest` StructVal into HTTPRequest.
func ValueToHTTPRequest(v Value) (HTTPRequest, bool) {
	sv, ok := v.(*StructVal)
	if !ok || sv == nil {
		return HTTPRequest{}, false
	}
	var req HTTPRequest
	if f, ok := sv.GetField("method"); ok {
		if s, ok := f.(StringVal); ok {
			req.Method = string(s)
		}
	}
	if f, ok := sv.GetField("path"); ok {
		if s, ok := f.(StringVal); ok {
			req.Path = string(s)
		}
	}
	if f, ok := sv.GetField("body"); ok {
		if s, ok := f.(StringVal); ok {
			req.Body = string(s)
		}
	}
	if f, ok := sv.GetField("headers"); ok {
		if mv, ok := f.(*MapVal); ok && mv != nil {
			req.Headers = make([]HTTPHeader, 0, len(mv.Entries))
			for _, e := range mv.Entries {
				k, kok := e.Key.(StringVal)
				val, vok := e.Val.(StringVal)
				if kok && vok {
					req.Headers = append(req.Headers, HTTPHeader{Key: string(k), Value: string(val)})
				}
			}
		}
	}
	return req, true
}

// HTTPResponseToValue converts an HTTPResponse into a Sheer `std.net.http.HttpResponse` StructVal.
func HTTPResponseToValue(resp HTTPResponse) *StructVal {
	return &StructVal{
		Module: "std.net.http",
		Name:   "HttpResponse",
		Fields: []NamedField{
			{Name: "status", Val: Int32Val(resp.Status)},
			{Name: "contentType", Val: StringVal(resp.ContentType)},
			{Name: "body", Val: StringVal(resp.Body)},
		},
	}
}

// ValueToHTTPResponse converts a Sheer `std.net.http.HttpResponse` StructVal into HTTPResponse.
func ValueToHTTPResponse(v Value) (HTTPResponse, bool) {
	sv, ok := v.(*StructVal)
	if !ok || sv == nil {
		return HTTPResponse{}, false
	}
	statusVal, okStatus := sv.GetField("status")
	ctVal, okCT := sv.GetField("contentType")
	bodyVal, okBody := sv.GetField("body")
	if !okStatus || !okCT || !okBody {
		return HTTPResponse{}, false
	}
	st, ok1 := statusVal.(Int32Val)
	ct, ok2 := ctVal.(StringVal)
	body, ok3 := bodyVal.(StringVal)
	if !ok1 || !ok2 || !ok3 {
		return HTTPResponse{}, false
	}
	return HTTPResponse{
		Status:      int32(st),
		ContentType: string(ct),
		Body:        string(body),
	}, true
}

// HostConfig configures a HostRuntime for real OS execution (`sheer run`)
// or deterministic injected execution (unit tests / witness re-execution).
type HostConfig struct {
	Env              map[string]string
	Stdout           io.Writer
	Stderr           io.Writer
	Stdin            io.Reader
	NowMillis        func() int64
	RandomSeed       int64
	UseSeededRandom  bool
	AllowOS          bool
	FSRoot           string
	MemFS            []NamedFile
	HTTPTestRequests []HTTPRequest
	NetConnect       func(ctx context.Context, addr string) error
	NetSend          func(ctx context.Context, addr string, payload []byte) ([]byte, error)
	OverrideHostOp   map[stdembed.HostOpID]func(ctx context.Context, args []Value) (Value, *TrapError)
}

// HostRuntime provides concurrency-safe host effect handlers for the Sheer interpreter.
type HostRuntime struct {
	mu                sync.Mutex
	env               map[string]string
	stdout            io.Writer
	stderr            io.Writer
	stdinReader       *bufio.Reader
	stdinOnce         sync.Once
	stdinLineCh       chan stdinLineResult
	nowMillis         func() int64
	useSeededRandom   bool
	rng               *mathrand.Rand
	allowOS           bool
	fsRoot            string
	memFS             []NamedFile
	httpTestRequests  []HTTPRequest
	hasHTTPTestMode   bool
	HTTPTestResponses []HTTPResponse
	netConnect        func(ctx context.Context, addr string) error
	netSend           func(ctx context.Context, addr string, payload []byte) ([]byte, error)
	onHTTPListen      func(addr string)
	overrideHostOp    map[stdembed.HostOpID]func(ctx context.Context, args []Value) (Value, *TrapError)
}

type stdinLineResult struct {
	line string
	err  error
}

func trimLineEnding(line string) string {
	line = strings.TrimSuffix(line, "\n")
	line = strings.TrimSuffix(line, "\r")
	return line
}

func (h *HostRuntime) ensureStdinReader() <-chan stdinLineResult {
	h.stdinOnce.Do(func() {
		h.stdinLineCh = make(chan stdinLineResult)
		go func() {
			defer close(h.stdinLineCh)
			for {
				line, err := h.stdinReader.ReadString('\n')
				if err != nil {
					if len(line) > 0 {
						h.stdinLineCh <- stdinLineResult{line: trimLineEnding(line)}
					}
					if !errors.Is(err, io.EOF) {
						h.stdinLineCh <- stdinLineResult{err: err}
					}
					return
				}
				h.stdinLineCh <- stdinLineResult{line: trimLineEnding(line)}
			}
		}()
	})
	return h.stdinLineCh
}

const (
	defaultDeterministicMillis int64 = 1700000000000
	maxRandomBytes                   = 64 * 1024 * 1024
)

// DefaultHostRuntime returns a HostRuntime wired to real OS capabilities for `sheer run`.
func DefaultHostRuntime() *HostRuntime {
	return NewHostRuntime(HostConfig{
		Stdout:  os.Stdout,
		Stderr:  os.Stderr,
		Stdin:   os.Stdin,
		AllowOS: true,
	})
}

// DeterministicHostRuntime returns an isolated, deterministic HostRuntime with
// AllowOS disabled and seeded PRNG enabled.
func DeterministicHostRuntime() *HostRuntime {
	return NewHostRuntime(HostConfig{
		AllowOS:         false,
		UseSeededRandom: true,
		RandomSeed:      1,
	})
}

// NewHostRuntime constructs an injectable HostRuntime from cfg.
func NewHostRuntime(cfg HostConfig) *HostRuntime {
	h := &HostRuntime{
		allowOS:         cfg.AllowOS,
		fsRoot:          cfg.FSRoot,
		nowMillis:       cfg.NowMillis,
		useSeededRandom: cfg.UseSeededRandom || !cfg.AllowOS,
		netConnect:      cfg.NetConnect,
		netSend:         cfg.NetSend,
	}

	if cfg.Env != nil {
		h.env = maps.Clone(cfg.Env)
	}
	if cfg.OverrideHostOp != nil {
		h.overrideHostOp = maps.Clone(cfg.OverrideHostOp)
	}

	if cfg.Stdout != nil {
		h.stdout = cfg.Stdout
	} else if cfg.AllowOS {
		h.stdout = os.Stdout
	} else {
		h.stdout = io.Discard
	}

	if cfg.Stderr != nil {
		h.stderr = cfg.Stderr
	} else if cfg.AllowOS {
		h.stderr = os.Stderr
	} else {
		h.stderr = io.Discard
	}

	if cfg.Stdin != nil {
		h.stdinReader = bufio.NewReader(cfg.Stdin)
	} else if cfg.AllowOS {
		h.stdinReader = bufio.NewReader(os.Stdin)
	} else {
		h.stdinReader = bufio.NewReader(bytes.NewReader(nil))
	}

	if h.useSeededRandom {
		s1 := uint64(cfg.RandomSeed)
		s2 := s1 ^ 0x9e3779b97f4a7c15
		h.rng = mathrand.New(mathrand.NewPCG(s1, s2))
	}

	if len(cfg.MemFS) > 0 {
		h.memFS = make([]NamedFile, len(cfg.MemFS))
		for i, f := range cfg.MemFS {
			cp := make([]byte, len(f.Data))
			copy(cp, f.Data)
			h.memFS[i] = NamedFile{Path: normalizeMemPath(f.Path), Data: cp}
		}
	}

	if cfg.HTTPTestRequests != nil {
		h.hasHTTPTestMode = true
		h.httpTestRequests = make([]HTTPRequest, len(cfg.HTTPTestRequests))
		for i, req := range cfg.HTTPTestRequests {
			reqCopy := req
			if len(req.Headers) > 0 {
				reqCopy.Headers = make([]HTTPHeader, len(req.Headers))
				copy(reqCopy.Headers, req.Headers)
			}
			h.httpTestRequests[i] = reqCopy
		}
	}

	return h
}

// CollectedHTTPResponses returns a snapshot copy of responses collected in HTTP test mode.
func (h *HostRuntime) CollectedHTTPResponses() []HTTPResponse {
	h.mu.Lock()
	defer h.mu.Unlock()
	out := make([]HTTPResponse, len(h.HTTPTestResponses))
	copy(out, h.HTTPTestResponses)
	return out
}

// InvokeHostOp dispatches a closed Host ABI v1 operation by its canonical HostOpID.
// If HostConfig.OverrideHostOp registered an override for id, it is invoked instead
// of the default host handler so tests can verify boundary contract enforcement.
func (h *HostRuntime) InvokeHostOp(
	ctx context.Context,
	id stdembed.HostOpID,
	args []Value,
	invokeCallback func(ctx context.Context, cb Value, args []Value) (Value, *TrapError),
) (Value, *TrapError) {
	if h != nil && h.overrideHostOp != nil {
		if fn, ok := h.overrideHostOp[id]; ok && fn != nil {
			return fn(ctx, args)
		}
	}
	if !SupportsHostOp(id) {
		return nil, NewTrap(TrapRuntime, cst.Span{}, fmt.Sprintf("unsupported Host ABI op %s", id.String()))
	}
	if h == nil && id != stdembed.HostOpHttpServerDefault {
		return nil, NewTrap(TrapUnhandledEffect, cst.Span{}, fmt.Sprintf("host runtime unavailable for Host ABI op %s", id.String()))
	}
	return hostOpHandlers[id](h, ctx, args, invokeCallback)
}

func evalHTTPServerDefault(args []Value) (Value, *TrapError) {
	if len(args) != 0 {
		return nil, NewTrap(TrapRuntime, cst.Span{}, fmt.Sprintf("HttpServer.default expects 0 arguments, got %d", len(args)))
	}
	return &StructVal{
		Module: "std.net.http",
		Name:   "HttpServer",
	}, nil
}

// RootHandler returns the built-in root HandlerVal ONLY for Sheer's 6 standard
// root effects (`Env`, `Stdio`, `Fs`, `Net`, `Clock`, `Random`).
// It explicitly rejects `std.net.http.Http` and all other effects.
func (h *HostRuntime) RootHandler(modPath, effectName string) (*HandlerVal, bool) {
	if !stdembed.IsRootEffectModule(modPath, effectName) {
		return nil, false
	}
	return &HandlerVal{
		EffectMod:  modPath,
		EffectName: effectName,
		Host:       h,
		HostOp: func(ctx context.Context, opName string, args []Value) (Value, *TrapError) {
			entry, ok := stdembed.LookupEffectHostOp(modPath, effectName, opName)
			if !ok {
				return nil, NewTrap(TrapRuntime, cst.Span{}, fmt.Sprintf("unknown %s operation `%s`", effectName, opName))
			}
			return h.InvokeHostOp(ctx, entry.ID, args, nil)
		},
	}, true
}

// HTTPServerHandler returns the built-in `impl Http for HttpServer effects { Net }` handler.
func (h *HostRuntime) HTTPServerHandler(invokeCallback func(ctx context.Context, cb Value, args []Value) (Value, *TrapError)) *HandlerVal {
	return &HandlerVal{
		EffectMod:  "std.net.http",
		EffectName: "Http",
		Concrete: &StructVal{
			Module: "std.net.http",
			Name:   "HttpServer",
		},
		Host: h,
		HostOp: func(ctx context.Context, opName string, args []Value) (Value, *TrapError) {
			entry, ok := stdembed.LookupImplHostOp("std.net.http", "Http", "HttpServer", opName)
			if !ok {
				return nil, NewTrap(TrapRuntime, cst.Span{}, fmt.Sprintf("unknown Http operation `%s`", opName))
			}
			return h.InvokeHostOp(ctx, entry.ID, args, invokeCallback)
		},
	}
}

func checkCancelled(ctx context.Context) *TrapError {
	if ctx != nil && ctx.Err() != nil {
		return &TrapError{
			Code:    TrapCancelled,
			Message: fmt.Sprintf("task cancelled: %v", ctx.Err()),
		}
	}
	return nil
}

// -----------------------------------------------------------------------------
// Standard Root Effect Handlers
// -----------------------------------------------------------------------------

func (h *HostRuntime) execEnvGet(_ context.Context, args []Value) (Value, *TrapError) {
	if len(args) != 1 {
		return nil, NewTrap(TrapRuntime, cst.Span{}, fmt.Sprintf("Env.get expects 1 argument, got %d", len(args)))
	}
	nameVal, ok := args[0].(StringVal)
	if !ok {
		return nil, NewTrap(TrapRuntime, cst.Span{}, "Env.get expects a String name")
	}
	name := string(nameVal)

	h.mu.Lock()
	envMap := h.env
	allowOS := h.allowOS
	h.mu.Unlock()

	if envMap != nil {
		if val, found := envMap[name]; found {
			if !utf8.ValidString(val) {
				return NewErr(StringVal("invalid UTF-8 byte sequence")), nil
			}
			return NewOk(StringVal(val)), nil
		}
		return NewErr(StringVal(fmt.Sprintf("environment variable %q not set", name))), nil
	}
	if allowOS {
		if val, found := os.LookupEnv(name); found {
			if !utf8.ValidString(val) {
				return NewErr(StringVal("invalid UTF-8 byte sequence")), nil
			}
			return NewOk(StringVal(val)), nil
		}
	}
	return NewErr(StringVal(fmt.Sprintf("environment variable %q not set", name))), nil
}

func (h *HostRuntime) execStdioPrintln(_ context.Context, args []Value) (Value, *TrapError) {
	if len(args) != 1 {
		return nil, NewTrap(TrapRuntime, cst.Span{}, fmt.Sprintf("Stdio.println expects 1 argument, got %d", len(args)))
	}
	s, ok := args[0].(StringVal)
	if !ok {
		return nil, NewTrap(TrapRuntime, cst.Span{}, "Stdio.println expects a String")
	}
	h.mu.Lock()
	_, err := io.WriteString(h.stdout, string(s)+"\n")
	h.mu.Unlock()
	if err != nil {
		return nil, NewTrap(TrapRuntime, cst.Span{}, fmt.Sprintf("Stdio.println write failed: %v", err))
	}
	return UnitValue, nil
}

func (h *HostRuntime) execStdioPrint(_ context.Context, args []Value) (Value, *TrapError) {
	if len(args) != 1 {
		return nil, NewTrap(TrapRuntime, cst.Span{}, fmt.Sprintf("Stdio.print expects 1 argument, got %d", len(args)))
	}
	s, ok := args[0].(StringVal)
	if !ok {
		return nil, NewTrap(TrapRuntime, cst.Span{}, "Stdio.print expects a String")
	}
	h.mu.Lock()
	_, err := io.WriteString(h.stdout, string(s))
	h.mu.Unlock()
	if err != nil {
		return nil, NewTrap(TrapRuntime, cst.Span{}, fmt.Sprintf("Stdio.print write failed: %v", err))
	}
	return UnitValue, nil
}

func (h *HostRuntime) execStdioEprintln(_ context.Context, args []Value) (Value, *TrapError) {
	if len(args) != 1 {
		return nil, NewTrap(TrapRuntime, cst.Span{}, fmt.Sprintf("Stdio.eprintln expects 1 argument, got %d", len(args)))
	}
	s, ok := args[0].(StringVal)
	if !ok {
		return nil, NewTrap(TrapRuntime, cst.Span{}, "Stdio.eprintln expects a String")
	}
	h.mu.Lock()
	_, err := io.WriteString(h.stderr, string(s)+"\n")
	h.mu.Unlock()
	if err != nil {
		return nil, NewTrap(TrapRuntime, cst.Span{}, fmt.Sprintf("Stdio.eprintln write failed: %v", err))
	}
	return UnitValue, nil
}

func (h *HostRuntime) execStdioReadLine(ctx context.Context, args []Value) (Value, *TrapError) {
	if trap := checkCancelled(ctx); trap != nil {
		return nil, trap
	}
	if len(args) != 0 {
		return nil, NewTrap(TrapRuntime, cst.Span{}, fmt.Sprintf("Stdio.readLine expects 0 arguments, got %d", len(args)))
	}
	ch := h.ensureStdinReader()
	var (
		res stdinLineResult
		ok  bool
	)
	if ctx == nil || ctx.Done() == nil {
		res, ok = <-ch
	} else {
		select {
		case <-ctx.Done():
			return nil, NewTrap(TrapCancelled, cst.Span{}, "execution cancelled: "+ctx.Err().Error())
		case res, ok = <-ch:
		}
	}
	if !ok {
		if ctx != nil && ctx.Err() != nil {
			return nil, NewTrap(TrapCancelled, cst.Span{}, "execution cancelled: "+ctx.Err().Error())
		}
		return NewErr(StringVal("EOF")), nil
	}
	if res.err != nil {
		if ctx != nil && ctx.Err() != nil {
			return nil, NewTrap(TrapCancelled, cst.Span{}, "execution cancelled: "+ctx.Err().Error())
		}
		return NewErr(StringVal(sanitizeUTF8(res.err.Error()))), nil
	}
	if !utf8.ValidString(res.line) {
		return NewErr(StringVal("invalid UTF-8 byte sequence")), nil
	}
	return NewOk(StringVal(res.line)), nil
}

func normalizeMemPath(p string) string {
	cleaned := pathpkg.Clean(strings.ReplaceAll(p, "\\", "/"))
	return cleaned
}

func (h *HostRuntime) resolveOSPath(p string) (string, error) {
	if h.fsRoot == "" {
		return p, nil
	}
	rootAbs, err := filepath.Abs(h.fsRoot)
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
		return "", fmt.Errorf("path %q escapes FSRoot", p)
	}
	return targetAbs, nil
}

func (h *HostRuntime) execFsRead(ctx context.Context, opName string, asText bool, args []Value) (Value, *TrapError) {
	if trap := checkCancelled(ctx); trap != nil {
		return nil, trap
	}
	if len(args) != 1 {
		return nil, NewTrap(TrapRuntime, cst.Span{}, fmt.Sprintf("Fs.%s expects 1 argument, got %d", opName, len(args)))
	}
	pathVal, ok := args[0].(StringVal)
	if !ok {
		return nil, NewTrap(TrapRuntime, cst.Span{}, fmt.Sprintf("Fs.%s expects a String path", opName))
	}
	data, err := h.fsRead(string(pathVal))
	if err != nil {
		return NewErr(StringVal(sanitizeUTF8(err.Error()))), nil
	}
	if asText {
		if !utf8.Valid(data) {
			return NewErr(StringVal("invalid UTF-8 byte sequence")), nil
		}
		return NewOk(StringVal(string(data))), nil
	}
	return NewOk(&BytesVal{Data: data}), nil
}

func (h *HostRuntime) execFsWriteText(ctx context.Context, args []Value) (Value, *TrapError) {
	if trap := checkCancelled(ctx); trap != nil {
		return nil, trap
	}
	if len(args) != 2 {
		return nil, NewTrap(TrapRuntime, cst.Span{}, fmt.Sprintf("Fs.writeText expects 2 arguments, got %d", len(args)))
	}
	pathVal, ok1 := args[0].(StringVal)
	contentVal, ok2 := args[1].(StringVal)
	if !ok1 || !ok2 {
		return nil, NewTrap(TrapRuntime, cst.Span{}, "Fs.writeText expects (String, String)")
	}
	if err := h.fsWrite(string(pathVal), []byte(contentVal)); err != nil {
		return NewErr(StringVal(sanitizeUTF8(err.Error()))), nil
	}
	return NewOk(UnitValue), nil
}

func (h *HostRuntime) execFsWriteBytes(ctx context.Context, args []Value) (Value, *TrapError) {
	if trap := checkCancelled(ctx); trap != nil {
		return nil, trap
	}
	if len(args) != 2 {
		return nil, NewTrap(TrapRuntime, cst.Span{}, fmt.Sprintf("Fs.writeBytes expects 2 arguments, got %d", len(args)))
	}
	pathVal, ok1 := args[0].(StringVal)
	contentVal, ok2 := args[1].(*BytesVal)
	if !ok1 || !ok2 {
		return nil, NewTrap(TrapRuntime, cst.Span{}, "Fs.writeBytes expects (String, Bytes)")
	}
	var data []byte
	if contentVal != nil {
		data = contentVal.Data
	}
	if err := h.fsWrite(string(pathVal), data); err != nil {
		return NewErr(StringVal(sanitizeUTF8(err.Error()))), nil
	}
	return NewOk(UnitValue), nil
}

func (h *HostRuntime) execFsExists(ctx context.Context, args []Value) (Value, *TrapError) {
	if trap := checkCancelled(ctx); trap != nil {
		return nil, trap
	}
	if len(args) != 1 {
		return nil, NewTrap(TrapRuntime, cst.Span{}, fmt.Sprintf("Fs.exists expects 1 argument, got %d", len(args)))
	}
	pathVal, ok := args[0].(StringVal)
	if !ok {
		return nil, NewTrap(TrapRuntime, cst.Span{}, "Fs.exists expects a String path")
	}
	exists, err := h.fsExists(string(pathVal))
	if err != nil {
		return NewErr(StringVal(sanitizeUTF8(err.Error()))), nil
	}
	return NewOk(BoolVal(exists)), nil
}

func (h *HostRuntime) fsRead(p string) ([]byte, error) {
	if !h.allowOS {
		norm := normalizeMemPath(p)
		h.mu.Lock()
		defer h.mu.Unlock()
		for _, f := range h.memFS {
			if f.Path == norm {
				cp := make([]byte, len(f.Data))
				copy(cp, f.Data)
				return cp, nil
			}
		}
		return nil, fmt.Errorf("file not found: %s", p)
	}
	resolved, err := h.resolveOSPath(p)
	if err != nil {
		return nil, err
	}
	return os.ReadFile(resolved)
}

func (h *HostRuntime) fsWrite(p string, data []byte) error {
	if !h.allowOS {
		norm := normalizeMemPath(p)
		cp := make([]byte, len(data))
		copy(cp, data)
		h.mu.Lock()
		defer h.mu.Unlock()
		for i := range h.memFS {
			if h.memFS[i].Path == norm {
				h.memFS[i].Data = cp
				return nil
			}
		}
		h.memFS = append(h.memFS, NamedFile{Path: norm, Data: cp})
		return nil
	}
	resolved, err := h.resolveOSPath(p)
	if err != nil {
		return err
	}
	return os.WriteFile(resolved, data, 0o644)
}

func (h *HostRuntime) fsExists(p string) (bool, error) {
	if !h.allowOS {
		norm := normalizeMemPath(p)
		h.mu.Lock()
		defer h.mu.Unlock()
		for _, f := range h.memFS {
			if f.Path == norm {
				return true, nil
			}
		}
		return false, nil
	}
	resolved, err := h.resolveOSPath(p)
	if err != nil {
		return false, err
	}
	_, err = os.Stat(resolved)
	if err == nil {
		return true, nil
	}
	if os.IsNotExist(err) {
		return false, nil
	}
	return false, err
}

func (h *HostRuntime) execNetConnect(ctx context.Context, args []Value) (Value, *TrapError) {
	if trap := checkCancelled(ctx); trap != nil {
		return nil, trap
	}
	if len(args) != 1 {
		return nil, NewTrap(TrapRuntime, cst.Span{}, fmt.Sprintf("Net.connect expects 1 argument, got %d", len(args)))
	}
	addrVal, ok := args[0].(StringVal)
	if !ok {
		return nil, NewTrap(TrapRuntime, cst.Span{}, "Net.connect expects a String address")
	}
	addr := string(addrVal)
	if h.netConnect != nil {
		if err := h.netConnect(ctx, addr); err != nil {
			if ctx != nil && ctx.Err() != nil {
				return nil, NewTrap(TrapCancelled, cst.Span{}, "execution cancelled: "+ctx.Err().Error())
			}
			return NewErr(StringVal(sanitizeUTF8(err.Error()))), nil
		}
		if ctx != nil && ctx.Err() != nil {
			return nil, NewTrap(TrapCancelled, cst.Span{}, "execution cancelled: "+ctx.Err().Error())
		}
		return NewOk(UnitValue), nil
	}
	if !h.allowOS {
		return NewErr(StringVal("network access disabled in deterministic host")), nil
	}
	dialCtx := ctx
	if dialCtx == nil {
		dialCtx = context.Background()
	}
	var d net.Dialer
	conn, err := d.DialContext(dialCtx, "tcp", addr)
	if err != nil {
		if ctx != nil && ctx.Err() != nil {
			return nil, NewTrap(TrapCancelled, cst.Span{}, "execution cancelled: "+ctx.Err().Error())
		}
		return NewErr(StringVal(sanitizeUTF8(err.Error()))), nil
	}
	_ = conn.Close()
	if ctx != nil && ctx.Err() != nil {
		return nil, NewTrap(TrapCancelled, cst.Span{}, "execution cancelled: "+ctx.Err().Error())
	}
	return NewOk(UnitValue), nil
}

func (h *HostRuntime) execNetSend(ctx context.Context, args []Value) (Value, *TrapError) {
	if trap := checkCancelled(ctx); trap != nil {
		return nil, trap
	}
	if len(args) != 2 {
		return nil, NewTrap(TrapRuntime, cst.Span{}, fmt.Sprintf("Net.send expects 2 arguments, got %d", len(args)))
	}
	addrVal, ok1 := args[0].(StringVal)
	payloadVal, ok2 := args[1].(*BytesVal)
	if !ok1 || !ok2 {
		return nil, NewTrap(TrapRuntime, cst.Span{}, "Net.send expects (String, Bytes)")
	}
	var payload []byte
	if payloadVal != nil {
		payload = payloadVal.Data
	}
	if h.netSend != nil {
		resp, err := h.netSend(ctx, string(addrVal), payload)
		if err != nil {
			if ctx != nil && ctx.Err() != nil {
				return nil, NewTrap(TrapCancelled, cst.Span{}, "execution cancelled: "+ctx.Err().Error())
			}
			return NewErr(StringVal(sanitizeUTF8(err.Error()))), nil
		}
		if ctx != nil && ctx.Err() != nil {
			return nil, NewTrap(TrapCancelled, cst.Span{}, "execution cancelled: "+ctx.Err().Error())
		}
		cp := make([]byte, len(resp))
		copy(cp, resp)
		return NewOk(&BytesVal{Data: cp}), nil
	}
	if !h.allowOS {
		return NewErr(StringVal("network access disabled in deterministic host")), nil
	}
	dialCtx := ctx
	if dialCtx == nil {
		dialCtx = context.Background()
	}
	var d net.Dialer
	conn, err := d.DialContext(dialCtx, "tcp", string(addrVal))
	if err != nil {
		if ctx != nil && ctx.Err() != nil {
			return nil, NewTrap(TrapCancelled, cst.Span{}, "execution cancelled: "+ctx.Err().Error())
		}
		return NewErr(StringVal(sanitizeUTF8(err.Error()))), nil
	}
	defer conn.Close()
	if ctx != nil {
		stop := context.AfterFunc(ctx, func() {
			_ = conn.Close()
		})
		defer stop()
		if deadline, ok := ctx.Deadline(); ok {
			_ = conn.SetDeadline(deadline)
		}
	}
	if _, err := conn.Write(payload); err != nil {
		if ctx != nil && ctx.Err() != nil {
			return nil, NewTrap(TrapCancelled, cst.Span{}, "execution cancelled: "+ctx.Err().Error())
		}
		return NewErr(StringVal(sanitizeUTF8(err.Error()))), nil
	}
	if tc, ok := conn.(*net.TCPConn); ok {
		_ = tc.CloseWrite()
	}
	resp, err := io.ReadAll(conn)
	if err != nil {
		if ctx != nil && ctx.Err() != nil {
			return nil, NewTrap(TrapCancelled, cst.Span{}, "execution cancelled: "+ctx.Err().Error())
		}
		return NewErr(StringVal(sanitizeUTF8(err.Error()))), nil
	}
	if ctx != nil && ctx.Err() != nil {
		return nil, NewTrap(TrapCancelled, cst.Span{}, "execution cancelled: "+ctx.Err().Error())
	}
	return NewOk(&BytesVal{Data: resp}), nil
}

func (h *HostRuntime) execClockNowMillis(_ context.Context, args []Value) (Value, *TrapError) {
	if len(args) != 0 {
		return nil, NewTrap(TrapRuntime, cst.Span{}, fmt.Sprintf("Clock.nowMillis expects 0 arguments, got %d", len(args)))
	}
	h.mu.Lock()
	nowFn := h.nowMillis
	allowOS := h.allowOS
	h.mu.Unlock()

	if nowFn != nil {
		return Int64Val(nowFn()), nil
	}
	if allowOS {
		return Int64Val(time.Now().UnixMilli()), nil
	}
	return Int64Val(defaultDeterministicMillis), nil
}

func (h *HostRuntime) execRandomNextInt32(_ context.Context, args []Value) (Value, *TrapError) {
	if len(args) != 0 {
		return nil, NewTrap(TrapRuntime, cst.Span{}, fmt.Sprintf("Random.nextInt32 expects 0 arguments, got %d", len(args)))
	}
	if h.useSeededRandom {
		h.mu.Lock()
		v := int32(h.rng.Uint32())
		h.mu.Unlock()
		return Int32Val(v), nil
	}
	var buf [4]byte
	if _, err := io.ReadFull(cryptorand.Reader, buf[:]); err != nil {
		return nil, NewTrap(TrapRuntime, cst.Span{}, fmt.Sprintf("Random.nextInt32 failed: %v", err))
	}
	return Int32Val(int32(binary.LittleEndian.Uint32(buf[:]))), nil
}

func (h *HostRuntime) execRandomNextInt64(_ context.Context, args []Value) (Value, *TrapError) {
	if len(args) != 0 {
		return nil, NewTrap(TrapRuntime, cst.Span{}, fmt.Sprintf("Random.nextInt64 expects 0 arguments, got %d", len(args)))
	}
	if h.useSeededRandom {
		h.mu.Lock()
		v := int64(h.rng.Uint64())
		h.mu.Unlock()
		return Int64Val(v), nil
	}
	var buf [8]byte
	if _, err := io.ReadFull(cryptorand.Reader, buf[:]); err != nil {
		return nil, NewTrap(TrapRuntime, cst.Span{}, fmt.Sprintf("Random.nextInt64 failed: %v", err))
	}
	return Int64Val(int64(binary.LittleEndian.Uint64(buf[:]))), nil
}

func (h *HostRuntime) execRandomNextBytes(_ context.Context, args []Value) (Value, *TrapError) {
	if len(args) != 1 {
		return nil, NewTrap(TrapRuntime, cst.Span{}, fmt.Sprintf("Random.nextBytes expects 1 argument, got %d", len(args)))
	}
	lenVal, ok := args[0].(Int32Val)
	if !ok {
		return nil, NewTrap(TrapRuntime, cst.Span{}, "Random.nextBytes expects an Int32 length")
	}
	if lenVal < 0 {
		return nil, NewTrap(TrapBounds, cst.Span{}, fmt.Sprintf("Random.nextBytes negative length: %d", lenVal))
	}
	if lenVal > maxRandomBytes {
		return nil, NewTrap(TrapBounds, cst.Span{}, fmt.Sprintf("Random.nextBytes requested byte count %d exceeds safe limit %d", lenVal, maxRandomBytes))
	}
	out := make([]byte, int(lenVal))
	if h.useSeededRandom {
		h.mu.Lock()
		for i := 0; i < len(out); i += 8 {
			word := h.rng.Uint64()
			var tmp [8]byte
			binary.LittleEndian.PutUint64(tmp[:], word)
			copy(out[i:], tmp[:])
		}
		h.mu.Unlock()
		return &BytesVal{Data: out}, nil
	}
	if _, err := io.ReadFull(cryptorand.Reader, out); err != nil {
		return nil, NewTrap(TrapRuntime, cst.Span{}, fmt.Sprintf("Random.nextBytes failed: %v", err))
	}
	return &BytesVal{Data: out}, nil
}

// -----------------------------------------------------------------------------
// Standard HTTP Server Adapter (`impl Http for HttpServer effects { Net }`)
// -----------------------------------------------------------------------------

func (h *HostRuntime) execHTTPListen(
	ctx context.Context,
	args []Value,
	invokeCallback func(ctx context.Context, cb Value, args []Value) (Value, *TrapError),
) (Value, *TrapError) {
	if trap := checkCancelled(ctx); trap != nil {
		return nil, trap
	}
	if len(args) != 2 {
		return nil, NewTrap(TrapRuntime, cst.Span{}, fmt.Sprintf("Http.listen expects 2 arguments, got %d", len(args)))
	}
	addrVal, ok := args[0].(StringVal)
	if !ok {
		return nil, NewTrap(TrapRuntime, cst.Span{}, "Http.listen expects a String addr")
	}
	cb := args[1]
	if invokeCallback == nil {
		return nil, NewTrap(TrapRuntime, cst.Span{}, "Http.listen callback invoker is nil")
	}

	if h.hasHTTPTestMode {
		h.mu.Lock()
		reqs := make([]HTTPRequest, len(h.httpTestRequests))
		copy(reqs, h.httpTestRequests)
		h.mu.Unlock()

		for _, req := range reqs {
			if trap := checkCancelled(ctx); trap != nil {
				return nil, trap
			}
			respVal, trap := invokeCallback(ctx, cb, []Value{HTTPRequestToValue(req)})
			if trap != nil {
				return nil, trap
			}
			resp, ok := ValueToHTTPResponse(respVal)
			if !ok {
				return nil, NewTrap(TrapRuntime, cst.Span{}, "Http.listen handler did not return a valid HttpResponse")
			}
			if resp.Status < 100 || resp.Status > 599 {
				resp.Status = http.StatusInternalServerError
			}
			h.mu.Lock()
			h.HTTPTestResponses = append(h.HTTPTestResponses, resp)
			h.mu.Unlock()
		}
		return NewOk(UnitValue), nil
	}

	if !h.allowOS {
		return NewErr(StringVal("Http.listen disabled in deterministic host without HTTPTestRequests")), nil
	}

	ln, err := net.Listen("tcp", string(addrVal))
	if err != nil {
		return NewErr(StringVal(sanitizeUTF8(err.Error()))), nil
	}
	defer ln.Close()

	if h.onHTTPListen != nil {
		h.onHTTPListen(ln.Addr().String())
	}

	baseCtx := ctx
	if baseCtx == nil {
		baseCtx = context.Background()
	}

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
			if r.Context().Err() != nil {
				http.Error(w, "service shutting down", http.StatusServiceUnavailable)
				return
			}
			var headers []HTTPHeader
			for _, k := range slices.Sorted(maps.Keys(r.Header)) {
				headers = append(headers, HTTPHeader{
					Key:   sanitizeUTF8(k),
					Value: sanitizeUTF8(strings.Join(r.Header[k], ", ")),
				})
			}
			req := HTTPRequest{
				Method:  sanitizeUTF8(r.Method),
				Path:    sanitizeUTF8(r.URL.Path),
				Body:    sanitizeUTF8(string(bodyBytes)),
				Headers: headers,
			}
			respVal, trap := invokeCallback(r.Context(), cb, []Value{HTTPRequestToValue(req)})
			if trap != nil {
				http.Error(w, trap.Error(), http.StatusInternalServerError)
				return
			}
			resp, ok := ValueToHTTPResponse(respVal)
			if !ok {
				http.Error(w, "invalid HttpResponse value", http.StatusInternalServerError)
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
	if ctx != nil {
		go func() {
			defer close(shutdownDone)
			select {
			case <-ctx.Done():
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
		return NewOk(UnitValue), nil
	}
	return NewErr(StringVal(sanitizeUTF8(serveErr.Error()))), nil
}
