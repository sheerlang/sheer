package interp

import (
	"context"
	"fmt"
	"slices"
	"strings"
	"sync"
	"sync/atomic"
	"time"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/sir"
)

const defaultMaxCallDepth = 1024

// Options configures a Sheer reference interpreter Runtime.
type Options struct {
	Host         *HostRuntime    // nil -> DefaultHostRuntime() for RunMain; IGNORED (always nil) for RunTests
	StepLimit    int64           // 0 = unlimited; >0 traps with SHR-TRAP-STEP-LIMIT
	MaxCallDepth int             // default 1024; traps with SHR-TRAP-STACK-OVERFLOW on infinite recursion
	Context      context.Context // default context.Background()
}

// TestResult records the deterministic outcome of executing a single `@test` function.
type TestResult struct {
	Module   string
	Name     string
	File     string
	Passed   bool
	Trap     *TrapError
	Duration time.Duration
}

// TestSummary aggregates all `@test` results in deterministic order.
type TestSummary struct {
	Results []TestResult
	Passed  int
	Failed  int
}

type constEvalWaiter struct {
	done chan struct{}
}

// Runtime executes a type-checked SIR Program deterministically.
type Runtime struct {
	prog         *sir.Program
	host         *HostRuntime
	stepLimit    int64
	maxCallDepth int
	baseCtx      context.Context

	prodLinked []*sir.Module
	testLinked []*sir.Module

	// Declaration lookup indexes keyed by "modPath.Name" (point lookups only; never ranged over).
	typeDeclIndex   map[string]*cst.TypeDecl
	actorDeclIndex  map[string]*cst.ActorDecl
	constDeclIndex  map[string]*cst.ConstDecl
	effectDeclIndex map[string]*cst.EffectDecl

	// Module-level evaluated constant cache (immutable Values; point lookups only; never ranged over).
	constMu       sync.Mutex
	constCache    map[string]Value
	constInFlight map[string]*constEvalWaiter
}

// execState holds per-execution runtime state shared across a call tree and its spawned tasks.
type execState struct {
	rt             *Runtime
	host           *HostRuntime // strictly nil during RunTests!
	allowTestImpls bool
	stepCount      atomic.Int64
	stepLimit      int64
	maxCallDepth   int
}

func declKey(modPath, name string) string {
	if modPath == "" {
		return name
	}
	return modPath + "." + name
}

// New validates prog (rejecting any program with SIR error diagnostics), builds
// deterministic declaration indexes, and evaluates all module-level `const`
// declarations in deterministic dependency order.
func New(prog *sir.Program, opts Options) (*Runtime, error) {
	if prog == nil {
		return nil, fmt.Errorf("interp.New: nil SIR program")
	}
	if cst.HasErrors(prog.Diagnostics) {
		var msgs []string
		for _, d := range prog.Diagnostics {
			if d.Severity == cst.SeverityError {
				msgs = append(msgs, d.String())
			}
		}
		return nil, fmt.Errorf("cannot execute program with semantic errors:\n%s", strings.Join(msgs, "\n"))
	}

	maxDepth := opts.MaxCallDepth
	if maxDepth <= 0 {
		maxDepth = defaultMaxCallDepth
	}
	baseCtx := opts.Context
	if baseCtx == nil {
		baseCtx = context.Background()
	}

	prodLinked := sir.LinkedModules(prog, sir.LinkOptions{IncludeTests: false})
	testLinked := sir.LinkedModules(prog, sir.LinkOptions{IncludeTests: true})

	r := &Runtime{
		prog:            prog,
		host:            opts.Host,
		stepLimit:       opts.StepLimit,
		maxCallDepth:    maxDepth,
		baseCtx:         baseCtx,
		prodLinked:      prodLinked,
		testLinked:      testLinked,
		typeDeclIndex:   make(map[string]*cst.TypeDecl),
		actorDeclIndex:  make(map[string]*cst.ActorDecl),
		constDeclIndex:  make(map[string]*cst.ConstDecl),
		effectDeclIndex: make(map[string]*cst.EffectDecl),
		constCache:      make(map[string]Value),
		constInFlight:   make(map[string]*constEvalWaiter),
	}

	// Build AST declaration indexes for all test-linked modules (prodLinked ⊆ testLinked)
	// and embedded std.* modules in deterministic module & declaration order.
	indexModDecls := func(mod *sir.Module) {
		if mod == nil || mod.File == nil {
			return
		}
		for _, decl := range mod.File.Decls {
			if decl == nil {
				continue
			}
			switch d := decl.(type) {
			case *cst.TypeDecl:
				r.typeDeclIndex[declKey(mod.Path, d.Name)] = d
			case *cst.ActorDecl:
				r.actorDeclIndex[declKey(mod.Path, d.Name)] = d
			case *cst.ConstDecl:
				r.constDeclIndex[declKey(mod.Path, d.Name)] = d
			case *cst.EffectDecl:
				r.effectDeclIndex[declKey(mod.Path, d.Name)] = d
			}
		}
	}
	for _, mod := range prog.StdModules {
		indexModDecls(mod)
	}
	for _, mod := range r.testLinked {
		indexModDecls(mod)
	}

	// Eagerly evaluate module-level constants ONLY for production-linked modules
	// (P0-2: Verified Set = Linked Set; unreachable external modules and test-only
	// modules are never initialized here).
	// Constants are strictly pure (effects {}), so host and EffectEnv are nil.
	initExec := r.newExecState(nil, false)
	for _, mod := range r.prodLinked {
		if mod == nil || mod.File == nil {
			continue
		}
		for _, constName := range mod.ConstOrder {
			if _, trap := r.evalConst(initExec, baseCtx, mod.Path, constName, nil); trap != nil {
				return nil, fmt.Errorf("failed to initialize const %s.%s: %s", mod.Path, constName, trap.Error())
			}
		}
	}

	return r, nil
}

func (r *Runtime) newExecState(host *HostRuntime, allowTestImpls bool) *execState {
	return &execState{
		rt:             r,
		host:           host,
		allowTestImpls: allowTestImpls,
		stepLimit:      r.stepLimit,
		maxCallDepth:   r.maxCallDepth,
	}
}

func (r *Runtime) resolveContext(ctx context.Context) context.Context {
	if ctx != nil {
		return ctx
	}
	if r.baseCtx != nil {
		return r.baseCtx
	}
	return context.Background()
}

// evalConst lazily evaluates and caches a module-level constant in dependency order.
// Cycles are tracked per goroutine via constStack so concurrent `spawn` tasks
// reading the same constant synchronize cleanly instead of reporting false cycles.
func (r *Runtime) evalConst(exec *execState, ctx context.Context, modPath, constName string, constStack []string) (Value, *TrapError) {
	key := declKey(modPath, constName)
	if slices.Contains(constStack, key) {
		return nil, NewTrap(TrapRuntime, cst.Span{}, fmt.Sprintf("cyclic constant initialization involving `%s`", key))
	}

	var waiter *constEvalWaiter
	for {
		r.constMu.Lock()
		if cached, ok := r.constCache[key]; ok {
			r.constMu.Unlock()
			return cached.Clone(), nil
		}
		if existing, ok := r.constInFlight[key]; ok && existing != nil {
			r.constMu.Unlock()
			select {
			case <-existing.done:
				continue
			case <-ctx.Done():
				return nil, NewTrap(TrapCancelled, cst.Span{}, fmt.Sprintf("constant evaluation cancelled: %v", ctx.Err()))
			}
		}
		waiter = &constEvalWaiter{done: make(chan struct{})}
		r.constInFlight[key] = waiter
		r.constMu.Unlock()
		break
	}

	finish := func(val Value) {
		r.constMu.Lock()
		if val != nil {
			r.constCache[key] = val
		}
		delete(r.constInFlight, key)
		close(waiter.done)
		r.constMu.Unlock()
	}

	mod := r.prog.CanonicalModule(modPath)
	cd := r.constDeclIndex[key]
	if mod == nil || cd == nil {
		finish(nil)
		return nil, NewTrap(TrapRuntime, cst.Span{}, fmt.Sprintf("unknown constant `%s`", key))
	}

	nextStack := make([]string, len(constStack)+1)
	copy(nextStack, constStack)
	nextStack[len(constStack)] = key

	frame := &evalFrame{
		exec:       exec,
		ctx:        ctx,
		mod:        mod,
		scope:      &evalScope{},
		constStack: nextStack,
	}
	val, flow, trap := frame.evalExpr(cd.Value)
	if trap != nil {
		finish(nil)
		return nil, trap.WithLocation(mod.FilePath, cd.Span)
	}
	if flow.isReturn {
		finish(nil)
		return nil, NewTrap(TrapRuntime, cd.Span, fmt.Sprintf("unexpected return inside constant `%s`", key)).WithLocation(mod.FilePath, cd.Span)
	}

	frozen := cloneVal(val)
	finish(frozen)
	return frozen.Clone(), nil
}

// RunMain locates `pub fn main()` in modPath (or the unique package `pub fn main()`
// when modPath == ""), wires ONLY the exact subset of Sheer's 6 standard root
// effects explicitly declared on `main()`, and executes `main()`.
func (r *Runtime) RunMain(ctx context.Context, modPath string) (Value, *TrapError) {
	ctx = r.resolveContext(ctx)

	var targetMod *sir.Module
	var mainSig *sir.FnSig

	if modPath != "" {
		mod := r.prog.CanonicalModule(modPath)
		if mod == nil || mod.File == nil || mod.IsEmbeddedStd() {
			return nil, NewTrap(TrapRuntime, cst.Span{}, fmt.Sprintf("module %q not found", modPath))
		}
		if mod.IsExternal {
			return nil, NewTrap(TrapRuntime, cst.Span{},
				fmt.Sprintf("SHR-RUN-DEP-MAIN: cannot run main() from external dependency module %q", modPath))
		}
		if mod.IsTestFile {
			return nil, NewTrap(TrapRuntime, cst.Span{},
				fmt.Sprintf("cannot run main() from test file module %q", modPath))
		}
		sig, ok := mod.Fns["main"]
		if !ok || sig == nil || !sig.Pub {
			return nil, NewTrap(TrapRuntime, cst.Span{}, fmt.Sprintf("module %q has no `pub fn main()`", modPath))
		}
		targetMod = mod
		mainSig = sig
	} else {
		var foundMods []*sir.Module
		var foundSigs []*sir.FnSig
		for _, mod := range r.prodLinked {
			if mod == nil || mod.File == nil || mod.IsExternal || mod.IsTestFile || mod.IsEmbeddedStd() {
				continue
			}
			if sig, ok := mod.Fns["main"]; ok && sig != nil && sig.Pub {
				foundMods = append(foundMods, mod)
				foundSigs = append(foundSigs, sig)
			}
		}
		if len(foundSigs) == 0 {
			return nil, NewTrap(TrapRuntime, cst.Span{}, "no `pub fn main()` found in package")
		}
		if len(foundSigs) > 1 {
			names := make([]string, len(foundMods))
			for i, m := range foundMods {
				names[i] = m.Path
			}
			return nil, NewTrap(TrapRuntime, cst.Span{},
				fmt.Sprintf("multiple `pub fn main()` found (%s); specify module path", strings.Join(names, ", ")))
		}
		targetMod = foundMods[0]
		mainSig = foundSigs[0]
	}

	host := r.host
	if host == nil {
		host = DefaultHostRuntime()
	}
	exec := r.newExecState(host, targetMod.IsTestFile)

	// Wire ONLY the exact subset of the 6 standard root effects explicitly declared on `main()`.
	var rootBindings []EffectBinding
	if mainSig.Effects != nil {
		for _, atom := range mainSig.Effects.Atoms {
			if atom.Kind != sir.AtomNamed {
				continue
			}
			if hv, ok := host.RootHandler(atom.Module, atom.Name); ok && hv != nil {
				rootBindings = append(rootBindings, EffectBinding{
					EffectMod:  atom.Module,
					EffectName: atom.Name,
					Handler:    hv,
				})
			}
		}
	}
	var rootEnv *EffectEnv
	if len(rootBindings) > 0 {
		rootEnv = &EffectEnv{Bindings: rootBindings}
	}

	rootFrame := &evalFrame{
		exec:   exec,
		ctx:    ctx,
		mod:    targetMod,
		scope:  &evalScope{},
		effEnv: rootEnv,
	}
	var callSpan cst.Span
	if mainSig.Decl != nil {
		callSpan = mainSig.Decl.Span
	}
	ret, _, _, trap := rootFrame.callFnSig(targetMod, mainSig, nil, nil, rootEnv, nil, nil, callSpan)
	if trap != nil {
		return nil, trap.WithLocation(targetMod.FilePath, callSpan)
	}
	return ret, nil
}

// RunTests discovers all `@test` functions across non-builtin, non-external modules
// in deterministic order (`Module.Path`, then `FnOrder`), optionally filtering by
// substring on `Module + "." + Name`, and executes each test in strict isolation
// with ZERO OS/host root effects (`EffectEnv = nil`, `host = nil`).
func (r *Runtime) RunTests(ctx context.Context, filter string) TestSummary {
	ctx = r.resolveContext(ctx)
	var summary TestSummary

	// Lazily initialize constants for any test-linked modules not already evaluated
	// in interp.New (root *_test.sheer modules and test-only dependencies).
	initExec := r.newExecState(nil, true)
	for _, mod := range r.testLinked {
		if mod == nil || mod.File == nil {
			continue
		}
		for _, constName := range mod.ConstOrder {
			if _, trap := r.evalConst(initExec, ctx, mod.Path, constName, nil); trap != nil {
				summary.Results = append(summary.Results, TestResult{
					Module: mod.Path,
					Name:   "<const init: " + constName + ">",
					File:   mod.FilePath,
					Passed: false,
					Trap:   trap,
				})
				summary.Failed++
				return summary
			}
		}
	}

	for _, mod := range r.testLinked {
		if mod == nil || mod.File == nil || mod.IsExternal || mod.IsEmbeddedStd() {
			continue
		}
		for _, fnName := range mod.FnOrder {
			sig := mod.Fns[fnName]
			if sig == nil || !sig.IsTest {
				continue
			}
			fullName := mod.Path + "." + sig.Name
			if filter != "" && !strings.Contains(fullName, filter) {
				continue
			}

			// Copy already-evaluated pure module constants in deterministic order so
			// concurrent `spawn` tasks inside `@test` never race on lazy const init.
			constCacheCopy := make(map[string]Value)
			r.constMu.Lock()
			for _, m := range r.testLinked {
				if m == nil {
					continue
				}
				for _, cname := range m.ConstOrder {
					k := declKey(m.Path, cname)
					if v, ok := r.constCache[k]; ok {
						constCacheCopy[k] = cloneVal(v)
					}
				}
			}
			r.constMu.Unlock()

			// Isolated per-test runtime state: host is strictly nil and EffectEnv is strictly nil.
			isolatedRT := &Runtime{
				prog:            r.prog,
				host:            nil,
				stepLimit:       r.stepLimit,
				maxCallDepth:    r.maxCallDepth,
				baseCtx:         ctx,
				prodLinked:      r.prodLinked,
				testLinked:      r.testLinked,
				typeDeclIndex:   r.typeDeclIndex,
				actorDeclIndex:  r.actorDeclIndex,
				constDeclIndex:  r.constDeclIndex,
				effectDeclIndex: r.effectDeclIndex,
				constCache:      constCacheCopy,
				constInFlight:   make(map[string]*constEvalWaiter),
			}
			exec := isolatedRT.newExecState(nil, true)
			rootFrame := &evalFrame{
				exec:   exec,
				ctx:    ctx,
				mod:    mod,
				scope:  &evalScope{},
				effEnv: nil,
			}

			var callSpan cst.Span
			if sig.Decl != nil {
				callSpan = sig.Decl.Span
			}

			start := time.Now()
			retVal, _, _, trap := rootFrame.callFnSig(mod, sig, nil, nil, nil, nil, nil, callSpan)
			dur := time.Since(start)
			if trap == nil {
				if ev, ok := retVal.(*EnumVal); ok && ev != nil && ev.Module == "" && ev.EnumName == "Result" && ev.Variant == "Err" {
					payload := ""
					if len(ev.Payload) == 1 && ev.Payload[0] != nil {
						payload = ev.Payload[0].String()
					} else if len(ev.Payload) > 1 {
						parts := make([]string, len(ev.Payload))
						for i, p := range ev.Payload {
							if p != nil {
								parts[i] = p.String()
							}
						}
						payload = strings.Join(parts, ", ")
					}
					trap = NewTrap(TrapRuntime, callSpan, fmt.Sprintf("@test returned Err(%s)", payload))
				}
			}
			if trap != nil {
				trap = trap.WithLocation(mod.FilePath, callSpan)
			}

			res := TestResult{
				Module:   mod.Path,
				Name:     sig.Name,
				File:     mod.FilePath,
				Passed:   trap == nil,
				Trap:     trap,
				Duration: dur,
			}
			summary.Results = append(summary.Results, res)
			if res.Passed {
				summary.Passed++
			} else {
				summary.Failed++
			}
		}
	}

	return summary
}

// EvalFunction directly invokes a function, associated function (`Type.fn`), or
// value/actor method in modPath with cloned arguments, full contract checking,
// and the provided scoped EffectEnv.
func (r *Runtime) EvalFunction(ctx context.Context, modPath, fnName string, args []Value, effEnv *EffectEnv) (Value, *TrapError) {
	ctx = r.resolveContext(ctx)
	mod := r.prog.CanonicalModule(modPath)
	if mod == nil {
		return nil, NewTrap(TrapRuntime, cst.Span{}, fmt.Sprintf("module %q not found", modPath))
	}

	sig, trap := r.resolveCallableFn(mod, fnName)
	if trap != nil {
		return nil, trap
	}

	var callSpan cst.Span
	if sig.Decl != nil {
		callSpan = sig.Decl.Span
	}

	clonedArgs := make([]Value, len(args))
	for i, a := range args {
		clonedArgs[i] = cloneVal(a)
	}

	exec := r.newExecState(r.host, mod.IsTestFile)
	rootFrame := &evalFrame{
		exec:   exec,
		ctx:    ctx,
		mod:    mod,
		scope:  &evalScope{},
		effEnv: effEnv,
	}

	// If invoking a method (`HasSelf`), args[0] is `self` and args[1:] are regular args.
	if sig.HasSelf {
		if len(clonedArgs) == 0 {
			return nil, NewTrap(TrapRuntime, callSpan,
				fmt.Sprintf("method `%s.%s` requires a `self` receiver argument", modPath, fnName)).WithLocation(mod.FilePath, callSpan)
		}
		selfVal := clonedArgs[0]
		restArgs := clonedArgs[1:]
		return rootFrame.invokeResolvedMethod(mod, sig, selfVal, restArgs, effEnv, callSpan)
	}

	wrappedArgs, wrapTrap := rootFrame.wrapModeBArgs(sig, nil, clonedArgs, effEnv, callSpan)
	if wrapTrap != nil {
		return nil, wrapTrap.WithLocation(mod.FilePath, callSpan)
	}
	calleeRowEnv, calleeTypeEnv := rootFrame.computeCallEnvs(sig, nil, nil, nil, wrappedArgs)
	ret, _, _, callTrap := rootFrame.callFnSig(mod, sig, nil, wrappedArgs, effEnv, calleeRowEnv, calleeTypeEnv, callSpan)
	if callTrap != nil {
		return nil, callTrap.WithLocation(mod.FilePath, callSpan)
	}
	return ret, nil
}

// EvalMethod directly invokes a value method or actor method (`@exclusive` or
// non-`@exclusive`) on recv in modPath with cloned arguments, full contract
// checking, and the provided scoped EffectEnv.
func (r *Runtime) EvalMethod(ctx context.Context, recv Value, modPath, methodName string, args []Value, effEnv *EffectEnv) (Value, *TrapError) {
	ctx = r.resolveContext(ctx)
	mod := r.prog.CanonicalModule(modPath)
	if mod == nil {
		return nil, NewTrap(TrapRuntime, cst.Span{}, fmt.Sprintf("module %q not found", modPath))
	}

	var sig *sir.FnSig
	if _, recvTypeName, ok := runtimeTypeIdentity(recv); ok && recvTypeName != "" && !strings.ContainsRune(methodName, '.') {
		if td, found := mod.Types[recvTypeName]; found && td != nil {
			for _, m := range td.Methods {
				if m != nil && m.Name == methodName {
					sig = m
					break
				}
			}
		}
	}
	if sig == nil {
		var trap *TrapError
		sig, trap = r.resolveCallableFn(mod, methodName)
		if trap != nil {
			return nil, trap
		}
	}

	var callSpan cst.Span
	if sig.Decl != nil {
		callSpan = sig.Decl.Span
	}

	clonedArgs := make([]Value, len(args))
	for i, a := range args {
		clonedArgs[i] = cloneVal(a)
	}

	exec := r.newExecState(r.host, mod.IsTestFile)
	rootFrame := &evalFrame{
		exec:   exec,
		ctx:    ctx,
		mod:    mod,
		scope:  &evalScope{},
		effEnv: effEnv,
	}

	return rootFrame.invokeResolvedMethod(mod, sig, cloneVal(recv), clonedArgs, effEnv, callSpan)
}

func (f *evalFrame) invokeResolvedMethod(
	mod *sir.Module,
	sig *sir.FnSig,
	selfVal Value,
	args []Value,
	effEnv *EffectEnv,
	callSpan cst.Span,
) (Value, *TrapError) {
	wrappedArgs, wrapTrap := f.wrapModeBArgs(sig, nil, args, effEnv, callSpan)
	if wrapTrap != nil {
		return nil, wrapTrap.WithLocation(mod.FilePath, callSpan)
	}
	recvType := f.runtimeTypeOfVal(selfVal, nil)
	calleeRowEnv, calleeTypeEnv := f.computeCallEnvs(sig, recvType, nil, nil, wrappedArgs)

	if ah, isActor := selfVal.(*ActorHandle); isActor && ah != nil {
		if sig.IsExclusive {
			ret, _, exTrap := f.evalActorExclusive(ah, mod, sig, wrappedArgs, calleeTypeEnv, callSpan)
			if exTrap != nil {
				return nil, exTrap.WithLocation(mod.FilePath, callSpan)
			}
			return ret, nil
		}
		ret, _, neTrap := f.evalActorNonExclusive(ah, mod, sig, wrappedArgs, effEnv, calleeRowEnv, calleeTypeEnv, callSpan)
		if neTrap != nil {
			return nil, neTrap.WithLocation(mod.FilePath, callSpan)
		}
		return ret, nil
	}

	ret, _, _, callTrap := f.callFnSig(mod, sig, selfVal, wrappedArgs, effEnv, calleeRowEnv, calleeTypeEnv, callSpan)
	if callTrap != nil {
		return nil, callTrap.WithLocation(mod.FilePath, callSpan)
	}
	return ret, nil
}

func (r *Runtime) resolveCallableFn(mod *sir.Module, fnName string) (*sir.FnSig, *TrapError) {
	if sig, ok := mod.Fns[fnName]; ok && sig != nil {
		return sig, nil
	}
	if dot := strings.IndexByte(fnName, '.'); dot > 0 && dot+1 < len(fnName) {
		typeName := fnName[:dot]
		memberName := fnName[dot+1:]
		if td, ok := mod.Types[typeName]; ok && td != nil {
			for _, m := range td.Methods {
				if m != nil && m.Name == memberName {
					return m, nil
				}
			}
		}
		return nil, NewTrap(TrapRuntime, cst.Span{},
			fmt.Sprintf("function or method `%s` not found in module %q", fnName, mod.Path))
	}
	// Fallback: search value methods / associated functions declared in mod in deterministic TypeOrder.
	var matches []*sir.FnSig
	for _, typeName := range mod.TypeOrder {
		td := mod.Types[typeName]
		if td == nil {
			continue
		}
		for _, m := range td.Methods {
			if m != nil && m.Name == fnName {
				matches = append(matches, m)
			}
		}
	}
	if len(matches) == 1 {
		return matches[0], nil
	}
	if len(matches) > 1 {
		return nil, NewTrap(TrapRuntime, cst.Span{},
			fmt.Sprintf("ambiguous method %q in module %q; qualify as `TypeName.%s`", fnName, mod.Path, fnName))
	}
	return nil, NewTrap(TrapRuntime, cst.Span{},
		fmt.Sprintf("function %q not found in module %q", fnName, mod.Path))
}
