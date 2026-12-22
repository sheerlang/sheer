package codegen

import (
	"fmt"
	"go/format"
	"maps"
	"slices"
	"strconv"
	"strings"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/sir"
	"github.com/sheerlang/sheer/internal/stdembed"
)

// SupportsHostOp reports whether the Go codegen backend implements the closed
// Host ABI v1 operation identified by id.
func SupportsHostOp(id stdembed.HostOpID) bool {
	switch id {
	case stdembed.HostOpEnvGet,
		stdembed.HostOpStdioPrintln,
		stdembed.HostOpStdioPrint,
		stdembed.HostOpStdioEprintln,
		stdembed.HostOpStdioReadLine,
		stdembed.HostOpFsReadText,
		stdembed.HostOpFsWriteText,
		stdembed.HostOpFsReadBytes,
		stdembed.HostOpFsWriteBytes,
		stdembed.HostOpFsExists,
		stdembed.HostOpNetConnect,
		stdembed.HostOpNetSend,
		stdembed.HostOpClockNowMillis,
		stdembed.HostOpRandomNextInt32,
		stdembed.HostOpRandomNextInt64,
		stdembed.HostOpRandomNextBytes,
		stdembed.HostOpHttpServerListen,
		stdembed.HostOpHttpServerDefault:
		return true
	default:
		return false
	}
}

// fileBuilder accumulates Go source code and tracks stdlib imports for a single
// emitted `.go` file so every emitted file has zero unused imports.
type fileBuilder struct {
	imports map[string]bool
	buf     strings.Builder
}

func newFileBuilder() *fileBuilder {
	return &fileBuilder{
		imports: make(map[string]bool),
	}
}

func (fb *fileBuilder) useImport(pkg string) {
	if pkg != "" {
		fb.imports[pkg] = true
	}
}

func (fb *fileBuilder) writeString(s string) {
	fb.buf.WriteString(s)
}

func (fb *fileBuilder) writef(formatStr string, args ...any) {
	fmt.Fprintf(&fb.buf, formatStr, args...)
}

func (fb *fileBuilder) format(filename string) ([]byte, error) {
	var full strings.Builder
	full.WriteString("package main\n\n")
	if len(fb.imports) > 0 {
		full.WriteString("import (\n")
		for _, imp := range slices.Sorted(maps.Keys(fb.imports)) {
			full.WriteString("\t" + strconv.Quote(imp) + "\n")
		}
		full.WriteString(")\n\n")
	}
	full.WriteString(fb.buf.String())

	normalized := strings.ReplaceAll(full.String(), "\r\n", "\n")
	formatted, err := format.Source([]byte(normalized))
	if err != nil {
		return nil, fmt.Errorf("codegen: go/format failed for %s: %w\n--- source ---\n%s", filename, err, normalized)
	}
	out := strings.ReplaceAll(string(formatted), "\r\n", "\n")
	return []byte(out), nil
}

// programEmitter orchestrates lowering an entire validated SIR Program to
// deterministic Pure Go 1.24+ source files.
type programEmitter struct {
	prog          *sir.Program
	opts          Options
	includeHTTP   bool
	includedMods  []*sir.Module
	implIdxByRec  map[*sir.ImplRecord]int
	typeDeclAST   map[string]*cst.TypeDecl
	actorDeclAST  map[string]*cst.ActorDecl
	constDeclAST  map[string]*cst.ConstDecl
	effectDeclAST map[string]*cst.EffectDecl
	adapterGen    *AdapterGen
}

func declKey(modPath, name string) string {
	if modPath == "" {
		return name
	}
	return modPath + "." + name
}

func stdModuleFileName(modPath string) string {
	trimmed := strings.TrimPrefix(modPath, "std.")
	var b strings.Builder
	b.Grow(len(trimmed))
	lastUnderscore := false
	for i := 0; i < len(trimmed); i++ {
		c := trimmed[i]
		switch {
		case c >= 'A' && c <= 'Z':
			b.WriteByte(c + ('a' - 'A'))
			lastUnderscore = false
		case (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9'):
			b.WriteByte(c)
			lastUnderscore = false
		default:
			if b.Len() > 0 && !lastUnderscore {
				b.WriteByte('_')
				lastUnderscore = true
			}
		}
	}
	slug := strings.Trim(b.String(), "_")
	if slug == "" {
		slug = "mod"
	}
	return "shr_mod_std_" + slug + ".go"
}

func mangleInvokeEffectOp(effMod, effName, opName string) string {
	return "shrInvoke_" + MangleJoin(ManglePath(effMod), MangleIdent(effName), MangleIdent(opName))
}

func mangleActorCtor(modPath, name string) string {
	return "shrNewA_" + MangleJoin(ManglePath(modPath), MangleIdent(name))
}

func mangleActorCtorStruct(modPath, name string) string {
	return "shrACtor_" + MangleJoin(ManglePath(modPath), MangleIdent(name))
}

func mangleActorStateStruct(modPath, name string) string {
	return "shrAState_" + MangleJoin(ManglePath(modPath), MangleIdent(name))
}

func mangleConstDone(modPath, name string) string {
	return "shrCDone_" + MangleJoin(ManglePath(modPath), MangleIdent(name))
}

func mangleConstInit(modPath, name string) string {
	return "shrCInit_" + MangleJoin(ManglePath(modPath), MangleIdent(name))
}

func mangleGetConst(modPath, name string) string {
	return "shrGetC_" + MangleJoin(ManglePath(modPath), MangleIdent(name))
}

func mangleStructField(modPath, structName, fieldName string) string {
	if modPath == "std.net.http" {
		switch structName {
		case "HttpRequest":
			switch fieldName {
			case "method":
				return "Method"
			case "path":
				return "Path"
			case "body":
				return "Body"
			case "headers":
				return "Headers"
			}
		case "HttpResponse":
			switch fieldName {
			case "status":
				return "Status"
			case "contentType":
				return "ContentType"
			case "body":
				return "Body"
			}
		}
	}
	return MangleField(fieldName)
}

func formatSpanLiteral(filePath string, sp cst.Span) string {
	return fmt.Sprintf("shrSpan{File: %s, Line: %d, Col: %d}",
		strconv.Quote(filePath), sp.Start.Line, sp.Start.Column)
}

func generateProgram(prog *sir.Program, opts Options) (*Output, error) {
	if prog == nil {
		return nil, fmt.Errorf("codegen: nil SIR program")
	}
	if cst.HasErrors(prog.Diagnostics) {
		var msgs []string
		for _, d := range prog.Diagnostics {
			if d.Severity == cst.SeverityError {
				msgs = append(msgs, d.String())
			}
		}
		return nil, fmt.Errorf("codegen: cannot emit program with semantic errors:\n%s", strings.Join(msgs, "\n"))
	}

	pe := &programEmitter{
		prog:          prog,
		opts:          opts,
		implIdxByRec:  make(map[*sir.ImplRecord]int, len(prog.Impls)),
		typeDeclAST:   make(map[string]*cst.TypeDecl),
		actorDeclAST:  make(map[string]*cst.ActorDecl),
		constDeclAST:  make(map[string]*cst.ConstDecl),
		effectDeclAST: make(map[string]*cst.EffectDecl),
		adapterGen:    NewAdapterGen(prog),
	}

	for i, rec := range prog.Impls {
		if rec != nil {
			pe.implIdxByRec[rec] = i
		}
	}

	// Collect linked user/external modules and reached pure embedded std.* modules
	// in canonical sorted mod.Path order (P0-2: Verified Set = Linked Set; Opus B2:
	// Host-ABI std.* modules keep shr_std.go + runtime_src.go untouched and NEVER
	// emit shr_mod_std_*.go).
	linkedMods := sir.LinkedModules(prog, sir.LinkOptions{
		IncludeTests: opts.Mode == ModeTest,
	})
	for _, mod := range linkedMods {
		if mod == nil || mod.File == nil {
			continue
		}
		if mod.IsEmbeddedStd() && stdembed.ModuleHasHostBindings(mod.Path) {
			continue
		}
		pe.includedMods = append(pe.includedMods, mod)
	}

	// Index CST declarations for all included modules.
	for _, mod := range pe.includedMods {
		for _, decl := range mod.File.Decls {
			switch d := decl.(type) {
			case *cst.TypeDecl:
				pe.typeDeclAST[declKey(mod.Path, d.Name)] = d
			case *cst.ActorDecl:
				pe.actorDeclAST[declKey(mod.Path, d.Name)] = d
			case *cst.ConstDecl:
				pe.constDeclAST[declKey(mod.Path, d.Name)] = d
			case *cst.EffectDecl:
				pe.effectDeclAST[declKey(mod.Path, d.Name)] = d
			}
		}
	}

	pe.includeHTTP = pe.detectHTTPUsage()

	var files []GeneratedFile
	files = append(files, GeneratedFile{
		Name:    "go.mod",
		Content: GoModContent(opts.EffectiveModuleName()),
	})
	files = append(files, RuntimeFiles(pe.includeHTTP)...)

	stdFile, err := pe.emitStdFile()
	if err != nil {
		return nil, err
	}
	files = append(files, stdFile)

	userModIdx := 0
	for _, mod := range pe.includedMods {
		filename := ""
		if mod.IsEmbeddedStd() {
			filename = stdModuleFileName(mod.Path)
		} else {
			filename = ModuleFileName(userModIdx, mod.Path)
			userModIdx++
		}
		modFile, modErr := pe.emitModuleFile(filename, mod)
		if modErr != nil {
			return nil, modErr
		}
		files = append(files, modFile)
	}

	mainFile, err := pe.emitMainFile()
	if err != nil {
		return nil, err
	}

	// Emit accumulated nominal adapters AFTER all modules and main have been emitted.
	if adapterDecls := pe.adapterGen.HelperDecls(); len(adapterDecls) > 0 {
		adaptFile, adaptErr := pe.emitAdaptersFile(adapterDecls)
		if adaptErr != nil {
			return nil, adaptErr
		}
		files = append(files, adaptFile)
	}

	files = append(files, mainFile)
	return &Output{Files: files}, nil
}

func (pe *programEmitter) detectHTTPUsage() bool {
	for _, mod := range pe.includedMods {
		for _, imp := range mod.Imports {
			if imp != nil && imp.SourceModule == "std.net.http" {
				return true
			}
		}
		if mod.File != nil {
			for _, imp := range mod.File.Imports {
				if imp != nil && strings.Join(imp.Path, ".") == "std.net.http" {
					return true
				}
			}
		}
		for _, fnName := range mod.FnOrder {
			if sig := mod.Fns[fnName]; sig != nil && sigUsesHTTP(sig) {
				return true
			}
		}
		for _, typeName := range mod.TypeOrder {
			td := mod.Types[typeName]
			if td == nil {
				continue
			}
			for _, f := range td.Fields {
				if f != nil && typeUsesHTTP(f.Type) {
					return true
				}
			}
			for _, vr := range td.Variants {
				if vr != nil {
					for _, pt := range vr.Payload {
						if typeUsesHTTP(pt) {
							return true
						}
					}
				}
			}
			if typeUsesHTTP(td.InnerType) {
				return true
			}
			for _, m := range td.Methods {
				if sigUsesHTTP(m) {
					return true
				}
			}
			for _, op := range td.Ops {
				if sigUsesHTTP(op) {
					return true
				}
			}
		}
		for _, rec := range mod.Impls {
			if rec == nil {
				continue
			}
			if typeUsesHTTP(rec.Target) || typeUsesHTTP(rec.ForType) || rowUsesHTTP(rec.BackgroundEffects) {
				return true
			}
			for _, m := range rec.Methods {
				if sigUsesHTTP(m) {
					return true
				}
			}
		}
	}
	return false
}

func sigUsesHTTP(sig *sir.FnSig) bool {
	if sig == nil {
		return false
	}
	if rowUsesHTTP(sig.Effects) || typeUsesHTTP(sig.Return) {
		return true
	}
	for _, p := range sig.Params {
		if p != nil && typeUsesHTTP(p.Type) {
			return true
		}
	}
	return false
}

func rowUsesHTTP(row *sir.EffectRow) bool {
	if row == nil {
		return false
	}
	for _, a := range row.Atoms {
		if a.Kind == sir.AtomNamed && a.Module == "std.net.http" {
			return true
		}
	}
	return false
}

func typeUsesHTTP(t sir.Type) bool {
	t = sir.Prune(t)
	if t == nil {
		return false
	}
	switch v := t.(type) {
	case *sir.NamedType:
		if v.Module == "std.net.http" {
			return true
		}
		for _, a := range v.Args {
			if typeUsesHTTP(a) {
				return true
			}
		}
		return false
	case *sir.FnType:
		if rowUsesHTTP(v.Effects) || typeUsesHTTP(v.Return) {
			return true
		}
		for _, p := range v.Params {
			if typeUsesHTTP(p.Type) {
				return true
			}
		}
		return false
	case *sir.DerivedHandleType:
		return typeUsesHTTP(v.Effect) || rowUsesHTTP(v.Provenance)
	default:
		return false
	}
}

// -----------------------------------------------------------------------------
// Built-in std.* Effect Interfaces, Boundary Wrappers & Host Adapters
// -----------------------------------------------------------------------------

type stdEffectSpec struct {
	mod  string
	name string
}

var stdRootEffects = []stdEffectSpec{
	{mod: "std.os.env", name: "Env"},
	{mod: "std.os.io", name: "Stdio"},
	{mod: "std.os.fs", name: "Fs"},
	{mod: "std.os.net", name: "Net"},
	{mod: "std.time.clock", name: "Clock"},
	{mod: "std.random", name: "Random"},
}

func (pe *programEmitter) emitStdFile() (GeneratedFile, error) {
	fb := newFileBuilder()

	// Emit the 6 standard root effect interfaces and their boundary wrappers.
	// Pass the real embedded *sir.Module (Opus B6) so contract checks emit exact
	// `<std:...>:line:col` spans matching interp byte-for-byte.
	for _, spec := range stdRootEffects {
		td := LookupTypeDecl(pe.prog, spec.mod, spec.name)
		if td == nil {
			continue
		}
		stdMod := pe.prog.CanonicalModule(spec.mod)
		if err := pe.emitEffectDecl(fb, stdMod, td); err != nil {
			return GeneratedFile{}, err
		}
	}

	// Emit host adapters implementing each of the 6 standard root effect interfaces.
	pe.emitStdHostAdapters(fb)

	// When std.net.http is used, emit Http effect interface, invoke wrapper,
	// and built-in `impl Http for HttpServer effects { Net }` handler adapter.
	if pe.includeHTTP {
		if httpTD := LookupTypeDecl(pe.prog, "std.net.http", "Http"); httpTD != nil {
			httpMod := pe.prog.CanonicalModule("std.net.http")
			if err := pe.emitEffectDecl(fb, httpMod, httpTD); err != nil {
				return GeneratedFile{}, err
			}
		}
		pe.emitStdHTTPImplAdapter(fb)
	}

	content, err := fb.format("shr_std.go")
	if err != nil {
		return GeneratedFile{}, err
	}
	return GeneratedFile{Name: "shr_std.go", Content: content}, nil
}

func (pe *programEmitter) emitStdHostAdapters(fb *fileBuilder) {
	// Env
	fb.writeString(`
type shrHostEnvAdapter struct {
	h *shrHostEnv
}

func (a shrHostEnvAdapter) shrO_get(_c shrCtx, shrL_name_0 string) shrResult[string, string] {
	return a.h.get(_c, _c.callSpan, shrL_name_0)
}

type shrHostStdioAdapter struct {
	h *shrHostStdio
}

func (a shrHostStdioAdapter) shrO_println(_c shrCtx, shrL_line_0 string) shrUnit {
	return a.h.println(_c, _c.callSpan, shrL_line_0)
}

func (a shrHostStdioAdapter) shrO_print(_c shrCtx, shrL_text_0 string) shrUnit {
	return a.h.print(_c, _c.callSpan, shrL_text_0)
}

func (a shrHostStdioAdapter) shrO_eprintln(_c shrCtx, shrL_line_0 string) shrUnit {
	return a.h.eprintln(_c, _c.callSpan, shrL_line_0)
}

func (a shrHostStdioAdapter) shrO_readLine(_c shrCtx) shrResult[string, string] {
	return a.h.readLine(_c, _c.callSpan)
}

type shrHostFsAdapter struct {
	h *shrHostFs
}

func (a shrHostFsAdapter) shrO_readText(_c shrCtx, shrL_path_0 string) shrResult[string, string] {
	return a.h.readText(_c, _c.callSpan, shrL_path_0)
}

func (a shrHostFsAdapter) shrO_writeText(_c shrCtx, shrL_path_0 string, shrL_content_1 string) shrResult[shrUnit, string] {
	return a.h.writeText(_c, _c.callSpan, shrL_path_0, shrL_content_1)
}

func (a shrHostFsAdapter) shrO_readBytes(_c shrCtx, shrL_path_0 string) shrResult[shrBytes, string] {
	return a.h.readBytes(_c, _c.callSpan, shrL_path_0)
}

func (a shrHostFsAdapter) shrO_writeBytes(_c shrCtx, shrL_path_0 string, shrL_content_1 shrBytes) shrResult[shrUnit, string] {
	return a.h.writeBytes(_c, _c.callSpan, shrL_path_0, shrL_content_1)
}

func (a shrHostFsAdapter) shrO_exists(_c shrCtx, shrL_path_0 string) shrResult[bool, string] {
	return a.h.exists(_c, _c.callSpan, shrL_path_0)
}

type shrHostNetAdapter struct {
	h *shrHostNet
}

func (a shrHostNetAdapter) shrO_connect(_c shrCtx, shrL_addr_0 string) shrResult[shrUnit, string] {
	return a.h.connect(_c, _c.callSpan, shrL_addr_0)
}

func (a shrHostNetAdapter) shrO_send(_c shrCtx, shrL_addr_0 string, shrL_payload_1 shrBytes) shrResult[shrBytes, string] {
	return a.h.send(_c, _c.callSpan, shrL_addr_0, shrL_payload_1)
}

type shrHostClockAdapter struct {
	h *shrHostClock
}

func (a shrHostClockAdapter) shrO_nowMillis(_c shrCtx) int64 {
	return a.h.nowMillis(_c, _c.callSpan)
}

type shrHostRandomAdapter struct {
	h *shrHostRandom
}

func (a shrHostRandomAdapter) shrO_nextInt32(_c shrCtx) int32 {
	return a.h.nextInt32(_c, _c.callSpan)
}

func (a shrHostRandomAdapter) shrO_nextInt64(_c shrCtx) int64 {
	return a.h.nextInt64(_c, _c.callSpan)
}

func (a shrHostRandomAdapter) shrO_nextBytes(_c shrCtx, shrL_length_0 int32) shrBytes {
	return a.h.nextBytes(_c, _c.callSpan, shrL_length_0)
}
`)
}

func (pe *programEmitter) emitStdHTTPImplAdapter(fb *fileBuilder) {
	httpImplIdx := -1
	for idx, rec := range pe.prog.Impls {
		if rec != nil && rec.Target != nil && rec.ForType != nil &&
			rec.Target.Module == "std.net.http" && rec.Target.Name == "Http" &&
			rec.ForType.Module == "std.net.http" && rec.ForType.Name == "HttpServer" {
			httpImplIdx = idx
			break
		}
	}
	if httpImplIdx < 0 {
		return
	}
	handlerType := MangleHandlerIdx(httpImplIdx)
	netIface := MangleEffect("std.os.net", "Net")
	fb.writef(`
type %s struct {
	self *shrHostHttpServer
	bg   %s
}

func (_h %s) shrO_listen(_c shrCtx, _ev_E any, shrL_addr_0 string, shrL_handler_1 func(shrCtx, any, shrHttpRequest) shrHttpResponse) shrResult[shrUnit, string] {
	if !shrAllowOSHost {
		shrThrow(shrTrapUnhandledEffect, _c.callSpan, "`+"`HttpServer`"+` host runtime is unavailable in isolated `+"`@test`"+` execution")
	}
	return _h.self.listen(_c, _c.callSpan, shrL_addr_0, func(_reqCtx shrCtx, _req shrHttpRequest) shrHttpResponse {
		return shrL_handler_1(_reqCtx, _ev_E, _req)
	})
}
`, handlerType, netIface, handlerType)
}

func (pe *programEmitter) emitModuleFile(filename string, mod *sir.Module) (GeneratedFile, error) {
	fb := newFileBuilder()
	if err := pe.emitModuleDecls(fb, mod); err != nil {
		return GeneratedFile{}, err
	}
	content, err := fb.format(filename)
	if err != nil {
		return GeneratedFile{}, err
	}
	return GeneratedFile{Name: filename, Content: content}, nil
}

func (pe *programEmitter) emitAdaptersFile(decls []string) (GeneratedFile, error) {
	fb := newFileBuilder()
	for _, d := range decls {
		fb.writeString(d)
		fb.writeString("\n")
	}
	content, err := fb.format("shr_adapters.go")
	if err != nil {
		return GeneratedFile{}, err
	}
	return GeneratedFile{Name: "shr_adapters.go", Content: content}, nil
}

// -----------------------------------------------------------------------------
// On-Demand Memoized shrInitConsts & shr_main.go (ModeMain / ModeTest)
// -----------------------------------------------------------------------------

func (pe *programEmitter) emitMainFile() (GeneratedFile, error) {
	fb := newFileBuilder()

	if pe.includeHTTP {
		if pe.opts.Mode == ModeMain {
			fb.writeString("var shrAllowOSHost = true\n\n")
		} else {
			fb.writeString("var shrAllowOSHost = false\n\n")
		}
	}

	// Emit shrInitConsts(_c shrCtx) string.
	if err := pe.emitInitConsts(fb); err != nil {
		return GeneratedFile{}, err
	}

	switch pe.opts.Mode {
	case ModeMain:
		if err := pe.emitMainEntrypoint(fb); err != nil {
			return GeneratedFile{}, err
		}
	case ModeTest:
		if err := pe.emitTestEntrypoint(fb); err != nil {
			return GeneratedFile{}, err
		}
	default:
		return GeneratedFile{}, fmt.Errorf("codegen: unsupported build mode %d", int(pe.opts.Mode))
	}

	content, err := fb.format("shr_main.go")
	if err != nil {
		return GeneratedFile{}, err
	}
	return GeneratedFile{Name: "shr_main.go", Content: content}, nil
}

func (pe *programEmitter) emitInitConsts(fb *fileBuilder) error {
	fb.writeString("func shrInitConsts(_c shrCtx) string {\n")
	fb.writeString("\t_ = _c\n")
	for _, mod := range pe.includedMods {
		for _, cname := range mod.ConstOrder {
			key := declKey(mod.Path, cname)
			if pe.constDeclAST[key] == nil {
				continue
			}
			fb.writeString("\tif _trap := shrCatchTrap(func() {\n")
			fb.writef("\t\t_ = %s(_c)\n", mangleGetConst(mod.Path, cname))
			fb.writeString("\t}); _trap != nil {\n")
			fb.writef("\t\treturn %s + _trap.Error()\n",
				strconv.Quote(fmt.Sprintf("failed to initialize const %s.%s: ", mod.Path, cname)))
			fb.writeString("\t}\n")
		}
	}
	fb.writeString("\treturn \"\"\n}\n\n")
	return nil
}

func (pe *programEmitter) selectMainEntrypoint() (*sir.Module, *sir.FnSig, error) {
	if pe.opts.MainModule != "" {
		mod := pe.prog.CanonicalModule(pe.opts.MainModule)
		if mod == nil || mod.File == nil || mod.IsEmbeddedStd() {
			return nil, nil, fmt.Errorf("codegen: main module %q not found", pe.opts.MainModule)
		}
		if mod.IsExternal {
			return nil, nil, fmt.Errorf("SHR-RUN-DEP-MAIN: cannot run main() from external dependency module %q", pe.opts.MainModule)
		}
		if mod.IsTestFile {
			return nil, nil, fmt.Errorf("codegen: cannot run main() from test file module %q", pe.opts.MainModule)
		}
		sig := mod.Fns["main"]
		if sig == nil || !sig.Pub {
			return nil, nil, fmt.Errorf("codegen: module %q has no `pub fn main()`", pe.opts.MainModule)
		}
		return mod, sig, nil
	}

	var foundMods []*sir.Module
	var foundSigs []*sir.FnSig
	for _, mod := range pe.includedMods {
		if mod.IsExternal || mod.IsTestFile || mod.IsEmbeddedStd() {
			continue
		}
		if sig := mod.Fns["main"]; sig != nil && sig.Pub {
			foundMods = append(foundMods, mod)
			foundSigs = append(foundSigs, sig)
		}
	}
	if len(foundSigs) == 0 {
		return nil, nil, fmt.Errorf("codegen: no `pub fn main()` found in package")
	}
	if len(foundSigs) > 1 {
		names := make([]string, len(foundMods))
		for i, m := range foundMods {
			names[i] = m.Path
		}
		return nil, nil, fmt.Errorf("codegen: multiple `pub fn main()` found (%s); specify Options.MainModule", strings.Join(names, ", "))
	}
	return foundMods[0], foundSigs[0], nil
}

func rootHostAdapterExpr(modPath, name string) (string, bool) {
	switch modPath {
	case "std.os.env":
		if name == "Env" {
			return "shrHostEnvAdapter{h: shrNewHostEnv()}", true
		}
	case "std.os.io":
		if name == "Stdio" {
			return "shrHostStdioAdapter{h: shrNewHostStdio()}", true
		}
	case "std.os.fs":
		if name == "Fs" {
			return "shrHostFsAdapter{h: shrNewHostFs()}", true
		}
	case "std.os.net":
		if name == "Net" {
			return "shrHostNetAdapter{h: shrNewHostNet()}", true
		}
	case "std.time.clock":
		if name == "Clock" {
			return "shrHostClockAdapter{h: shrNewHostClock()}", true
		}
	case "std.random":
		if name == "Random" {
			return "shrHostRandomAdapter{h: shrNewHostRandom()}", true
		}
	}
	return "", false
}

func (pe *programEmitter) emitMainEntrypoint(fb *fileBuilder) error {
	mainMod, mainSig, err := pe.selectMainEntrypoint()
	if err != nil {
		return err
	}

	fb.useImport("context")
	fb.useImport("fmt")
	fb.useImport("os")

	evMainExpr, err := pe.buildMainEvExpr(mainSig.Effects)
	if err != nil {
		return err
	}

	fb.writeString("func main() {\n")
	fb.writef("\t_ctx := shrRootCtx(context.Background(), %d)\n", pe.opts.StepLimit)
	fb.writeString("\tif _initErr := shrInitConsts(_ctx); _initErr != \"\" {\n")
	fb.writeString("\t\tfmt.Fprintln(os.Stderr, _initErr)\n")
	fb.writeString("\t\tos.Exit(1)\n")
	fb.writeString("\t}\n")
	fb.writeString("\t_exitCode := 0\n")
	fb.writeString("\tif _trap := shrCatchTrap(func() {\n")
	fb.writef("\t\t_evMain := %s\n", evMainExpr)

	callExpr := fmt.Sprintf("%s(_ctx, _evMain)", MangleFn(mainMod.Path, mainSig.Name))
	if _, errT, isRes := sir.IsResultType(mainSig.Return); isRes {
		errRep := EmitTypeRepExpr(pe.prog, errT, TypeEnv{})
		fb.writef("\t\t_ret := %s\n", callExpr)
		fb.writeString("\t\tif !_ret.isOk {\n")
		fb.writef("\t\t\tfmt.Fprintln(os.Stderr, \"error: \" + %s.str(_ret.errVal()))\n", errRep)
		fb.writeString("\t\t\t_exitCode = 1\n")
		fb.writeString("\t\t}\n")
	} else {
		fb.writef("\t\t_ = %s\n", callExpr)
	}

	fb.writeString("\t}); _trap != nil {\n")
	fb.writeString("\t\tfmt.Fprintln(os.Stderr, _trap.Error())\n")
	fb.writeString("\t\tos.Exit(1)\n")
	fb.writeString("\t}\n")
	fb.writeString("\tif _exitCode != 0 {\n")
	fb.writeString("\t\tos.Exit(_exitCode)\n")
	fb.writeString("\t}\n")
	fb.writeString("}\n")
	return nil
}

func (pe *programEmitter) buildMainEvExpr(row *sir.EffectRow) (string, error) {
	slots := runtimeEvSlots(row, TypeEnv{})
	if len(slots) == 0 {
		return "struct{}{}", nil
	}
	if len(slots) == 1 {
		a := slots[0].orig
		if a.Kind != sir.AtomNamed {
			return "", fmt.Errorf("codegen: main() cannot declare non-named effect atom %s", a.String())
		}
		expr, ok := rootHostAdapterExpr(a.Module, a.Name)
		if !ok {
			return "", fmt.Errorf("codegen: main() effect %s is not one of the 6 standard root effects", a.String())
		}
		return expr, nil
	}
	evType := LowerEvType(row, TypeEnv{})
	var fields []string
	for _, s := range slots {
		a := s.orig
		if a.Kind != sir.AtomNamed {
			return "", fmt.Errorf("codegen: main() cannot declare non-named effect atom %s", a.String())
		}
		expr, ok := rootHostAdapterExpr(a.Module, a.Name)
		if !ok {
			return "", fmt.Errorf("codegen: main() effect %s is not one of the 6 standard root effects", a.String())
		}
		fields = append(fields, EvFieldName(a, TypeEnv{})+": "+expr)
	}
	return evType + "{" + strings.Join(fields, ", ") + "}", nil
}

type testEntry struct {
	mod *sir.Module
	sig *sir.FnSig
}

func (pe *programEmitter) emitTestEntrypoint(fb *fileBuilder) error {
	var tests []testEntry
	for _, mod := range pe.includedMods {
		if mod.IsExternal || mod.IsEmbeddedStd() {
			continue
		}
		for _, fnName := range mod.FnOrder {
			sig := mod.Fns[fnName]
			if sig != nil && sig.IsTest {
				tests = append(tests, testEntry{mod: mod, sig: sig})
			}
		}
	}

	fb.useImport("context")
	fb.useImport("fmt")
	fb.useImport("os")
	fb.useImport("strings")

	fb.writeString(`func main() {
	_filter := ""
	for _i := 1; _i < len(os.Args); _i++ {
		_arg := os.Args[_i]
		if _arg == "--filter" && _i+1 < len(os.Args) {
			_i++
			_filter = os.Args[_i]
		} else if strings.HasPrefix(_arg, "--filter=") {
			_filter = strings.TrimPrefix(_arg, "--filter=")
		}
	}
	_ = _filter
`)
	fb.writef("\t_initCtx := shrRootCtx(context.Background(), %d)\n", pe.opts.StepLimit)
	fb.writeString("\tif _initErr := shrInitConsts(_initCtx); _initErr != \"\" {\n")
	fb.writeString("\t\tfmt.Fprintln(os.Stderr, _initErr)\n")
	fb.writeString("\t\tos.Exit(1)\n")
	fb.writeString("\t}\n")
	fb.writeString("\t_passed := 0\n")
	fb.writeString("\t_failed := 0\n")

	for _, te := range tests {
		fullName := te.mod.Path + "." + te.sig.Name
		var sp cst.Span
		if te.sig.Decl != nil {
			sp = te.sig.Decl.Span
		}
		spanLit := formatSpanLiteral(te.mod.FilePath, sp)
		fb.writef("\tif _filter == \"\" || strings.Contains(%s, _filter) {\n", strconv.Quote(fullName))
		fb.writef("\t\t_tCtx := shrRootCtx(context.Background(), %d)\n", pe.opts.StepLimit)
		fb.writeString("\t\t_trap := shrCatchTrap(func() {\n")
		callExpr := fmt.Sprintf("%s(_tCtx, struct{}{})", MangleFn(te.mod.Path, te.sig.Name))
		if _, errT, isRes := sir.IsResultType(te.sig.Return); isRes {
			errRep := EmitTypeRepExpr(pe.prog, errT, TypeEnv{})
			fb.writef("\t\t\t_ret := %s\n", callExpr)
			fb.writeString("\t\t\tif !_ret.isOk {\n")
			fb.writef("\t\t\t\tshrThrow(shrTrapRuntime, %s, \"@test returned Err(\" + %s.str(_ret.errVal()) + \")\")\n",
				spanLit, errRep)
			fb.writeString("\t\t\t}\n")
		} else {
			fb.writef("\t\t\t_ = %s\n", callExpr)
		}
		fb.writeString("\t\t})\n")
		fb.writeString("\t\tif _trap == nil {\n")
		fb.writeString("\t\t\t_passed++\n")
		fb.writef("\t\t\tfmt.Printf(\"PASS %%s\\n\", %s)\n", strconv.Quote(fullName))
		fb.writeString("\t\t} else {\n")
		fb.writeString("\t\t\t_failed++\n")
		fb.writef("\t\t\tfmt.Printf(\"FAIL %%s: %%s\\n\", %s, _trap.withLocation(%s).Error())\n",
			strconv.Quote(fullName), spanLit)
		fb.writeString("\t\t}\n")
		fb.writeString("\t}\n")
	}

	fb.writeString("\tfmt.Printf(\"sheer test: %d passed, %d failed\\n\", _passed, _failed)\n")
	fb.writeString("\tif _failed > 0 {\n")
	fb.writeString("\t\tos.Exit(1)\n")
	fb.writeString("\t}\n")
	fb.writeString("}\n")
	return nil
}
