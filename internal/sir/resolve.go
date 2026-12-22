package sir

import (
	"cmp"
	"fmt"
	"maps"
	"slices"
	"strings"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/stdembed"
)

// FileInput describes a single Sheer source file submitted to ResolveProgram.
type FileInput struct {
	RelPath         string            // slash-normalized path relative to package root (or filename)
	DisplayPath     string            // optional diagnostic path override (e.g. "<pkg>:<relPath>" for external packages, M8)
	Source          string            // optional if File != nil
	File            *cst.File         // pre-parsed CST file; parsed and linted from Source if nil
	Package         string            // canonical package namespace (defaults to manifest.CanonicalName)
	PackageManifest *Manifest         // owning package's manifest (defaults to prog.Manifest for root)
	DepAliases      map[string]string // owning package's local alias -> target canonicalNS
	Layer           string            // optional layer name override if PackageManifest == nil ("" = unlayered)
	IsTestFile      bool              // auto-detected via IsTestFilePath(RelPath) if false
	IsExternal      bool              // true for external dependency packages
	embeddedStd     bool              // unexported: true ONLY for compiler-embedded std/*.sheer.src
}

// ResolveProgram executes deterministic multi-pass name, layer, signature, and
// impl-coherence resolution across built-in std.* modules, external packages,
// and user package modules.
func ResolveProgram(manifest *Manifest, inputs []*FileInput) *Program {
	return ResolveProgramWithOptions(manifest, inputs, CheckOptions{})
}

// ResolveProgramWithOptions executes ResolveProgram with explicit multi-package
// records and dependency-mode options.
func ResolveProgramWithOptions(manifest *Manifest, inputs []*FileInput, opts CheckOptions) *Program {
	prog := NewProgram(manifest)
	if len(opts.Packages) > 0 {
		pkgs := make([]*PackageRecord, 0, len(opts.Packages))
		for _, pr := range opts.Packages {
			if pr != nil {
				pkgs = append(pkgs, pr)
			}
		}
		slices.SortFunc(pkgs, func(a, b *PackageRecord) int {
			if c := cmp.Compare(a.CanonicalName, b.CanonicalName); c != 0 {
				return c
			}
			if a.IsExternal != b.IsExternal {
				if !a.IsExternal {
					return -1
				}
				return 1
			}
			if c := cmp.Compare(a.Source, b.Source); c != 0 {
				return c
			}
			return cmp.Compare(a.Target, b.Target)
		})
		prog.Packages = pkgs
	}

	r := &resolver{
		prog:          prog,
		asDependency:  opts.AsDependency,
		constDecls:    make(map[*Module]map[string]*cst.ConstDecl),
		importByLocal: make(map[*Module]map[string]*ImportBinding),
		memberSeen:    make(map[*Module]map[string]map[string]bool),
		fnDeclsByMod:  make(map[*Module][]*resolvedFnBinding),
	}

	// P1-13: Reject root [overrides] when checking in --as-dependency mode.
	if opts.AsDependency && manifest != nil && len(manifest.Overrides) > 0 {
		ov := manifest.Overrides[0]
		line := ov.Line
		if line <= 0 {
			line = 1
		}
		mPath := manifest.Path
		if mPath == "" {
			mPath = "sheer.toml"
		}
		r.errorf(mPath, cst.Span{
			Start: cst.Pos{Line: line, Column: 1},
			End:   cst.Pos{Line: line, Column: 1},
		}, "SHR-MANIFEST-DEP", "`[overrides]` is forbidden in --as-dependency mode")
	}

	// L12: Force-clear embeddedStd on all caller-supplied inputs and reject any
	// non-embedded input claiming Package == "std".
	sanitizedInputs := make([]*FileInput, 0, len(inputs))
	for _, in := range inputs {
		if in == nil {
			continue
		}
		cp := *in
		cp.embeddedStd = false
		if cp.Package == "std" {
			displayPath := normalizeGlobPath(cp.DisplayPath)
			if displayPath == "" {
				displayPath = normalizeGlobPath(cp.RelPath)
			}
			span := cst.Span{Start: cst.Pos{Line: 1, Column: 1}, End: cst.Pos{Line: 1, Column: 1}}
			if cp.File != nil && cp.File.Module != nil {
				span = cp.File.Module.Span
			}
			r.errorf(displayPath, span, "SHR-RES-STD-RESERVED",
				"package name \"std\" is reserved for compiler-embedded standard library")
			continue
		}
		sanitizedInputs = append(sanitizedInputs, &cp)
	}
	for _, ext := range opts.ExternalInputs {
		if ext != nil {
			ext.embeddedStd = false
		}
	}

	// Prepend fresh-CST embedded std.* files before user and external inputs (L13).
	stdInputs, stdDiags := embeddedStdFileInputs()
	prog.Diagnostics = append(prog.Diagnostics, stdDiags...)
	allInputs := make([]*FileInput, 0, len(stdInputs)+len(sanitizedInputs))
	allInputs = append(allInputs, stdInputs...)
	allInputs = append(allInputs, sanitizedInputs...)

	// Pass 1: Parse / Lint CST & Register Modules.
	r.pass1RegisterModules(allInputs)

	// Pass 2: Collect Top-Level Declarations, Methods, Associated Fns & Layer Rules.
	r.pass2CollectDecls()

	// Pass 3: Resolve Imports & Enforce 3-Layer Import Matrix.
	r.pass3ResolveImports()

	// Pass 4: Resolve Signatures, Bounds, Effect Type Positions & Task Non-Escape.
	r.pass4ResolveSignatures()

	// Pass 4b: Detect direct value type cycles (SHR-TYPE-CYCLE).
	cycleReported := r.checkValueTypeCycles()

	// Pass 4c: Detect inductively uninhabited nominal types & instantiations (SHR-TYPE-UNINHABITED).
	r.checkInductiveInhabitation(cycleReported)

	// Pass 5: Resolve & Verify impl Blocks (Coherence, Orphan, @sealed, @exclusive, Signatures, Effects).
	r.pass5ResolveImpls()

	// Pass 5b: Validate Map<K, V> / Set<T> Eq constraints after all decls and impls are resolved.
	// Cyclic constant detection runs post-typecheck in CheckFiles via checkConstCycles(prog)
	// using resolved CallTargets.
	r.validateCollectedEqConstraints()

	cst.SortDiagnostics(prog.Diagnostics)
	return prog
}

// -----------------------------------------------------------------------------
// Exported Lookup Helpers (for typecheck.go and downstream passes)
// -----------------------------------------------------------------------------

// LookupType looks up a nominal type declaration by module path and type name.
// When mod is empty, Prelude built-in types and interfaces are searched.
func (p *Program) LookupType(mod, name string) *TypeDeclInfo {
	if p == nil {
		return nil
	}
	if mod == "" {
		if info, ok := LookupBuiltinType(name); ok {
			return info
		}
		return nil
	}
	m, ok := p.moduleByPath[mod]
	if !ok || m == nil {
		return nil
	}
	return m.Types[name]
}

// ResolveVisibleModulePath rewrites any declared [dependencies] alias prefix on
// rawModPath to the target package's canonical namespace and enforces
// direct-dependency visibility (P0-1, SHR-PKG-VISIBILITY).
func (p *Program) ResolveVisibleModulePath(from *Module, rawModPath string) (canonical string, visible bool, errCode string, errMsg string) {
	if p == nil || rawModPath == "" {
		return "", false, "", ""
	}
	if rawModPath == "std" || strings.HasPrefix(rawModPath, "std.") {
		return rawModPath, true, "", ""
	}

	seg0 := rawModPath
	rest := ""
	if dot := strings.IndexByte(rawModPath, '.'); dot >= 0 {
		seg0 = rawModPath[:dot]
		rest = rawModPath[dot+1:]
	}

	// 1. Per-package dependency alias rewriting (evaluated BEFORE raw moduleByPath
	// to defeat P0-1 Attack A where an alias collides with a transitive package's canonical name).
	if from != nil && len(from.DepAliases) > 0 {
		if targetNS, ok := from.DepAliases[seg0]; ok {
			canon := targetNS
			if rest != "" {
				canon = targetNS + "." + rest
			}
			if targetMod := p.moduleByPath[canon]; targetMod != nil {
				if targetMod.Package == targetNS {
					return canon, true, "", ""
				}
				return "", false, "SHR-PKG-VISIBILITY", fmt.Sprintf(
					"aliased module %q (resolved to %q) belongs to package %q, expected %q",
					rawModPath, canon, targetMod.Package, targetNS)
			}
			// Missing submodule under a valid alias: let normal import-not-found handle it.
			return canon, true, "", ""
		}
	}

	// 2. Non-aliased lookup: permitted for same-package modules, or legacy unit tests
	// that construct raw FileInput{IsExternal: true} without PackageRecords or DepAliases.
	targetMod := p.moduleByPath[rawModPath]
	if targetMod != nil {
		if from == nil {
			return rawModPath, true, "", ""
		}
		if targetMod.Package == from.Package && targetMod.IsExternal == from.IsExternal {
			return rawModPath, true, "", ""
		}
		if len(from.DepAliases) > 0 || len(p.Packages) > 0 {
			var matchedAlias string
			if len(from.DepAliases) > 0 {
				for _, alias := range slices.Sorted(maps.Keys(from.DepAliases)) {
					if from.DepAliases[alias] == targetMod.Package {
						matchedAlias = alias
						break
					}
				}
			}
			if matchedAlias != "" {
				return "", false, "SHR-PKG-VISIBILITY", fmt.Sprintf(
					"module %q belongs to dependency %q which is aliased as %q in package %q; reference it via alias %q",
					rawModPath, targetMod.Package, matchedAlias, from.Package, matchedAlias)
			}
			return "", false, "SHR-PKG-VISIBILITY", fmt.Sprintf(
				"package %q cannot directly reference module %q from non-direct dependency %q (declare it in `[dependencies]`)",
				from.Package, rawModPath, targetMod.Package)
		}
		return rawModPath, true, "", ""
	}

	return rawModPath, true, "", ""
}

// CheckModuleAccess resolves targetModPath (applying per-package alias rewriting
// and direct-dependency visibility via ResolveVisibleModulePath), enforces known
// `std.*` namespaces and production/test-file isolation (`SHR-LAYER-TEST-IMPORT`).
// Generic [layers.<name>] checks run in checkProgramLayers.
// If targetModPath is visible but not found in p.moduleByPath, it returns (nil, nil).
func (p *Program) CheckModuleAccess(from *Module, targetModPath string, span cst.Span) (*Module, []cst.Diagnostic) {
	if p == nil || from == nil {
		return nil, nil
	}

	if targetModPath == "std" || strings.HasPrefix(targetModPath, "std.") {
		if !IsKnownStdModule(targetModPath) {
			return nil, []cst.Diagnostic{{
				Code:     "SHR-LAYER-VIOLATION",
				Severity: cst.SeverityError,
				File:     from.FilePath,
				Span:     span,
				Message:  fmt.Sprintf("unknown standard library module %q", targetModPath),
			}}
		}
		targetMod, ok := p.moduleByPath[targetModPath]
		if !ok || targetMod == nil {
			return nil, nil
		}
		return targetMod, nil
	}

	canonModPath, visible, errCode, errMsg := p.ResolveVisibleModulePath(from, targetModPath)
	if !visible {
		if errCode == "" {
			errCode = "SHR-PKG-VISIBILITY"
		}
		return nil, []cst.Diagnostic{{
			Code:     errCode,
			Severity: cst.SeverityError,
			File:     from.FilePath,
			Span:     span,
			Message:  errMsg,
		}}
	}

	targetMod, ok := p.moduleByPath[canonModPath]
	if !ok || targetMod == nil {
		return nil, nil
	}

	var diags []cst.Diagnostic
	if !from.IsTestFile && targetMod.IsTestFile {
		diags = append(diags, cst.Diagnostic{
			Code:     "SHR-LAYER-TEST-IMPORT",
			Severity: cst.SeverityError,
			File:     from.FilePath,
			Span:     span,
			Message:  fmt.Sprintf("production module %q cannot import test module %q", from.Path, targetMod.Path),
		})
	}

	return targetMod, diags
}

// LookupImpl looks up a registered impl record for (targetMod.targetName, forMod.forName).
func (p *Program) LookupImpl(targetMod, targetName, forMod, forName string) *ImplRecord {
	if p == nil {
		return nil
	}
	for _, rec := range p.Impls {
		if rec == nil || rec.Target == nil || rec.ForType == nil {
			continue
		}
		if rec.Target.Module == targetMod &&
			rec.Target.Name == targetName &&
			rec.ForType.Module == forMod &&
			rec.ForType.Name == forName {
			return rec
		}
	}
	return nil
}

// LookupImplForType looks up a registered impl record for (targetMod.targetName, forType),
// enforcing test-file isolation (production modules never see *_test.sheer impls) and
// structural generic argument matching with consistent type-parameter binding.
func (p *Program) LookupImplForType(from *Module, targetMod, targetName string, forType *NamedType) *ImplRecord {
	if p == nil || forType == nil {
		return nil
	}
	for _, rec := range p.Impls {
		if rec == nil || rec.Target == nil || rec.ForType == nil {
			continue
		}
		if rec.IsTestFile && from != nil && !from.IsTestFile {
			continue
		}
		if rec.Target.Module != targetMod || rec.Target.Name != targetName {
			continue
		}
		bindings := make(map[string]Type)
		if matchImplTypePattern(rec.ForType, forType, bindings) {
			return rec
		}
	}
	return nil
}

// LookupImplForBound looks up a registered impl record matching an exact
// interface/effect target (including target type arguments) and forType,
// enforcing test-file isolation and structural generic argument matching.
func (p *Program) LookupImplForBound(from *Module, bound *NamedType, forType *NamedType) *ImplRecord {
	if p == nil || bound == nil || forType == nil {
		return nil
	}
	for _, rec := range p.Impls {
		if rec == nil || rec.Target == nil || rec.ForType == nil {
			continue
		}
		if rec.IsTestFile && from != nil && !from.IsTestFile {
			continue
		}
		if !rec.Target.Equal(bound) {
			continue
		}
		bindings := make(map[string]Type)
		if matchImplTypePattern(rec.ForType, forType, bindings) {
			return rec
		}
	}
	return nil
}

func matchImplTypePattern(pattern, actual Type, bindings map[string]Type) bool {
	pattern = Prune(pattern)
	actual = Prune(actual)
	if pattern == nil || actual == nil {
		return pattern == actual
	}
	if IsErrorType(pattern) || IsErrorType(actual) {
		return true
	}
	switch p := pattern.(type) {
	case *TypeParamType:
		if bound, exists := bindings[p.Name]; exists {
			return typesEqual(bound, actual)
		}
		bindings[p.Name] = actual
		return true
	case *PrimType:
		a, ok := actual.(*PrimType)
		return ok && p.Kind == a.Kind
	case *NamedType:
		a, ok := actual.(*NamedType)
		if !ok || p.Module != a.Module || p.Name != a.Name || len(p.Args) != len(a.Args) {
			return false
		}
		for i := range p.Args {
			if !matchImplTypePattern(p.Args[i], a.Args[i], bindings) {
				return false
			}
		}
		return true
	case *FnType:
		a, ok := actual.(*FnType)
		if !ok || len(p.Params) != len(a.Params) {
			return false
		}
		for i := range p.Params {
			if p.Params[i].Mutable != a.Params[i].Mutable {
				return false
			}
			if !matchImplTypePattern(p.Params[i].Type, a.Params[i].Type, bindings) {
				return false
			}
		}
		if !matchImplTypePattern(p.Return, a.Return, bindings) {
			return false
		}
		return p.Effects.Equal(a.Effects)
	default:
		return typesEqual(pattern, actual)
	}
}

type implTypeTerm struct {
	t    Type
	side string
}

func derefImplTerm(term implTypeTerm, bindings map[string]implTypeTerm) implTypeTerm {
	for steps := 0; steps < 64; steps++ {
		term.t = Prune(term.t)
		tp, ok := term.t.(*TypeParamType)
		if !ok {
			return term
		}
		next, exists := bindings[term.side+tp.Name]
		if !exists {
			return term
		}
		term = next
	}
	return term
}

func implTypesOverlap(a, b Type) bool {
	bindings := make(map[string]implTypeTerm)
	return unifyImplTerms(implTypeTerm{t: a, side: "L:"}, implTypeTerm{t: b, side: "R:"}, bindings, 0)
}

func unifyImplTerms(x, y implTypeTerm, bindings map[string]implTypeTerm, depth int) bool {
	if depth > 64 {
		return true
	}
	x = derefImplTerm(x, bindings)
	y = derefImplTerm(y, bindings)
	if x.t == nil || y.t == nil {
		return x.t == y.t
	}
	if IsErrorType(x.t) || IsErrorType(y.t) {
		return true
	}
	if xtp, ok := x.t.(*TypeParamType); ok {
		if ytp, yok := y.t.(*TypeParamType); yok && x.side+xtp.Name == y.side+ytp.Name {
			return true
		}
		bindings[x.side+xtp.Name] = y
		return true
	}
	if ytp, ok := y.t.(*TypeParamType); ok {
		bindings[y.side+ytp.Name] = x
		return true
	}
	switch xv := x.t.(type) {
	case *PrimType:
		yv, ok := y.t.(*PrimType)
		return ok && xv.Kind == yv.Kind
	case *NamedType:
		yv, ok := y.t.(*NamedType)
		if !ok || xv.Module != yv.Module || xv.Name != yv.Name || len(xv.Args) != len(yv.Args) {
			return false
		}
		for i := range xv.Args {
			if !unifyImplTerms(implTypeTerm{t: xv.Args[i], side: x.side}, implTypeTerm{t: yv.Args[i], side: y.side}, bindings, depth+1) {
				return false
			}
		}
		return true
	case *FnType:
		yv, ok := y.t.(*FnType)
		if !ok || len(xv.Params) != len(yv.Params) {
			return false
		}
		for i := range xv.Params {
			if xv.Params[i].Mutable != yv.Params[i].Mutable {
				return false
			}
			if !unifyImplTerms(implTypeTerm{t: xv.Params[i].Type, side: x.side}, implTypeTerm{t: yv.Params[i].Type, side: y.side}, bindings, depth+1) {
				return false
			}
		}
		if !unifyImplTerms(implTypeTerm{t: xv.Return, side: x.side}, implTypeTerm{t: yv.Return, side: y.side}, bindings, depth+1) {
			return false
		}
		return xv.Effects.Equal(yv.Effects)
	default:
		return typesEqual(x.t, y.t)
	}
}

// ResolveTypeInModule resolves a CST type expression in the context of mod and
// in-scope type parameters tp. Any resolution diagnostics are appended to p.Diagnostics.
// Task<T> is allowed here (e.g. for task-scope local annotations); declaration-level
// Task<T> non-escape is enforced separately during signature resolution.
func (p *Program) ResolveTypeInModule(mod *Module, tp map[string]*TypeParamInfo, te cst.TypeExpr) Type {
	if p == nil || mod == nil || te == nil {
		return TypeError
	}
	r := newTransientResolver(p)
	resolved := r.resolveTypeExpr(mod, tp, te, typePosCtx{kind: posGeneral}, false)
	r.checkMapSetEqInType(mod.FilePath, te.NodeSpan(), resolved)
	return resolved
}

// ResolveEffectClauseInModule resolves a CST effect clause in the context of mod
// and in-scope type/effect-row parameters tp.
func (p *Program) ResolveEffectClauseInModule(mod *Module, tp map[string]*TypeParamInfo, ec *cst.EffectClause) *EffectRow {
	if p == nil || mod == nil || ec == nil {
		return EmptyEffectRow()
	}
	r := newTransientResolver(p)
	return r.resolveEffectClause(mod, tp, ec, nil)
}

// LookupSymbol resolves an unqualified identifier in m's lexical scope:
// local declarations (types, fns, consts), then explicit imports, then Prelude built-ins.
// For Prelude symbols, symMod is nil.
func (m *Module) LookupSymbol(name string) (symMod *Module, kind SymbolKind, found bool) {
	if m == nil || name == "" {
		return nil, 0, false
	}
	if td, ok := m.Types[name]; ok {
		return m, td.Kind, true
	}
	if _, ok := m.Fns[name]; ok {
		return m, SymFn, true
	}
	if _, ok := m.Consts[name]; ok {
		return m, SymConst, true
	}
	for _, imp := range m.Imports {
		if imp == nil || imp.LocalName != name {
			continue
		}
		if m.program == nil {
			return nil, 0, false
		}
		srcMod, ok := m.program.moduleByPath[imp.SourceModule]
		if !ok || srcMod == nil {
			return nil, 0, false
		}
		if td, ok := srcMod.Types[imp.SourceName]; ok {
			return srcMod, td.Kind, true
		}
		if _, ok := srcMod.Fns[imp.SourceName]; ok {
			return srcMod, SymFn, true
		}
		if _, ok := srcMod.Consts[imp.SourceName]; ok {
			return srcMod, SymConst, true
		}
		return nil, 0, false
	}
	if td, ok := LookupBuiltinType(name); ok {
		return nil, td.Kind, true
	}
	return nil, 0, false
}

// -----------------------------------------------------------------------------
// Internal Resolver State
// -----------------------------------------------------------------------------

type typePosKind int

const (
	posGeneral typePosKind = iota
	posFnDirectParam
	posEffectSelfReturn
	posSelfEffectOnly
	posImplTarget
)

type typePosCtx struct {
	kind        typePosKind
	selfEffMod  string
	selfEffName string
}

type resolvedFnBinding struct {
	decl  *cst.FnDecl
	sig   *FnSig
	owner *TypeDeclInfo // non-nil for value methods and associated functions
}

type eqCheckSite struct {
	file string
	span cst.Span
	typ  Type
}

type resolver struct {
	prog            *Program
	asDependency    bool
	constDecls      map[*Module]map[string]*cst.ConstDecl
	importByLocal   map[*Module]map[string]*ImportBinding
	memberSeen      map[*Module]map[string]map[string]bool
	fnDeclsByMod    map[*Module][]*resolvedFnBinding
	seenImplRecords []*ImplRecord
	eqSites         []eqCheckSite
}

func newTransientResolver(p *Program) *resolver {
	r := &resolver{
		prog:          p,
		constDecls:    make(map[*Module]map[string]*cst.ConstDecl),
		importByLocal: make(map[*Module]map[string]*ImportBinding),
		memberSeen:    make(map[*Module]map[string]map[string]bool),
		fnDeclsByMod:  make(map[*Module][]*resolvedFnBinding),
	}
	for _, mod := range p.allModules() {
		if mod == nil {
			continue
		}
		byLocal := make(map[string]*ImportBinding, len(mod.Imports))
		for _, imp := range mod.Imports {
			if imp != nil {
				byLocal[imp.LocalName] = imp
			}
		}
		r.importByLocal[mod] = byLocal
	}
	return r
}

func (r *resolver) errorf(file string, span cst.Span, code, format string, args ...any) {
	r.prog.Diagnostics = append(r.prog.Diagnostics, cst.Diagnostic{
		Code:     code,
		Severity: cst.SeverityError,
		File:     file,
		Span:     span,
		Message:  fmt.Sprintf(format, args...),
	})
}

func (r *resolver) recordEqSite(file string, span cst.Span, t Type) {
	if t == nil || IsErrorType(t) {
		return
	}
	r.eqSites = append(r.eqSites, eqCheckSite{file: file, span: span, typ: t})
}

func hasAttr(attrs []*cst.Attr, name string) bool {
	for _, a := range attrs {
		if a != nil && a.Name == name {
			return true
		}
	}
	return false
}

func unwrapParenTypeExpr(te cst.TypeExpr) cst.TypeExpr {
	for {
		p, ok := te.(*cst.ParenType)
		if !ok || p == nil {
			return te
		}
		te = p.Inner
	}
}

func isPlainFnDecl(fn *cst.FnDecl) bool {
	if fn == nil || fn.ReceiverType != "" {
		return false
	}
	for _, p := range fn.Params {
		if p != nil && p.IsSelf {
			return false
		}
	}
	return true
}

func declPackage(td *TypeDeclInfo) string {
	if td == nil {
		return ""
	}
	if td.Package != "" {
		return td.Package
	}
	if td.Module == "" {
		return "std"
	}
	return ""
}

// -----------------------------------------------------------------------------
// Pass 1: Parse / Lint CST & Register Modules
// -----------------------------------------------------------------------------

func cloneStringMapSorted(src map[string]string) map[string]string {
	if len(src) == 0 {
		return nil
	}
	out := make(map[string]string, len(src))
	for _, k := range slices.Sorted(maps.Keys(src)) {
		out[k] = src[k]
	}
	return out
}

func (r *resolver) pass1RegisterModules(inputs []*FileInput) {
	// Determine root canonical namespace and index PackageRecords.
	var rootCanonicalNS string
	pkgRecByKey := make(map[string]*PackageRecord, len(r.prog.Packages))
	externalPkgNS := make(map[string]bool)
	seenPkgNS := make(map[string]*PackageRecord)
	reportedConflict := make(map[string]bool)

	if r.prog.Manifest != nil {
		if r.prog.Manifest.CanonicalName != "" {
			rootCanonicalNS = r.prog.Manifest.CanonicalName
		} else if r.prog.Manifest.PackageName != "" {
			rootCanonicalNS = CanonicalPackageNamespace(r.prog.Manifest.PackageName)
		}
	}

	for _, pr := range r.prog.Packages {
		if pr == nil || pr.CanonicalName == "" {
			continue
		}
		if !pr.IsExternal {
			if rootCanonicalNS == "" {
				rootCanonicalNS = pr.CanonicalName
			}
			pkgRecByKey["root:"+pr.CanonicalName] = pr
		} else {
			externalPkgNS[pr.CanonicalName] = true
			pkgRecByKey["ext:"+pr.CanonicalName] = pr
		}
	}

	// Global <ns> uniqueness check across prog.Packages (SHR-PKG-CONFLICT).
	for _, pr := range r.prog.Packages {
		if pr == nil || pr.CanonicalName == "" {
			continue
		}
		emitConflict := func(msg string) {
			if reportedConflict[pr.CanonicalName] {
				return
			}
			reportedConflict[pr.CanonicalName] = true
			file := "sheer.toml"
			if pr.Manifest != nil && pr.Manifest.Path != "" {
				file = pr.Manifest.Path
			} else if r.prog.Manifest != nil && r.prog.Manifest.Path != "" {
				file = r.prog.Manifest.Path
			}
			r.errorf(file, cst.Span{
				Start: cst.Pos{Line: 1, Column: 1},
				End:   cst.Pos{Line: 1, Column: 1},
			}, "SHR-PKG-CONFLICT", "%s", msg)
		}
		if pr.IsExternal && rootCanonicalNS != "" && pr.CanonicalName == rootCanonicalNS {
			emitConflict(fmt.Sprintf("external package canonical namespace %q collides with root package namespace %q", pr.CanonicalName, rootCanonicalNS))
			continue
		}
		if prev, dup := seenPkgNS[pr.CanonicalName]; dup {
			emitConflict(fmt.Sprintf("duplicate package canonical namespace %q (conflicting packages %q and %q)", pr.CanonicalName, prev.PackageName, pr.PackageName))
			continue
		}
		seenPkgNS[pr.CanonicalName] = pr
	}

	ordered := make([]*FileInput, 0, len(inputs))
	for _, in := range inputs {
		if in != nil {
			ordered = append(ordered, in)
		}
	}
	slices.SortStableFunc(ordered, func(a, b *FileInput) int {
		da := normalizeGlobPath(a.DisplayPath)
		if da == "" {
			da = normalizeGlobPath(a.RelPath)
		}
		db := normalizeGlobPath(b.DisplayPath)
		if db == "" {
			db = normalizeGlobPath(b.RelPath)
		}
		if c := cmp.Compare(da, db); c != 0 {
			return c
		}
		if c := cmp.Compare(a.Package, b.Package); c != 0 {
			return c
		}
		return cmp.Compare(normalizeGlobPath(a.RelPath), normalizeGlobPath(b.RelPath))
	})

	for _, in := range ordered {
		relPath := normalizeGlobPath(in.RelPath)
		displayPath := normalizeGlobPath(in.DisplayPath)
		if displayPath == "" {
			displayPath = relPath
		}

		var file *cst.File
		if in.File == nil {
			var diags []cst.Diagnostic
			file, diags = cst.LintSource(displayPath, in.Source)
			r.prog.Diagnostics = append(r.prog.Diagnostics, diags...)
		} else {
			file = in.File
			if relPath == "" && file.Path != "" {
				relPath = normalizeGlobPath(file.Path)
			}
			if displayPath == "" {
				displayPath = relPath
			}
			diags := cst.Lint(file)
			if in.DisplayPath != "" {
				for i := range diags {
					diags[i].File = displayPath
				}
			}
			r.prog.Diagnostics = append(r.prog.Diagnostics, diags...)
		}

		if file == nil || file.Module == nil || len(file.Module.Path) == 0 {
			continue
		}

		modPath := strings.Join(file.Module.Path, ".")
		if in.embeddedStd {
			if existing, dup := r.prog.moduleByPath[modPath]; dup {
				r.errorf(displayPath, file.Module.Span, "SHR-RES-DUP-MOD",
					"duplicate module path %q (already defined in %q)", modPath, existing.FilePath)
				continue
			}
			mod := NewModule(modPath, "std", displayPath, "")
			mod.SourceRelPath = relPath
			mod.PublicBoundary = false
			mod.IsTestFile = false
			mod.IsExternal = false
			mod.File = file
			mod.origin = OriginEmbeddedStd
			mod.program = r.prog

			r.prog.moduleByPath[modPath] = mod
			r.prog.StdModules = append(r.prog.StdModules, mod)
			continue
		}

		if modPath == "std" || strings.HasPrefix(modPath, "std.") {
			r.errorf(displayPath, file.Module.Span, "SHR-RES-STD-RESERVED",
				"module path %q is reserved for the standard library", modPath)
			continue
		}

		isTest := in.IsTestFile || IsTestFilePath(relPath)

		// Resolve owning package's Manifest, PackageRecord, canonical namespace, and DepAliases.
		pkgManifest := in.PackageManifest
		if pkgManifest == nil && !in.IsExternal {
			pkgManifest = r.prog.Manifest
		}

		var matchedRec *PackageRecord
		if in.Package != "" {
			if in.IsExternal {
				matchedRec = pkgRecByKey["ext:"+in.Package]
			} else {
				matchedRec = pkgRecByKey["root:"+in.Package]
			}
		} else if !in.IsExternal && rootCanonicalNS != "" {
			matchedRec = pkgRecByKey["root:"+rootCanonicalNS]
		}
		if pkgManifest == nil && matchedRec != nil {
			pkgManifest = matchedRec.Manifest
		}

		pkg := in.Package
		if pkg == "" {
			if pkgManifest != nil {
				if pkgManifest.CanonicalName != "" {
					pkg = pkgManifest.CanonicalName
				} else if pkgManifest.PackageName != "" {
					pkg = CanonicalPackageNamespace(pkgManifest.PackageName)
				}
			}
			if pkg == "" {
				if in.IsExternal {
					pkg = file.Module.Path[0]
				} else {
					pkg = "main"
				}
			}
		}

		// Also catch external package colliding with root canonical namespace when
		// CheckFiles is invoked directly without opts.Packages.
		if in.IsExternal && rootCanonicalNS != "" && pkg == rootCanonicalNS && !reportedConflict[pkg] {
			reportedConflict[pkg] = true
			r.errorf(displayPath, file.Module.Span, "SHR-PKG-CONFLICT",
				"external package canonical namespace %q collides with root package namespace %q", pkg, rootCanonicalNS)
		}

		var depAliases map[string]string
		if len(in.DepAliases) > 0 {
			depAliases = cloneStringMapSorted(in.DepAliases)
		} else if matchedRec != nil && len(matchedRec.DepAliases) > 0 {
			depAliases = cloneStringMapSorted(matchedRec.DepAliases)
		} else if pkgManifest != nil && len(pkgManifest.Deps) > 0 {
			depAliases = make(map[string]string, len(pkgManifest.Deps))
			for _, dep := range pkgManifest.Deps {
				depAliases[dep.Alias] = dep.ExpectedCanonicalName()
			}
		}

		// Classify file against its OWN package manifest using package-relative relPath (M6),
		// rewriting any diagnostic file path to displayPath (M8).
		var layer string
		var publicBoundary bool
		if pkgManifest != nil && pkgManifest.Layered {
			var ldiags []cst.Diagnostic
			if isTest {
				layer, ldiags = pkgManifest.ClassifyTestFile(relPath)
			} else {
				layer, ldiags = pkgManifest.ClassifyFile(relPath)
			}
			if displayPath != relPath {
				for i := range ldiags {
					ldiags[i].File = displayPath
				}
			}
			r.prog.Diagnostics = append(r.prog.Diagnostics, ldiags...)
			if rule := pkgManifest.LayerByName[layer]; rule != nil {
				publicBoundary = rule.PublicBoundary
			}
		} else {
			layer = in.Layer
		}

		// Self-alias & own-module first-segment ban (SHR-PKG-NAMESPACE, P0-1 Attack B).
		seg0 := file.Module.Path[0]
		seg0ReportedAsAlias := false
		if len(depAliases) > 0 {
			for _, alias := range slices.Sorted(maps.Keys(depAliases)) {
				if alias == pkg {
					r.errorf(displayPath, file.Module.Span, "SHR-PKG-NAMESPACE",
						"dependency alias %q cannot match package's own canonical namespace %q", alias, pkg)
					if alias == seg0 {
						seg0ReportedAsAlias = true
					}
				} else if alias == seg0 {
					r.errorf(displayPath, file.Module.Span, "SHR-PKG-NAMESPACE",
						"dependency alias %q collides with first segment of module %q in package %q", alias, modPath, pkg)
					seg0ReportedAsAlias = true
				}
			}
		}

		// Dependency module prefix rule (SHR-PKG-NAMESPACE): every module in a
		// dependency (or root under --as-dependency) must start with <ns_P>.
		if in.IsExternal || r.asDependency {
			if pkgManifest != nil || len(r.prog.Packages) > 0 || !strings.Contains(pkg, ".") {
				if seg0 != pkg {
					r.errorf(displayPath, file.Module.Span, "SHR-PKG-NAMESPACE",
						"module %q in package %q must begin with package namespace %q", modPath, pkg, pkg)
				}
			} else if modPath != pkg && !strings.HasPrefix(modPath, pkg+".") {
				r.errorf(displayPath, file.Module.Span, "SHR-PKG-NAMESPACE",
					"module %q in package %q must begin with package namespace %q", modPath, pkg, pkg)
			}
		}

		// Root module collision with external dependency namespaces (SHR-PKG-NAMESPACE).
		if !in.IsExternal && !seg0ReportedAsAlias && externalPkgNS[seg0] {
			r.errorf(displayPath, file.Module.Span, "SHR-PKG-NAMESPACE",
				"root module %q cannot begin with external package namespace %q", modPath, seg0)
		}

		if existing, dup := r.prog.moduleByPath[modPath]; dup {
			r.errorf(displayPath, file.Module.Span, "SHR-RES-DUP-MOD",
				"duplicate module path %q (already defined in %q)", modPath, existing.FilePath)
			continue
		}

		mod := NewModule(modPath, pkg, displayPath, layer)
		mod.SourceRelPath = relPath
		mod.PublicBoundary = publicBoundary
		mod.IsTestFile = isTest
		mod.IsExternal = in.IsExternal
		mod.Manifest = pkgManifest
		mod.DepAliases = depAliases
		mod.File = file
		if in.IsExternal {
			mod.origin = OriginExternalDep
		} else {
			mod.origin = OriginUserRoot
		}
		mod.program = r.prog

		r.prog.moduleByPath[modPath] = mod
		r.prog.Modules = append(r.prog.Modules, mod)
	}

	slices.SortFunc(r.prog.StdModules, func(a, b *Module) int {
		return cmp.Compare(a.Path, b.Path)
	})
	slices.SortFunc(r.prog.Modules, func(a, b *Module) int {
		return cmp.Compare(a.Path, b.Path)
	})
}

// -----------------------------------------------------------------------------
// Pass 2: Collect Top-Level Declarations (Names, Metadata & Layer Rules)
// -----------------------------------------------------------------------------

func (r *resolver) pass2CollectDecls() {
	for _, mod := range r.prog.allModules() {
		if mod == nil || mod.File == nil {
			continue
		}
		r.constDecls[mod] = make(map[string]*cst.ConstDecl)
		r.memberSeen[mod] = make(map[string]map[string]bool)

		seenTop := make(map[string]bool)
		checkTopDup := func(name string, span cst.Span) bool {
			if name == "" {
				return false
			}
			if seenTop[name] {
				r.errorf(mod.FilePath, span, "SHR-RES-DUP-001",
					"duplicate top-level declaration %q in module %q", name, mod.Path)
				return true
			}
			seenTop[name] = true
			return false
		}

		// Sub-step 2a: Register top-level types, consts, and plain fns, plus layer declaration rules.
		for _, decl := range mod.File.Decls {
			if decl == nil {
				continue
			}
			switch d := decl.(type) {
			case *cst.StructDecl:
				if checkTopDup(d.Name, d.Span) {
					continue
				}
				mod.AddType(&TypeDeclInfo{
					Module:    mod.Path,
					Package:   mod.Package,
					Name:      d.Name,
					Kind:      SymStruct,
					Pub:       d.Pub,
					Sensitive: hasAttr(d.Attrs, "sensitive"),
					Span:      d.Span,
				})

			case *cst.EnumDecl:
				if checkTopDup(d.Name, d.Span) {
					continue
				}
				mod.AddType(&TypeDeclInfo{
					Module:    mod.Path,
					Package:   mod.Package,
					Name:      d.Name,
					Kind:      SymEnum,
					Pub:       d.Pub,
					Sensitive: hasAttr(d.Attrs, "sensitive"),
					Span:      d.Span,
				})

			case *cst.TypeDecl:
				if checkTopDup(d.Name, d.Span) {
					continue
				}
				mod.AddType(&TypeDeclInfo{
					Module:    mod.Path,
					Package:   mod.Package,
					Name:      d.Name,
					Kind:      SymTypeWrapper,
					Pub:       d.Pub,
					Sensitive: hasAttr(d.Attrs, "sensitive"),
					Span:      d.Span,
				})

			case *cst.EffectDecl:
				if checkTopDup(d.Name, d.Span) {
					continue
				}
				mod.AddType(&TypeDeclInfo{
					Module:  mod.Path,
					Package: mod.Package,
					Name:    d.Name,
					Kind:    SymEffect,
					Pub:     d.Pub,
					Sealed:  hasAttr(d.Attrs, "sealed"),
					Span:    d.Span,
				})

			case *cst.InterfaceDecl:
				if checkTopDup(d.Name, d.Span) {
					continue
				}
				mod.AddType(&TypeDeclInfo{
					Module:  mod.Path,
					Package: mod.Package,
					Name:    d.Name,
					Kind:    SymInterface,
					Pub:     d.Pub,
					Span:    d.Span,
				})

			case *cst.ActorDecl:
				if checkTopDup(d.Name, d.Span) {
					continue
				}
				mod.AddType(&TypeDeclInfo{
					Module:  mod.Path,
					Package: mod.Package,
					Name:    d.Name,
					Kind:    SymActor,
					Pub:     d.Pub,
					Span:    d.Span,
				})

			case *cst.ConstDecl:
				if checkTopDup(d.Name, d.Span) {
					continue
				}
				mod.AddConst(d.Name, nil)
				r.constDecls[mod][d.Name] = d

			case *cst.ImplDecl:
				// Handled in Pass 5 and checkProgramLayers.

			case *cst.FnDecl:
				isTestAttr := hasAttr(d.Attrs, "test")
				if isTestAttr {
					if !mod.IsTestFile && d.Pub {
						r.errorf(mod.FilePath, d.Span, "SHR-LAYER-VIOLATION",
							"inline `@test` function %q in production file cannot be `pub`", d.Name)
					}
					if !isPlainFnDecl(d) {
						r.errorf(mod.FilePath, d.Span, "SHR-LAYER-VIOLATION",
							"`@test` function %q cannot have a receiver or `self` parameter", d.Name)
					}
				}
				if isPlainFnDecl(d) {
					if mod.IsTestFile && d.Name == "main" && d.Pub {
						r.errorf(mod.FilePath, d.Span, "SHR-LAYER-VIOLATION",
							"`pub fn main()` is forbidden in test file %q", mod.FilePath)
					}
					if checkTopDup(d.Name, d.Span) {
						continue
					}
					sig := &FnSig{
						Module:       mod.Path,
						Name:         d.Name,
						Pub:          d.Pub,
						IsTest:       isTestAttr,
						IsExclusive:  hasAttr(d.Attrs, "exclusive"),
						IsIdempotent: hasAttr(d.Attrs, "idempotent"),
						Decl:         d,
					}
					mod.AddFn(sig)
					r.fnDeclsByMod[mod] = append(r.fnDeclsByMod[mod], &resolvedFnBinding{decl: d, sig: sig})
				}
			}
		}

		// Sub-step 2b: Reserve synthetic `from` and `value` members on `type` wrappers,
		// then associate value methods and associated functions with their owner types.
		for _, typeName := range mod.TypeOrder {
			td := mod.Types[typeName]
			if td == nil || td.Kind != SymTypeWrapper {
				continue
			}
			members := r.ensureMemberSet(mod, td.Name)
			members["from"] = true
			members["value"] = true
			td.Methods = append(td.Methods,
				&FnSig{
					Module:       mod.Path,
					ReceiverType: td.Name,
					HasSelf:      false,
					Name:         "from",
					Effects:      EmptyEffectRow(),
					Pub:          td.Pub,
					IsBuiltin:    true,
				},
				&FnSig{
					Module:       mod.Path,
					ReceiverType: td.Name,
					HasSelf:      true,
					Name:         "value",
					Effects:      EmptyEffectRow(),
					Pub:          td.Pub,
					IsBuiltin:    true,
				},
			)
		}

		for _, decl := range mod.File.Decls {
			fn, ok := decl.(*cst.FnDecl)
			if !ok || fn == nil || isPlainFnDecl(fn) {
				continue
			}
			if fn.ReceiverType != "" {
				owner, exists := mod.Types[fn.ReceiverType]
				if !exists || !isValueMethodOwnerKind(owner.Kind) {
					r.errorf(mod.FilePath, fn.Span, "SHR-RES-METHOD-OWNER",
						"associated function `%s.%s` must be declared in the defining module of a `struct`, `enum`, or `type`",
						fn.ReceiverType, fn.Name)
					continue
				}
				members := r.ensureMemberSet(mod, owner.Name)
				if members[fn.Name] {
					r.errorf(mod.FilePath, fn.Span, "SHR-RES-DUP-001",
						"duplicate member %q on type %q", fn.Name, owner.Name)
					continue
				}
				members[fn.Name] = true
				sig := &FnSig{
					Module:       mod.Path,
					ReceiverType: owner.Name,
					HasSelf:      false,
					Name:         fn.Name,
					Pub:          fn.Pub,
					IsIdempotent: hasAttr(fn.Attrs, "idempotent"),
					Decl:         fn,
				}
				owner.Methods = append(owner.Methods, sig)
				r.fnDeclsByMod[mod] = append(r.fnDeclsByMod[mod], &resolvedFnBinding{decl: fn, sig: sig, owner: owner})
				continue
			}

			// Value method (`self: T` or `mut self: T`).
			if len(fn.Params) == 0 || fn.Params[0] == nil || !fn.Params[0].IsSelf {
				continue
			}
			selfParam := fn.Params[0]
			if selfParam.Type == nil {
				// Already reported by cst.Lint (SHR-LINT-SELF-001).
				continue
			}
			inner := unwrapParenTypeExpr(selfParam.Type)
			nt, ok := inner.(*cst.NamedType)
			if !ok || len(nt.Path) != 1 {
				r.errorf(mod.FilePath, selfParam.Span, "SHR-RES-METHOD-OWNER",
					"value method %q receiver must be a `struct`, `enum`, or `type` defined in module %q",
					fn.Name, mod.Path)
				continue
			}
			owner, exists := mod.Types[nt.Path[0]]
			if !exists || !isValueMethodOwnerKind(owner.Kind) {
				r.errorf(mod.FilePath, selfParam.Span, "SHR-RES-METHOD-OWNER",
					"value method %q receiver %q must be a `struct`, `enum`, or `type` defined in module %q",
					fn.Name, nt.Path[0], mod.Path)
				continue
			}
			members := r.ensureMemberSet(mod, owner.Name)
			if members[fn.Name] {
				r.errorf(mod.FilePath, fn.Span, "SHR-RES-DUP-001",
					"duplicate member %q on type %q", fn.Name, owner.Name)
				continue
			}
			members[fn.Name] = true
			sig := &FnSig{
				Module:       mod.Path,
				ReceiverType: owner.Name,
				HasSelf:      true,
				SelfMutable:  selfParam.Mutable,
				Name:         fn.Name,
				Pub:          fn.Pub,
				IsIdempotent: hasAttr(fn.Attrs, "idempotent"),
				Decl:         fn,
			}
			owner.Methods = append(owner.Methods, sig)
			r.fnDeclsByMod[mod] = append(r.fnDeclsByMod[mod], &resolvedFnBinding{decl: fn, sig: sig, owner: owner})
		}
	}
}

func isValueMethodOwnerKind(k SymbolKind) bool {
	return k == SymStruct || k == SymEnum || k == SymTypeWrapper
}

func (r *resolver) ensureMemberSet(mod *Module, typeName string) map[string]bool {
	byType := r.memberSeen[mod]
	if byType == nil {
		byType = make(map[string]map[string]bool)
		r.memberSeen[mod] = byType
	}
	set := byType[typeName]
	if set == nil {
		set = make(map[string]bool)
		byType[typeName] = set
	}
	return set
}

// -----------------------------------------------------------------------------
// Pass 3: Resolve Imports & Production/Test Isolation
// -----------------------------------------------------------------------------

type importRequest struct {
	sourceName string
	localName  string
	span       cst.Span
}

func (r *resolver) pass3ResolveImports() {
	for _, mod := range r.prog.allModules() {
		if mod == nil || mod.File == nil {
			continue
		}
		byLocal := make(map[string]*ImportBinding)
		r.importByLocal[mod] = byLocal

		for _, imp := range mod.File.Imports {
			if imp == nil {
				continue
			}

			var srcModPath string
			var items []importRequest
			if imp.Items != nil {
				if len(imp.Path) == 0 {
					r.errorf(mod.FilePath, imp.Span, "SHR-RES-IMPORT-001", "empty module path in import declaration")
					continue
				}
				srcModPath = strings.Join(imp.Path, ".")
				for _, item := range imp.Items {
					if item == nil {
						continue
					}
					local := item.Name
					if item.Alias != "" {
						local = item.Alias
					}
					items = append(items, importRequest{
						sourceName: item.Name,
						localName:  local,
						span:       item.Span,
					})
				}
			} else {
				if len(imp.Path) < 2 {
					r.errorf(mod.FilePath, imp.Span, "SHR-RES-IMPORT-001",
						"import path %q must specify both module and symbol", strings.Join(imp.Path, "."))
					continue
				}
				srcModPath = strings.Join(imp.Path[:len(imp.Path)-1], ".")
				sym := imp.Path[len(imp.Path)-1]
				local := sym
				if imp.Alias != "" {
					local = imp.Alias
				}
				items = append(items, importRequest{
					sourceName: sym,
					localName:  local,
					span:       imp.Span,
				})
			}

			targetMod, ok := r.resolveImportedModule(mod, srcModPath, imp.Span)
			if !ok {
				continue
			}

			for _, req := range items {
				isPub, exists := r.lookupModuleExport(targetMod, req.sourceName)
				if !exists {
					r.errorf(mod.FilePath, req.span, "SHR-RES-IMPORT-001",
						"symbol %q not found in module %q", req.sourceName, srcModPath)
					continue
				}
				if targetMod != mod && !isPub {
					r.errorf(mod.FilePath, req.span, "SHR-RES-VIS-001",
						"cannot import private symbol %q from module %q", req.sourceName, srcModPath)
				}
				if r.hasLocalTopSymbol(mod, req.localName) || byLocal[req.localName] != nil {
					r.errorf(mod.FilePath, req.span, "SHR-RES-DUP-001",
						"imported binding %q collides with an existing symbol in module %q", req.localName, mod.Path)
					continue
				}

				binding := &ImportBinding{
					LocalName:    req.localName,
					SourceModule: targetMod.Path,
					SourceName:   req.sourceName,
					Span:         req.span,
				}
				mod.Imports = append(mod.Imports, binding)
				byLocal[req.localName] = binding
			}
		}
	}
}

func (r *resolver) resolveImportedModule(mod *Module, srcModPath string, span cst.Span) (*Module, bool) {
	// Hierarchical std.* namespaces.
	if srcModPath == "std" || strings.HasPrefix(srcModPath, "std.") {
		known := IsKnownStdModule(srcModPath)
		targetMod, diags := r.prog.CheckModuleAccess(mod, srcModPath, span)
		if !known || targetMod == nil {
			r.errorf(mod.FilePath, span, "SHR-RES-IMPORT-001",
				"unknown standard library module %q", srcModPath)
			return nil, false
		}
		r.prog.Diagnostics = append(r.prog.Diagnostics, diags...)
		return targetMod, true
	}

	targetMod, diags := r.prog.CheckModuleAccess(mod, srcModPath, span)
	r.prog.Diagnostics = append(r.prog.Diagnostics, diags...)
	if targetMod == nil {
		if len(diags) == 0 {
			r.errorf(mod.FilePath, span, "SHR-RES-IMPORT-001",
				"module %q not found", srcModPath)
		}
		return nil, false
	}
	return targetMod, true
}

func (r *resolver) lookupModuleExport(mod *Module, name string) (isPub bool, exists bool) {
	if td, ok := mod.Types[name]; ok {
		return td.Pub, true
	}
	if fn, ok := mod.Fns[name]; ok {
		return fn.Pub, true
	}
	if _, ok := mod.Consts[name]; ok {
		if byName := r.constDecls[mod]; byName != nil {
			if cd := byName[name]; cd != nil {
				return cd.Pub, true
			}
		}
		return true, true
	}
	return false, false
}

func (r *resolver) hasLocalTopSymbol(mod *Module, name string) bool {
	if _, ok := mod.Types[name]; ok {
		return true
	}
	if _, ok := mod.Fns[name]; ok {
		return true
	}
	if _, ok := mod.Consts[name]; ok {
		return true
	}
	return false
}

// -----------------------------------------------------------------------------
// Pass 4: Resolve Signatures, Bounds, Effect Type Positions & Task Non-Escape
// -----------------------------------------------------------------------------

func (r *resolver) pass4ResolveSignatures() {
	// Sub-pass 4a: Register type parameter lists on all nominal type declarations first
	// so forward references across declarations and modules know exact generic arities.
	for _, mod := range r.prog.allModules() {
		if mod == nil || mod.File == nil {
			continue
		}
		for _, decl := range mod.File.Decls {
			switch d := decl.(type) {
			case *cst.StructDecl:
				if td := mod.Types[d.Name]; td != nil && td.Span == d.Span {
					r.rejectNominalRowParams(mod, d.Name, d.TypeParams, d.Span)
					td.TypeParams = initTypeParams(d.TypeParams)
				}
			case *cst.EnumDecl:
				if td := mod.Types[d.Name]; td != nil && td.Span == d.Span {
					r.rejectNominalRowParams(mod, d.Name, d.TypeParams, d.Span)
					td.TypeParams = initTypeParams(d.TypeParams)
				}
			case *cst.TypeDecl:
				if td := mod.Types[d.Name]; td != nil && td.Span == d.Span {
					r.rejectNominalRowParams(mod, d.Name, d.TypeParams, d.Span)
					td.TypeParams = initTypeParams(d.TypeParams)
				}
			case *cst.InterfaceDecl:
				if td := mod.Types[d.Name]; td != nil && td.Span == d.Span {
					r.rejectNominalRowParams(mod, d.Name, d.TypeParams, d.Span)
					td.TypeParams = initTypeParams(d.TypeParams)
				}
			case *cst.ActorDecl:
				if td := mod.Types[d.Name]; td != nil && td.Span == d.Span {
					r.rejectNominalRowParams(mod, d.Name, d.TypeParams, d.Span)
					td.TypeParams = initTypeParams(d.TypeParams)
				}
			}
		}
	}

	// Sub-pass 4a-bounds: Resolve type parameter bounds on all nominal type declarations.
	for _, mod := range r.prog.allModules() {
		if mod == nil || mod.File == nil {
			continue
		}
		for _, decl := range mod.File.Decls {
			switch d := decl.(type) {
			case *cst.StructDecl:
				if td := mod.Types[d.Name]; td != nil && td.Span == d.Span {
					r.resolveTypeParamBounds(mod, d.TypeParams, td.TypeParams)
				}
			case *cst.EnumDecl:
				if td := mod.Types[d.Name]; td != nil && td.Span == d.Span {
					r.resolveTypeParamBounds(mod, d.TypeParams, td.TypeParams)
				}
			case *cst.TypeDecl:
				if td := mod.Types[d.Name]; td != nil && td.Span == d.Span {
					r.resolveTypeParamBounds(mod, d.TypeParams, td.TypeParams)
				}
			case *cst.InterfaceDecl:
				if td := mod.Types[d.Name]; td != nil && td.Span == d.Span {
					r.resolveTypeParamBounds(mod, d.TypeParams, td.TypeParams)
				}
			case *cst.ActorDecl:
				if td := mod.Types[d.Name]; td != nil && td.Span == d.Span {
					r.resolveTypeParamBounds(mod, d.TypeParams, td.TypeParams)
				}
			}
		}
	}

	// Sub-pass 4b: Resolve all declaration bodies and function/method signatures.
	for _, mod := range r.prog.allModules() {
		if mod == nil || mod.File == nil {
			continue
		}
		for _, decl := range mod.File.Decls {
			switch d := decl.(type) {
			case *cst.StructDecl:
				td := mod.Types[d.Name]
				if td == nil || td.Span != d.Span {
					continue
				}
				tpMap := typeParamMap(td.TypeParams)
				for _, f := range d.Fields {
					if f == nil {
						continue
					}
					ft := r.resolveTypeExpr(mod, tpMap, f.Type, typePosCtx{kind: posGeneral}, true)
					r.recordEqSite(mod.FilePath, f.Span, ft)
					td.Fields = append(td.Fields, &FieldInfo{
						Name:      f.Name,
						Type:      ft,
						Pub:       f.Pub,
						Sensitive: hasAttr(f.Attrs, "sensitive"),
						Span:      f.Span,
					})
				}

			case *cst.EnumDecl:
				td := mod.Types[d.Name]
				if td == nil || td.Span != d.Span {
					continue
				}
				tpMap := typeParamMap(td.TypeParams)
				for _, v := range d.Variants {
					if v == nil {
						continue
					}
					payload := make([]Type, 0, len(v.Payload))
					for _, pte := range v.Payload {
						pt := r.resolveTypeExpr(mod, tpMap, pte, typePosCtx{kind: posGeneral}, true)
						r.recordEqSite(mod.FilePath, pte.NodeSpan(), pt)
						payload = append(payload, pt)
					}
					td.Variants = append(td.Variants, &VariantInfo{
						Name:    v.Name,
						Payload: payload,
						Span:    v.Span,
					})
				}

			case *cst.TypeDecl:
				td := mod.Types[d.Name]
				if td == nil || td.Span != d.Span {
					continue
				}
				tpMap := typeParamMap(td.TypeParams)
				var inner Type = TypeError
				if d.Inner != nil {
					inner = r.resolveTypeExpr(mod, tpMap, d.Inner, typePosCtx{kind: posGeneral}, true)
					r.recordEqSite(mod.FilePath, d.Inner.NodeSpan(), inner)
				}
				td.InnerType = inner
				r.populateTypeWrapperSyntheticMethods(mod, td)

			case *cst.ConstDecl:
				if cd := r.constDecls[mod][d.Name]; cd != d {
					continue
				}
				ct := r.resolveTypeExpr(mod, nil, d.Type, typePosCtx{kind: posGeneral}, true)
				r.recordEqSite(mod.FilePath, d.Type.NodeSpan(), ct)
				mod.Consts[d.Name] = ct

			case *cst.EffectDecl:
				td := mod.Types[d.Name]
				if td == nil || td.Span != d.Span {
					continue
				}
				for _, op := range d.Ops {
					if op == nil {
						continue
					}
					opSig := r.resolveEffectOpSig(mod, td, op)
					td.Ops = append(td.Ops, opSig)
				}

			case *cst.InterfaceDecl:
				td := mod.Types[d.Name]
				if td == nil || td.Span != d.Span {
					continue
				}
				ifaceTP := typeParamMap(td.TypeParams)
				for _, m := range d.Methods {
					if m == nil {
						continue
					}
					mSig := r.resolveInterfaceMethodSig(mod, td, ifaceTP, m)
					td.Methods = append(td.Methods, mSig)
				}

			case *cst.ActorDecl:
				td := mod.Types[d.Name]
				if td == nil || td.Span != d.Span {
					continue
				}
				r.resolveActorDecl(mod, td, d)
			}
		}

		// Resolve plain functions, value methods, and associated functions.
		for _, fb := range r.fnDeclsByMod[mod] {
			r.resolveTopOrMemberFnSig(mod, fb)
		}
	}
}

func initTypeParams(cstParams []*cst.TypeParam) []*TypeParamInfo {
	if len(cstParams) == 0 {
		return nil
	}
	out := make([]*TypeParamInfo, 0, len(cstParams))
	for _, tp := range cstParams {
		if tp == nil {
			continue
		}
		out = append(out, &TypeParamInfo{
			Name:        tp.Name,
			IsEffectRow: tp.IsEffectRow,
		})
	}
	return out
}

func typeParamMap(params []*TypeParamInfo) map[string]*TypeParamInfo {
	if len(params) == 0 {
		return nil
	}
	m := make(map[string]*TypeParamInfo, len(params))
	for _, p := range params {
		if p != nil && p.Name != "" {
			m[p.Name] = p
		}
	}
	return m
}

func buildTypeParamMap(slicesList ...[]*TypeParamInfo) map[string]*TypeParamInfo {
	total := 0
	for _, s := range slicesList {
		total += len(s)
	}
	if total == 0 {
		return nil
	}
	out := make(map[string]*TypeParamInfo, total)
	for _, s := range slicesList {
		for _, p := range s {
			if p != nil && p.Name != "" {
				out[p.Name] = p
			}
		}
	}
	return out
}

func countDataTypeParams(params []*TypeParamInfo) int {
	n := 0
	for _, p := range params {
		if p != nil && !p.IsEffectRow {
			n++
		}
	}
	return n
}

func (r *resolver) resolveTypeParamBounds(mod *Module, cstParams []*cst.TypeParam, infos []*TypeParamInfo, outerSlices ...[]*TypeParamInfo) {
	allSlices := make([][]*TypeParamInfo, 0, len(outerSlices)+1)
	allSlices = append(allSlices, outerSlices...)
	allSlices = append(allSlices, infos)
	tpMap := buildTypeParamMap(allSlices...)

	infoIdx := 0
	for _, tp := range cstParams {
		if tp == nil {
			continue
		}
		info := infos[infoIdx]
		infoIdx++
		if tp.IsEffectRow {
			continue
		}
		for _, bte := range tp.Bounds {
			if bte == nil {
				continue
			}
			bt := r.resolveTypeExpr(mod, tpMap, bte, typePosCtx{kind: posImplTarget}, true)
			if IsErrorType(bt) {
				continue
			}
			nt, ok := bt.(*NamedType)
			if !ok || nt.Kind != SymInterface {
				r.errorf(mod.FilePath, bte.NodeSpan(), "SHR-TYPE-BOUND-NOT-IFACE",
					"generic bound `%s` on type parameter `%s` must be an `interface`", bt.String(), tp.Name)
				if ok && nt.Kind == SymEffect {
					r.errorf(mod.FilePath, bte.NodeSpan(), "SHR-EFFECT-TYPE-POS",
						"effect `%s` cannot be used as a generic type parameter bound", nt.Name)
				}
				continue
			}
			r.recordEqSite(mod.FilePath, bte.NodeSpan(), nt)
			info.Bounds = append(info.Bounds, nt)
		}
	}
}

func (r *resolver) populateTypeWrapperSyntheticMethods(mod *Module, td *TypeDeclInfo) {
	var tpArgs []Type
	for _, tp := range td.TypeParams {
		if tp != nil && !tp.IsEffectRow {
			tpArgs = append(tpArgs, &TypeParamType{Name: tp.Name, Bounds: tp.Bounds})
		}
	}
	selfType := &NamedType{
		Module: mod.Path,
		Name:   td.Name,
		Kind:   SymTypeWrapper,
		Args:   tpArgs,
	}
	inner := td.InnerType
	if inner == nil {
		inner = TypeError
	}
	for _, m := range td.Methods {
		if m == nil || !m.IsBuiltin {
			continue
		}
		switch m.Name {
		case "from":
			m.TypeParams = td.TypeParams
			m.Params = []*ParamInfo{{Name: "value", Type: inner}}
			m.Return = namedResult(selfType, TypeString)
			m.Effects = EmptyEffectRow()
		case "value":
			m.TypeParams = td.TypeParams
			m.Params = []*ParamInfo{{Name: "self", IsSelf: true, Type: selfType}}
			m.Return = inner
			m.Effects = EmptyEffectRow()
		}
	}
}

func (r *resolver) rejectNominalRowParams(mod *Module, declName string, cstParams []*cst.TypeParam, fallbackSpan cst.Span) {
	for _, tp := range cstParams {
		if tp == nil || !tp.IsEffectRow {
			continue
		}
		span := tp.Span
		if span.Start.Line == 0 {
			span = fallbackSpan
		}
		r.errorf(mod.FilePath, span, "SHR-TYPE-ROWPARAM",
			"type declaration `%s` cannot declare effect row parameter `<effects %s>`",
			declName, tp.Name)
	}
}

func (r *resolver) resolveEffectOpSig(mod *Module, eff *TypeDeclInfo, op *cst.FnDecl) *FnSig {
	for _, tp := range op.TypeParams {
		if tp == nil || tp.IsEffectRow {
			continue
		}
		span := tp.Span
		if span.Start.Line == 0 {
			span = op.Span
		}
		r.errorf(mod.FilePath, span, "SHR-EFFECT-OP-TYPEPARAM",
			"effect operation `%s.%s` cannot declare data type parameter `<%s>` (only `<effects R>` row parameters are permitted)",
			eff.Name, op.Name, tp.Name)
	}
	tps := initTypeParams(op.TypeParams)
	r.resolveTypeParamBounds(mod, op.TypeParams, tps)
	tpMap := buildTypeParamMap(tps)

	params := make([]*ParamInfo, 0, len(op.Params))
	for _, p := range op.Params {
		if p == nil || p.IsSelf {
			continue
		}
		pt := r.resolveTypeExpr(mod, tpMap, p.Type, typePosCtx{kind: posGeneral}, true)
		r.recordEqSite(mod.FilePath, p.Span, pt)
		params = append(params, &ParamInfo{
			Name:    p.Name,
			Mutable: p.Mutable,
			Type:    pt,
		})
	}

	var ret Type = TypeUnit
	if op.ReturnType != nil {
		ret = r.resolveTypeExpr(mod, tpMap, op.ReturnType, typePosCtx{
			kind:        posEffectSelfReturn,
			selfEffMod:  mod.Path,
			selfEffName: eff.Name,
		}, true)
		r.recordEqSite(mod.FilePath, op.ReturnType.NodeSpan(), ret)
	}

	effRow := r.resolveEffectClause(mod, tpMap, op.Effects, nil)
	if op.Effects != nil {
		for _, atom := range effRow.Atoms {
			if atom.Kind != AtomSuspends && atom.Kind != AtomRowVar {
				r.errorf(mod.FilePath, op.Effects.Span, "SHR-EFFECT-OP-EFFECT",
					"effect operation `%s.%s` may only declare `suspends` or effect row variables, not `%s`",
					eff.Name, op.Name, atom.String())
			}
		}
	}

	var hostOp stdembed.HostOpID
	if mod.IsEmbeddedStd() && stdembed.IsRootEffectModule(mod.Path, eff.Name) {
		entry, ok := stdembed.LookupEffectHostOp(mod.Path, eff.Name, op.Name)
		if !ok {
			r.errorf(mod.FilePath, op.Span, "SHR-HOST-ABI-UNKNOWN",
				"root effect operation `%s.%s` in embedded std module %q is not registered in closed Host ABI v1",
				eff.Name, op.Name, mod.Path)
		} else {
			hostOp = entry.ID
		}
	}

	return &FnSig{
		Module:       mod.Path,
		ReceiverType: eff.Name,
		Name:         op.Name,
		TypeParams:   tps,
		Params:       params,
		Return:       ret,
		Effects:      effRow,
		Pub:          eff.Pub,
		IsIdempotent: hasAttr(op.Attrs, "idempotent"),
		HostOp:       hostOp,
		Decl:         op,
	}
}

func (r *resolver) resolveInterfaceMethodSig(mod *Module, iface *TypeDeclInfo, _ map[string]*TypeParamInfo, m *cst.FnDecl) *FnSig {
	for _, tp := range m.TypeParams {
		if tp == nil {
			continue
		}
		span := tp.Span
		if span.Start.Line == 0 {
			span = m.Span
		}
		paramLabel := tp.Name
		if tp.IsEffectRow {
			paramLabel = "effects " + tp.Name
		}
		r.errorf(mod.FilePath, span, "SHR-IFACE-METHOD-TYPEPARAM",
			"interface method `%s.%s` cannot declare method-level type parameter `<%s>` (declare type parameters on `interface %s<...>` instead)",
			iface.Name, m.Name, paramLabel, iface.Name)
	}
	tps := initTypeParams(m.TypeParams)
	r.resolveTypeParamBounds(mod, m.TypeParams, tps, iface.TypeParams)
	tpMap := buildTypeParamMap(iface.TypeParams, tps)

	params := make([]*ParamInfo, 0, len(m.Params))
	hasSelf := false
	selfMut := false
	for _, p := range m.Params {
		if p == nil {
			continue
		}
		if p.IsSelf {
			hasSelf = true
			selfMut = p.Mutable
			if p.Mutable {
				r.errorf(mod.FilePath, p.Span, "SHR-IFACE-IMPURE",
					"`interface` methods are strictly pure and cannot take `mut self`")
			}
			params = append(params, &ParamInfo{Name: "self", IsSelf: true, Mutable: p.Mutable})
			continue
		}
		pt := r.resolveTypeExpr(mod, tpMap, p.Type, typePosCtx{kind: posGeneral}, true)
		r.recordEqSite(mod.FilePath, p.Span, pt)
		params = append(params, &ParamInfo{
			Name:    p.Name,
			Mutable: p.Mutable,
			Type:    pt,
		})
	}

	var ret Type = TypeUnit
	if m.ReturnType != nil {
		ret = r.resolveTypeExpr(mod, tpMap, m.ReturnType, typePosCtx{kind: posGeneral}, true)
		r.recordEqSite(mod.FilePath, m.ReturnType.NodeSpan(), ret)
	}

	effRow := r.resolveEffectClause(mod, tpMap, m.Effects, nil)
	if !effRow.IsEmpty() {
		span := m.Span
		if m.Effects != nil {
			span = m.Effects.Span
		}
		r.errorf(mod.FilePath, span, "SHR-IFACE-IMPURE",
			"`interface` method `%s.%s` must be pure (`effects {}`)", iface.Name, m.Name)
	}

	return &FnSig{
		Module:       mod.Path,
		ReceiverType: iface.Name,
		HasSelf:      hasSelf,
		SelfMutable:  selfMut,
		Name:         m.Name,
		TypeParams:   tps,
		Params:       params,
		Return:       ret,
		Effects:      effRow,
		Pub:          iface.Pub,
		IsIdempotent: hasAttr(m.Attrs, "idempotent"),
		Decl:         m,
	}
}

func (r *resolver) resolveActorDecl(mod *Module, td *TypeDeclInfo, d *cst.ActorDecl) {
	actorTP := buildTypeParamMap(td.TypeParams)

	var actorTPArgs []Type
	for _, tp := range td.TypeParams {
		if tp != nil && !tp.IsEffectRow {
			actorTPArgs = append(actorTPArgs, &TypeParamType{Name: tp.Name, Bounds: tp.Bounds})
		}
	}
	actorSelfType := &NamedType{
		Module: mod.Path,
		Name:   td.Name,
		Kind:   SymActor,
		Args:   actorTPArgs,
	}

	for _, p := range d.Params {
		if p == nil || p.IsSelf {
			continue
		}
		pt := r.resolveTypeExpr(mod, actorTP, p.Type, typePosCtx{kind: posGeneral}, true)
		r.recordEqSite(mod.FilePath, p.Span, pt)
		td.CtorParams = append(td.CtorParams, &ParamInfo{
			Name:    p.Name,
			Mutable: p.Mutable,
			Type:    pt,
		})
	}

	for _, st := range d.States {
		if st == nil {
			continue
		}
		stType := r.resolveTypeExpr(mod, actorTP, st.Type, typePosCtx{kind: posGeneral}, true)
		r.recordEqSite(mod.FilePath, st.Span, stType)
		td.States = append(td.States, &FieldInfo{
			Name:      st.Name,
			Type:      stType,
			Pub:       false,
			Sensitive: hasAttr(st.Attrs, "sensitive"),
			Span:      st.Span,
		})
	}

	for _, m := range d.Methods {
		if m == nil {
			continue
		}
		tps := initTypeParams(m.TypeParams)
		r.resolveTypeParamBounds(mod, m.TypeParams, tps, td.TypeParams)
		tpMap := buildTypeParamMap(td.TypeParams, tps)

		params := make([]*ParamInfo, 0, len(m.Params))
		hasSelf := false
		for _, p := range m.Params {
			if p == nil {
				continue
			}
			if p.IsSelf {
				hasSelf = true
				params = append(params, &ParamInfo{
					Name:   "self",
					IsSelf: true,
					Type:   actorSelfType,
				})
				continue
			}
			pt := r.resolveTypeExpr(mod, tpMap, p.Type, typePosCtx{kind: posGeneral}, true)
			r.recordEqSite(mod.FilePath, p.Span, pt)
			params = append(params, &ParamInfo{
				Name:    p.Name,
				Mutable: p.Mutable,
				Type:    pt,
			})
		}

		var ret Type = TypeUnit
		if m.ReturnType != nil {
			ret = r.resolveTypeExpr(mod, tpMap, m.ReturnType, typePosCtx{kind: posGeneral}, true)
			r.recordEqSite(mod.FilePath, m.ReturnType.NodeSpan(), ret)
		}

		effRow := r.resolveEffectClause(mod, tpMap, m.Effects, params)
		isExcl := hasAttr(m.Attrs, "exclusive")
		if isExcl && !effRow.IsEmpty() {
			span := m.Span
			if m.Effects != nil {
				span = m.Effects.Span
			}
			r.errorf(mod.FilePath, span, "SHR-ACTOR-EXCL-EFFECT",
				"`@exclusive` actor method `%s.%s` must declare `effects {}`", td.Name, m.Name)
		}

		td.Methods = append(td.Methods, &FnSig{
			Module:       mod.Path,
			ReceiverType: td.Name,
			HasSelf:      hasSelf,
			Name:         m.Name,
			TypeParams:   tps,
			Params:       params,
			Return:       ret,
			Effects:      effRow,
			Pub:          m.Pub,
			IsExclusive:  isExcl,
			IsIdempotent: hasAttr(m.Attrs, "idempotent"),
			Decl:         m,
		})
	}
}

func (r *resolver) resolveTopOrMemberFnSig(mod *Module, fb *resolvedFnBinding) {
	fn := fb.decl
	sig := fb.sig
	isPlain := fb.owner == nil

	tps := initTypeParams(fn.TypeParams)
	r.resolveTypeParamBounds(mod, fn.TypeParams, tps)
	tpMap := buildTypeParamMap(tps)
	sig.TypeParams = tps

	params := make([]*ParamInfo, 0, len(fn.Params))
	for _, p := range fn.Params {
		if p == nil {
			continue
		}
		pos := typePosCtx{kind: posGeneral}
		if isPlain && !p.IsSelf && !p.Mutable {
			// Mode B: direct non-mut parameter of a named fn may accept an effect type.
			pos = typePosCtx{kind: posFnDirectParam}
		}
		var pt Type = TypeError
		if p.Type != nil {
			pt = r.resolveTypeExpr(mod, tpMap, p.Type, pos, true)
			r.recordEqSite(mod.FilePath, p.Span, pt)
		}
		params = append(params, &ParamInfo{
			Name:    p.Name,
			IsSelf:  p.IsSelf,
			Mutable: p.Mutable,
			Type:    pt,
		})
	}
	sig.Params = params

	var ret Type = TypeUnit
	if fn.ReturnType != nil {
		ret = r.resolveTypeExpr(mod, tpMap, fn.ReturnType, typePosCtx{kind: posGeneral}, true)
		r.recordEqSite(mod.FilePath, fn.ReturnType.NodeSpan(), ret)
	}
	sig.Return = ret

	sig.Effects = r.resolveEffectClause(mod, tpMap, fn.Effects, params)

	if fn.Body == nil {
		if !mod.IsEmbeddedStd() {
			r.errorf(mod.FilePath, fn.Span, "SHR-HOST-BODY-REQUIRED",
				"bodyless declarations are restricted to compiler-embedded std modules")
		} else if fb.owner != nil && !sig.HasSelf {
			entry, ok := stdembed.LookupAssocHostOp(mod.Path, fb.owner.Name, sig.Name)
			if !ok {
				r.errorf(mod.FilePath, fn.Span, "SHR-HOST-ABI-UNKNOWN",
					"bodyless associated function `%s.%s` in embedded std module %q is not registered in closed Host ABI v1",
					fb.owner.Name, sig.Name, mod.Path)
			} else {
				sig.HostOp = entry.ID
			}
		} else {
			r.errorf(mod.FilePath, fn.Span, "SHR-HOST-ABI-UNKNOWN",
				"bodyless declaration `%s` in embedded std module %q is not registered in closed Host ABI v1",
				sig.Name, mod.Path)
		}
	}
}

// -----------------------------------------------------------------------------
// Type & Effect Clause Resolution Helpers
// -----------------------------------------------------------------------------

func (r *resolver) resolveTypeExpr(mod *Module, tpMap map[string]*TypeParamInfo, te cst.TypeExpr, pos typePosCtx, rejectTask bool) Type {
	if te == nil {
		return TypeError
	}

	switch t := te.(type) {
	case *cst.ParenType:
		return r.resolveTypeExpr(mod, tpMap, t.Inner, pos, rejectTask)

	case *cst.FnType:
		fnParams := make([]FnParamType, 0, len(t.Params))
		for _, pte := range t.Params {
			pt := r.resolveTypeExpr(mod, tpMap, pte, typePosCtx{kind: posGeneral}, rejectTask)
			fnParams = append(fnParams, FnParamType{Type: pt})
		}
		var ret Type = TypeUnit
		if t.ReturnType != nil {
			ret = r.resolveTypeExpr(mod, tpMap, t.ReturnType, typePosCtx{kind: posGeneral}, rejectTask)
		}
		effRow := r.resolveEffectClause(mod, tpMap, t.Effects, nil)
		fnType := &FnType{
			Params:  fnParams,
			Return:  ret,
			Effects: effRow,
		}
		return fnType

	case *cst.NamedType:
		return r.resolveNamedTypeExpr(mod, tpMap, t, pos, rejectTask)

	default:
		return TypeError
	}
}

func (r *resolver) resolveNamedTypeExpr(mod *Module, tpMap map[string]*TypeParamInfo, nt *cst.NamedType, pos typePosCtx, rejectTask bool) Type {
	if len(nt.Path) == 0 {
		return TypeError
	}

	var td *TypeDeclInfo
	var modPath string
	var isBuiltin bool

	if len(nt.Path) == 1 {
		name := nt.Path[0]

		// 1. In-scope type parameters.
		if tpMap != nil {
			if tp, ok := tpMap[name]; ok {
				if tp.IsEffectRow {
					r.errorf(mod.FilePath, nt.Span, "SHR-RES-TYPE-001",
						"effect row parameter %q cannot be used as a data type", name)
					return TypeError
				}
				if len(nt.TypeArgs) > 0 {
					r.errorf(mod.FilePath, nt.Span, "SHR-TYPE-ARITY-001",
						"type parameter %q does not accept type arguments", name)
				}
				return &TypeParamType{Name: tp.Name, Bounds: tp.Bounds}
			}
		}

		// 2. Local module types.
		if localTD, ok := mod.Types[name]; ok {
			td = localTD
			modPath = mod.Path
		} else if imp := r.lookupImportBinding(mod, name); imp != nil {
			// 3. Imported symbol.
			srcMod := r.prog.moduleByPath[imp.SourceModule]
			if srcMod != nil {
				if impTD, ok := srcMod.Types[imp.SourceName]; ok {
					td = impTD
					modPath = srcMod.Path
				} else {
					r.errorf(mod.FilePath, nt.Span, "SHR-RES-TYPE-001",
						"%q is not a type", name)
					return TypeError
				}
			}
		} else if builtinTD, ok := LookupBuiltinType(name); ok {
			// 4. Prelude built-in types & interfaces.
			td = builtinTD
			modPath = ""
			isBuiltin = true
		} else {
			r.errorf(mod.FilePath, nt.Span, "SHR-RES-TYPE-001",
				"unknown type %q", name)
			return TypeError
		}
	} else {
		// Qualified module path `a.b.Type`.
		qualModPath := strings.Join(nt.Path[:len(nt.Path)-1], ".")
		symName := nt.Path[len(nt.Path)-1]
		targetMod, ok := r.resolveImportedModule(mod, qualModPath, nt.Span)
		if !ok {
			return TypeError
		}
		targetTD, exists := targetMod.Types[symName]
		if !exists {
			r.errorf(mod.FilePath, nt.Span, "SHR-RES-TYPE-001",
				"unknown type %q in module %q", symName, qualModPath)
			return TypeError
		}
		if targetMod != mod && !targetTD.Pub {
			r.errorf(mod.FilePath, nt.Span, "SHR-RES-VIS-001",
				"cannot reference private type %q from module %q", symName, qualModPath)
		}
		td = targetTD
		modPath = targetMod.Path
	}

	if td == nil {
		return TypeError
	}

	// Enforce Task<T> non-escape in declarations and signatures.
	if rejectTask && isBuiltin && td.Name == "Task" {
		r.errorf(mod.FilePath, nt.Span, "SHR-TASK-ESCAPE",
			"`Task<T>` cannot appear in declarations or function signatures (tasks cannot escape `task scope`)")
	}

	// Enforce strict 2-place allowlist for `effect` names in type position.
	if td.Kind == SymEffect {
		allowed := false
		switch pos.kind {
		case posFnDirectParam, posImplTarget:
			allowed = true
		case posEffectSelfReturn, posSelfEffectOnly:
			if modPath == pos.selfEffMod && td.Name == pos.selfEffName {
				allowed = true
			}
		}
		if !allowed {
			r.errorf(mod.FilePath, nt.Span, "SHR-EFFECT-TYPE-POS",
				"effect %q is not allowed in this type position", td.Name)
		}
	}

	// Primitive Prelude types.
	if isBuiltin {
		if prim := lookupPrimType(td.Name); prim != nil {
			if len(nt.TypeArgs) > 0 {
				r.errorf(mod.FilePath, nt.Span, "SHR-TYPE-ARITY-001",
					"primitive type %q does not accept type arguments", td.Name)
			}
			return prim
		}
	}

	// Check generic arity.
	wantArity := countDataTypeParams(td.TypeParams)
	if len(nt.TypeArgs) != wantArity {
		r.errorf(mod.FilePath, nt.Span, "SHR-TYPE-ARITY-001",
			"type %q expects %d type argument(s), got %d", td.Name, wantArity, len(nt.TypeArgs))
	}

	// Resolve type arguments with appropriate nested position context.
	resolvedArgs := make([]Type, 0, len(nt.TypeArgs))
	for i, argTE := range nt.TypeArgs {
		argPos := typePosCtx{kind: posGeneral}
		if pos.kind == posEffectSelfReturn && isBuiltin && i == 0 && (td.Name == "Result" || td.Name == "Option") {
			argPos = typePosCtx{
				kind:        posSelfEffectOnly,
				selfEffMod:  pos.selfEffMod,
				selfEffName: pos.selfEffName,
			}
		}
		resolvedArgs = append(resolvedArgs, r.resolveTypeExpr(mod, tpMap, argTE, argPos, rejectTask))
	}

	return &NamedType{
		Module: modPath,
		Name:   td.Name,
		Kind:   td.Kind,
		Args:   resolvedArgs,
	}
}

func lookupPrimType(name string) *PrimType {
	switch name {
	case "Unit":
		return TypeUnit
	case "Bool":
		return TypeBool
	case "Int32":
		return TypeInt32
	case "Int64":
		return TypeInt64
	case "Float64":
		return TypeFloat64
	case "String":
		return TypeString
	case "Bytes":
		return TypeBytes
	default:
		return nil
	}
}

func (r *resolver) lookupImportBinding(mod *Module, localName string) *ImportBinding {
	if byLocal := r.importByLocal[mod]; byLocal != nil {
		return byLocal[localName]
	}
	for _, imp := range mod.Imports {
		if imp != nil && imp.LocalName == localName {
			return imp
		}
	}
	return nil
}

func (r *resolver) resolveEffectClause(mod *Module, tpMap map[string]*TypeParamInfo, ec *cst.EffectClause, fnParams []*ParamInfo) *EffectRow {
	if ec == nil || len(ec.Items) == 0 {
		return EmptyEffectRow()
	}

	atoms := make([]EffectAtom, 0, len(ec.Items))
	for _, item := range ec.Items {
		if item == nil {
			continue
		}
		switch item.Kind {
		case cst.EffectSuspends:
			atoms = append(atoms, SuspendsAtom())

		case cst.EffectStateful:
			atoms = append(atoms, StatefulAtom())

		case cst.EffectUses:
			atoms = append(atoms, UsesAtom(item.UsesParam))
			var matched *ParamInfo
			for _, p := range fnParams {
				if p != nil && !p.IsSelf && p.Name == item.UsesParam {
					matched = p
					break
				}
			}
			if matched == nil {
				r.errorf(mod.FilePath, item.Span, "SHR-EFFECT-USES-PARAM",
					"`uses(%s)` does not refer to a parameter of the enclosing function", item.UsesParam)
			} else if !IsErrorType(matched.Type) {
				nt, ok := Prune(matched.Type).(*NamedType)
				if !ok || nt.Kind != SymEffect {
					r.errorf(mod.FilePath, item.Span, "SHR-EFFECT-USES-PARAM",
						"`uses(%s)` requires parameter %q to have an `effect` type (got `%s`)",
						item.UsesParam, item.UsesParam, matched.Type.String())
				}
			}

		case cst.EffectNamed:
			if len(item.Path) == 0 {
				continue
			}
			if len(item.Path) == 1 {
				name := item.Path[0]
				if tpMap != nil {
					if tp, ok := tpMap[name]; ok {
						if tp.IsEffectRow {
							atoms = append(atoms, RowVarAtom(tp.Name))
						} else {
							r.errorf(mod.FilePath, item.Span, "SHR-EFFECT-NOT-EFFECT",
								"type parameter %q is not an effect or effect row variable", name)
						}
						continue
					}
				}
				if td, ok := mod.Types[name]; ok {
					if td.Kind == SymEffect {
						atoms = append(atoms, NamedEffectAtom(mod.Path, td.Name))
					} else {
						r.errorf(mod.FilePath, item.Span, "SHR-EFFECT-NOT-EFFECT",
							"%q is a `%s`, not an `effect`", name, td.Kind)
					}
					continue
				}
				if imp := r.lookupImportBinding(mod, name); imp != nil {
					srcMod := r.prog.moduleByPath[imp.SourceModule]
					if srcMod != nil {
						if td, ok := srcMod.Types[imp.SourceName]; ok {
							if td.Kind == SymEffect {
								atoms = append(atoms, NamedEffectAtom(srcMod.Path, td.Name))
							} else {
								r.errorf(mod.FilePath, item.Span, "SHR-EFFECT-NOT-EFFECT",
									"%q is a `%s`, not an `effect`", name, td.Kind)
							}
							continue
						}
						r.errorf(mod.FilePath, item.Span, "SHR-EFFECT-NOT-EFFECT",
							"%q is not an `effect`", name)
						continue
					}
				}
				if _, ok := mod.Fns[name]; ok {
					r.errorf(mod.FilePath, item.Span, "SHR-EFFECT-NOT-EFFECT", "%q is a `fn`, not an `effect`", name)
					continue
				}
				if _, ok := mod.Consts[name]; ok {
					r.errorf(mod.FilePath, item.Span, "SHR-EFFECT-NOT-EFFECT", "%q is a `const`, not an `effect`", name)
					continue
				}
				if td, ok := LookupBuiltinType(name); ok {
					r.errorf(mod.FilePath, item.Span, "SHR-EFFECT-NOT-EFFECT",
						"%q is a `%s`, not an `effect`", name, td.Kind)
					continue
				}
				r.errorf(mod.FilePath, item.Span, "SHR-RES-EFFECT-001", "unknown effect %q", name)
			} else {
				qualModPath := strings.Join(item.Path[:len(item.Path)-1], ".")
				symName := item.Path[len(item.Path)-1]
				targetMod, ok := r.resolveImportedModule(mod, qualModPath, item.Span)
				if !ok {
					continue
				}
				td, exists := targetMod.Types[symName]
				if !exists {
					r.errorf(mod.FilePath, item.Span, "SHR-RES-EFFECT-001",
						"unknown effect %q in module %q", symName, qualModPath)
					continue
				}
				if targetMod != mod && !td.Pub {
					r.errorf(mod.FilePath, item.Span, "SHR-RES-VIS-001",
						"cannot reference private effect %q from module %q", symName, qualModPath)
				}
				if td.Kind != SymEffect {
					r.errorf(mod.FilePath, item.Span, "SHR-EFFECT-NOT-EFFECT",
						"%q is a `%s`, not an `effect`", symName, td.Kind)
					continue
				}
				atoms = append(atoms, NamedEffectAtom(targetMod.Path, td.Name))
			}
		}
	}

	return NewEffectRow(atoms...)
}

// -----------------------------------------------------------------------------
// Pass 5: Resolve & Verify impl Blocks
// -----------------------------------------------------------------------------

func (r *resolver) pass5ResolveImpls() {
	for _, mod := range r.prog.allModules() {
		if mod == nil || mod.File == nil {
			continue
		}
		for _, decl := range mod.File.Decls {
			impDecl, ok := decl.(*cst.ImplDecl)
			if !ok || impDecl == nil {
				continue
			}
			r.resolveImplDecl(mod, impDecl)
		}
	}

	// Verify closed Host ABI v1 reverse completeness: every registered HostOpID
	// (1..18) must be bound to an exact declaration in prog.StdModules.
	boundOps := make(map[stdembed.HostOpID]bool, len(stdembed.AllHostABIOps()))
	for _, mod := range r.prog.StdModules {
		if mod == nil {
			continue
		}
		for _, fnName := range mod.FnOrder {
			if sig := mod.Fns[fnName]; sig != nil && sig.HostOp != stdembed.HostOpNone {
				boundOps[sig.HostOp] = true
			}
		}
		for _, typeName := range mod.TypeOrder {
			td := mod.Types[typeName]
			if td == nil {
				continue
			}
			for _, op := range td.Ops {
				if op != nil && op.HostOp != stdembed.HostOpNone {
					boundOps[op.HostOp] = true
				}
			}
			for _, meth := range td.Methods {
				if meth != nil && meth.HostOp != stdembed.HostOpNone {
					boundOps[meth.HostOp] = true
				}
			}
		}
		for _, rec := range mod.Impls {
			if rec == nil {
				continue
			}
			for _, meth := range rec.Methods {
				if meth != nil && meth.HostOp != stdembed.HostOpNone {
					boundOps[meth.HostOp] = true
				}
			}
		}
	}
	for _, entry := range stdembed.AllHostABIOps() {
		if !boundOps[entry.ID] {
			fileURI := "<std:" + entry.Module + ">"
			if ef, ok := stdembed.FileByModule(entry.Module); ok && ef.VirtualURI != "" {
				fileURI = ef.VirtualURI
			}
			r.errorf(fileURI, cst.Span{Start: cst.Pos{Line: 1, Column: 1}, End: cst.Pos{Line: 1, Column: 1}},
				"SHR-HOST-ABI-UNKNOWN",
				"closed Host ABI v1 operation %s (%s.%s.%s) is not bound by any embedded std declaration",
				entry.ID.String(), entry.Module, entry.Owner, entry.OpName)
		}
	}
}

func (r *resolver) resolveImplDecl(mod *Module, d *cst.ImplDecl) {
	// 1. Resolve Target (`interface` or `effect`).
	targetType := r.resolveTypeExpr(mod, nil, d.Target, typePosCtx{kind: posImplTarget}, true)
	if IsErrorType(targetType) {
		return
	}
	targetNT, ok := targetType.(*NamedType)
	if !ok || (targetNT.Kind != SymInterface && targetNT.Kind != SymEffect) {
		r.errorf(mod.FilePath, d.Target.NodeSpan(), "SHR-IMPL-TARGET",
			"`impl` target `%s` must be an `interface` or `effect`", targetType.String())
		return
	}
	r.recordEqSite(mod.FilePath, d.Target.NodeSpan(), targetNT)

	// 2. Ban user `impl Eq` / `impl Ord`.
	if targetNT.Module == "" && (targetNT.Name == "Eq" || targetNT.Name == "Ord") {
		r.errorf(mod.FilePath, d.Target.NodeSpan(), "SHR-IMPL-BUILTIN-EQ",
			"`%s` is compiler-derived only; user `impl` is forbidden", targetNT.Name)
		return
	}

	// 3. Resolve ForType (`struct`, `enum`, `type`, `actor`, or Prelude builtin).
	forType := r.resolveTypeExpr(mod, nil, d.ForType, typePosCtx{kind: posGeneral}, true)
	if IsErrorType(forType) {
		return
	}
	var forNT *NamedType
	switch ft := forType.(type) {
	case *NamedType:
		if ft.Kind == SymStruct || ft.Kind == SymEnum || ft.Kind == SymTypeWrapper || ft.Kind == SymActor || ft.Kind == SymBuiltin {
			forNT = ft
		}
	case *PrimType:
		forNT = &NamedType{Module: "", Name: ft.Kind.String(), Kind: SymBuiltin}
	}
	if forNT == nil {
		r.errorf(mod.FilePath, d.ForType.NodeSpan(), "SHR-IMPL-TYPE",
			"cannot implement `%s` for `%s`", targetNT.String(), forType.String())
		return
	}
	r.recordEqSite(mod.FilePath, d.ForType.NodeSpan(), forType)

	targetDecl := r.prog.LookupType(targetNT.Module, targetNT.Name)
	forDecl := r.prog.LookupType(forNT.Module, forNT.Name)

	// 4. Resolve background effects.
	bgEffects := r.resolveEffectClause(mod, nil, d.Effects, nil)
	if targetNT.Kind == SymInterface && !bgEffects.IsEmpty() {
		span := d.Span
		if d.Effects != nil {
			span = d.Effects.Span
		}
		r.errorf(mod.FilePath, span, "SHR-IFACE-IMPURE",
			"`impl` for pure `interface` %q cannot declare background `effects`", targetNT.Name)
	}

	// 5. Package orphan rule.
	targetPkg := declPackage(targetDecl)
	forPkg := declPackage(forDecl)
	if targetPkg != mod.Package && forPkg != mod.Package {
		r.errorf(mod.FilePath, d.Span, "SHR-IMPL-ORPHAN",
			"orphan `impl %s for %s`: neither %q (package %q) nor %q (package %q) is defined in package %q",
			targetNT.String(), forNT.String(), targetNT.Name, targetPkg, forNT.Name, forPkg, mod.Package)
	}

	// 6. Global uniqueness (overlap-aware for specialized vs generic impls).
	isDupImpl := false
	for _, existing := range r.seenImplRecords {
		if existing == nil || existing.Target == nil || existing.ForType == nil {
			continue
		}
		if existing.Target.Module != targetNT.Module || existing.Target.Name != targetNT.Name {
			continue
		}
		if existing.ForType.Module != forNT.Module || existing.ForType.Name != forNT.Name {
			continue
		}
		if implTypesOverlap(existing.Target, targetNT) && implTypesOverlap(existing.ForType, forNT) {
			isDupImpl = true
			break
		}
	}
	if isDupImpl {
		r.errorf(mod.FilePath, d.Span, "SHR-IMPL-DUPLICATE",
			"duplicate `impl %s for %s`", targetNT.String(), forNT.String())
	} else {
		r.seenImplRecords = append(r.seenImplRecords, &ImplRecord{
			Target:  targetNT,
			ForType: forNT,
		})
	}

	// 7. @sealed effect protection in production code.
	if targetDecl != nil && targetDecl.Kind == SymEffect && targetDecl.Sealed {
		if !mod.IsTestFile && mod.Path != targetDecl.Module {
			r.errorf(mod.FilePath, d.Span, "SHR-EFFECT-SEALED",
				"cannot implement `@sealed` effect %q outside its defining module %q in production code",
				targetDecl.Name, targetDecl.Module)
		}
	}

	// 8. Method completeness, @exclusive ownership, signature & effect conformance.
	var expectedOps []*FnSig
	if targetDecl != nil {
		if targetDecl.Kind == SymEffect {
			expectedOps = targetDecl.Ops
		} else {
			expectedOps = targetDecl.Methods
		}
	}
	expectedByName := make(map[string]*FnSig, len(expectedOps))
	for _, op := range expectedOps {
		if op != nil {
			expectedByName[op.Name] = op
		}
	}

	implemented := make(map[string]bool, len(d.Methods))
	resolvedMethods := make([]*FnSig, 0, len(d.Methods))

	for _, m := range d.Methods {
		if m == nil {
			continue
		}
		isExcl := hasAttr(m.Attrs, "exclusive")
		if isExcl {
			if targetNT.Kind == SymInterface {
				r.errorf(mod.FilePath, m.Span, "SHR-IFACE-IMPURE",
					"`@exclusive` is forbidden in `interface` implementations; interfaces are strictly pure `effects {}`")
			}
			if forDecl == nil || forDecl.Kind != SymActor || mod.Path != forDecl.Module {
				r.errorf(mod.FilePath, m.Span, "SHR-ACTOR-EXCL-OWNER",
					"`@exclusive` method %q in `impl` is only allowed for an `actor` defined in the same module", m.Name)
			}
		}

		opSig, knownOp := expectedByName[m.Name]
		if !knownOp {
			r.errorf(mod.FilePath, m.Span, "SHR-IMPL-EXTRA-METHOD",
				"method %q is not declared in `%s`", m.Name, targetNT.Name)
		} else {
			implemented[m.Name] = true
		}

		tps := initTypeParams(m.TypeParams)
		r.resolveTypeParamBounds(mod, m.TypeParams, tps)
		tpMap := buildTypeParamMap(tps)

		params := make([]*ParamInfo, 0, len(m.Params))
		hasSelf := false
		selfMut := false
		for _, p := range m.Params {
			if p == nil {
				continue
			}
			if p.IsSelf {
				hasSelf = true
				selfMut = p.Mutable
				params = append(params, &ParamInfo{
					Name:    "self",
					IsSelf:  true,
					Mutable: p.Mutable,
					Type:    forType,
				})
				continue
			}
			pt := r.resolveTypeExpr(mod, tpMap, p.Type, typePosCtx{kind: posGeneral}, true)
			r.recordEqSite(mod.FilePath, p.Span, pt)
			params = append(params, &ParamInfo{
				Name:    p.Name,
				Mutable: p.Mutable,
				Type:    pt,
			})
		}

		retPos := typePosCtx{kind: posGeneral}
		if knownOp && targetDecl != nil && targetDecl.Kind == SymEffect &&
			isSelfReturningEffectType(opSig.Return, targetDecl.Module, targetDecl.Name) {
			retPos = typePosCtx{
				kind:        posEffectSelfReturn,
				selfEffMod:  targetDecl.Module,
				selfEffName: targetDecl.Name,
			}
		}

		var ret Type = TypeUnit
		if m.ReturnType != nil {
			ret = r.resolveTypeExpr(mod, tpMap, m.ReturnType, retPos, true)
			r.recordEqSite(mod.FilePath, m.ReturnType.NodeSpan(), ret)
		}

		effRow := r.resolveEffectClause(mod, tpMap, m.Effects, nil)

		var hostOp stdembed.HostOpID
		if m.Body == nil {
			if !mod.IsEmbeddedStd() {
				r.errorf(mod.FilePath, m.Span, "SHR-HOST-BODY-REQUIRED",
					"bodyless declarations are restricted to compiler-embedded std modules")
			} else {
				entry, ok := stdembed.LookupImplHostOp(mod.Path, targetNT.Name, forNT.Name, m.Name)
				if !ok {
					r.errorf(mod.FilePath, m.Span, "SHR-HOST-ABI-UNKNOWN",
						"bodyless impl method `%s.%s` for `%s` in embedded std module %q is not registered in closed Host ABI v1",
						targetNT.Name, m.Name, forNT.Name, mod.Path)
				} else {
					hostOp = entry.ID
				}
			}
		}

		mSig := &FnSig{
			Module:       mod.Path,
			ReceiverType: forNT.Name,
			HasSelf:      hasSelf,
			SelfMutable:  selfMut,
			Name:         m.Name,
			TypeParams:   tps,
			Params:       params,
			Return:       ret,
			Effects:      effRow,
			IsExclusive:  isExcl,
			IsIdempotent: hasAttr(m.Attrs, "idempotent"),
			HostOp:       hostOp,
			Decl:         m,
		}
		resolvedMethods = append(resolvedMethods, mSig)

		if !knownOp {
			continue
		}

		// Verify signature conformance against opSig (with target type params substituted).
		rowVarMap := r.checkImplMethodSig(mod, targetDecl, targetNT, opSig, mSig, m.Span)

		// Verify effect conformance.
		if targetNT.Kind == SymInterface {
			if !mSig.Effects.IsEmpty() {
				span := m.Span
				if m.Effects != nil {
					span = m.Effects.Span
				}
				r.errorf(mod.FilePath, span, "SHR-IFACE-IMPURE",
					"`impl` method %q for pure `interface` %q must declare `effects {}`", m.Name, targetNT.Name)
			}
		} else {
			if isExcl {
				if !mSig.Effects.IsEmpty() {
					span := m.Span
					if m.Effects != nil {
						span = m.Effects.Span
					}
					r.errorf(mod.FilePath, span, "SHR-ACTOR-EXCL-EFFECT",
						"`@exclusive` method %q in `impl` must declare `effects {}`", m.Name)
				}
				if !bgEffects.ContainsStateful() {
					r.errorf(mod.FilePath, m.Span, "SHR-IMPL-EFFECT",
						"`@exclusive` method %q requires `stateful` in `impl %s for %s effects { ... }`",
						m.Name, targetNT.Name, forNT.Name)
				}
			} else {
				opHasSuspends := opSig.Effects != nil && opSig.Effects.ContainsSuspends()
				mHasSuspends := mSig.Effects != nil && mSig.Effects.ContainsSuspends()
				if !opHasSuspends && mHasSuspends {
					span := m.Span
					if m.Effects != nil {
						span = m.Effects.Span
					}
					r.errorf(mod.FilePath, span, "SHR-IMPL-EFFECT",
						"`impl` method %q cannot add `suspends` to non-suspending effect operation `%s.%s`",
						m.Name, targetNT.Name, m.Name)
				} else {
					var opAllowedAtoms []EffectAtom
					if opSig.Effects != nil {
						for _, atom := range opSig.Effects.Atoms {
							switch atom.Kind {
							case AtomSuspends:
								opAllowedAtoms = append(opAllowedAtoms, SuspendsAtom())
							case AtomRowVar:
								mapped := atom.Name
								if targetName, ok := rowVarMap[atom.Name]; ok {
									mapped = targetName
								}
								opAllowedAtoms = append(opAllowedAtoms, RowVarAtom(mapped))
							}
						}
					}
					allowed := bgEffects.Union(NewEffectRow(opAllowedAtoms...))
					if !mSig.Effects.IsSubsetOf(allowed) {
						span := m.Span
						if m.Effects != nil {
							span = m.Effects.Span
						}
						r.errorf(mod.FilePath, span, "SHR-IMPL-EFFECT",
							"`impl` method %q effects %s exceed allowed effects %s",
							m.Name, mSig.Effects.String(), allowed.String())
					}
				}
			}
		}
	}

	// Check missing required methods in deterministic declaration order.
	for _, op := range expectedOps {
		if op == nil {
			continue
		}
		if !implemented[op.Name] {
			r.errorf(mod.FilePath, d.Span, "SHR-IMPL-MISSING-METHOD",
				"`impl %s for %s` is missing required method %q", targetNT.Name, forNT.Name, op.Name)
		}
	}

	rec := &ImplRecord{
		Package:           mod.Package,
		Module:            mod.Path,
		IsTestFile:        mod.IsTestFile,
		Target:            targetNT,
		ForType:           forNT,
		BackgroundEffects: bgEffects,
		Methods:           resolvedMethods,
		Decl:              d,
		Span:              d.Span,
	}
	mod.Impls = append(mod.Impls, rec)
	r.prog.Impls = append(r.prog.Impls, rec)
}

func nonSelfParams(params []*ParamInfo) []*ParamInfo {
	out := make([]*ParamInfo, 0, len(params))
	for _, p := range params {
		if p != nil && !p.IsSelf {
			out = append(out, p)
		}
	}
	return out
}

func isSelfReturningEffectType(t Type, effMod, effName string) bool {
	if t == nil {
		return false
	}
	t = Prune(t)
	if nt, ok := t.(*NamedType); ok && nt.Kind == SymEffect && nt.Module == effMod && nt.Name == effName {
		return true
	}
	if okT, _, isRes := IsResultType(t); isRes {
		if nt, ok := Prune(okT).(*NamedType); ok && nt.Kind == SymEffect && nt.Module == effMod && nt.Name == effName {
			return true
		}
	}
	if inner, isOpt := IsOptionType(t); isOpt {
		if nt, ok := Prune(inner).(*NamedType); ok && nt.Kind == SymEffect && nt.Module == effMod && nt.Name == effName {
			return true
		}
	}
	return false
}

func (r *resolver) checkImplMethodSig(
	mod *Module,
	targetDecl *TypeDeclInfo,
	targetNT *NamedType,
	opSig *FnSig,
	mSig *FnSig,
	span cst.Span,
) map[string]string {
	rowVarMap := make(map[string]string)
	typeParamRename := make(map[string]string)

	// Compare method-level type parameters (including `<effects E>`).
	if len(opSig.TypeParams) != len(mSig.TypeParams) {
		r.errorf(mod.FilePath, span, "SHR-IMPL-SIG",
			"method %q has %d type parameter(s), expected %d from `%s`",
			mSig.Name, len(mSig.TypeParams), len(opSig.TypeParams), targetNT.Name)
	} else {
		for i := range opSig.TypeParams {
			opTP := opSig.TypeParams[i]
			mTP := mSig.TypeParams[i]
			if opTP.IsEffectRow != mTP.IsEffectRow {
				r.errorf(mod.FilePath, span, "SHR-IMPL-SIG",
					"type parameter %d of %q mismatches effect-row kind in `%s`",
					i+1, mSig.Name, targetNT.Name)
				continue
			}
			if opTP.IsEffectRow {
				rowVarMap[opTP.Name] = mTP.Name
			} else {
				typeParamRename[opTP.Name] = mTP.Name
			}
		}
	}

	subOpType := func(t Type) Type {
		if targetDecl != nil && len(targetDecl.TypeParams) > 0 && len(targetNT.Args) > 0 {
			t = substituteTypeParams(t, targetDecl.TypeParams, targetNT.Args)
		}
		if len(typeParamRename) > 0 || len(rowVarMap) > 0 {
			t = renameTypeAndRowVars(t, typeParamRename, rowVarMap)
		}
		return t
	}

	if mSig.SelfMutable != opSig.SelfMutable {
		r.errorf(mod.FilePath, span, "SHR-IMPL-SIG",
			"method %q `self` mutability does not match `%s`",
			mSig.Name, targetNT.Name)
	}

	opParams := nonSelfParams(opSig.Params)
	mParams := nonSelfParams(mSig.Params)
	if len(opParams) != len(mParams) {
		r.errorf(mod.FilePath, span, "SHR-IMPL-SIG",
			"method %q has %d parameter(s), expected %d from `%s`",
			mSig.Name, len(mParams), len(opParams), targetNT.Name)
	} else {
		for i := range opParams {
			wantT := subOpType(opParams[i].Type)
			gotT := mParams[i].Type
			if opParams[i].Mutable != mParams[i].Mutable {
				r.errorf(mod.FilePath, span, "SHR-IMPL-SIG",
					"parameter %d (%q) mutability of %q does not match `%s`",
					i+1, mParams[i].Name, mSig.Name, targetNT.Name)
			}
			if !IsErrorType(wantT) && !IsErrorType(gotT) && !wantT.Equal(gotT) {
				r.errorf(mod.FilePath, span, "SHR-IMPL-SIG",
					"parameter %d (%q) of %q has type `%s`, expected `%s`",
					i+1, mParams[i].Name, mSig.Name, gotT.String(), wantT.String())
			}
		}
	}

	wantRet := subOpType(opSig.Return)
	gotRet := mSig.Return
	if !IsErrorType(wantRet) && !IsErrorType(gotRet) {
		if targetDecl != nil && targetDecl.Kind == SymEffect &&
			isSelfReturningEffectType(wantRet, targetDecl.Module, targetDecl.Name) {
			if !matchesSelfReturningImplReturn(wantRet, gotRet, targetDecl.Module, targetDecl.Name) {
				r.errorf(mod.FilePath, span, "SHR-IMPL-SIG",
					"return type of %q is `%s`, expected compatible self-returning type for `%s`",
					mSig.Name, gotRet.String(), wantRet.String())
			}
		} else if !wantRet.Equal(gotRet) {
			r.errorf(mod.FilePath, span, "SHR-IMPL-SIG",
				"return type of %q is `%s`, expected `%s`",
				mSig.Name, gotRet.String(), wantRet.String())
		}
	}

	return rowVarMap
}

func matchesSelfReturningImplReturn(wantRet, gotRet Type, effMod, effName string) bool {
	wantRet = Prune(wantRet)
	gotRet = Prune(gotRet)
	if _, wantErr, isRes := IsResultType(wantRet); isRes {
		gotOk, gotErr, gotIsRes := IsResultType(gotRet)
		if !gotIsRes {
			return false
		}
		if !wantErr.Equal(gotErr) {
			return false
		}
		return isValidSelfReturnPayload(gotOk, effMod, effName)
	}
	if _, isOpt := IsOptionType(wantRet); isOpt {
		gotInner, gotIsOpt := IsOptionType(gotRet)
		if !gotIsOpt {
			return false
		}
		return isValidSelfReturnPayload(gotInner, effMod, effName)
	}
	return isValidSelfReturnPayload(gotRet, effMod, effName)
}

func isValidSelfReturnPayload(t Type, effMod, effName string) bool {
	t = Prune(t)
	if t == nil || IsErrorType(t) {
		return true
	}
	if nt, ok := t.(*NamedType); ok {
		if nt.Kind == SymEffect {
			return nt.Module == effMod && nt.Name == effName
		}
		return nt.Kind == SymStruct || nt.Kind == SymEnum || nt.Kind == SymTypeWrapper || nt.Kind == SymActor || nt.Kind == SymBuiltin
	}
	_, isPrim := t.(*PrimType)
	return isPrim
}

func renameTypeAndRowVars(t Type, tpRename, rowRename map[string]string) Type {
	if t == nil {
		return nil
	}
	t = Prune(t)
	switch v := t.(type) {
	case *TypeParamType:
		if next, ok := tpRename[v.Name]; ok && next != v.Name {
			return &TypeParamType{Name: next, Bounds: v.Bounds}
		}
		return v
	case *NamedType:
		if len(v.Args) == 0 {
			return v
		}
		args := make([]Type, len(v.Args))
		changed := false
		for i, a := range v.Args {
			na := renameTypeAndRowVars(a, tpRename, rowRename)
			args[i] = na
			if na != a {
				changed = true
			}
		}
		if !changed {
			return v
		}
		return &NamedType{Module: v.Module, Name: v.Name, Kind: v.Kind, Args: args}
	case *FnType:
		params := make([]FnParamType, len(v.Params))
		changed := false
		for i, p := range v.Params {
			np := renameTypeAndRowVars(p.Type, tpRename, rowRename)
			params[i] = FnParamType{Name: p.Name, Type: np, Mutable: p.Mutable}
			if np != p.Type {
				changed = true
			}
		}
		ret := renameTypeAndRowVars(v.Return, tpRename, rowRename)
		if ret != v.Return {
			changed = true
		}
		eff := v.Effects
		if v.Effects != nil && len(rowRename) > 0 {
			atoms := make([]EffectAtom, len(v.Effects.Atoms))
			effChanged := false
			for i, a := range v.Effects.Atoms {
				if a.Kind == AtomRowVar {
					if next, ok := rowRename[a.Name]; ok && next != a.Name {
						atoms[i] = RowVarAtom(next)
						effChanged = true
						continue
					}
				}
				atoms[i] = a
			}
			if effChanged {
				eff = NewEffectRow(atoms...)
				changed = true
			}
		}
		if !changed {
			return v
		}
		return &FnType{Params: params, Return: ret, Effects: eff}
	default:
		return t
	}
}

// -----------------------------------------------------------------------------
// Pass 4b / 5b: Value Type Cycle & Constant Cycle Detection
// -----------------------------------------------------------------------------

type directTypeDep struct {
	decl *TypeDeclInfo
	span cst.Span
}

func (r *resolver) checkValueTypeCycles() map[*TypeDeclInfo]bool {
	state := make(map[*TypeDeclInfo]int) // 0=unvisited, 1=visiting, 2=done
	reported := make(map[*TypeDeclInfo]bool)

	var dfs func(td *TypeDeclInfo)
	dfs = func(td *TypeDeclInfo) {
		if td == nil || (td.Kind != SymStruct && td.Kind != SymTypeWrapper) {
			return
		}
		state[td] = 1
		deps := r.directValueTypeDeps(td)
		for _, dep := range deps {
			if dep.decl == nil {
				continue
			}
			switch state[dep.decl] {
			case 1:
				if !reported[td] {
					reported[td] = true
					file := ""
					if m := r.prog.moduleByPath[td.Module]; m != nil {
						file = m.FilePath
					}
					span := dep.span
					if span.Start.Line == 0 {
						span = td.Span
					}
					r.errorf(file, span, "SHR-TYPE-CYCLE",
						"cyclic value type definition: `%s` directly contains `%s`", td.Name, dep.decl.Name)
				}
			case 0:
				dfs(dep.decl)
			}
		}
		state[td] = 2
	}

	for _, mod := range r.prog.allModules() {
		if mod == nil {
			continue
		}
		for _, name := range mod.TypeOrder {
			td := mod.Types[name]
			if td != nil && (td.Kind == SymStruct || td.Kind == SymTypeWrapper) && state[td] == 0 {
				dfs(td)
			}
		}
	}
	return reported
}

func (r *resolver) directValueTypeDeps(td *TypeDeclInfo) []directTypeDep {
	var deps []directTypeDep
	switch td.Kind {
	case SymStruct:
		for _, f := range td.Fields {
			if f == nil {
				continue
			}
			r.collectDirectValueDepsFromType(f.Type, f.Span, &deps, make(map[*TypeDeclInfo]bool))
		}
	case SymTypeWrapper:
		r.collectDirectValueDepsFromType(td.InnerType, td.Span, &deps, make(map[*TypeDeclInfo]bool))
	}
	return deps
}

func (r *resolver) collectDirectValueDepsFromType(t Type, span cst.Span, out *[]directTypeDep, seenGeneric map[*TypeDeclInfo]bool) {
	if t == nil {
		return
	}
	nt, ok := Prune(t).(*NamedType)
	if !ok {
		return
	}
	target := r.prog.LookupType(nt.Module, nt.Name)
	if target == nil || (target.Kind != SymStruct && target.Kind != SymTypeWrapper) {
		return
	}
	*out = append(*out, directTypeDep{decl: target, span: span})

	// If target is generic (e.g. `struct Box<T> { val: T }`), check whether any of its
	// type parameters are directly contained as value fields so `struct A { b: Box<A> }`
	// is detected as a direct value cycle.
	if len(nt.Args) == 0 || len(target.TypeParams) == 0 || seenGeneric[target] {
		return
	}
	seenGeneric[target] = true
	dataIdx := 0
	for _, tp := range target.TypeParams {
		if tp == nil || tp.IsEffectRow {
			continue
		}
		if dataIdx < len(nt.Args) && r.declDirectlyContainsTypeParam(target, tp.Name, make(map[*TypeDeclInfo]bool)) {
			r.collectDirectValueDepsFromType(nt.Args[dataIdx], span, out, seenGeneric)
		}
		dataIdx++
	}
}

func (r *resolver) declDirectlyContainsTypeParam(td *TypeDeclInfo, paramName string, visited map[*TypeDeclInfo]bool) bool {
	if td == nil || visited[td] {
		return false
	}
	visited[td] = true
	switch td.Kind {
	case SymStruct:
		for _, f := range td.Fields {
			if f != nil && r.typeDirectlyContainsTypeParam(f.Type, paramName, visited) {
				return true
			}
		}
	case SymTypeWrapper:
		return r.typeDirectlyContainsTypeParam(td.InnerType, paramName, visited)
	}
	return false
}

func (r *resolver) typeDirectlyContainsTypeParam(t Type, paramName string, visited map[*TypeDeclInfo]bool) bool {
	if t == nil {
		return false
	}
	switch v := Prune(t).(type) {
	case *TypeParamType:
		return v.Name == paramName
	case *NamedType:
		target := r.prog.LookupType(v.Module, v.Name)
		if target == nil || (target.Kind != SymStruct && target.Kind != SymTypeWrapper) {
			return false
		}
		dataIdx := 0
		for _, tp := range target.TypeParams {
			if tp == nil || tp.IsEffectRow {
				continue
			}
			if dataIdx < len(v.Args) &&
				r.declDirectlyContainsTypeParam(target, tp.Name, visited) &&
				r.typeDirectlyContainsTypeParam(v.Args[dataIdx], paramName, visited) {
				return true
			}
			dataIdx++
		}
		return false
	default:
		return false
	}
}

type constNode struct {
	mod  *Module
	name string
}

type constRef struct {
	target constNode
	span   cst.Span
}

type constCycleChecker struct {
	prog       *Program
	constDecls map[*Module]map[string]*cst.ConstDecl
	typeDecls  map[*Module]map[string]*cst.TypeDecl
}

func newConstCycleChecker(prog *Program) *constCycleChecker {
	allMods := prog.allModules()
	c := &constCycleChecker{
		prog:       prog,
		constDecls: make(map[*Module]map[string]*cst.ConstDecl, len(allMods)),
		typeDecls:  make(map[*Module]map[string]*cst.TypeDecl, len(allMods)),
	}
	for _, mod := range allMods {
		if mod == nil {
			continue
		}
		consts := make(map[string]*cst.ConstDecl)
		types := make(map[string]*cst.TypeDecl)
		if mod.File != nil {
			for _, decl := range mod.File.Decls {
				switch d := decl.(type) {
				case *cst.ConstDecl:
					if d != nil {
						if _, exists := consts[d.Name]; !exists {
							consts[d.Name] = d
						}
					}
				case *cst.TypeDecl:
					if d != nil {
						if td := mod.Types[d.Name]; td != nil && td.Span == d.Span {
							types[d.Name] = d
						}
					}
				}
			}
		}
		c.constDecls[mod] = consts
		c.typeDecls[mod] = types
	}
	return c
}

func (c *constCycleChecker) errorf(file string, span cst.Span, code, format string, args ...any) {
	c.prog.Diagnostics = append(c.prog.Diagnostics, cst.Diagnostic{
		Code:     code,
		Severity: cst.SeverityError,
		File:     file,
		Span:     span,
		Message:  fmt.Sprintf(format, args...),
	})
}

func (c *constCycleChecker) lookupTypeDecl(mod *Module, name string) *cst.TypeDecl {
	if byName := c.typeDecls[mod]; byName != nil {
		return byName[name]
	}
	return nil
}

// checkConstCycles detects cyclic constant definitions post-typecheck using
// resolved ResolvedRefs, ResolvedInterps, CallTargets, type wrapper `where`
// refinements, function contracts, and loop `invariant`/`decreases` clauses.
func checkConstCycles(prog *Program) {
	if prog == nil {
		return
	}
	c := newConstCycleChecker(prog)
	state := make(map[constNode]int) // 0=unvisited, 1=visiting, 2=done
	reported := make(map[constNode]bool)

	var dfs func(node constNode)
	dfs = func(node constNode) {
		if node.mod == nil {
			return
		}
		byName := c.constDecls[node.mod]
		if byName == nil {
			return
		}
		cd := byName[node.name]
		if cd == nil {
			return
		}
		state[node] = 1
		var refs []constRef
		visitedFns := make(map[*cst.FnDecl]bool)
		visitedTypes := make(map[*cst.TypeDecl]bool)
		c.collectConstRefs(node.mod, cd.Value, visitedFns, visitedTypes, nil, &refs)
		for _, ref := range refs {
			switch state[ref.target] {
			case 1:
				if !reported[node] {
					reported[node] = true
					span := ref.span
					if span.Start.Line == 0 {
						span = cd.Span
					}
					c.errorf(node.mod.FilePath, span, "SHR-CONST-CYCLE",
						"cyclic constant definition: `%s` depends on `%s`", node.name, ref.target.name)
				}
			case 0:
				dfs(ref.target)
			}
		}
		state[node] = 2
	}

	for _, mod := range prog.allModules() {
		if mod == nil {
			continue
		}
		for _, name := range mod.ConstOrder {
			node := constNode{mod: mod, name: name}
			if state[node] == 0 {
				dfs(node)
			}
		}
	}
}

func (c *constCycleChecker) collectConstRefsFromTypeWhere(
	rootMod *Module,
	td *cst.TypeDecl,
	callSpan cst.Span,
	visitedFns map[*cst.FnDecl]bool,
	visitedTypes map[*cst.TypeDecl]bool,
	out *[]constRef,
) {
	if td == nil || td.Where == nil || visitedTypes[td] {
		return
	}
	visitedTypes[td] = true
	overrideSpan := &callSpan
	c.collectConstRefs(rootMod, td.Where, visitedFns, visitedTypes, overrideSpan, out)
}

func (c *constCycleChecker) collectConstRefsFromFn(
	rootMod *Module,
	sig *FnSig,
	callSpan cst.Span,
	visitedFns map[*cst.FnDecl]bool,
	visitedTypes map[*cst.TypeDecl]bool,
	out *[]constRef,
) {
	if sig == nil || sig.IsBuiltin || sig.Decl == nil || visitedFns[sig.Decl] {
		return
	}
	visitedFns[sig.Decl] = true
	overrideSpan := &callSpan
	for _, cl := range sig.Decl.Contracts {
		if cl == nil || cl.Expr == nil {
			continue
		}
		c.collectConstRefs(rootMod, cl.Expr, visitedFns, visitedTypes, overrideSpan, out)
	}
	if sig.Decl.Body != nil {
		c.collectConstRefs(rootMod, sig.Decl.Body, visitedFns, visitedTypes, overrideSpan, out)
	}
}

func (c *constCycleChecker) collectConstRefsFromStringInterp(s *cst.StringLit, overrideSpan *cst.Span, out *[]constRef) {
	if s == nil || s.Multiline {
		return
	}
	segs := c.prog.ResolvedInterps[s]
	if len(segs) == 0 {
		return
	}
	reportSpan := s.Span
	if overrideSpan != nil {
		reportSpan = *overrideSpan
	}
	for _, seg := range segs {
		if seg.RootConst != nil && seg.RootConst.Kind == RefConst {
			if targetMod := c.prog.CanonicalModule(seg.RootConst.Module); targetMod != nil {
				*out = append(*out, constRef{
					target: constNode{mod: targetMod, name: seg.RootConst.Name},
					span:   reportSpan,
				})
			}
		}
	}
}

func (c *constCycleChecker) collectConstRefs(
	rootMod *Module,
	expr cst.Expr,
	visitedFns map[*cst.FnDecl]bool,
	visitedTypes map[*cst.TypeDecl]bool,
	overrideSpan *cst.Span,
	out *[]constRef,
) {
	if expr == nil {
		return
	}
	spanFor := func(sp cst.Span) cst.Span {
		if overrideSpan != nil {
			return *overrideSpan
		}
		return sp
	}
	switch e := expr.(type) {
	case *cst.StringLit:
		c.collectConstRefsFromStringInterp(e, overrideSpan, out)
	case *cst.IdentExpr:
		if ref := c.prog.ResolvedRefs[e]; ref != nil {
			switch ref.Kind {
			case RefConst:
				if targetMod := c.prog.CanonicalModule(ref.Module); targetMod != nil {
					*out = append(*out, constRef{target: constNode{mod: targetMod, name: ref.Name}, span: spanFor(e.Span)})
				}
			case RefFnValue:
				if ref.Sig != nil {
					c.collectConstRefsFromFn(rootMod, ref.Sig, spanFor(e.Span), visitedFns, visitedTypes, out)
				}
			}
		}
	case *cst.FieldExpr:
		if ref := c.prog.ResolvedRefs[e]; ref != nil {
			switch ref.Kind {
			case RefConst:
				if targetMod := c.prog.CanonicalModule(ref.Module); targetMod != nil {
					*out = append(*out, constRef{target: constNode{mod: targetMod, name: ref.Name}, span: spanFor(e.Span)})
				}
				return
			case RefFnValue:
				if ref.Sig != nil {
					c.collectConstRefsFromFn(rootMod, ref.Sig, spanFor(e.Span), visitedFns, visitedTypes, out)
				}
				return
			}
		}
		c.collectConstRefs(rootMod, e.X, visitedFns, visitedTypes, overrideSpan, out)
	case *cst.ParenExpr:
		c.collectConstRefs(rootMod, e.Inner, visitedFns, visitedTypes, overrideSpan, out)
	case *cst.UnaryExpr:
		c.collectConstRefs(rootMod, e.Operand, visitedFns, visitedTypes, overrideSpan, out)
	case *cst.BinaryExpr:
		c.collectConstRefs(rootMod, e.Left, visitedFns, visitedTypes, overrideSpan, out)
		c.collectConstRefs(rootMod, e.Right, visitedFns, visitedTypes, overrideSpan, out)
	case *cst.RangeExpr:
		c.collectConstRefs(rootMod, e.Start, visitedFns, visitedTypes, overrideSpan, out)
		c.collectConstRefs(rootMod, e.End, visitedFns, visitedTypes, overrideSpan, out)
	case *cst.ListLit:
		for _, el := range e.Elements {
			c.collectConstRefs(rootMod, el, visitedFns, visitedTypes, overrideSpan, out)
		}
	case *cst.StructLit:
		for _, f := range e.Fields {
			if f != nil {
				c.collectConstRefs(rootMod, f.Value, visitedFns, visitedTypes, overrideSpan, out)
			}
		}
	case *cst.CallExpr:
		callSpan := spanFor(e.Span)
		if res := c.prog.CallTargets[e]; res != nil {
			switch res.Kind {
			case CallClosure:
				c.collectConstRefs(rootMod, e.Callee, visitedFns, visitedTypes, overrideSpan, out)
			case CallMethod, CallInterfaceMethod, CallEffectOp:
				if fe, ok := unwrapParenExpr(e.Callee).(*cst.FieldExpr); ok && fe != nil {
					c.collectConstRefs(rootMod, fe.X, visitedFns, visitedTypes, overrideSpan, out)
				}
			}

			switch res.Kind {
			case CallAssocFn:
				if res.Name == "from" {
					if td := c.prog.LookupType(res.Module, res.ReceiverType); td != nil && td.Kind == SymTypeWrapper {
						if ownerMod := c.prog.CanonicalModule(res.Module); ownerMod != nil {
							if typeDecl := c.lookupTypeDecl(ownerMod, res.ReceiverType); typeDecl != nil && typeDecl.Where != nil {
								c.collectConstRefsFromTypeWhere(rootMod, typeDecl, callSpan, visitedFns, visitedTypes, out)
							}
						}
					}
				}
				if res.Sig != nil && !res.Sig.IsBuiltin && res.Sig.Decl != nil {
					c.collectConstRefsFromFn(rootMod, res.Sig, callSpan, visitedFns, visitedTypes, out)
				}
			case CallFn, CallMethod:
				if res.Sig != nil && !res.Sig.IsBuiltin && res.Sig.Decl != nil {
					c.collectConstRefsFromFn(rootMod, res.Sig, callSpan, visitedFns, visitedTypes, out)
				}
			case CallInterfaceMethod:
				if res.Sig != nil && !res.Sig.IsBuiltin && res.Sig.Decl != nil && res.Sig.Decl.Body != nil {
					c.collectConstRefsFromFn(rootMod, res.Sig, callSpan, visitedFns, visitedTypes, out)
					if ifaceDecl := c.prog.LookupType(res.Module, res.ReceiverType); ifaceDecl != nil {
						for _, im := range ifaceDecl.Methods {
							if im != nil && !im.IsBuiltin && im.Name == res.Name && im.Decl != nil {
								c.collectConstRefsFromFn(rootMod, im, callSpan, visitedFns, visitedTypes, out)
							}
						}
					}
				} else {
					if res.Sig != nil && !res.Sig.IsBuiltin && res.Sig.Decl != nil {
						c.collectConstRefsFromFn(rootMod, res.Sig, callSpan, visitedFns, visitedTypes, out)
					}
					for _, rec := range c.prog.Impls {
						if rec == nil || rec.Target == nil || rec.Target.Kind != SymInterface {
							continue
						}
						if rec.IsTestFile && (rootMod == nil || !rootMod.IsTestFile) {
							continue
						}
						if rec.Target.Module != res.Module || rec.Target.Name != res.ReceiverType {
							continue
						}
						for _, meth := range rec.Methods {
							if meth != nil && !meth.IsBuiltin && meth.Name == res.Name && meth.Decl != nil {
								c.collectConstRefsFromFn(rootMod, meth, callSpan, visitedFns, visitedTypes, out)
							}
						}
					}
				}
			}
		} else {
			c.collectConstRefs(rootMod, e.Callee, visitedFns, visitedTypes, overrideSpan, out)
		}
		for _, a := range e.Args {
			if a != nil {
				c.collectConstRefs(rootMod, a.Value, visitedFns, visitedTypes, overrideSpan, out)
			}
		}
	case *cst.AwaitExpr:
		c.collectConstRefs(rootMod, e.X, visitedFns, visitedTypes, overrideSpan, out)
	case *cst.TryExpr:
		c.collectConstRefs(rootMod, e.X, visitedFns, visitedTypes, overrideSpan, out)
	case *cst.IndexExpr:
		c.collectConstRefs(rootMod, e.X, visitedFns, visitedTypes, overrideSpan, out)
		c.collectConstRefs(rootMod, e.Index, visitedFns, visitedTypes, overrideSpan, out)
	case *cst.BlockExpr:
		for _, st := range e.Stmts {
			if st == nil {
				continue
			}
			switch s := st.(type) {
			case *cst.LetStmt:
				c.collectConstRefs(rootMod, s.Value, visitedFns, visitedTypes, overrideSpan, out)
			case *cst.AssignStmt:
				c.collectConstRefs(rootMod, s.Target, visitedFns, visitedTypes, overrideSpan, out)
				c.collectConstRefs(rootMod, s.Value, visitedFns, visitedTypes, overrideSpan, out)
			case *cst.ReturnStmt:
				c.collectConstRefs(rootMod, s.Value, visitedFns, visitedTypes, overrideSpan, out)
			case *cst.WhileStmt:
				c.collectConstRefs(rootMod, s.Cond, visitedFns, visitedTypes, overrideSpan, out)
				for _, cl := range s.Contracts {
					if cl != nil && cl.Expr != nil {
						c.collectConstRefs(rootMod, cl.Expr, visitedFns, visitedTypes, overrideSpan, out)
					}
				}
				c.collectConstRefs(rootMod, s.Body, visitedFns, visitedTypes, overrideSpan, out)
			case *cst.ForStmt:
				c.collectConstRefs(rootMod, s.Iter, visitedFns, visitedTypes, overrideSpan, out)
				for _, cl := range s.Contracts {
					if cl != nil && cl.Expr != nil {
						c.collectConstRefs(rootMod, cl.Expr, visitedFns, visitedTypes, overrideSpan, out)
					}
				}
				c.collectConstRefs(rootMod, s.Body, visitedFns, visitedTypes, overrideSpan, out)
			case *cst.AssertStmt:
				c.collectConstRefs(rootMod, s.Expr, visitedFns, visitedTypes, overrideSpan, out)
			case *cst.ExprStmt:
				c.collectConstRefs(rootMod, s.Expr, visitedFns, visitedTypes, overrideSpan, out)
			}
		}
	case *cst.IfExpr:
		c.collectConstRefs(rootMod, e.Cond, visitedFns, visitedTypes, overrideSpan, out)
		c.collectConstRefs(rootMod, e.Then, visitedFns, visitedTypes, overrideSpan, out)
		c.collectConstRefs(rootMod, e.Else, visitedFns, visitedTypes, overrideSpan, out)
	case *cst.MatchExpr:
		c.collectConstRefs(rootMod, e.Scrutinee, visitedFns, visitedTypes, overrideSpan, out)
		for _, arm := range e.Arms {
			if arm == nil {
				continue
			}
			c.collectConstRefs(rootMod, arm.Body, visitedFns, visitedTypes, overrideSpan, out)
		}
	case *cst.WithExpr:
		for _, b := range e.Bindings {
			if b != nil {
				c.collectConstRefs(rootMod, b.Handler, visitedFns, visitedTypes, overrideSpan, out)
			}
		}
		c.collectConstRefs(rootMod, e.Body, visitedFns, visitedTypes, overrideSpan, out)
	case *cst.TaskScopeExpr:
		c.collectConstRefs(rootMod, e.Body, visitedFns, visitedTypes, overrideSpan, out)
	case *cst.SpawnExpr:
		c.collectConstRefs(rootMod, e.Body, visitedFns, visitedTypes, overrideSpan, out)
	case *cst.ClosureExpr:
		c.collectConstRefs(rootMod, e.Body, visitedFns, visitedTypes, overrideSpan, out)
	case *cst.ReturnExpr:
		c.collectConstRefs(rootMod, e.Value, visitedFns, visitedTypes, overrideSpan, out)
	case *cst.QuantifierExpr:
		c.collectConstRefs(rootMod, e.Domain, visitedFns, visitedTypes, overrideSpan, out)
		c.collectConstRefs(rootMod, e.Body, visitedFns, visitedTypes, overrideSpan, out)
	}
}

// -----------------------------------------------------------------------------
// Pass 5b: Validate Map<K, V> and Set<T> Eq Constraints
// -----------------------------------------------------------------------------

func (r *resolver) validateCollectedEqConstraints() {
	for _, site := range r.eqSites {
		r.checkMapSetEqInType(site.file, site.span, site.typ)
	}
}

func (r *resolver) checkMapSetEqInType(file string, span cst.Span, t Type) {
	if t == nil || IsErrorType(t) {
		return
	}
	badType, badContainer, found := ContainsMapOrSetInvalidEq(t, r.prog.LookupType)
	if !found {
		return
	}
	role := "key"
	if badContainer == "Set" {
		role = "element"
	}
	if ContainsFloat64(badType, r.prog.LookupType) {
		r.errorf(file, span, "SHR-TYPE-EQ-001",
			"type `%s` contains `Float64`, does not satisfy `Eq`, and cannot be used as a `%s` %s",
			badType.String(), badContainer, role)
		return
	}
	r.errorf(file, span, "SHR-TYPE-EQ-001",
		"type `%s` does not satisfy `Eq` and cannot be used as a `%s` %s",
		badType.String(), badContainer, role)
}
