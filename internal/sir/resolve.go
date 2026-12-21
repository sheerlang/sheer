package sir

import (
	"cmp"
	"fmt"
	"slices"
	"strings"

	"github.com/sheerlang/sheer/internal/cst"
)

// FileInput describes a single Sheer source file submitted to ResolveProgram.
type FileInput struct {
	RelPath    string    // slash-normalized path relative to package root (or filename)
	Source     string    // optional if File != nil
	File       *cst.File // pre-parsed CST file; parsed and linted from Source if nil
	Package    string    // package name (defaults to manifest.PackageName; external packages e.g. "ext")
	Layer      Layer     // optional override if manifest == nil (otherwise classified via manifest)
	IsTestFile bool      // auto-detected via IsTestFilePath(RelPath) if false
	IsExternal bool      // true for external packages like packages/ext/postgres.sheer
}

// ResolveProgram executes deterministic multi-pass name, layer, signature, and
// impl-coherence resolution across built-in std.* modules, external packages,
// and user package modules.
func ResolveProgram(manifest *Manifest, inputs []*FileInput) *Program {
	prog := NewProgram(manifest)
	r := &resolver{
		prog:          prog,
		constDecls:    make(map[*Module]map[string]*cst.ConstDecl),
		importByLocal: make(map[*Module]map[string]*ImportBinding),
		memberSeen:    make(map[*Module]map[string]map[string]bool),
		fnDeclsByMod:  make(map[*Module][]*resolvedFnBinding),
	}

	// Seed built-in std.* modules and standard impls.
	for _, stdMod := range BuiltinStdModules() {
		stdMod.program = prog
		prog.ModuleByPath[stdMod.Path] = stdMod
	}
	for _, implRec := range BuiltinImpls() {
		prog.Impls = append(prog.Impls, implRec)
		if implRec.Target != nil && implRec.ForType != nil {
			r.seenImplRecords = append(r.seenImplRecords, implRec)
		}
	}

	// Pass 1: Parse / Lint CST & Register Modules.
	r.pass1RegisterModules(inputs)

	// Pass 2: Collect Top-Level Declarations, Methods, Associated Fns & Layer Rules.
	r.pass2CollectDecls()

	// Pass 3: Resolve Imports & Enforce 3-Layer Import Matrix.
	r.pass3ResolveImports()

	// Pass 4: Resolve Signatures, Bounds, Effect Type Positions & Task Non-Escape.
	r.pass4ResolveSignatures()

	// Pass 4b: Detect direct value type cycles (SHR-TYPE-CYCLE).
	r.checkValueTypeCycles()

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
	m, ok := p.ModuleByPath[mod]
	if !ok || m == nil {
		return nil
	}
	return m.Types[name]
}

// CheckExternalModuleAccess enforces the service-layer restriction for external
// driver paths (`ext` / `ext.*`) even when the external driver source is absent.
func CheckExternalModuleAccess(from *Module, targetModPath string, span cst.Span) []cst.Diagnostic {
	if from == nil || !IsExternalDriverPath(targetModPath) {
		return nil
	}
	if !from.IsExternal && from.Layer != LayerUnknown && from.Layer < LayerService {
		return []cst.Diagnostic{{
			Code:     "SHR-LAYER-VIOLATION",
			Severity: cst.SeverityError,
			File:     from.FilePath,
			Span:     span,
			Message:  fmt.Sprintf("layer `%s` cannot import external driver `%s` (requires `service` layer)", from.Layer, targetModPath),
		}}
	}
	return nil
}

// CheckModuleAccess looks up targetModPath in p.ModuleByPath and enforces
// Sheer's 3-layer dependency matrix and production/test-file isolation rules.
// If targetModPath is not found in p.ModuleByPath, it returns (nil, nil).
func (p *Program) CheckModuleAccess(from *Module, targetModPath string, span cst.Span) (*Module, []cst.Diagnostic) {
	if p == nil || from == nil {
		return nil, nil
	}

	if targetModPath == "std" || strings.HasPrefix(targetModPath, "std.") {
		minLayer, known := StdModuleMinLayer(targetModPath)
		if !known {
			return nil, []cst.Diagnostic{{
				Code:     "SHR-LAYER-VIOLATION",
				Severity: cst.SeverityError,
				File:     from.FilePath,
				Span:     span,
				Message:  fmt.Sprintf("unknown standard library module %q", targetModPath),
			}}
		}
		targetMod, ok := p.ModuleByPath[targetModPath]
		if !ok || targetMod == nil {
			return nil, nil
		}
		var diags []cst.Diagnostic
		if !from.IsExternal && from.Layer != LayerUnknown && from.Layer < minLayer {
			diags = append(diags, cst.Diagnostic{
				Code:     "SHR-LAYER-VIOLATION",
				Severity: cst.SeverityError,
				File:     from.FilePath,
				Span:     span,
				Message:  fmt.Sprintf("layer `%s` cannot import `%s` (requires `%s` layer)", from.Layer, targetModPath, minLayer),
			})
		}
		return targetMod, diags
	}

	targetMod, ok := p.ModuleByPath[targetModPath]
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

	if IsExternalDriverPath(targetModPath) {
		diags = append(diags, CheckExternalModuleAccess(from, targetModPath, span)...)
	} else if !from.IsExternal &&
		from.Layer != LayerUnknown && targetMod.Layer != LayerUnknown &&
		from.Layer < targetMod.Layer {
		diags = append(diags, cst.Diagnostic{
			Code:     "SHR-LAYER-VIOLATION",
			Severity: cst.SeverityError,
			File:     from.FilePath,
			Span:     span,
			Message:  fmt.Sprintf("layer `%s` cannot import `%s` from higher layer `%s`", from.Layer, targetMod.Path, targetMod.Layer),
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
		srcMod, ok := m.program.ModuleByPath[imp.SourceModule]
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
	for _, mod := range p.Modules {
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

func (r *resolver) pass1RegisterModules(inputs []*FileInput) {
	ordered := make([]*FileInput, 0, len(inputs))
	for _, in := range inputs {
		if in != nil {
			ordered = append(ordered, in)
		}
	}
	slices.SortStableFunc(ordered, func(a, b *FileInput) int {
		return cmp.Compare(normalizeGlobPath(a.RelPath), normalizeGlobPath(b.RelPath))
	})

	for _, in := range ordered {
		relPath := normalizeGlobPath(in.RelPath)
		var file *cst.File
		if in.File == nil {
			var diags []cst.Diagnostic
			file, diags = cst.LintSource(relPath, in.Source)
			r.prog.Diagnostics = append(r.prog.Diagnostics, diags...)
		} else {
			file = in.File
			if relPath == "" && file.Path != "" {
				relPath = normalizeGlobPath(file.Path)
			}
			diags := cst.Lint(file)
			r.prog.Diagnostics = append(r.prog.Diagnostics, diags...)
		}

		if file == nil || file.Module == nil || len(file.Module.Path) == 0 {
			continue
		}

		modPath := strings.Join(file.Module.Path, ".")
		if modPath == "std" || strings.HasPrefix(modPath, "std.") {
			r.errorf(relPath, file.Module.Span, "SHR-RES-STD-RESERVED",
				"module path %q is reserved for the standard library", modPath)
			continue
		}

		var layer Layer
		if !in.IsExternal {
			if r.prog.Manifest != nil {
				var ldiags []cst.Diagnostic
				layer, ldiags = r.prog.Manifest.ClassifyFile(relPath)
				r.prog.Diagnostics = append(r.prog.Diagnostics, ldiags...)
			} else {
				layer = in.Layer
				if layer == LayerUnknown {
					layer = LayerService
				}
			}
		} else {
			if in.Layer != LayerUnknown {
				layer = in.Layer
			} else if IsExternalDriverPath(modPath) {
				layer = LayerService
			} else {
				layer = LayerDomain
			}
		}

		pkg := in.Package
		if pkg == "" {
			if in.IsExternal {
				if len(file.Module.Path) >= 2 {
					pkg = file.Module.Path[0] + "." + file.Module.Path[1]
				} else {
					pkg = file.Module.Path[0]
				}
			} else if r.prog.Manifest != nil && r.prog.Manifest.PackageName != "" {
				pkg = r.prog.Manifest.PackageName
			} else {
				pkg = "main"
			}
		}

		isTest := in.IsTestFile || IsTestFilePath(relPath)

		if existing, dup := r.prog.ModuleByPath[modPath]; dup {
			r.errorf(relPath, file.Module.Span, "SHR-RES-DUP-MOD",
				"duplicate module path %q (already defined in %q)", modPath, existing.FilePath)
			continue
		}

		mod := NewModule(modPath, pkg, relPath, layer)
		mod.IsTestFile = isTest
		mod.IsExternal = in.IsExternal
		mod.File = file
		mod.program = r.prog

		r.prog.ModuleByPath[modPath] = mod
		r.prog.Modules = append(r.prog.Modules, mod)
	}

	slices.SortFunc(r.prog.Modules, func(a, b *Module) int {
		return cmp.Compare(a.Path, b.Path)
	})
}

// -----------------------------------------------------------------------------
// Pass 2: Collect Top-Level Declarations (Names, Metadata & Layer Rules)
// -----------------------------------------------------------------------------

func (r *resolver) pass2CollectDecls() {
	for _, mod := range r.prog.Modules {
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
				if mod.IsExternal && !IsExternalDriverPath(mod.Path) && mod.Layer < LayerWorkflow {
					mod.Layer = LayerWorkflow
				}
				if !mod.IsExternal && mod.Layer == LayerDomain {
					r.errorf(mod.FilePath, d.Span, "SHR-LAYER-VIOLATION",
						"`effect` declaration %q is forbidden in `domain` layer", d.Name)
				}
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
				if mod.IsExternal && !IsExternalDriverPath(mod.Path) && mod.Layer < LayerWorkflow {
					mod.Layer = LayerWorkflow
				}
				if !mod.IsExternal && mod.Layer == LayerDomain {
					r.errorf(mod.FilePath, d.Span, "SHR-LAYER-VIOLATION",
						"`actor` declaration %q is forbidden in `domain` layer", d.Name)
				}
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
				if !mod.IsExternal && mod.Layer == LayerDomain && d.Effects != nil && len(d.Effects.Items) > 0 {
					r.errorf(mod.FilePath, d.Effects.Span, "SHR-LAYER-VIOLATION",
						"effectful `impl` declaration is forbidden in `domain` layer")
				}

			case *cst.FnDecl:
				if !mod.IsExternal && mod.Layer == LayerDomain && d.Effects != nil && len(d.Effects.Items) > 0 {
					r.errorf(mod.FilePath, d.Effects.Span, "SHR-LAYER-VIOLATION",
						"effectful function %q is forbidden in `domain` layer (only `effects {}` is permitted)", d.Name)
				}
				if isPlainFnDecl(d) {
					if !mod.IsExternal && d.Name == "main" && d.Pub && mod.Layer != LayerUnknown && mod.Layer < LayerService {
						r.errorf(mod.FilePath, d.Span, "SHR-LAYER-VIOLATION",
							"`pub fn main()` is forbidden in `%s` layer (allowed only in `service` layer)", mod.Layer)
					}
					if checkTopDup(d.Name, d.Span) {
						continue
					}
					sig := &FnSig{
						Module:       mod.Path,
						Name:         d.Name,
						Pub:          d.Pub,
						IsTest:       hasAttr(d.Attrs, "test"),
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
// Pass 3: Resolve Imports & Enforce 3-Layer Import Matrix
// -----------------------------------------------------------------------------

type importRequest struct {
	sourceName string
	localName  string
	span       cst.Span
}

func (r *resolver) propagateExternalModuleLayers() {
	for changed := true; changed; {
		changed = false
		for _, mod := range r.prog.Modules {
			if mod == nil || !mod.IsExternal || IsExternalDriverPath(mod.Path) || mod.File == nil {
				continue
			}
			for _, imp := range mod.File.Imports {
				if imp == nil {
					continue
				}
				var srcModPath string
				if imp.Items != nil {
					if len(imp.Path) == 0 {
						continue
					}
					srcModPath = strings.Join(imp.Path, ".")
				} else {
					if len(imp.Path) < 2 {
						continue
					}
					srcModPath = strings.Join(imp.Path[:len(imp.Path)-1], ".")
				}
				var targetLayer Layer
				if srcModPath == "std" || strings.HasPrefix(srcModPath, "std.") {
					if minLayer, known := StdModuleMinLayer(srcModPath); known {
						targetLayer = minLayer
					}
				} else if IsExternalDriverPath(srcModPath) {
					targetLayer = LayerService
				} else if targetMod := r.prog.ModuleByPath[srcModPath]; targetMod != nil {
					targetLayer = targetMod.Layer
				}
				if targetLayer > mod.Layer {
					mod.Layer = targetLayer
					changed = true
				}
			}
		}
	}
}

func (r *resolver) pass3ResolveImports() {
	// Propagate effective layers across external non-`ext.*` modules before
	// checking user-layer import restrictions so a `domain` module cannot bypass
	// layer checks via an external wrapper around `ext.*` or `std.net.*`.
	r.propagateExternalModuleLayers()

	for _, mod := range r.prog.Modules {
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
		_, known := StdModuleMinLayer(srcModPath)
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
	if targetMod == nil {
		// External infrastructure drivers (`ext.*`) require service layer even if driver source is absent.
		r.prog.Diagnostics = append(r.prog.Diagnostics, CheckExternalModuleAccess(mod, srcModPath, span)...)
		r.errorf(mod.FilePath, span, "SHR-RES-IMPORT-001",
			"module %q not found", srcModPath)
		return nil, false
	}
	r.prog.Diagnostics = append(r.prog.Diagnostics, diags...)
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
	for _, mod := range r.prog.Modules {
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
	for _, mod := range r.prog.Modules {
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
	for _, mod := range r.prog.Modules {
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
		if !mod.IsExternal && mod.Layer == LayerDomain && effRow != nil {
			for _, atom := range effRow.Atoms {
				if atom.Kind == AtomSuspends || atom.Kind == AtomStateful || atom.Kind == AtomNamed {
					span := t.Span
					if t.Effects != nil {
						span = t.Effects.Span
					}
					r.errorf(mod.FilePath, span, "SHR-LAYER-VIOLATION",
						"effect `%s` inside function type is forbidden in `domain` layer", atom.String())
					break
				}
			}
		}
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
			srcMod := r.prog.ModuleByPath[imp.SourceModule]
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
					srcMod := r.prog.ModuleByPath[imp.SourceModule]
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
	for _, mod := range r.prog.Modules {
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

	// Domain layer cannot implement effects.
	if !mod.IsExternal && mod.Layer == LayerDomain && targetNT.Kind == SymEffect {
		r.errorf(mod.FilePath, d.Span, "SHR-LAYER-VIOLATION",
			"implementing `effect` %q is forbidden in `domain` layer", targetNT.Name)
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

func (r *resolver) checkValueTypeCycles() {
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
					if m := r.prog.ModuleByPath[td.Module]; m != nil {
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

	for _, mod := range r.prog.Modules {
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
	prog          *Program
	constDecls    map[*Module]map[string]*cst.ConstDecl
	typeDecls     map[*Module]map[string]*cst.TypeDecl
	importByLocal map[*Module]map[string]*ImportBinding
}

func newConstCycleChecker(prog *Program) *constCycleChecker {
	c := &constCycleChecker{
		prog:          prog,
		constDecls:    make(map[*Module]map[string]*cst.ConstDecl, len(prog.Modules)),
		typeDecls:     make(map[*Module]map[string]*cst.TypeDecl, len(prog.Modules)),
		importByLocal: make(map[*Module]map[string]*ImportBinding, len(prog.Modules)),
	}
	for _, mod := range prog.Modules {
		if mod == nil {
			continue
		}
		consts := make(map[string]*cst.ConstDecl)
		types := make(map[string]*cst.TypeDecl)
		imps := make(map[string]*ImportBinding, len(mod.Imports))
		for _, imp := range mod.Imports {
			if imp != nil {
				imps[imp.LocalName] = imp
			}
		}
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
		c.importByLocal[mod] = imps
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

func (c *constCycleChecker) lookupImportBinding(mod *Module, localName string) *ImportBinding {
	if byLocal := c.importByLocal[mod]; byLocal != nil {
		return byLocal[localName]
	}
	for _, imp := range mod.Imports {
		if imp != nil && imp.LocalName == localName {
			return imp
		}
	}
	return nil
}

func (c *constCycleChecker) lookupTypeDecl(mod *Module, name string) *cst.TypeDecl {
	if byName := c.typeDecls[mod]; byName != nil {
		return byName[name]
	}
	return nil
}

// checkConstCycles detects cyclic constant definitions post-typecheck using
// resolved CallTargets, type wrapper `where` refinements, function contracts,
// and loop `invariant`/`decreases` clauses.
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
		c.collectConstRefsWithScope(node.mod, node.mod, cd.Value, nil, visitedFns, visitedTypes, nil, &refs)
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

	for _, mod := range prog.Modules {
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

func isShadowedName(scopes []string, name string) bool {
	for _, s := range scopes {
		if s == name {
			return true
		}
	}
	return false
}

func collectPatternBindingNames(pat cst.Pattern, dst *[]string) {
	if pat == nil {
		return
	}
	switch p := pat.(type) {
	case *cst.IdentPattern:
		if p.Name != "" && p.Name != "_" {
			*dst = append(*dst, p.Name)
		}
	case *cst.VariantPattern:
		for _, arg := range p.Args {
			collectPatternBindingNames(arg, dst)
		}
	}
}

func flattenFieldPathExpr(e cst.Expr) ([]string, bool) {
	switch v := e.(type) {
	case *cst.IdentExpr:
		return []string{v.Name}, true
	case *cst.FieldExpr:
		prefix, ok := flattenFieldPathExpr(v.X)
		if !ok {
			return nil, false
		}
		return append(prefix, v.Field), true
	default:
		return nil, false
	}
}

func (c *constCycleChecker) collectConstRefsFromTypeWhere(
	rootMod *Module,
	typeMod *Module,
	td *cst.TypeDecl,
	callSpan cst.Span,
	visitedFns map[*cst.FnDecl]bool,
	visitedTypes map[*cst.TypeDecl]bool,
	out *[]constRef,
) {
	if typeMod == nil || td == nil || td.Where == nil || visitedTypes[td] {
		return
	}
	visitedTypes[td] = true
	overrideSpan := &callSpan
	c.collectConstRefsWithScope(rootMod, typeMod, td.Where, []string{"value"}, visitedFns, visitedTypes, overrideSpan, out)
}

func (c *constCycleChecker) collectConstRefsFromFn(
	rootMod *Module,
	fnMod *Module,
	sig *FnSig,
	callSpan cst.Span,
	visitedFns map[*cst.FnDecl]bool,
	visitedTypes map[*cst.TypeDecl]bool,
	out *[]constRef,
) {
	if fnMod == nil || sig == nil || sig.IsBuiltin || sig.Decl == nil || visitedFns[sig.Decl] {
		return
	}
	visitedFns[sig.Decl] = true
	var fnShadowed []string
	for _, p := range sig.Decl.Params {
		if p == nil {
			continue
		}
		if p.IsSelf {
			fnShadowed = append(fnShadowed, "self")
		} else if p.Name != "" && p.Name != "_" {
			fnShadowed = append(fnShadowed, p.Name)
		}
	}
	overrideSpan := &callSpan
	for _, cl := range sig.Decl.Contracts {
		if cl == nil || cl.Expr == nil {
			continue
		}
		contractScope := fnShadowed
		if cl.Kind == cst.ClauseEnsures {
			contractScope = append(append([]string(nil), fnShadowed...), "result")
		}
		c.collectConstRefsWithScope(rootMod, fnMod, cl.Expr, contractScope, visitedFns, visitedTypes, overrideSpan, out)
	}
	if sig.Decl.Body != nil {
		c.collectConstRefsWithScope(rootMod, fnMod, sig.Decl.Body, fnShadowed, visitedFns, visitedTypes, overrideSpan, out)
	}
}

func (c *constCycleChecker) collectConstRefsFromStringInterp(mod *Module, s *cst.StringLit, shadowed []string, overrideSpan *cst.Span, out *[]constRef) {
	if s == nil || s.Multiline {
		return
	}
	raw := s.Raw
	if strings.HasPrefix(raw, `"`) {
		raw = raw[1:]
	}
	if strings.HasSuffix(raw, `"`) {
		raw = raw[:len(raw)-1]
	}
	reportSpan := s.Span
	if overrideSpan != nil {
		reportSpan = *overrideSpan
	}

	for i := 0; i < len(raw); {
		if raw[i] == '\\' {
			i += 2
			continue
		}
		if raw[i] == '$' && i+1 < len(raw) && raw[i+1] == '{' {
			i += 2
			start := i
			depth := 1
			for i < len(raw) && depth > 0 {
				if raw[i] == '\\' {
					i += 2
					continue
				}
				if raw[i] == '{' {
					depth++
				} else if raw[i] == '}' {
					depth--
					if depth == 0 {
						pathText := strings.TrimSpace(raw[start:i])
						segs := strings.Split(pathText, ".")
						if len(segs) > 0 && segs[0] != "" && !isShadowedName(shadowed, segs[0]) {
							root := segs[0]
							if _, ok := mod.Consts[root]; ok {
								*out = append(*out, constRef{target: constNode{mod: mod, name: root}, span: reportSpan})
							} else if imp := c.lookupImportBinding(mod, root); imp != nil {
								if srcMod := c.prog.ModuleByPath[imp.SourceModule]; srcMod != nil {
									if _, ok := srcMod.Consts[imp.SourceName]; ok {
										*out = append(*out, constRef{target: constNode{mod: srcMod, name: imp.SourceName}, span: reportSpan})
									}
								}
							} else if len(segs) >= 2 {
								for k := len(segs) - 1; k >= 1; k-- {
									qualModPath := strings.Join(segs[:k], ".")
									if targetMod := c.prog.ModuleByPath[qualModPath]; targetMod != nil {
										if _, isConst := targetMod.Consts[segs[k]]; isConst {
											*out = append(*out, constRef{target: constNode{mod: targetMod, name: segs[k]}, span: reportSpan})
											break
										}
									}
								}
							}
						}
					}
				}
				i++
			}
			continue
		}
		i++
	}
}

func (c *constCycleChecker) collectConstRefsWithScope(
	rootMod *Module,
	mod *Module,
	expr cst.Expr,
	shadowed []string,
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
		c.collectConstRefsFromStringInterp(mod, e, shadowed, overrideSpan, out)
	case *cst.IdentExpr:
		if isShadowedName(shadowed, e.Name) {
			return
		}
		if _, ok := mod.Consts[e.Name]; ok {
			*out = append(*out, constRef{target: constNode{mod: mod, name: e.Name}, span: spanFor(e.Span)})
			return
		}
		if fnSig, ok := mod.Fns[e.Name]; ok {
			c.collectConstRefsFromFn(rootMod, mod, fnSig, spanFor(e.Span), visitedFns, visitedTypes, out)
			return
		}
		if imp := c.lookupImportBinding(mod, e.Name); imp != nil {
			if srcMod := c.prog.ModuleByPath[imp.SourceModule]; srcMod != nil {
				if _, ok := srcMod.Consts[imp.SourceName]; ok {
					*out = append(*out, constRef{target: constNode{mod: srcMod, name: imp.SourceName}, span: spanFor(e.Span)})
					return
				}
				if fnSig, ok := srcMod.Fns[imp.SourceName]; ok {
					c.collectConstRefsFromFn(rootMod, srcMod, fnSig, spanFor(e.Span), visitedFns, visitedTypes, out)
				}
			}
		}
	case *cst.FieldExpr:
		if segs, ok := flattenFieldPathExpr(e); ok && len(segs) >= 2 && !isShadowedName(shadowed, segs[0]) {
			qualModPath := strings.Join(segs[:len(segs)-1], ".")
			symName := segs[len(segs)-1]
			if targetMod := c.prog.ModuleByPath[qualModPath]; targetMod != nil {
				if _, isConst := targetMod.Consts[symName]; isConst {
					*out = append(*out, constRef{target: constNode{mod: targetMod, name: symName}, span: spanFor(e.Span)})
					return
				}
				if fnSig, isFn := targetMod.Fns[symName]; isFn {
					c.collectConstRefsFromFn(rootMod, targetMod, fnSig, spanFor(e.Span), visitedFns, visitedTypes, out)
					return
				}
			}
		}
		c.collectConstRefsWithScope(rootMod, mod, e.X, shadowed, visitedFns, visitedTypes, overrideSpan, out)
	case *cst.ParenExpr:
		c.collectConstRefsWithScope(rootMod, mod, e.Inner, shadowed, visitedFns, visitedTypes, overrideSpan, out)
	case *cst.UnaryExpr:
		c.collectConstRefsWithScope(rootMod, mod, e.Operand, shadowed, visitedFns, visitedTypes, overrideSpan, out)
	case *cst.BinaryExpr:
		c.collectConstRefsWithScope(rootMod, mod, e.Left, shadowed, visitedFns, visitedTypes, overrideSpan, out)
		c.collectConstRefsWithScope(rootMod, mod, e.Right, shadowed, visitedFns, visitedTypes, overrideSpan, out)
	case *cst.RangeExpr:
		c.collectConstRefsWithScope(rootMod, mod, e.Start, shadowed, visitedFns, visitedTypes, overrideSpan, out)
		c.collectConstRefsWithScope(rootMod, mod, e.End, shadowed, visitedFns, visitedTypes, overrideSpan, out)
	case *cst.ListLit:
		for _, el := range e.Elements {
			c.collectConstRefsWithScope(rootMod, mod, el, shadowed, visitedFns, visitedTypes, overrideSpan, out)
		}
	case *cst.StructLit:
		for _, f := range e.Fields {
			if f != nil {
				c.collectConstRefsWithScope(rootMod, mod, f.Value, shadowed, visitedFns, visitedTypes, overrideSpan, out)
			}
		}
	case *cst.CallExpr:
		callSpan := spanFor(e.Span)
		if res := c.prog.CallTargets[e]; res != nil {
			switch res.Kind {
			case CallClosure:
				c.collectConstRefsWithScope(rootMod, mod, e.Callee, shadowed, visitedFns, visitedTypes, overrideSpan, out)
			case CallMethod, CallInterfaceMethod, CallEffectOp:
				if fe, ok := unwrapParenExpr(e.Callee).(*cst.FieldExpr); ok && fe != nil {
					c.collectConstRefsWithScope(rootMod, mod, fe.X, shadowed, visitedFns, visitedTypes, overrideSpan, out)
				}
			}

			switch res.Kind {
			case CallAssocFn:
				if res.Name == "from" {
					if td := c.prog.LookupType(res.Module, res.ReceiverType); td != nil && td.Kind == SymTypeWrapper {
						if ownerMod := c.prog.ModuleByPath[res.Module]; ownerMod != nil {
							if typeDecl := c.lookupTypeDecl(ownerMod, res.ReceiverType); typeDecl != nil && typeDecl.Where != nil {
								c.collectConstRefsFromTypeWhere(rootMod, ownerMod, typeDecl, callSpan, visitedFns, visitedTypes, out)
							}
						}
					}
				}
				if res.Sig != nil && !res.Sig.IsBuiltin && res.Sig.Decl != nil {
					if fnMod := c.prog.ModuleByPath[res.Sig.Module]; fnMod != nil {
						c.collectConstRefsFromFn(rootMod, fnMod, res.Sig, callSpan, visitedFns, visitedTypes, out)
					}
				}
			case CallFn, CallMethod:
				if res.Sig != nil && !res.Sig.IsBuiltin && res.Sig.Decl != nil {
					if fnMod := c.prog.ModuleByPath[res.Sig.Module]; fnMod != nil {
						c.collectConstRefsFromFn(rootMod, fnMod, res.Sig, callSpan, visitedFns, visitedTypes, out)
					}
				}
			case CallInterfaceMethod:
				if res.Sig != nil && !res.Sig.IsBuiltin && res.Sig.Decl != nil && res.Sig.Decl.Body != nil {
					if fnMod := c.prog.ModuleByPath[res.Sig.Module]; fnMod != nil {
						c.collectConstRefsFromFn(rootMod, fnMod, res.Sig, callSpan, visitedFns, visitedTypes, out)
					}
					if ifaceDecl := c.prog.LookupType(res.Module, res.ReceiverType); ifaceDecl != nil {
						if ifaceMod := c.prog.ModuleByPath[ifaceDecl.Module]; ifaceMod != nil {
							for _, im := range ifaceDecl.Methods {
								if im != nil && !im.IsBuiltin && im.Name == res.Name && im.Decl != nil {
									c.collectConstRefsFromFn(rootMod, ifaceMod, im, callSpan, visitedFns, visitedTypes, out)
								}
							}
						}
					}
				} else {
					if res.Sig != nil && !res.Sig.IsBuiltin && res.Sig.Decl != nil {
						if ifaceMod := c.prog.ModuleByPath[res.Sig.Module]; ifaceMod != nil {
							c.collectConstRefsFromFn(rootMod, ifaceMod, res.Sig, callSpan, visitedFns, visitedTypes, out)
						}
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
						implMod := c.prog.ModuleByPath[rec.Module]
						if implMod == nil {
							continue
						}
						for _, meth := range rec.Methods {
							if meth != nil && !meth.IsBuiltin && meth.Name == res.Name && meth.Decl != nil {
								c.collectConstRefsFromFn(rootMod, implMod, meth, callSpan, visitedFns, visitedTypes, out)
							}
						}
					}
				}
			}
		} else {
			c.collectConstRefsWithScope(rootMod, mod, e.Callee, shadowed, visitedFns, visitedTypes, overrideSpan, out)
		}
		for _, a := range e.Args {
			if a != nil {
				c.collectConstRefsWithScope(rootMod, mod, a.Value, shadowed, visitedFns, visitedTypes, overrideSpan, out)
			}
		}
	case *cst.AwaitExpr:
		c.collectConstRefsWithScope(rootMod, mod, e.X, shadowed, visitedFns, visitedTypes, overrideSpan, out)
	case *cst.TryExpr:
		c.collectConstRefsWithScope(rootMod, mod, e.X, shadowed, visitedFns, visitedTypes, overrideSpan, out)
	case *cst.IndexExpr:
		c.collectConstRefsWithScope(rootMod, mod, e.X, shadowed, visitedFns, visitedTypes, overrideSpan, out)
		c.collectConstRefsWithScope(rootMod, mod, e.Index, shadowed, visitedFns, visitedTypes, overrideSpan, out)
	case *cst.BlockExpr:
		local := append([]string(nil), shadowed...)
		for _, st := range e.Stmts {
			if st == nil {
				continue
			}
			switch s := st.(type) {
			case *cst.LetStmt:
				c.collectConstRefsWithScope(rootMod, mod, s.Value, local, visitedFns, visitedTypes, overrideSpan, out)
				collectPatternBindingNames(s.Pattern, &local)
			case *cst.AssignStmt:
				c.collectConstRefsWithScope(rootMod, mod, s.Target, local, visitedFns, visitedTypes, overrideSpan, out)
				c.collectConstRefsWithScope(rootMod, mod, s.Value, local, visitedFns, visitedTypes, overrideSpan, out)
			case *cst.ReturnStmt:
				c.collectConstRefsWithScope(rootMod, mod, s.Value, local, visitedFns, visitedTypes, overrideSpan, out)
			case *cst.WhileStmt:
				c.collectConstRefsWithScope(rootMod, mod, s.Cond, local, visitedFns, visitedTypes, overrideSpan, out)
				for _, cl := range s.Contracts {
					if cl != nil && cl.Expr != nil {
						c.collectConstRefsWithScope(rootMod, mod, cl.Expr, local, visitedFns, visitedTypes, overrideSpan, out)
					}
				}
				c.collectConstRefsWithScope(rootMod, mod, s.Body, local, visitedFns, visitedTypes, overrideSpan, out)
			case *cst.ForStmt:
				c.collectConstRefsWithScope(rootMod, mod, s.Iter, local, visitedFns, visitedTypes, overrideSpan, out)
				bodyScope := append(append([]string(nil), local...), s.Var)
				for _, cl := range s.Contracts {
					if cl != nil && cl.Expr != nil {
						c.collectConstRefsWithScope(rootMod, mod, cl.Expr, bodyScope, visitedFns, visitedTypes, overrideSpan, out)
					}
				}
				c.collectConstRefsWithScope(rootMod, mod, s.Body, bodyScope, visitedFns, visitedTypes, overrideSpan, out)
			case *cst.AssertStmt:
				c.collectConstRefsWithScope(rootMod, mod, s.Expr, local, visitedFns, visitedTypes, overrideSpan, out)
			case *cst.ExprStmt:
				c.collectConstRefsWithScope(rootMod, mod, s.Expr, local, visitedFns, visitedTypes, overrideSpan, out)
			}
		}
	case *cst.IfExpr:
		c.collectConstRefsWithScope(rootMod, mod, e.Cond, shadowed, visitedFns, visitedTypes, overrideSpan, out)
		c.collectConstRefsWithScope(rootMod, mod, e.Then, shadowed, visitedFns, visitedTypes, overrideSpan, out)
		c.collectConstRefsWithScope(rootMod, mod, e.Else, shadowed, visitedFns, visitedTypes, overrideSpan, out)
	case *cst.MatchExpr:
		c.collectConstRefsWithScope(rootMod, mod, e.Scrutinee, shadowed, visitedFns, visitedTypes, overrideSpan, out)
		for _, arm := range e.Arms {
			if arm == nil {
				continue
			}
			armScope := append([]string(nil), shadowed...)
			for _, pat := range arm.Patterns {
				collectPatternBindingNames(pat, &armScope)
			}
			c.collectConstRefsWithScope(rootMod, mod, arm.Body, armScope, visitedFns, visitedTypes, overrideSpan, out)
		}
	case *cst.WithExpr:
		for _, b := range e.Bindings {
			if b != nil {
				c.collectConstRefsWithScope(rootMod, mod, b.Handler, shadowed, visitedFns, visitedTypes, overrideSpan, out)
			}
		}
		c.collectConstRefsWithScope(rootMod, mod, e.Body, shadowed, visitedFns, visitedTypes, overrideSpan, out)
	case *cst.TaskScopeExpr:
		c.collectConstRefsWithScope(rootMod, mod, e.Body, shadowed, visitedFns, visitedTypes, overrideSpan, out)
	case *cst.SpawnExpr:
		c.collectConstRefsWithScope(rootMod, mod, e.Body, shadowed, visitedFns, visitedTypes, overrideSpan, out)
	case *cst.ClosureExpr:
		clScope := append([]string(nil), shadowed...)
		for _, p := range e.Params {
			if p != nil && p.Name != "" && p.Name != "_" {
				clScope = append(clScope, p.Name)
			}
		}
		c.collectConstRefsWithScope(rootMod, mod, e.Body, clScope, visitedFns, visitedTypes, overrideSpan, out)
	case *cst.ReturnExpr:
		c.collectConstRefsWithScope(rootMod, mod, e.Value, shadowed, visitedFns, visitedTypes, overrideSpan, out)
	case *cst.QuantifierExpr:
		c.collectConstRefsWithScope(rootMod, mod, e.Domain, shadowed, visitedFns, visitedTypes, overrideSpan, out)
		qScope := append(append([]string(nil), shadowed...), e.Var)
		c.collectConstRefsWithScope(rootMod, mod, e.Body, qScope, visitedFns, visitedTypes, overrideSpan, out)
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
