package spec

import (
	"cmp"
	"slices"
	"strings"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/sir"
)

// Extract builds a deterministic, protocol-neutral SpecGraph from a semantically
// checked SIR Program and enforces @sensitive public-boundary rules (SHR-DOC-SENS-001).
func Extract(prog *sir.Program, opts ExtractOptions) (*SpecGraph, []cst.Diagnostic) {
	graph := &SpecGraph{
		Schema:  SchemaVersion,
		Modules: []ModuleSpec{},
		EffectGraph: EffectGraphSpec{
			CallEdges:   []EffectCallEdge{},
			WiringEdges: []EffectWiringEdge{},
		},
	}

	if prog == nil {
		return graph, nil
	}

	graph.Package = extractPackageInfo(prog)

	// Collect @sensitive boundary diagnostics already produced by sir.CheckFiles
	// to avoid double-reporting; fall back to running CheckSensitiveBoundaries
	// only if prog was not produced via CheckFiles.
	var diags []cst.Diagnostic
	if prog.HasSensitiveChecked() {
		for _, d := range prog.Diagnostics {
			if d.Code == DiagCodeSensitiveLeak {
				diags = append(diags, d)
			}
		}
	} else {
		diags = CheckSensitiveBoundaries(prog)
	}
	graph.Diagnostics = diags

	// Select and deterministically sort modules by module path.
	selectedMods := selectModules(prog, opts)
	selectedModSet := make(map[string]bool, len(selectedMods))
	for _, mod := range selectedMods {
		selectedModSet[mod.Path] = true
	}

	var callEdges []EffectCallEdge
	for _, mod := range selectedMods {
		ms, modEdges := extractModuleSpec(prog, mod, opts)
		graph.Modules = append(graph.Modules, ms)
		callEdges = append(callEdges, modEdges...)
	}

	graph.EffectGraph.CallEdges = sortAndDedupCallEdges(callEdges)
	graph.EffectGraph.WiringEdges = extractWiringEdges(prog, selectedModSet, opts)

	return graph, diags
}

func extractPackageInfo(prog *sir.Program) PackageInfo {
	if prog == nil || prog.Manifest == nil {
		return PackageInfo{}
	}
	m := prog.Manifest
	canonName := m.CanonicalName
	if canonName == "" && m.PackageName != "" {
		canonName = sir.CanonicalPackageNamespace(m.PackageName)
	}
	info := PackageInfo{
		Name:          m.PackageName,
		CanonicalName: canonName,
		Version:       m.Version,
		Edition:       m.Edition,
		Layered:       m.Layered,
	}
	if m.Layered && len(m.Layers) > 0 {
		info.Layers = make([]LayerSpec, 0, len(m.Layers))
		for _, rule := range m.Layers {
			if rule == nil {
				continue
			}
			paths := slices.Clone(rule.Paths)
			if paths == nil {
				paths = []string{}
			}
			info.Layers = append(info.Layers, LayerSpec{
				Name:             rule.Name,
				Paths:            paths,
				DependsOn:        slices.Clone(rule.DependsOn),
				AllowStd:         slices.Clone(rule.AllowStd),
				AllowDeps:        slices.Clone(rule.AllowDeps),
				AllowEffects:     slices.Clone(rule.AllowEffects),
				AllowEffectDecls: rule.AllowEffectDecls,
				AllowActors:      rule.AllowActors,
				AllowMain:        rule.AllowMain,
				PublicBoundary:   rule.PublicBoundary,
			})
		}
	}
	if len(m.Deps) > 0 {
		pkgByCanon := make(map[string]*sir.PackageRecord, len(prog.Packages))
		for _, rec := range prog.Packages {
			if rec != nil && rec.CanonicalName != "" {
				pkgByCanon[rec.CanonicalName] = rec
			}
		}
		var rootDepAliases map[string]string
		if rootRec := pkgByCanon[canonName]; rootRec != nil {
			rootDepAliases = rootRec.DepAliases
		}
		deps := slices.Clone(m.Deps)
		slices.SortFunc(deps, func(a, b sir.DepSpec) int {
			return cmp.Compare(a.Alias, b.Alias)
		})
		info.Dependencies = make([]DependencySpec, 0, len(deps))
		for _, d := range deps {
			depCanon := d.ExpectedCanonicalName()
			if resolvedCanon, ok := rootDepAliases[d.Alias]; ok && resolvedCanon != "" {
				depCanon = resolvedCanon
			}
			target := d.Path
			if d.Source == "git" {
				target = d.Git
			}
			rev := d.Rev
			var contentHash string
			if rec := pkgByCanon[depCanon]; rec != nil {
				if rec.Rev != "" {
					rev = rec.Rev
				}
				contentHash = rec.ContentHash
			}
			info.Dependencies = append(info.Dependencies, DependencySpec{
				Alias:         d.Alias,
				CanonicalName: depCanon,
				Source:        d.Source,
				Target:        target,
				Subdir:        d.Subdir,
				Rev:           rev,
				ContentHash:   contentHash,
			})
		}
	}
	return info
}

func selectModules(prog *sir.Program, opts ExtractOptions) []*sir.Module {
	var out []*sir.Module
	seen := make(map[string]bool)

	for _, mod := range prog.Modules {
		if mod == nil || seen[mod.Path] {
			continue
		}
		if mod.IsTestFile && !opts.IncludeTests {
			continue
		}
		if mod.IsExternal && !opts.IncludeExternal {
			continue
		}
		seen[mod.Path] = true
		out = append(out, mod)
	}

	if opts.IncludeStd {
		for _, stdMod := range sir.BuiltinStdModules() {
			if stdMod == nil || seen[stdMod.Path] {
				continue
			}
			if existing := prog.CanonicalModule(stdMod.Path); existing != nil {
				seen[existing.Path] = true
				out = append(out, existing)
			}
		}
	}

	slices.SortFunc(out, func(a, b *sir.Module) int {
		return cmp.Compare(a.Path, b.Path)
	})
	return out
}

type moduleDeclIndex struct {
	structs    map[string]*cst.StructDecl
	enums      map[string]*cst.EnumDecl
	types      map[string]*cst.TypeDecl
	consts     map[string]*cst.ConstDecl
	effects    map[string]*cst.EffectDecl
	interfaces map[string]*cst.InterfaceDecl
	actors     map[string]*cst.ActorDecl
}

func indexModuleDecls(file *cst.File) *moduleDeclIndex {
	idx := &moduleDeclIndex{
		structs:    make(map[string]*cst.StructDecl),
		enums:      make(map[string]*cst.EnumDecl),
		types:      make(map[string]*cst.TypeDecl),
		consts:     make(map[string]*cst.ConstDecl),
		effects:    make(map[string]*cst.EffectDecl),
		interfaces: make(map[string]*cst.InterfaceDecl),
		actors:     make(map[string]*cst.ActorDecl),
	}
	if file == nil {
		return idx
	}
	for _, decl := range file.Decls {
		switch d := decl.(type) {
		case *cst.StructDecl:
			idx.structs[d.Name] = d
		case *cst.EnumDecl:
			idx.enums[d.Name] = d
		case *cst.TypeDecl:
			idx.types[d.Name] = d
		case *cst.ConstDecl:
			idx.consts[d.Name] = d
		case *cst.EffectDecl:
			idx.effects[d.Name] = d
		case *cst.InterfaceDecl:
			idx.interfaces[d.Name] = d
		case *cst.ActorDecl:
			idx.actors[d.Name] = d
		}
	}
	return idx
}

func extractModuleSpec(prog *sir.Program, mod *sir.Module, opts ExtractOptions) (ModuleSpec, []EffectCallEdge) {
	ms := ModuleSpec{
		Path:           mod.Path,
		Package:        mod.Package,
		Layer:          mod.Layer,
		PublicBoundary: mod.PublicBoundary,
		File:           mod.FilePath,
	}
	if mod.File != nil && mod.File.Module != nil {
		ms.Doc, ms.Why = extractDocWhy(mod.File.Module.Attrs)
	}

	idx := indexModuleDecls(mod.File)
	var edges []EffectCallEdge

	for _, typeName := range mod.TypeOrder {
		td := mod.Types[typeName]
		if td == nil {
			continue
		}
		if !td.Pub && !opts.IncludePrivate {
			continue
		}

		switch td.Kind {
		case sir.SymStruct:
			ts, mEdges := extractStructSpec(prog, mod, td, idx.structs[td.Name], opts)
			ms.Types = append(ms.Types, ts)
			edges = append(edges, mEdges...)

		case sir.SymEnum:
			ts, mEdges := extractEnumSpec(prog, mod, td, idx.enums[td.Name], opts)
			ms.Types = append(ms.Types, ts)
			edges = append(edges, mEdges...)

		case sir.SymTypeWrapper:
			ts, mEdges := extractTypeWrapperSpec(prog, mod, td, idx.types[td.Name], opts)
			ms.Types = append(ms.Types, ts)
			edges = append(edges, mEdges...)

		case sir.SymInterface:
			is := extractInterfaceSpec(prog, mod, td, idx.interfaces[td.Name])
			ms.Interfaces = append(ms.Interfaces, is)

		case sir.SymEffect:
			es, eEdges := extractEffectSpec(prog, mod, td, idx.effects[td.Name])
			ms.Effects = append(ms.Effects, es)
			edges = append(edges, eEdges...)

		case sir.SymActor:
			as, aEdges := extractActorSpec(prog, mod, td, idx.actors[td.Name], opts)
			ms.Actors = append(ms.Actors, as)
			edges = append(edges, aEdges...)
		}
	}

	for _, constName := range mod.ConstOrder {
		cd := idx.consts[constName]
		if cd == nil {
			continue
		}
		if !cd.Pub && !opts.IncludePrivate {
			continue
		}
		ct := mod.Consts[constName]
		doc, why := extractDocWhy(cd.Attrs)
		cs := ConstSpec{
			Name: constName,
			Type: formatTypeName(ct),
			Doc:  doc,
			Why:  why,
		}
		if ContainsSensitive(prog, ct) || exprReferencesSensitive(prog, mod, cd.Value, nil, nil) {
			cs.Value = RedactedSensitiveExpr
			cs.Redacted = true
		} else {
			cs.Value = formatExprCanonical(cd.Value)
		}
		ms.Consts = append(ms.Consts, cs)
	}

	for _, fnName := range mod.FnOrder {
		sig := mod.Fns[fnName]
		if sig == nil || sig.IsBuiltin {
			continue
		}
		if sig.IsTest && !opts.IncludeTests {
			continue
		}
		if !sig.Pub && !opts.IncludePrivate {
			continue
		}
		fs := extractFnSpec(prog, mod, sig)
		ms.Functions = append(ms.Functions, fs)
		edges = append(edges, collectFnEffectEdges(mod.Path, fs.Name, sig.Effects)...)
	}

	for _, imp := range mod.Impls {
		if imp == nil {
			continue
		}
		if imp.IsTestFile && !opts.IncludeTests {
			continue
		}
		ms.Impls = append(ms.Impls, extractImplSpec(prog, mod, imp))
	}

	return ms, edges
}

func extractStructSpec(prog *sir.Program, mod *sir.Module, td *sir.TypeDeclInfo, decl *cst.StructDecl, opts ExtractOptions) (TypeSpec, []EffectCallEdge) {
	ts := TypeSpec{
		Name:       td.Name,
		Kind:       "struct",
		Sensitive:  td.Sensitive,
		TypeParams: extractTypeParams(td.TypeParams),
	}
	fieldDeclByName := make(map[string]*cst.FieldDecl)
	if decl != nil {
		ts.Doc, ts.Why = extractDocWhy(decl.Attrs)
		for _, fd := range decl.Fields {
			if fd != nil {
				fieldDeclByName[fd.Name] = fd
			}
		}
	}

	if td.Sensitive {
		ts.Redacted = true
		ts.OmittedPrivateCount = len(td.Fields)
	} else {
		for _, f := range td.Fields {
			if f == nil {
				continue
			}
			if !f.Pub {
				ts.OmittedPrivateCount++
				continue
			}
			var doc, why string
			if fd := fieldDeclByName[f.Name]; fd != nil {
				doc, why = extractDocWhy(fd.Attrs)
			}
			ts.Fields = append(ts.Fields, FieldSpec{
				Name:      f.Name,
				Type:      formatTypeName(f.Type),
				Doc:       doc,
				Why:       why,
				Sensitive: f.Sensitive,
			})
		}
	}

	var edges []EffectCallEdge
	for _, m := range td.Methods {
		if m == nil || m.IsBuiltin {
			continue
		}
		if !m.Pub && !opts.IncludePrivate {
			continue
		}
		fs := extractFnSpec(prog, mod, m)
		ts.Methods = append(ts.Methods, fs)
		edges = append(edges, collectFnEffectEdges(mod.Path, td.Name+"."+fs.Name, m.Effects)...)
	}

	return ts, edges
}

func extractEnumSpec(prog *sir.Program, mod *sir.Module, td *sir.TypeDeclInfo, decl *cst.EnumDecl, opts ExtractOptions) (TypeSpec, []EffectCallEdge) {
	ts := TypeSpec{
		Name:       td.Name,
		Kind:       "enum",
		Sensitive:  td.Sensitive,
		TypeParams: extractTypeParams(td.TypeParams),
	}
	variantDeclByName := make(map[string]*cst.VariantDecl)
	if decl != nil {
		ts.Doc, ts.Why = extractDocWhy(decl.Attrs)
		for _, vd := range decl.Variants {
			if vd != nil {
				variantDeclByName[vd.Name] = vd
			}
		}
	}

	if td.Sensitive {
		ts.Redacted = true
	} else {
		for _, vr := range td.Variants {
			if vr == nil {
				continue
			}
			var payload []string
			for _, pt := range vr.Payload {
				payload = append(payload, formatTypeName(pt))
			}
			var doc, why string
			if vd := variantDeclByName[vr.Name]; vd != nil {
				doc, why = extractDocWhy(vd.Attrs)
			}
			ts.Variants = append(ts.Variants, VariantSpec{
				Name:    vr.Name,
				Payload: payload,
				Doc:     doc,
				Why:     why,
			})
		}
	}

	var edges []EffectCallEdge
	for _, m := range td.Methods {
		if m == nil || m.IsBuiltin {
			continue
		}
		if !m.Pub && !opts.IncludePrivate {
			continue
		}
		fs := extractFnSpec(prog, mod, m)
		ts.Methods = append(ts.Methods, fs)
		edges = append(edges, collectFnEffectEdges(mod.Path, td.Name+"."+fs.Name, m.Effects)...)
	}

	return ts, edges
}

func extractTypeWrapperSpec(prog *sir.Program, mod *sir.Module, td *sir.TypeDeclInfo, decl *cst.TypeDecl, opts ExtractOptions) (TypeSpec, []EffectCallEdge) {
	ts := TypeSpec{
		Name:       td.Name,
		Kind:       "type",
		Sensitive:  td.Sensitive,
		TypeParams: extractTypeParams(td.TypeParams),
	}
	if decl != nil {
		ts.Doc, ts.Why = extractDocWhy(decl.Attrs)
	}

	if td.Sensitive {
		ts.Redacted = true
		ts.InnerType = RedactedSensitiveExpr
		if decl != nil && decl.Where != nil {
			ts.Where = &ContractClauseSpec{
				Kind:     "where",
				Expr:     RedactedSensitiveExpr,
				Redacted: true,
			}
		}
	} else {
		ts.InnerType = formatTypeName(td.InnerType)
		if decl != nil && decl.Where != nil {
			paramTypes := map[string]sir.Type{"value": td.InnerType}
			clause := extractContractClause(prog, mod, "where", decl.Where, nil, paramTypes)
			ts.Where = &clause
		}
	}

	var edges []EffectCallEdge
	for _, m := range td.Methods {
		if m == nil || m.IsBuiltin {
			continue
		}
		if !m.Pub && !opts.IncludePrivate {
			continue
		}
		fs := extractFnSpec(prog, mod, m)
		ts.Methods = append(ts.Methods, fs)
		edges = append(edges, collectFnEffectEdges(mod.Path, td.Name+"."+fs.Name, m.Effects)...)
	}

	return ts, edges
}

func extractInterfaceSpec(prog *sir.Program, mod *sir.Module, td *sir.TypeDeclInfo, decl *cst.InterfaceDecl) InterfaceSpec {
	is := InterfaceSpec{
		Name:       td.Name,
		TypeParams: extractTypeParams(td.TypeParams),
	}
	if decl != nil {
		is.Doc, is.Why = extractDocWhy(decl.Attrs)
	}
	for _, m := range td.Methods {
		if m == nil {
			continue
		}
		is.Methods = append(is.Methods, extractFnSpec(prog, mod, m))
	}
	return is
}

func extractEffectSpec(prog *sir.Program, mod *sir.Module, td *sir.TypeDeclInfo, decl *cst.EffectDecl) (EffectSpec, []EffectCallEdge) {
	es := EffectSpec{
		Name:   td.Name,
		Sealed: td.Sealed,
	}
	if decl != nil {
		es.Doc, es.Why = extractDocWhy(decl.Attrs)
	}
	var edges []EffectCallEdge
	for _, op := range td.Ops {
		if op == nil {
			continue
		}
		fs := extractFnSpec(prog, mod, op)
		es.Ops = append(es.Ops, fs)
		edges = append(edges, collectFnEffectEdges(mod.Path, td.Name+"."+fs.Name, op.Effects)...)
	}
	return es, edges
}

func extractActorSpec(prog *sir.Program, mod *sir.Module, td *sir.TypeDeclInfo, decl *cst.ActorDecl, opts ExtractOptions) (ActorSpec, []EffectCallEdge) {
	as := ActorSpec{
		Name:       td.Name,
		TypeParams: extractTypeParams(td.TypeParams),
	}

	actorSelfType := &sir.NamedType{
		Module: mod.Path,
		Name:   td.Name,
		Kind:   sir.SymActor,
	}
	for _, tp := range td.TypeParams {
		if tp != nil && !tp.IsEffectRow {
			actorSelfType.Args = append(actorSelfType.Args, &sir.TypeParamType{Name: tp.Name, Bounds: tp.Bounds})
		}
	}

	ctorParamTypes := make(map[string]sir.Type)
	for _, cp := range td.CtorParams {
		if cp == nil {
			continue
		}
		ctorParamTypes[cp.Name] = cp.Type
		as.CtorParams = append(as.CtorParams, ParamSpec{
			Name:    cp.Name,
			Type:    formatTypeName(cp.Type),
			Mutable: cp.Mutable,
		})
	}

	stateDeclByName := make(map[string]*cst.StateDecl)
	if decl != nil {
		as.Doc, as.Why = extractDocWhy(decl.Attrs)
		for _, sd := range decl.States {
			if sd != nil {
				stateDeclByName[sd.Name] = sd
			}
		}
		for _, req := range decl.Requires {
			if req != nil {
				as.CtorRequires = append(as.CtorRequires,
					extractContractClause(prog, mod, req.Kind.String(), req.Expr, actorSelfType, ctorParamTypes))
			}
		}
		for _, inv := range decl.Invariants {
			if inv != nil {
				as.Invariants = append(as.Invariants,
					extractContractClause(prog, mod, inv.Kind.String(), inv.Expr, actorSelfType, ctorParamTypes))
			}
		}
	}

	for _, st := range td.States {
		if st == nil {
			continue
		}
		if st.Sensitive || ContainsSensitive(prog, st.Type) {
			as.States = append(as.States, StateSpec{
				Name:      RedactedSensitiveExpr,
				Type:      RedactedSensitiveExpr,
				Sensitive: true,
				Redacted:  true,
			})
			continue
		}
		var doc, why string
		if sd := stateDeclByName[st.Name]; sd != nil {
			doc, why = extractDocWhy(sd.Attrs)
		}
		as.States = append(as.States, StateSpec{
			Name: st.Name,
			Type: formatTypeName(st.Type),
			Doc:  doc,
			Why:  why,
		})
	}

	var edges []EffectCallEdge
	for _, m := range td.Methods {
		if m == nil || m.IsBuiltin {
			continue
		}
		if !m.Pub && !opts.IncludePrivate {
			continue
		}
		fs := extractFnSpec(prog, mod, m)
		as.Methods = append(as.Methods, fs)
		edges = append(edges, collectFnEffectEdges(mod.Path, td.Name+"."+fs.Name, m.Effects)...)
	}

	return as, edges
}

func extractFnSpec(prog *sir.Program, mod *sir.Module, sig *sir.FnSig) FunctionSpec {
	fs := FunctionSpec{
		Name:         sig.Name,
		ReceiverType: sig.ReceiverType,
		HasSelf:      sig.HasSelf,
		SelfMutable:  sig.SelfMutable,
		TypeParams:   extractTypeParams(sig.TypeParams),
		Return:       formatTypeName(sig.Return),
		Exclusive:    sig.IsExclusive,
		Idempotent:   sig.IsIdempotent,
	}

	var selfType sir.Type
	paramTypes := make(map[string]sir.Type)
	for _, p := range sig.Params {
		if p == nil {
			continue
		}
		ps := ParamSpec{
			Name:    p.Name,
			IsSelf:  p.IsSelf,
			Mutable: p.Mutable,
		}
		if p.Type != nil {
			ps.Type = formatTypeName(p.Type)
			if p.IsSelf {
				selfType = p.Type
				paramTypes["self"] = p.Type
			} else {
				paramTypes[p.Name] = p.Type
			}
		}
		fs.Params = append(fs.Params, ps)
	}
	if sig.Return != nil {
		paramTypes["result"] = sig.Return
	}
	// If this is an actor method, include actor ctor params in scope for contract redaction checks.
	if prog != nil {
		var owner *sir.TypeDeclInfo
		if nt, ok := sir.Prune(selfType).(*sir.NamedType); ok && nt != nil {
			owner = prog.LookupType(nt.Module, nt.Name)
		}
		if owner == nil && sig.ReceiverType != "" {
			owner = prog.LookupType(sig.Module, sig.ReceiverType)
		}
		if owner != nil && owner.Kind == sir.SymActor {
			for _, cp := range owner.CtorParams {
				if cp != nil {
					if _, exists := paramTypes[cp.Name]; !exists {
						paramTypes[cp.Name] = cp.Type
					}
				}
			}
		}
	}

	if sig.Effects != nil && len(sig.Effects.Atoms) > 0 {
		for _, atom := range sig.Effects.Atoms {
			fs.Effects = append(fs.Effects, atom.String())
		}
	}

	if sig.Decl != nil {
		fs.Doc, fs.Why = extractDocWhy(sig.Decl.Attrs)
		for _, c := range sig.Decl.Contracts {
			if c == nil {
				continue
			}
			clause := extractContractClause(prog, mod, c.Kind.String(), c.Expr, selfType, paramTypes)
			switch c.Kind {
			case cst.ClauseRequires:
				fs.Requires = append(fs.Requires, clause)
			case cst.ClauseEnsures:
				fs.Ensures = append(fs.Ensures, clause)
			}
		}
	}

	return fs
}

func extractImplSpec(prog *sir.Program, mod *sir.Module, imp *sir.ImplRecord) ImplSpec {
	is := ImplSpec{
		Target:  formatTypeName(imp.Target),
		ForType: formatTypeName(imp.ForType),
	}
	if imp.BackgroundEffects != nil && len(imp.BackgroundEffects.Atoms) > 0 {
		for _, atom := range imp.BackgroundEffects.Atoms {
			is.BackgroundEffects = append(is.BackgroundEffects, atom.String())
		}
	}
	if imp.Decl != nil {
		is.Doc, is.Why = extractDocWhy(imp.Decl.Attrs)
	}
	for _, m := range imp.Methods {
		if m != nil {
			is.Methods = append(is.Methods, m.Name)
			is.MethodSpecs = append(is.MethodSpecs, extractFnSpec(prog, mod, m))
		}
	}
	return is
}

func extractTypeParams(tps []*sir.TypeParamInfo) []TypeParamSpec {
	if len(tps) == 0 {
		return nil
	}
	out := make([]TypeParamSpec, 0, len(tps))
	for _, tp := range tps {
		if tp == nil {
			continue
		}
		spec := TypeParamSpec{
			Name:        tp.Name,
			IsEffectRow: tp.IsEffectRow,
		}
		for _, b := range tp.Bounds {
			if b != nil {
				spec.Bounds = append(spec.Bounds, b.String())
			}
		}
		out = append(out, spec)
	}
	return out
}

// -----------------------------------------------------------------------------
// Contract Formatting & Sensitive Contract Redaction
// -----------------------------------------------------------------------------

func extractContractClause(prog *sir.Program, mod *sir.Module, kind string, expr cst.Expr, selfType sir.Type, paramTypes map[string]sir.Type) ContractClauseSpec {
	if exprReferencesSensitive(prog, mod, expr, selfType, paramTypes) {
		return ContractClauseSpec{
			Kind:     kind,
			Expr:     RedactedSensitiveExpr,
			Redacted: true,
		}
	}
	return ContractClauseSpec{
		Kind: kind,
		Expr: formatExprCanonical(expr),
	}
}

// exprReferencesSensitive reports whether a contract clause AST accesses any
// @sensitive field, calls `.value()` on a @sensitive wrapper, or interpolates
// sensitive data.
func exprReferencesSensitive(prog *sir.Program, mod *sir.Module, expr cst.Expr, selfType sir.Type, paramTypes map[string]sir.Type) bool {
	if expr == nil {
		return false
	}
	switch e := expr.(type) {
	case *cst.ParenExpr:
		return exprReferencesSensitive(prog, mod, e.Inner, selfType, paramTypes)
	case *cst.UnaryExpr:
		return exprReferencesSensitive(prog, mod, e.Operand, selfType, paramTypes)
	case *cst.BinaryExpr:
		return exprReferencesSensitive(prog, mod, e.Left, selfType, paramTypes) ||
			exprReferencesSensitive(prog, mod, e.Right, selfType, paramTypes)
	case *cst.RangeExpr:
		return exprReferencesSensitive(prog, mod, e.Start, selfType, paramTypes) ||
			exprReferencesSensitive(prog, mod, e.End, selfType, paramTypes)
	case *cst.FieldExpr:
		if sir.IsSensitiveFieldAccess(prog, e, selfType, paramTypes) {
			return true
		}
		return exprReferencesSensitive(prog, mod, e.X, selfType, paramTypes)
	case *cst.CallExpr:
		if sir.IsSensitiveValueCall(prog, e, selfType, paramTypes) {
			return true
		}
		if exprReferencesSensitive(prog, mod, e.Callee, selfType, paramTypes) {
			return true
		}
		for _, arg := range e.Args {
			if arg != nil && exprReferencesSensitive(prog, mod, arg.Value, selfType, paramTypes) {
				return true
			}
		}
		return false
	case *cst.StringLit:
		if e.Multiline {
			return false
		}
		for _, path := range sir.ExtractInterpPaths(e.Raw) {
			segs := strings.Split(path, ".")
			if sir.InterpPathReferencesSensitive(prog, mod, segs, selfType, paramTypes) {
				return true
			}
		}
		return false
	case *cst.ListLit:
		for _, el := range e.Elements {
			if exprReferencesSensitive(prog, mod, el, selfType, paramTypes) {
				return true
			}
		}
		return false
	case *cst.StructLit:
		for _, f := range e.Fields {
			if f != nil && exprReferencesSensitive(prog, mod, f.Value, selfType, paramTypes) {
				return true
			}
		}
		return false
	case *cst.IndexExpr:
		return exprReferencesSensitive(prog, mod, e.X, selfType, paramTypes) ||
			exprReferencesSensitive(prog, mod, e.Index, selfType, paramTypes)
	case *cst.AwaitExpr:
		return exprReferencesSensitive(prog, mod, e.X, selfType, paramTypes)
	case *cst.TryExpr:
		return exprReferencesSensitive(prog, mod, e.X, selfType, paramTypes)
	case *cst.ReturnExpr:
		return exprReferencesSensitive(prog, mod, e.Value, selfType, paramTypes)
	case *cst.QuantifierExpr:
		return exprReferencesSensitive(prog, mod, e.Domain, selfType, paramTypes) ||
			exprReferencesSensitive(prog, mod, e.Body, selfType, paramTypes)
	case *cst.IfExpr:
		return exprReferencesSensitive(prog, mod, e.Cond, selfType, paramTypes) ||
			blockReferencesSensitive(prog, mod, e.Then, selfType, paramTypes) ||
			exprReferencesSensitive(prog, mod, e.Else, selfType, paramTypes)
	case *cst.MatchExpr:
		if exprReferencesSensitive(prog, mod, e.Scrutinee, selfType, paramTypes) {
			return true
		}
		for _, arm := range e.Arms {
			if arm != nil && exprReferencesSensitive(prog, mod, arm.Body, selfType, paramTypes) {
				return true
			}
		}
		return false
	case *cst.BlockExpr:
		return blockReferencesSensitive(prog, mod, e, selfType, paramTypes)
	case *cst.WithExpr:
		for _, b := range e.Bindings {
			if b != nil && exprReferencesSensitive(prog, mod, b.Handler, selfType, paramTypes) {
				return true
			}
		}
		return blockReferencesSensitive(prog, mod, e.Body, selfType, paramTypes)
	case *cst.TaskScopeExpr:
		return blockReferencesSensitive(prog, mod, e.Body, selfType, paramTypes)
	case *cst.SpawnExpr:
		return blockReferencesSensitive(prog, mod, e.Body, selfType, paramTypes)
	case *cst.ClosureExpr:
		return exprReferencesSensitive(prog, mod, e.Body, selfType, paramTypes)
	default:
		return false
	}
}

func blockReferencesSensitive(prog *sir.Program, mod *sir.Module, block *cst.BlockExpr, selfType sir.Type, paramTypes map[string]sir.Type) bool {
	if block == nil {
		return false
	}
	for _, stmt := range block.Stmts {
		switch s := stmt.(type) {
		case *cst.LetStmt:
			if exprReferencesSensitive(prog, mod, s.Value, selfType, paramTypes) {
				return true
			}
		case *cst.AssignStmt:
			if exprReferencesSensitive(prog, mod, s.Target, selfType, paramTypes) ||
				exprReferencesSensitive(prog, mod, s.Value, selfType, paramTypes) {
				return true
			}
		case *cst.ReturnStmt:
			if exprReferencesSensitive(prog, mod, s.Value, selfType, paramTypes) {
				return true
			}
		case *cst.WhileStmt:
			if exprReferencesSensitive(prog, mod, s.Cond, selfType, paramTypes) ||
				blockReferencesSensitive(prog, mod, s.Body, selfType, paramTypes) {
				return true
			}
		case *cst.ForStmt:
			if exprReferencesSensitive(prog, mod, s.Iter, selfType, paramTypes) ||
				blockReferencesSensitive(prog, mod, s.Body, selfType, paramTypes) {
				return true
			}
		case *cst.AssertStmt:
			if exprReferencesSensitive(prog, mod, s.Expr, selfType, paramTypes) {
				return true
			}
		case *cst.ExprStmt:
			if exprReferencesSensitive(prog, mod, s.Expr, selfType, paramTypes) {
				return true
			}
		}
	}
	return false
}

// formatExprCanonical delegates expression formatting to cst.Format so SpecGraph
// contracts always match Sheer's canonical CST formatter with LF line endings.
func formatExprCanonical(expr cst.Expr) string {
	if expr == nil {
		return ""
	}
	synthetic := &cst.File{
		Decls: []cst.Decl{
			&cst.ConstDecl{
				Name:  "x",
				Type:  &cst.NamedType{Path: []string{"T"}},
				Value: expr,
			},
		},
	}
	formatted := cst.Format(synthetic)
	formatted = strings.TrimPrefix(formatted, "const x: T = ")
	formatted = strings.TrimSuffix(formatted, "\n")
	return normalizeLF(formatted)
}

// -----------------------------------------------------------------------------
// Attribute (@doc / @why) Extraction
// -----------------------------------------------------------------------------

func extractDocWhy(attrs []*cst.Attr) (doc, why string) {
	var docs []string
	var whys []string
	for _, attr := range attrs {
		if attr == nil || len(attr.Args) != 1 {
			continue
		}
		sl, ok := attr.Args[0].(*cst.StringLit)
		if !ok || sl == nil {
			continue
		}
		text := decodeAttrStringLit(sl)
		if text == "" {
			continue
		}
		switch attr.Name {
		case "doc":
			docs = append(docs, text)
		case "why":
			whys = append(whys, text)
		}
	}
	return strings.Join(docs, "\n\n"), strings.Join(whys, "\n\n")
}

func decodeAttrStringLit(s *cst.StringLit) string {
	raw := normalizeLF(s.Raw)
	if s.Multiline {
		raw = strings.TrimPrefix(raw, `"""`)
		raw = strings.TrimSuffix(raw, `"""`)
		return strings.TrimSpace(raw)
	}
	raw = strings.TrimPrefix(raw, `"`)
	raw = strings.TrimSuffix(raw, `"`)
	var b strings.Builder
	b.Grow(len(raw))
	for i := 0; i < len(raw); i++ {
		if raw[i] == '\\' && i+1 < len(raw) {
			i++
			switch raw[i] {
			case 'n':
				b.WriteByte('\n')
			case 'r':
				b.WriteByte('\n')
			case 't':
				b.WriteByte('\t')
			case '"':
				b.WriteByte('"')
			case '\\':
				b.WriteByte('\\')
			case '$':
				b.WriteByte('$')
			default:
				b.WriteByte('\\')
				b.WriteByte(raw[i])
			}
			continue
		}
		b.WriteByte(raw[i])
	}
	return strings.TrimSpace(normalizeLF(b.String()))
}

func normalizeLF(s string) string {
	s = strings.ReplaceAll(s, "\r\n", "\n")
	s = strings.ReplaceAll(s, "\r", "\n")
	return s
}

// -----------------------------------------------------------------------------
// Effect Graph Extraction
// -----------------------------------------------------------------------------

func collectFnEffectEdges(modPath, callable string, row *sir.EffectRow) []EffectCallEdge {
	if row == nil || len(row.Atoms) == 0 {
		return nil
	}
	out := make([]EffectCallEdge, 0, len(row.Atoms))
	for _, atom := range row.Atoms {
		out = append(out, EffectCallEdge{
			FromModule:   modPath,
			FromCallable: callable,
			Effect:       atom.String(),
			Kind:         effectAtomKindString(atom.Kind),
		})
	}
	return out
}

func effectAtomKindString(k sir.EffectAtomKind) string {
	switch k {
	case sir.AtomNamed:
		return "named"
	case sir.AtomSuspends:
		return "suspends"
	case sir.AtomStateful:
		return "stateful"
	case sir.AtomUses:
		return "uses"
	case sir.AtomRowVar:
		return "row_var"
	default:
		return "unknown"
	}
}

func sortAndDedupCallEdges(edges []EffectCallEdge) []EffectCallEdge {
	if len(edges) == 0 {
		return []EffectCallEdge{}
	}
	slices.SortFunc(edges, func(a, b EffectCallEdge) int {
		if c := cmp.Compare(a.FromModule, b.FromModule); c != 0 {
			return c
		}
		if c := cmp.Compare(a.FromCallable, b.FromCallable); c != 0 {
			return c
		}
		if c := cmp.Compare(a.Effect, b.Effect); c != 0 {
			return c
		}
		return cmp.Compare(a.Kind, b.Kind)
	})
	out := make([]EffectCallEdge, 0, len(edges))
	for _, e := range edges {
		if len(out) > 0 && out[len(out)-1] == e {
			continue
		}
		out = append(out, e)
	}
	return out
}

func extractWiringEdges(prog *sir.Program, selectedMods map[string]bool, opts ExtractOptions) []EffectWiringEdge {
	var out []EffectWiringEdge
	for _, we := range prog.WiringEdges {
		if we.IsTestFile && !opts.IncludeTests {
			continue
		}
		if len(selectedMods) > 0 && !selectedMods[we.Module] {
			continue
		}
		eff := we.EffectName
		if we.EffectModule != "" {
			eff = we.EffectModule + "." + we.EffectName
		}
		out = append(out, EffectWiringEdge{
			Module:      we.Module,
			CallerFn:    we.CallerFn,
			Effect:      eff,
			HandlerType: we.HandlerType,
			IsDerived:   we.IsDerived,
			HasWhy:      we.HasWhy,
		})
	}
	if len(out) == 0 {
		return []EffectWiringEdge{}
	}
	slices.SortFunc(out, func(a, b EffectWiringEdge) int {
		if c := cmp.Compare(a.Module, b.Module); c != 0 {
			return c
		}
		if c := cmp.Compare(a.CallerFn, b.CallerFn); c != 0 {
			return c
		}
		if c := cmp.Compare(a.Effect, b.Effect); c != 0 {
			return c
		}
		if c := cmp.Compare(a.HandlerType, b.HandlerType); c != 0 {
			return c
		}
		if a.IsDerived != b.IsDerived {
			if !a.IsDerived {
				return -1
			}
			return 1
		}
		if a.HasWhy != b.HasWhy {
			if !a.HasWhy {
				return -1
			}
			return 1
		}
		return 0
	})
	dedup := make([]EffectWiringEdge, 0, len(out))
	for _, e := range out {
		if len(dedup) > 0 && dedup[len(dedup)-1] == e {
			continue
		}
		dedup = append(dedup, e)
	}
	return dedup
}
