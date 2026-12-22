package sir

import (
	"fmt"
	"maps"
	"slices"
	"strings"

	"github.com/sheerlang/sheer/internal/cst"
)

// checkProgramLayers runs the use-based generic architectural layer gate
// (01_stdlib_and_layers.md §2.3–§2.4) over all production modules across ALL
// loaded packages (root and every external dependency, per Opus M6) using each
// module's own package manifest. All traversal is strictly deterministic over
// AST slices and ordered module tables (zero raw Go map iteration).
func checkProgramLayers(prog *Program) {
	if prog == nil {
		return
	}

	lc := &layerChecker{
		prog:    prog,
		emitted: make(map[string]bool),
	}

	for _, mod := range prog.Modules {
		if mod == nil || mod.IsTestFile || mod.IsEmbeddedStd() {
			continue
		}
		m := mod.Manifest
		if m == nil && !mod.IsExternal {
			m = prog.Manifest
		}
		if m == nil || !m.Layered {
			continue
		}
		rule := m.LayerByName[mod.Layer]
		if rule == nil {
			// SHR-MANIFEST-LAYER was already emitted during Pass 1 classification.
			continue
		}
		lc.manifest = m
		lc.checkModule(mod, rule)
	}
}

type layerChecker struct {
	prog     *Program
	manifest *Manifest
	emitted  map[string]bool
}

func (lc *layerChecker) errorf(mod *Module, span cst.Span, format string, args ...any) {
	msg := fmt.Sprintf(format, args...)
	key := fmt.Sprintf("%s:%d:%d:%s", mod.FilePath, span.Start.Line, span.Start.Column, msg)
	if lc.emitted[key] {
		return
	}
	lc.emitted[key] = true
	lc.prog.Diagnostics = append(lc.prog.Diagnostics, cst.Diagnostic{
		Code:     "SHR-LAYER-VIOLATION",
		Severity: cst.SeverityError,
		File:     mod.FilePath,
		Span:     span,
		Message:  msg,
	})
}

func (lc *layerChecker) checkModule(mod *Module, rule *LayerRule) {
	if mod.File == nil {
		return
	}

	// Build deterministic lookup tables for signatures and impl records in mod.
	sigByDecl := make(map[*cst.FnDecl]*FnSig)
	for _, fnName := range mod.FnOrder {
		if sig := mod.Fns[fnName]; sig != nil && sig.Decl != nil {
			sigByDecl[sig.Decl] = sig
		}
	}
	for _, typeName := range mod.TypeOrder {
		td := mod.Types[typeName]
		if td == nil {
			continue
		}
		for _, m := range td.Methods {
			if m != nil && m.Decl != nil {
				sigByDecl[m.Decl] = m
			}
		}
		for _, op := range td.Ops {
			if op != nil && op.Decl != nil {
				sigByDecl[op.Decl] = op
			}
		}
	}
	implByDecl := make(map[*cst.ImplDecl]*ImplRecord)
	for _, rec := range mod.Impls {
		if rec == nil {
			continue
		}
		if rec.Decl != nil {
			implByDecl[rec.Decl] = rec
		}
		for _, m := range rec.Methods {
			if m != nil && m.Decl != nil {
				sigByDecl[m.Decl] = m
			}
		}
	}

	// Collect inline `@test fn` declarations to exempt their signatures, effects,
	// bodies, and wiring edges from layer restrictions (P2).
	inlineTestDecls := make(map[*cst.FnDecl]bool)
	inlineTestNames := make(map[string]bool)
	for _, decl := range mod.File.Decls {
		if fn, ok := decl.(*cst.FnDecl); ok && fn != nil && hasAttr(fn.Attrs, "test") {
			inlineTestDecls[fn] = true
			inlineTestNames[fn.Name] = true
		}
	}

	// 1. Check explicit `import` declarations.
	for _, imp := range mod.Imports {
		if imp == nil {
			continue
		}
		lc.checkLayerModuleUse(mod, rule, imp.SourceModule, imp.Span)
		if srcMod := lc.prog.CanonicalModule(imp.SourceModule); srcMod != nil {
			if td, ok := srcMod.Types[imp.SourceName]; ok && td != nil {
				if td.Kind == SymEffect {
					lc.checkNamedEffectAllowed(mod, rule, srcMod.Path, td.Name, imp.Span)
				}
				if td.Kind == SymActor && !rule.AllowActors {
					lc.errorf(mod, imp.Span,
						"layer `%s` cannot import actor `%s.%s` (`allow_actors` is false)",
						rule.Name, srcMod.Path, td.Name)
				}
			}
		}
	}

	// 2. Walk every top-level declaration in deterministic source order.
	for _, decl := range mod.File.Decls {
		if decl == nil {
			continue
		}
		switch d := decl.(type) {
		case *cst.EffectDecl:
			if !rule.AllowEffectDecls {
				lc.errorf(mod, d.Span,
					"`effect` declaration `%s` is forbidden in layer `%s` (`allow_effect_decls` is false)",
					d.Name, rule.Name)
			}
			lc.checkNamedEffectAllowed(mod, rule, mod.Path, d.Name, d.Span)
			for _, op := range d.Ops {
				if op == nil {
					continue
				}
				lc.checkFnDeclSignatureAndBody(mod, rule, op, sigByDecl[op], false)
			}

		case *cst.ActorDecl:
			if !rule.AllowActors {
				lc.errorf(mod, d.Span,
					"`actor` declaration `%s` is forbidden in layer `%s` (`allow_actors` is false)",
					d.Name, rule.Name)
			}
			lc.walkTypeParams(mod, rule, d.TypeParams)
			for _, p := range d.Params {
				if p != nil {
					lc.walkTypeExpr(mod, rule, p.Type)
				}
			}
			for _, c := range d.Requires {
				if c != nil {
					lc.walkExpr(mod, rule, nil, c.Expr)
				}
			}
			for _, st := range d.States {
				if st != nil {
					lc.walkTypeExpr(mod, rule, st.Type)
					lc.walkExpr(mod, rule, nil, st.Init)
				}
			}
			for _, c := range d.Invariants {
				if c != nil {
					lc.walkExpr(mod, rule, nil, c.Expr)
				}
			}
			if td := mod.Types[d.Name]; td != nil {
				for _, cp := range td.CtorParams {
					if cp != nil {
						lc.checkSemanticType(mod, rule, nil, cp.Type, d.Span)
					}
				}
				for _, st := range td.States {
					if st != nil {
						lc.checkSemanticType(mod, rule, nil, st.Type, st.Span)
					}
				}
			}
			for _, m := range d.Methods {
				if m != nil {
					lc.checkFnDeclSignatureAndBody(mod, rule, m, sigByDecl[m], true)
				}
			}

		case *cst.FnDecl:
			if inlineTestDecls[d] {
				// P2: Inline `@test fn` in a production file is exempt from layer restrictions.
				continue
			}
			if isPlainFnDecl(d) && d.Name == "main" && d.Pub && !rule.AllowMain {
				lc.errorf(mod, d.Span,
					"`pub fn main()` is forbidden in layer `%s` (`allow_main` is false)", rule.Name)
			}
			lc.checkFnDeclSignatureAndBody(mod, rule, d, sigByDecl[d], true)

		case *cst.StructDecl:
			lc.walkTypeParams(mod, rule, d.TypeParams)
			for _, f := range d.Fields {
				if f != nil {
					lc.walkTypeExpr(mod, rule, f.Type)
				}
			}
			if td := mod.Types[d.Name]; td != nil {
				for _, f := range td.Fields {
					if f != nil {
						lc.checkSemanticType(mod, rule, nil, f.Type, f.Span)
					}
				}
			}

		case *cst.EnumDecl:
			lc.walkTypeParams(mod, rule, d.TypeParams)
			for _, vr := range d.Variants {
				if vr == nil {
					continue
				}
				for _, pt := range vr.Payload {
					lc.walkTypeExpr(mod, rule, pt)
				}
			}
			if td := mod.Types[d.Name]; td != nil {
				for _, vr := range td.Variants {
					if vr == nil {
						continue
					}
					for _, pt := range vr.Payload {
						lc.checkSemanticType(mod, rule, nil, pt, vr.Span)
					}
				}
			}

		case *cst.TypeDecl:
			lc.walkTypeParams(mod, rule, d.TypeParams)
			lc.walkTypeExpr(mod, rule, d.Inner)
			if td := mod.Types[d.Name]; td != nil {
				lc.checkSemanticType(mod, rule, nil, td.InnerType, d.Span)
			}
			if d.Where != nil {
				lc.walkExpr(mod, rule, nil, d.Where)
			}

		case *cst.InterfaceDecl:
			lc.walkTypeParams(mod, rule, d.TypeParams)
			for _, m := range d.Methods {
				if m != nil {
					lc.checkFnDeclSignatureAndBody(mod, rule, m, sigByDecl[m], false)
				}
			}

		case *cst.ConstDecl:
			lc.walkTypeExpr(mod, rule, d.Type)
			if ct, ok := mod.Consts[d.Name]; ok {
				lc.checkSemanticType(mod, rule, nil, ct, d.Span)
			}
			lc.walkExpr(mod, rule, nil, d.Value)

		case *cst.ImplDecl:
			lc.walkTypeExpr(mod, rule, d.Target)
			lc.walkTypeExpr(mod, rule, d.ForType)
			rec := implByDecl[d]
			if rec != nil {
				if rec.Target != nil {
					lc.checkLayerModuleUse(mod, rule, rec.Target.Module, d.Target.NodeSpan())
					if rec.Target.Kind == SymEffect {
						lc.checkNamedEffectAllowed(mod, rule, rec.Target.Module, rec.Target.Name, d.Span)
					}
					lc.checkSemanticType(mod, rule, nil, rec.Target, d.Target.NodeSpan())
				}
				if rec.ForType != nil {
					lc.checkLayerModuleUse(mod, rule, rec.ForType.Module, d.ForType.NodeSpan())
					lc.checkSemanticType(mod, rule, nil, rec.ForType, d.ForType.NodeSpan())
				}
				effSpan := d.Span
				if d.Effects != nil {
					effSpan = d.Effects.Span
				}
				lc.checkEffectRow(mod, rule, nil, rec.BackgroundEffects, effSpan)
			}
			for _, m := range d.Methods {
				if m != nil {
					lc.checkFnDeclSignatureAndBody(mod, rule, m, sigByDecl[m], true)
				}
			}
		}
	}

	// 3. Check HandlerWiringEdges in mod (non-test, non-inline-@test callers) — M4.
	// Catches derived handles and Mode B handles where WithBindingImpls[wb] is nil.
	for _, edge := range lc.prog.WiringEdges {
		if edge.Module != mod.Path || edge.IsTestFile {
			continue
		}
		if inlineTestNames[edge.CallerFn] {
			continue
		}
		lc.checkLayerModuleUse(mod, rule, edge.EffectModule, edge.Span)
		lc.checkNamedEffectAllowed(mod, rule, edge.EffectModule, edge.EffectName, edge.Span)
	}
}

func (lc *layerChecker) checkFnDeclSignatureAndBody(mod *Module, rule *LayerRule, fn *cst.FnDecl, sig *FnSig, walkBody bool) {
	if fn == nil {
		return
	}
	lc.walkTypeParams(mod, rule, fn.TypeParams)
	for _, p := range fn.Params {
		if p != nil {
			lc.walkTypeExpr(mod, rule, p.Type)
		}
	}
	lc.walkTypeExpr(mod, rule, fn.ReturnType)

	if sig != nil {
		for _, tp := range sig.TypeParams {
			if tp == nil {
				continue
			}
			for _, b := range tp.Bounds {
				lc.checkSemanticType(mod, rule, sig, b, fn.Span)
			}
		}
		for i, p := range sig.Params {
			if p == nil {
				continue
			}
			sp := fn.Span
			if i < len(fn.Params) && fn.Params[i] != nil {
				sp = fn.Params[i].Span
			}
			lc.checkSemanticType(mod, rule, sig, p.Type, sp)
		}
		retSpan := fn.Span
		if fn.ReturnType != nil {
			retSpan = fn.ReturnType.NodeSpan()
		}
		lc.checkSemanticType(mod, rule, sig, sig.Return, retSpan)

		effSpan := fn.Span
		if fn.Effects != nil {
			effSpan = fn.Effects.Span
		}
		lc.checkEffectRow(mod, rule, sig, sig.Effects, effSpan)
	}

	for _, c := range fn.Contracts {
		if c != nil {
			lc.walkExpr(mod, rule, sig, c.Expr)
		}
	}
	if walkBody && fn.Body != nil {
		lc.walkBlock(mod, rule, sig, fn.Body)
	}
}

// -----------------------------------------------------------------------------
// Module Use & Effect Policy Helpers
// -----------------------------------------------------------------------------

func (lc *layerChecker) checkLayerRawModuleUse(mod *Module, rule *LayerRule, rawModPath string, span cst.Span) {
	if rawModPath == "" {
		return
	}
	canon, visible, _, _ := lc.prog.ResolveVisibleModulePath(mod, rawModPath)
	if !visible || canon == "" {
		return
	}
	lc.checkLayerModuleUse(mod, rule, canon, span)
}

func (lc *layerChecker) checkLayerModuleUse(mod *Module, rule *LayerRule, targetModPath string, span cst.Span) {
	if targetModPath == "" || targetModPath == mod.Path {
		return
	}
	// Standard library modules: checked directly against allow_std ONLY (P1-1).
	targetMod := lc.prog.CanonicalModule(targetModPath)
	if (targetMod != nil && targetMod.IsEmbeddedStd()) || targetModPath == "std" || strings.HasPrefix(targetModPath, "std.") {
		if !MatchStdPattern(rule.AllowStd, targetModPath) {
			lc.errorf(mod, span,
				"layer `%s` cannot use standard library module `%s` (not permitted by `allow_std`)",
				rule.Name, targetModPath)
		}
		return
	}

	if targetMod == nil {
		return
	}
	if targetMod.IsTestFile {
		// SHR-LAYER-TEST-IMPORT is enforced unconditionally in CheckModuleAccess.
		return
	}

	// Same-package module (works for both root and layered dependency packages per M6):
	// allowed iff same layer or directly listed in depends_on.
	if targetMod.Package == mod.Package && targetMod.IsExternal == mod.IsExternal {
		if targetMod.Layer == "" {
			return
		}
		if targetMod.Layer != rule.Name && !slices.Contains(rule.DependsOn, targetMod.Layer) {
			lc.errorf(mod, span,
				"layer `%s` cannot use module `%s` from layer `%s` (not listed in `depends_on`)",
				rule.Name, targetMod.Path, targetMod.Layer)
		}
		return
	}

	// Cross-package module (P0-7): distinguish direct dependencies (via mod.DepAliases)
	// from transitive dependencies (values received through a direct dependency's API).
	if len(mod.DepAliases) > 0 {
		var matchingAliases []string
		for _, alias := range slices.Sorted(maps.Keys(mod.DepAliases)) {
			if mod.DepAliases[alias] == targetMod.Package {
				matchingAliases = append(matchingAliases, alias)
			}
		}
		if len(matchingAliases) > 0 {
			if slices.Contains(rule.AllowDeps, "*") {
				return
			}
			for _, alias := range matchingAliases {
				if slices.Contains(rule.AllowDeps, alias) {
					return
				}
			}
			lc.errorf(mod, span,
				"layer `%s` cannot use external dependency `%s` (module `%s` not permitted by `allow_deps`)",
				rule.Name, matchingAliases[0], targetMod.Path)
			return
		}
		// Transitive-only external dependency (P0-7): skip allow_deps;
		// rely on allow_effects and allow_actors checks.
		return
	}

	if lc.manifest != nil && len(lc.manifest.Deps) > 0 {
		matchedDirect := false
		for i := range lc.manifest.Deps {
			dep := &lc.manifest.Deps[i]
			if moduleMatchesDep(targetMod, dep) {
				matchedDirect = true
				if slices.Contains(rule.AllowDeps, "*") || slices.Contains(rule.AllowDeps, dep.Alias) {
					return
				}
				lc.errorf(mod, span,
					"layer `%s` cannot use external dependency `%s` (module `%s` not permitted by `allow_deps`)",
					rule.Name, dep.Alias, targetMod.Path)
				return
			}
		}
		if !matchedDirect {
			return
		}
	}

	// In multi-package workspaces where mod's package declares 0 direct deps,
	// any cross-package value is either transitive or already blocked by SHR-PKG-VISIBILITY.
	if len(lc.prog.Packages) > 0 {
		return
	}

	// Legacy unit tests without PackageRecords or [dependencies]:
	// require "*" or matching alias/package prefix in allow_deps.
	if slices.Contains(rule.AllowDeps, "*") {
		return
	}
	for _, allow := range rule.AllowDeps {
		if targetMod.Package == allow || targetMod.Path == allow || strings.HasPrefix(targetMod.Path, allow+".") {
			return
		}
	}
	lc.errorf(mod, span,
		"layer `%s` cannot use external module `%s` (not permitted by `allow_deps`)",
		rule.Name, targetMod.Path)
}

func moduleMatchesDep(targetMod *Module, dep *DepSpec) bool {
	if targetMod == nil || dep == nil {
		return false
	}
	expected := dep.ExpectedCanonicalName()
	if targetMod.Package == expected || targetMod.Path == expected || strings.HasPrefix(targetMod.Path, expected+".") {
		return true
	}
	if targetMod.Package == dep.Alias || targetMod.Path == dep.Alias || strings.HasPrefix(targetMod.Path, dep.Alias+".") {
		return true
	}
	return false
}

func (lc *layerChecker) checkEffectRow(mod *Module, rule *LayerRule, sig *FnSig, row *EffectRow, span cst.Span) {
	if row == nil || len(row.Atoms) == 0 {
		return
	}
	for _, atom := range row.Atoms {
		lc.checkEffectAtom(mod, rule, sig, atom, span)
	}
}

func (lc *layerChecker) checkEffectAtom(mod *Module, rule *LayerRule, sig *FnSig, atom EffectAtom, span cst.Span) {
	switch atom.Kind {
	case AtomRowVar:
		// P2: Effect row variables (<effects E>) are always allowed in every layer.
		return

	case AtomSuspends:
		if !slices.Contains(rule.AllowEffects, "*") && !slices.Contains(rule.AllowEffects, "suspends") {
			lc.errorf(mod, span,
				"effect `suspends` is forbidden in layer `%s` (not permitted by `allow_effects`)",
				rule.Name)
		}

	case AtomStateful:
		if !slices.Contains(rule.AllowEffects, "*") && !slices.Contains(rule.AllowEffects, "stateful") {
			lc.errorf(mod, span,
				"effect `stateful` is forbidden in layer `%s` (not permitted by `allow_effects`)",
				rule.Name)
		}

	case AtomNamed:
		lc.checkNamedEffectAllowed(mod, rule, atom.Module, atom.Name, span)

	case AtomUses:
		// C1: Resolve uses(...) provenance target via per-module UsesTargets / sig.Params.
		// Fail closed if unresolved (Opus P2-1).
		nt := lc.prog.LookupUsesTarget(mod, sig, atom)
		if nt == nil {
			lc.errorf(mod, span,
				"unresolved effect provenance `uses(%s)` is forbidden in layer `%s`",
				atom.Name, rule.Name)
			return
		}
		lc.checkNamedEffectAllowed(mod, rule, nt.Module, nt.Name, span)
	}
}

func (lc *layerChecker) checkNamedEffectAllowed(mod *Module, rule *LayerRule, effMod, effName string, span cst.Span) {
	if effName == "" {
		return
	}
	if lc.matchNamedEffect(mod, rule.AllowEffects, effMod, effName) {
		return
	}
	qual := effName
	if effMod != "" {
		qual = effMod + "." + effName
	}
	lc.errorf(mod, span,
		"effect `%s` is forbidden in layer `%s` (not permitted by `allow_effects`)",
		qual, rule.Name)
}

func (lc *layerChecker) matchNamedEffect(mod *Module, patterns []string, effMod, effName string) bool {
	if len(patterns) == 0 {
		return false
	}
	if slices.Contains(patterns, "*") {
		return true
	}

	effModObj := lc.prog.CanonicalModule(effMod)
	isStd := (effModObj != nil && effModObj.IsEmbeddedStd()) || effMod == "std" || strings.HasPrefix(effMod, "std.")
	// Fail closed when effModObj is unknown rather than treating it as same-package (Opus P2-2).
	isSamePkg := !isStd && effModObj != nil && effModObj.Package == mod.Package && effModObj.IsExternal == mod.IsExternal

	fullEff := effName
	if effMod != "" {
		fullEff = effMod + "." + effName
	}

	for _, pat := range patterns {
		if pat == "suspends" || pat == "stateful" {
			continue
		}
		if isStd {
			if pat == "std.*" {
				return true
			}
			if strings.HasPrefix(pat, "std.") {
				if strings.HasSuffix(pat, ".*") {
					prefix := strings.TrimSuffix(pat, ".*")
					if effMod == prefix || strings.HasPrefix(effMod, prefix+".") {
						return true
					}
				} else if pat == fullEff {
					return true
				}
			}
			continue
		}

		if isSamePkg {
			if pat == "self.*" {
				return true
			}
			if strings.HasPrefix(pat, "self.") {
				rest := strings.TrimPrefix(pat, "self.")
				if strings.HasSuffix(rest, ".*") {
					prefix := strings.TrimSuffix(rest, ".*")
					if effMod == prefix || strings.HasPrefix(effMod, prefix+".") {
						return true
					}
				} else if strings.Contains(rest, ".") {
					if fullEff == rest {
						return true
					}
				} else {
					if effName == rest || effMod == rest {
						return true
					}
				}
			}
			continue
		}

		// External dependency effect (P0-1): rewrite `<alias>.<rest>` via mod.DepAliases[alias]
		// -> `<canonicalNS>.<rest>` before matching against canonical AtomNamed(effMod, effName).
		dot := strings.IndexByte(pat, '.')
		if dot <= 0 {
			continue
		}
		alias := pat[:dot]
		rest := pat[dot+1:]
		if alias == "self" || alias == "std" {
			continue
		}
		var targetNS string
		if len(mod.DepAliases) > 0 {
			targetNS = mod.DepAliases[alias]
		}
		if targetNS == "" && lc.manifest != nil {
			if dep := lc.manifest.DepByAlias[alias]; dep != nil {
				targetNS = dep.ExpectedCanonicalName()
			}
		}
		if targetNS == "" {
			continue
		}
		if effModObj == nil || effModObj.Package != targetNS {
			continue
		}
		if rest == "*" {
			return true
		}
		if strings.HasSuffix(rest, ".*") {
			subPrefix := strings.TrimSuffix(rest, ".*")
			canonPrefix := targetNS + "." + subPrefix
			if effMod == canonPrefix || strings.HasPrefix(effMod, canonPrefix+".") {
				return true
			}
		} else if strings.Contains(rest, ".") {
			if fullEff == targetNS+"."+rest {
				return true
			}
		} else {
			if effName == rest || fullEff == targetNS+"."+rest {
				return true
			}
		}
	}
	return false
}

// -----------------------------------------------------------------------------
// Semantic Type Walker (FnType Effects + SymActor + SymEffect)
// -----------------------------------------------------------------------------

func (lc *layerChecker) checkSemanticType(mod *Module, rule *LayerRule, sig *FnSig, t Type, span cst.Span) {
	if t == nil {
		return
	}
	lc.checkSemanticTypeRec(mod, rule, sig, t, span, 0)
}

func (lc *layerChecker) checkSemanticTypeRec(mod *Module, rule *LayerRule, sig *FnSig, t Type, span cst.Span, depth int) {
	if t == nil || depth > 64 {
		return
	}
	t = Prune(t)
	if t == nil || IsErrorType(t) {
		return
	}
	switch v := t.(type) {
	case *FnType:
		for _, p := range v.Params {
			lc.checkSemanticTypeRec(mod, rule, sig, p.Type, span, depth+1)
		}
		lc.checkSemanticTypeRec(mod, rule, sig, v.Return, span, depth+1)
		lc.checkEffectRow(mod, rule, sig, v.Effects, span)

	case *NamedType:
		if v.Kind == SymActor && !rule.AllowActors {
			lc.errorf(mod, span,
				"actor type `%s` is forbidden in layer `%s` (`allow_actors` is false)",
				v.String(), rule.Name)
		}
		if v.Kind == SymEffect {
			lc.checkNamedEffectAllowed(mod, rule, v.Module, v.Name, span)
		}
		for _, arg := range v.Args {
			lc.checkSemanticTypeRec(mod, rule, sig, arg, span, depth+1)
		}

	case *DerivedHandleType:
		if v.Effect != nil {
			lc.checkNamedEffectAllowed(mod, rule, v.Effect.Module, v.Effect.Name, span)
		}
		lc.checkEffectRow(mod, rule, sig, v.Provenance, span)

	case *TypeParamType:
		for _, b := range v.Bounds {
			lc.checkSemanticTypeRec(mod, rule, sig, b, span, depth+1)
		}
	}
}

// -----------------------------------------------------------------------------
// Deterministic CST Walkers (TypeExpr, Block, Stmt, Expr, Pattern)
// -----------------------------------------------------------------------------

func (lc *layerChecker) walkTypeParams(mod *Module, rule *LayerRule, tps []*cst.TypeParam) {
	for _, tp := range tps {
		if tp == nil {
			continue
		}
		for _, b := range tp.Bounds {
			lc.walkTypeExpr(mod, rule, b)
		}
	}
}

func (lc *layerChecker) walkTypeExpr(mod *Module, rule *LayerRule, te cst.TypeExpr) {
	if te == nil {
		return
	}
	switch t := te.(type) {
	case *cst.ParenType:
		lc.walkTypeExpr(mod, rule, t.Inner)
	case *cst.FnType:
		for _, p := range t.Params {
			lc.walkTypeExpr(mod, rule, p)
		}
		lc.walkTypeExpr(mod, rule, t.ReturnType)
	case *cst.NamedType:
		if len(t.Path) >= 2 {
			modPath := strings.Join(t.Path[:len(t.Path)-1], ".")
			lc.checkLayerRawModuleUse(mod, rule, modPath, t.Span)
		}
		for _, a := range t.TypeArgs {
			lc.walkTypeExpr(mod, rule, a)
		}
	}
}

func (lc *layerChecker) walkBlock(mod *Module, rule *LayerRule, sig *FnSig, b *cst.BlockExpr) {
	if b == nil {
		return
	}
	for _, stmt := range b.Stmts {
		lc.walkStmt(mod, rule, sig, stmt)
	}
}

func (lc *layerChecker) walkStmt(mod *Module, rule *LayerRule, sig *FnSig, s cst.Stmt) {
	if s == nil {
		return
	}
	switch st := s.(type) {
	case *cst.LetStmt:
		lc.walkTypeExpr(mod, rule, st.Type)
		if lt, ok := lc.prog.LetTypes[st]; ok {
			lc.checkSemanticType(mod, rule, sig, lt, st.Span)
		}
		lc.walkPattern(mod, rule, st.Pattern)
		lc.walkExpr(mod, rule, sig, st.Value)

	case *cst.AssignStmt:
		lc.walkExpr(mod, rule, sig, st.Target)
		lc.walkExpr(mod, rule, sig, st.Value)

	case *cst.ReturnStmt:
		lc.walkExpr(mod, rule, sig, st.Value)

	case *cst.WhileStmt:
		lc.walkExpr(mod, rule, sig, st.Cond)
		for _, c := range st.Contracts {
			if c != nil {
				lc.walkExpr(mod, rule, sig, c.Expr)
			}
		}
		lc.walkBlock(mod, rule, sig, st.Body)

	case *cst.ForStmt:
		lc.walkExpr(mod, rule, sig, st.Iter)
		for _, c := range st.Contracts {
			if c != nil {
				lc.walkExpr(mod, rule, sig, c.Expr)
			}
		}
		lc.walkBlock(mod, rule, sig, st.Body)

	case *cst.AssertStmt:
		lc.walkExpr(mod, rule, sig, st.Expr)

	case *cst.ExprStmt:
		lc.walkExpr(mod, rule, sig, st.Expr)
	}
}

func (lc *layerChecker) walkPattern(mod *Module, rule *LayerRule, p cst.Pattern) {
	if p == nil {
		return
	}
	if vp, ok := p.(*cst.VariantPattern); ok {
		if len(vp.Path) >= 3 {
			modPath := strings.Join(vp.Path[:len(vp.Path)-2], ".")
			lc.checkLayerRawModuleUse(mod, rule, modPath, vp.Span)
		}
		for _, a := range vp.Args {
			lc.walkPattern(mod, rule, a)
		}
	}
}

func (lc *layerChecker) walkExpr(mod *Module, rule *LayerRule, sig *FnSig, expr cst.Expr) {
	if expr == nil {
		return
	}
	span := expr.NodeSpan()

	// Check recorded expression effects and semantic types (P0-7: catches FnType effects & SymActor).
	if eff := lc.prog.ExprEffects[expr]; eff != nil {
		lc.checkEffectRow(mod, rule, sig, eff, span)
	}
	if typ := lc.prog.ExprTypes[expr]; typ != nil {
		lc.checkSemanticType(mod, rule, sig, typ, span)
	}

	// Check ResolvedRefs (RefConst, RefFnValue, RefEnumUnit, RefStructField, RefActorCtorParam, RefActorState).
	if ref := lc.prog.ResolvedRefs[expr]; ref != nil {
		switch ref.Kind {
		case RefConst, RefFnValue, RefEnumUnit, RefStructField, RefActorCtorParam:
			lc.checkLayerModuleUse(mod, rule, ref.Module, span)
			if ref.Kind == RefActorCtorParam && !rule.AllowActors {
				lc.errorf(mod, span,
					"actor constructor parameter access is forbidden in layer `%s` (`allow_actors` is false)",
					rule.Name)
			}
			if ref.Sig != nil {
				lc.checkLayerModuleUse(mod, rule, ref.Sig.Module, span)
				lc.checkEffectRow(mod, rule, sig, ref.Sig.Effects, span)
			}
		case RefActorState:
			if !rule.AllowActors {
				lc.errorf(mod, span,
					"actor state access is forbidden in layer `%s` (`allow_actors` is false)",
					rule.Name)
			}
		}
	}

	// Check FnRefSigs & FnRefRowInsts.
	if refSig := lc.prog.FnRefSigs[expr]; refSig != nil {
		lc.checkLayerModuleUse(mod, rule, refSig.Module, span)
		lc.checkEffectRow(mod, rule, sig, refSig.Effects, span)
	}
	for _, ri := range lc.prog.FnRefRowInsts[expr] {
		lc.checkEffectRow(mod, rule, sig, ri.Row, span)
	}

	switch e := expr.(type) {
	case *cst.StringLit:
		for _, seg := range lc.prog.ResolvedInterps[e] {
			if seg.RootConst != nil {
				lc.checkLayerModuleUse(mod, rule, seg.RootConst.Module, e.Span)
			}
			for _, fr := range seg.FieldRefs {
				if fr != nil {
					lc.checkLayerModuleUse(mod, rule, fr.Module, e.Span)
				}
			}
		}

	case *cst.ListLit:
		for _, el := range e.Elements {
			lc.walkExpr(mod, rule, sig, el)
		}

	case *cst.StructLit:
		if nt, ok := Prune(lc.prog.ExprTypes[e]).(*NamedType); ok && nt != nil {
			lc.checkLayerModuleUse(mod, rule, nt.Module, e.Span)
		}
		if len(e.TypePath) >= 2 {
			modPath := strings.Join(e.TypePath[:len(e.TypePath)-1], ".")
			lc.checkLayerRawModuleUse(mod, rule, modPath, e.Span)
		}
		for _, f := range e.Fields {
			if f != nil {
				lc.walkExpr(mod, rule, sig, f.Value)
			}
		}

	case *cst.ParenExpr:
		lc.walkExpr(mod, rule, sig, e.Inner)

	case *cst.UnaryExpr:
		lc.walkExpr(mod, rule, sig, e.Operand)

	case *cst.BinaryExpr:
		lc.walkExpr(mod, rule, sig, e.Left)
		lc.walkExpr(mod, rule, sig, e.Right)

	case *cst.RangeExpr:
		lc.walkExpr(mod, rule, sig, e.Start)
		lc.walkExpr(mod, rule, sig, e.End)

	case *cst.CallExpr:
		if res := lc.prog.CallTargets[e]; res != nil {
			lc.checkLayerModuleUse(mod, rule, res.Module, e.Span)
			if res.Sig != nil {
				lc.checkLayerModuleUse(mod, rule, res.Sig.Module, e.Span)
			}
			if res.Impl != nil {
				lc.checkLayerModuleUse(mod, rule, res.Impl.Module, e.Span)
				lc.checkEffectRow(mod, rule, sig, res.Impl.BackgroundEffects, e.Span)
			}
			if res.Kind == CallActorCtor && !rule.AllowActors {
				lc.errorf(mod, e.Span,
					"actor construction `%s` is forbidden in layer `%s` (`allow_actors` is false)",
					res.Name, rule.Name)
			}
			if res.Kind == CallEffectOp && res.EffectAtom != nil {
				lc.checkEffectAtom(mod, rule, sig, *res.EffectAtom, e.Span)
			}
			for _, ri := range res.RowInstantiations {
				lc.checkEffectRow(mod, rule, sig, ri.Row, e.Span)
			}
		}
		lc.walkExpr(mod, rule, sig, e.Callee)
		for _, a := range e.Args {
			if a != nil {
				lc.walkExpr(mod, rule, sig, a.Value)
			}
		}

	case *cst.FieldExpr:
		lc.walkExpr(mod, rule, sig, e.X)

	case *cst.AwaitExpr:
		lc.walkExpr(mod, rule, sig, e.X)

	case *cst.TryExpr:
		lc.walkExpr(mod, rule, sig, e.X)

	case *cst.IndexExpr:
		lc.walkExpr(mod, rule, sig, e.X)
		lc.walkExpr(mod, rule, sig, e.Index)

	case *cst.BlockExpr:
		lc.walkBlock(mod, rule, sig, e)

	case *cst.IfExpr:
		lc.walkExpr(mod, rule, sig, e.Cond)
		lc.walkBlock(mod, rule, sig, e.Then)
		lc.walkExpr(mod, rule, sig, e.Else)

	case *cst.MatchExpr:
		lc.walkExpr(mod, rule, sig, e.Scrutinee)
		for _, arm := range e.Arms {
			if arm == nil {
				continue
			}
			for _, pat := range arm.Patterns {
				lc.walkPattern(mod, rule, pat)
			}
			lc.walkExpr(mod, rule, sig, arm.Body)
		}

	case *cst.WithExpr:
		for _, wb := range e.Bindings {
			if wb == nil {
				continue
			}
			// M4: WithBindingImpls[wb] may be nil for derived handles or Mode B handles;
			// those are NOT errors here and are checked via WiringEdges above.
			if implRec := lc.prog.WithBindingImpls[wb]; implRec != nil {
				lc.checkLayerModuleUse(mod, rule, implRec.Module, wb.Span)
				if implRec.Target != nil {
					lc.checkLayerModuleUse(mod, rule, implRec.Target.Module, wb.Span)
					if implRec.Target.Kind == SymEffect {
						lc.checkNamedEffectAllowed(mod, rule, implRec.Target.Module, implRec.Target.Name, wb.Span)
					}
				}
				if implRec.ForType != nil {
					lc.checkLayerModuleUse(mod, rule, implRec.ForType.Module, wb.Span)
					lc.checkSemanticType(mod, rule, sig, implRec.ForType, wb.Span)
				}
				lc.checkEffectRow(mod, rule, sig, implRec.BackgroundEffects, wb.Span)
			}
			lc.walkExpr(mod, rule, sig, wb.Handler)
		}
		lc.walkBlock(mod, rule, sig, e.Body)

	case *cst.TaskScopeExpr:
		lc.walkBlock(mod, rule, sig, e.Body)

	case *cst.SpawnExpr:
		lc.walkBlock(mod, rule, sig, e.Body)

	case *cst.ClosureExpr:
		for _, p := range e.Params {
			if p != nil {
				lc.walkTypeExpr(mod, rule, p.Type)
			}
		}
		lc.walkExpr(mod, rule, sig, e.Body)

	case *cst.ReturnExpr:
		lc.walkExpr(mod, rule, sig, e.Value)

	case *cst.QuantifierExpr:
		lc.walkTypeExpr(mod, rule, e.Type)
		lc.walkExpr(mod, rule, sig, e.Domain)
		lc.walkExpr(mod, rule, sig, e.Body)
	}
}
