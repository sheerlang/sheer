package sir

import (
	"cmp"
	"slices"

	"github.com/sheerlang/sheer/internal/cst"
)

// LinkOptions configures deterministic module reachability closure for LinkedModules.
type LinkOptions struct {
	IncludeTests bool
	TargetRoots  []string
}

// LinkedModules computes the deterministic least-fixed-point reachability closure
// of modules (including reached embedded std.* modules per L10) reachable from
// root-package modules (or opts.TargetRoots).
// Shared by verifier, interpreter, and codegen so the verified set equals the linked set.
func LinkedModules(prog *Program, opts LinkOptions) []*Module {
	if prog == nil {
		return nil
	}

	lc := &linkClosure{
		prog:         prog,
		opts:         opts,
		reached:      make(map[string]bool),
		visitedImpls: make(map[*ImplRecord]bool),
		visitedSigs:  make(map[*FnSig]bool),
	}

	// 1. Seed worklist deterministically.
	if len(opts.TargetRoots) > 0 {
		roots := slices.Clone(opts.TargetRoots)
		slices.Sort(roots)
		for _, rootPath := range roots {
			lc.enqueueModPath(rootPath)
		}
	} else {
		for _, m := range prog.Modules {
			if m == nil || m.IsExternal || m.IsEmbeddedStd() {
				continue
			}
			if m.IsTestFile && !opts.IncludeTests {
				continue
			}
			lc.enqueueMod(m)
		}
	}

	// 2. Least-fixed-point expansion: alternate draining the module worklist and
	// activating all coherent ImplRecords whose Target & ForType modules are in R ∪ {"", std.*}.
	// Embedded std impls (e.g. impl Http for HttpServer) are only activated once at least
	// one of their target/forType std modules is actually reached (L10).
	for {
		for len(lc.worklist) > 0 {
			m := lc.worklist[0]
			lc.worklist = lc.worklist[1:]
			lc.expandModule(m)
		}

		added := false
		for _, rec := range prog.Impls {
			if rec == nil || rec.Target == nil || rec.ForType == nil {
				continue
			}
			if rec.IsTestFile && !opts.IncludeTests {
				continue
			}
			if lc.visitedImpls[rec] {
				continue
			}
			if lc.inClosureOrStd(rec.Target.Module) && lc.inClosureOrStd(rec.ForType.Module) {
				recMod := lc.prog.CanonicalModule(rec.Module)
				if recMod != nil && recMod.IsEmbeddedStd() &&
					!lc.reached[rec.Target.Module] && !lc.reached[rec.ForType.Module] {
					continue
				}
				lc.visitImplRecord(rec)
				if len(lc.worklist) > 0 {
					added = true
				}
			}
		}
		if !added && len(lc.worklist) == 0 {
			break
		}
	}

	slices.SortFunc(lc.result, func(a, b *Module) int {
		return cmp.Compare(a.Path, b.Path)
	})
	return lc.result
}

type linkClosure struct {
	prog         *Program
	opts         LinkOptions
	reached      map[string]bool
	worklist     []*Module
	result       []*Module
	visitedImpls map[*ImplRecord]bool
	visitedSigs  map[*FnSig]bool
}

func (lc *linkClosure) isBuiltinOrStdMod(modPath string) bool {
	if modPath == "" {
		return true
	}
	if m := lc.prog.CanonicalModule(modPath); m != nil && m.IsEmbeddedStd() {
		return true
	}
	return false
}

func (lc *linkClosure) inClosureOrStd(modPath string) bool {
	if lc.isBuiltinOrStdMod(modPath) {
		return true
	}
	return lc.reached[modPath]
}

func (lc *linkClosure) enqueueModPath(modPath string) {
	if modPath == "" {
		return
	}
	target := lc.prog.CanonicalModule(modPath)
	if target == nil {
		return
	}
	lc.enqueueMod(target)
}

func (lc *linkClosure) enqueueMod(m *Module) {
	if m == nil || m.Path == "" {
		return
	}
	if m.IsTestFile && !lc.opts.IncludeTests {
		return
	}
	if lc.reached[m.Path] {
		return
	}
	lc.reached[m.Path] = true
	lc.worklist = append(lc.worklist, m)
	lc.result = append(lc.result, m)
}

func (lc *linkClosure) visitType(mod *Module, t Type) {
	if t == nil {
		return
	}
	lc.visitTypeRec(mod, t, 0)
}

func (lc *linkClosure) visitTypeRec(mod *Module, t Type, depth int) {
	if t == nil || depth > 64 {
		return
	}
	switch v := Prune(t).(type) {
	case *NamedType:
		lc.enqueueModPath(v.Module)
		for _, a := range v.Args {
			lc.visitTypeRec(mod, a, depth+1)
		}
	case *FnType:
		for _, p := range v.Params {
			lc.visitTypeRec(mod, p.Type, depth+1)
		}
		lc.visitTypeRec(mod, v.Return, depth+1)
		lc.visitEffectRow(mod, v.Effects)
	case *DerivedHandleType:
		lc.visitTypeRec(mod, v.Effect, depth+1)
		lc.visitEffectRow(mod, v.Provenance)
	case *TypeParamType:
		for _, b := range v.Bounds {
			lc.visitTypeRec(mod, b, depth+1)
		}
	}
}

func (lc *linkClosure) visitEffectRow(mod *Module, row *EffectRow) {
	if row == nil || len(row.Atoms) == 0 {
		return
	}
	for _, a := range row.Atoms {
		switch a.Kind {
		case AtomNamed:
			lc.enqueueModPath(a.Module)
		case AtomUses:
			if a.BindingID > 0 && mod != nil && mod.UsesTargets != nil {
				if nt := mod.UsesTargets[a.BindingID]; nt != nil {
					lc.visitType(mod, nt)
				}
			}
		}
	}
}

func (lc *linkClosure) visitFnSig(mod *Module, sig *FnSig) {
	if sig == nil || lc.visitedSigs[sig] {
		return
	}
	lc.visitedSigs[sig] = true
	lc.enqueueModPath(sig.Module)
	sigMod := lc.prog.CanonicalModule(sig.Module)
	if sigMod == nil {
		sigMod = mod
	}
	for _, tp := range sig.TypeParams {
		if tp == nil {
			continue
		}
		for _, b := range tp.Bounds {
			lc.visitType(sigMod, b)
		}
	}
	for _, p := range sig.Params {
		if p != nil {
			lc.visitType(sigMod, p.Type)
		}
	}
	lc.visitType(sigMod, sig.Return)
	lc.visitEffectRow(sigMod, sig.Effects)
	if subImpl := lc.prog.SelfReturnImpls[sig]; subImpl != nil {
		lc.visitImplRecord(subImpl)
	}
}

func (lc *linkClosure) visitImplRecord(rec *ImplRecord) {
	if rec == nil || lc.visitedImpls[rec] {
		return
	}
	if rec.IsTestFile && !lc.opts.IncludeTests {
		return
	}
	lc.visitedImpls[rec] = true
	lc.enqueueModPath(rec.Module)
	implMod := lc.prog.CanonicalModule(rec.Module)
	lc.visitType(implMod, rec.Target)
	lc.visitType(implMod, rec.ForType)
	lc.visitEffectRow(implMod, rec.BackgroundEffects)
	for _, m := range rec.Methods {
		lc.visitFnSig(implMod, m)
	}
}

func (lc *linkClosure) expandModule(m *Module) {
	if m == nil {
		return
	}

	// 1. Explicit imports.
	for _, imp := range m.Imports {
		if imp != nil {
			lc.enqueueModPath(imp.SourceModule)
		}
	}

	// 2. Nominal type declarations, members, and signatures (in deterministic TypeOrder).
	for _, name := range m.TypeOrder {
		td := m.Types[name]
		if td == nil {
			continue
		}
		for _, tp := range td.TypeParams {
			if tp == nil {
				continue
			}
			for _, b := range tp.Bounds {
				lc.visitType(m, b)
			}
		}
		for _, f := range td.Fields {
			if f != nil {
				lc.visitType(m, f.Type)
			}
		}
		for _, vr := range td.Variants {
			if vr == nil {
				continue
			}
			for _, pt := range vr.Payload {
				lc.visitType(m, pt)
			}
		}
		lc.visitType(m, td.InnerType)
		for _, cp := range td.CtorParams {
			if cp != nil {
				lc.visitType(m, cp.Type)
			}
		}
		for _, st := range td.States {
			if st != nil {
				lc.visitType(m, st.Type)
			}
		}
		for _, op := range td.Ops {
			lc.visitFnSig(m, op)
		}
		for _, meth := range td.Methods {
			lc.visitFnSig(m, meth)
		}
	}

	// 3. Module constants (in deterministic ConstOrder).
	for _, name := range m.ConstOrder {
		lc.visitType(m, m.Consts[name])
	}

	// 4. Top-level functions (in deterministic FnOrder).
	for _, name := range m.FnOrder {
		sig := m.Fns[name]
		if sig == nil || (sig.IsTest && !lc.opts.IncludeTests) {
			continue
		}
		lc.visitFnSig(m, sig)
	}

	// 5. Module impl blocks.
	for _, rec := range m.Impls {
		lc.visitImplRecord(rec)
	}

	// 6. AST traversal over m.File to inspect all SIR expression/statement tables deterministically.
	if m.File != nil {
		for _, decl := range m.File.Decls {
			lc.walkDecl(m, decl)
		}
	}
}

func (lc *linkClosure) walkDecl(m *Module, decl cst.Decl) {
	if decl == nil {
		return
	}
	switch d := decl.(type) {
	case *cst.ConstDecl:
		lc.walkExpr(m, d.Value)
	case *cst.TypeDecl:
		lc.walkExpr(m, d.Where)
	case *cst.FnDecl:
		if hasAttr(d.Attrs, "test") && !lc.opts.IncludeTests {
			return
		}
		for _, cl := range d.Contracts {
			if cl != nil {
				lc.walkExpr(m, cl.Expr)
			}
		}
		lc.walkBlock(m, d.Body)
	case *cst.ActorDecl:
		for _, req := range d.Requires {
			if req != nil {
				lc.walkExpr(m, req.Expr)
			}
		}
		for _, st := range d.States {
			if st != nil {
				lc.walkExpr(m, st.Init)
			}
		}
		for _, inv := range d.Invariants {
			if inv != nil {
				lc.walkExpr(m, inv.Expr)
			}
		}
		for _, meth := range d.Methods {
			lc.walkDecl(m, meth)
		}
	case *cst.ImplDecl:
		for _, meth := range d.Methods {
			lc.walkDecl(m, meth)
		}
	}
}

func (lc *linkClosure) walkBlock(m *Module, blk *cst.BlockExpr) {
	if blk == nil {
		return
	}
	lc.inspectExprTables(m, blk)
	for _, st := range blk.Stmts {
		lc.walkStmt(m, st)
	}
}

func (lc *linkClosure) walkStmt(m *Module, st cst.Stmt) {
	if st == nil {
		return
	}
	switch s := st.(type) {
	case *cst.LetStmt:
		lc.visitType(m, lc.prog.LetTypes[s])
		lc.walkExpr(m, s.Value)
	case *cst.AssignStmt:
		lc.walkExpr(m, s.Target)
		lc.walkExpr(m, s.Value)
	case *cst.ReturnStmt:
		lc.walkExpr(m, s.Value)
	case *cst.WhileStmt:
		lc.walkExpr(m, s.Cond)
		for _, cl := range s.Contracts {
			if cl != nil {
				lc.walkExpr(m, cl.Expr)
			}
		}
		lc.walkBlock(m, s.Body)
	case *cst.ForStmt:
		lc.walkExpr(m, s.Iter)
		for _, cl := range s.Contracts {
			if cl != nil {
				lc.walkExpr(m, cl.Expr)
			}
		}
		lc.walkBlock(m, s.Body)
	case *cst.AssertStmt:
		lc.walkExpr(m, s.Expr)
	case *cst.ExprStmt:
		lc.walkExpr(m, s.Expr)
	}
}

func (lc *linkClosure) inspectExprTables(m *Module, expr cst.Expr) {
	if expr == nil {
		return
	}
	lc.visitType(m, lc.prog.ExprTypes[expr])
	lc.visitEffectRow(m, lc.prog.ExprEffects[expr])

	if ref := lc.prog.ResolvedRefs[expr]; ref != nil {
		lc.enqueueModPath(ref.Module)
		lc.visitType(m, ref.Type)
		lc.visitFnSig(m, ref.Sig)
	}
	if sl, ok := expr.(*cst.StringLit); ok {
		for _, seg := range lc.prog.ResolvedInterps[sl] {
			if seg.RootConst != nil {
				lc.enqueueModPath(seg.RootConst.Module)
				lc.visitType(m, seg.RootConst.Type)
			}
			for _, fr := range seg.FieldRefs {
				if fr != nil {
					lc.enqueueModPath(fr.Module)
					lc.visitType(m, fr.Type)
				}
			}
			lc.visitType(m, seg.FinalType)
		}
	}
	if ce, ok := expr.(*cst.CallExpr); ok {
		if res := lc.prog.CallTargets[ce]; res != nil {
			lc.enqueueModPath(res.Module)
			lc.visitFnSig(m, res.Sig)
			lc.visitImplRecord(res.Impl)
			lc.visitType(m, res.TargetType)
			if res.EffectAtom != nil && res.EffectAtom.Kind == AtomNamed {
				lc.enqueueModPath(res.EffectAtom.Module)
			}
			for _, ti := range res.TypeInstantiations {
				lc.visitType(m, ti)
			}
			for _, ri := range res.RowInstantiations {
				lc.visitEffectRow(m, ri.Row)
			}
			for _, w := range res.BoundWitnesses {
				lc.visitType(m, w.Bound)
				lc.visitImplRecord(w.Impl)
			}
		}
	}
	if sig := lc.prog.FnRefSigs[expr]; sig != nil {
		lc.visitFnSig(m, sig)
	}
	for _, ti := range lc.prog.FnRefTypeInsts[expr] {
		lc.visitType(m, ti)
	}
	for _, ri := range lc.prog.FnRefRowInsts[expr] {
		lc.visitEffectRow(m, ri.Row)
	}
	for _, w := range lc.prog.FnRefWitnesses[expr] {
		lc.visitType(m, w.Bound)
		lc.visitImplRecord(w.Impl)
	}
	if rec := lc.prog.ExprImpls[expr]; rec != nil {
		lc.visitImplRecord(rec)
	}
}

func (lc *linkClosure) walkExpr(m *Module, expr cst.Expr) {
	if expr == nil {
		return
	}
	lc.inspectExprTables(m, expr)
	switch e := expr.(type) {
	case *cst.ParenExpr:
		lc.walkExpr(m, e.Inner)
	case *cst.UnaryExpr:
		lc.walkExpr(m, e.Operand)
	case *cst.BinaryExpr:
		lc.walkExpr(m, e.Left)
		lc.walkExpr(m, e.Right)
	case *cst.RangeExpr:
		lc.walkExpr(m, e.Start)
		lc.walkExpr(m, e.End)
	case *cst.ListLit:
		for _, el := range e.Elements {
			lc.walkExpr(m, el)
		}
	case *cst.StructLit:
		for _, f := range e.Fields {
			if f != nil {
				lc.walkExpr(m, f.Value)
			}
		}
	case *cst.FieldExpr:
		lc.walkExpr(m, e.X)
	case *cst.IndexExpr:
		lc.walkExpr(m, e.X)
		lc.walkExpr(m, e.Index)
	case *cst.CallExpr:
		lc.walkExpr(m, e.Callee)
		for _, a := range e.Args {
			if a != nil {
				lc.walkExpr(m, a.Value)
			}
		}
	case *cst.AwaitExpr:
		lc.walkExpr(m, e.X)
	case *cst.TryExpr:
		lc.walkExpr(m, e.X)
	case *cst.ReturnExpr:
		lc.walkExpr(m, e.Value)
	case *cst.BlockExpr:
		for _, st := range e.Stmts {
			lc.walkStmt(m, st)
		}
	case *cst.IfExpr:
		lc.walkExpr(m, e.Cond)
		lc.walkBlock(m, e.Then)
		lc.walkExpr(m, e.Else)
	case *cst.MatchExpr:
		lc.walkExpr(m, e.Scrutinee)
		for _, arm := range e.Arms {
			if arm != nil {
				lc.walkExpr(m, arm.Body)
			}
		}
	case *cst.WithExpr:
		for _, b := range e.Bindings {
			if b != nil {
				if rec := lc.prog.WithBindingImpls[b]; rec != nil {
					lc.visitImplRecord(rec)
				}
				lc.walkExpr(m, b.Handler)
			}
		}
		lc.walkBlock(m, e.Body)
	case *cst.TaskScopeExpr:
		lc.walkBlock(m, e.Body)
	case *cst.SpawnExpr:
		lc.walkBlock(m, e.Body)
	case *cst.ClosureExpr:
		lc.walkExpr(m, e.Body)
	case *cst.QuantifierExpr:
		lc.walkExpr(m, e.Domain)
		lc.walkExpr(m, e.Body)
	}
}
