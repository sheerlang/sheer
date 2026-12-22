package sir

import (
	"cmp"
	"fmt"
	"slices"
	"strings"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/stdembed"
)

// -----------------------------------------------------------------------------
// Shared Deterministic Helpers (Module Order, AST Walk, Tarjan SCC)
// -----------------------------------------------------------------------------

func sortedProgramModules(prog *Program) []*Module {
	if prog == nil {
		return nil
	}
	all := prog.allModules()
	if len(all) == 0 {
		return nil
	}
	mods := make([]*Module, 0, len(all))
	for _, m := range all {
		if m != nil {
			mods = append(mods, m)
		}
	}
	slices.SortFunc(mods, func(a, b *Module) int {
		return cmp.Compare(a.Path, b.Path)
	})
	return mods
}

type directedEdge struct {
	to int
	w  int
}

func computeTarjanSCC(numVerts int, adj [][]directedEdge) []int {
	index := 0
	indices := make([]int, numVerts)
	lowlink := make([]int, numVerts)
	onStack := make([]bool, numVerts)
	sccID := make([]int, numVerts)
	for i := 0; i < numVerts; i++ {
		indices[i] = -1
		sccID[i] = -1
	}
	var stack []int
	nextSCC := 0

	var strongConnect func(v int)
	strongConnect = func(v int) {
		indices[v] = index
		lowlink[v] = index
		index++
		stack = append(stack, v)
		onStack[v] = true

		for _, e := range adj[v] {
			w := e.to
			if indices[w] == -1 {
				strongConnect(w)
				if lowlink[w] < lowlink[v] {
					lowlink[v] = lowlink[w]
				}
			} else if onStack[w] {
				if indices[w] < lowlink[v] {
					lowlink[v] = indices[w]
				}
			}
		}

		if lowlink[v] == indices[v] {
			id := nextSCC
			nextSCC++
			for {
				w := stack[len(stack)-1]
				stack = stack[:len(stack)-1]
				onStack[w] = false
				sccID[w] = id
				if w == v {
					break
				}
			}
		}
	}

	for v := 0; v < numVerts; v++ {
		if indices[v] == -1 {
			strongConnect(v)
		}
	}
	return sccID
}

func walkBlockAST(b *cst.BlockExpr, onStmt func(cst.Stmt), onExpr func(cst.Expr)) {
	if b == nil {
		return
	}
	if onExpr != nil {
		onExpr(b)
	}
	for _, st := range b.Stmts {
		walkStmtAST(st, onStmt, onExpr)
	}
}

func walkStmtAST(stmt cst.Stmt, onStmt func(cst.Stmt), onExpr func(cst.Expr)) {
	if stmt == nil {
		return
	}
	if onStmt != nil {
		onStmt(stmt)
	}
	switch s := stmt.(type) {
	case *cst.LetStmt:
		walkExprAST(s.Value, onStmt, onExpr)
	case *cst.AssignStmt:
		walkExprAST(s.Target, onStmt, onExpr)
		walkExprAST(s.Value, onStmt, onExpr)
	case *cst.ReturnStmt:
		walkExprAST(s.Value, onStmt, onExpr)
	case *cst.WhileStmt:
		walkExprAST(s.Cond, onStmt, onExpr)
		for _, cl := range s.Contracts {
			if cl != nil {
				walkExprAST(cl.Expr, onStmt, onExpr)
			}
		}
		walkBlockAST(s.Body, onStmt, onExpr)
	case *cst.ForStmt:
		walkExprAST(s.Iter, onStmt, onExpr)
		for _, cl := range s.Contracts {
			if cl != nil {
				walkExprAST(cl.Expr, onStmt, onExpr)
			}
		}
		walkBlockAST(s.Body, onStmt, onExpr)
	case *cst.AssertStmt:
		walkExprAST(s.Expr, onStmt, onExpr)
	case *cst.ExprStmt:
		walkExprAST(s.Expr, onStmt, onExpr)
	}
}

func walkExprAST(expr cst.Expr, onStmt func(cst.Stmt), onExpr func(cst.Expr)) {
	if expr == nil {
		return
	}
	if onExpr != nil {
		onExpr(expr)
	}
	switch e := expr.(type) {
	case *cst.ParenExpr:
		walkExprAST(e.Inner, onStmt, onExpr)
	case *cst.ListLit:
		for _, el := range e.Elements {
			walkExprAST(el, onStmt, onExpr)
		}
	case *cst.StructLit:
		for _, f := range e.Fields {
			if f != nil {
				walkExprAST(f.Value, onStmt, onExpr)
			}
		}
	case *cst.UnaryExpr:
		walkExprAST(e.Operand, onStmt, onExpr)
	case *cst.BinaryExpr:
		walkExprAST(e.Left, onStmt, onExpr)
		walkExprAST(e.Right, onStmt, onExpr)
	case *cst.RangeExpr:
		walkExprAST(e.Start, onStmt, onExpr)
		walkExprAST(e.End, onStmt, onExpr)
	case *cst.IndexExpr:
		walkExprAST(e.X, onStmt, onExpr)
		walkExprAST(e.Index, onStmt, onExpr)
	case *cst.FieldExpr:
		walkExprAST(e.X, onStmt, onExpr)
	case *cst.CallExpr:
		walkExprAST(e.Callee, onStmt, onExpr)
		for _, a := range e.Args {
			if a != nil {
				walkExprAST(a.Value, onStmt, onExpr)
			}
		}
	case *cst.AwaitExpr:
		walkExprAST(e.X, onStmt, onExpr)
	case *cst.TryExpr:
		walkExprAST(e.X, onStmt, onExpr)
	case *cst.BlockExpr:
		for _, st := range e.Stmts {
			walkStmtAST(st, onStmt, onExpr)
		}
	case *cst.IfExpr:
		walkExprAST(e.Cond, onStmt, onExpr)
		walkBlockAST(e.Then, onStmt, onExpr)
		walkExprAST(e.Else, onStmt, onExpr)
	case *cst.MatchExpr:
		walkExprAST(e.Scrutinee, onStmt, onExpr)
		for _, arm := range e.Arms {
			if arm != nil {
				walkExprAST(arm.Body, onStmt, onExpr)
			}
		}
	case *cst.WithExpr:
		for _, b := range e.Bindings {
			if b != nil {
				walkExprAST(b.Handler, onStmt, onExpr)
			}
		}
		walkBlockAST(e.Body, onStmt, onExpr)
	case *cst.TaskScopeExpr:
		walkBlockAST(e.Body, onStmt, onExpr)
	case *cst.SpawnExpr:
		walkBlockAST(e.Body, onStmt, onExpr)
	case *cst.ClosureExpr:
		walkExprAST(e.Body, onStmt, onExpr)
	case *cst.ReturnExpr:
		walkExprAST(e.Value, onStmt, onExpr)
	case *cst.QuantifierExpr:
		walkExprAST(e.Domain, onStmt, onExpr)
		walkExprAST(e.Body, onStmt, onExpr)
	}
}

func freeDataTypeParams(t Type) []string {
	var out []string
	seen := make(map[string]bool)
	var collect func(Type)
	collect = func(cur Type) {
		if cur == nil {
			return
		}
		switch v := Prune(cur).(type) {
		case *TypeParamType:
			if v.Name != "" && !seen[v.Name] {
				seen[v.Name] = true
				out = append(out, v.Name)
			}
		case *NamedType:
			for _, a := range v.Args {
				collect(a)
			}
		case *FnType:
			for _, p := range v.Params {
				collect(p.Type)
			}
			collect(v.Return)
		}
	}
	collect(t)
	return out
}

// -----------------------------------------------------------------------------
// Pass 1: Polymorphic Data Type Recursion Rejection (SHR-TYPE-POLYREC)
// -----------------------------------------------------------------------------

type polyEdgeMeta struct {
	to          int
	w           int
	file        string
	span        cst.Span
	targetLabel string
}

type polyRecChecker struct {
	prog          *Program
	vertLabels    []string
	typeVerts     map[*TypeDeclInfo][]int
	typeVertNames map[*TypeDeclInfo][]string
	fnVerts       map[*FnSig][]int
	fnVertNames   map[*FnSig][]string
	adj           [][]directedEdge
	edgeMeta      [][]polyEdgeMeta
}

func (c *polyRecChecker) addVertex(label string) int {
	id := len(c.vertLabels)
	c.vertLabels = append(c.vertLabels, label)
	c.adj = append(c.adj, nil)
	c.edgeMeta = append(c.edgeMeta, nil)
	return id
}

func (c *polyRecChecker) addEdge(from, to, w int, file string, span cst.Span, targetLabel string) {
	c.adj[from] = append(c.adj[from], directedEdge{to: to, w: w})
	c.edgeMeta[from] = append(c.edgeMeta[from], polyEdgeMeta{
		to:          to,
		w:           w,
		file:        file,
		span:        span,
		targetLabel: targetLabel,
	})
}

func (c *polyRecChecker) addArgEdges(argT Type, srcMap map[string]int, dstV int, file string, span cst.Span, targetLabel string) {
	argT = Prune(argT)
	if argT == nil || IsErrorType(argT) {
		return
	}
	free := freeDataTypeParams(argT)
	if len(free) == 0 {
		return
	}
	bareTP, isBare := argT.(*TypeParamType)
	for _, uName := range free {
		srcV, ok := srcMap[uName]
		if !ok {
			continue
		}
		w := 1
		if isBare && bareTP.Name == uName {
			w = 0
		}
		c.addEdge(srcV, dstV, w, file, span, targetLabel)
	}
}

func (c *polyRecChecker) walkTypeForDeclEdges(t Type, srcMap map[string]int, file string, span cst.Span) {
	if t == nil {
		return
	}
	switch v := Prune(t).(type) {
	case *NamedType:
		if targetTD := c.prog.LookupType(v.Module, v.Name); targetTD != nil {
			if dstVerts := c.typeVerts[targetTD]; len(dstVerts) > 0 {
				for j := 0; j < len(dstVerts) && j < len(v.Args); j++ {
					c.addArgEdges(v.Args[j], srcMap, dstVerts[j], file, span, targetTD.Name)
				}
			}
		}
		for _, a := range v.Args {
			c.walkTypeForDeclEdges(a, srcMap, file, span)
		}
	case *FnType:
		for _, p := range v.Params {
			c.walkTypeForDeclEdges(p.Type, srcMap, file, span)
		}
		c.walkTypeForDeclEdges(v.Return, srcMap, file, span)
	}
}

func (c *polyRecChecker) walkExprsForCallableEdges(mod *Module, exprOrBlock func(onExpr func(cst.Expr)), srcMap map[string]int) {
	if len(srcMap) == 0 {
		return
	}
	exprOrBlock(func(e cst.Expr) {
		if call, isCall := e.(*cst.CallExpr); isCall && call != nil {
			res := c.prog.CallTargets[call]
			if res == nil {
				return
			}
			switch res.Kind {
			case CallFn, CallAssocFn, CallMethod, CallInterfaceMethod:
				if res.Kind == CallInterfaceMethod && res.Impl == nil {
					return
				}
				if res.Sig != nil {
					if dstVerts := c.fnVerts[res.Sig]; len(dstVerts) > 0 {
						for j := 0; j < len(dstVerts) && j < len(res.TypeInstantiations); j++ {
							c.addArgEdges(res.TypeInstantiations[j], srcMap, dstVerts[j], mod.FilePath, call.Span, res.Sig.Name)
						}
					}
				}
				// For CallMethod on a generic actor, also include edges from receiver Args
				// to the actor's TypeDecl vertices.
				if res.Kind == CallMethod {
					if fe, ok := unwrapParenExpr(call.Callee).(*cst.FieldExpr); ok && fe != nil {
						if recvNT, ok := Prune(c.prog.ExprTypes[fe.X]).(*NamedType); ok && recvNT.Kind == SymActor {
							if actorTD := c.prog.LookupType(recvNT.Module, recvNT.Name); actorTD != nil {
								if actorVerts := c.typeVerts[actorTD]; len(actorVerts) > 0 {
									for j := 0; j < len(actorVerts) && j < len(recvNT.Args); j++ {
										c.addArgEdges(recvNT.Args[j], srcMap, actorVerts[j], mod.FilePath, call.Span, actorTD.Name)
									}
								}
							}
						}
					}
				}
			case CallActorCtor:
				if actorTD := c.prog.LookupType(res.Module, res.Name); actorTD != nil {
					if dstVerts := c.typeVerts[actorTD]; len(dstVerts) > 0 {
						for j := 0; j < len(dstVerts) && j < len(res.TypeInstantiations); j++ {
							c.addArgEdges(res.TypeInstantiations[j], srcMap, dstVerts[j], mod.FilePath, call.Span, actorTD.Name)
						}
					}
				}
			case CallVariant:
				if enumTD := c.prog.LookupType(res.Module, res.ReceiverType); enumTD != nil {
					if dstVerts := c.typeVerts[enumTD]; len(dstVerts) > 0 {
						for j := 0; j < len(dstVerts) && j < len(res.TypeInstantiations); j++ {
							c.addArgEdges(res.TypeInstantiations[j], srcMap, dstVerts[j], mod.FilePath, call.Span, enumTD.Name)
						}
					}
				}
			}
		}
		if fnSig := c.prog.FnRefSigs[e]; fnSig != nil {
			insts := c.prog.FnRefTypeInsts[e]
			if dstVerts := c.fnVerts[fnSig]; len(dstVerts) > 0 {
				for j := 0; j < len(dstVerts) && j < len(insts); j++ {
					c.addArgEdges(insts[j], srcMap, dstVerts[j], mod.FilePath, e.NodeSpan(), fnSig.Name)
				}
			}
		}
	})
}

func checkPolymorphicRecursion(prog *Program) {
	if prog == nil {
		return
	}
	mods := sortedProgramModules(prog)
	c := &polyRecChecker{
		prog:          prog,
		typeVerts:     make(map[*TypeDeclInfo][]int),
		typeVertNames: make(map[*TypeDeclInfo][]string),
		fnVerts:       make(map[*FnSig][]int),
		fnVertNames:   make(map[*FnSig][]string),
	}

	registerTypeDecl := func(td *TypeDeclInfo) {
		if td == nil {
			return
		}
		if td.Kind != SymStruct && td.Kind != SymEnum && td.Kind != SymTypeWrapper && td.Kind != SymActor {
			return
		}
		for _, tp := range td.TypeParams {
			if tp == nil || tp.IsEffectRow {
				continue
			}
			v := c.addVertex(td.Name + "." + tp.Name)
			c.typeVerts[td] = append(c.typeVerts[td], v)
			c.typeVertNames[td] = append(c.typeVertNames[td], tp.Name)
		}
	}

	registerFnSig := func(sig *FnSig) {
		if sig == nil || sig.IsBuiltin || sig.HostOp != stdembed.HostOpNone {
			return
		}
		prefix := sig.Name
		if sig.ReceiverType != "" {
			prefix = sig.ReceiverType + "." + sig.Name
		}
		for _, tp := range sig.TypeParams {
			if tp == nil || tp.IsEffectRow {
				continue
			}
			v := c.addVertex(prefix + "." + tp.Name)
			c.fnVerts[sig] = append(c.fnVerts[sig], v)
			c.fnVertNames[sig] = append(c.fnVertNames[sig], tp.Name)
		}
	}

	// 1. Register V_data vertices in deterministic order: Module.Path -> TypeOrder -> FnOrder -> Methods -> Impls.
	for _, mod := range mods {
		for _, name := range mod.TypeOrder {
			registerTypeDecl(mod.Types[name])
		}
		for _, name := range mod.FnOrder {
			registerFnSig(mod.Fns[name])
		}
		for _, name := range mod.TypeOrder {
			td := mod.Types[name]
			if td == nil {
				continue
			}
			if td.Kind != SymStruct && td.Kind != SymEnum && td.Kind != SymTypeWrapper && td.Kind != SymActor {
				continue
			}
			for _, m := range td.Methods {
				registerFnSig(m)
			}
		}
		for _, imp := range mod.Impls {
			if imp == nil {
				continue
			}
			for _, m := range imp.Methods {
				registerFnSig(m)
			}
		}
	}

	if len(c.vertLabels) == 0 {
		return
	}

	buildTypeSrcMap := func(td *TypeDeclInfo) map[string]int {
		verts := c.typeVerts[td]
		names := c.typeVertNames[td]
		if len(verts) == 0 {
			return nil
		}
		m := make(map[string]int, len(verts))
		for i, name := range names {
			m[name] = verts[i]
		}
		return m
	}

	buildFnSrcMap := func(ownerActor *TypeDeclInfo, sig *FnSig) map[string]int {
		var m map[string]int
		if ownerActor != nil {
			aVerts := c.typeVerts[ownerActor]
			aNames := c.typeVertNames[ownerActor]
			if len(aVerts) > 0 {
				m = make(map[string]int, len(aVerts)+len(c.fnVerts[sig]))
				for i, name := range aNames {
					m[name] = aVerts[i]
				}
			}
		}
		fVerts := c.fnVerts[sig]
		fNames := c.fnVertNames[sig]
		if len(fVerts) > 0 {
			if m == nil {
				m = make(map[string]int, len(fVerts))
			}
			for i, name := range fNames {
				m[name] = fVerts[i]
			}
		}
		return m
	}

	// 2. Collect edges from nominal declarations and callable bodies.
	for _, mod := range mods {
		for _, name := range mod.TypeOrder {
			td := mod.Types[name]
			if td == nil {
				continue
			}
			srcMap := buildTypeSrcMap(td)
			if len(srcMap) == 0 {
				continue
			}
			switch td.Kind {
			case SymStruct:
				for _, f := range td.Fields {
					if f != nil {
						c.walkTypeForDeclEdges(f.Type, srcMap, mod.FilePath, f.Span)
					}
				}
			case SymEnum:
				for _, v := range td.Variants {
					if v != nil {
						for _, pt := range v.Payload {
							c.walkTypeForDeclEdges(pt, srcMap, mod.FilePath, v.Span)
						}
					}
				}
			case SymTypeWrapper:
				c.walkTypeForDeclEdges(td.InnerType, srcMap, mod.FilePath, td.Span)
			case SymActor:
				for _, cp := range td.CtorParams {
					if cp != nil {
						c.walkTypeForDeclEdges(cp.Type, srcMap, mod.FilePath, td.Span)
					}
				}
				for _, st := range td.States {
					if st != nil {
						c.walkTypeForDeclEdges(st.Type, srcMap, mod.FilePath, st.Span)
					}
				}
			}
		}

		for _, name := range mod.FnOrder {
			sig := mod.Fns[name]
			if sig == nil || sig.Decl == nil || sig.Decl.Body == nil {
				continue
			}
			srcMap := buildFnSrcMap(nil, sig)
			c.walkExprsForCallableEdges(mod, func(onExpr func(cst.Expr)) {
				walkBlockAST(sig.Decl.Body, nil, onExpr)
			}, srcMap)
		}

		for _, name := range mod.TypeOrder {
			td := mod.Types[name]
			if td == nil {
				continue
			}
			var ownerActor *TypeDeclInfo
			if td.Kind == SymActor {
				ownerActor = td
			}
			for _, m := range td.Methods {
				if m == nil || m.IsBuiltin || m.HostOp != stdembed.HostOpNone || m.Decl == nil || m.Decl.Body == nil {
					continue
				}
				srcMap := buildFnSrcMap(ownerActor, m)
				c.walkExprsForCallableEdges(mod, func(onExpr func(cst.Expr)) {
					walkBlockAST(m.Decl.Body, nil, onExpr)
				}, srcMap)
			}
		}

		if mod.File != nil {
			for _, decl := range mod.File.Decls {
				ad, ok := decl.(*cst.ActorDecl)
				if !ok || ad == nil {
					continue
				}
				td := mod.Types[ad.Name]
				if td == nil || td.Span != ad.Span {
					continue
				}
				srcMap := buildTypeSrcMap(td)
				for _, st := range ad.States {
					if st != nil && st.Init != nil {
						c.walkExprsForCallableEdges(mod, func(onExpr func(cst.Expr)) {
							walkExprAST(st.Init, nil, onExpr)
						}, srcMap)
					}
				}
			}
		}

		for _, imp := range mod.Impls {
			if imp == nil {
				continue
			}
			var ownerActor *TypeDeclInfo
			if imp.ForType != nil {
				if forTD := prog.LookupType(imp.ForType.Module, imp.ForType.Name); forTD != nil && forTD.Kind == SymActor {
					ownerActor = forTD
				}
			}
			for _, m := range imp.Methods {
				if m == nil || m.Decl == nil || m.Decl.Body == nil {
					continue
				}
				srcMap := buildFnSrcMap(ownerActor, m)
				c.walkExprsForCallableEdges(mod, func(onExpr func(cst.Expr)) {
					walkBlockAST(m.Decl.Body, nil, onExpr)
				}, srcMap)
			}
		}
	}

	// 3. Tarjan SCC over V_data; reject any SCC with an intra-SCC weight-1 edge.
	sccID := computeTarjanSCC(len(c.vertLabels), c.adj)
	reportedSCC := make(map[int]bool)
	for u := 0; u < len(c.vertLabels); u++ {
		for _, em := range c.edgeMeta[u] {
			if em.w == 1 && sccID[u] == sccID[em.to] && !reportedSCC[sccID[u]] {
				reportedSCC[sccID[u]] = true
				prog.Diagnostics = append(prog.Diagnostics, cst.Diagnostic{
					Code:     "SHR-TYPE-POLYREC",
					Severity: cst.SeverityError,
					File:     em.file,
					Span:     em.span,
					Message: fmt.Sprintf(
						"polymorphic recursion is not supported: type parameter `%s` recursively instantiates `%s` with a growing type",
						c.vertLabels[u], em.targetLabel,
					),
				})
			}
		}
	}
}

// -----------------------------------------------------------------------------
// Pass 2: Row-Variable SCC Boxing Computation (B5)
// -----------------------------------------------------------------------------

type rowVertKey struct {
	sig   *FnSig
	param string
}

type rowInstSite struct {
	inst   *RowInstantiation
	caller *FnSig
	callee *FnSig
	atoms  []EffectAtom
}

func computeRowSCCBoxing(prog *Program) {
	if prog == nil {
		return
	}
	mods := sortedProgramModules(prog)

	vertByKey := make(map[rowVertKey]int)
	var adj [][]directedEdge
	addVert := func(sig *FnSig, param string) int {
		k := rowVertKey{sig: sig, param: param}
		if id, ok := vertByKey[k]; ok {
			return id
		}
		id := len(adj)
		vertByKey[k] = id
		adj = append(adj, nil)
		return id
	}

	registerCallable := func(sig *FnSig) {
		if sig == nil || sig.IsBuiltin || sig.HostOp != stdembed.HostOpNone {
			return
		}
		for _, tp := range sig.TypeParams {
			if tp != nil && tp.IsEffectRow {
				addVert(sig, tp.Name)
			}
		}
	}

	// 1. Register V_row vertices (excluding effect op signatures, which are always boxed as `any`).
	for _, mod := range mods {
		for _, name := range mod.FnOrder {
			registerCallable(mod.Fns[name])
		}
		for _, name := range mod.TypeOrder {
			td := mod.Types[name]
			if td == nil {
				continue
			}
			if td.Kind != SymStruct && td.Kind != SymEnum && td.Kind != SymTypeWrapper && td.Kind != SymActor {
				continue
			}
			for _, m := range td.Methods {
				registerCallable(m)
			}
		}
		for _, imp := range mod.Impls {
			if imp == nil {
				continue
			}
			for _, m := range imp.Methods {
				registerCallable(m)
			}
		}
	}

	if len(adj) == 0 {
		return
	}

	var sites []rowInstSite

	collectFromBody := func(caller *FnSig, body *cst.BlockExpr) {
		if caller == nil || body == nil {
			return
		}
		walkBlockAST(body, nil, func(e cst.Expr) {
			if call, isCall := e.(*cst.CallExpr); isCall && call != nil {
				res := prog.CallTargets[call]
				if res != nil && res.Sig != nil && len(res.RowInstantiations) > 0 {
					if res.Kind == CallFn || res.Kind == CallAssocFn || res.Kind == CallMethod ||
						(res.Kind == CallInterfaceMethod && res.Impl != nil) {
						for i := range res.RowInstantiations {
							inst := &res.RowInstantiations[i]
							atoms := RuntimeAtoms(inst.Row)
							sites = append(sites, rowInstSite{
								inst:   inst,
								caller: caller,
								callee: res.Sig,
								atoms:  atoms,
							})
							dstV, okDst := vertByKey[rowVertKey{sig: res.Sig, param: inst.Param}]
							if !okDst {
								continue
							}
							w := 0
							if len(atoms) >= 2 {
								w = 1
							}
							for _, a := range atoms {
								if a.Kind == AtomRowVar {
									if srcV, okSrc := vertByKey[rowVertKey{sig: caller, param: a.Name}]; okSrc {
										adj[srcV] = append(adj[srcV], directedEdge{to: dstV, w: w})
									}
								}
							}
						}
					}
				}
			}
			if fnSig := prog.FnRefSigs[e]; fnSig != nil {
				if insts := prog.FnRefRowInsts[e]; len(insts) > 0 {
					for i := range insts {
						inst := &insts[i]
						atoms := RuntimeAtoms(inst.Row)
						sites = append(sites, rowInstSite{
							inst:   inst,
							caller: caller,
							callee: fnSig,
							atoms:  atoms,
						})
						dstV, okDst := vertByKey[rowVertKey{sig: fnSig, param: inst.Param}]
						if !okDst {
							continue
						}
						w := 0
						if len(atoms) >= 2 {
							w = 1
						}
						for _, a := range atoms {
							if a.Kind == AtomRowVar {
								if srcV, okSrc := vertByKey[rowVertKey{sig: caller, param: a.Name}]; okSrc {
									adj[srcV] = append(adj[srcV], directedEdge{to: dstV, w: w})
								}
							}
						}
					}
				}
			}
		})
	}

	// 2. Collect E_row edges across all callable bodies.
	for _, mod := range mods {
		for _, name := range mod.FnOrder {
			if sig := mod.Fns[name]; sig != nil && sig.Decl != nil {
				collectFromBody(sig, sig.Decl.Body)
			}
		}
		for _, name := range mod.TypeOrder {
			td := mod.Types[name]
			if td == nil {
				continue
			}
			if td.Kind != SymStruct && td.Kind != SymEnum && td.Kind != SymTypeWrapper && td.Kind != SymActor {
				continue
			}
			for _, m := range td.Methods {
				if m != nil && !m.IsBuiltin && m.HostOp == stdembed.HostOpNone && m.Decl != nil {
					collectFromBody(m, m.Decl.Body)
				}
			}
		}
		for _, imp := range mod.Impls {
			if imp == nil {
				continue
			}
			for _, m := range imp.Methods {
				if m != nil && m.Decl != nil {
					collectFromBody(m, m.Decl.Body)
				}
			}
		}
	}

	// 3. Tarjan SCC over V_row and mark intra-SCC expansive row edges as Boxed.
	sccID := computeTarjanSCC(len(adj), adj)
	for _, site := range sites {
		if len(site.atoms) < 2 {
			continue
		}
		dstV, okDst := vertByKey[rowVertKey{sig: site.callee, param: site.inst.Param}]
		if !okDst {
			continue
		}
		for _, a := range site.atoms {
			if a.Kind != AtomRowVar {
				continue
			}
			if srcV, okSrc := vertByKey[rowVertKey{sig: site.caller, param: a.Name}]; okSrc && sccID[srcV] == sccID[dstV] {
				site.inst.Boxed = true
				break
			}
		}
	}
}

// -----------------------------------------------------------------------------
// Pass 3: Static Actor Representation Adaptation Rejection (SHR-TYPE-ACTOR-ADAPT, B4)
// -----------------------------------------------------------------------------

// canonicalEvKey computes the exact canonical Go evidence representation key
// matching codegen's arity and tuple field-label rules.
func canonicalEvKey(row *EffectRow, rowSubst map[string]*EffectRow, boxed map[string]bool) string {
	return canonicalEvKeyWithOuter(row, rowSubst, boxed, nil)
}

func canonicalEvKeyWithOuter(row *EffectRow, rowSubst map[string]*EffectRow, boxed map[string]bool, outerBoxed map[string]bool) string {
	atoms := RuntimeAtoms(row)
	if len(atoms) == 0 {
		return "struct{}"
	}
	if len(atoms) == 1 {
		a := atoms[0]
		switch a.Kind {
		case AtomNamed:
			return "eff:" + a.Module + "." + a.Name
		case AtomRowVar:
			if boxed != nil && boxed[a.Name] {
				return "any"
			}
			if rowSubst != nil {
				if sub, ok := rowSubst[a.Name]; ok {
					return canonicalEvKeyWithOuter(sub, nil, outerBoxed, nil)
				}
			}
			return "row:" + a.Name
		}
		return "struct{}"
	}
	parts := make([]string, len(atoms))
	for i, a := range atoms {
		switch a.Kind {
		case AtomNamed:
			parts[i] = "N:" + a.Module + "." + a.Name
		case AtomRowVar:
			var inner string
			if boxed != nil && boxed[a.Name] {
				inner = "any"
			} else if rowSubst != nil {
				if sub, ok := rowSubst[a.Name]; ok {
					inner = canonicalEvKeyWithOuter(sub, nil, outerBoxed, nil)
				} else {
					inner = "row:" + a.Name
				}
			} else {
				inner = "row:" + a.Name
			}
			parts[i] = "R:" + a.Name + "=" + inner
		}
	}
	return "tuple{" + strings.Join(parts, ",") + "}"
}

type actorAdaptChecker struct {
	prog *Program
}

func (c *actorAdaptChecker) typeContainsActor(t Type) bool {
	return c.typeContainsActorRec(t, make(map[string]bool))
}

func (c *actorAdaptChecker) typeContainsActorRec(t Type, visited map[string]bool) bool {
	if t == nil {
		return false
	}
	switch v := Prune(t).(type) {
	case *NamedType:
		if v.Kind == SymActor {
			return true
		}
		for _, a := range v.Args {
			if c.typeContainsActorRec(a, visited) {
				return true
			}
		}
		key := namedTypeKey(v.Module, v.Name)
		if visited[key] {
			return false
		}
		decl := c.prog.LookupType(v.Module, v.Name)
		if decl == nil {
			return false
		}
		if decl.Kind == SymActor {
			return true
		}
		visited[key] = true
		switch decl.Kind {
		case SymStruct:
			for _, f := range decl.Fields {
				if f != nil {
					ft := substituteTypeParams(f.Type, decl.TypeParams, v.Args)
					if c.typeContainsActorRec(ft, visited) {
						return true
					}
				}
			}
		case SymEnum:
			for _, vr := range decl.Variants {
				if vr != nil {
					for _, pt := range vr.Payload {
						sub := substituteTypeParams(pt, decl.TypeParams, v.Args)
						if c.typeContainsActorRec(sub, visited) {
							return true
						}
					}
				}
			}
		case SymTypeWrapper:
			inner := substituteTypeParams(decl.InnerType, decl.TypeParams, v.Args)
			if c.typeContainsActorRec(inner, visited) {
				return true
			}
		}
		return false
	case *FnType:
		for _, p := range v.Params {
			if c.typeContainsActorRec(p.Type, visited) {
				return true
			}
		}
		return c.typeContainsActorRec(v.Return, visited)
	default:
		return false
	}
}

func (c *actorAdaptChecker) checkTypePair(
	src Type, srcSubst map[string]*EffectRow, srcBoxed map[string]bool, srcOuterBoxed map[string]bool,
	dst Type, dstSubst map[string]*EffectRow, dstBoxed map[string]bool, dstOuterBoxed map[string]bool,
	insideActor bool,
	visited map[string]bool,
	file string, span cst.Span,
) bool {
	src = Prune(src)
	dst = Prune(dst)
	if src == nil || dst == nil || IsErrorType(src) || IsErrorType(dst) {
		return false
	}

	if insideActor {
		switch sv := src.(type) {
		case *FnType:
			dv, ok := dst.(*FnType)
			if !ok || len(sv.Params) != len(dv.Params) {
				return false
			}
			srcKey := canonicalEvKeyWithOuter(sv.Effects, srcSubst, srcBoxed, srcOuterBoxed)
			dstKey := canonicalEvKeyWithOuter(dv.Effects, dstSubst, dstBoxed, dstOuterBoxed)
			if srcKey != dstKey {
				c.prog.Diagnostics = append(c.prog.Diagnostics, cst.Diagnostic{
					Code:     "SHR-TYPE-ACTOR-ADAPT",
					Severity: cst.SeverityError,
					File:     file,
					Span:     span,
					Message: fmt.Sprintf(
						"cannot adapt actor type parameter evidence representation from `%s` to `%s` across actor boundary",
						srcKey, dstKey,
					),
				})
				return true
			}
			for i := range sv.Params {
				if c.checkTypePair(sv.Params[i].Type, srcSubst, srcBoxed, srcOuterBoxed, dv.Params[i].Type, dstSubst, dstBoxed, dstOuterBoxed, true, visited, file, span) {
					return true
				}
			}
			return c.checkTypePair(sv.Return, srcSubst, srcBoxed, srcOuterBoxed, dv.Return, dstSubst, dstBoxed, dstOuterBoxed, true, visited, file, span)

		case *NamedType:
			dv, ok := dst.(*NamedType)
			if !ok || sv.Module != dv.Module || sv.Name != dv.Name || len(sv.Args) != len(dv.Args) {
				return false
			}
			for i := range sv.Args {
				if c.checkTypePair(sv.Args[i], srcSubst, srcBoxed, srcOuterBoxed, dv.Args[i], dstSubst, dstBoxed, dstOuterBoxed, true, visited, file, span) {
					return true
				}
			}
			key := "in:" + namedTypeKey(sv.Module, sv.Name)
			if visited[key] {
				return false
			}
			decl := c.prog.LookupType(sv.Module, sv.Name)
			if decl == nil {
				return false
			}
			visited[key] = true
			defer delete(visited, key)
			switch decl.Kind {
			case SymStruct:
				for _, f := range decl.Fields {
					if f != nil {
						sf := substituteTypeParams(f.Type, decl.TypeParams, sv.Args)
						df := substituteTypeParams(f.Type, decl.TypeParams, dv.Args)
						if c.checkTypePair(sf, srcSubst, srcBoxed, srcOuterBoxed, df, dstSubst, dstBoxed, dstOuterBoxed, true, visited, file, span) {
							return true
						}
					}
				}
			case SymEnum:
				for _, vr := range decl.Variants {
					if vr != nil {
						for _, pt := range vr.Payload {
							sp := substituteTypeParams(pt, decl.TypeParams, sv.Args)
							dp := substituteTypeParams(pt, decl.TypeParams, dv.Args)
							if c.checkTypePair(sp, srcSubst, srcBoxed, srcOuterBoxed, dp, dstSubst, dstBoxed, dstOuterBoxed, true, visited, file, span) {
								return true
							}
						}
					}
				}
			case SymTypeWrapper:
				si := substituteTypeParams(decl.InnerType, decl.TypeParams, sv.Args)
				di := substituteTypeParams(decl.InnerType, decl.TypeParams, dv.Args)
				if c.checkTypePair(si, srcSubst, srcBoxed, srcOuterBoxed, di, dstSubst, dstBoxed, dstOuterBoxed, true, visited, file, span) {
					return true
				}
			}
		}
		return false
	}

	// Not yet inside a SymActor: quick-skip if neither side contains an actor.
	if !c.typeContainsActor(src) && !c.typeContainsActor(dst) {
		return false
	}

	switch sv := src.(type) {
	case *NamedType:
		dv, ok := dst.(*NamedType)
		if !ok || sv.Module != dv.Module || sv.Name != dv.Name || len(sv.Args) != len(dv.Args) {
			return false
		}
		if sv.Kind == SymActor || dv.Kind == SymActor {
			for i := range sv.Args {
				if c.checkTypePair(sv.Args[i], srcSubst, srcBoxed, srcOuterBoxed, dv.Args[i], dstSubst, dstBoxed, dstOuterBoxed, true, visited, file, span) {
					return true
				}
			}
			return false
		}
		for i := range sv.Args {
			if c.checkTypePair(sv.Args[i], srcSubst, srcBoxed, srcOuterBoxed, dv.Args[i], dstSubst, dstBoxed, dstOuterBoxed, false, visited, file, span) {
				return true
			}
		}
		key := "out:" + namedTypeKey(sv.Module, sv.Name)
		if visited[key] {
			return false
		}
		decl := c.prog.LookupType(sv.Module, sv.Name)
		if decl == nil {
			return false
		}
		visited[key] = true
		defer delete(visited, key)
		switch decl.Kind {
		case SymStruct:
			for _, f := range decl.Fields {
				if f != nil {
					sf := substituteTypeParams(f.Type, decl.TypeParams, sv.Args)
					df := substituteTypeParams(f.Type, decl.TypeParams, dv.Args)
					if c.checkTypePair(sf, srcSubst, srcBoxed, srcOuterBoxed, df, dstSubst, dstBoxed, dstOuterBoxed, false, visited, file, span) {
						return true
					}
				}
			}
		case SymEnum:
			for _, vr := range decl.Variants {
				if vr != nil {
					for _, pt := range vr.Payload {
						sp := substituteTypeParams(pt, decl.TypeParams, sv.Args)
						dp := substituteTypeParams(pt, decl.TypeParams, dv.Args)
						if c.checkTypePair(sp, srcSubst, srcBoxed, srcOuterBoxed, dp, dstSubst, dstBoxed, dstOuterBoxed, false, visited, file, span) {
							return true
						}
					}
				}
			}
		case SymTypeWrapper:
			si := substituteTypeParams(decl.InnerType, decl.TypeParams, sv.Args)
			di := substituteTypeParams(decl.InnerType, decl.TypeParams, dv.Args)
			if c.checkTypePair(si, srcSubst, srcBoxed, srcOuterBoxed, di, dstSubst, dstBoxed, dstOuterBoxed, false, visited, file, span) {
				return true
			}
		}

	case *FnType:
		dv, ok := dst.(*FnType)
		if !ok || len(sv.Params) != len(dv.Params) {
			return false
		}
		for i := range sv.Params {
			if c.checkTypePair(sv.Params[i].Type, srcSubst, srcBoxed, srcOuterBoxed, dv.Params[i].Type, dstSubst, dstBoxed, dstOuterBoxed, false, visited, file, span) {
				return true
			}
		}
		return c.checkTypePair(sv.Return, srcSubst, srcBoxed, srcOuterBoxed, dv.Return, dstSubst, dstBoxed, dstOuterBoxed, false, visited, file, span)
	}

	return false
}

func (c *actorAdaptChecker) checkSite(
	src Type, srcSubst map[string]*EffectRow, srcBoxed map[string]bool, srcOuterBoxed map[string]bool,
	dst Type, dstSubst map[string]*EffectRow, dstBoxed map[string]bool, dstOuterBoxed map[string]bool,
	file string, span cst.Span,
) {
	c.checkTypePair(src, srcSubst, srcBoxed, srcOuterBoxed, dst, dstSubst, dstBoxed, dstOuterBoxed, false, make(map[string]bool), file, span)
}

func (c *actorAdaptChecker) checkBlock(mod *Module, b *cst.BlockExpr, retType Type, callerBoxed map[string]bool) {
	if b == nil {
		return
	}
	for _, st := range b.Stmts {
		c.checkStmt(mod, st, retType, callerBoxed)
	}
}

func (c *actorAdaptChecker) checkStmt(mod *Module, stmt cst.Stmt, retType Type, callerBoxed map[string]bool) {
	if stmt == nil {
		return
	}
	switch s := stmt.(type) {
	case *cst.LetStmt:
		c.checkExpr(mod, s.Value, retType, callerBoxed)
		if s.Type != nil && s.Value != nil && !c.prog.ExprDiverges[s.Value] {
			c.checkSite(c.prog.ExprTypes[s.Value], nil, callerBoxed, nil, c.prog.LetTypes[s], nil, callerBoxed, nil, mod.FilePath, s.Value.NodeSpan())
		}
	case *cst.AssignStmt:
		c.checkExpr(mod, s.Target, retType, callerBoxed)
		c.checkExpr(mod, s.Value, retType, callerBoxed)
		if s.Target != nil && s.Value != nil && !c.prog.ExprDiverges[s.Value] {
			c.checkSite(c.prog.ExprTypes[s.Value], nil, callerBoxed, nil, c.prog.ExprTypes[s.Target], nil, callerBoxed, nil, mod.FilePath, s.Value.NodeSpan())
		}
	case *cst.ReturnStmt:
		c.checkExpr(mod, s.Value, retType, callerBoxed)
		if s.Value != nil && retType != nil && !c.prog.ExprDiverges[s.Value] {
			c.checkSite(c.prog.ExprTypes[s.Value], nil, callerBoxed, nil, retType, nil, callerBoxed, nil, mod.FilePath, s.Value.NodeSpan())
		}
	case *cst.WhileStmt:
		c.checkExpr(mod, s.Cond, retType, callerBoxed)
		for _, cl := range s.Contracts {
			if cl != nil {
				c.checkExpr(mod, cl.Expr, retType, callerBoxed)
			}
		}
		c.checkBlock(mod, s.Body, retType, callerBoxed)
	case *cst.ForStmt:
		c.checkExpr(mod, s.Iter, retType, callerBoxed)
		for _, cl := range s.Contracts {
			if cl != nil {
				c.checkExpr(mod, cl.Expr, retType, callerBoxed)
			}
		}
		c.checkBlock(mod, s.Body, retType, callerBoxed)
	case *cst.AssertStmt:
		c.checkExpr(mod, s.Expr, retType, callerBoxed)
	case *cst.ExprStmt:
		c.checkExpr(mod, s.Expr, retType, callerBoxed)
	}
}

func (c *actorAdaptChecker) checkExpr(mod *Module, expr cst.Expr, retType Type, callerBoxed map[string]bool) {
	if expr == nil {
		return
	}

	// Check FnRef sites.
	if sig := c.prog.FnRefSigs[expr]; sig != nil {
		c.checkFnRefSite(mod, expr, sig, callerBoxed)
	}

	switch e := expr.(type) {
	case *cst.ParenExpr:
		c.checkExpr(mod, e.Inner, retType, callerBoxed)
	case *cst.ListLit:
		for _, el := range e.Elements {
			c.checkExpr(mod, el, retType, callerBoxed)
		}
		if elemType, ok := IsListType(c.prog.ExprTypes[e]); ok {
			for _, el := range e.Elements {
				if el != nil && !c.prog.ExprDiverges[el] {
					c.checkSite(c.prog.ExprTypes[el], nil, callerBoxed, nil, elemType, nil, callerBoxed, nil, mod.FilePath, el.NodeSpan())
				}
			}
		}
	case *cst.StructLit:
		for _, f := range e.Fields {
			if f != nil {
				c.checkExpr(mod, f.Value, retType, callerBoxed)
			}
		}
		if nt, ok := Prune(c.prog.ExprTypes[e]).(*NamedType); ok {
			if td := c.prog.LookupType(nt.Module, nt.Name); td != nil && td.Kind == SymStruct {
				for _, lf := range e.Fields {
					if lf == nil || lf.Value == nil || c.prog.ExprDiverges[lf.Value] {
						continue
					}
					for _, fi := range td.Fields {
						if fi != nil && fi.Name == lf.Name {
							expFT := substituteTypeParams(fi.Type, td.TypeParams, nt.Args)
							c.checkSite(c.prog.ExprTypes[lf.Value], nil, callerBoxed, nil, expFT, nil, callerBoxed, nil, mod.FilePath, lf.Value.NodeSpan())
							break
						}
					}
				}
			}
		}
	case *cst.UnaryExpr:
		c.checkExpr(mod, e.Operand, retType, callerBoxed)
	case *cst.BinaryExpr:
		c.checkExpr(mod, e.Left, retType, callerBoxed)
		c.checkExpr(mod, e.Right, retType, callerBoxed)
	case *cst.RangeExpr:
		c.checkExpr(mod, e.Start, retType, callerBoxed)
		c.checkExpr(mod, e.End, retType, callerBoxed)
	case *cst.IndexExpr:
		c.checkExpr(mod, e.X, retType, callerBoxed)
		c.checkExpr(mod, e.Index, retType, callerBoxed)
	case *cst.FieldExpr:
		c.checkExpr(mod, e.X, retType, callerBoxed)
	case *cst.CallExpr:
		c.checkExpr(mod, e.Callee, retType, callerBoxed)
		for _, a := range e.Args {
			if a != nil {
				c.checkExpr(mod, a.Value, retType, callerBoxed)
			}
		}
		c.checkCallSite(mod, e, callerBoxed)
	case *cst.AwaitExpr:
		c.checkExpr(mod, e.X, retType, callerBoxed)
	case *cst.TryExpr:
		c.checkExpr(mod, e.X, retType, callerBoxed)
	case *cst.BlockExpr:
		c.checkBlock(mod, e, retType, callerBoxed)
	case *cst.IfExpr:
		c.checkExpr(mod, e.Cond, retType, callerBoxed)
		c.checkBlock(mod, e.Then, retType, callerBoxed)
		c.checkExpr(mod, e.Else, retType, callerBoxed)
		if e.Else != nil {
			resT := c.prog.ExprTypes[e]
			if !c.prog.ExprDiverges[e.Then] {
				c.checkSite(c.prog.ExprTypes[e.Then], nil, callerBoxed, nil, resT, nil, callerBoxed, nil, mod.FilePath, e.Then.NodeSpan())
			}
			if !c.prog.ExprDiverges[e.Else] {
				c.checkSite(c.prog.ExprTypes[e.Else], nil, callerBoxed, nil, resT, nil, callerBoxed, nil, mod.FilePath, e.Else.NodeSpan())
			}
		}
	case *cst.MatchExpr:
		c.checkExpr(mod, e.Scrutinee, retType, callerBoxed)
		resT := c.prog.ExprTypes[e]
		for _, arm := range e.Arms {
			if arm == nil {
				continue
			}
			c.checkExpr(mod, arm.Body, retType, callerBoxed)
			if arm.Body != nil && !c.prog.ExprDiverges[arm.Body] {
				c.checkSite(c.prog.ExprTypes[arm.Body], nil, callerBoxed, nil, resT, nil, callerBoxed, nil, mod.FilePath, arm.Body.NodeSpan())
			}
		}
	case *cst.WithExpr:
		for _, b := range e.Bindings {
			if b != nil {
				c.checkExpr(mod, b.Handler, retType, callerBoxed)
			}
		}
		c.checkBlock(mod, e.Body, retType, callerBoxed)
	case *cst.TaskScopeExpr:
		c.checkBlock(mod, e.Body, retType, callerBoxed)
	case *cst.SpawnExpr:
		c.checkBlock(mod, e.Body, retType, callerBoxed)
	case *cst.ClosureExpr:
		var clRet Type
		if fnT, ok := Prune(c.prog.ExprTypes[e]).(*FnType); ok {
			clRet = fnT.Return
		}
		c.checkExpr(mod, e.Body, clRet, callerBoxed)
	case *cst.ReturnExpr:
		c.checkExpr(mod, e.Value, retType, callerBoxed)
		if e.Value != nil && retType != nil && !c.prog.ExprDiverges[e.Value] {
			c.checkSite(c.prog.ExprTypes[e.Value], nil, callerBoxed, nil, retType, nil, callerBoxed, nil, mod.FilePath, e.Value.NodeSpan())
		}
	case *cst.QuantifierExpr:
		c.checkExpr(mod, e.Domain, retType, callerBoxed)
		c.checkExpr(mod, e.Body, retType, callerBoxed)
	}
}

func (c *actorAdaptChecker) checkFnRefSite(mod *Module, expr cst.Expr, sig *FnSig, callerBoxed map[string]bool) {
	insts := c.prog.FnRefTypeInsts[expr]
	dataSubst := bindTypeParamsMap(sig.TypeParams, insts)

	var refRowSubst map[string]*EffectRow
	var refBoxed map[string]bool
	if rinsts := c.prog.FnRefRowInsts[expr]; len(rinsts) > 0 {
		refRowSubst = make(map[string]*EffectRow, len(rinsts))
		for _, ri := range rinsts {
			refRowSubst[ri.Param] = ri.Row
			if ri.Boxed {
				if refBoxed == nil {
					refBoxed = make(map[string]bool)
				}
				refBoxed[ri.Param] = true
			}
		}
	}

	params := make([]FnParamType, 0, len(sig.Params))
	for _, p := range sig.Params {
		if p != nil && !p.IsSelf {
			params = append(params, FnParamType{
				Name:    p.Name,
				Type:    substTypeByMap(p.Type, dataSubst),
				Mutable: p.Mutable,
			})
		}
	}
	sigFnType := &FnType{
		Params:  params,
		Return:  substTypeByMap(sig.Return, dataSubst),
		Effects: sig.Effects,
	}
	c.checkSite(sigFnType, refRowSubst, refBoxed, callerBoxed, c.prog.ExprTypes[expr], nil, callerBoxed, nil, mod.FilePath, expr.NodeSpan())
}

func (c *actorAdaptChecker) checkCallSite(mod *Module, call *cst.CallExpr, callerBoxed map[string]bool) {
	res := c.prog.CallTargets[call]
	if res == nil {
		return
	}
	switch res.Kind {
	case CallFn, CallAssocFn, CallMethod, CallEffectOp, CallInterfaceMethod:
		if res.Sig == nil {
			return
		}
		sig := res.Sig
		dataSubst := bindTypeParamsMap(sig.TypeParams, res.TypeInstantiations)
		if res.Kind == CallMethod || res.Kind == CallInterfaceMethod {
			if fe, ok := unwrapParenExpr(call.Callee).(*cst.FieldExpr); ok && fe != nil {
				if recvNT, ok := Prune(c.prog.ExprTypes[fe.X]).(*NamedType); ok {
					if ownerTD := c.prog.LookupType(recvNT.Module, recvNT.Name); ownerTD != nil && len(ownerTD.TypeParams) > 0 {
						ownerMap := bindTypeParamsMap(ownerTD.TypeParams, recvNT.Args)
						if len(ownerMap) > 0 {
							if dataSubst == nil {
								dataSubst = make(map[string]Type, len(ownerMap))
							}
							argIdx := 0
							for _, tp := range ownerTD.TypeParams {
								if tp == nil || tp.IsEffectRow {
									continue
								}
								if _, exists := dataSubst[tp.Name]; !exists && argIdx < len(recvNT.Args) {
									dataSubst[tp.Name] = recvNT.Args[argIdx]
								}
								argIdx++
							}
						}
					}
				}
			}
		}

		var calleeRowSubst map[string]*EffectRow
		var calleeBoxed map[string]bool
		if len(res.RowInstantiations) > 0 {
			calleeRowSubst = make(map[string]*EffectRow, len(res.RowInstantiations))
			for _, ri := range res.RowInstantiations {
				calleeRowSubst[ri.Param] = ri.Row
				if ri.Boxed {
					if calleeBoxed == nil {
						calleeBoxed = make(map[string]bool)
					}
					calleeBoxed[ri.Param] = true
				}
			}
		}
		// For CallEffectOp, mark ALL op-level `<effects R>` row params as boxed (`any`).
		if res.Kind == CallEffectOp {
			for _, tp := range sig.TypeParams {
				if tp != nil && tp.IsEffectRow {
					if calleeBoxed == nil {
						calleeBoxed = make(map[string]bool)
					}
					calleeBoxed[tp.Name] = true
				}
			}
		}

		// Receiver check for explicit `self` parameter type.
		if (res.Kind == CallMethod || res.Kind == CallInterfaceMethod) && sig.HasSelf && len(sig.Params) > 0 && sig.Params[0] != nil && sig.Params[0].Type != nil {
			if fe, ok := unwrapParenExpr(call.Callee).(*cst.FieldExpr); ok && fe != nil && !c.prog.ExprDiverges[fe.X] {
				dstSelf := substTypeByMap(sig.Params[0].Type, dataSubst)
				c.checkSite(c.prog.ExprTypes[fe.X], nil, callerBoxed, nil, dstSelf, calleeRowSubst, calleeBoxed, callerBoxed, mod.FilePath, fe.X.NodeSpan())
			}
		}

		// Argument direction.
		params := nonSelfParams(sig.Params)
		for i, arg := range call.Args {
			if arg == nil || arg.Value == nil || i >= len(params) || c.prog.ExprDiverges[arg.Value] {
				continue
			}
			dstParam := substTypeByMap(params[i].Type, dataSubst)
			c.checkSite(c.prog.ExprTypes[arg.Value], nil, callerBoxed, nil, dstParam, calleeRowSubst, calleeBoxed, callerBoxed, mod.FilePath, arg.Value.NodeSpan())
		}

		// Return direction.
		if !c.prog.ExprDiverges[call] {
			srcRet := substTypeByMap(sig.Return, dataSubst)
			c.checkSite(srcRet, calleeRowSubst, calleeBoxed, callerBoxed, c.prog.ExprTypes[call], nil, callerBoxed, nil, mod.FilePath, call.Span)
		}

	case CallClosure:
		fnT, ok := Prune(c.prog.ExprTypes[call.Callee]).(*FnType)
		if !ok || fnT == nil {
			return
		}
		for i, arg := range call.Args {
			if arg == nil || arg.Value == nil || i >= len(fnT.Params) || c.prog.ExprDiverges[arg.Value] {
				continue
			}
			c.checkSite(c.prog.ExprTypes[arg.Value], nil, callerBoxed, nil, fnT.Params[i].Type, nil, callerBoxed, nil, mod.FilePath, arg.Value.NodeSpan())
		}
		if !c.prog.ExprDiverges[call] {
			c.checkSite(fnT.Return, nil, callerBoxed, nil, c.prog.ExprTypes[call], nil, callerBoxed, nil, mod.FilePath, call.Span)
		}

	case CallVariant:
		enumTD := c.prog.LookupType(res.Module, res.ReceiverType)
		if enumTD == nil {
			return
		}
		var variant *VariantInfo
		for _, v := range enumTD.Variants {
			if v != nil && v.Name == res.Name {
				variant = v
				break
			}
		}
		if variant == nil {
			return
		}
		dataSubst := bindTypeParamsMap(enumTD.TypeParams, res.TypeInstantiations)
		for i, arg := range call.Args {
			if arg == nil || arg.Value == nil || i >= len(variant.Payload) || c.prog.ExprDiverges[arg.Value] {
				continue
			}
			dstPayload := substTypeByMap(variant.Payload[i], dataSubst)
			c.checkSite(c.prog.ExprTypes[arg.Value], nil, callerBoxed, nil, dstPayload, nil, callerBoxed, nil, mod.FilePath, arg.Value.NodeSpan())
		}

	case CallActorCtor:
		actorTD := c.prog.LookupType(res.Module, res.Name)
		if actorTD == nil {
			return
		}
		dataSubst := bindTypeParamsMap(actorTD.TypeParams, res.TypeInstantiations)
		for i, arg := range call.Args {
			if arg == nil || arg.Value == nil || i >= len(actorTD.CtorParams) || c.prog.ExprDiverges[arg.Value] {
				continue
			}
			dstParam := substTypeByMap(actorTD.CtorParams[i].Type, dataSubst)
			c.checkSite(c.prog.ExprTypes[arg.Value], nil, callerBoxed, nil, dstParam, nil, callerBoxed, nil, mod.FilePath, arg.Value.NodeSpan())
		}
	}
}

func checkActorRepresentationAdapt(prog *Program) {
	if prog == nil {
		return
	}
	c := &actorAdaptChecker{prog: prog}
	mods := sortedProgramModules(prog)

	for _, mod := range mods {
		for _, name := range mod.FnOrder {
			sig := mod.Fns[name]
			if sig != nil && sig.Decl != nil && sig.Decl.Body != nil {
				c.checkBlock(mod, sig.Decl.Body, sig.Return, nil)
			}
		}
		for _, name := range mod.TypeOrder {
			td := mod.Types[name]
			if td == nil {
				continue
			}
			if td.Kind != SymStruct && td.Kind != SymEnum && td.Kind != SymTypeWrapper && td.Kind != SymActor {
				continue
			}
			for _, m := range td.Methods {
				if m != nil && !m.IsBuiltin && m.HostOp == stdembed.HostOpNone && m.Decl != nil && m.Decl.Body != nil {
					c.checkBlock(mod, m.Decl.Body, m.Return, nil)
				}
			}
		}
		for _, imp := range mod.Impls {
			if imp == nil {
				continue
			}
			isEffectImpl := imp.Target != nil && imp.Target.Kind == SymEffect
			for _, m := range imp.Methods {
				if m == nil || m.Decl == nil || m.Decl.Body == nil {
					continue
				}
				var callerBoxed map[string]bool
				if isEffectImpl {
					for _, tp := range m.TypeParams {
						if tp != nil && tp.IsEffectRow {
							if callerBoxed == nil {
								callerBoxed = make(map[string]bool)
							}
							callerBoxed[tp.Name] = true
						}
					}
				}
				c.checkBlock(mod, m.Decl.Body, m.Return, callerBoxed)
			}
		}
		if mod.File != nil {
			for _, decl := range mod.File.Decls {
				switch d := decl.(type) {
				case *cst.ConstDecl:
					if d != nil && d.Value != nil {
						c.checkExpr(mod, d.Value, mod.Consts[d.Name], nil)
					}
				case *cst.ActorDecl:
					if d == nil {
						continue
					}
					td := mod.Types[d.Name]
					if td == nil || td.Span != d.Span {
						continue
					}
					for i, st := range d.States {
						if st != nil && st.Init != nil {
							var stType Type
							if i < len(td.States) && td.States[i] != nil {
								stType = td.States[i].Type
							}
							c.checkExpr(mod, st.Init, nil, nil)
							if stType != nil && !c.prog.ExprDiverges[st.Init] {
								c.checkSite(c.prog.ExprTypes[st.Init], nil, nil, nil, stType, nil, nil, nil, mod.FilePath, st.Init.NodeSpan())
							}
						}
					}
				}
			}
		}
	}
}
