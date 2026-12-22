package sir

import (
	"slices"
	"strings"

	"github.com/sheerlang/sheer/internal/cst"
)

// -----------------------------------------------------------------------------
// Pass 4c: Inductive Inhabitation Check (SHR-TYPE-UNINHABITED)
// -----------------------------------------------------------------------------
//
// Computes the deterministic monotone Boolean-lattice Least Fixed Point (LFP)
// over finite abstract states (D, beta_1..beta_k), where k is the number of
// non-effect-row type parameters of nominal declaration D and beta_j in
// {false, true} represents whether the j-th type argument is inhabited.
//
// Zero raw Go map iterations are used anywhere in this pass; all traversals
// proceed over deterministically ordered slices.

type inhabStateKey struct {
	decl *TypeDeclInfo
	bits string // length k; '1' = true, '0' = false
}

type inhabSolver struct {
	prog        *Program
	assumedTrue map[*TypeDeclInfo]bool
	states      []inhabStateKey
	stateIndex  map[inhabStateKey]int
	val         []bool
}

func newInhabSolver(prog *Program, assumedTrue map[*TypeDeclInfo]bool) *inhabSolver {
	return &inhabSolver{
		prog:        prog,
		assumedTrue: assumedTrue,
		stateIndex:  make(map[inhabStateKey]int),
	}
}

func allTrueBits(k int) string {
	if k <= 0 {
		return ""
	}
	return strings.Repeat("1", k)
}

func (s *inhabSolver) register(decl *TypeDeclInfo, bits string) int {
	key := inhabStateKey{decl: decl, bits: bits}
	if idx, ok := s.stateIndex[key]; ok {
		return idx
	}
	idx := len(s.states)
	s.states = append(s.states, key)
	s.val = append(s.val, false)
	s.stateIndex[key] = idx
	return idx
}

func (s *inhabSolver) solve() {
	for {
		changed := false
		// Note: len(s.states) may grow monotonically during iteration as new
		// abstract states are demand-registered; iterating with index covers
		// newly appended states deterministically.
		for idx := 0; idx < len(s.states); idx++ {
			if s.val[idx] {
				continue
			}
			prevLen := len(s.states)
			if s.evalDeclState(s.states[idx]) {
				s.val[idx] = true
				changed = true
			} else if len(s.states) != prevLen {
				changed = true
			}
		}
		if !changed {
			return
		}
	}
}

func (s *inhabSolver) evalAllTrue(t Type) bool {
	for {
		prevLen := len(s.states)
		res := s.evalType(t, nil)
		if len(s.states) == prevLen {
			return res
		}
		s.solve()
	}
}

func (s *inhabSolver) evalDeclState(st inhabStateKey) bool {
	td := st.decl
	if td == nil {
		return true
	}
	if s.assumedTrue != nil && s.assumedTrue[td] {
		return true
	}

	var rho map[string]bool
	if len(st.bits) > 0 && len(td.TypeParams) > 0 {
		rho = make(map[string]bool, len(st.bits))
		dataIdx := 0
		for _, tp := range td.TypeParams {
			if tp == nil || tp.IsEffectRow {
				continue
			}
			if dataIdx < len(st.bits) {
				rho[tp.Name] = st.bits[dataIdx] == '1'
			} else {
				rho[tp.Name] = true
			}
			dataIdx++
		}
	}

	switch td.Kind {
	case SymStruct:
		for _, f := range td.Fields {
			if f == nil {
				continue
			}
			if !s.evalType(f.Type, rho) {
				return false
			}
		}
		return true

	case SymTypeWrapper:
		return s.evalType(td.InnerType, rho)

	case SymEnum:
		for _, vr := range td.Variants {
			if vr == nil {
				continue
			}
			variantOK := true
			for _, pt := range vr.Payload {
				if !s.evalType(pt, rho) {
					variantOK = false
					break
				}
			}
			if variantOK {
				return true
			}
		}
		return false

	case SymActor:
		// Opus L4: an actor is inhabited iff ALL constructor parameters AND
		// ALL actor state fields are inhabited.
		for _, p := range td.CtorParams {
			if p == nil {
				continue
			}
			if !s.evalType(p.Type, rho) {
				return false
			}
		}
		for _, sf := range td.States {
			if sf == nil {
				continue
			}
			if !s.evalType(sf.Type, rho) {
				return false
			}
		}
		return true

	default:
		// SymEffect, SymInterface, SymBuiltin, etc. are grounded.
		return true
	}
}

func (s *inhabSolver) evalType(t Type, rho map[string]bool) bool {
	if t == nil {
		return true
	}
	t = Prune(t)
	if t == nil {
		return true
	}

	switch v := t.(type) {
	case *PrimType, *ErrorType, *InferVar, *FnType, *DerivedHandleType:
		return true

	case *TypeParamType:
		if rho == nil {
			return true
		}
		if b, ok := rho[v.Name]; ok {
			return b
		}
		return true

	case *NamedType:
		if v.Kind == SymEffect || v.Kind == SymInterface {
			return true
		}
		if v.Module == "" {
			switch v.Name {
			case "Unit", "Bool", "Int32", "Int64", "Float64", "String", "Bytes",
				"List", "Set", "Map", "Option", "Eq", "Ord":
				return true
			case "Result":
				if len(v.Args) != 2 {
					return true
				}
				return s.evalType(v.Args[0], rho) || s.evalType(v.Args[1], rho)
			case "MapEntry":
				if len(v.Args) != 2 {
					return true
				}
				return s.evalType(v.Args[0], rho) && s.evalType(v.Args[1], rho)
			case "Range", "Task":
				if len(v.Args) != 1 {
					return true
				}
				return s.evalType(v.Args[0], rho)
			}
		}

		td := s.prog.LookupType(v.Module, v.Name)
		if td == nil || td.Kind == SymEffect || td.Kind == SymInterface || td.Kind == SymBuiltin {
			return true
		}
		if s.assumedTrue != nil && s.assumedTrue[td] {
			return true
		}

		k := countDataTypeParams(td.TypeParams)
		var bitsBuf []byte
		if k > 0 {
			bitsBuf = make([]byte, k)
			for j := 0; j < k; j++ {
				argInhab := true
				if j < len(v.Args) {
					argInhab = s.evalType(v.Args[j], rho)
				}
				if argInhab {
					bitsBuf[j] = '1'
				} else {
					bitsBuf[j] = '0'
				}
			}
		}
		stateID := s.register(td, string(bitsBuf))
		return s.val[stateID]

	default:
		return true
	}
}

func (r *resolver) checkInductiveInhabitation(cycleReported map[*TypeDeclInfo]bool) {
	// 1. Collect all nominal declarations in deterministic module / declaration order.
	var allDecls []*TypeDeclInfo
	declIdx := make(map[*TypeDeclInfo]int)
	for _, mod := range r.prog.allModules() {
		if mod == nil {
			continue
		}
		for _, name := range mod.TypeOrder {
			td := mod.Types[name]
			if td == nil {
				continue
			}
			switch td.Kind {
			case SymStruct, SymTypeWrapper, SymEnum, SymActor:
				declIdx[td] = len(allDecls)
				allDecls = append(allDecls, td)
			}
		}
	}

	// 2. Build deterministic non-grounded dependency graph among nominal declarations.
	adj := make([][]int, len(allDecls))
	for i, td := range allDecls {
		seen := make(map[int]bool)
		var collect func(t Type)
		collect = func(t Type) {
			if t == nil {
				return
			}
			t = Prune(t)
			nt, ok := t.(*NamedType)
			if !ok || nt == nil {
				return
			}
			if nt.Kind == SymEffect || nt.Kind == SymInterface {
				return
			}
			if nt.Module == "" {
				switch nt.Name {
				case "Unit", "Bool", "Int32", "Int64", "Float64", "String", "Bytes",
					"List", "Set", "Map", "Option", "Eq", "Ord":
					return
				case "Result", "MapEntry", "Range", "Task":
					for _, arg := range nt.Args {
						collect(arg)
					}
					return
				}
			}
			if target := r.prog.LookupType(nt.Module, nt.Name); target != nil {
				if j, ok := declIdx[target]; ok && !seen[j] {
					seen[j] = true
					adj[i] = append(adj[i], j)
				}
			}
			for _, arg := range nt.Args {
				collect(arg)
			}
		}

		switch td.Kind {
		case SymStruct:
			for _, f := range td.Fields {
				if f != nil {
					collect(f.Type)
				}
			}
		case SymTypeWrapper:
			collect(td.InnerType)
		case SymEnum:
			for _, vr := range td.Variants {
				if vr == nil {
					continue
				}
				for _, pt := range vr.Payload {
					collect(pt)
				}
			}
		case SymActor:
			for _, p := range td.CtorParams {
				if p != nil {
					collect(p.Type)
				}
			}
			for _, sf := range td.States {
				if sf != nil {
					collect(sf.Type)
				}
			}
		}
	}

	// 3. Compute SCCs deterministically via Tarjan's algorithm.
	sccID, sccMembers := computeTarjanSCCs(len(allDecls), adj)
	sccHasCycle := make([]bool, len(sccMembers))
	for i, td := range allDecls {
		if cycleReported[td] {
			sccHasCycle[sccID[i]] = true
		}
	}

	// 4. Run global monotone LFP seeded at (D, [true^k]) for all nominal declarations.
	globalSolver := newInhabSolver(r.prog, nil)
	seedIDs := make([]int, len(allDecls))
	for i, td := range allDecls {
		seedIDs[i] = globalSolver.register(td, allTrueBits(countDataTypeParams(td.TypeParams)))
	}
	globalSolver.solve()

	globalInhabited := make([]bool, len(allDecls))
	for i := range allDecls {
		globalInhabited[i] = globalSolver.val[seedIDs[i]]
	}

	// 5. Track declarations that already emitted SHR-TYPE-CYCLE or SHR-TYPE-UNINHABITED.
	alreadyErrored := make(map[*TypeDeclInfo]bool)
	for i, td := range allDecls {
		if cycleReported[td] || sccHasCycle[sccID[i]] {
			alreadyErrored[td] = true
		}
	}

	// 6. Emit SHR-TYPE-UNINHABITED for intrinsically uninhabited declarations,
	// suppressing cascading errors when a declaration fails solely because it
	// references an already-failed declaration outside its SCC.
	for c, members := range sccMembers {
		if sccHasCycle[c] {
			continue
		}
		hasUninhabited := false
		for _, idx := range members {
			if !globalInhabited[idx] {
				hasUninhabited = true
				break
			}
		}
		if !hasUninhabited {
			continue
		}

		assumedTrue := make(map[*TypeDeclInfo]bool)
		for j, td := range allDecls {
			if sccID[j] != c && !globalInhabited[j] {
				assumedTrue[td] = true
			}
		}

		localSolver := newInhabSolver(r.prog, assumedTrue)
		localSeeds := make([]int, len(members))
		for k, idx := range members {
			td := allDecls[idx]
			localSeeds[k] = localSolver.register(td, allTrueBits(countDataTypeParams(td.TypeParams)))
		}
		localSolver.solve()

		for k, idx := range members {
			if globalInhabited[idx] {
				continue
			}
			if !localSolver.val[localSeeds[k]] {
				td := allDecls[idx]
				alreadyErrored[td] = true
				file := ""
				if m := r.prog.moduleByPath[td.Module]; m != nil {
					file = m.FilePath
				}
				r.errorf(file, td.Span, "SHR-TYPE-UNINHABITED",
					"uninhabited %s `%s`: no finite value can be constructed", td.Kind.String(), td.Name)
			}
		}
	}

	// 7. Check instantiated concrete type annotations in signatures, fields, and
	// constants using I_{all-true}(tau), skipping annotations whose referenced
	// base declaration already emitted an error.
	checkConcreteType := func(file string, span cst.Span, tau Type) {
		if tau == nil || IsErrorType(tau) {
			return
		}
		if globalSolver.evalAllTrue(tau) {
			return
		}
		pruned := Prune(tau)
		if nt, ok := pruned.(*NamedType); ok && nt != nil {
			if baseTD := r.prog.LookupType(nt.Module, nt.Name); baseTD != nil && alreadyErrored[baseTD] {
				return
			}
		}
		r.errorf(file, span, "SHR-TYPE-UNINHABITED",
			"uninhabited type `%s`: no finite value can be constructed", pruned.String())
	}

	checkFnSigTypes := func(file string, sig *FnSig, skipSelf bool) {
		if sig == nil || sig.IsBuiltin {
			return
		}
		fallbackSpan := cst.Span{}
		if sig.Decl != nil {
			fallbackSpan = sig.Decl.Span
		}
		for i, p := range sig.Params {
			if p == nil || (skipSelf && p.IsSelf) {
				continue
			}
			sp := fallbackSpan
			if sig.Decl != nil && i < len(sig.Decl.Params) && sig.Decl.Params[i] != nil {
				if sig.Decl.Params[i].Type != nil {
					sp = sig.Decl.Params[i].Type.NodeSpan()
				} else {
					sp = sig.Decl.Params[i].Span
				}
			}
			checkConcreteType(file, sp, p.Type)
		}
		if sig.Return != nil {
			sp := fallbackSpan
			if sig.Decl != nil && sig.Decl.ReturnType != nil {
				sp = sig.Decl.ReturnType.NodeSpan()
			}
			checkConcreteType(file, sp, sig.Return)
		}
	}

	for _, mod := range r.prog.allModules() {
		if mod == nil {
			continue
		}
		for _, cname := range mod.ConstOrder {
			ct := mod.Consts[cname]
			sp := cst.Span{}
			if modConsts := r.constDecls[mod]; modConsts != nil {
				if cd := modConsts[cname]; cd != nil {
					if cd.Type != nil {
						sp = cd.Type.NodeSpan()
					} else {
						sp = cd.Span
					}
				}
			}
			checkConcreteType(mod.FilePath, sp, ct)
		}
		for _, fname := range mod.FnOrder {
			checkFnSigTypes(mod.FilePath, mod.Fns[fname], false)
		}
		for _, tname := range mod.TypeOrder {
			td := mod.Types[tname]
			if td == nil {
				continue
			}
			idx, isNominal := declIdx[td]
			declIsInhabited := !isNominal || globalInhabited[idx]

			for _, m := range td.Methods {
				checkFnSigTypes(mod.FilePath, m, !declIsInhabited || alreadyErrored[td])
			}
			for _, op := range td.Ops {
				checkFnSigTypes(mod.FilePath, op, false)
			}
			if !declIsInhabited {
				continue
			}

			switch td.Kind {
			case SymStruct:
				for _, f := range td.Fields {
					if f != nil {
						checkConcreteType(mod.FilePath, f.Span, f.Type)
					}
				}
			case SymTypeWrapper:
				checkConcreteType(mod.FilePath, td.Span, td.InnerType)
			case SymEnum:
				for _, vr := range td.Variants {
					if vr == nil {
						continue
					}
					for _, pt := range vr.Payload {
						checkConcreteType(mod.FilePath, vr.Span, pt)
					}
				}
			case SymActor:
				for _, p := range td.CtorParams {
					if p != nil {
						checkConcreteType(mod.FilePath, td.Span, p.Type)
					}
				}
				for _, sf := range td.States {
					if sf != nil {
						checkConcreteType(mod.FilePath, sf.Span, sf.Type)
					}
				}
			}
		}
	}
}

func computeTarjanSCCs(n int, adj [][]int) (sccID []int, members [][]int) {
	sccID = make([]int, n)
	for i := range sccID {
		sccID[i] = -1
	}
	index := make([]int, n)
	lowlink := make([]int, n)
	onStack := make([]bool, n)
	for i := range index {
		index[i] = -1
	}

	var stack []int
	nextIndex := 0

	var strongConnect func(v int)
	strongConnect = func(v int) {
		index[v] = nextIndex
		lowlink[v] = nextIndex
		nextIndex++
		stack = append(stack, v)
		onStack[v] = true

		for _, w := range adj[v] {
			if index[w] == -1 {
				strongConnect(w)
				if lowlink[w] < lowlink[v] {
					lowlink[v] = lowlink[w]
				}
			} else if onStack[w] {
				if index[w] < lowlink[v] {
					lowlink[v] = index[w]
				}
			}
		}

		if lowlink[v] == index[v] {
			id := len(members)
			var comp []int
			for {
				w := stack[len(stack)-1]
				stack = stack[:len(stack)-1]
				onStack[w] = false
				sccID[w] = id
				comp = append(comp, w)
				if w == v {
					break
				}
			}
			slices.Sort(comp)
			members = append(members, comp)
		}
	}

	for v := 0; v < n; v++ {
		if index[v] == -1 {
			strongConnect(v)
		}
	}
	return sccID, members
}
