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
// Symbol Kinds
// -----------------------------------------------------------------------------

// SymbolKind classifies nominal declarations and symbols in SIR.
type SymbolKind int

const (
	SymStruct SymbolKind = iota
	SymEnum
	SymTypeWrapper
	SymConst
	SymEffect
	SymInterface
	SymActor
	SymFn
	SymBuiltin
)

// String returns the canonical lowercase symbol kind name.
func (k SymbolKind) String() string {
	switch k {
	case SymStruct:
		return "struct"
	case SymEnum:
		return "enum"
	case SymTypeWrapper:
		return "type"
	case SymConst:
		return "const"
	case SymEffect:
		return "effect"
	case SymInterface:
		return "interface"
	case SymActor:
		return "actor"
	case SymFn:
		return "fn"
	case SymBuiltin:
		return "builtin"
	default:
		return fmt.Sprintf("SymbolKind(%d)", int(k))
	}
}

// -----------------------------------------------------------------------------
// Semantic Types
// -----------------------------------------------------------------------------

// Type is implemented by every semantic type in SIR.
type Type interface {
	String() string
	Equal(other Type) bool
	sirType()
}

// PrimKind identifies one of Sheer's 7 built-in primitive types.
type PrimKind int

const (
	PrimUnit PrimKind = iota
	PrimBool
	PrimInt32
	PrimInt64
	PrimFloat64
	PrimString
	PrimBytes
)

// String returns the canonical Sheer type name of the primitive.
func (k PrimKind) String() string {
	switch k {
	case PrimUnit:
		return "Unit"
	case PrimBool:
		return "Bool"
	case PrimInt32:
		return "Int32"
	case PrimInt64:
		return "Int64"
	case PrimFloat64:
		return "Float64"
	case PrimString:
		return "String"
	case PrimBytes:
		return "Bytes"
	default:
		return fmt.Sprintf("PrimKind(%d)", int(k))
	}
}

// PrimType represents a primitive Sheer value type.
type PrimType struct {
	Kind PrimKind
}

func (t *PrimType) sirType()       {}
func (t *PrimType) String() string { return t.Kind.String() }
func (t *PrimType) Equal(other Type) bool {
	o, ok := Prune(other).(*PrimType)
	return ok && t.Kind == o.Kind
}

// Singleton primitive type instances.
var (
	TypeUnit    = &PrimType{Kind: PrimUnit}
	TypeBool    = &PrimType{Kind: PrimBool}
	TypeInt32   = &PrimType{Kind: PrimInt32}
	TypeInt64   = &PrimType{Kind: PrimInt64}
	TypeFloat64 = &PrimType{Kind: PrimFloat64}
	TypeString  = &PrimType{Kind: PrimString}
	TypeBytes   = &PrimType{Kind: PrimBytes}
)

// ErrorType is a poison sentinel type used to suppress cascading diagnostics.
type ErrorType struct{}

func (t *ErrorType) sirType()       {}
func (t *ErrorType) String() string { return "<error>" }
func (t *ErrorType) Equal(other Type) bool {
	_, ok := Prune(other).(*ErrorType)
	return ok
}

// TypeError is the singleton poison type sentinel.
var TypeError = &ErrorType{}

// IsErrorType reports whether t (after pruning) is the ErrorType poison sentinel.
func IsErrorType(t Type) bool {
	if t == nil {
		return false
	}
	_, ok := Prune(t).(*ErrorType)
	return ok
}

// NamedType represents a nominal type reference (prelude generic/builtin,
// user-defined struct/enum/type/actor/interface/effect).
// Module is empty for Prelude types such as List, Map, Set, Option, Result, Range, Task.
type NamedType struct {
	Module string
	Name   string
	Kind   SymbolKind
	Args   []Type
}

func (t *NamedType) sirType() {}

func (t *NamedType) String() string {
	var b strings.Builder
	if t.Module != "" {
		b.WriteString(t.Module)
		b.WriteByte('.')
	}
	b.WriteString(t.Name)
	if len(t.Args) > 0 {
		b.WriteByte('<')
		for i, a := range t.Args {
			if i > 0 {
				b.WriteString(", ")
			}
			if a == nil {
				b.WriteString("<nil>")
			} else {
				b.WriteString(a.String())
			}
		}
		b.WriteByte('>')
	}
	return b.String()
}

func (t *NamedType) Equal(other Type) bool {
	o, ok := Prune(other).(*NamedType)
	if !ok {
		return false
	}
	if t.Module != o.Module || t.Name != o.Name || len(t.Args) != len(o.Args) {
		return false
	}
	for i := range t.Args {
		if !typesEqual(t.Args[i], o.Args[i]) {
			return false
		}
	}
	return true
}

// TypeParamType represents a generic type parameter with optional interface bounds.
type TypeParamType struct {
	Name   string
	Bounds []*NamedType
}

func (t *TypeParamType) sirType()       {}
func (t *TypeParamType) String() string { return t.Name }
func (t *TypeParamType) Equal(other Type) bool {
	o, ok := Prune(other).(*TypeParamType)
	return ok && t.Name == o.Name
}

// InferVar represents a unification variable used during generic type inference.
type InferVar struct {
	ID       int
	Resolved Type
}

func (t *InferVar) sirType() {}

func (t *InferVar) String() string {
	p := Prune(t)
	if iv, ok := p.(*InferVar); ok {
		return fmt.Sprintf("?T%d", iv.ID)
	}
	if p == nil {
		return fmt.Sprintf("?T%d", t.ID)
	}
	return p.String()
}

func (t *InferVar) Equal(other Type) bool {
	a := Prune(t)
	b := Prune(other)
	if aiv, ok := a.(*InferVar); ok {
		biv, bok := b.(*InferVar)
		return bok && aiv.ID == biv.ID
	}
	return typesEqual(a, b)
}

// Prune follows resolved InferVar links and returns the underlying semantic type.
func Prune(t Type) Type {
	if t == nil {
		return nil
	}
	cur := t
	for steps := 0; steps < 256; steps++ {
		iv, ok := cur.(*InferVar)
		if !ok || iv.Resolved == nil {
			return cur
		}
		cur = iv.Resolved
	}
	return cur
}

// FnParamType describes a single parameter in a first-class FnType.
type FnParamType struct {
	Name    string
	Type    Type
	Mutable bool
}

// FnType represents a function or closure semantic type.
type FnType struct {
	Params  []FnParamType
	Return  Type
	Effects *EffectRow
}

func (t *FnType) sirType() {}

func (t *FnType) String() string {
	var b strings.Builder
	b.WriteString("fn(")
	for i, p := range t.Params {
		if i > 0 {
			b.WriteString(", ")
		}
		if p.Mutable {
			b.WriteString("mut ")
		}
		if p.Type == nil {
			b.WriteString("<nil>")
		} else {
			b.WriteString(p.Type.String())
		}
	}
	b.WriteString(") -> ")
	if t.Return == nil {
		b.WriteString("Unit")
	} else {
		b.WriteString(t.Return.String())
	}
	if t.Effects != nil && !t.Effects.IsEmpty() {
		b.WriteString(" effects ")
		b.WriteString(t.Effects.String())
	}
	return b.String()
}

func (t *FnType) Equal(other Type) bool {
	o, ok := Prune(other).(*FnType)
	if !ok {
		return false
	}
	if len(t.Params) != len(o.Params) {
		return false
	}
	for i := range t.Params {
		if t.Params[i].Mutable != o.Params[i].Mutable {
			return false
		}
		if !typesEqual(t.Params[i].Type, o.Params[i].Type) {
			return false
		}
	}
	if !typesEqual(t.Return, o.Return) {
		return false
	}
	return t.Effects.Equal(o.Effects)
}

// DerivedHandleType represents a lexically scoped derived effect handle returned
// by a self-returning effect operation (e.g. `let tx = Db.beginTx().await?`).
type DerivedHandleType struct {
	Effect     *NamedType
	LocalName  string
	BindingID  int
	Provenance *EffectRow
}

func (t *DerivedHandleType) sirType() {}

func (t *DerivedHandleType) String() string {
	effName := "<unknown>"
	if t.Effect != nil {
		effName = t.Effect.String()
	}
	return fmt.Sprintf("derived<%s>(%s)", effName, t.LocalName)
}

func (t *DerivedHandleType) Equal(other Type) bool {
	o, ok := Prune(other).(*DerivedHandleType)
	if !ok {
		return false
	}
	if t.LocalName != o.LocalName || t.BindingID != o.BindingID {
		return false
	}
	if (t.Effect == nil) != (o.Effect == nil) {
		return false
	}
	if t.Effect != nil && !t.Effect.Equal(o.Effect) {
		return false
	}
	return t.Provenance.Equal(o.Provenance)
}

func typesEqual(a, b Type) bool {
	a = Prune(a)
	b = Prune(b)
	if a == nil && b == nil {
		return true
	}
	if a == nil || b == nil {
		return false
	}
	return a.Equal(b)
}

// -----------------------------------------------------------------------------
// Effect System
// -----------------------------------------------------------------------------

// EffectAtomKind classifies an individual atom inside an EffectRow.
type EffectAtomKind int

const (
	AtomSuspends EffectAtomKind = iota
	AtomStateful
	AtomNamed
	AtomUses
	AtomRowVar
)

// EffectAtom is a single canonical element of an EffectRow.
type EffectAtom struct {
	Kind      EffectAtomKind
	Module    string
	Name      string
	BindingID int
}

// SuspendsAtom returns the built-in `suspends` effect atom.
func SuspendsAtom() EffectAtom {
	return EffectAtom{Kind: AtomSuspends}
}

// StatefulAtom returns the built-in `stateful` effect atom.
func StatefulAtom() EffectAtom {
	return EffectAtom{Kind: AtomStateful}
}

// NamedEffectAtom returns a named effect atom qualified by module and effect name.
func NamedEffectAtom(mod, name string) EffectAtom {
	return EffectAtom{Kind: AtomNamed, Module: mod, Name: name}
}

// UsesAtom returns a parameter/derived-handle provenance effect atom `uses(name)`.
func UsesAtom(name string) EffectAtom {
	return EffectAtom{Kind: AtomUses, Name: name}
}

// UsesAtomWithID returns a provenance effect atom `uses(name)` tagged with a unique binding ID.
func UsesAtomWithID(name string, bindingID int) EffectAtom {
	return EffectAtom{Kind: AtomUses, Name: name, BindingID: bindingID}
}

// RowVarAtom returns an effect row variable atom `<effects Name>`.
func RowVarAtom(name string) EffectAtom {
	return EffectAtom{Kind: AtomRowVar, Name: name}
}

// Equal reports whether two effect atoms have the same canonical identity.
func (a EffectAtom) Equal(other EffectAtom) bool {
	return a.Key() == other.Key()
}

// Key returns the canonical total-order sort key for deterministic deduplication and ordering.
func (a EffectAtom) Key() string {
	switch a.Kind {
	case AtomNamed:
		if a.Module != "" {
			return "1:" + a.Module + "." + a.Name
		}
		return "1:" + a.Name
	case AtomUses:
		if a.BindingID != 0 {
			return fmt.Sprintf("2:uses#%d(%s)", a.BindingID, a.Name)
		}
		return "2:uses(" + a.Name + ")"
	case AtomStateful:
		return "3:stateful"
	case AtomSuspends:
		return "4:suspends"
	case AtomRowVar:
		return "5:row(" + a.Name + ")"
	default:
		return fmt.Sprintf("9:%d:%s:%s", int(a.Kind), a.Module, a.Name)
	}
}

// String returns the human-readable Sheer representation of the effect atom.
func (a EffectAtom) String() string {
	switch a.Kind {
	case AtomSuspends:
		return "suspends"
	case AtomStateful:
		return "stateful"
	case AtomNamed:
		if a.Module != "" {
			return a.Module + "." + a.Name
		}
		return a.Name
	case AtomUses:
		return "uses(" + a.Name + ")"
	case AtomRowVar:
		return a.Name
	default:
		return fmt.Sprintf("EffectAtom(%d)", int(a.Kind))
	}
}

// EffectRow is a canonically sorted, deduplicated set of EffectAtoms.
type EffectRow struct {
	Atoms []EffectAtom
}

// EmptyEffectRow returns a new empty (pure) EffectRow.
func EmptyEffectRow() *EffectRow {
	return &EffectRow{}
}

// NewEffectRow builds a canonically sorted and deduplicated EffectRow from atoms.
func NewEffectRow(atoms ...EffectAtom) *EffectRow {
	if len(atoms) == 0 {
		return &EffectRow{}
	}
	cp := make([]EffectAtom, len(atoms))
	copy(cp, atoms)
	slices.SortFunc(cp, func(a, b EffectAtom) int {
		return cmp.Compare(a.Key(), b.Key())
	})
	dedup := make([]EffectAtom, 0, len(cp))
	for _, atom := range cp {
		if len(dedup) > 0 && dedup[len(dedup)-1].Key() == atom.Key() {
			continue
		}
		dedup = append(dedup, atom)
	}
	return &EffectRow{Atoms: dedup}
}

// Clone returns an independent copy of r.
func (r *EffectRow) Clone() *EffectRow {
	if r == nil || len(r.Atoms) == 0 {
		return &EffectRow{}
	}
	cp := make([]EffectAtom, len(r.Atoms))
	copy(cp, r.Atoms)
	return &EffectRow{Atoms: cp}
}

// IsEmpty reports whether r has no effect atoms.
func (r *EffectRow) IsEmpty() bool {
	return r == nil || len(r.Atoms) == 0
}

// Equal reports whether r and other contain the exact same canonical effect atoms.
func (r *EffectRow) Equal(other *EffectRow) bool {
	var a, b []EffectAtom
	if r != nil {
		a = r.Atoms
	}
	if other != nil {
		b = other.Atoms
	}
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i].Key() != b[i].Key() {
			return false
		}
	}
	return true
}

// Contains reports whether r contains atom.
func (r *EffectRow) Contains(atom EffectAtom) bool {
	if r == nil || len(r.Atoms) == 0 {
		return false
	}
	target := atom.Key()
	_, found := slices.BinarySearchFunc(r.Atoms, target, func(cur EffectAtom, key string) int {
		return cmp.Compare(cur.Key(), key)
	})
	return found
}

// ContainsSuspends reports whether r contains the built-in `suspends` atom.
func (r *EffectRow) ContainsSuspends() bool {
	return r.Contains(SuspendsAtom())
}

// ContainsStateful reports whether r contains the built-in `stateful` atom.
func (r *EffectRow) ContainsStateful() bool {
	return r.Contains(StatefulAtom())
}

// ContainsNamed reports whether r contains the named effect (mod, name).
func (r *EffectRow) ContainsNamed(mod, name string) bool {
	return r.Contains(NamedEffectAtom(mod, name))
}

// Union returns a new canonical EffectRow containing all atoms from r and other.
func (r *EffectRow) Union(other *EffectRow) *EffectRow {
	if r == nil || len(r.Atoms) == 0 {
		return other.Clone()
	}
	if other == nil || len(other.Atoms) == 0 {
		return r.Clone()
	}
	combined := make([]EffectAtom, 0, len(r.Atoms)+len(other.Atoms))
	combined = append(combined, r.Atoms...)
	combined = append(combined, other.Atoms...)
	return NewEffectRow(combined...)
}

// Subtract returns a new EffectRow containing atoms in r that are not in other.
func (r *EffectRow) Subtract(other *EffectRow) *EffectRow {
	if r == nil || len(r.Atoms) == 0 {
		return &EffectRow{}
	}
	if other == nil || len(other.Atoms) == 0 {
		return r.Clone()
	}
	out := make([]EffectAtom, 0, len(r.Atoms))
	for _, atom := range r.Atoms {
		if !other.Contains(atom) {
			out = append(out, atom)
		}
	}
	return &EffectRow{Atoms: out}
}

// SubtractNamed returns a new EffectRow with the named effect (mod, name) removed.
func (r *EffectRow) SubtractNamed(mod, name string) *EffectRow {
	return r.Subtract(NewEffectRow(NamedEffectAtom(mod, name)))
}

// IsSubsetOf reports whether every atom in r is also contained in other.
func (r *EffectRow) IsSubsetOf(other *EffectRow) bool {
	if r == nil || len(r.Atoms) == 0 {
		return true
	}
	if other == nil || len(other.Atoms) < len(r.Atoms) {
		return false
	}
	for _, atom := range r.Atoms {
		if !other.Contains(atom) {
			return false
		}
	}
	return true
}

// RuntimeAtoms returns the canonically sorted runtime-evidence effect atoms
// from row (AtomNamed and AtomRowVar only, dropping suspends, stateful, uses).
func RuntimeAtoms(row *EffectRow) []EffectAtom {
	if row == nil || len(row.Atoms) == 0 {
		return nil
	}
	var out []EffectAtom
	for _, a := range row.Atoms {
		if a.Kind == AtomNamed || a.Kind == AtomRowVar {
			out = append(out, a)
		}
	}
	if len(out) > 1 {
		slices.SortFunc(out, func(a, b EffectAtom) int {
			return cmp.Compare(a.Key(), b.Key())
		})
	}
	return out
}

// String formats r in canonical Sheer brace form (`{}` or `{ A, B }`).
func (r *EffectRow) String() string {
	if r == nil || len(r.Atoms) == 0 {
		return "{}"
	}
	var b strings.Builder
	b.WriteString("{ ")
	for i, atom := range r.Atoms {
		if i > 0 {
			b.WriteString(", ")
		}
		b.WriteString(atom.String())
	}
	b.WriteString(" }")
	return b.String()
}

// -----------------------------------------------------------------------------
// Type Predicates
// -----------------------------------------------------------------------------

func namedTypeKey(mod, name string) string {
	if mod == "" {
		return name
	}
	return mod + "." + name
}

// substituteTypeParams replaces TypeParamType references according to decl.TypeParams -> args.
func substituteTypeParams(t Type, params []*TypeParamInfo, args []Type) Type {
	if t == nil || len(params) == 0 || len(args) == 0 {
		return t
	}
	t = Prune(t)
	switch v := t.(type) {
	case *TypeParamType:
		for i, p := range params {
			if !p.IsEffectRow && p.Name == v.Name && i < len(args) {
				return args[i]
			}
		}
		return v
	case *NamedType:
		if len(v.Args) == 0 {
			return v
		}
		newArgs := make([]Type, len(v.Args))
		changed := false
		for i, a := range v.Args {
			sub := substituteTypeParams(a, params, args)
			newArgs[i] = sub
			if sub != a {
				changed = true
			}
		}
		if !changed {
			return v
		}
		return &NamedType{
			Module: v.Module,
			Name:   v.Name,
			Kind:   v.Kind,
			Args:   newArgs,
		}
	case *FnType:
		newParams := make([]FnParamType, len(v.Params))
		changed := false
		for i, p := range v.Params {
			sub := substituteTypeParams(p.Type, params, args)
			newParams[i] = FnParamType{Name: p.Name, Type: sub, Mutable: p.Mutable}
			if sub != p.Type {
				changed = true
			}
		}
		newRet := substituteTypeParams(v.Return, params, args)
		if newRet != v.Return {
			changed = true
		}
		if !changed {
			return v
		}
		return &FnType{Params: newParams, Return: newRet, Effects: v.Effects}
	default:
		return t
	}
}

// ContainsFloat64 reports whether t is Float64 or transitively contains Float64
// (guarding against recursive struct/enum cycles).
func ContainsFloat64(t Type, lookup func(mod, name string) *TypeDeclInfo) bool {
	visited := make(map[string]bool)
	return containsFloat64Rec(t, lookup, visited)
}

func containsFloat64Rec(t Type, lookup func(mod, name string) *TypeDeclInfo, visited map[string]bool) bool {
	if t == nil {
		return false
	}
	switch v := Prune(t).(type) {
	case *PrimType:
		return v.Kind == PrimFloat64
	case *NamedType:
		for _, arg := range v.Args {
			if containsFloat64Rec(arg, lookup, visited) {
				return true
			}
		}
		if lookup == nil {
			return false
		}
		key := namedTypeKey(v.Module, v.Name)
		if visited[key] {
			return false
		}
		decl := lookup(v.Module, v.Name)
		if decl == nil {
			return false
		}
		visited[key] = true
		switch decl.Kind {
		case SymStruct:
			for _, f := range decl.Fields {
				ft := substituteTypeParams(f.Type, decl.TypeParams, v.Args)
				if containsFloat64Rec(ft, lookup, visited) {
					return true
				}
			}
		case SymEnum:
			for _, vr := range decl.Variants {
				for _, pt := range vr.Payload {
					sub := substituteTypeParams(pt, decl.TypeParams, v.Args)
					if containsFloat64Rec(sub, lookup, visited) {
						return true
					}
				}
			}
		case SymTypeWrapper:
			inner := substituteTypeParams(decl.InnerType, decl.TypeParams, v.Args)
			if containsFloat64Rec(inner, lookup, visited) {
				return true
			}
		}
		return false
	default:
		return false
	}
}

// SatisfiesEq reports whether t supports Sheer's compiler-derived structural Eq.
// False for Float64 (and types transitively containing Float64), FnType, Task,
// Effect, Actor, Interface, DerivedHandleType, and ErrorType.
func SatisfiesEq(t Type, lookup func(mod, name string) *TypeDeclInfo) bool {
	visited := make(map[string]bool)
	return satisfiesEqRec(t, lookup, visited)
}

func satisfiesEqRec(t Type, lookup func(mod, name string) *TypeDeclInfo, visited map[string]bool) bool {
	if t == nil {
		return false
	}
	switch v := Prune(t).(type) {
	case *PrimType:
		return v.Kind != PrimFloat64
	case *ErrorType, *InferVar, *FnType, *DerivedHandleType:
		return false
	case *TypeParamType:
		for _, b := range v.Bounds {
			if b != nil && b.Module == "" && (b.Name == "Eq" || b.Name == "Ord") {
				return true
			}
		}
		return false
	case *NamedType:
		if v.Module == "" && v.Name == "Task" {
			return false
		}
		if v.Kind == SymEffect || v.Kind == SymActor || v.Kind == SymInterface {
			return false
		}
		for _, arg := range v.Args {
			if !satisfiesEqRec(arg, lookup, visited) {
				return false
			}
		}
		if lookup == nil {
			return true
		}
		key := namedTypeKey(v.Module, v.Name)
		if visited[key] {
			return true
		}
		decl := lookup(v.Module, v.Name)
		if decl == nil {
			return true
		}
		if decl.Kind == SymEffect || decl.Kind == SymActor || decl.Kind == SymInterface {
			return false
		}
		visited[key] = true
		switch decl.Kind {
		case SymStruct:
			for _, f := range decl.Fields {
				ft := substituteTypeParams(f.Type, decl.TypeParams, v.Args)
				if !satisfiesEqRec(ft, lookup, visited) {
					return false
				}
			}
		case SymEnum:
			for _, vr := range decl.Variants {
				for _, pt := range vr.Payload {
					sub := substituteTypeParams(pt, decl.TypeParams, v.Args)
					if !satisfiesEqRec(sub, lookup, visited) {
						return false
					}
				}
			}
		case SymTypeWrapper:
			inner := substituteTypeParams(decl.InnerType, decl.TypeParams, v.Args)
			if !satisfiesEqRec(inner, lookup, visited) {
				return false
			}
		}
		return true
	default:
		return false
	}
}

// SatisfiesOrd reports whether t supports Sheer's compiler-derived total order Ord.
// False for Float64 (and types transitively containing Float64), Map, Set,
// FnType, Task, Effect, Actor, Interface, DerivedHandleType, and ErrorType.
func SatisfiesOrd(t Type, lookup func(mod, name string) *TypeDeclInfo) bool {
	visited := make(map[string]bool)
	return satisfiesOrdRec(t, lookup, visited)
}

func satisfiesOrdRec(t Type, lookup func(mod, name string) *TypeDeclInfo, visited map[string]bool) bool {
	if t == nil {
		return false
	}
	switch v := Prune(t).(type) {
	case *PrimType:
		return v.Kind != PrimFloat64
	case *ErrorType, *InferVar, *FnType, *DerivedHandleType:
		return false
	case *TypeParamType:
		for _, b := range v.Bounds {
			if b != nil && b.Module == "" && b.Name == "Ord" {
				return true
			}
		}
		return false
	case *NamedType:
		if v.Module == "" && (v.Name == "Task" || v.Name == "Map" || v.Name == "Set") {
			return false
		}
		if v.Kind == SymEffect || v.Kind == SymActor || v.Kind == SymInterface {
			return false
		}
		for _, arg := range v.Args {
			if !satisfiesOrdRec(arg, lookup, visited) {
				return false
			}
		}
		if lookup == nil {
			return true
		}
		key := namedTypeKey(v.Module, v.Name)
		if visited[key] {
			return true
		}
		decl := lookup(v.Module, v.Name)
		if decl == nil {
			return true
		}
		if decl.Kind == SymEffect || decl.Kind == SymActor || decl.Kind == SymInterface {
			return false
		}
		visited[key] = true
		switch decl.Kind {
		case SymStruct:
			for _, f := range decl.Fields {
				ft := substituteTypeParams(f.Type, decl.TypeParams, v.Args)
				if !satisfiesOrdRec(ft, lookup, visited) {
					return false
				}
			}
		case SymEnum:
			for _, vr := range decl.Variants {
				for _, pt := range vr.Payload {
					sub := substituteTypeParams(pt, decl.TypeParams, v.Args)
					if !satisfiesOrdRec(sub, lookup, visited) {
						return false
					}
				}
			}
		case SymTypeWrapper:
			inner := substituteTypeParams(decl.InnerType, decl.TypeParams, v.Args)
			if !satisfiesOrdRec(inner, lookup, visited) {
				return false
			}
		}
		return true
	default:
		return false
	}
}

// ContainsTask reports whether t is Task<T> or contains a Task<T> anywhere in its type arguments or function signature.
func ContainsTask(t Type) bool {
	if t == nil {
		return false
	}
	switch v := Prune(t).(type) {
	case *NamedType:
		if v.Module == "" && v.Name == "Task" {
			return true
		}
		for _, arg := range v.Args {
			if ContainsTask(arg) {
				return true
			}
		}
		return false
	case *FnType:
		for _, p := range v.Params {
			if ContainsTask(p.Type) {
				return true
			}
		}
		return ContainsTask(v.Return)
	default:
		return false
	}
}

// ContainsAnyEffectHandle reports whether t is or recursively contains either
// a *DerivedHandleType or a *NamedType with Kind == SymEffect.
func ContainsAnyEffectHandle(t Type) bool {
	visited := make(map[Type]bool)
	return containsAnyEffectHandleRec(t, visited)
}

func containsAnyEffectHandleRec(t Type, visited map[Type]bool) bool {
	if t == nil {
		return false
	}
	t = Prune(t)
	if t == nil {
		return false
	}
	switch v := t.(type) {
	case *DerivedHandleType:
		return true
	case *NamedType:
		if visited[v] {
			return false
		}
		visited[v] = true
		if v.Kind == SymEffect {
			return true
		}
		for _, arg := range v.Args {
			if containsAnyEffectHandleRec(arg, visited) {
				return true
			}
		}
		return false
	case *FnType:
		if visited[v] {
			return false
		}
		visited[v] = true
		for _, p := range v.Params {
			if containsAnyEffectHandleRec(p.Type, visited) {
				return true
			}
		}
		return containsAnyEffectHandleRec(v.Return, visited)
	default:
		return false
	}
}

func containsUnresolvedTypeParamOrInfer(t Type) bool {
	if t == nil {
		return false
	}
	switch v := Prune(t).(type) {
	case *TypeParamType, *InferVar:
		return true
	case *NamedType:
		for _, arg := range v.Args {
			if containsUnresolvedTypeParamOrInfer(arg) {
				return true
			}
		}
		return false
	case *FnType:
		for _, p := range v.Params {
			if containsUnresolvedTypeParamOrInfer(p.Type) {
				return true
			}
		}
		return containsUnresolvedTypeParamOrInfer(v.Return)
	default:
		return false
	}
}

// ContainsMapOrSetInvalidEq reports whether t or any transitively instantiated
// struct/enum/type-wrapper field contains a Map<K, V> or Set<E> whose key/element
// type violates Sheer's Eq constraint.
func ContainsMapOrSetInvalidEq(t Type, lookup func(mod, name string) *TypeDeclInfo) (badType Type, badContainer string, found bool) {
	visited := make(map[string]bool)
	inProgress := make(map[string]int)
	return containsMapOrSetInvalidEqRec(t, lookup, visited, inProgress, 0)
}

func containsMapOrSetInvalidEqRec(t Type, lookup func(mod, name string) *TypeDeclInfo, visited map[string]bool, inProgress map[string]int, depth int) (Type, string, bool) {
	if t == nil || depth > 64 {
		return nil, "", false
	}
	t = Prune(t)
	if t == nil || IsErrorType(t) {
		return nil, "", false
	}
	switch v := t.(type) {
	case *NamedType:
		if v.Module == "" && v.Name == "Map" && len(v.Args) == 2 {
			k := Prune(v.Args[0])
			if k != nil && !IsErrorType(k) {
				if ContainsFloat64(k, lookup) {
					return k, "Map", true
				}
				if !containsUnresolvedTypeParamOrInfer(k) && !SatisfiesEq(k, lookup) {
					return k, "Map", true
				}
			}
		} else if v.Module == "" && v.Name == "Set" && len(v.Args) == 1 {
			e := Prune(v.Args[0])
			if e != nil && !IsErrorType(e) {
				if ContainsFloat64(e, lookup) {
					return e, "Set", true
				}
				if !containsUnresolvedTypeParamOrInfer(e) && !SatisfiesEq(e, lookup) {
					return e, "Set", true
				}
			}
		}
		for _, arg := range v.Args {
			if bad, cont, ok := containsMapOrSetInvalidEqRec(arg, lookup, visited, inProgress, depth+1); ok {
				return bad, cont, true
			}
		}
		if lookup == nil {
			return nil, "", false
		}
		declKey := namedTypeKey(v.Module, v.Name)
		if inProgress[declKey] >= 2 {
			return nil, "", false
		}
		var cacheKey string
		if inProgress[declKey] == 0 {
			cacheKey = v.String()
			if visited[cacheKey] {
				return nil, "", false
			}
		}
		decl := lookup(v.Module, v.Name)
		if decl == nil {
			return nil, "", false
		}
		inProgress[declKey]++
		defer func() {
			inProgress[declKey]--
		}()
		switch decl.Kind {
		case SymStruct:
			for _, f := range decl.Fields {
				ft := substituteTypeParams(f.Type, decl.TypeParams, v.Args)
				if bad, cont, ok := containsMapOrSetInvalidEqRec(ft, lookup, visited, inProgress, depth+1); ok {
					return bad, cont, true
				}
			}
		case SymEnum:
			for _, vr := range decl.Variants {
				for _, pt := range vr.Payload {
					sub := substituteTypeParams(pt, decl.TypeParams, v.Args)
					if bad, cont, ok := containsMapOrSetInvalidEqRec(sub, lookup, visited, inProgress, depth+1); ok {
						return bad, cont, true
					}
				}
			}
		case SymTypeWrapper:
			inner := substituteTypeParams(decl.InnerType, decl.TypeParams, v.Args)
			if bad, cont, ok := containsMapOrSetInvalidEqRec(inner, lookup, visited, inProgress, depth+1); ok {
				return bad, cont, true
			}
		}
		if cacheKey != "" {
			visited[cacheKey] = true
		}
		return nil, "", false
	case *FnType:
		for _, p := range v.Params {
			if bad, cont, ok := containsMapOrSetInvalidEqRec(p.Type, lookup, visited, inProgress, depth+1); ok {
				return bad, cont, true
			}
		}
		return containsMapOrSetInvalidEqRec(v.Return, lookup, visited, inProgress, depth+1)
	default:
		return nil, "", false
	}
}

// SupportsEquality reports whether values of type t can be compared with `==` / `!=`.
// Per §3.2, this returns true for all primitives (including Float64), and false for
// FnType, SymActor, SymEffect, SymInterface, DerivedHandleType, Task<T>, and any
// composite type transitively containing them.
func SupportsEquality(t Type, lookup func(mod, name string) *TypeDeclInfo) bool {
	visited := make(map[string]bool)
	inProgress := make(map[string]int)
	return supportsEqualityRec(t, lookup, visited, inProgress, 0)
}

func supportsEqualityRec(t Type, lookup func(mod, name string) *TypeDeclInfo, visited map[string]bool, inProgress map[string]int, depth int) bool {
	if t == nil {
		return false
	}
	if depth > 64 {
		return true
	}
	switch v := Prune(t).(type) {
	case *PrimType:
		return true
	case *ErrorType, *InferVar, *FnType, *DerivedHandleType:
		return false
	case *TypeParamType:
		for _, b := range v.Bounds {
			if b != nil && b.Module == "" && (b.Name == "Eq" || b.Name == "Ord") {
				return true
			}
		}
		return false
	case *NamedType:
		if v.Module == "" && v.Name == "Task" {
			return false
		}
		if v.Kind == SymEffect || v.Kind == SymActor || v.Kind == SymInterface {
			return false
		}
		for _, arg := range v.Args {
			if !supportsEqualityRec(arg, lookup, visited, inProgress, depth+1) {
				return false
			}
		}
		if lookup == nil {
			return true
		}
		declKey := namedTypeKey(v.Module, v.Name)
		if inProgress[declKey] >= 2 {
			return true
		}
		var cacheKey string
		if inProgress[declKey] == 0 {
			cacheKey = v.String()
			if visited[cacheKey] {
				return true
			}
		}
		decl := lookup(v.Module, v.Name)
		if decl == nil {
			return true
		}
		if decl.Kind == SymEffect || decl.Kind == SymActor || decl.Kind == SymInterface {
			return false
		}
		inProgress[declKey]++
		defer func() {
			inProgress[declKey]--
		}()
		switch decl.Kind {
		case SymStruct:
			for _, f := range decl.Fields {
				ft := substituteTypeParams(f.Type, decl.TypeParams, v.Args)
				if !supportsEqualityRec(ft, lookup, visited, inProgress, depth+1) {
					return false
				}
			}
		case SymEnum:
			for _, vr := range decl.Variants {
				for _, pt := range vr.Payload {
					sub := substituteTypeParams(pt, decl.TypeParams, v.Args)
					if !supportsEqualityRec(sub, lookup, visited, inProgress, depth+1) {
						return false
					}
				}
			}
		case SymTypeWrapper:
			inner := substituteTypeParams(decl.InnerType, decl.TypeParams, v.Args)
			if !supportsEqualityRec(inner, lookup, visited, inProgress, depth+1) {
				return false
			}
		}
		if cacheKey != "" {
			visited[cacheKey] = true
		}
		return true
	default:
		return false
	}
}

// IsTaskType unwraps Task<T> and returns (T, true).
func IsTaskType(t Type) (Type, bool) {
	nt, ok := Prune(t).(*NamedType)
	if !ok || nt.Module != "" || nt.Name != "Task" || len(nt.Args) != 1 {
		return nil, false
	}
	return nt.Args[0], true
}

// IsResultType unwraps Result<T, E> and returns (T, E, true).
func IsResultType(t Type) (Type, Type, bool) {
	nt, ok := Prune(t).(*NamedType)
	if !ok || nt.Module != "" || nt.Name != "Result" || len(nt.Args) != 2 {
		return nil, nil, false
	}
	return nt.Args[0], nt.Args[1], true
}

// IsOptionType unwraps Option<T> and returns (T, true).
func IsOptionType(t Type) (Type, bool) {
	nt, ok := Prune(t).(*NamedType)
	if !ok || nt.Module != "" || nt.Name != "Option" || len(nt.Args) != 1 {
		return nil, false
	}
	return nt.Args[0], true
}

// IsRangeType unwraps Range<T> and returns (T, true).
func IsRangeType(t Type) (Type, bool) {
	nt, ok := Prune(t).(*NamedType)
	if !ok || nt.Module != "" || nt.Name != "Range" || len(nt.Args) != 1 {
		return nil, false
	}
	return nt.Args[0], true
}

// IsListType unwraps List<T> and returns (T, true).
func IsListType(t Type) (Type, bool) {
	nt, ok := Prune(t).(*NamedType)
	if !ok || nt.Module != "" || nt.Name != "List" || len(nt.Args) != 1 {
		return nil, false
	}
	return nt.Args[0], true
}

// IsMapType unwraps Map<K, V> and returns (K, V, true).
func IsMapType(t Type) (Type, Type, bool) {
	nt, ok := Prune(t).(*NamedType)
	if !ok || nt.Module != "" || nt.Name != "Map" || len(nt.Args) != 2 {
		return nil, nil, false
	}
	return nt.Args[0], nt.Args[1], true
}

// IsSetType unwraps Set<T> and returns (T, true).
func IsSetType(t Type) (Type, bool) {
	nt, ok := Prune(t).(*NamedType)
	if !ok || nt.Module != "" || nt.Name != "Set" || len(nt.Args) != 1 {
		return nil, false
	}
	return nt.Args[0], true
}

// -----------------------------------------------------------------------------
// Symbols & SIR Program IR
// -----------------------------------------------------------------------------

// TypeParamInfo describes a generic type or effect row parameter on a declaration.
type TypeParamInfo struct {
	Name        string
	IsEffectRow bool
	Bounds      []*NamedType
}

// ParamInfo describes a parameter of a function, method, or actor constructor.
type ParamInfo struct {
	Name    string
	IsSelf  bool
	Mutable bool
	Type    Type
}

// FileOrigin classifies the provenance of a resolved Module.
type FileOrigin uint8

const (
	OriginUserRoot FileOrigin = iota
	OriginExternalDep
	OriginEmbeddedStd
)

// FnSig represents the resolved signature of a function, method, associated function,
// actor method, impl method, effect operation, or interface method.
type FnSig struct {
	Module       string
	ReceiverType string
	HasSelf      bool
	SelfMutable  bool
	Name         string
	TypeParams   []*TypeParamInfo
	Params       []*ParamInfo
	Return       Type
	Effects      *EffectRow
	Pub          bool
	IsTest       bool
	IsExclusive  bool
	IsIdempotent bool
	IsBuiltin    bool
	HostOp       stdembed.HostOpID
	Decl         *cst.FnDecl
}

// FieldInfo describes a struct field or actor state field.
type FieldInfo struct {
	Name      string
	Type      Type
	Pub       bool
	Sensitive bool
	Span      cst.Span
}

// VariantInfo describes an enum variant and its payload types.
type VariantInfo struct {
	Name    string
	Payload []Type
	Span    cst.Span
}

// TypeDeclInfo represents a resolved nominal declaration: struct, enum, type wrapper,
// actor, effect, interface, or Prelude builtin.
type TypeDeclInfo struct {
	Module     string
	Package    string
	Name       string
	Kind       SymbolKind
	Pub        bool
	Sealed     bool
	Sensitive  bool
	TypeParams []*TypeParamInfo
	Fields     []*FieldInfo
	Variants   []*VariantInfo
	InnerType  Type
	CtorParams []*ParamInfo
	States     []*FieldInfo
	Ops        []*FnSig
	Methods    []*FnSig
	Span       cst.Span
}

// ImplRecord represents a resolved `impl Target for ForType [effects { ... }]`.
type ImplRecord struct {
	Package           string
	Module            string
	IsTestFile        bool
	Target            *NamedType
	ForType           *NamedType
	BackgroundEffects *EffectRow
	Methods           []*FnSig
	Decl              *cst.ImplDecl
	Span              cst.Span
}

// ImportBinding represents a single resolved imported symbol binding in a module.
type ImportBinding struct {
	LocalName    string
	SourceModule string
	SourceName   string
	Span         cst.Span
}

// Module represents a single resolved Sheer module in SIR.
// TypeOrder, FnOrder, and ConstOrder preserve deterministic declaration order so
// core passes never iterate over Go maps directly.
type Module struct {
	Path           string
	Package        string
	FilePath       string            // diagnostic path (<pkg>:<relPath> for external packages per M8)
	SourceRelPath  string            // package-relative slash path for layer glob classification
	Layer          string
	PublicBoundary bool
	IsTestFile     bool
	IsExternal     bool
	Manifest       *Manifest         // owning package's manifest
	DepAliases     map[string]string // owning package's local alias -> target canonicalNS
	File           *cst.File
	Imports        []*ImportBinding
	Types          map[string]*TypeDeclInfo
	Fns            map[string]*FnSig
	Consts         map[string]Type
	Impls          []*ImplRecord
	TypeOrder      []string
	FnOrder        []string
	ConstOrder     []string
	UsesTargets    map[int]*NamedType
	origin         FileOrigin
	program        *Program
}

// Origin returns the provenance classification of m.
func (m *Module) Origin() FileOrigin {
	if m == nil {
		return OriginUserRoot
	}
	return m.origin
}

// IsEmbeddedStd reports whether m was loaded from the compiler-embedded
// standard library (internal/stdembed).
func (m *Module) IsEmbeddedStd() bool {
	return m != nil && m.origin == OriginEmbeddedStd
}

// NewModule initializes an empty Module with allocated symbol maps.
func NewModule(path, pkg, filePath, layer string) *Module {
	return &Module{
		Path:           path,
		Package:        pkg,
		FilePath:       filePath,
		SourceRelPath:  filePath,
		Layer:          layer,
		PublicBoundary: false,
		Types:          make(map[string]*TypeDeclInfo),
		Fns:            make(map[string]*FnSig),
		Consts:         make(map[string]Type),
		UsesTargets:    make(map[int]*NamedType),
	}
}

// AddType registers info in m.Types and appends its name to m.TypeOrder if new.
func (m *Module) AddType(info *TypeDeclInfo) {
	if _, exists := m.Types[info.Name]; !exists {
		m.TypeOrder = append(m.TypeOrder, info.Name)
	}
	m.Types[info.Name] = info
}

// AddFn registers sig in m.Fns and appends its name to m.FnOrder if new.
func (m *Module) AddFn(sig *FnSig) {
	if _, exists := m.Fns[sig.Name]; !exists {
		m.FnOrder = append(m.FnOrder, sig.Name)
	}
	m.Fns[sig.Name] = sig
}

// AddConst registers a module constant in m.Consts and appends its name to m.ConstOrder if new.
func (m *Module) AddConst(name string, t Type) {
	if _, exists := m.Consts[name]; !exists {
		m.ConstOrder = append(m.ConstOrder, name)
	}
	m.Consts[name] = t
}

// CallKind classifies the resolved target of a CallExpr.
type CallKind int

const (
	CallFn CallKind = iota
	CallAssocFn
	CallMethod
	CallActorCtor
	CallEffectOp
	CallInterfaceMethod
	CallClosure
	CallVariant
	CallBuiltin
)

// String returns the canonical name of the call kind.
func (k CallKind) String() string {
	switch k {
	case CallFn:
		return "fn"
	case CallAssocFn:
		return "assoc_fn"
	case CallMethod:
		return "method"
	case CallActorCtor:
		return "actor_ctor"
	case CallEffectOp:
		return "effect_op"
	case CallInterfaceMethod:
		return "interface_method"
	case CallClosure:
		return "closure"
	case CallVariant:
		return "variant"
	case CallBuiltin:
		return "builtin"
	default:
		return fmt.Sprintf("CallKind(%d)", int(k))
	}
}

// RowInstantiation records the exact caller-scope EffectRow bound to a callee
// effect-row type parameter `<effects Param>` at a generic call or function value site.
type RowInstantiation struct {
	Param string
	Row   *EffectRow
	Boxed bool // true iff intra-SCC expansive row edge (computed in check.go -> computeRowSCCBoxing)
}

// BoundWitness records the statically resolved dictionary/witness for a single
// non-Eq/Ord user interface bound on a generic type parameter at a call or fn-ref site.
type BoundWitness struct {
	TypeParam  string      // callee type param name (e.g. "T")
	BoundIndex int         // index among non-Eq/Ord user interface bounds on TypeParam
	Bound      *NamedType  // concrete/substituted interface bound
	Impl       *ImplRecord // non-nil when instantiated with a concrete type
	FromParam  string      // non-empty caller type param name when forwarded from caller bound
	FromIndex  int         // bound index on FromParam when Impl == nil
}

// CallResolution records the statically resolved target and metadata of a CallExpr.
type CallResolution struct {
	Kind               CallKind
	Module             string
	ReceiverType       string
	Name               string
	Sig                *FnSig
	TargetType         Type
	EffectAtom         *EffectAtom
	TypeInstantiations []Type
	RowInstantiations  []RowInstantiation
	Impl               *ImplRecord
	BoundParamName     string
	BoundIndex         int
	BoundWitnesses     []BoundWitness
}

// HandlerWiringEdge records a `with { Effect: handler }` edge for PR diff auditing.
type HandlerWiringEdge struct {
	Module       string
	CallerFn     string
	EffectModule string
	EffectName   string
	HandlerType  string
	IsTestFile   bool
	IsDerived    bool
	HasWhy       bool
	Span         cst.Span
}

// RefKind classifies a statically resolved identifier or field expression in Program.ResolvedRefs.
type RefKind int

const (
	RefConst RefKind = iota
	RefFnValue
	RefEnumUnit
	RefStructField
	RefActorState
	RefActorCtorParam
)

// String returns the canonical lowercase reference kind name.
func (k RefKind) String() string {
	switch k {
	case RefConst:
		return "const"
	case RefFnValue:
		return "fn_value"
	case RefEnumUnit:
		return "enum_unit"
	case RefStructField:
		return "struct_field"
	case RefActorState:
		return "actor_state"
	case RefActorCtorParam:
		return "actor_ctor_param"
	default:
		return fmt.Sprintf("RefKind(%d)", int(k))
	}
}

// ResolvedRef records the canonical semantic resolution of a *cst.IdentExpr or *cst.FieldExpr.
type ResolvedRef struct {
	Kind     RefKind
	Module   string
	TypeName string
	Name     string
	Sig      *FnSig
	Type     Type
}

// InterpSegmentRef records the statically resolved root and field projection chain
// for a single `${...}` interpolation segment inside a *cst.StringLit.
type InterpSegmentRef struct {
	RawPath   string
	RootLocal string
	RootConst *ResolvedRef
	FieldRefs []*ResolvedRef
	FinalType Type
}

// PackageRecord holds deterministic metadata for a loaded package in a multi-package workspace.
type PackageRecord struct {
	CanonicalName string
	PackageName   string
	Version       string
	Source        string // "root" | "path" | "git" | "git-subdir"
	Target        string // slash relPath (for path) or canonical URL (for git)
	Subdir        string
	Rev           string
	ContentHash   string
	IsExternal    bool
	Manifest      *Manifest
	DepAliases    map[string]string // local alias -> target canonicalNS
	RequestedRefs []string
	ViaParent     string
	ViaPath       string
}

// Program is the complete semantic IR produced by internal/sir for a package/program.
type Program struct {
	Manifest         *Manifest
	Packages         []*PackageRecord // deterministically sorted by CanonicalName
	StdModules       []*Module        // compiler-embedded std.* modules (sorted by Path)
	Modules          []*Module        // user root & external dependency modules (sorted by Path)
	moduleByPath     map[string]*Module
	Impls            []*ImplRecord
	ExprTypes        map[cst.Expr]Type
	ExprEffects      map[cst.Expr]*EffectRow
	LetTypes         map[*cst.LetStmt]Type
	CallTargets      map[*cst.CallExpr]*CallResolution
	ResolvedRefs     map[cst.Expr]*ResolvedRef
	ResolvedInterps  map[*cst.StringLit][]InterpSegmentRef
	FnRefSigs        map[cst.Expr]*FnSig
	FnRefTypeInsts   map[cst.Expr][]Type
	FnRefRowInsts    map[cst.Expr][]RowInstantiation
	FnRefWitnesses   map[cst.Expr][]BoundWitness
	WithBindingImpls map[*cst.WithBinding]*ImplRecord
	ExprImpls        map[cst.Expr]*ImplRecord
	SelfReturnImpls  map[*FnSig]*ImplRecord
	ExprDiverges     map[cst.Expr]bool
	WiringEdges      []HandlerWiringEdge
	Diagnostics      []cst.Diagnostic
	sensitiveChecked bool
}

// NewProgram initializes an empty Program with allocated lookup tables.
func NewProgram(manifest *Manifest) *Program {
	return &Program{
		Manifest:         manifest,
		moduleByPath:     make(map[string]*Module),
		ExprTypes:        make(map[cst.Expr]Type),
		ExprEffects:      make(map[cst.Expr]*EffectRow),
		LetTypes:         make(map[*cst.LetStmt]Type),
		CallTargets:      make(map[*cst.CallExpr]*CallResolution),
		ResolvedRefs:     make(map[cst.Expr]*ResolvedRef),
		ResolvedInterps:  make(map[*cst.StringLit][]InterpSegmentRef),
		FnRefSigs:        make(map[cst.Expr]*FnSig),
		FnRefTypeInsts:   make(map[cst.Expr][]Type),
		FnRefRowInsts:    make(map[cst.Expr][]RowInstantiation),
		FnRefWitnesses:   make(map[cst.Expr][]BoundWitness),
		WithBindingImpls: make(map[*cst.WithBinding]*ImplRecord),
		ExprImpls:        make(map[cst.Expr]*ImplRecord),
		SelfReturnImpls:  make(map[*FnSig]*ImplRecord),
		ExprDiverges:     make(map[cst.Expr]bool),
	}
}

// CanonicalModule looks up a module by its canonical module path.
func (p *Program) CanonicalModule(canonicalModPath string) *Module {
	if p == nil {
		return nil
	}
	return p.moduleByPath[canonicalModPath]
}

// allModules returns all embedded std modules followed by all user/external
// modules in deterministic order.
func (p *Program) allModules() []*Module {
	if p == nil {
		return nil
	}
	out := make([]*Module, 0, len(p.StdModules)+len(p.Modules))
	out = append(out, p.StdModules...)
	out = append(out, p.Modules...)
	return out
}

// LookupUsesTarget resolves the named effect type referenced by a `uses(...)` atom.
// When atom.BindingID > 0, it looks up the module-scoped UsesTargets table;
// when atom.BindingID == 0 (signature-level `uses(param)`), it resolves by atom.Name
// against sig.Params.
func (p *Program) LookupUsesTarget(mod *Module, sig *FnSig, atom EffectAtom) *NamedType {
	if atom.Kind != AtomUses {
		return nil
	}
	if atom.BindingID > 0 {
		if mod != nil && mod.UsesTargets != nil {
			if nt, ok := mod.UsesTargets[atom.BindingID]; ok && nt != nil {
				return nt
			}
		}
		return nil
	}
	if sig != nil {
		for _, param := range sig.Params {
			if param == nil || param.IsSelf || param.Name != atom.Name {
				continue
			}
			pt := Prune(param.Type)
			if nt, ok := pt.(*NamedType); ok && nt.Kind == SymEffect {
				return nt
			}
			if dh, ok := pt.(*DerivedHandleType); ok && dh.Effect != nil {
				return dh.Effect
			}
		}
	}
	return nil
}

// HasSensitiveChecked reports whether CheckSensitiveBoundaries has already run on p.
func (p *Program) HasSensitiveChecked() bool {
	return p != nil && p.sensitiveChecked
}
