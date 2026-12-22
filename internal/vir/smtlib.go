package vir

import (
	"cmp"
	"fmt"
	"slices"
	"strings"

	"github.com/sheerlang/sheer/internal/sir"
)

// TypeEntryKind classifies a registered monomorphized SMT sort in TypeRegistry.
type TypeEntryKind uint8

const (
	TEPrim TypeEntryKind = iota
	TEUnit
	TEBytes
	TEList
	TESet
	TEMap
	TEOption
	TEResult
	TERange
	TETask
	TEStruct
	TEEnum
	TEWrapper
	TEActor
	TEFn
	TEOpaque
	TETypeParam
)

// FieldEntry describes a single constructor field on a registered struct/actor datatype.
type FieldEntry struct {
	Name     string
	Selector string
	Type     sir.Type
	Entry    *TypeEntry
}

// VariantEntry describes a single constructor on a registered enum datatype.
type VariantEntry struct {
	Name      string
	Ctor      string
	Selectors []string
	Payloads  []*TypeEntry
	Types     []sir.Type
}

// TypeEntry represents one globally unique monomorphized sort in TypeRegistry.
// In M4 (`sheer diff`), identical recursive structural shapes across base and head
// share a single TypeEntry and SMT sort.
type TypeEntry struct {
	ID              int
	Kind            TypeEntryKind
	ShapeKey        string
	Sort            string
	Type            sir.Type
	Module          string
	Name            string
	ContainsFloat64 bool

	// Datatype constructors/selectors (all suffixed with _<ID> for global uniqueness).
	Ctor        string // struct/wrapper/actor/set/map/range/task constructor
	NoneCtor    string // Option None
	SomeCtor    string // Option Some
	SomeSel     string // Option Some selector
	OkCtor      string // Result Ok
	OkSel       string // Result Ok selector
	ErrCtor     string // Result Err
	ErrSel      string // Result Err selector
	RangeStart  string // Range start selector
	RangeEnd    string // Range end selector
	SetSeqSel   string // Set underlying Seq selector
	MapKeysSel  string // Map keys Seq selector
	MapValsSel  string // Map vals Seq selector
	WrapValSel  string // Wrapper inner value selector
	TaskValSel  string // Task result value selector
	Fields      []FieldEntry
	Variants    []VariantEntry
	Elem        *TypeEntry // List/Set/Option/Range/Task/Wrapper inner
	Key         *TypeEntry // Map key / Result Ok
	Val         *TypeEntry // Map val / Result Err
	FnParams    []*TypeEntry
	FnRet       *TypeEntry

	// P0-3: nested-recursion bottom constructor metadata.
	NeedsBottom bool
	BottomCtor  string
}

type ifaceUFDecl struct {
	Name       string
	ParamSorts []string
	RetSort    string
}

type mapEntriesDecl struct {
	mapID   int
	entryID int
}

// TypeRegistry manages globally unique monomorphized SMT-LIB2 sorts across a single
// program or a pair of programs (`base` + `head` in M4 diff).
// All iteration uses deterministic ordered slices (never Go map iteration).
type TypeRegistry struct {
	entries             []*TypeEntry
	byShape             map[string]*TypeEntry
	fmtNeeded           []int
	fmtNeededSet        map[int]bool
	setSameNeeded       []int
	setSameNeededSet    map[int]bool
	mapSameNeeded       []int
	mapSameNeededSet    map[int]bool
	mapEntriesNeeded    []mapEntriesDecl
	mapEntriesNeededSet map[int]bool
	eqNeeded            []int
	eqNeededSet         map[int]bool
	eqSCCsValid         bool
	eqSCCs              [][]*TypeEntry
	eqSCCIsRec          []bool
	recursiveEqSet      map[int]bool
	seqEqNeeded         []int
	seqEqNeededSet      map[int]bool
	ordRankNeeded       []int
	ordRankNeededSet    map[int]bool
	fnAppNeeded         []int
	fnAppNeededSet      map[int]bool
	ifaceUFs            []ifaceUFDecl
	ifaceUFSet          map[string]bool
	trimUsed            bool
	waddI32Used         bool
	wsubI32Used         bool
	waddI64Used         bool
	wsubI64Used         bool
	truncI64I32Used     bool
	wmulI32Used         bool
	wmulI64Used         bool
	bandI32Used         bool
	bandI64Used         bool
	borI32Used          bool
	borI64Used          bool
	bxorI32Used         bool
	bxorI64Used         bool
	shlI32Used          bool
	shlI64Used          bool
	shruI32Used         bool
	shruI64Used         bool
	shrsI32Used         bool
	shrsI64Used         bool
	rotlI32Used         bool
	rotlI64Used         bool
	rotrI32Used         bool
	rotrI64Used         bool
	mulHiU64Used        bool
	i64ToF64Used        bool
	f64BitsUsed         bool
	utf8ValidUsed       bool
	utf8BoundaryUsed    bool
	strSplitUsed        bool
	bytesFromListResID  int
	inhibitFinalized    bool
}

// NewTypeRegistry creates an empty deterministic TypeRegistry.
func NewTypeRegistry() *TypeRegistry {
	return &TypeRegistry{
		byShape:             make(map[string]*TypeEntry),
		fmtNeededSet:        make(map[int]bool),
		setSameNeededSet:    make(map[int]bool),
		mapSameNeededSet:    make(map[int]bool),
		mapEntriesNeededSet: make(map[int]bool),
		eqNeededSet:         make(map[int]bool),
		recursiveEqSet:      make(map[int]bool),
		seqEqNeededSet:      make(map[int]bool),
		ordRankNeededSet:    make(map[int]bool),
		fnAppNeededSet:      make(map[int]bool),
		ifaceUFSet:          make(map[string]bool),
		bytesFromListResID:  -1,
	}
}

// Entries returns all registered TypeEntries in deterministic sequential ID order.
func (r *TypeRegistry) Entries() []*TypeEntry {
	return r.entries
}

// ByID returns the TypeEntry with the given ID, or nil if out of range.
func (r *TypeRegistry) ByID(id int) *TypeEntry {
	if id < 0 || id >= len(r.entries) {
		return nil
	}
	return r.entries[id]
}

// MarkTrimUsed records that symbolic `String.trim()` is used so `shr_str_trim` is declared.
func (r *TypeRegistry) MarkTrimUsed() {
	r.trimUsed = true
}

func (r *TypeRegistry) MarkWAddI32Used()     { r.waddI32Used = true }
func (r *TypeRegistry) MarkWSubI32Used()     { r.wsubI32Used = true }
func (r *TypeRegistry) MarkWAddI64Used()     { r.waddI64Used = true }
func (r *TypeRegistry) MarkWSubI64Used()     { r.wsubI64Used = true }
func (r *TypeRegistry) MarkTruncI64I32Used() { r.truncI64I32Used = true }
func (r *TypeRegistry) MarkF64BitsUsed()     { r.f64BitsUsed = true }
func (r *TypeRegistry) MarkUtf8ValidUsed()   { r.utf8ValidUsed = true }
func (r *TypeRegistry) MarkUtf8BoundaryUsed() {
	r.utf8BoundaryUsed = true
}
func (r *TypeRegistry) MarkStrSplitUsed() { r.strSplitUsed = true }

func (r *TypeRegistry) MarkBytesFromListUsed(resID int) {
	if r.bytesFromListResID < 0 {
		r.bytesFromListResID = resID
	}
}

func (r *TypeRegistry) BytesFromListResID() int {
	return r.bytesFromListResID
}

// MarkM1OpUsed marks an on-demand M1 scalar UF as needed in the preamble.
func (r *TypeRegistry) MarkM1OpUsed(op string) {
	switch op {
	case "shr_wmul_i32":
		r.wmulI32Used = true
		r.wsubI32Used = true
	case "shr_wmul_i64":
		r.wmulI64Used = true
		r.wsubI64Used = true
	case "shr_band_i32":
		r.bandI32Used = true
	case "shr_band_i64":
		r.bandI64Used = true
	case "shr_bor_i32":
		r.borI32Used = true
	case "shr_bor_i64":
		r.borI64Used = true
	case "shr_bxor_i32":
		r.bxorI32Used = true
	case "shr_bxor_i64":
		r.bxorI64Used = true
	case "shr_shl_i32":
		r.shlI32Used = true
	case "shr_shl_i64":
		r.shlI64Used = true
	case "shr_shru_i32":
		r.shruI32Used = true
	case "shr_shru_i64":
		r.shruI64Used = true
	case "shr_shrs_i32":
		r.shrsI32Used = true
	case "shr_shrs_i64":
		r.shrsI64Used = true
	case "shr_rotl_i32":
		r.rotlI32Used = true
	case "shr_rotl_i64":
		r.rotlI64Used = true
	case "shr_rotr_i32":
		r.rotrI32Used = true
	case "shr_rotr_i64":
		r.rotrI64Used = true
	case "shr_mul_hi_u64":
		r.mulHiU64Used = true
	case "shr_i64_to_f64":
		r.i64ToF64Used = true
	}
}

// MapEntriesUFName returns the `shr_map_entries_<ID>` UF name for a Map TypeEntry.
func (r *TypeRegistry) MapEntriesUFName(mapEntry, entryTypeEntry *TypeEntry) string {
	if !r.mapEntriesNeededSet[mapEntry.ID] {
		r.mapEntriesNeededSet[mapEntry.ID] = true
		r.mapEntriesNeeded = append(r.mapEntriesNeeded, mapEntriesDecl{
			mapID:   mapEntry.ID,
			entryID: entryTypeEntry.ID,
		})
	}
	return fmt.Sprintf("shr_map_entries_%d", mapEntry.ID)
}

// FormatUFName returns the `shr_fmt_<ID>` uninterpreted function name for entry e
// and marks it as needed in the preamble (P1-9).
func (r *TypeRegistry) FormatUFName(e *TypeEntry) string {
	if e == nil {
		return "shr_fmt_unit"
	}
	if !r.fmtNeededSet[e.ID] {
		r.fmtNeededSet[e.ID] = true
		r.fmtNeeded = append(r.fmtNeeded, e.ID)
	}
	return fmt.Sprintf("shr_fmt_%d", e.ID)
}

// SetSameUFName returns the `shr_set_same_<ID>` UF name for a Set TypeEntry.
func (r *TypeRegistry) SetSameUFName(e *TypeEntry) string {
	if !r.setSameNeededSet[e.ID] {
		r.setSameNeededSet[e.ID] = true
		r.setSameNeeded = append(r.setSameNeeded, e.ID)
	}
	return fmt.Sprintf("shr_set_same_%d", e.ID)
}

// MapSameUFName returns the `shr_map_same_<ID>` UF name for a Map TypeEntry.
func (r *TypeRegistry) MapSameUFName(e *TypeEntry) string {
	if !r.mapSameNeededSet[e.ID] {
		r.mapSameNeededSet[e.ID] = true
		r.mapSameNeeded = append(r.mapSameNeeded, e.ID)
	}
	return fmt.Sprintf("shr_map_same_%d", e.ID)
}

// SeqEqUFName returns the `shr_seq_eq_<ID>` UF name for a List/Seq whose element
// type transitively contains Float64.
func (r *TypeRegistry) SeqEqUFName(elemEntry *TypeEntry) string {
	if !r.seqEqNeededSet[elemEntry.ID] {
		r.seqEqNeededSet[elemEntry.ID] = true
		r.seqEqNeeded = append(r.seqEqNeeded, elemEntry.ID)
	}
	return fmt.Sprintf("shr_seq_eq_%d", elemEntry.ID)
}

// OrdRankUFName returns the `shr_ord_rank_<ID>` Real-embedding UF name for an
// Ord type entry (and marks both `shr_ord_rank_<ID>` and `shr_ord_inv_<ID>` needed).
func (r *TypeRegistry) OrdRankUFName(entry *TypeEntry) string {
	if !r.ordRankNeededSet[entry.ID] {
		r.ordRankNeededSet[entry.ID] = true
		r.ordRankNeeded = append(r.ordRankNeeded, entry.ID)
	}
	return fmt.Sprintf("shr_ord_rank_%d", entry.ID)
}

// FnAppUFName returns the `shr_fnapp_<ID>` uninterpreted apply function name for
// a pure FnType entry e and marks it as needed in the preamble.
func (r *TypeRegistry) FnAppUFName(e *TypeEntry) string {
	if !r.fnAppNeededSet[e.ID] {
		r.fnAppNeededSet[e.ID] = true
		r.fnAppNeeded = append(r.fnAppNeeded, e.ID)
	}
	return fmt.Sprintf("shr_fnapp_%d", e.ID)
}

// RegisterIfaceUF registers an uninterpreted function for an abstract interface method
// call inside a generic function body (outside contracts).
func (r *TypeRegistry) RegisterIfaceUF(name string, paramSorts []string, retSort string) string {
	if !r.ifaceUFSet[name] {
		r.ifaceUFSet[name] = true
		cp := make([]string, len(paramSorts))
		copy(cp, paramSorts)
		r.ifaceUFs = append(r.ifaceUFs, ifaceUFDecl{
			Name:       name,
			ParamSorts: cp,
			RetSort:    retSort,
		})
	}
	return name
}

// ShapeKey computes the canonical recursive structural shape key for t under lookup.
// Two types from base and head with the exact same recursive structural shape
// produce identical ShapeKeys (enabling M4's shared type table).
func ShapeKey(t sir.Type, lookup func(mod, name string) *sir.TypeDeclInfo) string {
	return shapeKeyRec(t, lookup, nil)
}

func shapeKeyRec(t sir.Type, lookup func(mod, name string) *sir.TypeDeclInfo, stack []string) string {
	if t == nil {
		return "Prim:Unit"
	}
	t = sir.Prune(t)
	if t == nil || sir.IsErrorType(t) {
		return "Prim:Unit"
	}
	switch v := t.(type) {
	case *sir.PrimType:
		return "Prim:" + v.Kind.String()
	case *sir.TypeParamType:
		return "TParam:" + v.Name
	case *sir.InferVar:
		return "Prim:Unit"
	case *sir.DerivedHandleType:
		if v.Effect != nil {
			return "Derived:" + v.Effect.Module + "." + v.Effect.Name
		}
		return "Derived:unknown"
	case *sir.FnType:
		var b strings.Builder
		b.WriteString("Fn(")
		for i, p := range v.Params {
			if i > 0 {
				b.WriteByte(',')
			}
			if p.Mutable {
				b.WriteString("mut:")
			}
			b.WriteString(shapeKeyRec(p.Type, lookup, stack))
		}
		b.WriteString(")->")
		b.WriteString(shapeKeyRec(v.Return, lookup, stack))
		return b.String()
	case *sir.NamedType:
		// Prelude generic / built-in types.
		if v.Module == "" {
			switch v.Name {
			case "Unit":
				return "Prim:Unit"
			case "Bool":
				return "Prim:Bool"
			case "Int32":
				return "Prim:Int32"
			case "Int64":
				return "Prim:Int64"
			case "Float64":
				return "Prim:Float64"
			case "String":
				return "Prim:String"
			case "Bytes":
				return "Prim:Bytes"
			case "List":
				return "List<" + shapeArg(v.Args, 0, lookup, stack) + ">"
			case "Set":
				return "Set<" + shapeArg(v.Args, 0, lookup, stack) + ">"
			case "Map":
				return "Map<" + shapeArg(v.Args, 0, lookup, stack) + "," + shapeArg(v.Args, 1, lookup, stack) + ">"
			case "Option":
				return "Option<" + shapeArg(v.Args, 0, lookup, stack) + ">"
			case "Result":
				return "Result<" + shapeArg(v.Args, 0, lookup, stack) + "," + shapeArg(v.Args, 1, lookup, stack) + ">"
			case "Range":
				return "Range<" + shapeArg(v.Args, 0, lookup, stack) + ">"
			case "Task":
				return "Task<" + shapeArg(v.Args, 0, lookup, stack) + ">"
			}
		}

		// Cycle check using nominal instantiation identity.
		instID := nominalInstID(v)
		for i := len(stack) - 1; i >= 0; i-- {
			if stack[i] == instID {
				return fmt.Sprintf("@rec(%d:%s)", len(stack)-1-i, instID)
			}
		}
		var decl *sir.TypeDeclInfo
		if lookup != nil {
			decl = lookup(v.Module, v.Name)
		}
		if decl == nil {
			return "Opaque:" + instID
		}
		nextStack := append(stack, instID)
		switch decl.Kind {
		case sir.SymStruct:
			var b strings.Builder
			b.WriteString("Struct(")
			b.WriteString(v.Module)
			b.WriteByte('.')
			b.WriteString(v.Name)
			b.WriteString(":{")
			for i, f := range decl.Fields {
				if i > 0 {
					b.WriteByte(',')
				}
				ft := substTypeParams(f.Type, decl.TypeParams, v.Args)
				b.WriteString(f.Name)
				b.WriteByte(':')
				b.WriteString(shapeKeyRec(ft, lookup, nextStack))
			}
			b.WriteString("})")
			return b.String()
		case sir.SymEnum:
			var b strings.Builder
			b.WriteString("Enum(")
			b.WriteString(v.Module)
			b.WriteByte('.')
			b.WriteString(v.Name)
			b.WriteString(":{")
			for i, vr := range decl.Variants {
				if i > 0 {
					b.WriteByte(',')
				}
				b.WriteString(vr.Name)
				b.WriteByte('(')
				for j, pt := range vr.Payload {
					if j > 0 {
						b.WriteByte(',')
					}
					sub := substTypeParams(pt, decl.TypeParams, v.Args)
					b.WriteString(shapeKeyRec(sub, lookup, nextStack))
				}
				b.WriteByte(')')
			}
			b.WriteString("})")
			return b.String()
		case sir.SymTypeWrapper:
			inner := substTypeParams(decl.InnerType, decl.TypeParams, v.Args)
			return "Wrap(" + v.Module + "." + v.Name + "(" + shapeKeyRec(inner, lookup, nextStack) + "))"
		case sir.SymActor:
			var b strings.Builder
			b.WriteString("Actor(")
			b.WriteString(v.Module)
			b.WriteByte('.')
			b.WriteString(v.Name)
			b.WriteByte('(')
			for i, cp := range decl.CtorParams {
				if i > 0 {
					b.WriteByte(',')
				}
				ct := substTypeParams(cp.Type, decl.TypeParams, v.Args)
				b.WriteString(cp.Name)
				b.WriteByte(':')
				b.WriteString(shapeKeyRec(ct, lookup, nextStack))
			}
			b.WriteString("))")
			return b.String()
		default:
			return "Opaque:" + instID
		}
	default:
		return "Prim:Unit"
	}
}

func shapeArg(args []sir.Type, idx int, lookup func(mod, name string) *sir.TypeDeclInfo, stack []string) string {
	if idx < len(args) {
		return shapeKeyRec(args[idx], lookup, stack)
	}
	return "Prim:Unit"
}

func nominalInstID(nt *sir.NamedType) string {
	if nt == nil {
		return ""
	}
	return nt.String()
}

// Register ensures t (and all transitively referenced types) are registered in r
// and returns the canonical *TypeEntry for t.
func (r *TypeRegistry) Register(t sir.Type, lookup func(mod, name string) *sir.TypeDeclInfo) *TypeEntry {
	if t == nil {
		t = sir.TypeUnit
	}
	t = sir.Prune(t)
	if t == nil || sir.IsErrorType(t) {
		t = sir.TypeUnit
	}
	sk := ShapeKey(t, lookup)
	if existing, ok := r.byShape[sk]; ok {
		return existing
	}

	r.inhibitFinalized = false
	id := len(r.entries)
	entry := &TypeEntry{
		ID:              id,
		ShapeKey:        sk,
		Type:            t,
		ContainsFloat64: sir.ContainsFloat64(t, lookup),
	}
	// Insert into tables BEFORE recursing into fields/args to handle recursive types cleanly.
	r.entries = append(r.entries, entry)
	r.byShape[sk] = entry

	switch v := t.(type) {
	case *sir.PrimType:
		switch v.Kind {
		case sir.PrimUnit:
			entry.Kind = TEUnit
			entry.Sort = "ShrUnit"
			entry.Ctor = "mk_unit"
		case sir.PrimBool:
			entry.Kind = TEPrim
			entry.Sort = "Bool"
		case sir.PrimInt32, sir.PrimInt64:
			entry.Kind = TEPrim
			entry.Sort = "Int"
		case sir.PrimFloat64:
			entry.Kind = TEPrim
			entry.Sort = "Float64"
			entry.ContainsFloat64 = true
		case sir.PrimString:
			entry.Kind = TEPrim
			entry.Sort = "String"
		case sir.PrimBytes:
			entry.Kind = TEBytes
			entry.Sort = "ShrBytes"
			entry.Ctor = "mk_bytes"
		}
		return entry

	case *sir.TypeParamType:
		entry.Kind = TETypeParam
		entry.Name = v.Name
		entry.Sort = fmt.Sprintf("ShrTParam_%d_%s", id, SanitizeIdent(v.Name))
		return entry

	case *sir.FnType:
		entry.Kind = TEFn
		entry.Sort = fmt.Sprintf("ShrFn_%d", id)
		entry.FnParams = make([]*TypeEntry, len(v.Params))
		for i, p := range v.Params {
			entry.FnParams[i] = r.Register(p.Type, lookup)
		}
		entry.FnRet = r.Register(v.Return, lookup)
		return entry

	case *sir.DerivedHandleType:
		entry.Kind = TEOpaque
		if v.Effect != nil {
			entry.Module = v.Effect.Module
			entry.Name = v.Effect.Name
		}
		entry.Sort = fmt.Sprintf("ShrDerived_%d", id)
		return entry

	case *sir.NamedType:
		entry.Module = v.Module
		entry.Name = v.Name
		if v.Module == "" {
			switch v.Name {
			case "Unit":
				entry.Kind = TEUnit
				entry.Sort = "ShrUnit"
				entry.Ctor = "mk_unit"
				return entry
			case "Bool":
				entry.Kind = TEPrim
				entry.Sort = "Bool"
				return entry
			case "Int32", "Int64":
				entry.Kind = TEPrim
				entry.Sort = "Int"
				return entry
			case "Float64":
				entry.Kind = TEPrim
				entry.Sort = "Float64"
				entry.ContainsFloat64 = true
				return entry
			case "String":
				entry.Kind = TEPrim
				entry.Sort = "String"
				return entry
			case "Bytes":
				entry.Kind = TEBytes
				entry.Sort = "ShrBytes"
				entry.Ctor = "mk_bytes"
				return entry
			case "List":
				entry.Kind = TEList
				elemT := typeArgOrUnit(v.Args, 0)
				entry.Elem = r.Register(elemT, lookup)
				entry.Sort = fmt.Sprintf("(Seq %s)", entry.Elem.Sort)
				return entry
			case "Set":
				entry.Kind = TESet
				elemT := typeArgOrUnit(v.Args, 0)
				entry.Elem = r.Register(elemT, lookup)
				entry.Sort = fmt.Sprintf("ShrSet_%d", id)
				entry.Ctor = fmt.Sprintf("mk_set_%d", id)
				entry.SetSeqSel = fmt.Sprintf("set_seq_%d", id)
				return entry
			case "Map":
				entry.Kind = TEMap
				kT := typeArgOrUnit(v.Args, 0)
				vT := typeArgOrUnit(v.Args, 1)
				entry.Key = r.Register(kT, lookup)
				entry.Val = r.Register(vT, lookup)
				entry.Sort = fmt.Sprintf("ShrMap_%d", id)
				entry.Ctor = fmt.Sprintf("mk_map_%d", id)
				entry.MapKeysSel = fmt.Sprintf("map_keys_%d", id)
				entry.MapValsSel = fmt.Sprintf("map_vals_%d", id)
				return entry
			case "Option":
				entry.Kind = TEOption
				elemT := typeArgOrUnit(v.Args, 0)
				entry.Elem = r.Register(elemT, lookup)
				entry.Sort = fmt.Sprintf("ShrOpt_%d", id)
				entry.NoneCtor = fmt.Sprintf("mk_None_%d", id)
				entry.SomeCtor = fmt.Sprintf("mk_Some_%d", id)
				entry.SomeSel = fmt.Sprintf("sel_Some_%d_0", id)
				return entry
			case "Result":
				entry.Kind = TEResult
				okT := typeArgOrUnit(v.Args, 0)
				errT := typeArgOrUnit(v.Args, 1)
				entry.Key = r.Register(okT, lookup)
				entry.Val = r.Register(errT, lookup)
				entry.Sort = fmt.Sprintf("ShrRes_%d", id)
				entry.OkCtor = fmt.Sprintf("mk_Ok_%d", id)
				entry.OkSel = fmt.Sprintf("sel_Ok_%d_0", id)
				entry.ErrCtor = fmt.Sprintf("mk_Err_%d", id)
				entry.ErrSel = fmt.Sprintf("sel_Err_%d_0", id)
				return entry
			case "Range":
				entry.Kind = TERange
				elemT := typeArgOrUnit(v.Args, 0)
				entry.Elem = r.Register(elemT, lookup)
				entry.Sort = fmt.Sprintf("ShrRange_%d", id)
				entry.Ctor = fmt.Sprintf("mk_Range_%d", id)
				entry.RangeStart = fmt.Sprintf("sel_Range_%d_start", id)
				entry.RangeEnd = fmt.Sprintf("sel_Range_%d_end", id)
				return entry
			case "Task":
				entry.Kind = TETask
				elemT := typeArgOrUnit(v.Args, 0)
				entry.Elem = r.Register(elemT, lookup)
				entry.Sort = fmt.Sprintf("ShrTask_%d", id)
				entry.Ctor = fmt.Sprintf("mk_Task_%d", id)
				entry.TaskValSel = fmt.Sprintf("sel_Task_%d_val", id)
				return entry
			}
		}

		var decl *sir.TypeDeclInfo
		if lookup != nil {
			decl = lookup(v.Module, v.Name)
		}
		if decl == nil {
			entry.Kind = TEOpaque
			entry.Sort = fmt.Sprintf("ShrOpaque_%d_%s", id, SanitizeIdent(v.Name))
			return entry
		}

		switch decl.Kind {
		case sir.SymStruct:
			entry.Kind = TEStruct
			entry.Sort = fmt.Sprintf("ShrStruct_%d_%s", id, SanitizeIdent(v.Name))
			if v.Module == "" && v.Name == "MapEntry" {
				entry.Ctor = fmt.Sprintf("mk_MapEntry_%d", id)
			} else {
				entry.Ctor = fmt.Sprintf("mk_struct_%d", id)
			}
			entry.Fields = make([]FieldEntry, len(decl.Fields))
			for i, f := range decl.Fields {
				ft := substTypeParams(f.Type, decl.TypeParams, v.Args)
				fe := r.Register(ft, lookup)
				entry.Fields[i] = FieldEntry{
					Name:     f.Name,
					Selector: fmt.Sprintf("fld_%d_%s", id, SanitizeIdent(f.Name)),
					Type:     ft,
					Entry:    fe,
				}
			}
			return entry

		case sir.SymEnum:
			if len(decl.Variants) == 0 {
				entry.Kind = TEOpaque
				entry.Sort = fmt.Sprintf("ShrEnum_%d_%s", id, SanitizeIdent(v.Name))
				return entry
			}
			entry.Kind = TEEnum
			entry.Sort = fmt.Sprintf("ShrEnum_%d_%s", id, SanitizeIdent(v.Name))
			entry.Variants = make([]VariantEntry, len(decl.Variants))
			for vi, vr := range decl.Variants {
				ve := VariantEntry{
					Name:      vr.Name,
					Ctor:      fmt.Sprintf("mk_var_%d_%d_%s", id, vi, SanitizeIdent(vr.Name)),
					Selectors: make([]string, len(vr.Payload)),
					Payloads:  make([]*TypeEntry, len(vr.Payload)),
					Types:     make([]sir.Type, len(vr.Payload)),
				}
				for pi, pt := range vr.Payload {
					sub := substTypeParams(pt, decl.TypeParams, v.Args)
					ve.Types[pi] = sub
					ve.Payloads[pi] = r.Register(sub, lookup)
					ve.Selectors[pi] = fmt.Sprintf("sel_%d_%d_%d", id, vi, pi)
				}
				entry.Variants[vi] = ve
			}
			return entry

		case sir.SymTypeWrapper:
			entry.Kind = TEWrapper
			entry.Sort = fmt.Sprintf("ShrWrap_%d_%s", id, SanitizeIdent(v.Name))
			entry.Ctor = fmt.Sprintf("mk_wrap_%d", id)
			entry.WrapValSel = fmt.Sprintf("wrap_val_%d", id)
			inner := substTypeParams(decl.InnerType, decl.TypeParams, v.Args)
			entry.Elem = r.Register(inner, lookup)
			return entry

		case sir.SymActor:
			entry.Kind = TEActor
			entry.Sort = fmt.Sprintf("ShrActor_%d_%s", id, SanitizeIdent(v.Name))
			entry.Ctor = fmt.Sprintf("mk_actor_%d", id)
			entry.Fields = make([]FieldEntry, len(decl.CtorParams))
			for i, cp := range decl.CtorParams {
				ct := substTypeParams(cp.Type, decl.TypeParams, v.Args)
				ce := r.Register(ct, lookup)
				entry.Fields[i] = FieldEntry{
					Name:     cp.Name,
					Selector: fmt.Sprintf("actor_ctor_%d_%s", id, SanitizeIdent(cp.Name)),
					Type:     ct,
					Entry:    ce,
				}
			}
			return entry

		default:
			entry.Kind = TEOpaque
			entry.Sort = fmt.Sprintf("ShrOpaque_%d_%s", id, SanitizeIdent(v.Name))
			return entry
		}

	default:
		entry.Kind = TEUnit
		entry.Sort = "ShrUnit"
		entry.Ctor = "mk_unit"
		return entry
	}
}

func typeArgOrUnit(args []sir.Type, idx int) sir.Type {
	if idx < len(args) && args[idx] != nil {
		return args[idx]
	}
	return sir.TypeUnit
}

// substTypeParams replaces TypeParamType references according to decl.TypeParams -> args.
func substTypeParams(t sir.Type, params []*sir.TypeParamInfo, args []sir.Type) sir.Type {
	if t == nil || len(params) == 0 || len(args) == 0 {
		return t
	}
	// Map non-effect-row type params positionally to args.
	var typeParamNames []string
	for _, p := range params {
		if p != nil && !p.IsEffectRow {
			typeParamNames = append(typeParamNames, p.Name)
		}
	}
	return substTypeParamsByNames(t, typeParamNames, args)
}

func substTypeParamsByNames(t sir.Type, names []string, args []sir.Type) sir.Type {
	if t == nil || len(names) == 0 || len(args) == 0 {
		return t
	}
	t = sir.Prune(t)
	switch v := t.(type) {
	case *sir.TypeParamType:
		for i, name := range names {
			if name == v.Name && i < len(args) && args[i] != nil {
				return args[i]
			}
		}
		return v
	case *sir.NamedType:
		if len(v.Args) == 0 {
			return v
		}
		newArgs := make([]sir.Type, len(v.Args))
		changed := false
		for i, a := range v.Args {
			sub := substTypeParamsByNames(a, names, args)
			newArgs[i] = sub
			if sub != a {
				changed = true
			}
		}
		if !changed {
			return v
		}
		return &sir.NamedType{Module: v.Module, Name: v.Name, Kind: v.Kind, Args: newArgs}
	case *sir.FnType:
		newParams := make([]sir.FnParamType, len(v.Params))
		changed := false
		for i, p := range v.Params {
			sub := substTypeParamsByNames(p.Type, names, args)
			newParams[i] = sir.FnParamType{Name: p.Name, Type: sub, Mutable: p.Mutable}
			if sub != p.Type {
				changed = true
			}
		}
		newRet := substTypeParamsByNames(v.Return, names, args)
		if newRet != v.Return {
			changed = true
		}
		if !changed {
			return v
		}
		return &sir.FnType{Params: newParams, Return: newRet, Effects: v.Effects}
	default:
		return t
	}
}

// -----------------------------------------------------------------------------
// M2 Equality Lowering (fp.eq for Float64, structural shr_eq_<ID> for composites)
// -----------------------------------------------------------------------------

// EmitEquality produces the exact Sheer `==` SMT expression for operands of type t.
// Per M2, Float64 equality ALWAYS lowers to `fp.eq` (NEVER raw `=`).
func (r *TypeRegistry) EmitEquality(t sir.Type, lookup func(mod, name string) *sir.TypeDeclInfo, a, b Expr) Expr {
	entry := r.Register(t, lookup)
	return r.emitEqualityEntry(entry, a, b)
}

func (r *TypeRegistry) emitEqualityEntry(entry *TypeEntry, a, b Expr) Expr {
	if entry == nil || !entry.ContainsFloat64 {
		return Eq(a, b)
	}
	if entry.Kind == TEPrim && entry.Sort == "Float64" {
		return FPEq(a, b)
	}
	if entry.Kind == TEList && entry.Elem != nil {
		uf := r.SeqEqUFName(entry.Elem)
		return CallExpr(uf, sir.TypeBool, a, b)
	}
	if entry.Kind == TEMap && entry.Val != nil {
		uf := r.SeqEqUFName(entry.Val)
		return And(
			Eq(CallExpr(entry.MapKeysSel, nil, a), CallExpr(entry.MapKeysSel, nil, b)),
			CallExpr(uf, sir.TypeBool, CallExpr(entry.MapValsSel, nil, a), CallExpr(entry.MapValsSel, nil, b)),
		)
	}
	// Composite datatype containing Float64: mark shr_eq_<ID> needed (and transitive children).
	r.markEqNeeded(entry)
	return CallExpr(fmt.Sprintf("shr_eq_%d", entry.ID), sir.TypeBool, a, b)
}

func (r *TypeRegistry) markEqNeeded(entry *TypeEntry) {
	if entry == nil || !entry.ContainsFloat64 {
		return
	}
	if entry.Kind == TEPrim || entry.Kind == TEList || entry.Kind == TEMap {
		if entry.Kind == TEList && entry.Elem != nil {
			r.SeqEqUFName(entry.Elem)
			r.markEqNeeded(entry.Elem)
		} else if entry.Kind == TEMap && entry.Val != nil {
			r.SeqEqUFName(entry.Val)
			r.markEqNeeded(entry.Val)
		}
		return
	}
	if r.eqNeededSet[entry.ID] {
		return
	}
	r.eqNeededSet[entry.ID] = true
	r.eqSCCsValid = false
	// Register children first so non-recursive helpers appear before callers.
	switch entry.Kind {
	case TEOption, TERange, TETask, TEWrapper, TESet:
		r.markEqNeeded(entry.Elem)
	case TEResult:
		r.markEqNeeded(entry.Key)
		r.markEqNeeded(entry.Val)
	case TEStruct, TEActor:
		for _, f := range entry.Fields {
			r.markEqNeeded(f.Entry)
		}
	case TEEnum:
		for _, vr := range entry.Variants {
			for _, pe := range vr.Payloads {
				r.markEqNeeded(pe)
			}
		}
	}
	r.eqNeeded = append(r.eqNeeded, entry.ID)
}

func isDirectEqHelper(e *TypeEntry) bool {
	if e == nil || !e.ContainsFloat64 {
		return false
	}
	switch e.Kind {
	case TEPrim, TEList, TEMap:
		return false
	default:
		return true
	}
}

func directEqDeps(e *TypeEntry) []int {
	var deps []int
	seen := make(map[int]bool)
	add := func(child *TypeEntry) {
		if isDirectEqHelper(child) && !seen[child.ID] {
			seen[child.ID] = true
			deps = append(deps, child.ID)
		}
	}
	switch e.Kind {
	case TEOption, TERange, TEWrapper:
		add(e.Elem)
	case TEResult:
		add(e.Key)
		add(e.Val)
	case TEStruct:
		for _, f := range e.Fields {
			add(f.Entry)
		}
	case TEEnum:
		for _, vr := range e.Variants {
			for _, pe := range vr.Payloads {
				add(pe)
			}
		}
	}
	return deps
}

// ComputeEqSCCs computes Tarjan SCCs over all needed `shr_eq_<ID>` helpers in
// deterministic dependency-first topological order and records which helpers
// are recursive (or transitively call a recursive helper) in r.recursiveEqSet.
func (r *TypeRegistry) ComputeEqSCCs() ([][]*TypeEntry, []bool) {
	if r.eqSCCsValid {
		return r.eqSCCs, r.eqSCCIsRec
	}
	eqIDs := append([]int(nil), r.eqNeeded...)
	slices.Sort(eqIDs)

	index := 0
	indices := make(map[int]int, len(eqIDs))
	lowlink := make(map[int]int, len(eqIDs))
	onStack := make(map[int]bool, len(eqIDs))
	var stack []int
	var sccs [][]*TypeEntry

	var strongConnect func(v int)
	strongConnect = func(v int) {
		indices[v] = index
		lowlink[v] = index
		index++
		stack = append(stack, v)
		onStack[v] = true

		for _, w := range directEqDeps(r.entries[v]) {
			if !r.eqNeededSet[w] {
				continue
			}
			if _, visited := indices[w]; !visited {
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
			var scc []*TypeEntry
			for {
				w := stack[len(stack)-1]
				stack = stack[:len(stack)-1]
				onStack[w] = false
				scc = append(scc, r.entries[w])
				if w == v {
					break
				}
			}
			slices.SortFunc(scc, func(a, b *TypeEntry) int {
				return cmp.Compare(a.ID, b.ID)
			})
			sccs = append(sccs, scc)
		}
	}

	for _, id := range eqIDs {
		if _, visited := indices[id]; !visited {
			strongConnect(id)
		}
	}

	r.recursiveEqSet = make(map[int]bool, len(eqIDs))
	isRecFlags := make([]bool, len(sccs))
	for i, scc := range sccs {
		isRec := len(scc) > 1
		if len(scc) == 1 && slices.Contains(directEqDeps(scc[0]), scc[0].ID) {
			isRec = true
		}
		isRecFlags[i] = isRec

		reachesRec := isRec
		if !reachesRec {
			for _, e := range scc {
				for _, dep := range directEqDeps(e) {
					if r.recursiveEqSet[dep] {
						reachesRec = true
						break
					}
				}
				if reachesRec {
					break
				}
			}
		}
		if reachesRec {
			for _, e := range scc {
				r.recursiveEqSet[e.ID] = true
			}
		}
	}

	r.eqSCCs = sccs
	r.eqSCCIsRec = isRecFlags
	r.eqSCCsValid = true
	return sccs, isRecFlags
}

// IsRecursiveEqOp reports whether op is a recursive (or transitively recursive)
// `shr_eq_<ID>` equality helper.
func (r *TypeRegistry) IsRecursiveEqOp(op string) bool {
	if r == nil || !strings.HasPrefix(op, "shr_eq_") {
		return false
	}
	var id int
	if _, err := fmt.Sscanf(op, "shr_eq_%d", &id); err != nil {
		return false
	}
	if !r.eqSCCsValid {
		r.ComputeEqSCCs()
	}
	return r.recursiveEqSet[id]
}

// -----------------------------------------------------------------------------
// P0-3 SCC Computation & Fixed-Point Inhabitation Check
// -----------------------------------------------------------------------------

func isDatatypeEntry(e *TypeEntry) bool {
	if e == nil {
		return false
	}
	switch e.Kind {
	case TEOption, TEResult, TERange, TESet, TEMap, TETask, TEStruct, TEEnum, TEWrapper, TEActor:
		return true
	default:
		return false
	}
}

// directDatatypeDeps returns the deterministic list of datatype entry IDs referenced
// by any constructor field of e (looking through List/Seq wrappers).
func directDatatypeDeps(e *TypeEntry) []int {
	var deps []int
	seen := make(map[int]bool)
	var collect func(child *TypeEntry)
	collect = func(child *TypeEntry) {
		if child == nil {
			return
		}
		if child.Kind == TEList {
			collect(child.Elem)
			return
		}
		if isDatatypeEntry(child) {
			if !seen[child.ID] {
				seen[child.ID] = true
				deps = append(deps, child.ID)
			}
		}
	}
	switch e.Kind {
	case TEOption, TERange, TESet, TETask, TEWrapper:
		collect(e.Elem)
	case TEResult, TEMap:
		collect(e.Key)
		collect(e.Val)
	case TEStruct, TEActor:
		for _, f := range e.Fields {
			collect(f.Entry)
		}
	case TEEnum:
		for _, vr := range e.Variants {
			for _, p := range vr.Payloads {
				collect(p)
			}
		}
	}
	return deps
}

// fieldContainsUnmarkedSCC reports whether child (looking through List/Seq) references
// any datatype in sccSet that is not yet marked inhabited.
func fieldContainsUnmarkedSCC(child *TypeEntry, sccSet map[int]bool, inhabited map[int]bool) bool {
	if child == nil {
		return false
	}
	if child.Kind == TEList {
		return fieldContainsUnmarkedSCC(child.Elem, sccSet, inhabited)
	}
	if sccSet[child.ID] && !inhabited[child.ID] {
		return true
	}
	return false
}

// FinalizeInhabitation computes Tarjan SCCs across all registered datatype entries
// and marks NeedsBottom / BottomCtor on any datatype in an SCC without a grounded
// constructor (P0-3). Returns SCCs in topological emission order (dependencies first).
func (r *TypeRegistry) FinalizeInhabitation() [][]*TypeEntry {
	var dtIDs []int
	for _, e := range r.entries {
		if isDatatypeEntry(e) {
			dtIDs = append(dtIDs, e.ID)
		}
	}

	// Standard Tarjan's SCC in deterministic ascending ID order.
	index := 0
	indices := make(map[int]int, len(dtIDs))
	lowlink := make(map[int]int, len(dtIDs))
	onStack := make(map[int]bool, len(dtIDs))
	var stack []int
	var sccs [][]*TypeEntry

	var strongConnect func(v int)
	strongConnect = func(v int) {
		indices[v] = index
		lowlink[v] = index
		index++
		stack = append(stack, v)
		onStack[v] = true

		for _, w := range directDatatypeDeps(r.entries[v]) {
			if _, visited := indices[w]; !visited {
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
			var scc []*TypeEntry
			for {
				w := stack[len(stack)-1]
				stack = stack[:len(stack)-1]
				onStack[w] = false
				scc = append(scc, r.entries[w])
				if w == v {
					break
				}
			}
			slices.SortFunc(scc, func(a, b *TypeEntry) int {
				return cmp.Compare(a.ID, b.ID)
			})
			sccs = append(sccs, scc)
		}
	}

	for _, id := range dtIDs {
		if _, visited := indices[id]; !visited {
			strongConnect(id)
		}
	}

	// Run P0-3 fixed-point inhabitation check per SCC.
	for _, scc := range sccs {
		sccSet := make(map[int]bool, len(scc))
		inhabited := make(map[int]bool, len(scc))
		for _, e := range scc {
			sccSet[e.ID] = true
			e.NeedsBottom = false
			e.BottomCtor = ""
		}

		changed := true
		for changed {
			changed = false
			for _, e := range scc {
				if inhabited[e.ID] {
					continue
				}
				if hasGroundedConstructor(e, sccSet, inhabited) {
					inhabited[e.ID] = true
					changed = true
				}
			}
		}

		for _, e := range scc {
			if !inhabited[e.ID] {
				e.NeedsBottom = true
				e.BottomCtor = fmt.Sprintf("mk_bottom_%d", e.ID)
			}
		}
	}

	r.inhibitFinalized = true
	return sccs
}

func hasGroundedConstructor(e *TypeEntry, sccSet map[int]bool, inhabited map[int]bool) bool {
	switch e.Kind {
	case TEOption:
		// `mk_None_<id>` is always nullary!
		return true
	case TEResult:
		// Grounded if either Ok or Err is grounded.
		return !fieldContainsUnmarkedSCC(e.Key, sccSet, inhabited) || !fieldContainsUnmarkedSCC(e.Val, sccSet, inhabited)
	case TERange, TETask, TEWrapper:
		return !fieldContainsUnmarkedSCC(e.Elem, sccSet, inhabited)
	case TESet:
		// Set wraps (Seq Elem); if Elem is in the same SCC (e.g. Set<Node> inside Node),
		// treat (Seq Elem) as referencing unmarked Elem per P0-3.
		return !fieldContainsUnmarkedSCC(e.Elem, sccSet, inhabited)
	case TEMap:
		return !fieldContainsUnmarkedSCC(e.Key, sccSet, inhabited) && !fieldContainsUnmarkedSCC(e.Val, sccSet, inhabited)
	case TEStruct, TEActor:
		for _, f := range e.Fields {
			if fieldContainsUnmarkedSCC(f.Entry, sccSet, inhabited) {
				return false
			}
		}
		return true
	case TEEnum:
		for _, vr := range e.Variants {
			ok := true
			for _, p := range vr.Payloads {
				if fieldContainsUnmarkedSCC(p, sccSet, inhabited) {
					ok = false
					break
				}
			}
			if ok {
				return true
			}
		}
		return false
	default:
		return true
	}
}

// -----------------------------------------------------------------------------
// Preamble Emission
// -----------------------------------------------------------------------------

// EmitPreamble emits the complete deterministic SMT-LIB2 session preamble for all
// registered sorts, datatypes, equality predicates, and helper functions.
func (r *TypeRegistry) EmitPreamble() []string {
	sccs := r.FinalizeInhabitation()

	var lines []string
	// Core base definitions (100% portable across Z3 5.5+ and cvc5 1.1+).
	lines = append(lines,
		`(define-fun shr_byte_re () RegLan (re.* (re.range "\u{00}" "\u{ff}")))`,
		`(declare-datatypes ((ShrUnit 0)) (((mk_unit))))`,
		`(declare-datatypes ((ShrBytes 0)) (((mk_bytes (bytes_raw String)))))`,
		`(define-fun shr_in_i32 ((x Int)) Bool (and (<= (- 2147483648) x) (<= x 2147483647)))`,
		`(define-fun shr_in_i64 ((x Int)) Bool (and (<= (- 9223372036854775808) x) (<= x 9223372036854775807)))`,
		`(define-fun shr_tdiv ((a Int) (b Int)) Int (ite (>= a 0) (ite (>= b 0) (div a b) (- (div a (- b)))) (ite (>= b 0) (- (div (- a) b)) (div (- a) (- b)))))`,
		`(define-fun shr_tmod ((a Int) (b Int)) Int (- a (* (shr_tdiv a b) b)))`,
		`(define-fun shr_int_str ((n Int)) String (ite (< n 0) (str.++ "-" (str.from_int (- n))) (str.from_int n)))`,
	)

	if r.trimUsed {
		lines = append(lines, `(declare-fun shr_str_trim (String) String)`)
	}
	if r.waddI32Used {
		lines = append(lines, `(define-fun shr_wadd_i32 ((a Int) (b Int)) Int (let ((s (+ a b))) (ite (> s 2147483647) (- s 4294967296) (ite (< s (- 2147483648)) (+ s 4294967296) s))))`)
	}
	if r.wsubI32Used {
		lines = append(lines, `(define-fun shr_wsub_i32 ((a Int) (b Int)) Int (let ((d (- a b))) (ite (> d 2147483647) (- d 4294967296) (ite (< d (- 2147483648)) (+ d 4294967296) d))))`)
	}
	if r.waddI64Used {
		lines = append(lines, `(define-fun shr_wadd_i64 ((a Int) (b Int)) Int (let ((s (+ a b))) (ite (> s 9223372036854775807) (- s 18446744073709551616) (ite (< s (- 9223372036854775808)) (+ s 18446744073709551616) s))))`)
	}
	if r.wsubI64Used {
		lines = append(lines, `(define-fun shr_wsub_i64 ((a Int) (b Int)) Int (let ((d (- a b))) (ite (> d 9223372036854775807) (- d 18446744073709551616) (ite (< d (- 9223372036854775808)) (+ d 18446744073709551616) d))))`)
	}
	if r.truncI64I32Used {
		lines = append(lines, `(define-fun shr_trunc_i64_to_i32 ((v Int)) Int (let ((u (mod v 4294967296))) (ite (>= u 2147483648) (- u 4294967296) u)))`)
	}
	if r.wmulI32Used {
		lines = append(lines, `(declare-fun shr_wmul_i32 (Int Int) Int)`)
	}
	if r.wmulI64Used {
		lines = append(lines, `(declare-fun shr_wmul_i64 (Int Int) Int)`)
	}
	if r.bandI32Used {
		lines = append(lines, `(declare-fun shr_band_i32 (Int Int) Int)`)
	}
	if r.bandI64Used {
		lines = append(lines, `(declare-fun shr_band_i64 (Int Int) Int)`)
	}
	if r.borI32Used {
		lines = append(lines, `(declare-fun shr_bor_i32 (Int Int) Int)`)
	}
	if r.borI64Used {
		lines = append(lines, `(declare-fun shr_bor_i64 (Int Int) Int)`)
	}
	if r.bxorI32Used {
		lines = append(lines, `(declare-fun shr_bxor_i32 (Int Int) Int)`)
	}
	if r.bxorI64Used {
		lines = append(lines, `(declare-fun shr_bxor_i64 (Int Int) Int)`)
	}
	if r.shlI32Used {
		lines = append(lines, `(declare-fun shr_shl_i32 (Int Int) Int)`)
	}
	if r.shlI64Used {
		lines = append(lines, `(declare-fun shr_shl_i64 (Int Int) Int)`)
	}
	if r.shruI32Used {
		lines = append(lines, `(declare-fun shr_shru_i32 (Int Int) Int)`)
	}
	if r.shruI64Used {
		lines = append(lines, `(declare-fun shr_shru_i64 (Int Int) Int)`)
	}
	if r.shrsI32Used {
		lines = append(lines, `(declare-fun shr_shrs_i32 (Int Int) Int)`)
	}
	if r.shrsI64Used {
		lines = append(lines, `(declare-fun shr_shrs_i64 (Int Int) Int)`)
	}
	if r.rotlI32Used {
		lines = append(lines, `(declare-fun shr_rotl_i32 (Int Int) Int)`)
	}
	if r.rotlI64Used {
		lines = append(lines, `(declare-fun shr_rotl_i64 (Int Int) Int)`)
	}
	if r.rotrI32Used {
		lines = append(lines, `(declare-fun shr_rotr_i32 (Int Int) Int)`)
	}
	if r.rotrI64Used {
		lines = append(lines, `(declare-fun shr_rotr_i64 (Int Int) Int)`)
	}
	if r.mulHiU64Used {
		lines = append(lines, `(declare-fun shr_mul_hi_u64 (Int Int) Int)`)
	}
	if r.i64ToF64Used {
		lines = append(lines, `(declare-fun shr_i64_to_f64 (Int) Float64)`)
	}
	if r.f64BitsUsed {
		lines = append(lines,
			`(define-fun shr_is_f64_nan_bits ((b Int)) Bool (or (and (> b 9218868437227405312) (<= b 9223372036854775807)) (and (> b (- 4503599627370496)) (<= b (- 1)))))`,
			`(declare-fun shr_f64_to_bits (Float64) Int)`,
			`(declare-fun shr_f64_from_bits (Int) Float64)`,
		)
	}
	if r.utf8ValidUsed {
		lines = append(lines,
			`(define-fun shr_utf8_re () RegLan (re.* (re.union (re.range "\u{00}" "\u{7f}") (re.++ (re.range "\u{c2}" "\u{df}") (re.range "\u{80}" "\u{bf}")) (re.++ (str.to_re "\u{e0}") (re.range "\u{a0}" "\u{bf}") (re.range "\u{80}" "\u{bf}")) (re.++ (re.range "\u{e1}" "\u{ec}") (re.range "\u{80}" "\u{bf}") (re.range "\u{80}" "\u{bf}")) (re.++ (str.to_re "\u{ed}") (re.range "\u{80}" "\u{9f}") (re.range "\u{80}" "\u{bf}")) (re.++ (re.range "\u{ee}" "\u{ef}") (re.range "\u{80}" "\u{bf}") (re.range "\u{80}" "\u{bf}")) (re.++ (str.to_re "\u{f0}") (re.range "\u{90}" "\u{bf}") (re.range "\u{80}" "\u{bf}") (re.range "\u{80}" "\u{bf}")) (re.++ (re.range "\u{f1}" "\u{f3}") (re.range "\u{80}" "\u{bf}") (re.range "\u{80}" "\u{bf}") (re.range "\u{80}" "\u{bf}")) (re.++ (str.to_re "\u{f4}") (re.range "\u{80}" "\u{8f}") (re.range "\u{80}" "\u{bf}") (re.range "\u{80}" "\u{bf}")))))`,
			`(declare-fun shr_utf8_valid (String) Bool)`,
		)
	}
	if r.utf8BoundaryUsed {
		lines = append(lines, `(declare-fun shr_is_utf8_boundary (String Int) Bool)`)
	}
	if r.strSplitUsed {
		lines = append(lines, `(declare-fun shr_str_split (String String) (Seq String))`)
	}

	// 1. Opaque / Fn / TypeParam sorts (must precede datatypes that reference them).
	for _, e := range r.entries {
		switch e.Kind {
		case TEFn, TEOpaque, TETypeParam:
			lines = append(lines, fmt.Sprintf("(declare-sort %s 0)", e.Sort))
		}
	}

	// 2. Topologically ordered datatype SCC blocks.
	for _, scc := range sccs {
		lines = append(lines, formatDatatypeSCC(scc))
	}

	// 3. Seq equality UFs for Float64-containing sequences (M2).
	for _, id := range r.seqEqNeeded {
		elem := r.entries[id]
		lines = append(lines, fmt.Sprintf("(declare-fun shr_seq_eq_%d ((Seq %s) (Seq %s)) Bool)", id, elem.Sort, elem.Sort))
	}

	// 4. Composite Float64 equality definitions (M2 + #G2 recursive SCCs).
	eqSCCs, eqSCCIsRec := r.ComputeEqSCCs()
	for i, scc := range eqSCCs {
		if len(scc) == 1 {
			e := scc[0]
			if eqSCCIsRec[i] {
				lines = append(lines, fmt.Sprintf("(define-fun-rec shr_eq_%d ((a %s) (b %s)) Bool %s)", e.ID, e.Sort, e.Sort, r.formatEqBody(e)))
			} else {
				lines = append(lines, fmt.Sprintf("(define-fun shr_eq_%d ((a %s) (b %s)) Bool %s)", e.ID, e.Sort, e.Sort, r.formatEqBody(e)))
			}
			continue
		}
		var decls, bodies strings.Builder
		for j, e := range scc {
			if j > 0 {
				decls.WriteByte(' ')
				bodies.WriteByte(' ')
			}
			fmt.Fprintf(&decls, "(shr_eq_%d ((a %s) (b %s)) Bool)", e.ID, e.Sort, e.Sort)
			bodies.WriteString(r.formatEqBody(e))
		}
		lines = append(lines, fmt.Sprintf("(define-funs-rec (%s) (%s))", decls.String(), bodies.String()))
	}

	// 4b. Injective Real rank embeddings for generic/composite Ord types (#G1 / L1).
	for _, id := range r.ordRankNeeded {
		e := r.entries[id]
		lines = append(lines,
			fmt.Sprintf("(declare-fun shr_ord_rank_%d (%s) Real)", id, e.Sort),
			fmt.Sprintf("(declare-fun shr_ord_inv_%d (Real) %s)", id, e.Sort),
		)
	}

	// 5. String interpolation UFs (P1-9).
	for _, id := range r.fmtNeeded {
		e := r.entries[id]
		lines = append(lines, fmt.Sprintf("(declare-fun shr_fmt_%d (%s) String)", id, e.Sort))
	}

	// 6. Opaque Set.sameElements / Map.sameEntries UFs (P0-4).
	for _, id := range r.setSameNeeded {
		e := r.entries[id]
		lines = append(lines, fmt.Sprintf("(declare-fun shr_set_same_%d (%s %s) Bool)", id, e.Sort, e.Sort))
	}
	for _, id := range r.mapSameNeeded {
		e := r.entries[id]
		lines = append(lines, fmt.Sprintf("(declare-fun shr_map_same_%d (%s %s) Bool)", id, e.Sort, e.Sort))
	}
	for _, d := range r.mapEntriesNeeded {
		me := r.entries[d.mapID]
		ee := r.entries[d.entryID]
		lines = append(lines, fmt.Sprintf("(declare-fun shr_map_entries_%d (%s) (Seq %s))", d.mapID, me.Sort, ee.Sort))
	}
	if r.bytesFromListResID >= 0 && r.bytesFromListResID < len(r.entries) {
		resE := r.entries[r.bytesFromListResID]
		lines = append(lines, fmt.Sprintf("(declare-fun shr_bytes_from_list ((Seq Int)) %s)", resE.Sort))
	}

	// 7. Abstract interface method UFs (generic function bodies only).
	for _, uf := range r.ifaceUFs {
		lines = append(lines, fmt.Sprintf("(declare-fun %s (%s) %s)", uf.Name, strings.Join(uf.ParamSorts, " "), uf.RetSort))
	}

	// 8. Pure closure / function-value apply UFs (`shr_fnapp_<ID>`).
	for _, id := range r.fnAppNeeded {
		e := r.entries[id]
		sorts := make([]string, 0, 1+len(e.FnParams))
		sorts = append(sorts, e.Sort)
		for _, pe := range e.FnParams {
			sorts = append(sorts, pe.Sort)
		}
		retSort := "ShrUnit"
		if e.FnRet != nil {
			retSort = e.FnRet.Sort
		}
		lines = append(lines, fmt.Sprintf("(declare-fun shr_fnapp_%d (%s) %s)", e.ID, strings.Join(sorts, " "), retSort))
	}

	return lines
}

func formatDatatypeSCC(scc []*TypeEntry) string {
	var b strings.Builder
	b.WriteString("(declare-datatypes (")
	for i, e := range scc {
		if i > 0 {
			b.WriteByte(' ')
		}
		fmt.Fprintf(&b, "(%s 0)", e.Sort)
	}
	b.WriteString(") (")
	for i, e := range scc {
		if i > 0 {
			b.WriteByte(' ')
		}
		b.WriteByte('(')
		switch e.Kind {
		case TEOption:
			fmt.Fprintf(&b, "(%s) (%s (%s %s))", e.NoneCtor, e.SomeCtor, e.SomeSel, e.Elem.Sort)
		case TEResult:
			fmt.Fprintf(&b, "(%s (%s %s)) (%s (%s %s))", e.OkCtor, e.OkSel, e.Key.Sort, e.ErrCtor, e.ErrSel, e.Val.Sort)
		case TERange:
			fmt.Fprintf(&b, "(%s (%s %s) (%s %s))", e.Ctor, e.RangeStart, e.Elem.Sort, e.RangeEnd, e.Elem.Sort)
		case TESet:
			fmt.Fprintf(&b, "(%s (%s (Seq %s)))", e.Ctor, e.SetSeqSel, e.Elem.Sort)
		case TEMap:
			fmt.Fprintf(&b, "(%s (%s (Seq %s)) (%s (Seq %s)))", e.Ctor, e.MapKeysSel, e.Key.Sort, e.MapValsSel, e.Val.Sort)
		case TETask:
			fmt.Fprintf(&b, "(%s (%s %s))", e.Ctor, e.TaskValSel, e.Elem.Sort)
		case TEWrapper:
			fmt.Fprintf(&b, "(%s (%s %s))", e.Ctor, e.WrapValSel, e.Elem.Sort)
		case TEStruct, TEActor:
			b.WriteByte('(')
			b.WriteString(e.Ctor)
			for _, f := range e.Fields {
				fmt.Fprintf(&b, " (%s %s)", f.Selector, f.Entry.Sort)
			}
			b.WriteByte(')')
		case TEEnum:
			for vi, vr := range e.Variants {
				if vi > 0 {
					b.WriteByte(' ')
				}
				b.WriteByte('(')
				b.WriteString(vr.Ctor)
				for pi, sel := range vr.Selectors {
					fmt.Fprintf(&b, " (%s %s)", sel, vr.Payloads[pi].Sort)
				}
				b.WriteByte(')')
			}
		}
		if e.NeedsBottom && e.BottomCtor != "" {
			fmt.Fprintf(&b, " (%s)", e.BottomCtor)
		}
		b.WriteByte(')')
	}
	b.WriteString("))")
	return b.String()
}

func (r *TypeRegistry) formatEqBody(e *TypeEntry) string {
	a := SymExpr("a", e.Type)
	b := SymExpr("b", e.Type)
	var body Expr
	switch e.Kind {
	case TEOption:
		bothNone := And(CallExpr("(_ is "+e.NoneCtor+")", sir.TypeBool, a), CallExpr("(_ is "+e.NoneCtor+")", sir.TypeBool, b))
		bothSome := And(
			CallExpr("(_ is "+e.SomeCtor+")", sir.TypeBool, a),
			CallExpr("(_ is "+e.SomeCtor+")", sir.TypeBool, b),
			r.emitEqualityEntry(e.Elem, CallExpr(e.SomeSel, e.Elem.Type, a), CallExpr(e.SomeSel, e.Elem.Type, b)),
		)
		body = Or(bothNone, bothSome)
	case TEResult:
		bothOk := And(
			CallExpr("(_ is "+e.OkCtor+")", sir.TypeBool, a),
			CallExpr("(_ is "+e.OkCtor+")", sir.TypeBool, b),
			r.emitEqualityEntry(e.Key, CallExpr(e.OkSel, e.Key.Type, a), CallExpr(e.OkSel, e.Key.Type, b)),
		)
		bothErr := And(
			CallExpr("(_ is "+e.ErrCtor+")", sir.TypeBool, a),
			CallExpr("(_ is "+e.ErrCtor+")", sir.TypeBool, b),
			r.emitEqualityEntry(e.Val, CallExpr(e.ErrSel, e.Val.Type, a), CallExpr(e.ErrSel, e.Val.Type, b)),
		)
		body = Or(bothOk, bothErr)
	case TERange:
		body = And(
			r.emitEqualityEntry(e.Elem, CallExpr(e.RangeStart, e.Elem.Type, a), CallExpr(e.RangeStart, e.Elem.Type, b)),
			r.emitEqualityEntry(e.Elem, CallExpr(e.RangeEnd, e.Elem.Type, a), CallExpr(e.RangeEnd, e.Elem.Type, b)),
		)
	case TEWrapper:
		body = r.emitEqualityEntry(e.Elem, CallExpr(e.WrapValSel, e.Elem.Type, a), CallExpr(e.WrapValSel, e.Elem.Type, b))
	case TEStruct:
		var conj []Expr
		if e.NeedsBottom {
			conj = append(conj,
				CallExpr("(_ is "+e.Ctor+")", sir.TypeBool, a),
				CallExpr("(_ is "+e.Ctor+")", sir.TypeBool, b),
			)
		}
		for _, f := range e.Fields {
			conj = append(conj, r.emitEqualityEntry(f.Entry, CallExpr(f.Selector, f.Type, a), CallExpr(f.Selector, f.Type, b)))
		}
		body = And(conj...)
	case TEEnum:
		var disj []Expr
		for _, vr := range e.Variants {
			var conj []Expr
			conj = append(conj,
				CallExpr("(_ is "+vr.Ctor+")", sir.TypeBool, a),
				CallExpr("(_ is "+vr.Ctor+")", sir.TypeBool, b),
			)
			for pi, sel := range vr.Selectors {
				conj = append(conj, r.emitEqualityEntry(vr.Payloads[pi], CallExpr(sel, vr.Types[pi], a), CallExpr(sel, vr.Types[pi], b)))
			}
			disj = append(disj, And(conj...))
		}
		body = Or(disj...)
	default:
		body = Eq(a, b)
	}
	return Fold(body).SMT()
}

// EmptySeqExpr returns `(as seq.empty (Seq <ElemSort>))` for a List element TypeEntry.
func EmptySeqExpr(elem *TypeEntry, listType sir.Type) Expr {
	return RawExpr(fmt.Sprintf("(as seq.empty (Seq %s))", elem.Sort), listType)
}
