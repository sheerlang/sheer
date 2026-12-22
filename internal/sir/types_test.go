package sir

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/sheerlang/sheer/internal/cst"
)

func TestEffectRowAlgebra(t *testing.T) {
	empty := EmptyEffectRow()
	if !empty.IsEmpty() || empty.String() != "{}" {
		t.Fatalf("empty row mismatch: empty=%v str=%q", empty.IsEmpty(), empty.String())
	}

	clock := NamedEffectAtom("std.time.clock", "Clock")
	db := NamedEffectAtom("app.db", "Db")
	usesSrc := UsesAtom("src")
	rowE := RowVarAtom("E")

	// Construction deduplicates and sorts canonically regardless of input order.
	r1 := NewEffectRow(SuspendsAtom(), rowE, clock, db, StatefulAtom(), usesSrc, db, SuspendsAtom())
	r2 := NewEffectRow(db, usesSrc, clock, StatefulAtom(), SuspendsAtom(), rowE)
	if !r1.Equal(r2) {
		t.Fatalf("expected canonical equality: %s vs %s", r1, r2)
	}
	if len(r1.Atoms) != 6 {
		t.Fatalf("expected 6 deduplicated atoms, got %d: %v", len(r1.Atoms), r1.Atoms)
	}

	if !r1.ContainsSuspends() || !r1.ContainsStateful() || !r1.ContainsNamed("std.time.clock", "Clock") || !r1.Contains(usesSrc) || !r1.Contains(rowE) {
		t.Errorf("Contains checks failed on %s", r1)
	}
	if r1.ContainsNamed("std.os.net", "Net") {
		t.Errorf("unexpected Net in %s", r1)
	}

	// Union & Subtract & Subset
	a := NewEffectRow(clock, SuspendsAtom())
	b := NewEffectRow(db, StatefulAtom())
	u := a.Union(b)
	if !a.IsSubsetOf(u) || !b.IsSubsetOf(u) || u.IsSubsetOf(a) {
		t.Errorf("subset checks failed for union %s", u)
	}

	withoutDB := u.SubtractNamed("app.db", "Db")
	if withoutDB.ContainsNamed("app.db", "Db") {
		t.Errorf("SubtractNamed did not remove Db: %s", withoutDB)
	}
	if !withoutDB.Equal(NewEffectRow(clock, StatefulAtom(), SuspendsAtom())) {
		t.Errorf("unexpected SubtractNamed result: %s", withoutDB)
	}

	diff := u.Subtract(a)
	if !diff.Equal(b) {
		t.Errorf("Subtract result = %s, want %s", diff, b)
	}

	// Clone independence
	cl := a.Clone()
	if !cl.Equal(a) {
		t.Errorf("Clone mismatch: %s vs %s", cl, a)
	}
	cl.Atoms[0] = db
	if a.ContainsNamed("app.db", "Db") {
		t.Errorf("mutating clone mutated original row")
	}
}

func TestTypePredicatesFloat64EqOrdAndCycles(t *testing.T) {
	decls := map[string]*TypeDeclInfo{
		"m.Point": {
			Module: "m",
			Name:   "Point",
			Kind:   SymStruct,
			Fields: []*FieldInfo{
				{Name: "x", Type: TypeInt32, Pub: true},
				{Name: "y", Type: TypeInt32, Pub: true},
			},
		},
		"m.Coord": {
			Module: "m",
			Name:   "Coord",
			Kind:   SymStruct,
			Fields: []*FieldInfo{
				{Name: "lat", Type: TypeFloat64, Pub: true},
				{Name: "lng", Type: TypeFloat64, Pub: true},
			},
		},
		"m.Location": {
			Module: "m",
			Name:   "Location",
			Kind:   SymStruct,
			Fields: []*FieldInfo{
				{Name: "name", Type: TypeString, Pub: true},
				{Name: "coord", Type: &NamedType{Module: "m", Name: "Coord", Kind: SymStruct}, Pub: true},
			},
		},
		"m.CleanNode": {
			Module: "m",
			Name:   "CleanNode",
			Kind:   SymStruct,
			Fields: []*FieldInfo{
				{Name: "val", Type: TypeInt32, Pub: true},
				{Name: "next", Type: namedOption(&NamedType{Module: "m", Name: "CleanNode", Kind: SymStruct}), Pub: true},
			},
		},
		"m.FloatNode": {
			Module: "m",
			Name:   "FloatNode",
			Kind:   SymStruct,
			Fields: []*FieldInfo{
				{Name: "next", Type: namedOption(&NamedType{Module: "m", Name: "FloatNode", Kind: SymStruct}), Pub: true},
				{Name: "weight", Type: TypeFloat64, Pub: true},
			},
		},
		"m.Box": {
			Module:     "m",
			Name:       "Box",
			Kind:       SymStruct,
			TypeParams: []*TypeParamInfo{{Name: "T"}},
			Fields: []*FieldInfo{
				{Name: "inner", Type: &TypeParamType{Name: "T"}, Pub: true},
			},
		},
	}
	lookup := func(mod, name string) *TypeDeclInfo {
		if mod == "" {
			d, _ := LookupBuiltinType(name)
			return d
		}
		return decls[mod+"."+name]
	}

	cases := []struct {
		name      string
		typ       Type
		wantFloat bool
		wantEq    bool
		wantOrd   bool
	}{
		{"Unit", TypeUnit, false, true, true},
		{"Bool", TypeBool, false, true, true},
		{"Int32", TypeInt32, false, true, true},
		{"Int64", TypeInt64, false, true, true},
		{"String", TypeString, false, true, true},
		{"Bytes", TypeBytes, false, true, true},
		{"Float64", TypeFloat64, true, false, false},
		{"List<Int32>", namedList(TypeInt32), false, true, true},
		{"List<Float64>", namedList(TypeFloat64), true, false, false},
		{"Map<String, Int32>", namedMap(TypeString, TypeInt32), false, true, false},
		{"Map<String, Float64>", namedMap(TypeString, TypeFloat64), true, false, false},
		{"Set<String>", namedSet(TypeString), false, true, false},
		{"Set<Float64>", namedSet(TypeFloat64), true, false, false},
		{"Task<Int32>", &NamedType{Name: "Task", Kind: SymBuiltin, Args: []Type{TypeInt32}}, false, false, false},
		{"FnType", &FnType{Params: []FnParamType{{Type: TypeInt32}}, Return: TypeInt32, Effects: EmptyEffectRow()}, false, false, false},
		{"Effect", &NamedType{Module: "std.time.clock", Name: "Clock", Kind: SymEffect}, false, false, false},
		{"DerivedHandle", &DerivedHandleType{Effect: &NamedType{Module: "m", Name: "Db", Kind: SymEffect}, LocalName: "tx"}, false, false, false},
		{"Point", &NamedType{Module: "m", Name: "Point", Kind: SymStruct}, false, true, true},
		{"Coord", &NamedType{Module: "m", Name: "Coord", Kind: SymStruct}, true, false, false},
		{"Location (nested Float64)", &NamedType{Module: "m", Name: "Location", Kind: SymStruct}, true, false, false},
		{"CleanNode (cyclic without Float64)", &NamedType{Module: "m", Name: "CleanNode", Kind: SymStruct}, false, true, true},
		{"FloatNode (cyclic with Float64)", &NamedType{Module: "m", Name: "FloatNode", Kind: SymStruct}, true, false, false},
		{"Box<Int32>", &NamedType{Module: "m", Name: "Box", Kind: SymStruct, Args: []Type{TypeInt32}}, false, true, true},
		{"Box<Float64>", &NamedType{Module: "m", Name: "Box", Kind: SymStruct, Args: []Type{TypeFloat64}}, true, false, false},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if got := ContainsFloat64(tc.typ, lookup); got != tc.wantFloat {
				t.Errorf("ContainsFloat64 = %v, want %v", got, tc.wantFloat)
			}
			if got := SatisfiesEq(tc.typ, lookup); got != tc.wantEq {
				t.Errorf("SatisfiesEq = %v, want %v", got, tc.wantEq)
			}
			if got := SatisfiesOrd(tc.typ, lookup); got != tc.wantOrd {
				t.Errorf("SatisfiesOrd = %v, want %v", got, tc.wantOrd)
			}
		})
	}
}

func TestContainsTaskAndUnwrapHelpers(t *testing.T) {
	taskInt := &NamedType{Name: "Task", Kind: SymBuiltin, Args: []Type{TypeInt32}}
	listOfTask := namedList(taskInt)
	fnReturningTask := &FnType{Return: taskInt, Effects: EmptyEffectRow()}

	if !ContainsTask(taskInt) || !ContainsTask(listOfTask) || !ContainsTask(fnReturningTask) {
		t.Errorf("expected ContainsTask to be true")
	}
	if ContainsTask(namedList(TypeInt32)) || ContainsTask(TypeString) {
		t.Errorf("expected ContainsTask to be false")
	}

	if elem, ok := IsTaskType(taskInt); !ok || !elem.Equal(TypeInt32) {
		t.Errorf("IsTaskType failed: (%v, %v)", elem, ok)
	}
	if okT, errT, ok := IsResultType(namedResult(TypeInt64, TypeString)); !ok || !okT.Equal(TypeInt64) || !errT.Equal(TypeString) {
		t.Errorf("IsResultType failed")
	}
	if inner, ok := IsOptionType(namedOption(TypeString)); !ok || !inner.Equal(TypeString) {
		t.Errorf("IsOptionType failed")
	}
	if inner, ok := IsRangeType(namedRange(TypeInt32)); !ok || !inner.Equal(TypeInt32) {
		t.Errorf("IsRangeType failed")
	}
	if inner, ok := IsListType(namedList(TypeBool)); !ok || !inner.Equal(TypeBool) {
		t.Errorf("IsListType failed")
	}
	if k, v, ok := IsMapType(namedMap(TypeString, TypeInt32)); !ok || !k.Equal(TypeString) || !v.Equal(TypeInt32) {
		t.Errorf("IsMapType failed")
	}
	if inner, ok := IsSetType(namedSet(TypeString)); !ok || !inner.Equal(TypeString) {
		t.Errorf("IsSetType failed")
	}

	// InferVar pruning
	iv1 := &InferVar{ID: 1}
	iv2 := &InferVar{ID: 2, Resolved: iv1}
	if !Prune(iv2).Equal(iv1) {
		t.Errorf("expected Prune(iv2) == iv1")
	}
	iv1.Resolved = TypeInt64
	if !Prune(iv2).Equal(TypeInt64) || !iv2.Equal(TypeInt64) {
		t.Errorf("expected resolved InferVar to equal Int64")
	}
}

func TestBuiltinStdLayersRootEffectsAndPrelude(t *testing.T) {
	stdCases := []struct {
		mod   string
		known bool
	}{
		{"std.text", true},
		{"std.text.unicode", true},
		{"std.collections", true},
		{"std.collections.sort", true},
		{"std.encoding", true},
		{"std.encoding.json", true},
		{"std.math", true},
		{"std.time.clock", true},
		{"std.random", true},
		{"std.os.env", true},
		{"std.os.io", true},
		{"std.os.fs", true},
		{"std.os.net", true},
		{"std.net.http", true},
		{"std.unknown", false},
		{"app.domain", false},
	}
	for _, tc := range stdCases {
		if got := IsKnownStdModule(tc.mod); got != tc.known {
			t.Errorf("IsKnownStdModule(%q) = %v, want %v", tc.mod, got, tc.known)
		}
	}

	if !IsKnownStdNamespacePattern("*") || !IsKnownStdNamespacePattern("std.*") ||
		!IsKnownStdNamespacePattern("std.text.*") || !IsKnownStdNamespacePattern("std.time.clock") ||
		!IsKnownStdNamespacePattern("std.os.*") || IsKnownStdNamespacePattern("std.bogus.*") ||
		IsKnownStdNamespacePattern("std.os") {
		t.Errorf("IsKnownStdNamespacePattern check failed")
	}

	if !IsKnownStdEffectPattern("std.*") || !IsKnownStdEffectPattern("std.time.clock.*") ||
		!IsKnownStdEffectPattern("std.time.clock.Clock") || !IsKnownStdEffectPattern("std.os.*") ||
		!IsKnownStdEffectPattern("std.net.http.Http") || IsKnownStdEffectPattern("std.text.*") ||
		IsKnownStdEffectPattern("std.os.env") {
		t.Errorf("IsKnownStdEffectPattern check failed")
	}

	// Main root effects: exact 6 allowed; Http and custom effects MUST be false.
	rootTrue := [][2]string{
		{"std.os.env", "Env"},
		{"std.os.io", "Stdio"},
		{"std.os.fs", "Fs"},
		{"std.os.net", "Net"},
		{"std.time.clock", "Clock"},
		{"std.random", "Random"},
	}
	for _, pair := range rootTrue {
		if !IsMainRootEffect(pair[0], pair[1]) {
			t.Errorf("expected IsMainRootEffect(%q, %q) == true", pair[0], pair[1])
		}
	}
	rootFalse := [][2]string{
		{"std.net.http", "Http"},
		{"std.os.net", "Http"},
		{"app.db", "Db"},
		{"", "Clock"},
	}
	for _, pair := range rootFalse {
		if IsMainRootEffect(pair[0], pair[1]) {
			t.Errorf("expected IsMainRootEffect(%q, %q) == false", pair[0], pair[1])
		}
	}

	prog := ResolveProgramWithOptions(nil, nil, CheckOptions{})
	byPath := make(map[string]*Module, len(prog.StdModules))
	for _, m := range prog.StdModules {
		byPath[m.Path] = m
	}
	httpMod, ok := byPath["std.net.http"]
	if !ok {
		t.Fatalf("missing std.net.http embedded std module")
	}
	for _, name := range []string{"Http", "HttpRequest", "HttpResponse", "HttpServer"} {
		if _, exists := httpMod.Types[name]; !exists {
			t.Errorf("std.net.http missing type %q", name)
		}
	}
	impls := prog.Impls
	if len(impls) != 1 || impls[0].Target.Name != "Http" || impls[0].ForType.Name != "HttpServer" {
		t.Fatalf("unexpected embedded std impls: %+v", impls)
	}
	if !impls[0].BackgroundEffects.ContainsNamed("std.os.net", "Net") {
		t.Errorf("expected impl Http for HttpServer to require std.os.net.Net background effect")
	}

	// Prelude lookups
	for _, name := range []string{"Unit", "Bool", "Int32", "Int64", "Float64", "String", "Bytes", "Range", "List", "Map", "Set", "Option", "Result", "Task", "Eq", "Ord"} {
		if _, ok := LookupBuiltinType(name); !ok {
			t.Errorf("LookupBuiltinType(%q) not found", name)
		}
	}
	if sig, ok := LookupPreludeMethod("List", "push"); !ok || !sig.SelfMutable || len(sig.Params) != 2 || sig.Params[1].Name != "item" {
		t.Errorf("unexpected List.push signature: %+v, ok=%v", sig, ok)
	}
	if sig, ok := LookupPreludeMethod("Map", "insert"); !ok || !sig.SelfMutable || len(sig.Params) != 3 || sig.Params[1].Name != "key" || sig.Params[2].Name != "value" {
		t.Errorf("unexpected Map.insert signature: %+v, ok=%v", sig, ok)
	}
	if sig, ok := LookupPreludeMethod("Set", "insert"); !ok || !sig.SelfMutable || len(sig.Params) != 2 || sig.Params[1].Name != "value" {
		t.Errorf("unexpected Set.insert signature: %+v, ok=%v", sig, ok)
	}
	if sig, ok := LookupPreludeMethod("String", "startsWith"); !ok || sig.SelfMutable || len(sig.Params) != 2 || sig.Params[1].Name != "prefix" {
		t.Errorf("unexpected String.startsWith signature: %+v, ok=%v", sig, ok)
	}
	if sig, ok := LookupPreludeAssocFn("List", "withCapacity"); !ok || len(sig.Params) != 1 || sig.Params[0].Name != "capacity" {
		t.Errorf("unexpected List.withCapacity signature: %+v, ok=%v", sig, ok)
	}
	if _, _, ok := LookupPreludeVariant("Ok"); !ok {
		t.Errorf("expected Prelude variant Ok")
	}
}

func TestExternalPostgresStubParsesLintsAndIsCanonicallyFormatted(t *testing.T) {
	stubPath := filepath.Join("..", "..", "packages", "ext", "postgres.sheer")
	data, err := os.ReadFile(stubPath)
	if err != nil {
		t.Fatalf("failed to read %s: %v", stubPath, err)
	}
	src := string(data)

	file, diags := cst.LintSource("packages/ext/postgres.sheer", src)
	if len(diags) > 0 {
		t.Fatalf("cst.LintSource returned diagnostics for postgres.sheer: %v", diags)
	}
	if file == nil || file.Module == nil {
		t.Fatalf("expected parsed module in postgres.sheer")
	}
	if got := strings.Join(file.Module.Path, "."); got != "ext.postgres" {
		t.Errorf("module path = %q, want %q", got, "ext.postgres")
	}

	formatted := cst.Format(file)
	normalized := strings.ReplaceAll(strings.ReplaceAll(src, "\r\n", "\n"), "\r", "\n")
	if formatted != normalized {
		t.Errorf("packages/ext/postgres.sheer is not canonically formatted.\n--- got ---\n%s\n--- want (cst.Format) ---\n%s", normalized, formatted)
	}
}

func TestUsesAtomWithIDAndDerivedHandleBindingID(t *testing.T) {
	a1 := UsesAtomWithID("tx", 1)
	a2 := UsesAtomWithID("tx", 2)
	aUnbound := UsesAtom("tx")

	if a1.Key() == a2.Key() {
		t.Fatalf("expected distinct keys for distinct BindingIDs: %q vs %q", a1.Key(), a2.Key())
	}
	if a1.Key() == aUnbound.Key() {
		t.Fatalf("expected bound atom key %q to differ from unbound key %q", a1.Key(), aUnbound.Key())
	}
	if a1.String() != "uses(tx)" || a2.String() != "uses(tx)" {
		t.Errorf("expected human-readable String() == 'uses(tx)', got %q and %q", a1.String(), a2.String())
	}
	if a1.Equal(a2) {
		t.Errorf("expected a1.Equal(a2) == false")
	}

	rowBoth := NewEffectRow(a1, a2)
	if len(rowBoth.Atoms) != 2 {
		t.Fatalf("expected 2 distinct atoms in EffectRow, got %d: %v", len(rowBoth.Atoms), rowBoth.Atoms)
	}
	row1 := NewEffectRow(a1)
	row2 := NewEffectRow(a2)
	if row1.Equal(row2) || row1.Contains(a2) {
		t.Errorf("EffectRow must distinguish uses atoms with different BindingIDs")
	}

	dbEff := &NamedType{Module: "app.db", Name: "Db", Kind: SymEffect}
	h1 := &DerivedHandleType{Effect: dbEff, LocalName: "tx", BindingID: 1, Provenance: EmptyEffectRow()}
	h2 := &DerivedHandleType{Effect: dbEff, LocalName: "tx", BindingID: 2, Provenance: EmptyEffectRow()}
	h1Copy := &DerivedHandleType{Effect: dbEff, LocalName: "tx", BindingID: 1, Provenance: EmptyEffectRow()}
	if h1.Equal(h2) {
		t.Errorf("expected DerivedHandleType with different BindingIDs not to be equal")
	}
	if !h1.Equal(h1Copy) {
		t.Errorf("expected identical DerivedHandleType values to be equal")
	}
}

func TestContainsAnyEffectHandle(t *testing.T) {
	dbEff := &NamedType{Module: "app.db", Name: "Db", Kind: SymEffect}
	derived := &DerivedHandleType{Effect: dbEff, LocalName: "tx", BindingID: 7, Provenance: EmptyEffectRow()}
	ivToEff := &InferVar{ID: 1, Resolved: dbEff}
	ivToDerived := &InferVar{ID: 2, Resolved: derived}

	cyclic := &NamedType{Module: "m", Name: "Loop", Kind: SymStruct}
	cyclic.Args = []Type{cyclic}

	trueCases := []struct {
		name string
		typ  Type
	}{
		{"direct effect", dbEff},
		{"direct derived handle", derived},
		{"List<Db>", namedList(dbEff)},
		{"Option<DerivedHandle>", namedOption(derived)},
		{"fn(Db) -> Unit", &FnType{Params: []FnParamType{{Type: dbEff}}, Return: TypeUnit, Effects: EmptyEffectRow()}},
		{"fn() -> DerivedHandle", &FnType{Return: derived, Effects: EmptyEffectRow()}},
		{"InferVar -> Db", ivToEff},
		{"InferVar -> DerivedHandle", ivToDerived},
	}
	for _, tc := range trueCases {
		if !ContainsAnyEffectHandle(tc.typ) {
			t.Errorf("ContainsAnyEffectHandle(%s) = false, want true", tc.name)
		}
	}

	falseCases := []struct {
		name string
		typ  Type
	}{
		{"nil", nil},
		{"Int32", TypeInt32},
		{"List<String>", namedList(TypeString)},
		{"struct", &NamedType{Module: "m", Name: "User", Kind: SymStruct}},
		{"fn(Int32) -> Bool", &FnType{Params: []FnParamType{{Type: TypeInt32}}, Return: TypeBool, Effects: EmptyEffectRow()}},
		{"cyclic NamedType", cyclic},
	}
	for _, tc := range falseCases {
		if ContainsAnyEffectHandle(tc.typ) {
			t.Errorf("ContainsAnyEffectHandle(%s) = true, want false", tc.name)
		}
	}
}

func TestContainsMapOrSetInvalidEqAndSupportsEquality(t *testing.T) {
	decls := map[string]*TypeDeclInfo{
		"m.Box": {
			Module:     "m",
			Name:       "Box",
			Kind:       SymStruct,
			TypeParams: []*TypeParamInfo{{Name: "T"}},
			Fields: []*FieldInfo{
				{Name: "m", Type: namedMap(&TypeParamType{Name: "T"}, TypeInt32), Pub: true},
			},
		},
		"m.Wrap": {
			Module: "m",
			Name:   "Wrap",
			Kind:   SymStruct,
			Fields: []*FieldInfo{
				{Name: "good", Type: &NamedType{Module: "m", Name: "Box", Kind: SymStruct, Args: []Type{TypeInt32}}, Pub: true},
				{Name: "bad", Type: &NamedType{Module: "m", Name: "Box", Kind: SymStruct, Args: []Type{TypeFloat64}}, Pub: true},
			},
		},
		"m.FnHolder": {
			Module: "m",
			Name:   "FnHolder",
			Kind:   SymStruct,
			Fields: []*FieldInfo{
				{Name: "cb", Type: &FnType{Return: TypeInt32, Effects: EmptyEffectRow()}, Pub: true},
			},
		},
		"m.Counter": {
			Module: "m",
			Name:   "Counter",
			Kind:   SymActor,
		},
		"m.ActorHolder": {
			Module: "m",
			Name:   "ActorHolder",
			Kind:   SymStruct,
			Fields: []*FieldInfo{
				{Name: "a", Type: &NamedType{Module: "m", Name: "Counter", Kind: SymActor}, Pub: true},
			},
		},
		"m.FloatStruct": {
			Module: "m",
			Name:   "FloatStruct",
			Kind:   SymStruct,
			Fields: []*FieldInfo{
				{Name: "x", Type: TypeFloat64, Pub: true},
			},
		},
	}
	lookup := func(mod, name string) *TypeDeclInfo {
		if mod == "" {
			d, _ := LookupBuiltinType(name)
			return d
		}
		return decls[mod+"."+name]
	}

	// ContainsMapOrSetInvalidEq
	boxFloat := &NamedType{Module: "m", Name: "Box", Kind: SymStruct, Args: []Type{TypeFloat64}}
	if bad, cont, found := ContainsMapOrSetInvalidEq(boxFloat, lookup); !found || cont != "Map" || !bad.Equal(TypeFloat64) {
		t.Errorf("ContainsMapOrSetInvalidEq(Box<Float64>) = (%v, %q, %v), want (Float64, Map, true)", bad, cont, found)
	}
	boxInt := &NamedType{Module: "m", Name: "Box", Kind: SymStruct, Args: []Type{TypeInt32}}
	if bad, cont, found := ContainsMapOrSetInvalidEq(boxInt, lookup); found {
		t.Errorf("ContainsMapOrSetInvalidEq(Box<Int32>) = (%v, %q, true), want false", bad, cont)
	}
	wrap := &NamedType{Module: "m", Name: "Wrap", Kind: SymStruct}
	if bad, cont, found := ContainsMapOrSetInvalidEq(wrap, lookup); !found || cont != "Map" || !bad.Equal(TypeFloat64) {
		t.Errorf("ContainsMapOrSetInvalidEq(Wrap) = (%v, %q, %v), want (Float64, Map, true)", bad, cont, found)
	}

	// SupportsEquality (Float64 allowed per §3.2; FnType/Actor/Effect/Task rejected)
	eqCases := []struct {
		name string
		typ  Type
		want bool
	}{
		{"Float64", TypeFloat64, true},
		{"FloatStruct", &NamedType{Module: "m", Name: "FloatStruct", Kind: SymStruct}, true},
		{"List<Float64>", namedList(TypeFloat64), true},
		{"FnType", &FnType{Return: TypeInt32, Effects: EmptyEffectRow()}, false},
		{"FnHolder", &NamedType{Module: "m", Name: "FnHolder", Kind: SymStruct}, false},
		{"Actor", &NamedType{Module: "m", Name: "Counter", Kind: SymActor}, false},
		{"ActorHolder", &NamedType{Module: "m", Name: "ActorHolder", Kind: SymStruct}, false},
		{"Effect", &NamedType{Module: "std.time.clock", Name: "Clock", Kind: SymEffect}, false},
		{"Task<Int32>", &NamedType{Name: "Task", Kind: SymBuiltin, Args: []Type{TypeInt32}}, false},
		{"Option<FnHolder>", namedOption(&NamedType{Module: "m", Name: "FnHolder", Kind: SymStruct}), false},
	}
	for _, tc := range eqCases {
		if got := SupportsEquality(tc.typ, lookup); got != tc.want {
			t.Errorf("SupportsEquality(%s) = %v, want %v", tc.name, got, tc.want)
		}
	}
}
