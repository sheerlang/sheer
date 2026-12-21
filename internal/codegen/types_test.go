package codegen_test

import (
	"go/format"
	"go/token"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	. "github.com/sheerlang/sheer/internal/codegen"
	"github.com/sheerlang/sheer/internal/gate"
	"github.com/sheerlang/sheer/internal/sir"
)

func TestLowerEvTypeAndSubstitutionIdentity(t *testing.T) {
	who := sir.NamedEffectAtom("app.eff", "Who")
	logAtom := sir.NamedEffectAtom("app.eff", "Log")
	rowE := sir.RowVarAtom("E")
	rowA := sir.RowVarAtom("A")
	rowB := sir.RowVarAtom("B")
	rowZ := sir.RowVarAtom("Z")
	rowS := sir.RowVarAtom("S")

	whoGo := MangleEffect("app.eff", "Who")
	logGo := MangleEffect("app.eff", "Log")

	// 0 runtime atoms (including compile-time-only suspends/stateful/uses).
	if got := LowerEvType(nil, TypeEnv{}); got != "struct{}" {
		t.Fatalf("LowerEvType(nil) = %q, want struct{}", got)
	}
	if got := LowerEvType(sir.NewEffectRow(sir.SuspendsAtom(), sir.StatefulAtom(), sir.UsesAtom("x")), TypeEnv{}); got != "struct{}" {
		t.Fatalf("LowerEvType(compile-time only) = %q, want struct{}", got)
	}

	// 1 runtime atom: bare named interface, bare row var, boxed any.
	if got := LowerEvType(sir.NewEffectRow(who), TypeEnv{}); got != whoGo {
		t.Fatalf("LowerEvType({Who}) = %q, want %q", got, whoGo)
	}
	if got := LowerEvType(sir.NewEffectRow(rowE), TypeEnv{}); got != MangleRowVar("E") {
		t.Fatalf("LowerEvType({E}) = %q, want %q", got, MangleRowVar("E"))
	}
	if got := LowerEvType(sir.NewEffectRow(rowE), TypeEnv{BoxedRows: map[string]bool{"E": true}}); got != "any" {
		t.Fatalf("LowerEvType({E}, BoxedRows) = %q, want any", got)
	}

	// Substitution identity for 1-atom row var:
	// Ev({E})[E:={Who}] == Ev({Who})
	if got := LowerEvType(sir.NewEffectRow(rowE), TypeEnv{
		RowSubst: map[string]RowSubst{"E": {Row: sir.NewEffectRow(who)}},
	}); got != LowerEvType(sir.NewEffectRow(who), TypeEnv{}) {
		t.Fatalf("Ev({E})[E:={Who}] = %q, want %q", got, whoGo)
	}
	// Ev({E})[E:={}] == struct{}
	if got := LowerEvType(sir.NewEffectRow(rowE), TypeEnv{
		RowSubst: map[string]RowSubst{"E": {Row: sir.EmptyEffectRow()}},
	}); got != "struct{}" {
		t.Fatalf("Ev({E})[E:={}] = %q, want struct{}", got)
	}
	// Ev({E})[E:={Log, Who}] == Ev({Log, Who})
	abRow := sir.NewEffectRow(who, logAtom)
	wantAB := LowerEvType(abRow, TypeEnv{})
	if got := LowerEvType(sir.NewEffectRow(rowE), TypeEnv{
		RowSubst: map[string]RowSubst{"E": {Row: abRow}},
	}); got != wantAB {
		t.Fatalf("Ev({E})[E:={Log, Who}] = %q, want %q", got, wantAB)
	}
	// Ev({E})[E:={Log, Who}, Boxed:true] == any
	if got := LowerEvType(sir.NewEffectRow(rowE), TypeEnv{
		RowSubst: map[string]RowSubst{"E": {Row: abRow, Boxed: true}},
	}); got != "any" {
		t.Fatalf("Ev({E})[E:=boxed] = %q, want any", got)
	}

	// >= 2 runtime atoms: canonical key order + prefix-disjoint field names.
	wantMulti := "struct { " + EvFieldName(logAtom, TypeEnv{}) + " " + logGo + "; " +
		EvFieldName(who, TypeEnv{}) + " " + whoGo + "; " +
		EvFieldName(rowE, TypeEnv{}) + " " + MangleRowVar("E") + " }"
	if got := LowerEvType(sir.NewEffectRow(rowE, who, logAtom), TypeEnv{}); got != wantMulti {
		t.Fatalf("LowerEvType({E, Who, Log}) = %q, want %q", got, wantMulti)
	}

	// Tuple slot with RowSubst.Boxed == true -> R_E any.
	wantBoxedSlot := "struct { " + EvFieldName(who, TypeEnv{}) + " " + whoGo + "; R_E any }"
	if got := LowerEvType(sir.NewEffectRow(who, rowE), TypeEnv{
		RowSubst: map[string]RowSubst{"E": {Row: sir.NewEffectRow(logAtom), Boxed: true}},
	}); got != wantBoxedSlot {
		t.Fatalf("LowerEvType({Who, E}, boxed E) = %q, want %q", got, wantBoxedSlot)
	}

	// Opus B3 alpha-renaming: RowRename["S"] = "R" and reordering {B, Z}[Z->A] == {A, B}.
	if got := LowerEvType(sir.NewEffectRow(who, rowS), TypeEnv{
		RowRename: map[string]string{"S": "R"},
	}); got != "struct { "+EvFieldName(who, TypeEnv{})+" "+whoGo+"; R_R "+MangleRowVar("R")+" }" {
		t.Fatalf("LowerEvType alpha-renamed = %q", got)
	}
	gotReordered := LowerEvType(sir.NewEffectRow(rowB, rowZ), TypeEnv{
		RowRename: map[string]string{"Z": "A"},
	})
	wantReordered := LowerEvType(sir.NewEffectRow(rowA, rowB), TypeEnv{})
	if gotReordered != wantReordered {
		t.Fatalf("RowRename reordering mismatch: got %q, want %q", gotReordered, wantReordered)
	}
}

func TestLowerGoTypeAndSigHelpers(t *testing.T) {
	prog := sir.CheckFiles(
		&sir.Manifest{PackageName: "app", Layers: sir.LayerConfig{Domain: []string{"**/*.sheer"}}},
		[]*sir.FileInput{{RelPath: "core.sheer", Source: "module app.core\n", Layer: sir.LayerDomain}},
		sir.CheckOptions{},
	)
	mod := prog.CanonicalModule("app.core")
	mod.AddType(&sir.TypeDeclInfo{Module: "app.core", Name: "Box", Kind: sir.SymStruct})
	mod.AddType(&sir.TypeDeclInfo{Module: "app.core", Name: "Color", Kind: sir.SymEnum})
	mod.AddType(&sir.TypeDeclInfo{Module: "app.core", Name: "UserId", Kind: sir.SymTypeWrapper})
	mod.AddType(&sir.TypeDeclInfo{Module: "app.core", Name: "Counter", Kind: sir.SymActor})
	mod.AddType(&sir.TypeDeclInfo{Module: "app.core", Name: "Logger", Kind: sir.SymEffect})
	mod.AddType(&sir.TypeDeclInfo{Module: "app.core", Name: "Show", Kind: sir.SymInterface})

	cases := []struct {
		name string
		typ  sir.Type
		env  TypeEnv
		want string
	}{
		{"Unit", sir.TypeUnit, TypeEnv{}, "shrUnit"},
		{"Bool", sir.TypeBool, TypeEnv{}, "bool"},
		{"Int32", sir.TypeInt32, TypeEnv{}, "int32"},
		{"Int64", sir.TypeInt64, TypeEnv{}, "int64"},
		{"Float64", sir.TypeFloat64, TypeEnv{}, "float64"},
		{"String", sir.TypeString, TypeEnv{}, "string"},
		{"Bytes", sir.TypeBytes, TypeEnv{}, "shrBytes"},
		{"TypeParam", &sir.TypeParamType{Name: "T"}, TypeEnv{}, MangleTypeParam("T")},
		{"TypeParamSubst", &sir.TypeParamType{Name: "T"}, TypeEnv{TypeSubst: map[string]sir.Type{"T": sir.TypeInt32}}, "int32"},
		{"List", &sir.NamedType{Name: "List", Args: []sir.Type{sir.TypeInt32}}, TypeEnv{}, "shrList[int32]"},
		{"Map", &sir.NamedType{Name: "Map", Args: []sir.Type{sir.TypeString, sir.TypeInt64}}, TypeEnv{}, "shrMap[string, int64]"},
		{"Set", &sir.NamedType{Name: "Set", Args: []sir.Type{sir.TypeBool}}, TypeEnv{}, "shrSet[bool]"},
		{"Option", &sir.NamedType{Name: "Option", Args: []sir.Type{sir.TypeString}}, TypeEnv{}, "shrOption[string]"},
		{"Result", &sir.NamedType{Name: "Result", Args: []sir.Type{sir.TypeUnit, sir.TypeString}}, TypeEnv{}, "shrResult[shrUnit, string]"},
		{"RangeI32", &sir.NamedType{Name: "Range", Args: []sir.Type{sir.TypeInt32}}, TypeEnv{}, "shrRangeI32"},
		{"RangeI64", &sir.NamedType{Name: "Range", Args: []sir.Type{sir.TypeInt64}}, TypeEnv{}, "shrRangeI64"},
		{"Task", &sir.NamedType{Name: "Task", Args: []sir.Type{sir.TypeInt32}}, TypeEnv{}, "*shrTask[int32]"},
		{"HttpRequest", &sir.NamedType{Module: "std.net.http", Name: "HttpRequest", Kind: sir.SymStruct}, TypeEnv{}, "shrHttpRequest"},
		{"HttpResponse", &sir.NamedType{Module: "std.net.http", Name: "HttpResponse", Kind: sir.SymStruct}, TypeEnv{}, "shrHttpResponse"},
		{"HttpServer", &sir.NamedType{Module: "std.net.http", Name: "HttpServer", Kind: sir.SymStruct}, TypeEnv{}, "*shrHostHttpServer"},
		{"Struct", &sir.NamedType{Module: "app.core", Name: "Box", Kind: sir.SymStruct, Args: []sir.Type{sir.TypeInt32}}, TypeEnv{}, MangleStruct("app.core", "Box") + "[int32]"},
		{"Enum", &sir.NamedType{Module: "app.core", Name: "Color", Kind: sir.SymEnum}, TypeEnv{}, MangleEnum("app.core", "Color")},
		{"TypeWrapper", &sir.NamedType{Module: "app.core", Name: "UserId", Kind: sir.SymTypeWrapper}, TypeEnv{}, MangleTypeWrapper("app.core", "UserId")},
		{"Actor", &sir.NamedType{Module: "app.core", Name: "Counter", Kind: sir.SymActor}, TypeEnv{}, "*" + MangleActor("app.core", "Counter")},
		{"Effect", &sir.NamedType{Module: "app.core", Name: "Logger", Kind: sir.SymEffect}, TypeEnv{}, MangleEffect("app.core", "Logger")},
		{"Interface", &sir.NamedType{Module: "app.core", Name: "Show", Kind: sir.SymInterface}, TypeEnv{}, MangleIface("app.core", "Show")},
		{"DerivedHandle", &sir.DerivedHandleType{Effect: &sir.NamedType{Module: "app.core", Name: "Logger", Kind: sir.SymEffect}}, TypeEnv{}, MangleEffect("app.core", "Logger")},
		{
			"FnTypeMut",
			&sir.FnType{
				Params: []sir.FnParamType{
					{Name: "x", Type: sir.TypeInt32, Mutable: true},
					{Name: "s", Type: sir.TypeString},
				},
				Return:  sir.TypeUnit,
				Effects: sir.NewEffectRow(sir.NamedEffectAtom("app.core", "Logger")),
			},
			TypeEnv{},
			"func(shrCtx, " + MangleEffect("app.core", "Logger") + ", *int32, string) shrUnit",
		},
	}

	for _, tc := range cases {
		if got := LowerGoType(prog, tc.typ, tc.env); got != tc.want {
			t.Errorf("%s: LowerGoType = %q, want %q", tc.name, got, tc.want)
		}
		if gotKey := GoTypeKey(prog, tc.typ, tc.env); gotKey != tc.want {
			t.Errorf("%s: GoTypeKey = %q, want %q", tc.name, gotKey, tc.want)
		}
	}

	// LowerSigParams: verify _c, _ev, _tr_T, _w_T_0 (skipping Eq/Ord), and mut param.
	sig := &sir.FnSig{
		Module: "app.core",
		Name:   "formatAndBump",
		TypeParams: []*sir.TypeParamInfo{
			{
				Name: "T",
				Bounds: []*sir.NamedType{
					{Name: "Eq"},
					{Module: "app.core", Name: "Show", Kind: sir.SymInterface},
					{Name: "Ord"},
				},
			},
			{Name: "E", IsEffectRow: true},
		},
		Params: []*sir.ParamInfo{
			{Name: "x", Type: &sir.TypeParamType{Name: "T"}, Mutable: true},
		},
		Return:  sir.TypeString,
		Effects: sir.NewEffectRow(sir.RowVarAtom("E")),
	}
	tpStr, params, ret := LowerSigParams(prog, sig, TypeEnv{})
	if wantTP := "[shrT_T any, shrR_E any]"; tpStr != wantTP {
		t.Fatalf("LowerSigParams typeParams = %q, want %q", tpStr, wantTP)
	}
	if ret != "string" {
		t.Fatalf("LowerSigParams ret = %q, want string", ret)
	}
	wantParams := []GoParam{
		{Name: "_c", Type: "shrCtx"},
		{Name: "_ev", Type: "shrR_E"},
		{Name: "_tr_T", Type: "*shrTypeRep[shrT_T]"},
		{Name: MangleWitnessParam("T", 0), Type: MangleIface("app.core", "Show")},
		{Name: MangleLocal("x", 0), Type: "*shrT_T"},
	}
	if len(params) != len(wantParams) {
		t.Fatalf("LowerSigParams params len = %d, want %d (%+v)", len(params), len(wantParams), params)
	}
	for i := range wantParams {
		if params[i] != wantParams[i] {
			t.Fatalf("param[%d] = %+v, want %+v", i, params[i], wantParams[i])
		}
	}

	// LowerEffectOpMethodSig (P0-4): op-level <effects E> erased to `_ev_E any`.
	httpOp := &sir.FnSig{
		Module:       "std.net.http",
		ReceiverType: "Http",
		Name:         "listen",
		TypeParams:   []*sir.TypeParamInfo{{Name: "E", IsEffectRow: true}},
		Params: []*sir.ParamInfo{
			{Name: "addr", Type: sir.TypeString},
			{
				Name: "handler",
				Type: &sir.FnType{
					Params:  []sir.FnParamType{{Name: "req", Type: &sir.NamedType{Module: "std.net.http", Name: "HttpRequest", Kind: sir.SymStruct}}},
					Return:  &sir.NamedType{Module: "std.net.http", Name: "HttpResponse", Kind: sir.SymStruct},
					Effects: sir.NewEffectRow(sir.SuspendsAtom(), sir.RowVarAtom("E")),
				},
			},
		},
		Return:  &sir.NamedType{Name: "Result", Args: []sir.Type{sir.TypeUnit, sir.TypeString}},
		Effects: sir.NewEffectRow(sir.SuspendsAtom(), sir.RowVarAtom("E")),
	}
	opSig := FormatEffectOpMethodSig(prog, httpOp, TypeEnv{})
	wantOpSig := "shrO_listen(_c shrCtx, _ev_E any, shrL_addr_20 string, shrL_handler_21 func(shrCtx, any, shrHttpRequest) shrHttpResponse) shrResult[shrUnit, string]"
	if opSig != wantOpSig {
		t.Fatalf("FormatEffectOpMethodSig = %q, want %q", opSig, wantOpSig)
	}

	// Verify new indexed manglers are valid Go identifiers and disjoint.
	newSyms := []string{
		MangleHandlerIdx(0),
		MangleImplFnIdx(0, "show"),
		MangleImplDictIdx(0),
		MangleTypeRepFn("app.core", "Box"),
		MangleTypeRepParam("T"),
		MangleWitnessParam("T", 0),
		MangleOpRowParam("R"),
		MangleAdaptHelper(0),
		MangleEnumPayloadType("app.core", "Tree", "Branch"),
	}
	seen := make(map[string]bool)
	for _, s := range newSyms {
		if seen[s] {
			t.Fatalf("duplicate mangled symbol %q", s)
		}
		seen[s] = true
		if !token.IsIdentifier(s) || token.IsKeyword(s) {
			t.Fatalf("invalid Go identifier %q", s)
		}
	}
}

func TestRepackEvOpusB2AndB3(t *testing.T) {
	who := sir.NamedEffectAtom("app", "Who")
	logAtom := sir.NamedEffectAtom("app", "Log")
	rowE := sir.RowVarAtom("E")
	rowR := sir.RowVarAtom("R")
	rowS := sir.RowVarAtom("S")
	rowA := sir.RowVarAtom("A")
	rowB := sir.RowVarAtom("B")

	t.Run("identity fast path is zero allocation", func(t *testing.T) {
		g := NewAdapterGen(nil)
		stmts, expr, err := g.RepackEv("_ev", sir.NewEffectRow(who), TypeEnv{}, sir.NewEffectRow(who), TypeEnv{})
		if err != nil || len(stmts) != 0 || expr != "_ev" {
			t.Fatalf("got (%v, %q, %v), want (nil, _ev, nil)", stmts, expr, err)
		}
	})

	t.Run("direct-named priority: {Who} from {Who, R}[R:={Who}] reads .N_app_2Who", func(t *testing.T) {
		g := NewAdapterGen(nil)
		dstRow := sir.NewEffectRow(who, rowR)
		dstEnv := TypeEnv{RowSubst: map[string]RowSubst{"R": {Row: sir.NewEffectRow(who)}}}
		stmts, expr, err := g.RepackEv("_ev", dstRow, dstEnv, sir.NewEffectRow(who), TypeEnv{})
		if err != nil {
			t.Fatalf("unexpected err: %v", err)
		}
		if len(stmts) != 0 || expr != "_ev.N_app_2Who" {
			t.Fatalf("direct-named priority violated: stmts=%v expr=%q, want _ev.N_app_2Who", stmts, expr)
		}
	})

	t.Run("opposed row preservation: {E} from {Who, E} reads .R_E", func(t *testing.T) {
		g := NewAdapterGen(nil)
		stmts, expr, err := g.RepackEv("_ev", sir.NewEffectRow(who, rowE), TypeEnv{}, sir.NewEffectRow(rowE), TypeEnv{})
		if err != nil {
			t.Fatalf("unexpected err: %v", err)
		}
		if len(stmts) != 0 || expr != "_ev.R_E" {
			t.Fatalf("opposed row preservation violated: stmts=%v expr=%q, want _ev.R_E", stmts, expr)
		}
	})

	t.Run("Opus B2 unboxed: {E} from {R}[R:={Who, E}] reads .R_E", func(t *testing.T) {
		g := NewAdapterGen(nil)
		dstEnv := TypeEnv{RowSubst: map[string]RowSubst{"R": {Row: sir.NewEffectRow(who, rowE)}}}
		stmts, expr, err := g.RepackEv("_ev", sir.NewEffectRow(rowR), dstEnv, sir.NewEffectRow(rowE), TypeEnv{})
		if err != nil {
			t.Fatalf("unexpected err: %v", err)
		}
		if len(stmts) != 0 || expr != "_ev.R_E" {
			t.Fatalf("Opus B2 unboxed failed: stmts=%v expr=%q, want _ev.R_E", stmts, expr)
		}
	})

	t.Run("Opus B2 boxed: {E} from {R}[R:={Who, E}, Boxed:true] unboxes and reads .R_E", func(t *testing.T) {
		g := NewAdapterGen(nil)
		dstEnv := TypeEnv{RowSubst: map[string]RowSubst{"R": {Row: sir.NewEffectRow(who, rowE), Boxed: true}}}
		stmts, expr, err := g.RepackEv("_ev", sir.NewEffectRow(rowR), dstEnv, sir.NewEffectRow(rowE), TypeEnv{})
		if err != nil {
			t.Fatalf("unexpected err: %v", err)
		}
		if len(stmts) != 1 || !strings.Contains(stmts[0], "._ev") && !strings.Contains(stmts[0], "_ev.(struct { N_app_2Who shrX_app_2Who; R_E shrR_E })") {
			t.Fatalf("expected unbox statement, got stmts=%v expr=%q", stmts, expr)
		}
		if !strings.HasSuffix(expr, ".R_E") {
			t.Fatalf("expected .R_E extraction, got %q", expr)
		}
	})

	t.Run("Opus B2 non-unique: {Who} from {A, B}[A:={Who}, B:={Who}] deterministically picks .R_A", func(t *testing.T) {
		g := NewAdapterGen(nil)
		dstEnv := TypeEnv{
			RowSubst: map[string]RowSubst{
				"A": {Row: sir.NewEffectRow(who)},
				"B": {Row: sir.NewEffectRow(who)},
			},
		}
		stmts, expr, err := g.RepackEv("_ev", sir.NewEffectRow(rowA, rowB), dstEnv, sir.NewEffectRow(who), TypeEnv{})
		if err != nil {
			t.Fatalf("unexpected err: %v", err)
		}
		if len(stmts) != 0 || expr != "_ev.R_A" {
			t.Fatalf("non-unique extraction got stmts=%v expr=%q, want _ev.R_A", stmts, expr)
		}
	})

	t.Run("boxed tuple slot unbox: {E} from {Log, R}[R:={Who, E}, Boxed:true]", func(t *testing.T) {
		g := NewAdapterGen(nil)
		dstRow := sir.NewEffectRow(logAtom, rowR)
		dstEnv := TypeEnv{RowSubst: map[string]RowSubst{"R": {Row: sir.NewEffectRow(who, rowE), Boxed: true}}}
		stmts, expr, err := g.RepackEv("_ev", dstRow, dstEnv, sir.NewEffectRow(rowE), TypeEnv{})
		if err != nil {
			t.Fatalf("unexpected err: %v", err)
		}
		if len(stmts) != 1 || !strings.Contains(stmts[0], "_ev.R_R.(struct { N_app_2Who shrX_app_2Who; R_E shrR_E })") {
			t.Fatalf("unexpected unbox stmt: %v", stmts)
		}
		if !strings.HasSuffix(expr, ".R_E") {
			t.Fatalf("unexpected expr: %q", expr)
		}
	})

	t.Run("boxed tuple slot rebox: {Log, R}[R:={Who, E}, Boxed:true] from {Log, Who, E}", func(t *testing.T) {
		g := NewAdapterGen(nil)
		dstRow := sir.NewEffectRow(logAtom, who, rowE)
		srcRow := sir.NewEffectRow(logAtom, rowR)
		srcEnv := TypeEnv{RowSubst: map[string]RowSubst{"R": {Row: sir.NewEffectRow(who, rowE), Boxed: true}}}
		stmts, expr, err := g.RepackEv("_ev", dstRow, TypeEnv{}, srcRow, srcEnv)
		if err != nil {
			t.Fatalf("unexpected err: %v", err)
		}
		if len(stmts) != 0 {
			t.Fatalf("unexpected stmts: %v", stmts)
		}
		if !strings.Contains(expr, "N_app_2Log: _ev.N_app_2Log") || !strings.Contains(expr, "R_R: any(struct { N_app_2Who shrX_app_2Who; R_E shrR_E }{N_app_2Who: _ev.N_app_2Who, R_E: _ev.R_E})") {
			t.Fatalf("unexpected rebox expr: %q", expr)
		}
	})

	t.Run("any-to-any with different underlying types MUST unbox and rebox", func(t *testing.T) {
		g := NewAdapterGen(nil)
		dstEnv := TypeEnv{RowSubst: map[string]RowSubst{"R": {Row: sir.NewEffectRow(who, rowE), Boxed: true}}}
		srcEnv := TypeEnv{BoxedRows: map[string]bool{"E": true}}
		stmts, expr, err := g.RepackEv("_ev", sir.NewEffectRow(rowR), dstEnv, sir.NewEffectRow(rowE), srcEnv)
		if err != nil {
			t.Fatalf("unexpected err: %v", err)
		}
		if len(stmts) != 1 || !strings.HasPrefix(expr, "any(") || !strings.HasSuffix(expr, ".R_E)") {
			t.Fatalf("expected unbox+rebox for mismatched any, got stmts=%v expr=%q", stmts, expr)
		}
	})

	t.Run("Opus B3 alpha-renaming: RowRename[S]=R matches {Who, R}", func(t *testing.T) {
		g := NewAdapterGen(nil)
		dstRow := sir.NewEffectRow(who, rowS)
		dstEnv := TypeEnv{RowRename: map[string]string{"S": "R"}}
		srcRow := sir.NewEffectRow(rowR)
		stmts, expr, err := g.RepackEv("_ev", dstRow, dstEnv, srcRow, TypeEnv{})
		if err != nil {
			t.Fatalf("unexpected err: %v", err)
		}
		if len(stmts) != 0 || expr != "_ev.R_R" {
			t.Fatalf("alpha-rename extraction got stmts=%v expr=%q, want _ev.R_R", stmts, expr)
		}
	})
}

func TestGeneratedAdaptAndTypeRepGoTypesAndExecution(t *testing.T) {
	// Construct a realistic SIR program with recursive structs, mutually recursive structs,
	// recursive enums, refined type wrappers, and effects.
	prog := sir.CheckFiles(
		&sir.Manifest{PackageName: "app", Layers: sir.LayerConfig{Domain: []string{"**/*.sheer"}}},
		[]*sir.FileInput{{RelPath: "app.sheer", Source: "module app\n", Layer: sir.LayerDomain}},
		sir.CheckOptions{},
	)
	mod := prog.CanonicalModule("app")

	whoEff := &sir.TypeDeclInfo{
		Module: "app",
		Name:   "Who",
		Kind:   sir.SymEffect,
		Ops: []*sir.FnSig{
			{Module: "app", ReceiverType: "Who", Name: "name", Return: sir.TypeString, Effects: sir.EmptyEffectRow()},
		},
	}
	logEff := &sir.TypeDeclInfo{
		Module: "app",
		Name:   "Log",
		Kind:   sir.SymEffect,
		Ops: []*sir.FnSig{
			{
				Module:       "app",
				ReceiverType: "Log",
				Name:         "write",
				Params:       []*sir.ParamInfo{{Name: "msg", Type: sir.TypeString}},
				Return:       sir.TypeUnit,
				Effects:      sir.EmptyEffectRow(),
			},
		},
	}

	tpT := &sir.TypeParamType{Name: "T"}
	nodeSelf := &sir.NamedType{Module: "app", Name: "Node", Kind: sir.SymStruct, Args: []sir.Type{tpT}}
	nodeDecl := &sir.TypeDeclInfo{
		Module:     "app",
		Name:       "Node",
		Kind:       sir.SymStruct,
		TypeParams: []*sir.TypeParamInfo{{Name: "T"}},
		Fields: []*sir.FieldInfo{
			{Name: "v", Type: tpT},
			{Name: "next", Type: &sir.NamedType{Name: "Option", Kind: sir.SymEnum, Args: []sir.Type{nodeSelf}}},
		},
	}

	mutADecl := &sir.TypeDeclInfo{
		Module: "app",
		Name:   "MutA",
		Kind:   sir.SymStruct,
		Fields: []*sir.FieldInfo{
			{Name: "v", Type: sir.TypeInt32},
			{Name: "b", Type: &sir.NamedType{Name: "Option", Kind: sir.SymEnum, Args: []sir.Type{
				&sir.NamedType{Module: "app", Name: "MutB", Kind: sir.SymStruct},
			}}},
		},
	}
	mutBDecl := &sir.TypeDeclInfo{
		Module: "app",
		Name:   "MutB",
		Kind:   sir.SymStruct,
		Fields: []*sir.FieldInfo{
			{Name: "v", Type: sir.TypeInt32},
			{Name: "a", Type: &sir.NamedType{Name: "Option", Kind: sir.SymEnum, Args: []sir.Type{
				&sir.NamedType{Module: "app", Name: "MutA", Kind: sir.SymStruct},
			}}},
		},
	}

	treeSelf := &sir.NamedType{Module: "app", Name: "Tree", Kind: sir.SymEnum, Args: []sir.Type{tpT}}
	treeDecl := &sir.TypeDeclInfo{
		Module:     "app",
		Name:       "Tree",
		Kind:       sir.SymEnum,
		TypeParams: []*sir.TypeParamInfo{{Name: "T"}},
		Variants: []*sir.VariantInfo{
			{Name: "Empty"},
			{Name: "Leaf", Payload: []sir.Type{tpT}},
			{Name: "Branch", Payload: []sir.Type{treeSelf, treeSelf}},
		},
	}

	posDecl := &sir.TypeDeclInfo{
		Module:    "app",
		Name:      "Positive",
		Kind:      sir.SymTypeWrapper,
		InnerType: sir.TypeInt32,
	}
	wrapDecl := &sir.TypeDeclInfo{
		Module:     "app",
		Name:       "Wrapper",
		Kind:       sir.SymTypeWrapper,
		TypeParams: []*sir.TypeParamInfo{{Name: "T"}},
		InnerType:  tpT,
	}

	mod.AddType(whoEff)
	mod.AddType(logEff)
	mod.AddType(nodeDecl)
	mod.AddType(mutADecl)
	mod.AddType(mutBDecl)
	mod.AddType(treeDecl)
	mod.AddType(posDecl)
	mod.AddType(wrapDecl)

	// Types for adaptation scenarios:
	whoAtom := sir.NamedEffectAtom("app", "Who")
	logAtom := sir.NamedEffectAtom("app", "Log")
	rowE := sir.RowVarAtom("E")
	rowR := sir.RowVarAtom("R")

	fnPure := &sir.FnType{
		Params:  []sir.FnParamType{{Name: "x", Type: sir.TypeInt32}},
		Return:  sir.TypeInt32,
		Effects: sir.EmptyEffectRow(),
	}
	fnWho := &sir.FnType{
		Params:  []sir.FnParamType{{Name: "x", Type: sir.TypeInt32}},
		Return:  sir.TypeInt32,
		Effects: sir.NewEffectRow(whoAtom),
	}

	// Higher-order function with `mut` param whose inner fn representation differs (boxed vs unboxed)!
	fnInnerUnboxed := &sir.FnType{
		Params:  []sir.FnParamType{{Name: "x", Type: sir.TypeInt32}},
		Return:  sir.TypeInt32,
		Effects: sir.NewEffectRow(whoAtom),
	}
	fnInnerBoxedRow := &sir.FnType{
		Params:  []sir.FnParamType{{Name: "x", Type: sir.TypeInt32}},
		Return:  sir.TypeInt32,
		Effects: sir.NewEffectRow(rowR),
	}
	boxedREnv := TypeEnv{RowSubst: map[string]RowSubst{"R": {Row: sir.NewEffectRow(whoAtom), Boxed: true}}}

	fnMutSrc := &sir.FnType{
		Params:  []sir.FnParamType{{Name: "cb", Type: fnInnerUnboxed, Mutable: true}},
		Return:  sir.TypeInt32,
		Effects: sir.NewEffectRow(whoAtom),
	}
	fnMutDst := &sir.FnType{
		Params:  []sir.FnParamType{{Name: "cb", Type: fnInnerBoxedRow, Mutable: true}},
		Return:  sir.TypeInt32,
		Effects: sir.NewEffectRow(whoAtom),
	}

	// Direct-named priority function: src needs {Who}, dst has {Who, R}[R:={Who}]
	fnGetWhoSrc := &sir.FnType{
		Return:  sir.TypeString,
		Effects: sir.NewEffectRow(whoAtom),
	}
	fnGetWhoDst := &sir.FnType{
		Return:  sir.TypeString,
		Effects: sir.NewEffectRow(whoAtom, rowR),
	}
	directPriDstEnv := TypeEnv{RowSubst: map[string]RowSubst{"R": {Row: sir.NewEffectRow(whoAtom)}}}

	// Boxed tuple slot extraction: src needs {E}, dst has {Log, R}[R:={Who, E}, Boxed:true]
	fnRowESrc := &sir.FnType{
		Return:  sir.TypeInt32,
		Effects: sir.NewEffectRow(rowE),
	}
	fnBoxedTupleDst := &sir.FnType{
		Return:  sir.TypeInt32,
		Effects: sir.NewEffectRow(logAtom, rowR),
	}
	boxedTupleDstEnv := TypeEnv{RowSubst: map[string]RowSubst{"R": {Row: sir.NewEffectRow(whoAtom, rowE), Boxed: true}}}

	ag := NewAdapterGen(prog)

	// Generate adapters for ALL 9 constructors + RepackEv scenarios!
	listStmts, listExpr, err := ag.AdaptExpr("src", &sir.NamedType{Name: "List", Args: []sir.Type{fnPure}}, TypeEnv{}, &sir.NamedType{Name: "List", Args: []sir.Type{fnWho}}, TypeEnv{})
	if err != nil {
		t.Fatalf("AdaptExpr(List): %v", err)
	}
	optStmts, optExpr, err := ag.AdaptExpr("src", &sir.NamedType{Name: "Option", Args: []sir.Type{fnPure}}, TypeEnv{}, &sir.NamedType{Name: "Option", Args: []sir.Type{fnWho}}, TypeEnv{})
	if err != nil {
		t.Fatalf("AdaptExpr(Option): %v", err)
	}
	resStmts, resExpr, err := ag.AdaptExpr("src", &sir.NamedType{Name: "Result", Args: []sir.Type{fnPure, fnPure}}, TypeEnv{}, &sir.NamedType{Name: "Result", Args: []sir.Type{fnWho, fnWho}}, TypeEnv{})
	if err != nil {
		t.Fatalf("AdaptExpr(Result): %v", err)
	}
	taskStmts, taskExpr, err := ag.AdaptExpr("src", &sir.NamedType{Name: "Task", Args: []sir.Type{fnPure}}, TypeEnv{}, &sir.NamedType{Name: "Task", Args: []sir.Type{fnWho}}, TypeEnv{})
	if err != nil {
		t.Fatalf("AdaptExpr(Task): %v", err)
	}
	mapStmts, mapExpr, err := ag.AdaptExpr("src", &sir.NamedType{Name: "Map", Args: []sir.Type{sir.TypeString, fnPure}}, TypeEnv{}, &sir.NamedType{Name: "Map", Args: []sir.Type{sir.TypeString, fnWho}}, TypeEnv{})
	if err != nil {
		t.Fatalf("AdaptExpr(Map): %v", err)
	}
	nodeStmts, nodeExpr, err := ag.AdaptExpr("src", &sir.NamedType{Module: "app", Name: "Node", Kind: sir.SymStruct, Args: []sir.Type{fnPure}}, TypeEnv{}, &sir.NamedType{Module: "app", Name: "Node", Kind: sir.SymStruct, Args: []sir.Type{fnWho}}, TypeEnv{})
	if err != nil {
		t.Fatalf("AdaptExpr(Node): %v", err)
	}
	treeStmts, treeExpr, err := ag.AdaptExpr("src", &sir.NamedType{Module: "app", Name: "Tree", Kind: sir.SymEnum, Args: []sir.Type{fnPure}}, TypeEnv{}, &sir.NamedType{Module: "app", Name: "Tree", Kind: sir.SymEnum, Args: []sir.Type{fnWho}}, TypeEnv{})
	if err != nil {
		t.Fatalf("AdaptExpr(Tree): %v", err)
	}
	wrapStmts, wrapExpr, err := ag.AdaptExpr("src", &sir.NamedType{Module: "app", Name: "Wrapper", Kind: sir.SymTypeWrapper, Args: []sir.Type{fnPure}}, TypeEnv{}, &sir.NamedType{Module: "app", Name: "Wrapper", Kind: sir.SymTypeWrapper, Args: []sir.Type{fnWho}}, TypeEnv{})
	if err != nil {
		t.Fatalf("AdaptExpr(Wrapper): %v", err)
	}
	mutStmts, mutExpr, err := ag.AdaptExpr("src", fnMutSrc, TypeEnv{}, fnMutDst, boxedREnv)
	if err != nil {
		t.Fatalf("AdaptExpr(FnType mut copy-in/copy-out): %v", err)
	}
	priStmts, priExpr, err := ag.AdaptExpr("src", fnGetWhoSrc, TypeEnv{}, fnGetWhoDst, directPriDstEnv)
	if err != nil {
		t.Fatalf("AdaptExpr(direct-named priority): %v", err)
	}
	boxTupStmts, boxTupExpr, err := ag.AdaptExpr("src", fnRowESrc, TypeEnv{}, fnBoxedTupleDst, boxedTupleDstEnv)
	if err != nil {
		t.Fatalf("AdaptExpr(boxed tuple slot): %v", err)
	}

	// Build a complete generated Go file with nominal type definitions, TypeRep functions,
	// memoized adapter helpers, and typed wrapper functions exercising every generated snippet!
	var gen strings.Builder
	gen.WriteString("package main\n\n")
	// Effect interfaces
	gen.WriteString("type " + MangleEffect("app", "Who") + " interface {\n\t" + FormatEffectOpMethodSig(prog, whoEff.Ops[0], TypeEnv{}) + "\n}\n\n")
	gen.WriteString("type " + MangleEffect("app", "Log") + " interface {\n\t" + FormatEffectOpMethodSig(prog, logEff.Ops[0], TypeEnv{}) + "\n}\n\n")
	// Nominal struct / enum / wrapper definitions matching our canonical Go layouts
	gen.WriteString("type " + MangleStruct("app", "Node") + "[shrT_T any] struct {\n\tshrD_v shrT_T\n\tshrD_next shrOption[" + MangleStruct("app", "Node") + "[shrT_T]]\n}\n\n")
	gen.WriteString("type " + MangleStruct("app", "MutA") + " struct {\n\tshrD_v int32\n\tshrD_b shrOption[" + MangleStruct("app", "MutB") + "]\n}\n\n")
	gen.WriteString("type " + MangleStruct("app", "MutB") + " struct {\n\tshrD_v int32\n\tshrD_a shrOption[" + MangleStruct("app", "MutA") + "]\n}\n\n")
	gen.WriteString("type " + MangleEnumPayloadType("app", "Tree", "Leaf") + "[shrT_T any] struct {\n\tp0 shrT_T\n}\n\n")
	gen.WriteString("type " + MangleEnumPayloadType("app", "Tree", "Branch") + "[shrT_T any] struct {\n\tp0 " + MangleEnum("app", "Tree") + "[shrT_T]\n\tp1 " + MangleEnum("app", "Tree") + "[shrT_T]\n}\n\n")
	gen.WriteString("type " + MangleEnum("app", "Tree") + "[shrT_T any] struct {\n\ttag int32\n\tv1 *" + MangleEnumPayloadType("app", "Tree", "Leaf") + "[shrT_T]\n\tv2 *" + MangleEnumPayloadType("app", "Tree", "Branch") + "[shrT_T]\n}\n\n")
	gen.WriteString("type " + MangleTypeWrapper("app", "Positive") + " struct {\n\tinner int32\n}\n\n")
	gen.WriteString("type " + MangleTypeWrapper("app", "Wrapper") + "[shrT_T any] struct {\n\tinner shrT_T\n}\n\n")

	// Emit nominal TypeRep functions (pointer knot-tying!)
	gen.WriteString(EmitNominalTypeRepDecl(prog, nodeDecl) + "\n")
	gen.WriteString(EmitNominalTypeRepDecl(prog, mutADecl) + "\n")
	gen.WriteString(EmitNominalTypeRepDecl(prog, mutBDecl) + "\n")
	gen.WriteString(EmitNominalTypeRepDecl(prog, treeDecl) + "\n")
	gen.WriteString(EmitNominalTypeRepDecl(prog, posDecl) + "\n")
	gen.WriteString(EmitNominalTypeRepDecl(prog, wrapDecl) + "\n")

	// Emit memoized nominal adapter helpers (for Node and Tree)
	for _, decl := range ag.HelperDecls() {
		gen.WriteString(decl + "\n")
	}

	writeWrap := func(name, srcGo, dstGo string, stmts []string, resExpr string) {
		gen.WriteString("func " + name + "(src " + srcGo + ") " + dstGo + " {\n")
		for _, st := range stmts {
			gen.WriteString("\t" + strings.ReplaceAll(st, "\n", "\n\t") + "\n")
		}
		gen.WriteString("\treturn " + resExpr + "\n}\n\n")
	}

	writeWrap("testAdaptList",
		LowerGoType(prog, &sir.NamedType{Name: "List", Args: []sir.Type{fnPure}}, TypeEnv{}),
		LowerGoType(prog, &sir.NamedType{Name: "List", Args: []sir.Type{fnWho}}, TypeEnv{}),
		listStmts, listExpr)
	writeWrap("testAdaptOption",
		LowerGoType(prog, &sir.NamedType{Name: "Option", Args: []sir.Type{fnPure}}, TypeEnv{}),
		LowerGoType(prog, &sir.NamedType{Name: "Option", Args: []sir.Type{fnWho}}, TypeEnv{}),
		optStmts, optExpr)
	writeWrap("testAdaptResult",
		LowerGoType(prog, &sir.NamedType{Name: "Result", Args: []sir.Type{fnPure, fnPure}}, TypeEnv{}),
		LowerGoType(prog, &sir.NamedType{Name: "Result", Args: []sir.Type{fnWho, fnWho}}, TypeEnv{}),
		resStmts, resExpr)
	writeWrap("testAdaptTask",
		LowerGoType(prog, &sir.NamedType{Name: "Task", Args: []sir.Type{fnPure}}, TypeEnv{}),
		LowerGoType(prog, &sir.NamedType{Name: "Task", Args: []sir.Type{fnWho}}, TypeEnv{}),
		taskStmts, taskExpr)
	writeWrap("testAdaptMap",
		LowerGoType(prog, &sir.NamedType{Name: "Map", Args: []sir.Type{sir.TypeString, fnPure}}, TypeEnv{}),
		LowerGoType(prog, &sir.NamedType{Name: "Map", Args: []sir.Type{sir.TypeString, fnWho}}, TypeEnv{}),
		mapStmts, mapExpr)
	writeWrap("testAdaptNode",
		LowerGoType(prog, &sir.NamedType{Module: "app", Name: "Node", Kind: sir.SymStruct, Args: []sir.Type{fnPure}}, TypeEnv{}),
		LowerGoType(prog, &sir.NamedType{Module: "app", Name: "Node", Kind: sir.SymStruct, Args: []sir.Type{fnWho}}, TypeEnv{}),
		nodeStmts, nodeExpr)
	writeWrap("testAdaptTree",
		LowerGoType(prog, &sir.NamedType{Module: "app", Name: "Tree", Kind: sir.SymEnum, Args: []sir.Type{fnPure}}, TypeEnv{}),
		LowerGoType(prog, &sir.NamedType{Module: "app", Name: "Tree", Kind: sir.SymEnum, Args: []sir.Type{fnWho}}, TypeEnv{}),
		treeStmts, treeExpr)
	writeWrap("testAdaptWrapper",
		LowerGoType(prog, &sir.NamedType{Module: "app", Name: "Wrapper", Kind: sir.SymTypeWrapper, Args: []sir.Type{fnPure}}, TypeEnv{}),
		LowerGoType(prog, &sir.NamedType{Module: "app", Name: "Wrapper", Kind: sir.SymTypeWrapper, Args: []sir.Type{fnWho}}, TypeEnv{}),
		wrapStmts, wrapExpr)
	writeWrap("testAdaptMutFn",
		LowerGoType(prog, fnMutSrc, TypeEnv{}),
		LowerGoType(prog, fnMutDst, boxedREnv),
		mutStmts, mutExpr)
	writeWrap("testAdaptDirectPri",
		LowerGoType(prog, fnGetWhoSrc, TypeEnv{}),
		LowerGoType(prog, fnGetWhoDst, directPriDstEnv),
		priStmts, priExpr)

	// Generic function exercising boxed tuple slot RepackEv with free shrR_E.
	gen.WriteString("func testAdaptBoxedTuple[shrR_E any](src " +
		LowerGoType(prog, fnRowESrc, TypeEnv{}) + ") " +
		LowerGoType(prog, fnBoxedTupleDst, boxedTupleDstEnv) + " {\n")
	for _, st := range boxTupStmts {
		gen.WriteString("\t" + strings.ReplaceAll(st, "\n", "\n\t") + "\n")
	}
	gen.WriteString("\treturn " + boxTupExpr + "\n}\n")

	formatted, err := format.Source([]byte(gen.String()))
	if err != nil {
		t.Fatalf("gofmt failed on generated code: %v\n--- RAW ---\n%s", err, gen.String())
	}

	// 1. Check purity with internal/gate.
	if vs := gate.CheckGoFile("internal/codegen/gen_types_test_out.go", formatted); len(vs) > 0 {
		t.Fatalf("gate purity violations in generated code: %+v", vs)
	}

	// 2. Type-check with go/types (GoVersion: "go1.24") alongside runtime files!
	files := append(RuntimeFiles(false), GeneratedFile{Name: "gen_shr.go", Content: formatted})
	typeCheckGoFiles(t, files)

	// 3. Execute real compiled Go tests in t.TempDir()!
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "go.mod"), GoModContent("sheer_wave1b_test"), 0o644); err != nil {
		t.Fatalf("write go.mod: %v", err)
	}
	for _, gf := range files {
		if err := os.WriteFile(filepath.Join(dir, gf.Name), gf.Content, 0o644); err != nil {
			t.Fatalf("write %s: %v", gf.Name, err)
		}
	}
	if err := os.WriteFile(filepath.Join(dir, "wave1b_exec_test.go"), []byte(emittedWave1BExecTestSrc), 0o644); err != nil {
		t.Fatalf("write wave1b_exec_test.go: %v", err)
	}

	cmd := exec.Command("go", "test", "-v", "-count=1", ".")
	cmd.Dir = dir
	cmd.Env = append(os.Environ(), "CGO_ENABLED=0")
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("generated Wave 1B go test failed: %v\n%s\n--- GENERATED ---\n%s", err, string(out), string(formatted))
	}
}

const emittedWave1BExecTestSrc = `package main

import (
	"context"
	"testing"
)

type stubWho struct{ label string }

func (w stubWho) shrO_name(_ shrCtx) string { return w.label }

type stubLog struct{ entries *[]string }

func (l stubLog) shrO_write(_ shrCtx, msg string) shrUnit {
	*l.entries = append(*l.entries, msg)
	return shrUnit{}
}

func TestEmittedTypeRepsRecursiveAndMutual(t *testing.T) {
	// 1. Recursive struct Node<Int32>
	nodeRep := shrRep_app_2Node[int32](shrRepI32)
	n1 := shrS_app_2Node[int32]{
		shrD_v: 10,
		shrD_next: shrSome(shrS_app_2Node[int32]{
			shrD_v:    20,
			shrD_next: shrNone[shrS_app_2Node[int32]](),
		}),
	}
	n2 := shrS_app_2Node[int32]{
		shrD_v: 10,
		shrD_next: shrSome(shrS_app_2Node[int32]{
			shrD_v:    30,
			shrD_next: shrNone[shrS_app_2Node[int32]](),
		}),
	}
	if !nodeRep.eq(n1, n1) || nodeRep.eq(n1, n2) {
		t.Fatalf("Node TypeRep eq failed")
	}
	if nodeRep.cmp(n1, n2) >= 0 {
		t.Fatalf("Node TypeRep cmp failed")
	}
	if got, want := nodeRep.str(n1), "Node { v: 10, next: Some(Node { v: 20, next: None }) }"; got != want {
		t.Fatalf("Node.str = %q, want %q", got, want)
	}

	// 2. Mutually recursive MutA <-> MutB
	aRep := shrRep_app_2MutA()
	a1 := shrS_app_2MutA{
		shrD_v: 1,
		shrD_b: shrSome(shrS_app_2MutB{
			shrD_v: 2,
			shrD_a: shrSome(shrS_app_2MutA{
				shrD_v: 3,
				shrD_b: shrNone[shrS_app_2MutB](),
			}),
		}),
	}
	if !aRep.eq(a1, a1) {
		t.Fatalf("MutA eq failed")
	}
	if got, want := aRep.str(a1), "MutA { v: 1, b: Some(MutB { v: 2, a: Some(MutA { v: 3, b: None }) }) }"; got != want {
		t.Fatalf("MutA.str = %q, want %q", got, want)
	}

	// 3. Recursive enum Tree<Int32>
	treeRep := shrRep_app_2Tree[int32](shrRepI32)
	empty := shrE_app_2Tree[int32]{tag: 0}
	leaf1 := shrE_app_2Tree[int32]{tag: 1, v1: &shrVP_app_2Tree_2Leaf[int32]{p0: 7}}
	leaf2 := shrE_app_2Tree[int32]{tag: 1, v1: &shrVP_app_2Tree_2Leaf[int32]{p0: 9}}
	branch := shrE_app_2Tree[int32]{tag: 2, v2: &shrVP_app_2Tree_2Branch[int32]{p0: leaf1, p1: empty}}
	if !treeRep.eq(branch, branch) || treeRep.eq(leaf1, leaf2) {
		t.Fatalf("Tree eq failed")
	}
	if treeRep.cmp(empty, leaf1) >= 0 || treeRep.cmp(leaf1, leaf2) >= 0 || treeRep.cmp(leaf2, branch) >= 0 {
		t.Fatalf("Tree cmp ordering failed")
	}
	if got, want := treeRep.str(branch), "Branch(Leaf(7), Empty)"; got != want {
		t.Fatalf("Tree.str = %q, want %q", got, want)
	}

	// 4. Refined type wrapper Positive(Int32)
	posRep := shrRep_app_2Positive()
	p1 := shrW_app_2Positive{inner: 5}
	p2 := shrW_app_2Positive{inner: 8}
	if !posRep.eq(p1, p1) || posRep.eq(p1, p2) || posRep.cmp(p1, p2) >= 0 {
		t.Fatalf("Positive eq/cmp failed")
	}
	if got, want := posRep.str(p1), "Positive(5)"; got != want {
		t.Fatalf("Positive.str = %q, want %q", got, want)
	}
}

func TestEmittedAdaptersAll9ConstructorsAndRepackEv(t *testing.T) {
	c := shrRootCtx(context.Background(), 0)
	sp := shrSpan{File: "test.sheer", Line: 1, Col: 1}
	who := stubWho{label: "primary"}

	// Pure function checking call depth transparency (must NOT increment c.depth!).
	observedDepth := -1
	add10 := func(cc shrCtx, _ struct{}, x int32) int32 {
		observedDepth = cc.depth
		return x + 10
	}
	mul2 := func(_ shrCtx, _ struct{}, x int32) int32 { return x * 2 }

	// 1 & 2. List<Fn> + depth transparency
	lOut := testAdaptList(shrListOf(add10, mul2))
	cDeep := c
	cDeep.depth = 77
	if got := lOut.index(0, sp)(cDeep, who, 5); got != 15 {
		t.Fatalf("List[0] = %d, want 15", got)
	}
	if observedDepth != 77 {
		t.Fatalf("FnType adapter incremented c.depth: got %d, want 77", observedDepth)
	}
	if got := lOut.index(1, sp)(c, who, 5); got != 10 {
		t.Fatalf("List[1] = %d, want 10", got)
	}

	// 3. Option<Fn>
	if testAdaptOption(shrNone[func(shrCtx, struct{}, int32) int32]()).isSome() {
		t.Fatalf("Option None became Some")
	}
	oOut := testAdaptOption(shrSome(add10))
	if got := oOut.unwrap(sp)(c, who, 3); got != 13 {
		t.Fatalf("Option Some = %d, want 13", got)
	}

	// 4. Result<Fn, Fn>
	rOk := testAdaptResult(shrOk[func(shrCtx, struct{}, int32) int32, func(shrCtx, struct{}, int32) int32](add10))
	if !rOk.isOk || rOk.okVal()(c, who, 4) != 14 {
		t.Fatalf("Result Ok failed")
	}
	rErr := testAdaptResult(shrErr[func(shrCtx, struct{}, int32) int32, func(shrCtx, struct{}, int32) int32](mul2))
	if rErr.isOk || rErr.errVal()(c, who, 4) != 8 {
		t.Fatalf("Result Err failed")
	}

	// 5. Task<Fn> (non-blocking)
	gateCh := make(chan struct{})
	val, _, early := shrRunTaskScope[int32, shrUnit](c, func(sc shrCtx, scope *shrTaskScope) (int32, shrUnit, bool) {
		raw := shrSpawn(sc, scope, sp, func(shrCtx) func(shrCtx, struct{}, int32) int32 {
			<-gateCh
			return add10
		})
		adapted := testAdaptTask(raw) // must NOT block!
		close(gateCh)
		fn := shrAwaitTask(sc, adapted, sp)
		return fn(sc, who, 32), shrUnit{}, false
	})
	if early || val != 42 {
		t.Fatalf("Task adapt got (%d, %v), want (42, false)", val, early)
	}

	// 6. Map<String, Fn> (preserves insertion order)
	mIn := shrMapNew[string, func(shrCtx, struct{}, int32) int32]().
		insert("first", add10, shrRepString).
		insert("second", mul2, shrRepString)
	mOut := testAdaptMap(mIn)
	if keys := mOut.keys().str(shrRepString); keys != "[first, second]" {
		t.Fatalf("Map key order changed: %s", keys)
	}
	if mOut.get("first", shrRepString).unwrap(sp)(c, who, 1) != 11 || mOut.get("second", shrRepString).unwrap(sp)(c, who, 3) != 6 {
		t.Fatalf("Map values failed")
	}

	// 7. Recursive struct Node<Fn>
	nIn := shrS_app_2Node[func(shrCtx, struct{}, int32) int32]{
		shrD_v: add10,
		shrD_next: shrSome(shrS_app_2Node[func(shrCtx, struct{}, int32) int32]{
			shrD_v:    mul2,
			shrD_next: shrNone[shrS_app_2Node[func(shrCtx, struct{}, int32) int32]](),
		}),
	}
	nOut := testAdaptNode(nIn)
	if nOut.shrD_v(c, who, 5) != 15 || nOut.shrD_next.unwrap(sp).shrD_v(c, who, 5) != 10 {
		t.Fatalf("Recursive Node adapt failed")
	}

	// 8. Recursive enum Tree<Fn>
	tIn := shrE_app_2Tree[func(shrCtx, struct{}, int32) int32]{
		tag: 2,
		v2: &shrVP_app_2Tree_2Branch[func(shrCtx, struct{}, int32) int32]{
			p0: shrE_app_2Tree[func(shrCtx, struct{}, int32) int32]{
				tag: 1,
				v1:  &shrVP_app_2Tree_2Leaf[func(shrCtx, struct{}, int32) int32]{p0: add10},
			},
			p1: shrE_app_2Tree[func(shrCtx, struct{}, int32) int32]{
				tag: 1,
				v1:  &shrVP_app_2Tree_2Leaf[func(shrCtx, struct{}, int32) int32]{p0: mul2},
			},
		},
	}
	tOut := testAdaptTree(tIn)
	if tOut.v2.p0.v1.p0(c, who, 2) != 12 || tOut.v2.p1.v1.p0(c, who, 7) != 14 {
		t.Fatalf("Recursive Tree adapt failed")
	}

	// 9. Refined type wrapper Wrapper<Fn>
	wOut := testAdaptWrapper(shrW_app_2Wrapper[func(shrCtx, struct{}, int32) int32]{inner: add10})
	if wOut.inner(c, who, 9) != 19 {
		t.Fatalf("Wrapper adapt failed")
	}

	// 10. FnType with mut param copy-in / copy-out!
	mutSrc := func(cc shrCtx, ev shrX_app_2Who, cb *func(shrCtx, shrX_app_2Who, int32) int32) int32 {
		before := (*cb)(cc, ev, 3)
		// Mutate *cb to a new function that uses ev.shrO_name!
		*cb = func(cc2 shrCtx, ev2 shrX_app_2Who, x int32) int32 {
			return x + int32(len(ev2.shrO_name(cc2)))
		}
		return before
	}
	mutAdapted := testAdaptMutFn(mutSrc)
	var callerCb func(shrCtx, any, int32) int32 = func(cc shrCtx, ev any, x int32) int32 {
		w := ev.(shrX_app_2Who)
		return x + int32(len(w.shrO_name(cc)))*10
	}
	gotBefore := mutAdapted(c, who, &callerCb)
	if gotBefore != 73 { // 3 + len("primary")*10 = 73
		t.Fatalf("mut copy-in result = %d, want 73", gotBefore)
	}
	// Verify copy-out updated callerCb!
	gotAfter := callerCb(c, any(shrX_app_2Who(who)), 100)
	if gotAfter != 107 { // 100 + len("primary") = 107
		t.Fatalf("mut copy-out callback result = %d, want 107", gotAfter)
	}

	// 11. RepackEv direct-named priority at runtime!
	getWho := func(cc shrCtx, ev shrX_app_2Who) string {
		return ev.shrO_name(cc)
	}
	priAdapted := testAdaptDirectPri(getWho)
	gotLabel := priAdapted(c, struct {
		N_app_2Who shrX_app_2Who
		R_R        shrX_app_2Who
	}{
		N_app_2Who: stubWho{label: "direct-winner"},
		R_R:        stubWho{label: "row-loser"},
	})
	if gotLabel != "direct-winner" {
		t.Fatalf("direct-named priority runtime got %q, want direct-winner", gotLabel)
	}

	// 12. RepackEv boxed tuple slot extraction at runtime!
	fnReadE := func(_ shrCtx, ev int32) int32 { return ev * 3 }
	boxTupAdapted := testAdaptBoxedTuple[int32](fnReadE)
	var logs []string
	gotBoxTup := boxTupAdapted(c, struct {
		N_app_2Log shrX_app_2Log
		R_R        any
	}{
		N_app_2Log: stubLog{entries: &logs},
		R_R: any(struct {
			N_app_2Who shrX_app_2Who
			R_E        int32
		}{
			N_app_2Who: who,
			R_E:        14,
		}),
	})
	if gotBoxTup != 42 {
		t.Fatalf("boxed tuple slot extraction got %d, want 42", gotBoxTup)
	}
}
`
