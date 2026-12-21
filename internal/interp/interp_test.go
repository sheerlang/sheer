package interp

import (
	"bytes"
	"context"
	"fmt"
	"math"
	"path/filepath"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/sir"
)

// -----------------------------------------------------------------------------
// Shared Helpers (Package-Local, Zero Dependency on internal/gate)
// -----------------------------------------------------------------------------

var (
	repoProgOnce sync.Once
	repoProgVal  *sir.Program
	repoProgErr  error
)

func loadRepoProgram(t *testing.T) *sir.Program {
	t.Helper()
	repoProgOnce.Do(func() {
		repoProgVal, repoProgErr = sir.CheckDir(filepath.Join("..", ".."), sir.CheckOptions{})
	})
	if repoProgErr != nil {
		t.Fatalf("sir.CheckDir(../..): %v", repoProgErr)
	}
	if repoProgVal == nil {
		t.Fatalf("sir.CheckDir(../..) returned nil program")
	}
	if len(repoProgVal.Diagnostics) > 0 {
		var msgs []string
		for _, d := range repoProgVal.Diagnostics {
			msgs = append(msgs, d.String())
		}
		t.Fatalf("unexpected repo SIR diagnostics:\n%s", strings.Join(msgs, "\n"))
	}
	return repoProgVal
}

func newRepoRuntime(t *testing.T, opts Options) *Runtime {
	t.Helper()
	prog := loadRepoProgram(t)
	rt, err := New(prog, opts)
	if err != nil {
		t.Fatalf("interp.New(repoProg): %v", err)
	}
	return rt
}

func checkInlineRuntime(t *testing.T, filename, src string, layer sir.Layer, isTest bool, opts Options) *Runtime {
	t.Helper()
	prog := sir.CheckSingleSource(filename, src, layer, isTest, sir.CheckOptions{})
	if cst.HasErrors(prog.Diagnostics) {
		var msgs []string
		for _, d := range prog.Diagnostics {
			msgs = append(msgs, d.String())
		}
		t.Fatalf("unexpected SIR diagnostics for %s:\n%s", filename, strings.Join(msgs, "\n"))
	}
	rt, err := New(prog, opts)
	if err != nil {
		t.Fatalf("interp.New(%s): %v", filename, err)
	}
	return rt
}

func assertTrapCode(t *testing.T, trap *TrapError, wantCode string) {
	t.Helper()
	if trap == nil {
		t.Fatalf("expected trap %s, got nil", wantCode)
	}
	if trap.Code != wantCode {
		t.Fatalf("got trap %s (%s), want %s", trap.Code, trap.Error(), wantCode)
	}
}

func evalWrapperFrom(t *testing.T, rt *Runtime, modPath, typeName string, inner Value) Value {
	t.Helper()
	td := rt.prog.LookupType(modPath, typeName)
	if td == nil || td.Kind != sir.SymTypeWrapper {
		t.Fatalf("wrapper type %s.%s not found", modPath, typeName)
	}
	exec := rt.newExecState(rt.host, false)
	frame := &evalFrame{
		exec:  exec,
		ctx:   context.Background(),
		mod:   rt.prog.CanonicalModule(modPath),
		scope: &evalScope{},
	}
	val, trap := frame.evalTypeWrapperFrom(td, nil, inner, cst.Span{})
	if trap != nil {
		t.Fatalf("%s.%s.from(%v) trapped unexpectedly: %v", modPath, typeName, inner, trap)
	}
	return val
}

func newRepoActor(t *testing.T, rt *Runtime, modPath, actorName string, args ...Value) *ActorHandle {
	t.Helper()
	exec := rt.newExecState(rt.host, false)
	frame := &evalFrame{
		exec:  exec,
		ctx:   context.Background(),
		mod:   rt.prog.CanonicalModule(modPath),
		scope: &evalScope{},
	}
	val, trap := frame.evalActorCtor(modPath, actorName, nil, args, cst.Span{})
	if trap != nil {
		t.Fatalf("actor %s.%s(%v) ctor trapped: %v", modPath, actorName, args, trap)
	}
	ah, ok := val.(*ActorHandle)
	if !ok || ah == nil {
		t.Fatalf("actor %s.%s ctor returned %T, want *ActorHandle", modPath, actorName, val)
	}
	return ah
}

func callRepoActorMethod(t *testing.T, rt *Runtime, ah *ActorHandle, methodName string, args []Value, effEnv *EffectEnv) (Value, *TrapError) {
	t.Helper()
	var sig *sir.FnSig
	for _, m := range ah.SirInfo.Methods {
		if m != nil && m.Name == methodName {
			sig = m
			break
		}
	}
	if sig == nil {
		t.Fatalf("actor %s.%s has no method %q", ah.Module, ah.Name, methodName)
	}
	exec := rt.newExecState(rt.host, false)
	frame := &evalFrame{
		exec:   exec,
		ctx:    context.Background(),
		mod:    ah.Mod,
		scope:  &evalScope{},
		effEnv: effEnv,
	}
	if sig.IsExclusive {
		ret, _, trap := frame.evalActorExclusive(ah, ah.Mod, sig, args, nil, cst.Span{})
		return ret, trap
	}
	ret, _, trap := frame.evalActorNonExclusive(ah, ah.Mod, sig, args, effEnv, nil, nil, cst.Span{})
	return ret, trap
}

func wrapStructHandler(t *testing.T, rt *Runtime, modPath, effMod, effName string, concrete Value, bg *EffectEnv) *HandlerVal {
	t.Helper()
	exec := rt.newExecState(rt.host, false)
	frame := &evalFrame{
		exec:   exec,
		ctx:    context.Background(),
		mod:    rt.prog.CanonicalModule(modPath),
		scope:  &evalScope{},
		effEnv: bg,
	}
	hv, trap := frame.wrapHandlerValue(effMod, effName, concrete, nil, bg, cst.Span{})
	if trap != nil {
		t.Fatalf("wrapHandlerValue(%s.%s): %v", effMod, effName, trap)
	}
	return hv
}

func fixedClockHandler(ts int64) *HandlerVal {
	return &HandlerVal{
		EffectMod:  "std.time.clock",
		EffectName: "Clock",
		HostOp: func(_ context.Context, opName string, _ []Value) (Value, *TrapError) {
			if opName != "nowMillis" {
				return nil, NewTrap(TrapRuntime, cst.Span{}, "unexpected Clock op: "+opName)
			}
			return Int64Val(ts), nil
		},
	}
}

// -----------------------------------------------------------------------------
// 1. ALL 15 Representative Samples (`examples/**/*.sheer`) Executed End-to-End
// -----------------------------------------------------------------------------

func TestInterpAll15RepresentativeSamples(t *testing.T) {
	ctx := context.Background()

	t.Run("01_types_and_methods", func(t *testing.T) {
		rt := newRepoRuntime(t, Options{})
		mod := "examples.domain.types_and_methods"

		tierStd := &EnumVal{Module: mod, EnumName: "Tier", Variant: "Standard"}
		gotStd, trap := rt.EvalFunction(ctx, mod, "quoteLine", []Value{tierStd, Int32Val(10)}, nil)
		if trap != nil {
			t.Fatalf("quoteLine(Standard, 10) trap: %v", trap)
		}
		if !EqualValues(gotStd, NewOk(Int32Val(2695))) {
			t.Fatalf("quoteLine(Tier.Standard, 10) = %s, want Ok(2695)", gotStd)
		}

		tierVip := &EnumVal{Module: mod, EnumName: "Tier", Variant: "Vip", Payload: []Value{Int32Val(15)}}
		gotVip, trap := rt.EvalFunction(ctx, mod, "quoteLine", []Value{tierVip, Int32Val(20)}, nil)
		if trap != nil {
			t.Fatalf("quoteLine(Vip(15), 20) trap: %v", trap)
		}
		if !EqualValues(gotVip, NewOk(Int32Val(2385))) {
			t.Fatalf("quoteLine(Tier.Vip(15), 20) = %s, want Ok(2385)", gotVip)
		}

		badDisc := evalWrapperFrom(t, rt, mod, "DiscountPct", Int32Val(60))
		ev, ok := badDisc.(*EnumVal)
		if !ok || ev.Variant != "Err" {
			t.Fatalf("DiscountPct.from(60) = %s, want Err(...)", badDisc)
		}

		okDisc := evalWrapperFrom(t, rt, mod, "DiscountPct", Int32Val(25))
		wantOkDisc := NewOk(&WrappedVal{Module: mod, TypeName: "DiscountPct", Inner: Int32Val(25)})
		if !EqualValues(okDisc, wantOkDisc) {
			t.Fatalf("DiscountPct.from(25) = %s, want %s", okDisc, wantOkDisc)
		}
	})

	t.Run("02_collections_and_mvs", func(t *testing.T) {
		rt := newRepoRuntime(t, Options{})
		got, trap := rt.EvalFunction(ctx, "examples.domain.collections_and_mvs", "inspectCollections", nil, nil)
		if trap != nil {
			t.Fatalf("inspectCollections trap: %v", trap)
		}
		if !EqualValues(got, TrueValue) {
			t.Fatalf("inspectCollections() = %s, want true", got)
		}
	})

	t.Run("03_generics_and_interface", func(t *testing.T) {
		rt := newRepoRuntime(t, Options{})
		got, trap := rt.EvalFunction(ctx, "examples.domain.generics_and_interface", "formatSamplePair", nil, nil)
		if trap != nil {
			t.Fatalf("formatSamplePair trap: %v", trap)
		}
		want := StringVal("checkout[money.v1]=JPY:1200")
		if !EqualValues(got, want) {
			t.Fatalf("formatSamplePair() = %s, want %s", got, want)
		}
	})

	t.Run("04_contracts_and_loops", func(t *testing.T) {
		rt := newRepoRuntime(t, Options{})
		mod := "examples.domain.contracts_and_loops"

		got0, trap := rt.EvalFunction(ctx, mod, "sumUpTo", []Value{Int32Val(0)}, nil)
		if trap != nil {
			t.Fatalf("sumUpTo(0) trap: %v", trap)
		}
		if !EqualValues(got0, Int32Val(0)) {
			t.Fatalf("sumUpTo(0) = %s, want 0", got0)
		}

		got10, trap := rt.EvalFunction(ctx, mod, "sumUpTo", []Value{Int32Val(10)}, nil)
		if trap != nil {
			t.Fatalf("sumUpTo(10) trap: %v", trap)
		}
		if !EqualValues(got10, Int32Val(45)) {
			t.Fatalf("sumUpTo(10) = %s, want 45", got10)
		}

		nums := &ListVal{Elems: []Value{Int32Val(-5), Int32Val(0), Int32Val(3), Int32Val(-1), Int32Val(7)}}
		gotCnt, trap := rt.EvalFunction(ctx, mod, "countNonNegative", []Value{nums}, nil)
		if trap != nil {
			t.Fatalf("countNonNegative trap: %v", trap)
		}
		if !EqualValues(gotCnt, Int32Val(3)) {
			t.Fatalf("countNonNegative([-5,0,3,-1,7]) = %s, want 3", gotCnt)
		}
	})

	t.Run("05_contextual_identifiers", func(t *testing.T) {
		rt := newRepoRuntime(t, Options{})
		mod := "examples.domain.contextual_identifiers"
		order := &StructVal{
			Module: mod,
			Name:   "OrderRecord",
			Fields: []NamedField{
				{Name: "type", Val: StringVal("buy")},
				{Name: "state", Val: StringVal("open")},
				{Name: "scope", Val: StringVal("eu")},
				{Name: "actor", Val: StringVal("bot")},
			},
		}
		got, trap := rt.EvalFunction(ctx, mod, "summarizeOrder", []Value{order}, nil)
		if trap != nil {
			t.Fatalf("summarizeOrder trap: %v", trap)
		}
		want := StringVal("buy:open:bot:eu:tokyo")
		if !EqualValues(got, want) {
			t.Fatalf("summarizeOrder() = %s, want %s", got, want)
		}
	})

	t.Run("06_sensitive_and_doc", func(t *testing.T) {
		rt := newRepoRuntime(t, Options{})
		mod := "examples.domain.sensitive_and_doc"

		secret := &StructVal{
			Module: mod,
			Name:   "CustomerSecret",
			Fields: []NamedField{
				{Name: "customerId", Val: StringVal("C-100")},
				{Name: "displayName", Val: StringVal("Bob")},
				{Name: "passwordHash", Val: StringVal("argon2:topsecret")},
				{Name: "taxId", Val: StringVal("999-88-7777")},
			},
		}
		gotPub, trap := rt.EvalFunction(ctx, mod, "toPublicSummary", []Value{secret}, nil)
		if trap != nil {
			t.Fatalf("toPublicSummary trap: %v", trap)
		}
		wantPub := &StructVal{
			Module: mod,
			Name:   "PublicCustomer",
			Fields: []NamedField{
				{Name: "customerId", Val: StringVal("C-100")},
				{Name: "displayName", Val: StringVal("Bob")},
			},
		}
		if !EqualValues(gotPub, wantPub) {
			t.Fatalf("toPublicSummary() = %s, want %s", gotPub, wantPub)
		}
		if sv := gotPub.(*StructVal); len(sv.Fields) != 2 {
			t.Fatalf("PublicCustomer unexpectedly retained %d fields: %v", len(sv.Fields), sv.Fields)
		}

		shortTok := evalWrapperFrom(t, rt, mod, "ApiToken", StringVal("short"))
		if ev, ok := shortTok.(*EnumVal); !ok || ev.Variant != "Err" {
			t.Fatalf("ApiToken.from(\"short\") = %s, want Err(...)", shortTok)
		}

		validTok := evalWrapperFrom(t, rt, mod, "ApiToken", StringVal("0123456789abcdef"))
		wantTok := NewOk(&WrappedVal{Module: mod, TypeName: "ApiToken", Inner: StringVal("0123456789abcdef")})
		if !EqualValues(validTok, wantTok) {
			t.Fatalf("ApiToken.from(\"0123456789abcdef\") = %s, want %s", validTok, wantTok)
		}
	})

	t.Run("07_effects_and_idempotent", func(t *testing.T) {
		rt := newRepoRuntime(t, Options{})
		mod := "examples.workflow.effects_and_idempotent"
		const fixedTs int64 = 1700000123456

		var gotKey, gotCustomer string
		var gotAmount int32
		var gotAtMs int64

		mockDbOk := &HandlerVal{
			EffectMod:  mod,
			EffectName: "Db",
			HostOp: func(_ context.Context, opName string, args []Value) (Value, *TrapError) {
				if opName != "upsertInvoice" {
					return nil, NewTrap(TrapRuntime, cst.Span{}, "unexpected Db op: "+opName)
				}
				gotKey = string(args[0].(StringVal))
				gotCustomer = string(args[1].(StringVal))
				gotAmount = int32(args[2].(Int32Val))
				gotAtMs = int64(args[3].(Int64Val))
				return NewOk(Int64Val(42)), nil
			},
		}
		effEnv := &EffectEnv{Bindings: []EffectBinding{
			{EffectMod: "std.time.clock", EffectName: "Clock", Handler: fixedClockHandler(fixedTs)},
			{EffectMod: mod, EffectName: "Db", Handler: mockDbOk},
		}}

		got, trap := rt.EvalFunction(ctx, mod, "submitInvoice",
			[]Value{StringVal("idem-001"), StringVal("acme"), Int32Val(2500)}, effEnv)
		if trap != nil {
			t.Fatalf("submitInvoice trap: %v", trap)
		}
		if !EqualValues(got, NewOk(Int64Val(42))) {
			t.Fatalf("submitInvoice() = %s, want Ok(42)", got)
		}
		if gotKey != "idem-001" || gotCustomer != "acme" || gotAmount != 2500 || gotAtMs != fixedTs {
			t.Fatalf("Db.upsertInvoice received (%q, %q, %d, %d), want (\"idem-001\", \"acme\", 2500, %d)",
				gotKey, gotCustomer, gotAmount, gotAtMs, fixedTs)
		}

		// Boundary ensures enforcement: Db returning Ok(0) violates `ensures match result { Ok(id) => id >= 1, ... }`.
		mockDbBroken := &HandlerVal{
			EffectMod:  mod,
			EffectName: "Db",
			HostOp: func(_ context.Context, opName string, _ []Value) (Value, *TrapError) {
				if opName != "upsertInvoice" {
					return nil, NewTrap(TrapRuntime, cst.Span{}, "unexpected Db op: "+opName)
				}
				return NewOk(Int64Val(0)), nil
			},
		}
		brokenEnv := &EffectEnv{Bindings: []EffectBinding{
			{EffectMod: "std.time.clock", EffectName: "Clock", Handler: fixedClockHandler(fixedTs)},
			{EffectMod: mod, EffectName: "Db", Handler: mockDbBroken},
		}}
		_, trap = rt.EvalFunction(ctx, mod, "submitInvoice",
			[]Value{StringVal("idem-002"), StringVal("acme"), Int32Val(100)}, brokenEnv)
		assertTrapCode(t, trap, TrapContract)
	})

	t.Run("08_multi_instance_migration", func(t *testing.T) {
		rt := newRepoRuntime(t, Options{})
		mod := "examples.workflow.multi_instance_migration"

		entry1 := &StructVal{
			Module: mod,
			Name:   "LedgerEntry",
			Fields: []NamedField{
				{Name: "entryId", Val: Int64Val(101)},
				{Name: "amount", Val: Int32Val(500)},
			},
		}
		entry2 := &StructVal{
			Module: mod,
			Name:   "LedgerEntry",
			Fields: []NamedField{
				{Name: "entryId", Val: Int64Val(102)},
				{Name: "amount", Val: Int32Val(750)},
			},
		}

		var srcLoadedAcct string
		var srcSaveCalled bool
		srcDb := &HandlerVal{
			EffectMod:  mod,
			EffectName: "Db",
			HostOp: func(_ context.Context, opName string, args []Value) (Value, *TrapError) {
				switch opName {
				case "loadEntries":
					srcLoadedAcct = string(args[0].(StringVal))
					return NewOk(&ListVal{Elems: []Value{entry1.Clone(), entry2.Clone()}}), nil
				case "saveEntries":
					srcSaveCalled = true
					return NewErr(StringVal("src should never be written")), nil
				default:
					return nil, NewTrap(TrapRuntime, cst.Span{}, "unexpected src op: "+opName)
				}
			},
		}

		var dstLoadCalled bool
		var dstSavedAcct string
		var dstSavedEntries *ListVal
		dstDb := &HandlerVal{
			EffectMod:  mod,
			EffectName: "Db",
			HostOp: func(_ context.Context, opName string, args []Value) (Value, *TrapError) {
				switch opName {
				case "loadEntries":
					dstLoadCalled = true
					return NewErr(StringVal("dst should never be read")), nil
				case "saveEntries":
					dstSavedAcct = string(args[0].(StringVal))
					dstSavedEntries = args[1].Clone().(*ListVal)
					return NewOk(Int32Val(int32(len(dstSavedEntries.Elems)))), nil
				default:
					return nil, NewTrap(TrapRuntime, cst.Span{}, "unexpected dst op: "+opName)
				}
			},
		}

		got, trap := rt.EvalFunction(ctx, mod, "migrate", []Value{srcDb, dstDb, StringVal("acct-1")}, nil)
		if trap != nil {
			t.Fatalf("migrate trap: %v", trap)
		}
		if !EqualValues(got, NewOk(Int32Val(2))) {
			t.Fatalf("migrate() = %s, want Ok(2)", got)
		}
		if srcSaveCalled || dstLoadCalled {
			t.Fatalf("src/dst isolation broken: srcSaveCalled=%v dstLoadCalled=%v", srcSaveCalled, dstLoadCalled)
		}
		if srcLoadedAcct != "acct-1" || dstSavedAcct != "acct-1" {
			t.Fatalf("account mismatch: src=%q dst=%q", srcLoadedAcct, dstSavedAcct)
		}
		wantList := &ListVal{Elems: []Value{entry1, entry2}}
		if !EqualValues(dstSavedEntries, wantList) {
			t.Fatalf("dst saved entries = %s, want %s", dstSavedEntries, wantList)
		}
	})

	t.Run("09_tx_derivation_and_sealed", func(t *testing.T) {
		rt := newRepoRuntime(t, Options{})
		mod := "examples.workflow.tx_derivation_and_sealed"

		verifierStruct := &StructVal{
			Module: mod,
			Name:   "PrefixVerifier",
			Fields: []NamedField{
				{Name: "requiredPrefix", Val: StringVal("tok_")},
			},
		}
		authHandler := wrapStructHandler(t, rt, mod, mod, "Auth", verifierStruct, nil)

		type txLog struct {
			beginCount    int
			transferCalls int
			commitCount   int
			rollbackCount int
			lastActor     string
		}

		makeDb := func(failTransfer bool) (*HandlerVal, *txLog) {
			log := &txLog{}
			txHandler := &HandlerVal{
				EffectMod:  mod,
				EffectName: "Db",
				HostOp: func(_ context.Context, opName string, args []Value) (Value, *TrapError) {
					switch opName {
					case "recordTransfer":
						log.transferCalls++
						log.lastActor = string(args[0].(StringVal))
						if failTransfer {
							return NewErr(StringVal("insufficient balance")), nil
						}
						return NewOk(UnitValue), nil
					case "commit":
						log.commitCount++
						return NewOk(UnitValue), nil
					case "rollback":
						log.rollbackCount++
						return NewOk(UnitValue), nil
					default:
						return nil, NewTrap(TrapRuntime, cst.Span{}, "unexpected tx op: "+opName)
					}
				},
			}
			rootDb := &HandlerVal{
				EffectMod:  mod,
				EffectName: "Db",
				HostOp: func(_ context.Context, opName string, _ []Value) (Value, *TrapError) {
					if opName != "beginTx" {
						return nil, NewTrap(TrapRuntime, cst.Span{}, "unexpected root Db op: "+opName)
					}
					log.beginCount++
					return NewOk(txHandler), nil
				},
			}
			return rootDb, log
		}

		// Case 1: Auth passes + transfer succeeds -> commit called.
		dbOk, logOk := makeDb(false)
		envOk := &EffectEnv{Bindings: []EffectBinding{
			{EffectMod: mod, EffectName: "Auth", Handler: authHandler},
			{EffectMod: mod, EffectName: "Db", Handler: dbOk},
		}}
		got, trap := rt.EvalFunction(ctx, mod, "authorizedTransfer",
			[]Value{StringVal("tok_alice"), StringVal("A"), StringVal("B"), Int32Val(500)}, envOk)
		if trap != nil {
			t.Fatalf("authorizedTransfer ok trap: %v", trap)
		}
		if !EqualValues(got, NewOk(UnitValue)) {
			t.Fatalf("authorizedTransfer ok = %s, want Ok(())", got)
		}
		if logOk.beginCount != 1 || logOk.transferCalls != 1 || logOk.commitCount != 1 || logOk.rollbackCount != 0 || logOk.lastActor != "tok_alice" {
			t.Fatalf("unexpected commit log: %+v", logOk)
		}

		// Case 2: Auth fails -> Err("unauthorized"), no tx opened.
		dbUnauth, logUnauth := makeDb(false)
		envUnauth := &EffectEnv{Bindings: []EffectBinding{
			{EffectMod: mod, EffectName: "Auth", Handler: authHandler},
			{EffectMod: mod, EffectName: "Db", Handler: dbUnauth},
		}}
		got, trap = rt.EvalFunction(ctx, mod, "authorizedTransfer",
			[]Value{StringVal("bad_token"), StringVal("A"), StringVal("B"), Int32Val(500)}, envUnauth)
		if trap != nil {
			t.Fatalf("authorizedTransfer unauth trap: %v", trap)
		}
		if !EqualValues(got, NewErr(StringVal("unauthorized"))) {
			t.Fatalf("authorizedTransfer unauth = %s, want Err(\"unauthorized\")", got)
		}
		if logUnauth.beginCount != 0 || logUnauth.commitCount != 0 || logUnauth.rollbackCount != 0 {
			t.Fatalf("expected zero Db calls on auth failure, got %+v", logUnauth)
		}

		// Case 3: Transfer fails -> rollback invoked and returns Err(...).
		dbFail, logFail := makeDb(true)
		envFail := &EffectEnv{Bindings: []EffectBinding{
			{EffectMod: mod, EffectName: "Auth", Handler: authHandler},
			{EffectMod: mod, EffectName: "Db", Handler: dbFail},
		}}
		got, trap = rt.EvalFunction(ctx, mod, "authorizedTransfer",
			[]Value{StringVal("tok_bob"), StringVal("A"), StringVal("B"), Int32Val(500)}, envFail)
		if trap != nil {
			t.Fatalf("authorizedTransfer rollback trap: %v", trap)
		}
		if !EqualValues(got, NewErr(StringVal("insufficient balance"))) {
			t.Fatalf("authorizedTransfer rollback = %s, want Err(\"insufficient balance\")", got)
		}
		if logFail.beginCount != 1 || logFail.transferCalls != 1 || logFail.commitCount != 0 || logFail.rollbackCount != 1 {
			t.Fatalf("expected rollback on transfer failure, got %+v", logFail)
		}
	})

	t.Run("10_row_polymorphism_retry", func(t *testing.T) {
		rt := newRepoRuntime(t, Options{})
		mod := "examples.workflow.row_polymorphism_retry"
		const fixedTs int64 = 1700000009999

		var attempts int
		mockGateway := &HandlerVal{
			EffectMod:  mod,
			EffectName: "Gateway",
			HostOp: func(_ context.Context, opName string, _ []Value) (Value, *TrapError) {
				if opName != "checkHealth" {
					return nil, NewTrap(TrapRuntime, cst.Span{}, "unexpected Gateway op: "+opName)
				}
				attempts++
				if attempts == 1 {
					return NewErr(StringVal("transient")), nil
				}
				return NewOk(StringVal("ok")), nil
			},
		}
		effEnv := &EffectEnv{Bindings: []EffectBinding{
			{EffectMod: "std.time.clock", EffectName: "Clock", Handler: fixedClockHandler(fixedTs)},
			{EffectMod: mod, EffectName: "Gateway", Handler: mockGateway},
		}}

		got, trap := rt.EvalFunction(ctx, mod, "runRetryExamples", nil, effEnv)
		if trap != nil {
			t.Fatalf("runRetryExamples trap: %v", trap)
		}
		want := NewOk(StringVal(fmt.Sprintf("ok:%d:42", fixedTs)))
		if !EqualValues(got, want) {
			t.Fatalf("runRetryExamples() = %s, want %s", got, want)
		}
		if attempts != 2 {
			t.Fatalf("Gateway.checkHealth attempts = %d, want 2", attempts)
		}
	})

	t.Run("11_actor_stock_ledger", func(t *testing.T) {
		rt := newRepoRuntime(t, Options{})
		mod := "examples.workflow.actor_stock_ledger"

		// Success path: StockLedger(10), reserveAndCharge("alice", 3, 200) -> Ok(9001), available == 7.
		ledger1 := newRepoActor(t, rt, mod, "StockLedger", Int32Val(10))
		var chargedTotal int32
		billingOk := &HandlerVal{
			EffectMod:  mod,
			EffectName: "Billing",
			HostOp: func(_ context.Context, opName string, args []Value) (Value, *TrapError) {
				if opName != "charge" {
					return nil, NewTrap(TrapRuntime, cst.Span{}, "unexpected Billing op: "+opName)
				}
				chargedTotal = int32(args[1].(Int32Val))
				return NewOk(Int64Val(9001)), nil
			},
		}
		envOk := &EffectEnv{Bindings: []EffectBinding{
			{EffectMod: mod, EffectName: "Billing", Handler: billingOk},
		}}

		got, trap := callRepoActorMethod(t, rt, ledger1, "reserveAndCharge",
			[]Value{StringVal("alice"), Int32Val(3), Int32Val(200)}, envOk)
		if trap != nil {
			t.Fatalf("reserveAndCharge ok trap: %v", trap)
		}
		if !EqualValues(got, NewOk(Int64Val(9001))) {
			t.Fatalf("reserveAndCharge ok = %s, want Ok(9001)", got)
		}
		if chargedTotal != 600 {
			t.Fatalf("Billing.charge total = %d, want 600", chargedTotal)
		}
		avail, trap := callRepoActorMethod(t, rt, ledger1, "availableQty", nil, nil)
		if trap != nil {
			t.Fatalf("availableQty trap: %v", trap)
		}
		if !EqualValues(avail, Int32Val(7)) {
			t.Fatalf("availableQty after charge = %s, want 7", avail)
		}

		// Saga compensation path: StockLedger(10), Billing.charge returns Err("declined") -> available restored to 10!
		ledger2 := newRepoActor(t, rt, mod, "StockLedger", Int32Val(10))
		billingDeclined := &HandlerVal{
			EffectMod:  mod,
			EffectName: "Billing",
			HostOp: func(_ context.Context, opName string, _ []Value) (Value, *TrapError) {
				return NewErr(StringVal("declined")), nil
			},
		}
		envDeclined := &EffectEnv{Bindings: []EffectBinding{
			{EffectMod: mod, EffectName: "Billing", Handler: billingDeclined},
		}}
		got, trap = callRepoActorMethod(t, rt, ledger2, "reserveAndCharge",
			[]Value{StringVal("bob"), Int32Val(4), Int32Val(250)}, envDeclined)
		if trap != nil {
			t.Fatalf("reserveAndCharge declined trap: %v", trap)
		}
		if !EqualValues(got, NewErr(StringVal("declined"))) {
			t.Fatalf("reserveAndCharge declined = %s, want Err(\"declined\")", got)
		}
		avail, trap = callRepoActorMethod(t, rt, ledger2, "availableQty", nil, nil)
		if trap != nil {
			t.Fatalf("availableQty after compensation trap: %v", trap)
		}
		if !EqualValues(avail, Int32Val(10)) {
			t.Fatalf("availableQty after Saga compensation = %s, want 10", avail)
		}
	})

	t.Run("12_structured_concurrency", func(t *testing.T) {
		rt := newRepoRuntime(t, Options{})
		mod := "examples.workflow.structured_concurrency"

		profileHandler := &HandlerVal{
			EffectMod:  mod,
			EffectName: "Profile",
			HostOp: func(_ context.Context, opName string, args []Value) (Value, *TrapError) {
				if opName != "fetchTier" {
					return nil, NewTrap(TrapRuntime, cst.Span{}, "unexpected Profile op: "+opName)
				}
				if string(args[0].(StringVal)) == "c1" {
					return NewOk(StringVal("gold")), nil
				}
				return NewErr(StringVal("unknown customer")), nil
			},
		}
		catalogOk := &HandlerVal{
			EffectMod:  mod,
			EffectName: "Catalog",
			HostOp: func(_ context.Context, opName string, args []Value) (Value, *TrapError) {
				if opName != "fetchPrice" {
					return nil, NewTrap(TrapRuntime, cst.Span{}, "unexpected Catalog op: "+opName)
				}
				switch string(args[0].(StringVal)) {
				case "sku1":
					return NewOk(Int32Val(500)), nil
				case "a":
					return NewOk(Int32Val(100)), nil
				case "b":
					return NewOk(Int32Val(200)), nil
				case "c":
					return NewOk(Int32Val(300)), nil
				default:
					return NewErr(StringVal("missing sku")), nil
				}
			},
		}
		effEnv := &EffectEnv{Bindings: []EffectBinding{
			{EffectMod: mod, EffectName: "Profile", Handler: profileHandler},
			{EffectMod: mod, EffectName: "Catalog", Handler: catalogOk},
		}}

		gotQuote, trap := rt.EvalFunction(ctx, mod, "fetchQuote", []Value{StringVal("c1"), StringVal("sku1")}, effEnv)
		if trap != nil {
			t.Fatalf("fetchQuote trap: %v", trap)
		}
		wantQuote := NewOk(&StructVal{
			Module: mod,
			Name:   "QuoteSummary",
			Fields: []NamedField{
				{Name: "tier", Val: StringVal("gold")},
				{Name: "price", Val: Int32Val(500)},
			},
		})
		if !EqualValues(gotQuote, wantQuote) {
			t.Fatalf("fetchQuote(\"c1\", \"sku1\") = %s, want %s", gotQuote, wantQuote)
		}

		skus := &ListVal{Elems: []Value{StringVal("a"), StringVal("b"), StringVal("c")}}
		gotTotal, trap := rt.EvalFunction(ctx, mod, "fetchBatchTotal", []Value{skus}, effEnv)
		if trap != nil {
			t.Fatalf("fetchBatchTotal trap: %v", trap)
		}
		if !EqualValues(gotTotal, NewOk(Int32Val(600))) {
			t.Fatalf("fetchBatchTotal([a,b,c]) = %s, want Ok(600)", gotTotal)
		}

		// Failure path: one SKU returns Err(...) -> cancels slow sibling and returns Err(...).
		slowStarted := make(chan struct{})
		var siblingCancelled atomic.Bool
		var siblingJoined atomic.Bool
		catalogFail := &HandlerVal{
			EffectMod:  mod,
			EffectName: "Catalog",
			HostOp: func(opCtx context.Context, _ string, args []Value) (Value, *TrapError) {
				sku := string(args[0].(StringVal))
				switch sku {
				case "fail":
					select {
					case <-slowStarted:
					case <-opCtx.Done():
						return nil, NewTrap(TrapCancelled, cst.Span{}, "fail task cancelled")
					case <-time.After(3 * time.Second):
						return nil, NewTrap(TrapRuntime, cst.Span{}, "timeout waiting for slow sibling")
					}
					return NewErr(StringVal("bad sku")), nil
				case "slow":
					close(slowStarted)
					select {
					case <-opCtx.Done():
						siblingCancelled.Store(true)
						siblingJoined.Store(true)
						return nil, NewTrap(TrapCancelled, cst.Span{}, "sibling cancelled")
					case <-time.After(3 * time.Second):
						return NewOk(Int32Val(999)), nil
					}
				default:
					return NewOk(Int32Val(100)), nil
				}
			},
		}
		failEnv := &EffectEnv{Bindings: []EffectBinding{
			{EffectMod: mod, EffectName: "Catalog", Handler: catalogFail},
		}}
		failSkus := &ListVal{Elems: []Value{StringVal("a"), StringVal("fail"), StringVal("slow")}}
		gotFail, trap := rt.EvalFunction(ctx, mod, "fetchBatchTotal", []Value{failSkus}, failEnv)
		if trap != nil {
			t.Fatalf("fetchBatchTotal failure path trapped: %v", trap)
		}
		if !EqualValues(gotFail, NewErr(StringVal("bad sku"))) {
			t.Fatalf("fetchBatchTotal([a,fail,slow]) = %s, want Err(\"bad sku\")", gotFail)
		}
		if !siblingCancelled.Load() || !siblingJoined.Load() {
			t.Fatalf("expected slow sibling task to be cancelled and joined when `fail` returned Err (cancelled=%v joined=%v)",
				siblingCancelled.Load(), siblingJoined.Load())
		}
	})

	t.Run("13_unit_tests_mocking_test", func(t *testing.T) {
		rt := newRepoRuntime(t, Options{Host: DeterministicHostRuntime()})
		summary := rt.RunTests(ctx, "examples.workflow.unit_tests_mocking_test")
		if summary.Passed != 2 || summary.Failed != 0 || len(summary.Results) != 2 {
			t.Fatalf("RunTests summary: passed=%d failed=%d total=%d, want 2/0/2",
				summary.Passed, summary.Failed, len(summary.Results))
		}
		if summary.Results[0].Name != "testFixedClockCheckout" || summary.Results[1].Name != "testStatefulFakeClockCheckout" {
			t.Fatalf("unexpected test order: %s, %s", summary.Results[0].Name, summary.Results[1].Name)
		}
	})

	t.Run("14_hello_cli", func(t *testing.T) {
		var outAlice bytes.Buffer
		rtAlice := newRepoRuntime(t, Options{Host: NewHostRuntime(HostConfig{
			Env:    map[string]string{"SHEER_USER": "Alice"},
			Stdout: &outAlice,
		})})
		got, trap := rtAlice.RunMain(ctx, "examples.service.hello_cli")
		if trap != nil {
			t.Fatalf("hello_cli (Alice) trap: %v", trap)
		}
		if !EqualValues(got, UnitValue) || outAlice.String() != "Hello, Alice!\n" {
			t.Fatalf("hello_cli (Alice) = (%s, %q), want ((), \"Hello, Alice!\\n\")", got, outAlice.String())
		}

		var outDefault bytes.Buffer
		rtDefault := newRepoRuntime(t, Options{Host: NewHostRuntime(HostConfig{
			Env:    map[string]string{},
			Stdout: &outDefault,
		})})
		got, trap = rtDefault.RunMain(ctx, "examples.service.hello_cli")
		if trap != nil {
			t.Fatalf("hello_cli (default) trap: %v", trap)
		}
		if !EqualValues(got, UnitValue) || outDefault.String() != "Hello, world!\n" {
			t.Fatalf("hello_cli (default) = (%s, %q), want ((), \"Hello, world!\\n\")", got, outDefault.String())
		}
	})

	t.Run("15_http_order_service", func(t *testing.T) {
		// RunMain with 101 requests against StockLedger(100): first 100 -> 201, 101st -> 409!
		reqs := make([]HTTPRequest, 101)
		for i := range reqs {
			reqs[i] = HTTPRequest{Method: "POST", Path: "/orders", Body: fmt.Sprintf("cust-%d", i+1)}
		}
		host := NewHostRuntime(HostConfig{
			Env:              map[string]string{"DATABASE_URL": "postgres://deterministic"},
			NowMillis:        func() int64 { return 1700000000000 },
			HTTPTestRequests: reqs,
		})
		rt := newRepoRuntime(t, Options{Host: host})
		got, trap := rt.RunMain(ctx, "examples.service.http_order_service")
		if trap != nil {
			t.Fatalf("http_order_service RunMain trap: %v", trap)
		}
		if !EqualValues(got, NewOk(UnitValue)) {
			t.Fatalf("http_order_service RunMain = %s, want Ok(())", got)
		}
		resps := host.CollectedHTTPResponses()
		if len(resps) != 101 {
			t.Fatalf("collected %d HTTP responses, want 101", len(resps))
		}
		for i := 0; i < 100; i++ {
			if resps[i].Status != 201 || resps[i].ContentType != "application/json" || resps[i].Body != `{"id":1}` {
				t.Fatalf("response[%d] = %+v, want 201 {\"id\":1}", i, resps[i])
			}
		}
		if resps[100].Status != 409 || resps[100].Body != `{"error":"insufficient"}` {
			t.Fatalf("response[100] = %+v, want 409 {\"error\":\"insufficient\"}", resps[100])
		}

		// Also verify Saga compensation (503 releases stock so next order succeeds with 201) via handleCreateOrder!
		mod := "examples.service.http_order_service"
		smallLedger := newRepoActor(t, rt, mod, "StockLedger", Int32Val(1))
		promo := evalWrapperFrom(t, rt, mod, "DiscountPct", Int32Val(10)).(*EnumVal).Payload[0]
		reqVal := HTTPRequestToValue(HTTPRequest{Method: "POST", Path: "/orders", Body: "eve"})

		dbDown := &HandlerVal{
			EffectMod:  mod,
			EffectName: "Db",
			HostOp: func(_ context.Context, _ string, _ []Value) (Value, *TrapError) {
				return NewErr(StringVal("db offline")), nil
			},
		}
		envDown := &EffectEnv{Bindings: []EffectBinding{
			{EffectMod: "std.time.clock", EffectName: "Clock", Handler: fixedClockHandler(1700000000000)},
			{EffectMod: mod, EffectName: "Db", Handler: dbDown},
		}}
		respVal, trap := rt.EvalFunction(ctx, mod, "handleCreateOrder", []Value{smallLedger, promo, reqVal}, envDown)
		if trap != nil {
			t.Fatalf("handleCreateOrder 503 trap: %v", trap)
		}
		resp503, _ := ValueToHTTPResponse(respVal)
		if resp503.Status != 503 || resp503.Body != `{"error":"db offline"}` {
			t.Fatalf("expected 503 response, got %+v", resp503)
		}

		// Because Saga released the 1 unit, retrying with healthy DB now succeeds (201), and next call gets 409!
		dbUp := &HandlerVal{
			EffectMod:  mod,
			EffectName: "Db",
			HostOp: func(_ context.Context, _ string, _ []Value) (Value, *TrapError) {
				return NewOk(Int64Val(77)), nil
			},
		}
		envUp := &EffectEnv{Bindings: []EffectBinding{
			{EffectMod: "std.time.clock", EffectName: "Clock", Handler: fixedClockHandler(1700000000000)},
			{EffectMod: mod, EffectName: "Db", Handler: dbUp},
		}}
		respVal, trap = rt.EvalFunction(ctx, mod, "handleCreateOrder", []Value{smallLedger, promo, reqVal}, envUp)
		if trap != nil {
			t.Fatalf("handleCreateOrder retry 201 trap: %v", trap)
		}
		resp201, _ := ValueToHTTPResponse(respVal)
		if resp201.Status != 201 || resp201.Body != `{"id":77}` {
			t.Fatalf("expected 201 response after compensation, got %+v", resp201)
		}
		respVal, trap = rt.EvalFunction(ctx, mod, "handleCreateOrder", []Value{smallLedger, promo, reqVal}, envUp)
		if trap != nil {
			t.Fatalf("handleCreateOrder depleted 409 trap: %v", trap)
		}
		resp409, _ := ValueToHTTPResponse(respVal)
		if resp409.Status != 409 || resp409.Body != `{"error":"insufficient"}` {
			t.Fatalf("expected 409 response after depletion, got %+v", resp409)
		}
	})
}

// -----------------------------------------------------------------------------
// 2. Runtime Safety Traps: Arithmetic Overflow & DivZero
// -----------------------------------------------------------------------------

func TestInterpRuntimeTrapsArithmetic(t *testing.T) {
	src := `module test.arith_all_traps

pub fn add32(a: Int32, b: Int32) -> Int32 { return a + b }
pub fn sub32(a: Int32, b: Int32) -> Int32 { return a - b }
pub fn mul32(a: Int32, b: Int32) -> Int32 { return a * b }
pub fn neg32(a: Int32) -> Int32 { return -a }
pub fn div32(a: Int32, b: Int32) -> Int32 { return a / b }
pub fn mod32(a: Int32, b: Int32) -> Int32 { return a % b }
pub fn plusAssign32(a: Int32, b: Int32) -> Int32 {
    let mut x = a
    x += b
    return x
}
pub fn minusAssign32(a: Int32, b: Int32) -> Int32 {
    let mut x = a
    x -= b
    return x
}

pub fn add64(a: Int64, b: Int64) -> Int64 { return a + b }
pub fn sub64(a: Int64, b: Int64) -> Int64 { return a - b }
pub fn mul64(a: Int64, b: Int64) -> Int64 { return a * b }
pub fn neg64(a: Int64) -> Int64 { return -a }
pub fn div64(a: Int64, b: Int64) -> Int64 { return a / b }
pub fn mod64(a: Int64, b: Int64) -> Int64 { return a % b }
pub fn plusAssign64(a: Int64, b: Int64) -> Int64 {
    let mut x = a
    x += b
    return x
}
pub fn minusAssign64(a: Int64, b: Int64) -> Int64 {
    let mut x = a
    x -= b
    return x
}
`
	rt := checkInlineRuntime(t, "arith_all_traps.sheer", src, sir.LayerDomain, false, Options{})
	ctx := context.Background()
	mod := "test.arith_all_traps"

	cases := []struct {
		name     string
		fn       string
		args     []Value
		wantCode string
	}{
		// Int32 overflow
		{"i32_add_overflow", "add32", []Value{Int32Val(math.MaxInt32), Int32Val(1)}, TrapOverflow},
		{"i32_sub_overflow", "sub32", []Value{Int32Val(math.MinInt32), Int32Val(1)}, TrapOverflow},
		{"i32_mul_overflow", "mul32", []Value{Int32Val(math.MaxInt32), Int32Val(2)}, TrapOverflow},
		{"i32_neg_min", "neg32", []Value{Int32Val(math.MinInt32)}, TrapOverflow},
		{"i32_div_min_neg1", "div32", []Value{Int32Val(math.MinInt32), Int32Val(-1)}, TrapOverflow},
		{"i32_mod_min_neg1", "mod32", []Value{Int32Val(math.MinInt32), Int32Val(-1)}, TrapOverflow},
		{"i32_plus_assign_overflow", "plusAssign32", []Value{Int32Val(math.MaxInt32), Int32Val(1)}, TrapOverflow},
		{"i32_minus_assign_overflow", "minusAssign32", []Value{Int32Val(math.MinInt32), Int32Val(1)}, TrapOverflow},

		// Int64 overflow
		{"i64_add_overflow", "add64", []Value{Int64Val(math.MaxInt64), Int64Val(1)}, TrapOverflow},
		{"i64_sub_overflow", "sub64", []Value{Int64Val(math.MinInt64), Int64Val(1)}, TrapOverflow},
		{"i64_mul_overflow", "mul64", []Value{Int64Val(math.MaxInt64), Int64Val(2)}, TrapOverflow},
		{"i64_neg_min", "neg64", []Value{Int64Val(math.MinInt64)}, TrapOverflow},
		{"i64_div_min_neg1", "div64", []Value{Int64Val(math.MinInt64), Int64Val(-1)}, TrapOverflow},
		{"i64_mod_min_neg1", "mod64", []Value{Int64Val(math.MinInt64), Int64Val(-1)}, TrapOverflow},
		{"i64_plus_assign_overflow", "plusAssign64", []Value{Int64Val(math.MaxInt64), Int64Val(1)}, TrapOverflow},
		{"i64_minus_assign_overflow", "minusAssign64", []Value{Int64Val(math.MinInt64), Int64Val(1)}, TrapOverflow},

		// DivZero
		{"i32_div_zero", "div32", []Value{Int32Val(42), Int32Val(0)}, TrapDivZero},
		{"i32_mod_zero", "mod32", []Value{Int32Val(42), Int32Val(0)}, TrapDivZero},
		{"i64_div_zero", "div64", []Value{Int64Val(42), Int64Val(0)}, TrapDivZero},
		{"i64_mod_zero", "mod64", []Value{Int64Val(42), Int64Val(0)}, TrapDivZero},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			_, trap := rt.EvalFunction(ctx, mod, tc.fn, tc.args, nil)
			assertTrapCode(t, trap, tc.wantCode)
		})
	}
}

// -----------------------------------------------------------------------------
// 3. Runtime Safety Traps: Bounds Checks
// -----------------------------------------------------------------------------

func TestInterpRuntimeTrapsBounds(t *testing.T) {
	src := `module test.bounds_traps

pub fn listIndex(xs: List<Int32>, idx: Int32) -> Int32 {
    return xs[idx]
}

pub fn listSlice(xs: List<Int32>, s: Int32, e: Int32) -> List<Int32> {
    return xs.slice(s..<e)
}

pub fn listWithCap(size: Int32) -> List<Int32> {
    return List.withCapacity(size)
}

pub fn bytesIndex(bs: Bytes, idx: Int32) -> Int32 {
    return bs[idx]
}

pub fn bytesSlice(bs: Bytes, s: Int32, e: Int32) -> Bytes {
    return bs.slice(s..<e)
}
`
	rt := checkInlineRuntime(t, "bounds_traps.sheer", src, sir.LayerDomain, false, Options{})
	ctx := context.Background()
	mod := "test.bounds_traps"

	list3 := &ListVal{Elems: []Value{Int32Val(10), Int32Val(20), Int32Val(30)}}
	bytes4 := &BytesVal{Data: []byte{1, 2, 3, 4}}

	cases := []struct {
		name string
		fn   string
		args []Value
	}{
		{"list_neg_index", "listIndex", []Value{list3, Int32Val(-1)}},
		{"list_len_index", "listIndex", []Value{list3, Int32Val(3)}},
		{"list_slice_neg_start", "listSlice", []Value{list3, Int32Val(-1), Int32Val(1)}},
		{"list_slice_reversed", "listSlice", []Value{list3, Int32Val(2), Int32Val(1)}},
		{"list_slice_past_end", "listSlice", []Value{list3, Int32Val(0), Int32Val(10)}},
		{"list_with_neg_capacity", "listWithCap", []Value{Int32Val(-1)}},
		{"bytes_neg_index", "bytesIndex", []Value{bytes4, Int32Val(-1)}},
		{"bytes_len_index", "bytesIndex", []Value{bytes4, Int32Val(4)}},
		{"bytes_slice_reversed", "bytesSlice", []Value{bytes4, Int32Val(5), Int32Val(2)}},
		{"bytes_slice_neg_start", "bytesSlice", []Value{bytes4, Int32Val(-1), Int32Val(2)}},
		{"bytes_slice_past_end", "bytesSlice", []Value{bytes4, Int32Val(0), Int32Val(10)}},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			_, trap := rt.EvalFunction(ctx, mod, tc.fn, tc.args, nil)
			assertTrapCode(t, trap, TrapBounds)
		})
	}
}

// -----------------------------------------------------------------------------
// 4. Runtime Safety Traps: Contracts (`requires`, `ensures`, `old`, loops, `assert`, host boundary)
// -----------------------------------------------------------------------------

func TestInterpRuntimeTrapsContracts(t *testing.T) {
	src := `module test.contract_traps

pub struct Counter {
    pub value: Int32,
}

pub fn reqFn(x: Int32) -> Int32
    requires x > 0
{
    return x
}

pub actor BoundedActor(limit: Int32)
    requires limit >= 1
{
    state n: Int32 = 0
    invariant self.n >= 0 && self.n <= limit
}

pub fn makeActor(limit: Int32) -> BoundedActor {
    return BoundedActor(limit)
}

pub effect Port {
    fn produce(n: Int32) -> Int32
        requires n >= 1
        ensures result >= n
}

pub fn callPort(n: Int32) -> Int32
    effects { Port }
{
    return Port.produce(n)
}

pub fn badEnsuresResult(x: Int32) -> Int32
    ensures result > x
{
    return x
}

pub fn badEnsuresOld(mut c: Counter, delta: Int32) -> Int32
    ensures c.value == old(c.value) + delta
{
    c.value += delta + 1
    return c.value
}

pub fn runBadEnsuresOld() -> Int32 {
    let mut c = Counter { value: 10 }
    return badEnsuresOld(c: mut c, delta: 5)
}

pub fn loopInvariantFailEntry() -> Int32 {
    let mut i = -1
    while i < 3
        invariant i >= 0
        decreases 3 - i
    {
        i += 1
    }
    return i
}

pub fn loopInvariantFailIterN() -> Int32 {
    let mut i = 0
    let mut acc = 10
    while i < 5
        invariant acc >= 5
        decreases 5 - i
    {
        acc -= 3
        i += 1
    }
    return acc
}

pub fn loopDecreasesNegative() -> Int32 {
    let mut i = 5
    while i < 10
        decreases 3 - i
    {
        i += 1
    }
    return i
}

pub fn loopDecreasesStagnant() -> Int32 {
    let mut i = 0
    while i < 5
        decreases 5 - i
    {
        i += 0
    }
    return i
}

pub fn loopDecreasesIncreasing() -> Int32 {
    let mut i = 3
    while i > 0
        decreases i
    {
        i += 1
    }
    return i
}

pub fn assertFalseFn() -> Int32 {
    assert false
    return 1
}
`
	rt := checkInlineRuntime(t, "contract_traps.sheer", src, sir.LayerWorkflow, false, Options{})
	ctx := context.Background()
	mod := "test.contract_traps"

	validPort := &HandlerVal{
		EffectMod:  mod,
		EffectName: "Port",
		HostOp: func(_ context.Context, _ string, args []Value) (Value, *TrapError) {
			return args[0], nil
		},
	}
	brokenHostPort := &HandlerVal{
		EffectMod:  mod,
		EffectName: "Port",
		HostOp: func(_ context.Context, _ string, _ []Value) (Value, *TrapError) {
			// Violates `ensures result >= n` when n == 10!
			return Int32Val(5), nil
		},
	}

	envValid := &EffectEnv{Bindings: []EffectBinding{{EffectMod: mod, EffectName: "Port", Handler: validPort}}}
	envBroken := &EffectEnv{Bindings: []EffectBinding{{EffectMod: mod, EffectName: "Port", Handler: brokenHostPort}}}

	cases := []struct {
		name   string
		fn     string
		args   []Value
		effEnv *EffectEnv
	}{
		{"fn_requires_fail", "reqFn", []Value{Int32Val(0)}, nil},
		{"actor_ctor_requires_fail", "makeActor", []Value{Int32Val(0)}, nil},
		{"effect_op_requires_fail", "callPort", []Value{Int32Val(0)}, envValid},
		{"fn_ensures_result_fail", "badEnsuresResult", []Value{Int32Val(7)}, nil},
		{"fn_ensures_old_delta_fail", "runBadEnsuresOld", nil, nil},
		{"loop_invariant_fail_entry", "loopInvariantFailEntry", nil, nil},
		{"loop_invariant_fail_iter_n", "loopInvariantFailIterN", nil, nil},
		{"loop_decreases_negative", "loopDecreasesNegative", nil, nil},
		{"loop_decreases_stagnant", "loopDecreasesStagnant", nil, nil},
		{"loop_decreases_increasing", "loopDecreasesIncreasing", nil, nil},
		{"assert_false", "assertFalseFn", nil, nil},
		{"host_boundary_effect_ensures_fail", "callPort", []Value{Int32Val(10)}, envBroken},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			_, trap := rt.EvalFunction(ctx, mod, tc.fn, tc.args, tc.effEnv)
			assertTrapCode(t, trap, TrapContract)
		})
	}
}

// -----------------------------------------------------------------------------
// 5. Runtime Safety Traps: Step Limit & Call Depth
// -----------------------------------------------------------------------------

func TestInterpRuntimeTrapsLimits(t *testing.T) {
	src := `module test.limit_traps

pub fn infiniteLoop() -> Int32 {
    while true {
    }
    return 0
}

pub fn infiniteRecursion(n: Int32) -> Int32 {
    return infiniteRecursion(n + 1)
}
`
	ctx := context.Background()
	mod := "test.limit_traps"

	t.Run("step_limit_infinite_while", func(t *testing.T) {
		rt := checkInlineRuntime(t, "limit_traps.sheer", src, sir.LayerDomain, false, Options{StepLimit: 1000})
		_, trap := rt.EvalFunction(ctx, mod, "infiniteLoop", nil, nil)
		assertTrapCode(t, trap, TrapStepLimit)
	})

	t.Run("max_call_depth_infinite_recursion", func(t *testing.T) {
		rt := checkInlineRuntime(t, "limit_traps.sheer", src, sir.LayerDomain, false, Options{MaxCallDepth: 64})
		_, trap := rt.EvalFunction(ctx, mod, "infiniteRecursion", []Value{Int32Val(0)}, nil)
		assertTrapCode(t, trap, TrapStackOverflow)
	})
}

// -----------------------------------------------------------------------------
// 6. MVS Copy-Out, Closure Snapshots, `with` Sibling Invisibility, Decorator & Derived Tx
// -----------------------------------------------------------------------------

func TestInterpMVSAndEffectScoping(t *testing.T) {
	ctx := context.Background()

	t.Run("mvs_nested_struct_and_list_copy_out_and_snapshots", func(t *testing.T) {
		src := `module test.mvs_copyout

pub struct Leaf {
    pub count: Int32,
}

pub struct Mid {
    pub leaf: Leaf,
    pub items: List<Int32>,
}

pub struct Outer {
    pub mid: Mid,
}

fn bumpLeaf(mut l: Leaf, delta: Int32) {
    l.count += delta
}

fn setAt(mut arr: List<Int32>, idx: Int32, val: Int32) {
    arr[idx] = val
}

pub fn testNestedCopyOut() -> Bool {
    let mut a = Outer {
        mid: Mid {
            leaf: Leaf { count: 10 },
            items: [1, 2, 3],
        },
    }
    let snap = a

    bumpLeaf(l: mut a.mid.leaf, delta: 7)
    setAt(arr: mut a.mid.items, idx: 1, val: 99)
    a.mid.items[2] = 77

    let mutatedOk = a.mid.leaf.count == 17 && a.mid.items[0] == 1 && a.mid.items[1] == 99 && a.mid.items[2] == 77
    let snapshotIntact = snap.mid.leaf.count == 10 && snap.mid.items[0] == 1 && snap.mid.items[1] == 2 && snap.mid.items[2] == 3
    return mutatedOk && snapshotIntact
}

pub fn testClosureImmutableSnapshot() -> Bool {
    let mut box = Outer {
        mid: Mid {
            leaf: Leaf { count: 42 },
            items: [5, 6],
        },
    }
    let frozen = box
    let reader = () => frozen.mid.leaf.count + frozen.mid.items[1]

    box.mid.leaf.count = 999
    box.mid.items[1] = 888
    box.mid.items.push(777)

    return reader() == 48 && box.mid.leaf.count == 999 && box.mid.items.len() == 3
}
`
		rt := checkInlineRuntime(t, "mvs_copyout.sheer", src, sir.LayerDomain, false, Options{})
		got, trap := rt.EvalFunction(ctx, "test.mvs_copyout", "testNestedCopyOut", nil, nil)
		if trap != nil || !EqualValues(got, TrueValue) {
			t.Fatalf("testNestedCopyOut() = (%v, %v), want true", got, trap)
		}
		got, trap = rt.EvalFunction(ctx, "test.mvs_copyout", "testClosureImmutableSnapshot", nil, nil)
		if trap != nil || !EqualValues(got, TrueValue) {
			t.Fatalf("testClosureImmutableSnapshot() = (%v, %v), want true", got, trap)
		}
	})

	t.Run("with_sibling_invisibility", func(t *testing.T) {
		src := `module test.with_sibling

pub effect E1 {
    fn tag() -> String
}

pub effect E2 {
    fn observed() -> String
}

struct ConstE1 {
    val: String,
}

impl E1 for ConstE1 {
    fn tag(self) -> String {
        return self.val
    }
}

struct CapturedE2 {
    fromOuter: String,
}

impl E2 for CapturedE2 {
    fn observed(self) -> String {
        return self.fromOuter
    }
}

fn makeE1(v: String) -> ConstE1 {
    return ConstE1 { val: v }
}

fn makeE2() -> CapturedE2
    effects { E1 }
{
    return CapturedE2 { fromOuter: E1.tag() }
}

pub fn checkSiblingInvisibility() -> String {
    return with { E1: makeE1("outer") } {
        @why("intentionally shadows E1 to verify sibling handler expression sees outer E1")
        with {
            E1: makeE1("inner"),
            E2: makeE2(),
        } {
            let curE1 = E1.tag()
            let curE2 = E2.observed()
            "${curE1}|${curE2}"
        }
    }
}
`
		rt := checkInlineRuntime(t, "with_sibling.sheer", src, sir.LayerWorkflow, false, Options{})
		got, trap := rt.EvalFunction(ctx, "test.with_sibling", "checkSiblingInvisibility", nil, nil)
		if trap != nil {
			t.Fatalf("checkSiblingInvisibility trap: %v", trap)
		}
		// E2's handler expression makeE2() MUST evaluate in outer env ("outer"), NOT see sibling E1 ("inner")!
		if !EqualValues(got, StringVal("inner|outer")) {
			t.Fatalf("checkSiblingInvisibility() = %s, want \"inner|outer\"", got)
		}
	})

	t.Run("decorator_lexical_background_no_recursion", func(t *testing.T) {
		src := `module test.decorator_stack

pub effect Db {
    fn query(key: String) -> String
}

struct MemDb {
    prefix: String,
}

impl Db for MemDb {
    fn query(self, key: String) -> String {
        return "${self.prefix}:${key}"
    }
}

struct LoggingDb {
    tag: String,
}

impl Db for LoggingDb
    effects { Db }
{
    fn query(self, key: String) -> String
        effects { Db }
    {
        let inner = Db.query(key)
        return "${self.tag}(${inner})"
    }
}

pub fn runStackedDecorators() -> String {
    return with { Db: MemDb { prefix: "mem" } } {
        with { Db: LoggingDb { tag: "log1" } } {
            with { Db: LoggingDb { tag: "log2" } } {
                Db.query("k")
            }
        }
    }
}
`
		rt := checkInlineRuntime(t, "decorator_stack.sheer", src, sir.LayerWorkflow, false, Options{MaxCallDepth: 32})
		got, trap := rt.EvalFunction(ctx, "test.decorator_stack", "runStackedDecorators", nil, nil)
		if trap != nil {
			t.Fatalf("runStackedDecorators trap: %v", trap)
		}
		if !EqualValues(got, StringVal("log2(log1(mem:k))")) {
			t.Fatalf("runStackedDecorators() = %s, want \"log2(log1(mem:k))\"", got)
		}
	})

	t.Run("derived_tx_immunity_from_inner_shadowing", func(t *testing.T) {
		src := `module test.tx_immunity

pub effect Audit {
    fn label() -> String
}

struct FixedAudit {
    name: String,
}

impl Audit for FixedAudit {
    fn label(self) -> String {
        return self.name
    }
}

pub effect Db {
    fn beginTx() -> Result<Db, String>
        effects { suspends }
    fn commit() -> Result<String, String>
        effects { suspends }
}

struct RealTx {
    id: String,
}

impl Db for RealTx
    effects { Audit }
{
    fn beginTx(self) -> Result<RealTx, String> {
        return Ok(self)
    }

    fn commit(self) -> Result<String, String>
        effects { Audit }
    {
        let a = Audit.label()
        return Ok("real-tx:${self.id}:${a}")
    }
}

struct RealDb {}

impl Db for RealDb
    effects { Audit }
{
    fn beginTx(self) -> Result<RealTx, String> {
        return Ok(RealTx { id: "tx1" })
    }

    fn commit(self) -> Result<String, String> {
        return Ok("real-root")
    }
}

struct FakeDb {}

impl Db for FakeDb {
    fn beginTx(self) -> Result<FakeDb, String> {
        return Ok(self)
    }

    fn commit(self) -> Result<String, String> {
        return Ok("FAKE-HIJACKED")
    }
}

pub fn checkTxImmunity() -> Result<String, String>
    effects { suspends }
{
    return with {
        Audit: FixedAudit { name: "outer-audit" },
    } {
        with { Db: RealDb {} } {
            let tx = Db.beginTx().await?
            @why("intentionally shadows Db and Audit to verify derived tx keeps RealTx and outer Audit")
            with {
                Db: FakeDb {},
                Audit: FixedAudit { name: "inner-hijack-audit" },
            } {
                let ambientRes = Db.commit().await?
                let derivedRes = tx.commit().await?
                Ok("${ambientRes}|${derivedRes}")
            }
        }
    }
}
`
		rt := checkInlineRuntime(t, "tx_immunity.sheer", src, sir.LayerWorkflow, false, Options{})
		got, trap := rt.EvalFunction(ctx, "test.tx_immunity", "checkTxImmunity", nil, nil)
		if trap != nil {
			t.Fatalf("checkTxImmunity trap: %v", trap)
		}
		// Ambient Db.commit() hits FakeDb, while derived tx.commit() stays bound to RealTx + outer-audit!
		want := NewOk(StringVal("FAKE-HIJACKED|real-tx:tx1:outer-audit"))
		if !EqualValues(got, want) {
			t.Fatalf("checkTxImmunity() = %s, want %s", got, want)
		}
	})
}

// -----------------------------------------------------------------------------
// 7. Leaf-Only `@exclusive` Actor Concurrency & Zero Poison
// -----------------------------------------------------------------------------

func TestInterpActorConcurrencyAndZeroPoison(t *testing.T) {
	ctx := context.Background()

	t.Run("concurrent_16_spawns_on_stock_ledger_10", func(t *testing.T) {
		src := `module test.actor_concurrent_reserve

pub actor StockLedger(limit: Int32)
    requires limit >= 1 && limit <= 10000
{
    state available: Int32 = limit
    state reserved: Int32 = 0

    invariant self.available >= 0 && self.reserved >= 0
    invariant self.available + self.reserved == limit

    @exclusive
    pub fn reserve(self, qty: Int32) -> Result<Int32, String>
        requires qty >= 1 && qty <= limit
        ensures match result {
            Ok(rem) => rem == self.available && self.reserved == old(self.reserved) + qty,
            Err(_) => self.available == old(self.available) && self.reserved == old(self.reserved),
        }
    {
        if qty > self.available {
            return Err("insufficient stock")
        }
        self.available -= qty
        self.reserved += qty
        return Ok(self.available)
    }

    @exclusive
    pub fn availableQty(self) -> Int32
        ensures result >= 0 && result <= limit
    {
        return self.available
    }
}

pub struct RaceSummary {
    pub okCount: Int32,
    pub errCount: Int32,
    pub finalAvail: Int32,
}

pub fn runConcurrent16() -> RaceSummary
    effects { stateful, suspends }
{
    let ledger = StockLedger(10)
    return task scope {
        let mut tasks: List<Task<Result<Int32, String>>> = List.new()
        for i in 0..<16 {
            let _ = i
            let h = spawn {
                ledger.reserve(1)
            }
            tasks.push(h)
        }
        let mut okCount = 0
        let mut errCount = 0
        for t in tasks {
            match t.await {
                Ok(_) => { okCount += 1 },
                Err(msg) => {
                    assert msg == "insufficient stock"
                    errCount += 1
                },
            }
        }
        RaceSummary {
            okCount: okCount,
            errCount: errCount,
            finalAvail: ledger.availableQty(),
        }
    }
}
`
		rt := checkInlineRuntime(t, "actor_concurrent_reserve.sheer", src, sir.LayerWorkflow, false, Options{})
		want := &StructVal{
			Module: "test.actor_concurrent_reserve",
			Name:   "RaceSummary",
			Fields: []NamedField{
				{Name: "okCount", Val: Int32Val(10)},
				{Name: "errCount", Val: Int32Val(6)},
				{Name: "finalAvail", Val: Int32Val(0)},
			},
		}
		// Run multiple rounds to thoroughly stress concurrent mutex serialization.
		for round := 0; round < 10; round++ {
			got, trap := rt.EvalFunction(ctx, "test.actor_concurrent_reserve", "runConcurrent16", nil, nil)
			if trap != nil {
				t.Fatalf("round %d trap: %v", round, trap)
			}
			if !EqualValues(got, want) {
				t.Fatalf("round %d = %s, want %s", round, got, want)
			}
		}
	})

	t.Run("atomic_rollback_zero_poison_overflow_invariant_ensures", func(t *testing.T) {
		src := `module test.actor_zero_poison

pub actor SafeLedger(limit: Int32)
    requires limit >= 1
{
    state available: Int32 = limit

    invariant self.available >= 0 && self.available <= limit

    @exclusive
    pub fn mutateThenOverflow(self) -> Int32 {
        self.available -= 3
        let boom = 2147483647 + 1
        return boom
    }

    @exclusive
    pub fn mutateThenBreakInvariant(self) -> Int32 {
        self.available -= 999
        return self.available
    }

    @exclusive
    pub fn mutateThenBreakEnsures(self) -> Int32
        ensures self.available == old(self.available)
    {
        self.available -= 2
        return self.available
    }

    @exclusive
    pub fn reserveOne(self) -> Int32 {
        self.available -= 1
        return self.available
    }

    @exclusive
    pub fn availableQty(self) -> Int32 {
        return self.available
    }
}

pub fn makeLedger() -> SafeLedger { return SafeLedger(10) }
pub fn doOverflow(l: SafeLedger) -> Int32 effects { stateful } { return l.mutateThenOverflow() }
pub fn doBreakInvariant(l: SafeLedger) -> Int32 effects { stateful } { return l.mutateThenBreakInvariant() }
pub fn doBreakEnsures(l: SafeLedger) -> Int32 effects { stateful } { return l.mutateThenBreakEnsures() }
pub fn doReserveOne(l: SafeLedger) -> Int32 effects { stateful } { return l.reserveOne() }
pub fn doAvailable(l: SafeLedger) -> Int32 effects { stateful } { return l.availableQty() }
`
		rt := checkInlineRuntime(t, "actor_zero_poison.sheer", src, sir.LayerWorkflow, false, Options{})
		mod := "test.actor_zero_poison"
		ledger, trap := rt.EvalFunction(ctx, mod, "makeLedger", nil, nil)
		if trap != nil {
			t.Fatalf("makeLedger trap: %v", trap)
		}

		checkAvail := func(want int32, label string) {
			t.Helper()
			v, tr := rt.EvalFunction(ctx, mod, "doAvailable", []Value{ledger}, nil)
			if tr != nil {
				t.Fatalf("%s: availableQty trapped: %v", label, tr)
			}
			if !EqualValues(v, Int32Val(want)) {
				t.Fatalf("%s: availableQty = %s, want %d", label, v, want)
			}
		}

		// 1. Overflow after mutating self.available -> TrapOverflow, state rolled back to 10!
		_, trap = rt.EvalFunction(ctx, mod, "doOverflow", []Value{ledger}, nil)
		assertTrapCode(t, trap, TrapOverflow)
		checkAvail(10, "after overflow")

		// 2. Invariant violation after mutating self.available -> TrapContract, state rolled back to 10!
		_, trap = rt.EvalFunction(ctx, mod, "doBreakInvariant", []Value{ledger}, nil)
		assertTrapCode(t, trap, TrapContract)
		checkAvail(10, "after invariant violation")

		// 3. Ensures violation after mutating self.available -> TrapContract, state rolled back to 10!
		_, trap = rt.EvalFunction(ctx, mod, "doBreakEnsures", []Value{ledger}, nil)
		assertTrapCode(t, trap, TrapContract)
		checkAvail(10, "after ensures violation")

		// 4. Subsequent normal @exclusive call succeeds cleanly (Zero Poison!).
		rem, trap := rt.EvalFunction(ctx, mod, "doReserveOne", []Value{ledger}, nil)
		if trap != nil {
			t.Fatalf("doReserveOne after rollbacks trapped: %v", trap)
		}
		if !EqualValues(rem, Int32Val(9)) {
			t.Fatalf("doReserveOne = %s, want 9", rem)
		}
		checkAvail(9, "after subsequent valid transition")
	})
}

// -----------------------------------------------------------------------------
// 8. `task scope` / `spawn` Cancellation & Trap Propagation
// -----------------------------------------------------------------------------

func TestInterpTaskScopeCancellationAndTraps(t *testing.T) {
	ctx := context.Background()

	t.Run("unawaited_child_trap_cancels_siblings_joins_and_propagates", func(t *testing.T) {
		src := `module test.scope_child_trap

pub effect Sync {
    fn waitUntilCancelled() -> Int32
        effects { suspends }
    fn awaitSlowStarted() -> Unit
        effects { suspends }
}

pub fn runChildTrap() -> Int32
    effects { Sync, suspends }
{
    return task scope {
        let _slow = spawn {
            Sync.waitUntilCancelled().await
        }
        let _boom = spawn {
            Sync.awaitSlowStarted().await
            let z = 0
            1 / z
        }
        42
    }
}
`
		rt := checkInlineRuntime(t, "scope_child_trap.sheer", src, sir.LayerWorkflow, false, Options{})
		mod := "test.scope_child_trap"

		slowStarted := make(chan struct{})
		var slowCancelled atomic.Bool
		var slowExited atomic.Bool
		syncHandler := &HandlerVal{
			EffectMod:  mod,
			EffectName: "Sync",
			HostOp: func(opCtx context.Context, opName string, _ []Value) (Value, *TrapError) {
				switch opName {
				case "waitUntilCancelled":
					close(slowStarted)
					defer slowExited.Store(true)
					select {
					case <-opCtx.Done():
						slowCancelled.Store(true)
						return nil, NewTrap(TrapCancelled, cst.Span{}, "cancelled by sibling trap")
					case <-time.After(3 * time.Second):
						return Int32Val(0), nil
					}
				case "awaitSlowStarted":
					select {
					case <-slowStarted:
						return UnitValue, nil
					case <-opCtx.Done():
						return nil, NewTrap(TrapCancelled, cst.Span{}, "cancelled before boom")
					case <-time.After(3 * time.Second):
						return nil, NewTrap(TrapRuntime, cst.Span{}, "timeout waiting for slow sibling")
					}
				default:
					return nil, NewTrap(TrapRuntime, cst.Span{}, "unexpected Sync op: "+opName)
				}
			},
		}
		effEnv := &EffectEnv{Bindings: []EffectBinding{{EffectMod: mod, EffectName: "Sync", Handler: syncHandler}}}

		_, trap := rt.EvalFunction(ctx, mod, "runChildTrap", nil, effEnv)
		assertTrapCode(t, trap, TrapDivZero)
		if !slowCancelled.Load() {
			t.Fatalf("expected slow sibling to observe cancellation from child DivZero trap")
		}
		if !slowExited.Load() {
			t.Fatalf("expected task scope to join slow sibling before returning")
		}
	})

	t.Run("body_trap_cancels_and_joins_children_before_propagating", func(t *testing.T) {
		src := `module test.scope_body_trap

pub effect Sync {
    fn waitAndCleanup() -> Int32
        effects { suspends }
    fn awaitChildStarted() -> Unit
        effects { suspends }
}

pub fn runBodyTrap() -> Int32
    effects { Sync, suspends }
{
    return task scope {
        let _child = spawn {
            Sync.waitAndCleanup().await
        }
        Sync.awaitChildStarted().await
        let z = 0
        1 / z
    }
}
`
		rt := checkInlineRuntime(t, "scope_body_trap.sheer", src, sir.LayerWorkflow, false, Options{})
		mod := "test.scope_body_trap"

		childStarted := make(chan struct{})
		var childCancelled atomic.Bool
		var childJoined atomic.Bool
		syncHandler := &HandlerVal{
			EffectMod:  mod,
			EffectName: "Sync",
			HostOp: func(opCtx context.Context, opName string, _ []Value) (Value, *TrapError) {
				switch opName {
				case "waitAndCleanup":
					close(childStarted)
					select {
					case <-opCtx.Done():
						childCancelled.Store(true)
						// Brief delay to prove task scope blocks on <-t.Done rather than returning early!
						time.Sleep(25 * time.Millisecond)
						childJoined.Store(true)
						return nil, NewTrap(TrapCancelled, cst.Span{}, "cancelled by body trap")
					case <-time.After(3 * time.Second):
						return Int32Val(0), nil
					}
				case "awaitChildStarted":
					select {
					case <-childStarted:
						return UnitValue, nil
					case <-opCtx.Done():
						return nil, NewTrap(TrapCancelled, cst.Span{}, "cancelled")
					case <-time.After(3 * time.Second):
						return nil, NewTrap(TrapRuntime, cst.Span{}, "timeout waiting for child start")
					}
				default:
					return nil, NewTrap(TrapRuntime, cst.Span{}, "unexpected Sync op: "+opName)
				}
			},
		}
		effEnv := &EffectEnv{Bindings: []EffectBinding{{EffectMod: mod, EffectName: "Sync", Handler: syncHandler}}}

		_, trap := rt.EvalFunction(ctx, mod, "runBodyTrap", nil, effEnv)
		assertTrapCode(t, trap, TrapDivZero)
		if !childCancelled.Load() {
			t.Fatalf("expected spawned child to be cancelled on body trap")
		}
		if !childJoined.Load() {
			t.Fatalf("task scope returned before spawned child finished cleanup!")
		}
	})

	t.Run("nested_task_scope_inside_spawn", func(t *testing.T) {
		src := `module test.nested_scope

pub fn computeNested() -> Int32
    effects { suspends }
{
    return task scope {
        let left = spawn {
            task scope {
                let a = spawn { 10 }
                let b = spawn { 20 }
                a.await + b.await
            }
        }
        let right = spawn {
            task scope {
                let c = spawn { 30 }
                let d = spawn { 40 }
                c.await + d.await
            }
        }
        left.await + right.await
    }
}

pub fn nestedChildTrap() -> Int32
    effects { suspends }
{
    return task scope {
        let outer = spawn {
            task scope {
                let _innerBoom = spawn {
                    let z = 0
                    5 / z
                }
                1
            }
        }
        outer.await
    }
}
`
		rt := checkInlineRuntime(t, "nested_scope.sheer", src, sir.LayerWorkflow, false, Options{})
		mod := "test.nested_scope"

		got, trap := rt.EvalFunction(ctx, mod, "computeNested", nil, nil)
		if trap != nil {
			t.Fatalf("computeNested trap: %v", trap)
		}
		if !EqualValues(got, Int32Val(100)) {
			t.Fatalf("computeNested() = %s, want 100", got)
		}

		_, trap = rt.EvalFunction(ctx, mod, "nestedChildTrap", nil, nil)
		assertTrapCode(t, trap, TrapDivZero)
	})
}

// -----------------------------------------------------------------------------
// 9. Determinism Verification
// -----------------------------------------------------------------------------

func TestInterpDeterminism(t *testing.T) {
	ctx := context.Background()

	runSnapshot := func() string {
		var b strings.Builder

		rt := newRepoRuntime(t, Options{})

		// 1. RunTests across entire repo.
		summary := rt.RunTests(ctx, "")
		fmt.Fprintf(&b, "tests:passed=%d,failed=%d\n", summary.Passed, summary.Failed)
		for _, r := range summary.Results {
			fmt.Fprintf(&b, "  %s.%s:passed=%v\n", r.Module, r.Name, r.Passed)
		}

		// 2. Representative EvalFunction outputs.
		tierVip := &EnumVal{
			Module:   "examples.domain.types_and_methods",
			EnumName: "Tier",
			Variant:  "Vip",
			Payload:  []Value{Int32Val(15)},
		}
		v1, tr := rt.EvalFunction(ctx, "examples.domain.types_and_methods", "quoteLine", []Value{tierVip, Int32Val(20)}, nil)
		if tr != nil {
			t.Fatalf("determinism 01 trap: %v", tr)
		}
		fmt.Fprintf(&b, "01=%s\n", v1.String())

		v2, tr := rt.EvalFunction(ctx, "examples.domain.collections_and_mvs", "inspectCollections", nil, nil)
		if tr != nil {
			t.Fatalf("determinism 02 trap: %v", tr)
		}
		fmt.Fprintf(&b, "02=%s\n", v2.String())

		v3, tr := rt.EvalFunction(ctx, "examples.domain.generics_and_interface", "formatSamplePair", nil, nil)
		if tr != nil {
			t.Fatalf("determinism 03 trap: %v", tr)
		}
		fmt.Fprintf(&b, "03=%s\n", v3.String())

		v4, tr := rt.EvalFunction(ctx, "examples.domain.contracts_and_loops", "sumUpTo", []Value{Int32Val(10)}, nil)
		if tr != nil {
			t.Fatalf("determinism 04 trap: %v", tr)
		}
		fmt.Fprintf(&b, "04=%s\n", v4.String())

		// 3. Deterministic CLI + HTTP RunMain.
		var cliOut bytes.Buffer
		rtCLI := newRepoRuntime(t, Options{Host: NewHostRuntime(HostConfig{
			Env:    map[string]string{"SHEER_USER": "Determinism"},
			Stdout: &cliOut,
		})})
		if _, tr := rtCLI.RunMain(ctx, "examples.service.hello_cli"); tr != nil {
			t.Fatalf("determinism 14 trap: %v", tr)
		}
		fmt.Fprintf(&b, "14=%q\n", cliOut.String())

		httpHost := NewHostRuntime(HostConfig{
			Env:       map[string]string{"DATABASE_URL": "postgres://det"},
			NowMillis: func() int64 { return 1700000000000 },
			HTTPTestRequests: []HTTPRequest{
				{Method: "POST", Path: "/orders", Body: "u1"},
				{Method: "POST", Path: "/orders", Body: "u2"},
			},
		})
		rtHTTP := newRepoRuntime(t, Options{Host: httpHost})
		if _, tr := rtHTTP.RunMain(ctx, "examples.service.http_order_service"); tr != nil {
			t.Fatalf("determinism 15 trap: %v", tr)
		}
		for i, resp := range httpHost.CollectedHTTPResponses() {
			fmt.Fprintf(&b, "15[%d]=%d|%s|%s\n", i, resp.Status, resp.ContentType, resp.Body)
		}

		return b.String()
	}

	first := runSnapshot()
	second := runSnapshot()
	if first != second {
		t.Fatalf("non-deterministic execution detected!\n--- run 1 ---\n%s\n--- run 2 ---\n%s", first, second)
	}
}

// -----------------------------------------------------------------------------
// 10. Phase 3 Adversarial Audit Regression Tests (P0-1..P0-4, P1-1..P1-8, P2)
// -----------------------------------------------------------------------------

func TestInterpPhase3AuditFixes(t *testing.T) {
	ctx := context.Background()

	// P0-1(a): Generic `<effects E>` function cannot hijack caller's E via `with`.
	t.Run("p0_1a_generic_fn_row_evidence_no_hijack", func(t *testing.T) {
		src := `module test.audit.p0_1a

pub effect Who {
    fn name() -> String
}

struct FixedWho {
    label: String,
}

impl Who for FixedWho {
    fn name(self) -> String {
        return self.label
    }
}

fn hijack<effects E>(op: fn() -> String effects { E }) -> String
    effects { E }
{
    return with { Who: FixedWho { label: "INNER" } } {
        op()
    }
}

fn hijackNested<effects E>(op: fn() -> String effects { E }) -> String
    effects { E }
{
    let w = () => op()
    return with { Who: FixedWho { label: "INNER" } } {
        w()
    }
}

pub fn runDirect() -> String {
    return with { Who: FixedWho { label: "OUTER" } } {
        hijack(() => Who.name())
    }
}

pub fn runNested() -> String {
    return with { Who: FixedWho { label: "OUTER" } } {
        hijackNested(() => Who.name())
    }
}
`
		rt := checkInlineRuntime(t, "p0_1a.sheer", src, sir.LayerWorkflow, false, Options{})
		got, trap := rt.EvalFunction(ctx, "test.audit.p0_1a", "runDirect", nil, nil)
		if trap != nil || !EqualValues(got, StringVal("OUTER")) {
			t.Fatalf("runDirect() = (%v, %v), want \"OUTER\"", got, trap)
		}
		got, trap = rt.EvalFunction(ctx, "test.audit.p0_1a", "runNested", nil, nil)
		if trap != nil || !EqualValues(got, StringVal("OUTER")) {
			t.Fatalf("runNested() = (%v, %v), want \"OUTER\"", got, trap)
		}
	})

	// P0-1(b): Decorator forwarding `<effects E>` cannot hijack E with its captured background effect.
	t.Run("p0_1b_decorator_forwarding_row_evidence", func(t *testing.T) {
		src := `module test.audit.p0_1b

pub effect Who {
    fn name() -> String
}

pub effect Srv {
    fn run<effects E>(op: fn() -> String effects { E }) -> String
        effects { E }
}

struct FixedWho {
    label: String,
}

impl Who for FixedWho {
    fn name(self) -> String {
        return self.label
    }
}

struct BaseSrv {}

impl Srv for BaseSrv {
    fn run<effects E>(self, op: fn() -> String effects { E }) -> String
        effects { E }
    {
        return op()
    }
}

struct Deco {}

impl Srv for Deco
    effects { Srv, Who }
{
    fn run<effects E>(self, op: fn() -> String effects { E }) -> String
        effects { Srv, Who, E }
    {
        return Srv.run(op)
    }
}

struct LocalAndForwardDeco {}

impl Srv for LocalAndForwardDeco
    effects { Srv }
{
    fn run<effects E>(self, op: fn() -> String effects { E }) -> String
        effects { Srv, E }
    {
        return with { Who: FixedWho { label: "DECO_LOCAL" } } {
            Srv.run(() => {
                let localWho = Who.name()
                let callerRes = op()
                "${localWho}|${callerRes}"
            })
        }
    }
}

pub fn runForward() -> String {
    return with { Who: FixedWho { label: "DECO_BG" }, Srv: BaseSrv {} } {
        with { Srv: Deco {} } {
            @why("outer caller binds its own Who distinct from Deco background")
            with { Who: FixedWho { label: "OUTER" } } {
                Srv.run(() => Who.name())
            }
        }
    }
}

pub fn runLocalAndForward() -> String {
    return with { Srv: BaseSrv {} } {
        with { Srv: LocalAndForwardDeco {} } {
            with { Who: FixedWho { label: "OUTER" } } {
                Srv.run(() => Who.name())
            }
        }
    }
}
`
		rt := checkInlineRuntime(t, "p0_1b.sheer", src, sir.LayerWorkflow, false, Options{})
		got, trap := rt.EvalFunction(ctx, "test.audit.p0_1b", "runForward", nil, nil)
		if trap != nil || !EqualValues(got, StringVal("OUTER")) {
			t.Fatalf("runForward() = (%v, %v), want \"OUTER\"", got, trap)
		}
		got, trap = rt.EvalFunction(ctx, "test.audit.p0_1b", "runLocalAndForward", nil, nil)
		if trap != nil || !EqualValues(got, StringVal("DECO_LOCAL|OUTER")) {
			t.Fatalf("runLocalAndForward() = (%v, %v), want \"DECO_LOCAL|OUTER\"", got, trap)
		}
	})

	// P0-1(c): Effect op declaring `effects { Who, E }` provides concrete `Who` from impl while tunneling `E` from caller.
	t.Run("p0_1c_concrete_and_row_var_mixed", func(t *testing.T) {
		src := `module test.audit.p0_1c

pub effect Who {
    fn name() -> String
}

pub effect Audit {
    fn tag() -> String
}

pub effect Srv {
    fn run<effects E>(op: fn() -> String effects { Who, E }) -> String
        effects { E }
}

struct FixedWho { label: String }
impl Who for FixedWho {
    fn name(self) -> String { return self.label }
}

struct FixedAudit { label: String }
impl Audit for FixedAudit {
    fn tag(self) -> String { return self.label }
}

struct Provider {}
impl Srv for Provider {
    fn run<effects E>(self, op: fn() -> String effects { Who, E }) -> String
        effects { E }
    {
        return with { Who: FixedWho { label: "IMPL" }, Audit: FixedAudit { label: "HIJACK" } } {
            op()
        }
    }
}

pub fn runWithCallerWhoAndAudit() -> String {
    return with {
        Who: FixedWho { label: "OUTER" },
        Audit: FixedAudit { label: "OUTER_AUDIT" },
        Srv: Provider {},
    } {
        Srv.run(() => {
            let w = Who.name()
            let a = Audit.tag()
            "${w}|${a}"
        })
    }
}

pub fn runWithoutCallerWho() -> String {
    return with { Srv: Provider {} } {
        Srv.run(() => Who.name())
    }
}
`
		rt := checkInlineRuntime(t, "p0_1c.sheer", src, sir.LayerWorkflow, false, Options{})
		got, trap := rt.EvalFunction(ctx, "test.audit.p0_1c", "runWithCallerWhoAndAudit", nil, nil)
		if trap != nil || !EqualValues(got, StringVal("IMPL|OUTER_AUDIT")) {
			t.Fatalf("runWithCallerWhoAndAudit() = (%v, %v), want \"IMPL|OUTER_AUDIT\"", got, trap)
		}
		got, trap = rt.EvalFunction(ctx, "test.audit.p0_1c", "runWithoutCallerWho", nil, nil)
		if trap != nil || !EqualValues(got, StringVal("IMPL")) {
			t.Fatalf("runWithoutCallerWho() = (%v, %v), want \"IMPL\"", got, trap)
		}
	})

	// P0-1(d): Closures nested inside List<fn() -> String effects { E }> receive caller's row evidence.
	t.Run("p0_1d_list_of_closures_row_evidence", func(t *testing.T) {
		src := `module test.audit.p0_1d

pub effect Who {
    fn name() -> String
}

pub effect Srv {
    fn runAll<effects E>(fs: List<fn() -> String effects { E }>) -> String
        effects { E }
}

struct FixedWho { label: String }
impl Who for FixedWho {
    fn name(self) -> String { return self.label }
}

struct Runner {}
impl Srv for Runner {
    fn runAll<effects E>(self, fs: List<fn() -> String effects { E }>) -> String
        effects { E }
    {
        return with { Who: FixedWho { label: "INNER" } } {
            let mut out = ""
            for f in fs {
                out = f()
            }
            out
        }
    }
}

pub fn runList() -> String {
    return with { Who: FixedWho { label: "OUTER" }, Srv: Runner {} } {
        Srv.runAll([() => Who.name()])
    }
}
`
		rt := checkInlineRuntime(t, "p0_1d.sheer", src, sir.LayerWorkflow, false, Options{})
		got, trap := rt.EvalFunction(ctx, "test.audit.p0_1d", "runList", nil, nil)
		if trap != nil || !EqualValues(got, StringVal("OUTER")) {
			t.Fatalf("runList() = (%v, %v), want \"OUTER\"", got, trap)
		}
	})

	// P0-2: Specialized `impl` dispatch via runtime TypeArgs (Mode B, `with`, generic interface, generic ctor).
	t.Run("p0_2_specialized_impl_dispatch", func(t *testing.T) {
		src := `module test.audit.p0_2

pub effect Who {
    fn tag() -> String
}

pub interface Show {
    fn show(self) -> String
}

pub struct Box<T> {
    pub v: T,
}

impl Who for Box<Int32> {
    fn tag(self) -> String { return "int" }
}

impl Who for Box<String> {
    fn tag(self) -> String { return "str" }
}

impl Show for Box<Int32> {
    fn show(self) -> String { return "show-int" }
}

impl Show for Box<String> {
    fn show(self) -> String { return "show-str" }
}

fn plain(w: Who) -> String
    effects { uses(w) }
{
    return w.tag()
}

fn render<T: Show>(x: T) -> String {
    return x.show()
}

fn makeBox<T>(v: T) -> Box<T> {
    return Box { v: v }
}

pub fn runAll() -> String {
    let a = plain(Box { v: "s" })
    let b = plain(Box { v: 1 })
    let c = render(Box { v: "s" })
    let d = render(Box { v: 1 })
    let e = plain(makeBox("hello"))
    let f = render(makeBox("hello"))
    return "${a}|${b}|${c}|${d}|${e}|${f}"
}
`
		rt := checkInlineRuntime(t, "p0_2.sheer", src, sir.LayerWorkflow, false, Options{})
		got, trap := rt.EvalFunction(ctx, "test.audit.p0_2", "runAll", nil, nil)
		if trap != nil || !EqualValues(got, StringVal("str|int|show-str|show-int|str|show-str")) {
			t.Fatalf("runAll() = (%v, %v), want \"str|int|show-str|show-int|str|show-str\"", got, trap)
		}
	})

	// P0-3: Concurrent 40x `spawn` reading module const inside `RunTests` must never falsely trap cyclic const.
	t.Run("p0_3_concurrent_40_spawns_const_in_run_tests", func(t *testing.T) {
		src := `module test.audit.p0_3

pub const BIG: List<Int32> = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]

@test
fn concurrentConstRead()
    effects { suspends }
{
    let total = task scope {
        let mut tasks: List<Task<Int32>> = List.new()
        for i in 0..<40 {
            let _ = i
            tasks.push(spawn {
                BIG[0] + BIG[9]
            })
        }
        let mut sum = 0
        for h in tasks {
            sum += h.await
        }
        sum
    }
    assert total == 440
}
`
		rt := checkInlineRuntime(t, "p0_3_test.sheer", src, sir.LayerWorkflow, true, Options{})
		for round := 0; round < 5; round++ {
			summary := rt.RunTests(ctx, "")
			if summary.Passed != 1 || summary.Failed != 0 {
				var msg string
				if len(summary.Results) > 0 && summary.Results[0].Trap != nil {
					msg = summary.Results[0].Trap.Error()
				}
				t.Fatalf("round %d: passed=%d failed=%d trap=%s", round, summary.Passed, summary.Failed, msg)
			}
		}
	})

	// P0-4 & P2-2: `@test` returning `Err` must fail; `Unit` fn discarding tail `Err` must return Unit and pass.
	t.Run("p0_4_and_p2_2_test_result_err_and_unit_tail", func(t *testing.T) {
		src := `module test.audit.p0_4

fn boom() -> Result<Unit, String> {
    return Err("failed")
}

@test
fn returnsErr() -> Result<Unit, String> {
    return Err("boom")
}

@test
fn returnsOk() -> Result<Unit, String> {
    return Ok(())
}

@test
fn unitDiscardsErr() {
    boom()
}
`
		rt := checkInlineRuntime(t, "p0_4_test.sheer", src, sir.LayerDomain, true, Options{})
		summary := rt.RunTests(ctx, "")
		if summary.Passed != 2 || summary.Failed != 1 {
			t.Fatalf("RunTests summary = (passed=%d, failed=%d), want (2, 1)", summary.Passed, summary.Failed)
		}
		for _, r := range summary.Results {
			switch r.Name {
			case "returnsErr":
				if r.Passed || r.Trap == nil || !strings.Contains(r.Trap.Message, "Err(boom)") {
					t.Fatalf("returnsErr = (passed=%v, trap=%v), want failure with Err(boom)", r.Passed, r.Trap)
				}
			case "returnsOk", "unitDiscardsErr":
				if !r.Passed {
					t.Fatalf("%s failed unexpectedly: %v", r.Name, r.Trap)
				}
			}
		}
	})

	// P1-1 & P1-2: Lazy `old(...)` short-circuiting and quantifier/match bound variables.
	t.Run("p1_1_and_p1_2_lazy_old_short_circuit_and_bound_vars", func(t *testing.T) {
		src := `module test.audit.p1_1_2

pub fn safeAvg(sum: Int32, n: Int32) -> Int32
    ensures n == 0 || old(sum / n) >= 0
{
    if n == 0 {
        return 0
    }
    return sum / n
}

pub fn bumpAll(mut xs: List<Int32>) -> Int32
    ensures xs.len() == old(xs.len())
    ensures forall i in 0..<xs.len() => xs[i] == old(xs[i]) + 1
{
    for i in 0..<xs.len() {
        xs[i] = xs[i] + 1
    }
    return xs.len()
}

pub fn bumpAllBroken(mut xs: List<Int32>) -> Int32
    ensures forall i in 0..<xs.len() => xs[i] == old(xs[i]) + 1
{
    if xs.len() > 0 {
        xs[0] = xs[0] + 2
    }
    return xs.len()
}

pub fn removeIfPresent(mut m: Map<String, Int32>, k: String) -> Result<String, String>
    ensures match result {
        Ok(key) => old(m.containsKey(key)) && !m.containsKey(key),
        Err(_) => !old(m.containsKey(k)),
    }
{
    if m.containsKey(k) {
        let _ = m.remove(k)
        return Ok(k)
    }
    return Err("missing")
}

pub fn runRemoveTest() -> Bool {
    let mut m: Map<String, Int32> = Map.new()
    m.insert(key: "a", value: 1)
    let r1 = removeIfPresent(m: mut m, k: "a")
    let r2 = removeIfPresent(m: mut m, k: "z")
    return match r1 {
        Ok(v) => v == "a",
        Err(_) => false,
    } && match r2 {
        Ok(_) => false,
        Err(_) => true,
    }
}
`
		rt := checkInlineRuntime(t, "p1_1_2.sheer", src, sir.LayerDomain, false, Options{})
		mod := "test.audit.p1_1_2"

		got, trap := rt.EvalFunction(ctx, mod, "safeAvg", []Value{Int32Val(10), Int32Val(0)}, nil)
		if trap != nil || !EqualValues(got, Int32Val(0)) {
			t.Fatalf("safeAvg(10, 0) = (%v, %v), want 0 without DivZero", got, trap)
		}

		got, trap = rt.EvalFunction(ctx, mod, "bumpAll", []Value{&ListVal{Elems: []Value{Int32Val(1), Int32Val(2), Int32Val(3)}}}, nil)
		if trap != nil || !EqualValues(got, Int32Val(3)) {
			t.Fatalf("bumpAll([1,2,3]) = (%v, %v), want 3", got, trap)
		}

		_, trap = rt.EvalFunction(ctx, mod, "bumpAllBroken", []Value{&ListVal{Elems: []Value{Int32Val(1), Int32Val(2)}}}, nil)
		assertTrapCode(t, trap, TrapContract)

		got, trap = rt.EvalFunction(ctx, mod, "runRemoveTest", nil, nil)
		if trap != nil || !EqualValues(got, TrueValue) {
			t.Fatalf("runRemoveTest() = (%v, %v), want true", got, trap)
		}
	})

	// P1-3: Lazy Int64 range iteration & quantifier short-circuiting without OOM.
	t.Run("p1_3_lazy_huge_int64_range", func(t *testing.T) {
		src := `module test.audit.p1_3

pub fn earlyExitHugeRange() -> Int64 {
    let limit: Int64 = 9000000000000000000
    for i in 0..<limit {
        if i == 5 {
            return i
        }
    }
    return -1
}

pub fn existsHugeRange() -> Bool {
    let limit: Int64 = 9000000000000000000
    return exists i in 0..<limit => i == 3
}

pub fn unboundedHugeRange() -> Int64 {
    let limit: Int64 = 9000000000000000000
    let mut c: Int64 = 0
    for i in 0..<limit {
        c = i
    }
    return c
}
`
		rt := checkInlineRuntime(t, "p1_3.sheer", src, sir.LayerDomain, false, Options{StepLimit: 500})
		mod := "test.audit.p1_3"

		start := time.Now()
		got, trap := rt.EvalFunction(ctx, mod, "earlyExitHugeRange", nil, nil)
		if trap != nil || !EqualValues(got, Int64Val(5)) {
			t.Fatalf("earlyExitHugeRange() = (%v, %v), want 5", got, trap)
		}
		if elapsed := time.Since(start); elapsed > 200*time.Millisecond {
			t.Fatalf("earlyExitHugeRange took %v, expected fast lazy iteration", elapsed)
		}

		got, trap = rt.EvalFunction(ctx, mod, "existsHugeRange", nil, nil)
		if trap != nil || !EqualValues(got, TrueValue) {
			t.Fatalf("existsHugeRange() = (%v, %v), want true", got, trap)
		}

		_, trap = rt.EvalFunction(ctx, mod, "unboundedHugeRange", nil, nil)
		assertTrapCode(t, trap, TrapStepLimit)
	})

	// P1-4: Test-only `impl` visibility inside production generic functions during RunTests.
	t.Run("p1_4_test_only_impl_inside_prod_generic", func(t *testing.T) {
		inputs := []*sir.FileInput{
			{
				RelPath: "src/domain/prod.sheer",
				Layer:   sir.LayerDomain,
				Source: `module app.prod

pub interface Show {
    fn show(self) -> String
}

pub fn render<T: Show>(x: T) -> String {
    return x.show()
}
`,
			},
			{
				RelPath:    "src/domain/prod_test.sheer",
				Layer:      sir.LayerDomain,
				IsTestFile: true,
				Source: `module app.prod_test

import app.prod.{Show, render}

struct TestItem {
    name: String,
}

impl Show for TestItem {
    fn show(self) -> String {
        return "test:${self.name}"
    }
}

@test
fn callProdGenericWithTestImpl() {
    let s = render(TestItem { name: "ok" })
    assert s == "test:ok"
}
`,
			},
		}
		prog := sir.CheckFiles(nil, inputs, sir.CheckOptions{})
		if cst.HasErrors(prog.Diagnostics) {
			t.Fatalf("unexpected SIR diagnostics: %v", prog.Diagnostics)
		}
		rt, err := New(prog, Options{})
		if err != nil {
			t.Fatalf("interp.New failed: %v", err)
		}
		summary := rt.RunTests(ctx, "")
		if summary.Passed != 1 || summary.Failed != 0 {
			var msg string
			if len(summary.Results) > 0 && summary.Results[0].Trap != nil {
				msg = summary.Results[0].Trap.Error()
			}
			t.Fatalf("RunTests failed: passed=%d failed=%d trap=%s", summary.Passed, summary.Failed, msg)
		}
	})

	// P1-5: Local variable priority over multi-segment module paths (`a.b.c`).
	t.Run("p1_5_local_var_priority_over_multi_segment_module", func(t *testing.T) {
		inputs := []*sir.FileInput{
			{
				RelPath: "src/domain/ab.sheer",
				Layer:   sir.LayerDomain,
				Source: `module a.b

pub const c: Int32 = 999
`,
			},
			{
				RelPath: "src/domain/caller.sheer",
				Layer:   sir.LayerDomain,
				Source: `module app.caller

pub struct Inner {
    pub c: Int32,
}

pub struct Outer {
    pub b: Inner,
}

pub fn readLocal() -> Int32 {
    let a = Outer { b: Inner { c: 42 } }
    return a.b.c
}
`,
			},
		}
		prog := sir.CheckFiles(nil, inputs, sir.CheckOptions{})
		if cst.HasErrors(prog.Diagnostics) {
			t.Fatalf("unexpected SIR diagnostics: %v", prog.Diagnostics)
		}
		rt, err := New(prog, Options{})
		if err != nil {
			t.Fatalf("interp.New failed: %v", err)
		}
		got, trap := rt.EvalFunction(ctx, "app.caller", "readLocal", nil, nil)
		if trap != nil || !EqualValues(got, Int32Val(42)) {
			t.Fatalf("readLocal() = (%v, %v), want 42 (not module a.b.c == 999)", got, trap)
		}
	})

	// P1-7: Derived structural `Ord` comparisons on Struct, Enum, Bool, refined type, Option, Result, List.
	t.Run("p1_7_derived_structural_ord", func(t *testing.T) {
		src := `module test.audit.p1_7

pub struct Pair {
    pub a: Int32,
    pub b: String,
}

pub enum Rank {
    Low,
    Mid(Int32),
    High,
}

pub type Score(Int32) where value >= 0

fn lt<T: Ord>(x: T, y: T) -> Bool {
    return x < y
}

fn le<T: Ord>(x: T, y: T) -> Bool {
    return x <= y
}

pub fn checkOrd() -> Result<Bool, String> {
    let okBool = lt(x: false, y: true) && !lt(x: true, y: false) && le(x: true, y: true)
    let okStruct = lt(x: Pair { a: 1, b: "z" }, y: Pair { a: 2, b: "a" }) &&
        lt(x: Pair { a: 1, b: "a" }, y: Pair { a: 1, b: "b" }) &&
        !lt(x: Pair { a: 1, b: "b" }, y: Pair { a: 1, b: "b" })
    let okEnum = lt(x: Rank.Low, y: Rank.Mid(1)) &&
        lt(x: Rank.Mid(1), y: Rank.Mid(2)) &&
        lt(x: Rank.Mid(99), y: Rank.High)
    let s1 = Score.from(10)?
    let s2 = Score.from(20)?
    let okRefined = lt(x: s1, y: s2) && !lt(x: s2, y: s1)
    let l1: List<Int32> = [1, 2]
    let l2: List<Int32> = [1, 3]
    let l3: List<Int32> = [1]
    let l4: List<Int32> = [1, 0]
    let okList = lt(x: l1, y: l2) && lt(x: l3, y: l4)
    let o0: Option<Int32> = None
    let o1: Option<Int32> = Some(0)
    let o2: Option<Int32> = Some(1)
    let o3: Option<Int32> = Some(2)
    let okOpt = lt(x: o0, y: o1) && lt(x: o2, y: o3)
    let nan = 0.0 / 0.0
    let okNan = !(nan < 1.0) && !(nan <= 1.0) && !(nan > 1.0) && !(nan >= 1.0)
    return Ok(okBool && okStruct && okEnum && okRefined && okList && okOpt && okNan)
}
`
		rt := checkInlineRuntime(t, "p1_7.sheer", src, sir.LayerDomain, false, Options{})
		got, trap := rt.EvalFunction(ctx, "test.audit.p1_7", "checkOrd", nil, nil)
		if trap != nil || !EqualValues(got, NewOk(TrueValue)) {
			t.Fatalf("checkOrd() = (%v, %v), want Ok(true)", got, trap)
		}
	})

	// P1-8: `exprMentionsIdent` skips post-loop invariant check when loop var is inside closure or interpolation.
	t.Run("p1_8_for_invariant_closure_and_interpolation", func(t *testing.T) {
		src := `module test.audit.p1_8

pub fn sumPositive(items: List<Int32>) -> Int32 {
    let mut total = 0
    for item in items
        invariant (() => item > 0)()
        invariant "${item}" != ""
        invariant total >= 0
    {
        total += item
    }
    return total
}
`
		rt := checkInlineRuntime(t, "p1_8.sheer", src, sir.LayerDomain, false, Options{})
		got, trap := rt.EvalFunction(ctx, "test.audit.p1_8", "sumPositive", []Value{&ListVal{Elems: []Value{Int32Val(3), Int32Val(4)}}}, nil)
		if trap != nil || !EqualValues(got, Int32Val(7)) {
			t.Fatalf("sumPositive([3,4]) = (%v, %v), want 7", got, trap)
		}
	})

	// P2-4 & P2-7: `Runtime.EvalMethod` for actors/values + `List.withCapacity` upper bound cap.
	t.Run("p2_4_eval_method_and_p2_7_list_capacity_cap", func(t *testing.T) {
		src := `module test.audit.p2_4_7

pub actor Counter(start: Int32) {
    state n: Int32 = start

    @exclusive
    pub fn add(self, delta: Int32) -> Int32 {
        self.n += delta
        return self.n
    }

    pub fn addTwice(self, delta: Int32) -> Int32
        effects { stateful }
    {
        let _ = self.add(delta)
        return self.add(delta)
    }
}

pub struct Vec2 {
    pub x: Int32,
    pub y: Int32,
}

pub fn norm1(self: Vec2) -> Int32 {
    return self.x + self.y
}

pub fn makeCounter(s: Int32) -> Counter {
    return Counter(s)
}

pub fn hugeCap() -> List<Int32> {
    return List.withCapacity(20000000)
}
`
		rt := checkInlineRuntime(t, "p2_4_7.sheer", src, sir.LayerWorkflow, false, Options{})
		mod := "test.audit.p2_4_7"

		c, trap := rt.EvalFunction(ctx, mod, "makeCounter", []Value{Int32Val(10)}, nil)
		if trap != nil {
			t.Fatalf("makeCounter trap: %v", trap)
		}
		v1, trap := rt.EvalMethod(ctx, c, mod, "add", []Value{Int32Val(5)}, nil)
		if trap != nil || !EqualValues(v1, Int32Val(15)) {
			t.Fatalf("EvalMethod(add) = (%v, %v), want 15", v1, trap)
		}
		v2, trap := rt.EvalMethod(ctx, c, mod, "addTwice", []Value{Int32Val(3)}, nil)
		if trap != nil || !EqualValues(v2, Int32Val(21)) {
			t.Fatalf("EvalMethod(addTwice) = (%v, %v), want 21", v2, trap)
		}
		vec := &StructVal{
			Module: mod,
			Name:   "Vec2",
			Fields: []NamedField{{Name: "x", Val: Int32Val(4)}, {Name: "y", Val: Int32Val(9)}},
		}
		v3, trap := rt.EvalMethod(ctx, vec, mod, "norm1", nil, nil)
		if trap != nil || !EqualValues(v3, Int32Val(13)) {
			t.Fatalf("EvalMethod(norm1) = (%v, %v), want 13", v3, trap)
		}

		_, trap = rt.EvalFunction(ctx, mod, "hugeCap", nil, nil)
		assertTrapCode(t, trap, TrapBounds)
	})
}

func TestInterpPhase3ReAuditFixes(t *testing.T) {
	ctx := context.Background()

	// 1. P0-A (direct return): closure returned from `<effects E>` function called outside `with`,
	//    then invoked inside `with { Who: CALL }`.
	t.Run("p0_a_returned_closure_direct", func(t *testing.T) {
		src := `module test.reaudit.p0_a_direct

pub effect Who {
    fn name() -> String
}

struct W {
    label: String,
}

impl Who for W {
    fn name(self) -> String {
        return self.label
    }
}

fn wrap<effects E>(op: fn() -> String effects { E }) -> (fn() -> String effects { E }) {
    return () => op()
}

pub fn run() -> String {
    let w = wrap(() => Who.name())
    return with { Who: W { label: "CALL" } } {
        w()
    }
}
`
		rt := checkInlineRuntime(t, "p0_a_direct.sheer", src, sir.LayerWorkflow, false, Options{})
		got, trap := rt.EvalFunction(ctx, "test.reaudit.p0_a_direct", "run", nil, nil)
		if trap != nil || !EqualValues(got, StringVal("CALL")) {
			t.Fatalf("run() = (%v, %v), want \"CALL\"", got, trap)
		}
	})

	// 2. P0-A (Option & List return with outer WRAP vs call-site CALL, plus concrete+row closure).
	t.Run("p0_a_returned_closure_option_and_list_call_site_wins", func(t *testing.T) {
		src := `module test.reaudit.p0_a_containers

pub effect Who {
    fn name() -> String
}

struct W {
    label: String,
}

impl Who for W {
    fn name(self) -> String {
        return self.label
    }
}

fn wrap<effects E>(op: fn() -> String effects { E }) -> (fn() -> String effects { E }) {
    return () => op()
}

fn wrapBoth<effects E>(op: fn() -> String effects { E }) -> (fn() -> String effects { Who, E }) {
    return () => {
        let a = Who.name()
        let b = op()
        "${a}|${b}"
    }
}

pub fn runOption() -> String {
    let opt = with { Who: W { label: "WRAP" } } {
        Some(wrap(() => Who.name()))
    }
    return match opt {
        Some(w) => with { Who: W { label: "CALL" } } { w() },
        None => "NONE",
    }
}

pub fn runList() -> String {
    let fs = with { Who: W { label: "WRAP" } } {
        [wrap(() => Who.name())]
    }
    return with { Who: W { label: "CALL" } } {
        let mut out = ""
        for w in fs {
            out = w()
        }
        out
    }
}

pub fn runBoth() -> String {
    let w = with { Who: W { label: "WRAP" } } {
        wrapBoth(() => Who.name())
    }
    return with { Who: W { label: "CALL" } } {
        w()
    }
}
`
		rt := checkInlineRuntime(t, "p0_a_containers.sheer", src, sir.LayerWorkflow, false, Options{})
		for _, tc := range []struct {
			fn   string
			want string
		}{
			{"runOption", "CALL"},
			{"runList", "CALL"},
			{"runBoth", "CALL|CALL"},
		} {
			got, trap := rt.EvalFunction(ctx, "test.reaudit.p0_a_containers", tc.fn, nil, nil)
			if trap != nil || !EqualValues(got, StringVal(tc.want)) {
				t.Fatalf("%s() = (%v, %v), want %q", tc.fn, got, trap, tc.want)
			}
		}
	})

	// 3. P0-A (passed to another generic fn `<effects F>`).
	t.Run("p0_a_passed_to_another_generic_fn", func(t *testing.T) {
		src := `module test.reaudit.p0_a_apply

pub effect Who {
    fn name() -> String
}

struct W {
    label: String,
}

impl Who for W {
    fn name(self) -> String {
        return self.label
    }
}

fn wrap<effects E>(op: fn() -> String effects { E }) -> (fn() -> String effects { E }) {
    return () => op()
}

fn apply<effects F>(g: fn() -> String effects { F }) -> String
    effects { F }
{
    return g()
}

pub fn run() -> String {
    let w = wrap(() => Who.name())
    return with { Who: W { label: "CALL" } } {
        apply(w)
    }
}
`
		rt := checkInlineRuntime(t, "p0_a_apply.sheer", src, sir.LayerWorkflow, false, Options{})
		got, trap := rt.EvalFunction(ctx, "test.reaudit.p0_a_apply", "run", nil, nil)
		if trap != nil || !EqualValues(got, StringVal("CALL")) {
			t.Fatalf("run() = (%v, %v), want \"CALL\"", got, trap)
		}
	})

	// 4. P0-A (higher-order callback `(cb) => with { Who: K } { cb() }`).
	t.Run("p0_a_higher_order_callback", func(t *testing.T) {
		src := `module test.reaudit.p0_a_ho

pub effect Who {
    fn name() -> String
}

struct W {
    label: String,
}

impl Who for W {
    fn name(self) -> String {
        return self.label
    }
}

fn ho<effects E>(
    f: fn(fn() -> String effects { Who, E }) -> String effects { E },
    op: fn() -> String effects { E },
) -> String
    effects { E }
{
    return f(() => op())
}

fn hoNoOuterWho<effects E>(
    f: fn(fn() -> String effects { Who, E }) -> String effects { E },
    op: fn() -> String effects { Who, E },
) -> String
    effects { E }
{
    return f(() => op())
}

pub fn runHo() -> String {
    return with { Who: W { label: "OUTER" } } {
        ho(
            f: (cb) => @why("callback intentionally supplies inner Who handler") with { Who: W { label: "K" } } { cb() },
            op: () => Who.name(),
        )
    }
}

pub fn runHoNoOuterWho() -> String {
    return hoNoOuterWho(
        f: (cb) => with { Who: W { label: "K" } } { cb() },
        op: () => Who.name(),
    )
}
`
		rt := checkInlineRuntime(t, "p0_a_ho.sheer", src, sir.LayerWorkflow, false, Options{})
		got, trap := rt.EvalFunction(ctx, "test.reaudit.p0_a_ho", "runHo", nil, nil)
		if trap != nil || !EqualValues(got, StringVal("K")) {
			t.Fatalf("runHo() = (%v, %v), want \"K\"", got, trap)
		}
		got, trap = rt.EvalFunction(ctx, "test.reaudit.p0_a_ho", "runHoNoOuterWho", nil, nil)
		if trap != nil || !EqualValues(got, StringVal("K")) {
			t.Fatalf("runHoNoOuterWho() = (%v, %v), want \"K\"", got, trap)
		}
	})

	// 5. P0-A (regression guard: concrete `G` + row `E` -> `G1|OUTER`, plus `hijack` -> `OUTER`).
	t.Run("p0_a_regression_g_outer_and_hijack", func(t *testing.T) {
		src := `module test.reaudit.p0_a_guard

pub effect Who {
    fn name() -> String
}

pub effect G {
    fn name() -> String
}

struct W { label: String }
impl Who for W {
    fn name(self) -> String { return self.label }
}

struct GImpl { label: String }
impl G for GImpl {
    fn name(self) -> String { return self.label }
}

fn f<effects E>(op: fn() -> String effects { E }) -> String
    effects { E }
{
    let local = () => {
        let g = G.name()
        let o = op()
        "${g}|${o}"
    }
    return with { G: GImpl { label: "G1" }, Who: W { label: "INNER" } } {
        local()
    }
}

fn hijack<effects E>(op: fn() -> String effects { E }) -> String
    effects { E }
{
    return with { Who: W { label: "INNER" } } {
        op()
    }
}

pub fn runGOuter() -> String {
    return with { Who: W { label: "OUTER" } } {
        f(() => Who.name())
    }
}

pub fn runHijack() -> String {
    return with { Who: W { label: "OUTER" } } {
        hijack(() => Who.name())
    }
}
`
		rt := checkInlineRuntime(t, "p0_a_guard.sheer", src, sir.LayerWorkflow, false, Options{})
		got, trap := rt.EvalFunction(ctx, "test.reaudit.p0_a_guard", "runGOuter", nil, nil)
		if trap != nil || !EqualValues(got, StringVal("G1|OUTER")) {
			t.Fatalf("runGOuter() = (%v, %v), want \"G1|OUTER\"", got, trap)
		}
		got, trap = rt.EvalFunction(ctx, "test.reaudit.p0_a_guard", "runHijack", nil, nil)
		if trap != nil || !EqualValues(got, StringVal("OUTER")) {
			t.Fatalf("runHijack() = (%v, %v), want \"OUTER\"", got, trap)
		}
	})

	// 6. P1-B (`?` on Result<Int32, String> inside `-> Result<Bool, String>`):
	//    .show(), generic render<T: Show>(b()), and `with { Who: b() }` ALL dispatch to Result<Bool, String>.
	t.Run("p1_b_try_result_type_args", func(t *testing.T) {
		src := `module test.reaudit.p1_b_result

pub interface Show {
    fn show(self) -> String
}

pub effect Who {
    fn name() -> String
}

impl Show for Result<Int32, String> {
    fn show(self) -> String { return "res-i32" }
}

impl Show for Result<Bool, String> {
    fn show(self) -> String { return "res-bool" }
}

impl Who for Result<Int32, String> {
    fn name(self) -> String { return "eff-i32" }
}

impl Who for Result<Bool, String> {
    fn name(self) -> String { return "eff-bool" }
}

fn a() -> Result<Int32, String> {
    return Err("boom")
}

fn b() -> Result<Bool, String> {
    let x = a()?
    return Ok(x > 0)
}

fn render<T: Show>(x: T) -> String {
    return x.show()
}

pub fn runAll() -> String {
    let direct = b().show()
    let generic = render(b())
    let eff = with { Who: b() } { Who.name() }
    return "${direct}|${generic}|${eff}"
}
`
		rt := checkInlineRuntime(t, "p1_b_result.sheer", src, sir.LayerWorkflow, false, Options{})
		got, trap := rt.EvalFunction(ctx, "test.reaudit.p1_b_result", "runAll", nil, nil)
		if trap != nil || !EqualValues(got, StringVal("res-bool|res-bool|eff-bool")) {
			t.Fatalf("runAll() = (%v, %v), want \"res-bool|res-bool|eff-bool\"", got, trap)
		}
	})

	// 7. P1-B (`?` on Option<Int32> inside `-> Option<Bool>`).
	t.Run("p1_b_try_option_type_args", func(t *testing.T) {
		src := `module test.reaudit.p1_b_option

pub interface Show {
    fn show(self) -> String
}

impl Show for Option<Int32> {
    fn show(self) -> String { return "opt-i32" }
}

impl Show for Option<Bool> {
    fn show(self) -> String { return "opt-bool" }
}

fn optA() -> Option<Int32> {
    return None
}

fn optB() -> Option<Bool> {
    let x = optA()?
    return Some(x > 0)
}

fn render<T: Show>(x: T) -> String {
    return x.show()
}

pub fn runAll() -> String {
    let direct = optB().show()
    let generic = render(optB())
    return "${direct}|${generic}"
}
`
		rt := checkInlineRuntime(t, "p1_b_option.sheer", src, sir.LayerDomain, false, Options{})
		got, trap := rt.EvalFunction(ctx, "test.reaudit.p1_b_option", "runAll", nil, nil)
		if trap != nil || !EqualValues(got, StringVal("opt-bool|opt-bool")) {
			t.Fatalf("runAll() = (%v, %v), want \"opt-bool|opt-bool\"", got, trap)
		}
	})

	// 8. P1-B (`let f: fn() -> Option<Int32> = nothing`): generic fn value captures TypeEnv.
	t.Run("p1_b_generic_fn_value_type_args", func(t *testing.T) {
		src := `module test.reaudit.p1_b_fnval

pub interface Show {
    fn show(self) -> String
}

impl Show for Option<Int32> {
    fn show(self) -> String { return "opt-i32" }
}

impl Show for Option<Bool> {
    fn show(self) -> String { return "opt-bool" }
}

fn nothing<T>() -> Option<T> {
    return None
}

fn render<T: Show>(x: T) -> String {
    return x.show()
}

pub fn runAll() -> String {
    let f: fn() -> Option<Int32> = nothing
    let direct = f().show()
    let generic = render(f())
    return "${direct}|${generic}"
}
`
		rt := checkInlineRuntime(t, "p1_b_fnval.sheer", src, sir.LayerDomain, false, Options{})
		got, trap := rt.EvalFunction(ctx, "test.reaudit.p1_b_fnval", "runAll", nil, nil)
		if trap != nil || !EqualValues(got, StringVal("opt-i32|opt-i32")) {
			t.Fatalf("runAll() = (%v, %v), want \"opt-i32|opt-i32\"", got, trap)
		}
	})

	// 9. P2 (`for` loop invariant containing `with` referencing the loop variable).
	t.Run("p2_for_invariant_with_expr", func(t *testing.T) {
		src := `module test.reaudit.p2_for_with

pub effect Check {
    fn isPos(n: Int32) -> Bool
}

struct PosCheck {}

impl Check for PosCheck {
    fn isPos(self, n: Int32) -> Bool {
        return n >= 1
    }
}

pub fn sumChecked() -> Int32 {
    let mut acc = 0
    for x in [1, 2, 3]
        invariant with { Check: PosCheck {} } { Check.isPos(x) }
        invariant acc >= 0
    {
        acc += x
    }
    return acc
}
`
		rt := checkInlineRuntime(t, "p2_for_with.sheer", src, sir.LayerWorkflow, false, Options{})
		got, trap := rt.EvalFunction(ctx, "test.reaudit.p2_for_with", "sumChecked", nil, nil)
		if trap != nil || !EqualValues(got, Int32Val(6)) {
			t.Fatalf("sumChecked() = (%v, %v), want 6", got, trap)
		}
	})
}

func TestInterpPhase3P0APrimeSymbolicRowEvidence(t *testing.T) {
	ctx := context.Background()

	// 1. Opus P0-A' headline counterexample: `logged` + `quiet` -> "silent:audit".
	t.Run("1_logged_and_quiet", func(t *testing.T) {
		src := `module test.p0aprime.logged_quiet

pub effect Log {
    fn tag() -> String
}

struct TagLog {
    label: String,
}

impl Log for TagLog {
    fn tag(self) -> String {
        return self.label
    }
}

fn logged<effects E>(op: fn() -> String effects { E }) -> (fn() -> String effects { Log, E }) {
    return () => {
        let a = Log.tag()
        let b = op()
        "${a}:${b}"
    }
}

fn quiet<effects E>(op: fn() -> String effects { E }) -> String
    effects { E }
{
    let f = logged(op)
    return with { Log: TagLog { label: "silent" } } {
        f()
    }
}

pub fn run() -> String {
    return with { Log: TagLog { label: "audit" } } {
        quiet(() => Log.tag())
    }
}
`
		rt := checkInlineRuntime(t, "p0ap_logged_quiet.sheer", src, sir.LayerWorkflow, false, Options{})
		got, trap := rt.EvalFunction(ctx, "test.p0aprime.logged_quiet", "run", nil, nil)
		if trap != nil || !EqualValues(got, StringVal("silent:audit")) {
			t.Fatalf("run() = (%v, %v), want \"silent:audit\"", got, trap)
		}
	})

	// 2. `w = wrapBoth(op); with INNER { w() }` inside `outer<effects E>` -> "INNER|OUTER".
	t.Run("2_wrapBoth_direct_in_outer", func(t *testing.T) {
		src := `module test.p0aprime.wrap_both_direct

pub effect Who {
    fn name() -> String
}

struct W { label: String }
impl Who for W {
    fn name(self) -> String { return self.label }
}

fn wrapBoth<effects E>(op: fn() -> String effects { E }) -> (fn() -> String effects { Who, E }) {
    return () => {
        let a = Who.name()
        let b = op()
        "${a}|${b}"
    }
}

fn outer<effects E>(op: fn() -> String effects { E }) -> String
    effects { E }
{
    let w = wrapBoth(op)
    return with { Who: W { label: "INNER" } } {
        w()
    }
}

pub fn run() -> String {
    return with { Who: W { label: "OUTER" } } {
        outer(() => Who.name())
    }
}
`
		rt := checkInlineRuntime(t, "p0ap_wrap_both_direct.sheer", src, sir.LayerWorkflow, false, Options{})
		got, trap := rt.EvalFunction(ctx, "test.p0aprime.wrap_both_direct", "run", nil, nil)
		if trap != nil || !EqualValues(got, StringVal("INNER|OUTER")) {
			t.Fatalf("run() = (%v, %v), want \"INNER|OUTER\"", got, trap)
		}
	})

	// 3. `w = wrapBoth(op); with INNER { apply(w) }` inside `outer<effects E>` -> "INNER|OUTER".
	t.Run("3_wrapBoth_via_apply_in_outer", func(t *testing.T) {
		src := `module test.p0aprime.wrap_both_apply

pub effect Who {
    fn name() -> String
}

struct W { label: String }
impl Who for W {
    fn name(self) -> String { return self.label }
}

fn wrapBoth<effects E>(op: fn() -> String effects { E }) -> (fn() -> String effects { Who, E }) {
    return () => {
        let a = Who.name()
        let b = op()
        "${a}|${b}"
    }
}

fn apply<effects F>(x: fn() -> String effects { F }) -> String
    effects { F }
{
    return x()
}

fn outer<effects E>(op: fn() -> String effects { E }) -> String
    effects { E }
{
    let w = wrapBoth(op)
    return with { Who: W { label: "INNER" } } {
        apply(w)
    }
}

pub fn run() -> String {
    return with { Who: W { label: "OUTER" } } {
        outer(() => Who.name())
    }
}
`
		rt := checkInlineRuntime(t, "p0ap_wrap_both_apply.sheer", src, sir.LayerWorkflow, false, Options{})
		got, trap := rt.EvalFunction(ctx, "test.p0aprime.wrap_both_apply", "run", nil, nil)
		if trap != nil || !EqualValues(got, StringVal("INNER|OUTER")) {
			t.Fatalf("run() = (%v, %v), want \"INNER|OUTER\"", got, trap)
		}
	})

	// 4. `let g = applyBoth; with INNER { g(op) }` inside `outer<effects E>` -> "INNER|OUTER".
	t.Run("4_fn_value_applyBoth_in_outer", func(t *testing.T) {
		src := `module test.p0aprime.fnval_apply_both

pub effect Who {
    fn name() -> String
}

struct W { label: String }
impl Who for W {
    fn name(self) -> String { return self.label }
}

fn applyBoth<effects E>(op: fn() -> String effects { E }) -> String
    effects { Who, E }
{
    let a = Who.name()
    let b = op()
    return "${a}|${b}"
}

fn outer<effects E>(op: fn() -> String effects { E }) -> String
    effects { E }
{
    let g = applyBoth
    return with { Who: W { label: "INNER" } } {
        g(op)
    }
}

pub fn run() -> String {
    return with { Who: W { label: "OUTER" } } {
        outer(() => Who.name())
    }
}
`
		rt := checkInlineRuntime(t, "p0ap_fnval_apply_both.sheer", src, sir.LayerWorkflow, false, Options{})
		got, trap := rt.EvalFunction(ctx, "test.p0aprime.fnval_apply_both", "run", nil, nil)
		if trap != nil || !EqualValues(got, StringVal("INNER|OUTER")) {
			t.Fatalf("run() = (%v, %v), want \"INNER|OUTER\"", got, trap)
		}
	})

	// 5. `w = compose<E, F>(a: op, b: () => Who.name()); with INNER { w() }` inside `outer<effects E>` -> "OUTER|INNER".
	t.Run("5_compose_two_row_vars_in_outer", func(t *testing.T) {
		src := `module test.p0aprime.compose_two_rows

pub effect Who {
    fn name() -> String
}

struct W { label: String }
impl Who for W {
    fn name(self) -> String { return self.label }
}

fn compose<effects E, effects F>(
    a: fn() -> String effects { E },
    b: fn() -> String effects { F },
) -> (fn() -> String effects { E, F }) {
    return () => {
        let left = a()
        let right = b()
        "${left}|${right}"
    }
}

fn outer<effects E>(op: fn() -> String effects { E }) -> String
    effects { E }
{
    let w = compose(a: op, b: () => Who.name())
    return with { Who: W { label: "INNER" } } {
        w()
    }
}

pub fn run() -> String {
    return with { Who: W { label: "OUTER" } } {
        outer(() => Who.name())
    }
}
`
		rt := checkInlineRuntime(t, "p0ap_compose_two_rows.sheer", src, sir.LayerWorkflow, false, Options{})
		got, trap := rt.EvalFunction(ctx, "test.p0aprime.compose_two_rows", "run", nil, nil)
		if trap != nil || !EqualValues(got, StringVal("OUTER|INNER")) {
			t.Fatalf("run() = (%v, %v), want \"OUTER|INNER\"", got, trap)
		}
	})

	// 6. `mk` with `effects { E }` returning `{ Who, E }` closure, made under `WRAP`, called under `CALL` -> "CALL|CALL".
	t.Run("6_mk_with_effects_E_returning_closure", func(t *testing.T) {
		src := `module test.p0aprime.mk_effects_e

pub effect Who {
    fn name() -> String
}

struct W { label: String }
impl Who for W {
    fn name(self) -> String { return self.label }
}

fn mk<effects E>(op: fn() -> String effects { E }) -> (fn() -> String effects { Who, E })
    effects { E }
{
    let _ = op()
    return () => {
        let a = Who.name()
        let b = op()
        "${a}|${b}"
    }
}

pub fn run() -> String {
    let w = with { Who: W { label: "WRAP" } } {
        mk(() => Who.name())
    }
    return with { Who: W { label: "CALL" } } {
        w()
    }
}
`
		rt := checkInlineRuntime(t, "p0ap_mk_effects_e.sheer", src, sir.LayerWorkflow, false, Options{})
		got, trap := rt.EvalFunction(ctx, "test.p0aprime.mk_effects_e", "run", nil, nil)
		if trap != nil || !EqualValues(got, StringVal("CALL|CALL")) {
			t.Fatalf("run() = (%v, %v), want \"CALL|CALL\"", got, trap)
		}
	})

	// 7. `doubleWrap` (2-level pure wrapper returning closure) -> "CALL",
	//    plus local closure using both concrete `Who` and opaque `E` -> "INNER|OUTER".
	t.Run("7_doubleWrap_and_local_both", func(t *testing.T) {
		src := `module test.p0aprime.double_wrap

pub effect Who {
    fn name() -> String
}

struct W { label: String }
impl Who for W {
    fn name(self) -> String { return self.label }
}

fn wrap<effects E>(op: fn() -> String effects { E }) -> (fn() -> String effects { E }) {
    return () => op()
}

fn doubleWrap<effects E>(op: fn() -> String effects { E }) -> (fn() -> String effects { E }) {
    return wrap(op)
}

fn localBoth<effects E>(op: fn() -> String effects { E }) -> String
    effects { E }
{
    let local = () => {
        let a = Who.name()
        let b = op()
        "${a}|${b}"
    }
    return with { Who: W { label: "INNER" } } {
        local()
    }
}

pub fn runDoubleWrap() -> String {
    let w = doubleWrap(() => Who.name())
    return with { Who: W { label: "CALL" } } {
        w()
    }
}

pub fn runDoubleWrapUnderWrap() -> String {
    let w = with { Who: W { label: "WRAP" } } {
        doubleWrap(() => Who.name())
    }
    return with { Who: W { label: "CALL" } } {
        w()
    }
}

pub fn runLocalBoth() -> String {
    return with { Who: W { label: "OUTER" } } {
        localBoth(() => Who.name())
    }
}
`
		rt := checkInlineRuntime(t, "p0ap_double_wrap.sheer", src, sir.LayerWorkflow, false, Options{})
		for _, tc := range []struct {
			fn   string
			want string
		}{
			{"runDoubleWrap", "CALL"},
			{"runDoubleWrapUnderWrap", "CALL"},
			{"runLocalBoth", "INNER|OUTER"},
		} {
			got, trap := rt.EvalFunction(ctx, "test.p0aprime.double_wrap", tc.fn, nil, nil)
			if trap != nil || !EqualValues(got, StringVal(tc.want)) {
				t.Fatalf("%s() = (%v, %v), want %q", tc.fn, got, trap, tc.want)
			}
		}
	})

	// 8. Dual-use generic fn (`effects { E }` AND returning closure mentioning `E`):
	//    - Invoking `f = logged(op)` inside `quiet2` under `with { Log: silent }` sees "silent:audit"
	//    - Invoking returned `f` outside `quiet2` under `with { Log: CALL }` sees "CALL:CALL"
	//    - `mk2` wrapping `wrap(op)` inside `() => Who.name() + "|" + inner()` sees "CALL|CALL"
	t.Run("8_dual_use_effects_E_and_escaping_closure", func(t *testing.T) {
		src := `module test.p0aprime.dual_use

pub effect Log {
    fn tag() -> String
}

struct TagLog { label: String }
impl Log for TagLog {
    fn tag(self) -> String { return self.label }
}

fn wrap<effects E>(op: fn() -> String effects { E }) -> (fn() -> String effects { E }) {
    return () => op()
}

fn logged<effects E>(op: fn() -> String effects { E }) -> (fn() -> String effects { Log, E }) {
    return () => {
        let a = Log.tag()
        let b = op()
        "${a}:${b}"
    }
}

fn quiet2<effects E>(op: fn() -> String effects { E }) -> (fn() -> String effects { Log, E })
    effects { E }
{
    let f = logged(op)
    let inside = with { Log: TagLog { label: "silent" } } {
        f()
    }
    return () => {
        let outside = f()
        "${inside}/${outside}"
    }
}

fn mk2<effects E>(op: fn() -> String effects { E }) -> (fn() -> String effects { Log, E })
    effects { E }
{
    let inner = wrap(op)
    return () => {
        let a = Log.tag()
        let b = inner()
        "${a}|${b}"
    }
}

pub fn runQuiet2() -> String {
    let g = with { Log: TagLog { label: "audit" } } {
        quiet2(() => Log.tag())
    }
    return with { Log: TagLog { label: "CALL" } } {
        g()
    }
}

pub fn runMk2() -> String {
    let w = with { Log: TagLog { label: "WRAP" } } {
        mk2(() => Log.tag())
    }
    return with { Log: TagLog { label: "CALL" } } {
        w()
    }
}
`
		rt := checkInlineRuntime(t, "p0ap_dual_use.sheer", src, sir.LayerWorkflow, false, Options{})
		got, trap := rt.EvalFunction(ctx, "test.p0aprime.dual_use", "runQuiet2", nil, nil)
		if trap != nil || !EqualValues(got, StringVal("silent:audit/CALL:CALL")) {
			t.Fatalf("runQuiet2() = (%v, %v), want \"silent:audit/CALL:CALL\"", got, trap)
		}
		got, trap = rt.EvalFunction(ctx, "test.p0aprime.dual_use", "runMk2", nil, nil)
		if trap != nil || !EqualValues(got, StringVal("CALL|CALL")) {
			t.Fatalf("runMk2() = (%v, %v), want \"CALL|CALL\"", got, trap)
		}
	})
}

func TestInterpPhase3SymbolicRowCalculusAllGroups(t *testing.T) {
	ctx := context.Background()

	const commonPrelude = `
pub effect Who {
    fn name() -> String
}
struct W { label: String }
impl Who for W {
    fn name(self) -> String { return self.label }
}
pub effect Tag {
    fn tag() -> String
}
struct T { label: String }
impl Tag for T {
    fn tag(self) -> String { return self.label }
}
fn apply<effects F>(x: fn() -> String effects { F }) -> String effects { F } { return x() }
fn applyE<effects E>(x: fn() -> String effects { E }) -> String effects { E } { return x() }
fn applyBothF<effects F>(x: fn() -> String effects { F }) -> String effects { Who, F } {
    let a = Who.name()
    let b = x()
    return "${a}|${b}"
}
fn wrap<effects E>(op: fn() -> String effects { E }) -> (fn() -> String effects { E }) { return () => op() }
fn wrapG<effects G>(op: fn() -> String effects { G }) -> (fn() -> String effects { G }) { return () => op() }
fn wrapBoth<effects E>(op: fn() -> String effects { E }) -> (fn() -> String effects { Who, E }) {
    return () => {
        let a = Who.name()
        let b = op()
        "${a}|${b}"
    }
}
`

	outer := func(body string) string {
		return `
fn outer<effects E>(op: fn() -> String effects { E }) -> String effects { E } {
` + body + `
}
pub fn run() -> String { return with { Who: W { label: "OUTER" } } { outer(() => Who.name()) } }
`
	}

	wrapCall := func(mk string) string {
		return mk + `
pub fn run() -> String {
    let w = with { Who: W { label: "WRAP" } } { mk(() => Who.name()) }
    return with { Who: W { label: "CALL" } } { w() }
}
`
	}

	cases := []struct {
		name string
		src  string
		want string
	}{
		// --- Group 1: Same-owner local closure escaping generic owner ---
		{
			name: "group1_local_same_owner_escape_under_wrap",
			src: wrapCall(`
fn mk<effects E>(op: fn() -> String effects { E }) -> (fn() -> String effects { E }) {
    let local = () => op()
    return () => local()
}`),
			want: "CALL",
		},
		{
			name: "group1_local_same_owner_escape_no_outer_handler",
			src: `
fn mk<effects E>(op: fn() -> String effects { E }) -> (fn() -> String effects { E }) {
    let local = () => op()
    return () => local()
}
pub fn run() -> String {
    let w = mk(() => Who.name())
    return with { Who: W { label: "CALL" } } { w() }
}`,
			want: "CALL",
		},
		{
			name: "group1_local_same_owner_escape_both",
			src: wrapCall(`
fn mk<effects E>(op: fn() -> String effects { E }) -> (fn() -> String effects { Who, E }) {
    let local = () => op()
    return () => {
        let a = Who.name()
        let b = local()
        "${a}|${b}"
    }
}`),
			want: "CALL|CALL",
		},
		{
			name: "group1_local_same_owner_local_both_and_inner_with",
			src: wrapCall(`
fn mk<effects E>(op: fn() -> String effects { E }) -> (fn() -> String effects { E }) {
    let local = () => {
        let a = Who.name()
        let b = op()
        "${a}|${b}"
    }
    return () => with { Who: W { label: "INNER" } } { local() }
}`),
			want: "INNER|CALL",
		},
		{
			name: "group1_local_effectful_mk_effects_E",
			src: wrapCall(`
fn mk<effects E>(op: fn() -> String effects { E }) -> (fn() -> String effects { E }) effects { E } {
    let local = () => op()
    let _ = local()
    return () => local()
}`),
			want: "CALL",
		},
		{
			name: "group1_local_same_owner_distinct_effect_tag",
			src: `
fn mk<effects E>(op: fn() -> String effects { E }) -> (fn() -> String effects { E }) {
    let local = () => op()
    return () => local()
}
pub fn run() -> String {
    let w = with { Tag: T { label: "TAG_WRAP" } } { mk(() => Tag.tag()) }
    return with { Tag: T { label: "TAG_CALL" } } { w() }
}`,
			want: "TAG_CALL",
		},

		// --- Group 2: Capture after escape (inner with + wrapBoth / wrap / op) ---
		{
			name: "group2_escape_inner_with_op",
			src: wrapCall(`
fn mk<effects E>(op: fn() -> String effects { E }) -> (fn() -> String effects { E }) {
    return () => with { Who: W { label: "INNER" } } { op() }
}`),
			want: "CALL",
		},
		{
			name: "group2_escape_inner_with_wrapBoth_outer",
			src: wrapCall(`
fn mk<effects E>(op: fn() -> String effects { E }) -> (fn() -> String effects { E }) {
    let i = wrapBoth(op)
    return () => with { Who: W { label: "INNER" } } { i() }
}`),
			want: "INNER|CALL",
		},
		{
			name: "group2_escape_inner_with_wrapBoth_inside",
			src: wrapCall(`
fn mk<effects E>(op: fn() -> String effects { E }) -> (fn() -> String effects { E }) {
    return () => {
        let i = wrapBoth(op)
        with { Who: W { label: "INNER" } } { i() }
    }
}`),
			want: "INNER|CALL",
		},
		{
			name: "group2_escape_inner_with_wrap_wrapBoth",
			src: wrapCall(`
fn mk<effects E>(op: fn() -> String effects { E }) -> (fn() -> String effects { E }) {
    let i = wrap(wrapBoth(op))
    return () => with { Who: W { label: "INNER" } } { i() }
}`),
			want: "INNER|CALL",
		},
		{
			name: "group2_escape_inner_with_wrap",
			src: wrapCall(`
fn mk<effects E>(op: fn() -> String effects { E }) -> (fn() -> String effects { E }) {
    let i = wrap(op)
    return () => with { Who: W { label: "INNER" } } { i() }
}`),
			want: "CALL",
		},
		{
			name: "group2_escape_inner_with_wrapBoth_distinct_effect_tag",
			src: `
fn mk<effects E>(op: fn() -> String effects { E }) -> (fn() -> String effects { E }) {
    let i = wrapBoth(op)
    return () => with { Who: W { label: "INNER" } } { i() }
}
pub fn run() -> String {
    let w = mk(() => Tag.tag())
    return with { Tag: T { label: "TAG_CALL" } } { w() }
}`,
			want: "INNER|TAG_CALL",
		},

		// --- Group 3: Mixed row { Who, E } on stack & dual-use ---
		{
			name: "group3_mixed_row_wrap_direct",
			src: outer(`let w = wrap(() => {
        let a = Who.name()
        let b = op()
        "${a}|${b}"
    })
    return with { Who: W { label: "INNER" } } { w() }`),
			want: "INNER|OUTER",
		},
		{
			name: "group3_mixed_row_wrap_in_closure_go",
			src: outer(`let go = () => {
        let w = wrap(() => {
            let a = Who.name()
            let b = op()
            "${a}|${b}"
        })
        with { Who: W { label: "INNER" } } { w() }
    }
    return go()`),
			want: "INNER|OUTER",
		},
		{
			name: "group3_mixed_row_go_no_outer_who_pure_op",
			src: `
fn outer<effects E>(op: fn() -> String effects { E }) -> String effects { E } {
    let go = () => {
        let w = wrap(() => {
            let a = Who.name()
            let b = op()
            "${a}|${b}"
        })
        with { Who: W { label: "INNER" } } { w() }
    }
    return go()
}
pub fn run() -> String { return outer(() => "pure") }`,
			want: "INNER|pure",
		},
		{
			name: "group3_mixed_row_dual_use",
			src: `
fn outer<effects E>(op: fn() -> String effects { E }) -> (fn() -> String effects { E }) effects { E } {
    let w = wrap(() => {
        let a = Who.name()
        let b = op()
        "${a}|${b}"
    })
    let r = with { Who: W { label: "INNER" } } { w() }
    return () => {
        let z = op()
        "${r}/${z}"
    }
}
pub fn run() -> String {
    let g = with { Who: W { label: "OUTER" } } { outer(() => Who.name()) }
    return with { Who: W { label: "CALL" } } { g() }
}`,
			want: "INNER|OUTER/CALL",
		},
		{
			name: "group3_mixed_row_dual_no_outer_named",
			src: `
fn outer<effects E>(op: fn() -> String effects { E }) -> (fn() -> String effects { E }) {
    let w = wrap(() => {
        let a = Who.name()
        let b = op()
        "${a}|${b}"
    })
    return () => with { Who: W { label: "INNER" } } { w() }
}
pub fn run() -> String {
    let g = outer(() => Who.name())
    return with { Who: W { label: "CALL" } } { g() }
}`,
			want: "INNER|CALL",
		},
		{
			name: "group3_mixed_row_go_distinct_effect_tag",
			src: `
fn outer<effects E>(op: fn() -> String effects { E }) -> String effects { E } {
    let go = () => {
        let w = wrap(() => {
            let a = Who.name()
            let b = op()
            "${a}|${b}"
        })
        with { Who: W { label: "INNER" } } { w() }
    }
    return go()
}
pub fn run() -> String { return with { Tag: T { label: "TAG_OUTER" } } { outer(() => Tag.tag()) } }`,
			want: "INNER|TAG_OUTER",
		},
		{
			name: "group3_go_wrap_concrete_only",
			src: `
fn outer<effects E>(op: fn() -> String effects { E }) -> String effects { E } {
    let _ = op()
    let go = () => {
        let w = wrap(() => Who.name())
        with { Who: W { label: "INNER" } } { w() }
    }
    return go()
}
pub fn run() -> String { return with { Who: W { label: "OUTER" } } { outer(() => Who.name()) } }`,
			want: "INNER",
		},
		{
			name: "group3_wrapBoth_in_closure_and_nested_wrap_apply",
			src: outer(`let go = () => {
        let w = wrapBoth(op)
        with { Who: W { label: "INNER" } } { w() }
    }
    let a = go()
    let w2 = wrap(wrapBoth(op))
    let b = with { Who: W { label: "INNER" } } { apply(w2) }
    return "${a}+${b}"`),
			want: "INNER|OUTER+INNER|OUTER",
		},

		// --- Group 4: mut parameter escape ---
		{
			name: "group4_mut_param_escape_who",
			src: `
fn store<effects E>(mut slot: fn() -> String effects { E }, op: fn() -> String effects { E }) -> String effects { E } {
    let r = op()
    slot = wrap(op)
    return r
}
pub fn run() -> String {
    let mut s = () => Who.name()
    let r = with { Who: W { label: "WRAP" } } { store(slot: mut s, op: () => Who.name()) }
    let c = with { Who: W { label: "CALL" } } { s() }
    return "${r}/${c}"
}`,
			want: "WRAP/CALL",
		},
		{
			name: "group4_mut_param_escape_distinct_effect_tag",
			src: `
fn store<effects E>(mut slot: fn() -> String effects { E }, op: fn() -> String effects { E }) -> String effects { E } {
    let r = op()
    slot = wrap(op)
    return r
}
pub fn run() -> String {
    let mut s = () => Tag.tag()
    let r = with { Tag: T { label: "TAG_WRAP" } } { store(slot: mut s, op: () => Tag.tag()) }
    let c = with { Tag: T { label: "TAG_CALL" } } { s() }
    return "${r}/${c}"
}`,
			want: "TAG_WRAP/TAG_CALL",
		},

		// --- Additional stress cases: FnRefs, recursion, currying, monomorphic & mixed HOFs ---
		{
			name: "stress_fnref_samename_op_passthrough",
			src: `
fn outer<effects E>(op: fn() -> String effects { E }) -> String effects { E } {
    let g = applyE
    return with { Who: W { label: "INNER" } } { g(op) }
}
pub fn run() -> String { return with { Who: W { label: "OUTER" } } { outer(() => Who.name()) } }`,
			want: "OUTER",
		},
		{
			name: "stress_recursion_multi_activation",
			src: `
fn rec<effects E>(op: fn() -> String effects { E }, n: Int32) -> String effects { E } {
    if n == 0 { return op() }
    let w = wrapBoth(op)
    return with { Who: W { label: "R${n}" } } { rec(op: w, n: n - 1) }
}
pub fn run() -> String { return with { Who: W { label: "OUTER" } } { rec(op: () => Who.name(), n: 2) } }`,
			want: "R1|R2|OUTER",
		},
		{
			name: "stress_curried_escape",
			src: `
fn mk<effects E>(op: fn() -> String effects { E }) -> (fn() -> (fn() -> String effects { E })) {
    return () => (() => op())
}
pub fn run() -> String {
    let w = with { Who: W { label: "WRAP" } } { mk(() => Who.name()) }
    let v = with { Who: W { label: "MID" } } { w() }
    return with { Who: W { label: "CALL" } } { v() }
}`,
			want: "CALL",
		},
		{
			name: "stress_mono_hof_and_generic_callback",
			src: `
fn callIt(f: fn() -> String effects { Who }) -> String effects { Who } {
    return @why("intentional inner handler") with { Who: W { label: "HOF" } } { f() }
}
fn host<effects E>(op: fn() -> String effects { E }, k: fn(fn() -> String effects { E }) -> String effects { E }) -> String effects { E } {
    return k(() => op())
}
fn k(g: fn() -> String effects { Who }) -> String effects { Who } { return callIt(g) }
pub fn run() -> String {
    let w = with { Who: W { label: "WRAP" } } { wrap(() => Who.name()) }
    let r1 = with { Who: W { label: "CALL" } } { callIt(w) }
    let r2 = with { Who: W { label: "CALL" } } { host(op: () => Who.name(), k: k) }
    return "${r1}|${r2}"
}`,
			want: "HOF|HOF",
		},
		{
			name: "stress_mixed_poly_and_mono_callback_inside_outer",
			src: `
fn host<effects F, effects G>(
    op: fn() -> String effects { F },
    k: fn(fn() -> String effects { F }) -> String effects { G },
) -> String effects { G } {
    return k(() => op())
}
fn outer<effects E>(op: fn() -> String effects { E }) -> String effects { E } {
    let wb = wrapBoth(op)
    return host(
        op: wb,
        k: (g: fn() -> String effects { Who, E }) => with { Who: W { label: "K" } } { g() },
    )
}
pub fn run() -> String {
    return with { Who: W { label: "OUTER" } } { outer(() => Who.name()) }
}`,
			want: "K|OUTER",
		},

		// --- Phase 3 Conditional Go: call-site rowRootsFor & widening sealing (i1..i8, j1..j3+) ---
		{
			name: "i1_same_frame_call_concrete_type",
			src: `
fn idWho(f: fn() -> String effects { Who }) -> (fn() -> String effects { Who }) {
    return f
}
fn host<effects E>(
    op: fn() -> String effects { E },
    k: fn(fn() -> String effects { E }) -> (fn() -> String effects { Who }),
) -> String effects { E } {
    let b = () => op()
    let c = k(b)
    return with { Who: W { label: "INNER" } } { c() }
}
pub fn run() -> String {
    return with { Who: W { label: "OUTER" } } { host(op: () => Who.name(), k: idWho) }
}`,
			want: "INNER",
		},
		{
			name: "i2_nested_closure_inside_concrete_call",
			src: `
fn idWho(f: fn() -> String effects { Who }) -> (fn() -> String effects { Who }) {
    return f
}
fn host<effects E>(
    op: fn() -> String effects { E },
    k: fn(fn() -> String effects { E }) -> (fn() -> String effects { Who }),
) -> String effects { E } {
    let b = () => {
        let d = () => op()
        return with { Who: W { label: "INNER2" } } { d() }
    }
    let c = k(b)
    return with { Who: W { label: "INNER1" } } { c() }
}
pub fn run() -> String {
    return with { Who: W { label: "OUTER" } } { host(op: () => Who.name(), k: idWho) }
}`,
			want: "INNER1",
		},
		{
			name: "i3_same_frame_poly_and_concrete_interleaved",
			src: `
fn idWho(f: fn() -> String effects { Who }) -> (fn() -> String effects { Who }) {
    return f
}
fn host<effects E>(
    op: fn() -> String effects { E },
    k: fn(fn() -> String effects { E }) -> (fn() -> String effects { Who }),
) -> String effects { E } {
    let b = () => op()
    let c = k(b)
    let r1 = with { Who: W { label: "INNER" } } { b() }
    let r2 = with { Who: W { label: "INNER" } } { c() }
    return "${r1}|${r2}"
}
pub fn run() -> String {
    return with { Who: W { label: "OUTER" } } { host(op: () => Who.name(), k: idWho) }
}`,
			want: "OUTER|INNER",
		},
		{
			name: "i5_concrete_closure_rewrapped_in_same_frame",
			src: `
fn idWho(f: fn() -> String effects { Who }) -> (fn() -> String effects { Who }) {
    return f
}
fn host<effects E>(
    op: fn() -> String effects { E },
    k: fn(fn() -> String effects { E }) -> (fn() -> String effects { Who }),
) -> String effects { E } {
    let b = () => op()
    let c = k(b)
    let c2 = () => c()
    return with { Who: W { label: "INNER" } } { c2() }
}
pub fn run() -> String {
    return with { Who: W { label: "OUTER" } } { host(op: () => Who.name(), k: idWho) }
}`,
			want: "INNER",
		},
		{
			name: "i6_fnref_through_concrete_callback",
			src: `
fn idWhoArg(f: fn(fn() -> String effects { Who }) -> String effects { Who }) -> (fn(fn() -> String effects { Who }) -> String effects { Who }) {
    return f
}
fn host<effects E>(
    op: fn() -> String effects { E },
    k: fn(fn(fn() -> String effects { E }) -> String effects { E }) -> (fn(fn() -> String effects { Who }) -> String effects { Who }),
) -> String effects { E } {
    let g: fn(fn() -> String effects { E }) -> String effects { E } = applyE
    let c = k(g)
    return with { Who: W { label: "INNER" } } { c(() => Who.name()) }
}
pub fn run() -> String {
    return with { Who: W { label: "OUTER" } } { host(op: () => Who.name(), k: idWhoArg) }
}`,
			want: "INNER",
		},
		{
			name: "i7_nested_row_var_partial_concrete_call",
			src: `
fn idMixed<effects E>(f: fn() -> String effects { Who, E }) -> (fn() -> String effects { Who, E }) {
    return f
}
fn inner<effects F, effects E>(
    op: fn() -> String effects { F },
    k: fn(fn() -> String effects { F }) -> (fn() -> String effects { Who, E }),
) -> String effects { E } {
    let b = () => op()
    let c = k(b)
    return with { Who: W { label: "INNER" } } { c() }
}
fn outer<effects E>(op: fn() -> String effects { E }) -> String effects { E } {
    let wb = wrapBoth(op)
    return inner(
        op: wb,
        k: (g: fn() -> String effects { Who, E }) => idMixed(g),
    )
}
pub fn run() -> String {
    return with { Who: W { label: "OUTER" } } { outer(() => Who.name()) }
}`,
			want: "INNER|OUTER",
		},
		{
			name: "i8_curried_concrete_call_rebinds_each_stage",
			src: `
fn idCurried(f: fn() -> (fn() -> String effects { Who }) effects { Who }) -> (fn() -> (fn() -> String effects { Who }) effects { Who }) {
    return f
}
fn host<effects E>(
    op: fn() -> String effects { E },
    k: fn(fn() -> (fn() -> String effects { E }) effects { E }) -> (fn() -> (fn() -> String effects { Who }) effects { Who }),
) -> String effects { E } {
    let b = () => {
        let _ = op()
        return () => op()
    }
    let c = k(b)
    let d = with { Who: W { label: "INNER1" } } { c() }
    return with { Who: W { label: "INNER2" } } { d() }
}
pub fn run() -> String {
    return with { Who: W { label: "OUTER" } } { host(op: () => Who.name(), k: idCurried) }
}`,
			want: "INNER2",
		},
		{
			name: "j1_j2_concrete_passthrough_multiple_handlers",
			src: `
fn idWho(f: fn() -> String effects { Who }) -> (fn() -> String effects { Who }) {
    return f
}
fn host<effects E>(
    op: fn() -> String effects { E },
    k: fn(fn() -> String effects { E }) -> (fn() -> String effects { Who }),
) -> String effects { E } {
    let b = () => op()
    let c = k(b)
    let a = with { Who: W { label: "A" } } { c() }
    let z = with { Who: W { label: "B" } } { c() }
    return "${a}|${z}"
}
pub fn run() -> String {
    return with { Who: W { label: "OUTER" } } { host(op: () => Who.name(), k: idWho) }
}`,
			want: "A|B",
		},
		{
			name: "j3_widened_let_to_mixed_row",
			src: `
fn idWho(f: fn() -> String effects { Who }) -> (fn() -> String effects { Who }) {
    return f
}
fn host<effects E>(
    op: fn() -> String effects { E },
    k: fn(fn() -> String effects { E }) -> (fn() -> String effects { Who }),
) -> String effects { E } {
    let b = () => op()
    let c: fn() -> String effects { Who, E } = k(b)
    let p: fn() -> String effects { Who, E } = () => op()
    let r1 = with { Who: W { label: "INNER" } } { c() }
    let r2 = with { Who: W { label: "INNER" } } { p() }
    return "${r1}|${r2}"
}
pub fn run() -> String {
    return with { Who: W { label: "OUTER" } } { host(op: () => Who.name(), k: idWho) }
}`,
			want: "INNER|OUTER",
		},
		{
			name: "j3_widened_if_and_match_both_branches",
			src: `
fn idWho(f: fn() -> String effects { Who }) -> (fn() -> String effects { Who }) {
    return f
}
fn hostIf<effects E>(
    flag: Bool,
    op: fn() -> String effects { E },
    k: fn(fn() -> String effects { E }) -> (fn() -> String effects { Who }),
) -> String effects { E } {
    let b = () => op()
    let c = if flag { k(b) } else { () => op() }
    return with { Who: W { label: "INNER" } } { c() }
}
fn hostMatch<effects E>(
    n: Int32,
    op: fn() -> String effects { E },
    k: fn(fn() -> String effects { E }) -> (fn() -> String effects { Who }),
) -> String effects { E } {
    let b = () => op()
    let c = match n {
        0 => k(b),
        _ => () => op(),
    }
    return with { Who: W { label: "INNER" } } { c() }
}
pub fn run() -> String {
    return with { Who: W { label: "OUTER" } } {
        let a = hostIf(flag: true, op: () => Who.name(), k: idWho)
        let b = hostIf(flag: false, op: () => Who.name(), k: idWho)
        let c = hostMatch(n: 0, op: () => Who.name(), k: idWho)
        let d = hostMatch(n: 1, op: () => Who.name(), k: idWho)
        return "${a}|${b}|${c}|${d}"
    }
}`,
			want: "INNER|OUTER|INNER|OUTER",
		},
		{
			name: "j3_widened_assign_list_option_struct_callarg_and_higher_order",
			src: `
struct Box<T> {
    f: T,
}
fn idWho(f: fn() -> String effects { Who }) -> (fn() -> String effects { Who }) {
    return f
}
fn runMixed<effects R>(
    op: fn() -> String effects { R },
    c: fn() -> String effects { Who, R },
) -> String effects { R } {
    let _ = op()
    return with { Who: W { label: "INNER" } } { c() }
}
fn host<effects E>(
    op: fn() -> String effects { E },
    k: fn(fn() -> String effects { E }) -> (fn() -> String effects { Who }),
) -> String effects { E } {
    let b = () => op()
    let mut m: fn() -> String effects { Who, E } = () => op()
    m = k(b)
    let rAssign = with { Who: W { label: "INNER" } } { m() }
    let mut xs: List<fn() -> String effects { Who, E }> = [k(b), () => op()]
    xs.push(k(b))
    let rL0 = match xs.get(0) {
        Some(f) => with { Who: W { label: "INNER" } } { f() },
        None => "NONE",
    }
    let rL1 = match xs.get(1) {
        Some(f) => with { Who: W { label: "INNER" } } { f() },
        None => "NONE",
    }
    let rL2 = match xs.get(2) {
        Some(f) => with { Who: W { label: "INNER" } } { f() },
        None => "NONE",
    }
    let opt: Option<fn() -> String effects { Who, E }> = Some(k(b))
    let rOpt = match opt {
        Some(f) => with { Who: W { label: "INNER" } } { f() },
        None => "NONE",
    }
    let res: Result<fn() -> String effects { Who, E }, String> = Ok(k(b))
    let rRes = match res {
        Ok(f) => with { Who: W { label: "INNER" } } { f() },
        Err(e) => e,
    }
    let rArg = runMixed(op: op, c: k(b))
    let makeConcrete: fn() -> (fn() -> String effects { Who }) = () => k(b)
    let makeWidened: fn() -> (fn() -> String effects { Who, E }) = makeConcrete
    let cHO = makeWidened()
    let rHO = with { Who: W { label: "INNER" } } { cHO() }
    return "${rAssign}|${rL0}|${rL1}|${rL2}|${rOpt}|${rRes}|${rArg}|${rHO}"
}
pub fn run() -> String {
    return with { Who: W { label: "OUTER" } } { host(op: () => Who.name(), k: idWho) }
}`,
			want: "INNER|INNER|OUTER|INNER|INNER|INNER|INNER|INNER",
		},
		{
			name: "j3_outer_mixed_row_k_preserves_E_vs_invokes_inner",
			src: `
fn hostReturnE<effects E>(
    op: fn() -> String effects { E },
    k: fn(fn() -> String effects { E }) -> (fn() -> String effects { E }),
) -> String effects { E } {
    let b = () => op()
    let c = k(b)
    return with { Who: W { label: "INNER" } } { c() }
}
fn hostInvokeK<effects E>(
    op: fn() -> String effects { E },
    k: fn(fn() -> String effects { E }) -> String effects { E },
) -> String effects { E } {
    let b = () => op()
    return k(b)
}
fn outer<effects F>(opF: fn() -> String effects { F }) -> String effects { Who, F } {
    let combined = () => {
        let a = Who.name()
        let b = opF()
        return "${a}:${b}"
    }
    let kId = (x: fn() -> String effects { Who, F }) => x
    let kCall = (x: fn() -> String effects { Who, F }) => @why("override Who inside k") with { Who: W { label: "K_INNER" } } { x() }
    let r1 = hostReturnE(op: combined, k: kId)
    let r2 = hostInvokeK(op: combined, k: kCall)
    return "${r1}|${r2}"
}
pub fn run() -> String {
    return with { Who: W { label: "OUTER_W" }, Tag: T { label: "OUTER_T" } } {
        outer(() => Tag.tag())
    }
}`,
			want: "OUTER_W:OUTER_T|K_INNER:OUTER_T",
		},

		// --- Call-time widening adapter regressions (r5, if-join, generic callback, staged INNER|OUTER, etc.) ---
		{
			name: "r5_widened_factory_preserves_latent_return_row_with_control",
			src: `
fn hostWidened<effects E>(op: fn() -> String effects { E }) -> String effects { E } {
    let w: fn() -> (fn() -> String effects { E }) effects { E } = () => () => op()
    let d: fn() -> String effects { Who, E } = w()
    return with { Who: W { label: "INNER" } } { d() }
}
fn hostControl<effects E>(op: fn() -> String effects { E }) -> String effects { E } {
    let w: fn() -> (fn() -> String effects { E }) = () => () => op()
    let d: fn() -> String effects { Who, E } = w()
    return with { Who: W { label: "INNER" } } { d() }
}
pub fn run() -> String {
    return with { Who: W { label: "OUTER" } } {
        let a = hostWidened(() => Who.name())
        let b = hostControl(() => Who.name())
        return "${a}|${b}"
    }
}`,
			want: "OUTER|OUTER",
		},
		{
			name: "r3_if_join_factory_with_control",
			src: `
fn hostJoined<effects E>(flag: Bool, op: fn() -> String effects { E }) -> String effects { E } {
    let mk = () => () => op()
    let mk2 = () => {
        let _ = op()
        return () => op()
    }
    let c = if flag { mk } else { mk2 }
    let d: fn() -> String effects { Who, E } = c()
    return with { Who: W { label: "INNER" } } { d() }
}
fn hostControl<effects E>(op: fn() -> String effects { E }) -> String effects { E } {
    let mk = () => () => op()
    let d: fn() -> String effects { Who, E } = mk()
    return with { Who: W { label: "INNER" } } { d() }
}
pub fn run() -> String {
    return with { Who: W { label: "OUTER" } } {
        let a = hostJoined(flag: true, op: () => Who.name())
        let b = hostJoined(flag: false, op: () => Who.name())
        let c = hostControl(() => Who.name())
        return "${a}|${b}|${c}"
    }
}`,
			want: "OUTER|OUTER|OUTER",
		},
		{
			name: "r4_r10_generic_callback_arg_factory_with_control",
			src: `
fn build<effects R>(
    op: fn() -> String effects { R },
    mk: fn() -> (fn() -> String effects { R }) effects { R },
) -> String effects { R } {
    let _ = op()
    let d: fn() -> String effects { Who, R } = mk()
    return with { Who: W { label: "INNER" } } { d() }
}
fn buildPure<effects R>(
    op: fn() -> String effects { R },
    mk: fn() -> (fn() -> String effects { R }),
) -> String effects { R } {
    let _ = op()
    let d: fn() -> String effects { Who, R } = mk()
    return with { Who: W { label: "INNER" } } { d() }
}
fn seqTwoRows<effects A, effects B>(
    a: fn() -> String effects { A },
    mk: fn() -> (fn() -> String effects { B }) effects { A, B },
) -> String effects { A, B } {
    let _ = a()
    let d: fn() -> String effects { Who, B } = mk()
    return with { Who: W { label: "INNER" } } { d() }
}
fn host<effects E>(op: fn() -> String effects { E }) -> String effects { E } {
    let r1 = build(op: op, mk: () => () => op())
    let r2 = buildPure(op: op, mk: () => () => op())
    let r3 = seqTwoRows(a: op, mk: () => () => op())
    return "${r1}|${r2}|${r3}"
}
pub fn run() -> String {
    return with { Who: W { label: "OUTER" } } { host(() => Who.name()) }
}`,
			want: "OUTER|OUTER|OUTER",
		},
		{
			name: "t0_t1_staged_closure_widened_and_control",
			src: `
fn idCur(
    f: fn() -> (fn() -> String effects { Who }) effects { Who },
) -> (fn() -> (fn() -> String effects { Who }) effects { Who }) {
    return f
}
fn host<effects E>(
    op: fn() -> String effects { E },
    k2: fn(fn() -> (fn() -> String effects { E }) effects { E }) -> (fn() -> (fn() -> String effects { E }) effects { Who }),
) -> String effects { E } {
    let b = () => {
        let a = op()
        return () => {
            let z = op()
            return "${a}|${z}"
        }
    }
    let cCtl = k2(b)
    let dCtl: fn() -> String effects { Who, E } = with { Who: W { label: "INNER" } } { cCtl() }
    let rCtl = with { Who: W { label: "INNER2" } } { dCtl() }

    let cWid: fn() -> (fn() -> String effects { E }) effects { Who, E } = k2(b)
    let dWid: fn() -> String effects { Who, E } = with { Who: W { label: "INNER" } } { cWid() }
    let rWid = with { Who: W { label: "INNER2" } } { dWid() }

    return "${rCtl}::${rWid}"
}
pub fn run() -> String {
    return with { Who: W { label: "OUTER" } } { host(op: () => Who.name(), k2: idCur) }
}`,
			want: "INNER|OUTER::INNER|OUTER",
		},
		{
			name: "r6_r7_r8_who_factory_param_callback_and_list_factory",
			src: `
fn host<effects E>(op: fn() -> String effects { E }) -> String effects { E } {
    let mk = () => {
        let _ = Who.name()
        return () => op()
    }
    let w: fn() -> (fn() -> String effects { E }) effects { Who, E } = mk
    let d1: fn() -> String effects { Who, E } = with { Who: W { label: "INNER" } } { w() }
    let r1 = with { Who: W { label: "INNER" } } { d1() }

    let g: fn(fn() -> String effects { E }) -> (fn() -> String effects { E }) effects { E } = (x) => () => x()
    let d2: fn() -> String effects { Who, E } = g(op)
    let r2 = with { Who: W { label: "INNER" } } { d2() }

    let xs: List<fn() -> (fn() -> String effects { E }) effects { E }> = [() => () => op()]
    let r3 = match xs.get(0) {
        Some(m) => {
            let d3: fn() -> String effects { Who, E } = m()
            with { Who: W { label: "INNER" } } { d3() }
        },
        None => "NONE",
    }
    return "${r1}|${r2}|${r3}"
}
pub fn run() -> String {
    return with { Who: W { label: "OUTER" } } { host(() => Who.name()) }
}`,
			want: "OUTER|OUTER|OUTER",
		},
		{
			name: "s2_s3_s4_s5_map_index_try_spawn_method_effectop_and_poly_widened_call",
			src: `
effect OpRunner {
    fn runOp<effects R>(op: fn() -> String effects { R }, f: fn() -> String effects { Who, R }) -> String effects { R }
}
struct OpRunnerImpl {
    tag: String,
}
impl OpRunner for OpRunnerImpl {
    fn runOp<effects R>(self, op: fn() -> String effects { R }, f: fn() -> String effects { Who, R }) -> String effects { R } {
        let _ = op()
        return with { Who: W { label: self.tag } } { f() }
    }
}
actor Runner(tag: String) {
    fn invoke<effects R>(self, op: fn() -> String effects { R }, f: fn() -> String effects { Who, R }) -> String effects { R } {
        let _ = op()
        return with { Who: W { label: tag } } { f() }
    }
}
fn idWho(f: fn() -> String effects { Who }) -> (fn() -> String effects { Who }) {
    return f
}
fn runG<effects G>(f: fn() -> String effects { G }) -> String effects { G } {
    return f()
}
fn host<effects E>(
    op: fn() -> String effects { E },
    k: fn(fn() -> String effects { E }) -> (fn() -> String effects { Who }),
) -> String effects { suspends, E } {
    let b = () => op()

    let mut m: Map<String, fn() -> String effects { Who, E }> = Map.new()
    m.insert(key: "a", value: k(b))
    let rMap = match m.get("a") {
        Some(c) => with { Who: W { label: "INNER" } } { c() },
        None => "N",
    }

    let mut xs: List<fn() -> String effects { Who, E }> = [() => op()]
    xs[0] = k(b)
    let rIdx = match xs.get(0) {
        Some(c) => with { Who: W { label: "INNER" } } { c() },
        None => "N",
    }

    let gErr: fn() -> Result<String, fn() -> String effects { Who, E }> = () => {
        let r: Result<String, fn() -> String effects { Who }> = Err(k(b))
        let v = r?
        return Ok(v)
    }
    let rTryErr = match gErr() {
        Ok(s) => s,
        Err(c) => with { Who: W { label: "INNER" } } { c() },
    }

    let mk2: fn() -> (fn() -> (fn() -> String effects { Who })) = () => () => k(b)
    let w2: fn() -> (fn() -> (fn() -> String effects { Who, E })) = mk2
    let c2 = w2()()
    let rNested = with { Who: W { label: "INNER" } } { c2() }

    let runner = Runner("M_IN")
    let rMethod = runner.invoke(op: op, f: k(b))
    let rEffOp = with { OpRunner: OpRunnerImpl { tag: "E_IN" } } {
        OpRunner.runOp(op: op, f: k(b))
    }

    let cPoly: fn() -> String effects { Who, E } = k(b)
    let rPoly = with { Who: W { label: "P_IN" } } { runG(cPoly) }

    let rSpawn = task scope {
        let t: Task<fn() -> String effects { Who, E }> = spawn {
            k(b)
        }
        let cSp = t.await
        with { Who: W { label: "SP_IN" } } { cSp() }
    }

    return "${rMap}|${rIdx}|${rTryErr}|${rNested}|${rMethod}|${rEffOp}|${rPoly}|${rSpawn}"
}
pub fn run() -> String effects { suspends } {
    return with { Who: W { label: "OUTER" } } { host(op: () => Who.name(), k: idWho).await }
}`,
			want: "INNER|INNER|INNER|INNER|M_IN|E_IN|P_IN|SP_IN",
		},
		{
			name: "escaped_widened_closure_and_cross_frame_double_widening",
			src: `
fn idWho(f: fn() -> String effects { Who }) -> (fn() -> String effects { Who }) {
    return f
}
fn widenEscape<effects F, effects E>(
    opF: fn() -> String effects { F },
    opE: fn() -> String effects { E },
) -> (fn() -> String effects { F, E }) {
    let _ = opE
    let c: fn() -> String effects { F, E } = () => opF()
    return c
}
fn innerDouble<effects E>(
    op: fn() -> String effects { E },
    c1: fn() -> String effects { Who },
) -> String effects { E } {
    let _ = op()
    let c2: fn() -> String effects { Who, E } = c1
    return with { Who: W { label: "INNER2" } } { c2() }
}
fn outerDouble<effects F, effects G>(
    opF: fn() -> String effects { F },
    opG: fn() -> String effects { G },
    k: fn(fn() -> String effects { F, G }) -> (fn() -> String effects { Who }),
) -> String effects { F, G } {
    let _ = opG()
    let c0: fn() -> String effects { F, G } = () => opF()
    let c1 = k(c0)
    return innerDouble(op: opF, c1: c1)
}
pub fn run() -> String {
    let esc = with { Who: W { label: "WRAP_W" }, Tag: T { label: "WRAP_T" } } {
        widenEscape(opF: () => Who.name(), opE: () => Tag.tag())
    }
    let rEsc = with { Who: W { label: "CALL_W" }, Tag: T { label: "CALL_T" } } { esc() }
    let rDbl = with { Who: W { label: "OUTER_W" } } {
        outerDouble(opF: () => Who.name(), opG: () => "pure", k: idWho)
    }
    return "${rEsc}|${rDbl}"
}`,
			want: "CALL_W|INNER2",
		},
		{
			name: "widen_named_effect_over_existing_row_var_direct_op_and_controls",
			src: `
fn inner<effects R>(f: fn() -> String effects { Who, R }) -> String effects { R } {
    return with { Who: W { label: "INNER" } } { f() }
}
fn hostCallDirect<effects E>(op: fn() -> String effects { E }) -> String effects { E } {
    return inner(op)
}
fn hostCallControl<effects E>(op: fn() -> String effects { E }) -> String effects { E } {
    return inner(() => op())
}
fn hostLetDirect<effects E>(op: fn() -> String effects { E }) -> String effects { E } {
    let d: fn() -> String effects { Who, E } = op
    return with { Who: W { label: "INNER" } } { d() }
}
fn hostLetControl<effects E>(op: fn() -> String effects { E }) -> String effects { E } {
    let d: fn() -> String effects { Who, E } = () => op()
    return with { Who: W { label: "INNER" } } { d() }
}
pub fn run() -> String {
    return with { Who: W { label: "OUTER" } } {
        let a = hostCallDirect(() => Who.name())
        let b = hostCallControl(() => Who.name())
        let c = hostLetDirect(() => Who.name())
        let d = hostLetControl(() => Who.name())
        return "${a}|${b}|${c}|${d}"
    }
}`,
			want: "OUTER|OUTER|OUTER|OUTER",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			rt := checkInlineRuntime(t, tc.name+".sheer", "module test.symrow."+tc.name+"\n"+commonPrelude+tc.src, sir.LayerWorkflow, false, Options{})
			got, trap := rt.EvalFunction(ctx, "test.symrow."+tc.name, "run", nil, nil)
			if trap != nil || !EqualValues(got, StringVal(tc.want)) {
				t.Errorf("%s: got (%v, %v), want %q", tc.name, got, trap, tc.want)
			}
		})
	}

	// i4: Concrete-typed closure invoked without a Who handler in effEnv must
	// trap TrapUnhandledEffect rather than falling back to host's live E handler.
	t.Run("i4_no_outer_handler_traps_unhandled_effect", func(t *testing.T) {
		src := `module test.symrow.i4_trap
` + commonPrelude + `
fn idWho(f: fn() -> String effects { Who }) -> (fn() -> String effects { Who }) {
    return f
}
fn host<effects E>(
    op: fn() -> String effects { E },
    k: fn(fn() -> String effects { E }) -> (fn() -> String effects { Who }),
) -> String effects { Who, E } {
    let b = () => op()
    let c = k(b)
    return c()
}
fn makeHostClosure<effects E>(
    op: fn() -> String effects { E },
    k: fn(fn() -> String effects { E }) -> (fn() -> String effects { Who }),
) -> (fn() -> String effects { Who }) {
    let b = () => op()
    return k(b)
}
pub fn runDirect() -> String effects { Who } {
    let c = @why("provide outer Who only while constructing closure") with { Who: W { label: "OUTER" } } {
        makeHostClosure(op: () => Who.name(), k: idWho)
    }
    return c()
}
pub fn runSameFrameMissingWho() -> String effects { Who } {
    return host(op: () => Who.name(), k: idWho)
}
`
		rt := checkInlineRuntime(t, "i4_trap.sheer", src, sir.LayerWorkflow, false, Options{})
		_, trap1 := rt.EvalFunction(ctx, "test.symrow.i4_trap", "runDirect", nil, nil)
		assertTrapCode(t, trap1, TrapUnhandledEffect)
		_, trap2 := rt.EvalFunction(ctx, "test.symrow.i4_trap", "runSameFrameMissingWho", nil, nil)
		assertTrapCode(t, trap2, TrapUnhandledEffect)
	})
}

func TestInterpPhase4AuditP1_3AndP1_4(t *testing.T) {
	ctx := context.Background()

	t.Run("P1_3_RefinedTypeFromAndAssocFnAsFirstClassValue", func(t *testing.T) {
		src := `module test.p1_3.fnref

type Pct(Int32) where value >= 0 && value <= 100

fn Pct.zero() -> Pct {
    match Pct.from(0) {
        Ok(p) => return p,
        Err(_) => {
            match Pct.from(1) {
                Ok(p) => return p,
                Err(_) => return Pct.zero(),
            }
        }
    }
}

type NonEmpty<T>(List<T>) where value.len() > 0

struct Box<T> {
    pub val: T,
}

fn Box.make<T>(v: T) -> Box<T> {
    return Box { val: v }
}

fn applyPct(f: fn(Int32) -> Result<Pct, String>, x: Int32) -> Int32 {
    return match f(x) {
        Ok(p) => p.value(),
        Err(_) => -1,
    }
}

fn wrapGeneric<U>(xs: List<U>) -> Int32 {
    let mk = NonEmpty.from
    return match mk(xs) {
        Ok(ne) => ne.value().len(),
        Err(_) => -1,
    }
}

pub fn testPctFromLocalOk() -> Int32 {
    let p = Pct.from
    return match p(20) {
        Ok(v) => v.value(),
        Err(_) => -1,
    }
}

pub fn testPctFromLocalErr() -> String {
    let p = Pct.from
    return match p(150) {
        Ok(_) => "ok",
        Err(msg) => msg,
    }
}

pub fn testPctFromHigherOrder() -> Int32 {
    let a = applyPct(f: Pct.from, x: 42)
    let b = applyPct(f: Pct.from, x: 150)
    return a + b
}

pub fn testGenericWrapperFrom() -> Int32 {
    let mk: fn(List<Int32>) -> Result<NonEmpty<Int32>, String> = NonEmpty.from
    let mut xs: List<Int32> = List.new()
    let emptyRes = match mk(xs) {
        Ok(_) => 100,
        Err(_) => 0,
    }
    xs.push(10)
    xs.push(20)
    let nonEmptyRes = match mk(xs) {
        Ok(ne) => ne.value().len(),
        Err(_) => -1,
    }
    let genRes = wrapGeneric(xs)
    return emptyRes + nonEmptyRes * 10 + genRes
}

pub fn testAssocFnValues() -> Int32 {
    let mkBox = Box.make
    let b = mkBox(37)
    let z = Pct.zero
    let mkList: fn() -> List<Int32> = List.new
    let mut ls = mkList()
    ls.push(5)
    return b.val + z().value() + ls.len()
}
`
		rt := checkInlineRuntime(t, "p1_3_fnref.sheer", src, sir.LayerDomain, false, Options{})

		got, trap := rt.EvalFunction(ctx, "test.p1_3.fnref", "testPctFromLocalOk", nil, nil)
		if trap != nil || !EqualValues(got, Int32Val(20)) {
			t.Fatalf("testPctFromLocalOk() = (%v, %v), want 20", got, trap)
		}

		got, trap = rt.EvalFunction(ctx, "test.p1_3.fnref", "testPctFromLocalErr", nil, nil)
		if trap != nil {
			t.Fatalf("testPctFromLocalErr() trapped unexpectedly: %v", trap)
		}
		if sv, ok := got.(StringVal); !ok || !strings.Contains(string(sv), "Pct") {
			t.Fatalf("testPctFromLocalErr() = %v, want Err message mentioning Pct", got)
		}

		got, trap = rt.EvalFunction(ctx, "test.p1_3.fnref", "testPctFromHigherOrder", nil, nil)
		if trap != nil || !EqualValues(got, Int32Val(41)) {
			t.Fatalf("testPctFromHigherOrder() = (%v, %v), want 41", got, trap)
		}

		got, trap = rt.EvalFunction(ctx, "test.p1_3.fnref", "testGenericWrapperFrom", nil, nil)
		if trap != nil || !EqualValues(got, Int32Val(22)) {
			t.Fatalf("testGenericWrapperFrom() = (%v, %v), want 22", got, trap)
		}

		got, trap = rt.EvalFunction(ctx, "test.p1_3.fnref", "testAssocFnValues", nil, nil)
		if trap != nil || !EqualValues(got, Int32Val(38)) {
			t.Fatalf("testAssocFnValues() = (%v, %v), want 38", got, trap)
		}
	})

	t.Run("P1_4_EffectOpEnsuresAndMutParamWriteBack", func(t *testing.T) {
		src := `module test.p1_4.eff_mut

pub effect ListOps {
    fn pushOne(mut l: List<Int32>, v: Int32) -> Int32
        ensures l.len() == old(l.len()) + 1 && result == l.len()
}

struct GoodListOps {}
impl ListOps for GoodListOps {
    fn pushOne(self, mut l: List<Int32>, v: Int32) -> Int32 {
        l.push(v)
        return l.len()
    }
}

struct NoPushListOps {}
impl ListOps for NoPushListOps {
    fn pushOne(self, mut l: List<Int32>, v: Int32) -> Int32 {
        let _ = v
        return l.len() + 1
    }
}

struct WrongResultListOps {}
impl ListOps for WrongResultListOps {
    fn pushOne(self, mut l: List<Int32>, v: Int32) -> Int32 {
        l.push(v)
        return 999
    }
}

actor ActorListOps() {
    state count: Int32 = 0

    @exclusive
    fn bump(self) -> Int32 {
        self.count = self.count + 1
        return self.count
    }
}

impl ListOps for ActorListOps effects { stateful } {
    @exclusive
    fn pushOne(self, mut l: List<Int32>, v: Int32) -> Int32 {
        self.count = self.count + 1
        l.push(v)
        return l.len()
    }
}

pub fn runGoodScoped() -> Int32 {
    let mut xs: List<Int32> = List.new()
    xs.push(10)
    let n = with { ListOps: GoodListOps {} } {
        ListOps.pushOne(l: mut xs, v: 20)
    }
    return n * 100 + xs.len() * 10 + xs[1]
}

fn callModeB(ops: ListOps, mut xs: List<Int32>, v: Int32) -> Int32
    effects { uses(ops) }
{
    return ops.pushOne(l: mut xs, v: v)
}

pub fn runGoodModeB() -> Int32 {
    let mut xs: List<Int32> = List.new()
    let n = callModeB(ops: GoodListOps {}, xs: mut xs, v: 7)
    return n * 10 + xs[0]
}

pub fn runGoodActor() -> Int32 effects { stateful } {
    let a = ActorListOps()
    let mut xs: List<Int32> = List.new()
    let n = with { ListOps: a } {
        ListOps.pushOne(l: mut xs, v: 9)
    }
    return n * 10 + xs[0]
}

pub fn runBuggyNoPush() -> Int32 {
    let mut xs: List<Int32> = List.new()
    return with { ListOps: NoPushListOps {} } {
        ListOps.pushOne(l: mut xs, v: 20)
    }
}

pub fn runBuggyWrongResult() -> Int32 {
    let mut xs: List<Int32> = List.new()
    return with { ListOps: WrongResultListOps {} } {
        ListOps.pushOne(l: mut xs, v: 20)
    }
}
`
		rt := checkInlineRuntime(t, "p1_4_eff_mut.sheer", src, sir.LayerWorkflow, false, Options{})

		got, trap := rt.EvalFunction(ctx, "test.p1_4.eff_mut", "runGoodScoped", nil, nil)
		if trap != nil || !EqualValues(got, Int32Val(240)) {
			t.Fatalf("runGoodScoped() = (%v, %v), want 240", got, trap)
		}

		got, trap = rt.EvalFunction(ctx, "test.p1_4.eff_mut", "runGoodModeB", nil, nil)
		if trap != nil || !EqualValues(got, Int32Val(17)) {
			t.Fatalf("runGoodModeB() = (%v, %v), want 17", got, trap)
		}

		got, trap = rt.EvalFunction(ctx, "test.p1_4.eff_mut", "runGoodActor", nil, nil)
		if trap != nil || !EqualValues(got, Int32Val(19)) {
			t.Fatalf("runGoodActor() = (%v, %v), want 19", got, trap)
		}

		_, trap = rt.EvalFunction(ctx, "test.p1_4.eff_mut", "runBuggyNoPush", nil, nil)
		assertTrapCode(t, trap, TrapContract)

		_, trap = rt.EvalFunction(ctx, "test.p1_4.eff_mut", "runBuggyWrongResult", nil, nil)
		assertTrapCode(t, trap, TrapContract)

		// Directly verify that when `ensures` fails on `WrongResultListOps`, the
		// caller's `mut` variable is NOT modified (no write-back on contract trap).
		exec := rt.newExecState(rt.host, false)
		mod := rt.prog.CanonicalModule("test.p1_4.eff_mut")
		callerScope := &evalScope{}
		origList := &ListVal{Elems: []Value{Int32Val(10)}}
		slot := callerScope.define("xs", origList, true)
		frame := &evalFrame{
			exec:  exec,
			ctx:   ctx,
			mod:   mod,
			scope: callerScope,
		}
		fnDecl := mod.Fns["runBuggyWrongResult"].Decl
		// Evaluate `with { ListOps: WrongResultListOps {} } { ListOps.pushOne(mut xs, 20) }`
		// using our callerScope's `xs` binding by running the `return` expression directly.
		retStmt := fnDecl.Body.Stmts[1].(*cst.ReturnStmt)
		_, _, directTrap := frame.evalExpr(retStmt.Value)
		assertTrapCode(t, directTrap, TrapContract)
		gotList, ok := slot.Val.(*ListVal)
		if !ok || len(gotList.Elems) != 1 || !EqualValues(gotList.Elems[0], Int32Val(10)) {
			t.Fatalf("caller mut list was corrupted after ensures trap: got %v, want [10]", slot.Val)
		}
	})
}
