package verify

import (
	"context"
	"testing"

	"github.com/sheerlang/sheer/internal/interp"
	"github.com/sheerlang/sheer/internal/sir"
	"github.com/sheerlang/sheer/internal/vir"
)

func TestM1_DecodeAndValidateMapEntry(t *testing.T) {
	meType := &sir.NamedType{
		Module: "",
		Name:   "MapEntry",
		Kind:   sir.SymStruct,
		Args:   []sir.Type{sir.TypeString, sir.TypeInt32},
	}

	sexpr, err := ParseSExpr(`(mk_MapEntry_7 "alpha" 42)`)
	if err != nil {
		t.Fatalf("ParseSExpr failed: %v", err)
	}
	val, ok := DecodeSMTValue(sexpr, meType, nil)
	if !ok || val == nil {
		t.Fatalf("DecodeSMTValue failed for MapEntry")
	}
	sv, isStruct := val.(*interp.StructVal)
	if !isStruct {
		t.Fatalf("expected *interp.StructVal, got %T", val)
	}
	if sv.Module != "" || sv.Name != "MapEntry" || len(sv.Fields) != 2 {
		t.Fatalf("unexpected MapEntry StructVal: %+v", sv)
	}
	if sv.Fields[0].Name != "key" || sv.Fields[0].Val != interp.StringVal("alpha") {
		t.Fatalf("unexpected key field: %+v", sv.Fields[0])
	}
	if sv.Fields[1].Name != "value" || sv.Fields[1].Val != interp.Int32Val(42) {
		t.Fatalf("unexpected value field: %+v", sv.Fields[1])
	}

	if !validateValueTypeInv(context.Background(), nil, nil, sv, meType, 0) {
		t.Fatalf("expected valid MapEntry<String, Int32> to pass validateValueTypeInv")
	}

	// Opus B2: invalid UTF-8 string inside MapEntry MUST fail validateValueTypeInv!
	badSV := &interp.StructVal{
		Module:   "",
		Name:     "MapEntry",
		TypeArgs: []sir.Type{sir.TypeString, sir.TypeInt32},
		Fields: []interp.NamedField{
			{Name: "key", Val: interp.StringVal("\xff")},
			{Name: "value", Val: interp.Int32Val(1)},
		},
	}
	if validateValueTypeInv(context.Background(), nil, nil, badSV, meType, 0) {
		t.Fatalf("expected MapEntry with invalid UTF-8 String key to fail validateValueTypeInv")
	}
}

func TestM1_OpusB2_ValidateStringUTF8(t *testing.T) {
	ctx := context.Background()
	if !validateValueTypeInv(ctx, nil, nil, interp.StringVal("hello 🌍"), sir.TypeString, 0) {
		t.Fatalf("valid UTF-8 String failed validateValueTypeInv")
	}
	if validateValueTypeInv(ctx, nil, nil, interp.StringVal("\xff\xfe"), sir.TypeString, 0) {
		t.Fatalf("invalid UTF-8 String unexpectedly passed validateValueTypeInv")
	}
	namedStr := &sir.NamedType{Module: "", Name: "String", Kind: sir.SymBuiltin}
	if validateValueTypeInv(ctx, nil, nil, interp.StringVal("\x80"), namedStr, 0) {
		t.Fatalf("invalid UTF-8 NamedType String unexpectedly passed validateValueTypeInv")
	}
}

func TestM1_L2_MapEntryWitnessAndLoopInvariant(t *testing.T) {
	// 1. Verified `for entry in map` loop invariant via RunL2.
	goodSrc := `module app.maploop

pub fn sumPositive(m: Map<String, Int32>) -> Int32
    requires forall entry in m => entry.value >= 0 && entry.value <= 100
    requires m.len() <= 10
    ensures result >= 0
{
    let mut total: Int32 = 0
    for entry in m
        invariant total >= 0 && total <= 1000
    {
        if total <= 900 {
            total += entry.value
        }
    }
    return total
}
`
	res := runSingleL2(t, goodSrc)
	for _, r := range res {
		if r.Status != StatusVerified {
			t.Errorf("VC %s (%s): got %s, want verified (detail=%q)", r.ID, r.Kind, r.Status, r.Detail)
		}
	}

	// 2. Refuted VC with MapEntry<String, Int32> parameter MUST decode a concrete MapEntry witness!
	badEntrySrc := `module app.mapentrywitness

pub fn checkEntry(e: MapEntry<String, Int32>) -> Int32
    ensures result > 0
{
    return e.value
}
`
	badRes := runSingleL2(t, badEntrySrc)
	foundDecoded := false
	for _, r := range badRes {
		if r.Status == StatusRefuted {
			for _, w := range r.Witness {
				if w.Name == "e" {
					sv, ok := w.Value.(*interp.StructVal)
					if ok && sv != nil && sv.Module == "" && sv.Name == "MapEntry" && len(sv.Fields) == 2 {
						foundDecoded = true
					}
				}
			}
		}
	}
	if !foundDecoded {
		t.Fatalf("expected refuted MapEntry parameter VC to decode concrete *interp.StructVal MapEntry witness; got %+v", badRes)
	}
}

func TestM1_L2_OpusB1B2B3B4B5_EndToEnd(t *testing.T) {
	goodSrc := `module app.m1e2e

pub fn verifiedSuite(x: Int32, s: String, f: Float64) -> Int64
    ensures result == -1
{
    assert Int32.truncFrom(-1) == -1
    assert Int32.truncFrom(0x8000_0000) == -2147483648
    assert String.fromUtf8(s.toBytes()) == Ok(s)
    assert "a-b-a".replace(old: "a", new: "c") == "c-b-c"
    assert x.bitAnd(255) >= 0 && x.bitAnd(255) <= 255
    assert x.shrU(1) >= 0
    if f.isNaN() {
        assert f.toBits() == 0x7FF8_0000_0000_0000
    }
    return Int64.fromHiLo(hi: -1, lo: -1)
}
`
	res := runSingleL2(t, goodSrc)
	for _, r := range res {
		if r.Status != StatusVerified {
			t.Errorf("VC %s (%s): got %s, want verified (detail=%q)", r.ID, r.Kind, r.Status, r.Detail)
		}
	}
}

func TestM1Verify_HostUTF8StringSoundness(t *testing.T) {
	// 1. Positive: Fs.readText returns Result<String, String> whose String payload
	// satisfies the valid-UTF-8 invariant enforced at all host boundaries, so
	// String.fromUtf8(s.toBytes()).isOk() is soundly proved true in L2.
	roundTripSrc := `module app.utf8soundness

import std.os.fs.{Fs}

pub fn roundTrip(path: String) -> Bool
    effects { Fs, suspends }
    ensures result == true
{
    match Fs.readText(path).await {
        Ok(s) => {
            return String.fromUtf8(s.toBytes()).isOk()
        },
        Err(_) => {
            return true
        },
    }
}
`
	assertL2AllVerified(t, "P0-1/roundTrip", roundTripSrc)

	// 2. Negative: An arbitrary Bytes parameter MUST NOT prove String.fromUtf8(b).isOk() == true
	// (shr_utf8_valid must never leak onto Bytes).
	arbitraryBytesSrc := `module app.utf8arbitrarybytes

pub fn arbitraryBytes(b: Bytes) -> Bool
    ensures result == true
{
    return String.fromUtf8(b).isOk()
}
`
	assertSpecificVCRefuted(t, runSingleL2(t, arbitraryBytesSrc), "arbitraryBytes", vir.VCEnsures)

	// 3. Negative: Fs.readBytes returns Result<Bytes, String> (raw binary payload),
	// so String.fromUtf8(raw).isOk() == true MUST NOT verify (fail-closed / refuted).
	readBytesSrc := `module app.utf8readbytes

import std.os.fs.{Fs}

pub fn readBytesNotUtf8(path: String) -> Bool
    effects { Fs, suspends }
    ensures result == true
{
    match Fs.readBytes(path).await {
        Ok(raw) => {
            return String.fromUtf8(raw).isOk()
        },
        Err(_) => {
            return true
        },
    }
}
`
	assertSpecificVCRefuted(t, runSingleL2(t, readBytesSrc), "readBytesNotUtf8", vir.VCEnsures)
}

func TestM1Verify_BytesPushUniformOverflowPolicy(t *testing.T) {
	// 1. Positive: A bounded while loop calling b.push(65) starting from Bytes.new()
	// verifies cleanly in L2 without requiring an artificial b.len() < 2147483647 invariant
	// (uniform with List.push).
	loopPushSrc := `module app.bytespushloop

pub fn fillA(n: Int32) -> Bytes
    requires n >= 0 && n <= 1000
{
    let mut b = Bytes.new()
    let mut i: Int32 = 0
    while i < n
        invariant i >= 0 && i <= n
        decreases n - i
    {
        b.push(65)
        i += 1
    }
    return b
}
`
	assertL2AllVerified(t, "P2-3/Bytes.push loop", loopPushSrc)

	// 2. Negative: Bytes.push(256) MUST still fail VC-AORTE-BOUNDS.
	badByteSrc := `module app.bytespushbounds

pub fn badPushByte() -> Bytes {
    let mut b = Bytes.new()
    b.push(256)
    return b
}
`
	assertSpecificVCRefuted(t, runSingleL2(t, badByteSrc), "badPushByte", vir.VCAORTEBounds)

	// 3. Negative: Unconstrained b1.append(b2) MUST still emit and refute VC-AORTE-OVERFLOW
	// (uniform with List.append).
	unboundedAppendSrc := `module app.bytesappendoverflow

pub fn unboundedAppend(b1: Bytes, b2: Bytes) -> Bytes {
    let mut out = b1
    out.append(b2)
    return out
}
`
	assertSpecificVCRefuted(t, runSingleL2(t, unboundedAppendSrc), "unboundedAppend", vir.VCAORTEOverflow)
}
