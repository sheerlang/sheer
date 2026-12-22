package sir

import (
	"slices"
	"strings"
	"testing"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/stdembed"
)

func TestM2_EmbeddedStdModulesProvenanceAndHostABIBijection(t *testing.T) {
	prog := CheckFiles(nil, nil, CheckOptions{})
	if cst.HasErrors(prog.Diagnostics) {
		t.Fatalf("expected zero errors loading embedded std alone, got: %v", prog.Diagnostics)
	}

	// L9: All embedded std modules load into prog.StdModules, NOT prog.Modules.
	if len(prog.Modules) != 0 {
		t.Fatalf("expected 0 user modules in prog.Modules, got %d", len(prog.Modules))
	}
	manifest, err := stdembed.LoadVerifyManifest()
	if err != nil {
		t.Fatalf("LoadVerifyManifest() failed: %v", err)
	}
	files, err := stdembed.Files()
	if err != nil {
		t.Fatalf("stdembed.Files() failed: %v", err)
	}
	wantStdPaths := stdembed.ModulePaths()
	if len(wantStdPaths) == 0 || len(wantStdPaths) != len(files) || len(wantStdPaths) != len(manifest.Modules) {
		t.Fatalf("embedded std module count mismatch: ModulePaths=%d Files=%d Manifest=%d (%v)",
			len(wantStdPaths), len(files), len(manifest.Modules), wantStdPaths)
	}
	if len(prog.StdModules) != len(wantStdPaths) {
		t.Fatalf("expected %d modules in prog.StdModules, got %d", len(wantStdPaths), len(prog.StdModules))
	}

	gotStdPaths := make([]string, len(prog.StdModules))
	boundHostOps := make(map[stdembed.HostOpID]*FnSig)

	checkSig := func(sig *FnSig, label string) {
		if sig == nil {
			return
		}
		if sig.IsBuiltin {
			t.Errorf("B4 violation: embedded std declaration %s must have IsBuiltin == false", label)
		}
		if sig.HostOp != stdembed.HostOpNone {
			if prev, dup := boundHostOps[sig.HostOp]; dup {
				t.Errorf("duplicate HostOpID %s bound to both %s and %s", sig.HostOp, prev.Name, label)
			}
			boundHostOps[sig.HostOp] = sig
		}
	}

	for i, mod := range prog.StdModules {
		gotStdPaths[i] = mod.Path
		if mod.Origin() != OriginEmbeddedStd || !mod.IsEmbeddedStd() {
			t.Errorf("module %q: Origin=%v IsEmbeddedStd=%v, want OriginEmbeddedStd/true", mod.Path, mod.Origin(), mod.IsEmbeddedStd())
		}
		if mod.Package != "std" {
			t.Errorf("module %q: Package=%q, want \"std\"", mod.Path, mod.Package)
		}
		if !strings.HasPrefix(mod.FilePath, "<std:std/") || !strings.HasSuffix(mod.FilePath, ".sheer>") {
			t.Errorf("module %q: unexpected virtual URI FilePath=%q", mod.Path, mod.FilePath)
		}
		if prog.CanonicalModule(mod.Path) != mod {
			t.Errorf("module %q not registered in prog.moduleByPath", mod.Path)
		}
		for _, fnName := range mod.FnOrder {
			checkSig(mod.Fns[fnName], mod.Path+"."+fnName)
		}
		for _, typeName := range mod.TypeOrder {
			td := mod.Types[typeName]
			for _, op := range td.Ops {
				checkSig(op, mod.Path+"."+typeName+"."+op.Name)
			}
			for _, m := range td.Methods {
				checkSig(m, mod.Path+"."+typeName+"."+m.Name)
			}
		}
		for _, rec := range mod.Impls {
			for _, m := range rec.Methods {
				checkSig(m, mod.Path+".impl("+rec.Target.Name+" for "+rec.ForType.Name+")."+m.Name)
			}
		}
	}
	if !slices.Equal(gotStdPaths, wantStdPaths) {
		t.Fatalf("prog.StdModules paths mismatch:\n got: %v\nwant: %v", gotStdPaths, wantStdPaths)
	}

	// Exact bijection against all 18 closed Host ABI v1 entries.
	allEntries := stdembed.AllHostABIOps()
	if len(allEntries) != 18 {
		t.Fatalf("expected 18 closed Host ABI v1 entries, got %d", len(allEntries))
	}
	if len(boundHostOps) != len(allEntries) {
		t.Fatalf("expected %d bound Host ABI ops in prog.StdModules, got %d", len(allEntries), len(boundHostOps))
	}
	for _, entry := range allEntries {
		sig, ok := boundHostOps[entry.ID]
		if !ok || sig == nil {
			t.Errorf("Host ABI op %s (%s.%s.%s) not bound in prog.StdModules", entry.ID, entry.Module, entry.Owner, entry.OpName)
			continue
		}
		if sig.Module != entry.Module || sig.Name != entry.OpName {
			t.Errorf("Host ABI op %s bound to wrong sig: got %s.%s, want %s.%s", entry.ID, sig.Module, sig.Name, entry.Module, entry.OpName)
		}
	}

	// Verify std.random.Random.nextBytes contract was typechecked (ExprTypes populated).
	randMod := prog.CanonicalModule("std.random")
	if randMod == nil {
		t.Fatalf("missing std.random module")
	}
	randTD := randMod.Types["Random"]
	var nextBytesSig *FnSig
	for _, op := range randTD.Ops {
		if op.Name == "nextBytes" {
			nextBytesSig = op
			break
		}
	}
	if nextBytesSig == nil || nextBytesSig.Decl == nil || len(nextBytesSig.Decl.Contracts) != 1 {
		t.Fatalf("expected Random.nextBytes with 1 ensures clause, got %+v", nextBytesSig)
	}
	if ct := prog.ExprTypes[nextBytesSig.Decl.Contracts[0].Expr]; ct == nil || !TypeBool.Equal(ct) {
		t.Fatalf("expected Random.nextBytes ensures expr to be typechecked as Bool, got %v", ct)
	}
}

func TestM2_StdMathPureFunctionsTypecheckAndLink(t *testing.T) {
	src := `module app.math_demo

import std.math.{minInt32, maxInt32, clampInt32, absInt32, minInt64, maxInt64, clampInt64, absInt64}

pub fn run32(x: Int32) -> Int32
    requires x > -2147483648
{
    let a = minInt32(a: x, b: 10)
    let b = maxInt32(a: a, b: -10)
    let c = clampInt32(x: b, lo: -5, hi: 5)
    return absInt32(c)
}

pub fn run64(x: Int64) -> Int64
    requires x > -9223372036854775808
{
    let a = minInt64(a: x, b: 100)
    let b = maxInt64(a: a, b: -100)
    let c = clampInt64(x: b, lo: -50, hi: 50)
    return absInt64(c)
}
`
	prog := CheckSingleSource("src/math_demo.sheer", src, "", false, CheckOptions{})
	if cst.HasErrors(prog.Diagnostics) {
		t.Fatalf("expected zero errors importing & calling all std.math functions, got: %v", prog.Diagnostics)
	}
	if len(prog.Modules) != 1 || prog.Modules[0].Path != "app.math_demo" {
		t.Fatalf("expected only user module in prog.Modules, got %d", len(prog.Modules))
	}
	if prog.Modules[0].Origin() != OriginUserRoot || prog.Modules[0].IsEmbeddedStd() {
		t.Fatalf("user module has wrong origin: %v", prog.Modules[0].Origin())
	}

	// Verify std.math bodies were typechecked (ExprTypes populated on std.math AST).
	mathMod := prog.CanonicalModule("std.math")
	if mathMod == nil {
		t.Fatalf("missing std.math in prog")
	}
	for _, fnName := range []string{"minInt32", "maxInt32", "clampInt32", "absInt32", "minInt64", "maxInt64", "clampInt64", "absInt64"} {
		sig := mathMod.Fns[fnName]
		if sig == nil || sig.Decl == nil || sig.Decl.Body == nil {
			t.Fatalf("std.math.%s missing AST body", fnName)
		}
		if sig.HostOp != stdembed.HostOpNone || sig.IsBuiltin {
			t.Errorf("std.math.%s must be pure Sheer (HostOp=None, IsBuiltin=false), got HostOp=%v IsBuiltin=%v", fnName, sig.HostOp, sig.IsBuiltin)
		}
		if prog.ExprTypes[sig.Decl.Body] == nil {
			t.Errorf("std.math.%s body was not typechecked (missing from prog.ExprTypes)", fnName)
		}
	}

	// L10: LinkedModules includes reached std.math (and NOT unreached std.net.http/std.random).
	linked := LinkedModules(prog, LinkOptions{})
	var linkedPaths []string
	for _, m := range linked {
		linkedPaths = append(linkedPaths, m.Path)
	}
	want := []string{"app.math_demo", "std.math"}
	if !slices.Equal(linkedPaths, want) {
		t.Fatalf("LinkedModules mismatch: got %v, want %v", linkedPaths, want)
	}

	// L6: IsKnownStdModule & IsKnownStdNamespacePattern recognize std.math.
	if !IsKnownStdModule("std.math") {
		t.Errorf("expected IsKnownStdModule(\"std.math\") == true")
	}
	if !IsKnownStdNamespacePattern("std.math") || !IsKnownStdNamespacePattern("std.math.*") {
		t.Errorf("expected IsKnownStdNamespacePattern to accept std.math and std.math.*")
	}
}

func TestM2_LinkedModulesIncludesReachedStdTransitively(t *testing.T) {
	src := `module app.http_demo

import std.net.http.{Http, HttpRequest, HttpResponse, HttpServer}
import std.os.net.{Net}
import std.random.{Random}

pub fn main() -> Unit
    effects { Net, Random, suspends }
{
    let _r = Random.nextInt32()
    let srv = HttpServer.default()
    let _ = with { Http: srv } {
        Http.listen(addr: "127.0.0.1:0", handler: (req: HttpRequest) => HttpResponse {
            status: 200,
            contentType: "text/plain",
            body: req.path,
        }).await
    }
    return
}
`
	prog := CheckSingleSource("src/http_demo.sheer", src, "", false, CheckOptions{})
	if cst.HasErrors(prog.Diagnostics) {
		t.Fatalf("unexpected errors: %v", prog.Diagnostics)
	}
	linked := LinkedModules(prog, LinkOptions{})
	var linkedPaths []string
	for _, m := range linked {
		linkedPaths = append(linkedPaths, m.Path)
	}
	want := []string{"app.http_demo", "std.net.http", "std.os.net", "std.random"}
	if !slices.Equal(linkedPaths, want) {
		t.Fatalf("LinkedModules mismatch: got %v, want %v", linkedPaths, want)
	}
}

func TestM2_SpoofingShadowingBodylessAndHttpServerLiteralGuards(t *testing.T) {
	t.Run("user module std.foo rejected with SHR-RES-STD-RESERVED", func(t *testing.T) {
		prog := CheckSingleSource("src/spoof.sheer", "module std.foo\npub fn x() -> Int32 { return 1 }\n", "", false, CheckOptions{})
		if !hasDiagCode(prog.Diagnostics, "SHR-RES-STD-RESERVED") {
			t.Fatalf("expected SHR-RES-STD-RESERVED, got: %v", prog.Diagnostics)
		}
	})

	t.Run("user module std.math rejected with SHR-RES-STD-RESERVED", func(t *testing.T) {
		prog := CheckSingleSource("src/spoof_math.sheer", "module std.math\npub fn minInt32(a: Int32, b: Int32) -> Int32 { return a }\n", "", false, CheckOptions{})
		if !hasDiagCode(prog.Diagnostics, "SHR-RES-STD-RESERVED") {
			t.Fatalf("expected SHR-RES-STD-RESERVED, got: %v", prog.Diagnostics)
		}
	})

	t.Run("L12 non-embedded FileInput with Package==std rejected with SHR-RES-STD-RESERVED", func(t *testing.T) {
		prog := CheckFiles(nil, []*FileInput{{
			RelPath:     "src/forged.sheer",
			Package:     "std",
			Source:      "module app.forged\npub fn x() -> Int32 { return 1 }\n",
			embeddedStd: true, // even if an internal caller attempts to set embeddedStd, ResolveProgramWithOptions must force-clear it!
		}}, CheckOptions{})
		if !hasDiagCode(prog.Diagnostics, "SHR-RES-STD-RESERVED") {
			t.Fatalf("expected SHR-RES-STD-RESERVED for Package==\"std\" input, got: %v", prog.Diagnostics)
		}
		if prog.CanonicalModule("app.forged") != nil {
			t.Fatalf("forged input with Package==\"std\" must not be registered")
		}
	})

	t.Run("L12 ExternalInputs with Package==std rejected with SHR-RES-STD-RESERVED", func(t *testing.T) {
		prog := CheckFiles(nil, nil, CheckOptions{
			ExternalInputs: []*FileInput{{
				RelPath:    "ext/forged.sheer",
				Package:    "std",
				IsExternal: true,
				Source:     "module ext.forged\npub fn x() -> Int32 { return 1 }\n",
			}},
		})
		if !hasDiagCode(prog.Diagnostics, "SHR-RES-STD-RESERVED") {
			t.Fatalf("expected SHR-RES-STD-RESERVED for external Package==\"std\", got: %v", prog.Diagnostics)
		}
	})

	t.Run("non-embedded bodyless impl method rejected with SHR-HOST-BODY-REQUIRED", func(t *testing.T) {
		src := `module app.bad_impl

pub interface Ping {
    fn ping(self) -> Int32
}

pub struct S {}

impl Ping for S {
    fn ping(self) -> Int32
}
`
		prog := CheckSingleSource("src/bad_impl.sheer", src, "", false, CheckOptions{})
		if !hasDiagCode(prog.Diagnostics, "SHR-HOST-BODY-REQUIRED") {
			t.Fatalf("expected SHR-HOST-BODY-REQUIRED, got: %v", prog.Diagnostics)
		}
	})

	t.Run("non-embedded bodyless associated fn rejected with SHR-HOST-BODY-REQUIRED", func(t *testing.T) {
		src := `module app.bad_assoc

pub struct Foo {}

pub fn Foo.bar() -> Int32
`
		prog := CheckSingleSource("src/bad_assoc.sheer", src, "", false, CheckOptions{})
		if !hasDiagCode(prog.Diagnostics, "SHR-HOST-BODY-REQUIRED") {
			t.Fatalf("expected SHR-HOST-BODY-REQUIRED, got: %v", prog.Diagnostics)
		}
	})

	t.Run("B5 HttpServer struct literal rejected outside std.net.http", func(t *testing.T) {
		src := `module app.bad_http

import std.net.http.{HttpServer}

pub fn make() -> HttpServer {
    return HttpServer {}
}
`
		prog := CheckSingleSource("src/bad_http.sheer", src, "", false, CheckOptions{})
		if !hasDiagCode(prog.Diagnostics, "SHR-TYPE-HOST-STRUCT") {
			t.Fatalf("expected SHR-TYPE-HOST-STRUCT for HttpServer {}, got: %v", prog.Diagnostics)
		}
	})

	t.Run("B5 HttpRequest and HttpResponse struct literals remain allowed", func(t *testing.T) {
		src := `module app.ok_http

import std.net.http.{HttpRequest, HttpResponse, HttpServer}

pub fn makeReq() -> HttpRequest {
    return HttpRequest {
        method: "GET",
        path: "/",
        body: "",
        headers: Map.new(),
    }
}

pub fn makeResp() -> HttpResponse {
    return HttpResponse {
        status: 200,
        contentType: "text/plain",
        body: "ok",
    }
}

pub fn makeServer() -> HttpServer {
    return HttpServer.default()
}
`
		prog := CheckSingleSource("src/ok_http.sheer", src, "", false, CheckOptions{})
		if cst.HasErrors(prog.Diagnostics) {
			t.Fatalf("unexpected errors for HttpRequest/HttpResponse/HttpServer.default(): %v", prog.Diagnostics)
		}
	})

	t.Run("manifest [dependencies] std and [overrides] std rejected with SHR-PKG-NAMESPACE", func(t *testing.T) {
		depToml := `[package]
name = "demo"
version = "0.1.0"
edition = "2026"

[dependencies]
std = { path = "../fake-std" }
`
		_, depDiags := ParseManifest("sheer.toml", depToml)
		if !hasDiagCode(depDiags, "SHR-PKG-NAMESPACE") {
			t.Fatalf("expected SHR-PKG-NAMESPACE for [dependencies] std, got: %v", depDiags)
		}

		ovToml := `[package]
name = "demo"
version = "0.1.0"
edition = "2026"

[overrides]
std = { path = "../fake-std" }
`
		_, ovDiags := ParseManifest("sheer.toml", ovToml)
		if !hasDiagCode(ovDiags, "SHR-PKG-NAMESPACE") {
			t.Fatalf("expected SHR-PKG-NAMESPACE for [overrides] std, got: %v", ovDiags)
		}
	})
}

func TestM2_HostABIStaticContractValidator(t *testing.T) {
	runHostContractTest := func(t *testing.T, src string, opName string) []cst.Diagnostic {
		t.Helper()
		prog := CheckSingleSource("src/hc.sheer", src, "", false, CheckOptions{})
		mod := prog.CanonicalModule("app.hc")
		if mod == nil {
			t.Fatalf("module app.hc not found")
		}
		var targetSig *FnSig
		for _, typeName := range mod.TypeOrder {
			td := mod.Types[typeName]
			for _, op := range td.Ops {
				if op.Name == opName {
					targetSig = op
				}
			}
		}
		if targetSig == nil {
			targetSig = mod.Fns[opName]
		}
		if targetSig == nil || targetSig.Decl == nil {
			t.Fatalf("callable %q not found", opName)
		}
		targetSig.HostOp = stdembed.HostOpRandomNextBytes
		prevLen := len(prog.Diagnostics)
		validateHostABIContracts(prog, mod, targetSig, targetSig.Decl.Contracts)
		return prog.Diagnostics[prevLen:]
	}

	t.Run("SHR-HOST-CONTRACT-001 effectful call in contract", func(t *testing.T) {
		src := `module app.hc
import std.time.clock.{Clock}

pub effect Probe {
    fn op(x: Int32) -> Int32
        ensures result == Clock.nowMillis().toInt32()
}
`
		diags := runHostContractTest(t, src, "op")
		if !hasDiagCode(diags, "SHR-HOST-CONTRACT-001") {
			t.Fatalf("expected SHR-HOST-CONTRACT-001, got: %v", diags)
		}
	})

	t.Run("SHR-HOST-CONTRACT-001 suspending fn call in contract", func(t *testing.T) {
		src := `module app.hc

fn slow(x: Int32) -> Int32
    effects { suspends }
{
    return x
}

pub effect Probe {
    fn op(x: Int32) -> Int32
        ensures result == slow(x)
}
`
		diags := runHostContractTest(t, src, "op")
		if !hasDiagCode(diags, "SHR-HOST-CONTRACT-001") {
			t.Fatalf("expected SHR-HOST-CONTRACT-001, got: %v", diags)
		}
	})

	t.Run("SHR-HOST-CONTRACT-002 non-primitive module const rejected", func(t *testing.T) {
		src := `module app.hc

struct Cfg {
    pub limit: Int32,
}

const CFG: Cfg = Cfg { limit: 16 }

pub effect Probe {
    fn op(x: Int32) -> Int32
        requires x <= CFG.limit
}
`
		diags := runHostContractTest(t, src, "op")
		if !hasDiagCode(diags, "SHR-HOST-CONTRACT-002") {
			t.Fatalf("expected SHR-HOST-CONTRACT-002, got: %v", diags)
		}
	})

	t.Run("SHR-HOST-CONTRACT-002 result in requires rejected", func(t *testing.T) {
		src := `module app.hc

pub effect Probe {
    fn op(x: Int32) -> Int32
        requires result > 0
}
`
		diags := runHostContractTest(t, src, "op")
		if !hasDiagCode(diags, "SHR-HOST-CONTRACT-002") {
			t.Fatalf("expected SHR-HOST-CONTRACT-002, got: %v", diags)
		}
	})

	t.Run("SHR-HOST-CONTRACT-002 primitive module const allowed", func(t *testing.T) {
		src := `module app.hc

const MAX_LEN: Int32 = 67108864

pub effect Probe {
    fn nextBytes(length: Int32) -> Bytes
        ensures (length >= 0 && length <= MAX_LEN) implies result.len() == length
}
`
		diags := runHostContractTest(t, src, "nextBytes")
		if len(diags) != 0 {
			t.Fatalf("expected 0 Host ABI contract errors for primitive const, got: %v", diags)
		}
	})

	t.Run("SHR-HOST-CONTRACT-003 old() rejected", func(t *testing.T) {
		src := `module app.hc

pub effect Probe {
    fn op(x: Int32) -> Int32
        ensures result == old(x)
}
`
		diags := runHostContractTest(t, src, "op")
		if !hasDiagCode(diags, "SHR-HOST-CONTRACT-003") {
			t.Fatalf("expected SHR-HOST-CONTRACT-003, got: %v", diags)
		}
	})

	t.Run("SHR-HOST-CONTRACT-004 unbounded quantifier rejected", func(t *testing.T) {
		src := `module app.hc

pub effect Probe {
    fn op(x: Int32) -> Int32
        ensures forall i: Int32 => i == i
}
`
		diags := runHostContractTest(t, src, "op")
		if !hasDiagCode(diags, "SHR-HOST-CONTRACT-004") {
			t.Fatalf("expected SHR-HOST-CONTRACT-004, got: %v", diags)
		}
	})

	t.Run("bounded quantifier accepted", func(t *testing.T) {
		src := `module app.hc

pub effect Probe {
    fn op(n: Int32) -> Int32
        requires n >= 0
        ensures forall i in 0..<n => i >= 0
}
`
		diags := runHostContractTest(t, src, "op")
		if len(diags) != 0 {
			t.Fatalf("expected 0 errors for bounded range quantifier, got: %v", diags)
		}
	})

	t.Run("embedded std.random.Random.nextBytes passes Host ABI contract validation cleanly", func(t *testing.T) {
		prog := CheckFiles(nil, nil, CheckOptions{})
		if cst.HasErrors(prog.Diagnostics) {
			t.Fatalf("embedded std.random failed checks: %v", prog.Diagnostics)
		}
	})
}

func TestM2_FreshCSTPerProgramNoAliasing(t *testing.T) {
	prog1 := ResolveProgramWithOptions(nil, nil, CheckOptions{})
	prog2 := ResolveProgramWithOptions(nil, nil, CheckOptions{})

	if len(prog1.StdModules) == 0 || len(prog1.StdModules) != len(prog2.StdModules) {
		t.Fatalf("unexpected StdModules counts: %d vs %d", len(prog1.StdModules), len(prog2.StdModules))
	}

	for i := range prog1.StdModules {
		m1 := prog1.StdModules[i]
		m2 := prog2.StdModules[i]
		if m1 == m2 {
			t.Fatalf("L13 violation: *Module pointer aliased across Programs for %q", m1.Path)
		}
		if m1.File == nil || m2.File == nil {
			t.Fatalf("missing CST *File for embedded std module %q", m1.Path)
		}
		if m1.File == m2.File {
			t.Fatalf("L13 violation: *cst.File pointer aliased across Programs for %q", m1.Path)
		}
		if len(m1.File.Decls) > 0 && len(m2.File.Decls) > 0 && m1.File.Decls[0] == m2.File.Decls[0] {
			t.Fatalf("L13 violation: CST Decl pointer aliased across Programs for %q", m1.Path)
		}
	}
}
