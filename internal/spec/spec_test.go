package spec

import (
	"bytes"
	"encoding/json"
	"strings"
	"testing"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/sir"
)

func checkSingle(t *testing.T, src string, layer sir.Layer) *sir.Program {
	t.Helper()
	prog := sir.CheckSingleSource("test.sheer", src, layer, false, sir.CheckOptions{})
	var unexpected []cst.Diagnostic
	for _, d := range prog.Diagnostics {
		if d.Severity == cst.SeverityError && d.Code != DiagCodeSensitiveLeak {
			unexpected = append(unexpected, d)
		}
	}
	if len(unexpected) > 0 {
		var sb strings.Builder
		for _, d := range unexpected {
			sb.WriteString(d.String())
			sb.WriteByte('\n')
		}
		t.Fatalf("unexpected SIR errors in test source:\n%s", sb.String())
	}
	return prog
}

func hasSensitiveDiag(diags []cst.Diagnostic) bool {
	for _, d := range diags {
		if d.Code == DiagCodeSensitiveLeak {
			return true
		}
	}
	return false
}

func formatDiags(diags []cst.Diagnostic) string {
	var sb strings.Builder
	for _, d := range diags {
		sb.WriteString(d.String())
		sb.WriteByte('\n')
	}
	return sb.String()
}

func TestExtractExamplesDeterminismAndRedaction(t *testing.T) {
	prog, err := sir.CheckDir("../..", sir.CheckOptions{})
	if err != nil {
		t.Fatalf("sir.CheckDir failed: %v", err)
	}
	if cst.HasErrors(prog.Diagnostics) {
		t.Fatalf("unexpected SIR errors in examples:\n%s", formatDiags(prog.Diagnostics))
	}

	g1, diags1 := Extract(prog, ExtractOptions{})
	g2, diags2 := Extract(prog, ExtractOptions{})

	if len(diags1) != 0 {
		t.Fatalf("expected ZERO %s diagnostics on examples/, got:\n%s", DiagCodeSensitiveLeak, formatDiags(diags1))
	}
	if len(diags2) != 0 {
		t.Fatalf("expected ZERO %s diagnostics on second run, got:\n%s", DiagCodeSensitiveLeak, formatDiags(diags2))
	}

	json1, err := RenderJSON(g1)
	if err != nil {
		t.Fatalf("RenderJSON run 1 failed: %v", err)
	}
	json2, err := RenderJSON(g2)
	if err != nil {
		t.Fatalf("RenderJSON run 2 failed: %v", err)
	}
	if !bytes.Equal(json1, json2) {
		t.Fatalf("RenderJSON is not byte-for-byte deterministic across runs")
	}
	if bytes.Contains(json1, []byte("\r")) {
		t.Fatalf("RenderJSON output contains CR (must be LF-only)")
	}

	var decoded SpecGraph
	if err := json.Unmarshal(json1, &decoded); err != nil {
		t.Fatalf("RenderJSON produced invalid JSON: %v", err)
	}
	if decoded.Schema != SchemaVersion {
		t.Fatalf("expected schemaVersion %q, got %q", SchemaVersion, decoded.Schema)
	}
	if decoded.Package.Name != "sheer-examples" {
		t.Fatalf("expected package name %q, got %q", "sheer-examples", decoded.Package.Name)
	}

	md1 := RenderMarkdown(g1)
	md2 := RenderMarkdown(g2)
	if md1 != md2 {
		t.Fatalf("RenderMarkdown is not byte-for-byte deterministic across runs")
	}
	if strings.Contains(md1, "\r") {
		t.Fatalf("RenderMarkdown output contains CR (must be LF-only)")
	}

	jsonStr := string(json1)

	// Verify test/external/std modules are excluded by default.
	for _, m := range g1.Modules {
		if strings.HasPrefix(m.Path, "std.") {
			t.Fatalf("unexpected std module %q included by default", m.Path)
		}
		if strings.HasPrefix(m.Path, "ext.") {
			t.Fatalf("unexpected external module %q included by default", m.Path)
		}
		if strings.HasSuffix(m.File, "_test.sheer") {
			t.Fatalf("unexpected test module %q included by default", m.Path)
		}
	}

	// Verify modules are sorted deterministically by path.
	for i := 1; i < len(g1.Modules); i++ {
		if g1.Modules[i-1].Path >= g1.Modules[i].Path {
			t.Fatalf("modules not strictly sorted: %q >= %q", g1.Modules[i-1].Path, g1.Modules[i].Path)
		}
	}

	// Verify sensitive_and_doc redaction: CustomerSecret private sensitive fields omitted,
	// ApiToken where clause and inner type redacted.
	if strings.Contains(jsonStr, "passwordHash") || strings.Contains(jsonStr, "taxId") {
		t.Fatalf("sensitive private fields leaked into SpecGraph JSON")
	}
	if strings.Contains(md1, "passwordHash") || strings.Contains(md1, "taxId") {
		t.Fatalf("sensitive private fields leaked into Markdown")
	}
	if strings.Contains(jsonStr, "value.len() >= 16") || strings.Contains(md1, "value.len() >= 16") {
		t.Fatalf("@sensitive ApiToken where predicate leaked into output")
	}

	var foundApiToken, foundCustomerSecret bool
	for _, m := range g1.Modules {
		if m.Path != "examples.domain.sensitive_and_doc" {
			continue
		}
		for _, typ := range m.Types {
			switch typ.Name {
			case "ApiToken":
				foundApiToken = true
				if !typ.Sensitive || !typ.Redacted {
					t.Fatalf("expected ApiToken sensitive=true redacted=true, got %+v", typ)
				}
				if typ.Where == nil || !typ.Where.Redacted || typ.Where.Expr != RedactedSensitiveExpr {
					t.Fatalf("expected ApiToken where redacted, got %+v", typ.Where)
				}
			case "CustomerSecret":
				foundCustomerSecret = true
				if len(typ.Fields) != 2 {
					t.Fatalf("expected 2 public fields on CustomerSecret, got %d: %+v", len(typ.Fields), typ.Fields)
				}
				if typ.OmittedPrivateCount != 2 {
					t.Fatalf("expected OmittedPrivateCount=2 on CustomerSecret, got %d", typ.OmittedPrivateCount)
				}
				for _, f := range typ.Fields {
					if f.Name == "passwordHash" || f.Name == "taxId" {
						t.Fatalf("private sensitive field %q present on CustomerSecret", f.Name)
					}
				}
			}
		}
	}
	if !foundApiToken || !foundCustomerSecret {
		t.Fatalf("expected ApiToken and CustomerSecret in examples.domain.sensitive_and_doc")
	}

	// Verify EffectGraph & Mermaid diagram exist.
	if len(g1.EffectGraph.CallEdges) == 0 {
		t.Fatalf("expected non-empty EffectGraph.CallEdges for examples/")
	}
	if len(g1.EffectGraph.WiringEdges) == 0 {
		t.Fatalf("expected non-empty EffectGraph.WiringEdges for examples/")
	}
	if !strings.Contains(md1, "```mermaid\nflowchart LR\n") {
		t.Fatalf("expected Mermaid flowchart LR in RenderMarkdown output")
	}

	// Verify optional inclusion flags include std/external/tests deterministically.
	gAll, _ := Extract(prog, ExtractOptions{IncludeStd: true, IncludeExternal: true, IncludeTests: true})
	var hasStd, hasExt, hasTest bool
	for _, m := range gAll.Modules {
		if strings.HasPrefix(m.Path, "std.") {
			hasStd = true
		}
		if strings.HasPrefix(m.Path, "ext.") {
			hasExt = true
		}
		if strings.HasSuffix(m.File, "_test.sheer") {
			hasTest = true
		}
	}
	if !hasStd || !hasExt || !hasTest {
		t.Fatalf("expected IncludeStd/IncludeExternal/IncludeTests to include all kinds (std=%v ext=%v test=%v)", hasStd, hasExt, hasTest)
	}
}

// -----------------------------------------------------------------------------
// P0-8 Dedicated Negative & Positive Regression Tests
// -----------------------------------------------------------------------------

func TestSensitiveP08Case1_TypeWrapperInnerTypeTaint(t *testing.T) {
	t.Run("non_sensitive_pub_wrapper", func(t *testing.T) {
		src := `module test.sens.wrap1

@sensitive
pub type ApiToken(String) where value.len() >= 16

pub type Wrap(ApiToken)
`
		prog := checkSingle(t, src, sir.LayerDomain)
		_, diags := Extract(prog, ExtractOptions{})
		if !hasSensitiveDiag(diags) {
			t.Fatalf("expected %s for pub type Wrap(ApiToken), got none", DiagCodeSensitiveLeak)
		}
	})

	t.Run("private_wrapper_leaked_via_pub_fn", func(t *testing.T) {
		src := `module test.sens.wrap2

@sensitive
pub type ApiToken(String) where value.len() >= 16

type Wrap(ApiToken)

pub fn leakWrap(w: Wrap) -> Wrap {
    return w
}
`
		prog := checkSingle(t, src, sir.LayerDomain)
		_, diags := Extract(prog, ExtractOptions{})
		if !hasSensitiveDiag(diags) {
			t.Fatalf("expected %s for pub fn returning Wrap(ApiToken), got none", DiagCodeSensitiveLeak)
		}
	})
}

func TestSensitiveP08Case2_UserGenericArgTaint(t *testing.T) {
	t.Run("user_generic_struct_holding_T", func(t *testing.T) {
		src := `module test.sens.gen1

@sensitive
pub type ApiToken(String) where value.len() >= 16

pub struct Env2<T> {
    pub v: T,
}

pub fn leakEnv(e: Env2<ApiToken>) -> Env2<ApiToken> {
    return e
}
`
		prog := checkSingle(t, src, sir.LayerDomain)
		_, diags := Extract(prog, ExtractOptions{})
		if !hasSensitiveDiag(diags) {
			t.Fatalf("expected %s for Env2<ApiToken> return, got none", DiagCodeSensitiveLeak)
		}
	})

	t.Run("user_generic_field_on_pub_struct", func(t *testing.T) {
		src := `module test.sens.gen2

@sensitive
pub type ApiToken(String) where value.len() >= 16

pub struct Env2<T> {
    pub v: T,
}

pub struct Payload {
    pub env: Env2<ApiToken>,
}
`
		prog := checkSingle(t, src, sir.LayerDomain)
		_, diags := Extract(prog, ExtractOptions{})
		if !hasSensitiveDiag(diags) {
			t.Fatalf("expected %s for pub field Env2<ApiToken>, got none", DiagCodeSensitiveLeak)
		}
	})
}

func TestSensitiveP08Case3_DirectCallbackPolarity(t *testing.T) {
	src := `module test.sens.cb_direct

@sensitive
pub type ApiToken(String) where value.len() >= 16

pub fn f(cb: fn(ApiToken) -> Unit) {
}
`
	prog := checkSingle(t, src, sir.LayerDomain)
	_, diags := Extract(prog, ExtractOptions{})
	if !hasSensitiveDiag(diags) {
		t.Fatalf("expected %s for pub fn f(cb: fn(ApiToken) -> Unit), got none", DiagCodeSensitiveLeak)
	}
}

func TestSensitiveP08Case4_OptionCallbackContainer(t *testing.T) {
	src := `module test.sens.cb_option

@sensitive
pub type ApiToken(String) where value.len() >= 16

pub fn f(cb: Option<fn(ApiToken) -> Unit>) {
}
`
	prog := checkSingle(t, src, sir.LayerDomain)
	_, diags := Extract(prog, ExtractOptions{})
	if !hasSensitiveDiag(diags) {
		t.Fatalf("expected %s for pub fn f(cb: Option<fn(ApiToken) -> Unit>), got none", DiagCodeSensitiveLeak)
	}
}

func TestSensitiveP08Case5_ListAndCompositeCallbackContainers(t *testing.T) {
	t.Run("list_callback_container", func(t *testing.T) {
		src := `module test.sens.cb_list

@sensitive
pub type ApiToken(String) where value.len() >= 16

pub fn g(cbs: List<fn(ApiToken) -> Unit>) {
}
`
		prog := checkSingle(t, src, sir.LayerDomain)
		_, diags := Extract(prog, ExtractOptions{})
		if !hasSensitiveDiag(diags) {
			t.Fatalf("expected %s for pub fn g(cbs: List<fn(ApiToken) -> Unit>), got none", DiagCodeSensitiveLeak)
		}
	})

	t.Run("struct_holding_callback", func(t *testing.T) {
		src := `module test.sens.cb_struct

@sensitive
pub type ApiToken(String) where value.len() >= 16

pub struct Hook {
    onToken: fn(ApiToken) -> Unit,
}

pub fn register(h: Hook) {
}
`
		prog := checkSingle(t, src, sir.LayerDomain)
		_, diags := Extract(prog, ExtractOptions{})
		if !hasSensitiveDiag(diags) {
			t.Fatalf("expected %s for struct holding callback fn(ApiToken) -> Unit, got none", DiagCodeSensitiveLeak)
		}
	})

	t.Run("enum_holding_callback", func(t *testing.T) {
		src := `module test.sens.cb_enum

@sensitive
pub type ApiToken(String) where value.len() >= 16

enum Sink {
    TokenCb(fn(ApiToken) -> Unit),
}

pub fn attach(s: Sink) {
}
`
		prog := checkSingle(t, src, sir.LayerDomain)
		_, diags := Extract(prog, ExtractOptions{})
		if !hasSensitiveDiag(diags) {
			t.Fatalf("expected %s for enum holding callback fn(ApiToken) -> Unit, got none", DiagCodeSensitiveLeak)
		}
	})
}

func TestSensitiveP08Case6_IntraFnDirectValueAndFieldLeak(t *testing.T) {
	t.Run("return_self_value", func(t *testing.T) {
		src := `module test.sens.intra_val

@sensitive
pub type ApiToken(String) where value.len() >= 16

pub fn reveal(self: ApiToken) -> String {
    return self.value()
}
`
		prog := checkSingle(t, src, sir.LayerDomain)
		_, diags := Extract(prog, ExtractOptions{})
		if !hasSensitiveDiag(diags) {
			t.Fatalf("expected %s for return self.value(), got none", DiagCodeSensitiveLeak)
		}
	})

	t.Run("return_sensitive_field", func(t *testing.T) {
		src := `module test.sens.intra_field

pub struct CustomerSecret {
    pub id: String,
    @sensitive
    secretField: String,
}

pub fn revealField(self: CustomerSecret) -> String {
    return self.secretField
}
`
		prog := checkSingle(t, src, sir.LayerDomain)
		_, diags := Extract(prog, ExtractOptions{})
		if !hasSensitiveDiag(diags) {
			t.Fatalf("expected %s for return self.secretField, got none", DiagCodeSensitiveLeak)
		}
	})

	t.Run("return_interpolated_sensitive_field", func(t *testing.T) {
		src := `module test.sens.intra_interp

pub struct CustomerSecret {
    pub id: String,
    @sensitive
    secretField: String,
}

pub fn revealInterp(self: CustomerSecret) -> String {
    return "leak=${self.secretField}"
}
`
		prog := checkSingle(t, src, sir.LayerDomain)
		_, diags := Extract(prog, ExtractOptions{})
		if !hasSensitiveDiag(diags) {
			t.Fatalf("expected %s for interpolated sensitive field, got none", DiagCodeSensitiveLeak)
		}
	})
}

func TestSensitiveP08Case7_IntraFnIfAndMatchLeak(t *testing.T) {
	t.Run("if_expr_leak", func(t *testing.T) {
		src := `module test.sens.intra_if

@sensitive
pub type ApiToken(String) where value.len() >= 16

pub fn leakIf(self: ApiToken, b: Bool) -> String {
    let s = if b {
        self.value()
    } else {
        ""
    }
    return s
}
`
		prog := checkSingle(t, src, sir.LayerDomain)
		_, diags := Extract(prog, ExtractOptions{})
		if !hasSensitiveDiag(diags) {
			t.Fatalf("expected %s for if-expr taint leak, got none", DiagCodeSensitiveLeak)
		}
	})

	t.Run("match_expr_leak", func(t *testing.T) {
		src := `module test.sens.intra_match

@sensitive
pub type ApiToken(String) where value.len() >= 16

pub fn leakMatch(self: ApiToken, b: Bool) -> String {
    let s = match b {
        true => self.value(),
        false => "",
    }
    return s
}
`
		prog := checkSingle(t, src, sir.LayerDomain)
		_, diags := Extract(prog, ExtractOptions{})
		if !hasSensitiveDiag(diags) {
			t.Fatalf("expected %s for match-expr taint leak, got none", DiagCodeSensitiveLeak)
		}
	})
}

func TestSensitiveP08Case8_IntraFnLetMutReassignLeak(t *testing.T) {
	src := `module test.sens.intra_mut

@sensitive
pub type ApiToken(String) where value.len() >= 16

pub fn leakMut(self: ApiToken) -> String {
    let mut s = ""
    s = self.value()
    return s
}
`
	prog := checkSingle(t, src, sir.LayerDomain)
	_, diags := Extract(prog, ExtractOptions{})
	if !hasSensitiveDiag(diags) {
		t.Fatalf("expected %s for let mut reassignment leak, got none", DiagCodeSensitiveLeak)
	}
}

func TestSensitiveP08Case9_IntraFnMutOutParamLeak(t *testing.T) {
	t.Run("direct_mut_out_param", func(t *testing.T) {
		src := `module test.sens.intra_out

@sensitive
pub type ApiToken(String) where value.len() >= 16

pub fn leak(self: ApiToken, mut out: String) {
    out = self.value()
}
`
		prog := checkSingle(t, src, sir.LayerDomain)
		_, diags := Extract(prog, ExtractOptions{})
		if !hasSensitiveDiag(diags) {
			t.Fatalf("expected %s for mut out-parameter leak, got none", DiagCodeSensitiveLeak)
		}
	})

	t.Run("mut_list_push_out_param", func(t *testing.T) {
		src := `module test.sens.intra_out_list

@sensitive
pub type ApiToken(String) where value.len() >= 16

pub fn leakList(self: ApiToken, mut out: List<String>) {
    out.push(self.value())
}
`
		prog := checkSingle(t, src, sir.LayerDomain)
		_, diags := Extract(prog, ExtractOptions{})
		if !hasSensitiveDiag(diags) {
			t.Fatalf("expected %s for mut list push out-parameter leak, got none", DiagCodeSensitiveLeak)
		}
	})
}

func TestSensitiveP08Case10_ServiceLayerBlocksParamAndReturn(t *testing.T) {
	t.Run("service_layer_param_blocked", func(t *testing.T) {
		src := `module test.sens.svc_param

@sensitive
pub type ApiToken(String) where value.len() >= 16

pub fn accept(tok: ApiToken) {
}
`
		prog := checkSingle(t, src, sir.LayerService)
		_, diags := Extract(prog, ExtractOptions{})
		if !hasSensitiveDiag(diags) {
			t.Fatalf("expected %s for service-layer pub fn accepting ApiToken, got none", DiagCodeSensitiveLeak)
		}
	})

	t.Run("service_layer_no_ctor_exemption", func(t *testing.T) {
		src := `module test.sens.svc_ctor

pub struct CustomerSecret {
    pub id: String,
    @sensitive
    passwordHash: String,
}

pub fn CustomerSecret.create(id: String, hash: String) -> CustomerSecret {
    return CustomerSecret { id: id, passwordHash: hash }
}
`
		prog := checkSingle(t, src, sir.LayerService)
		_, diags := Extract(prog, ExtractOptions{})
		if !hasSensitiveDiag(diags) {
			t.Fatalf("expected %s for service-layer associated constructor (no exemption), got none", DiagCodeSensitiveLeak)
		}
	})
}

func TestSensitiveP08Case11_SameModuleConstructorAllowedInDomain(t *testing.T) {
	t.Run("allowed_S_OptionS_ResultSE", func(t *testing.T) {
		src := `module test.sens.ctor_ok

pub struct CustomerSecret {
    pub id: String,
    @sensitive
    passwordHash: String,
}

pub fn CustomerSecret.create(id: String, hash: String) -> CustomerSecret {
    return CustomerSecret { id: id, passwordHash: hash }
}

pub fn CustomerSecret.tryCreate(id: String, hash: String) -> Option<CustomerSecret> {
    if hash.len() == 0 {
        return None
    }
    return Some(CustomerSecret { id: id, passwordHash: hash })
}

pub fn CustomerSecret.parse(id: String, hash: String) -> Result<CustomerSecret, String> {
    if hash.len() == 0 {
        return Err("empty")
    }
    return Ok(CustomerSecret { id: id, passwordHash: hash })
}
`
		prog := checkSingle(t, src, sir.LayerDomain)
		_, diags := Extract(prog, ExtractOptions{})
		if len(diags) != 0 {
			t.Fatalf("expected ZERO diagnostics for same-module domain constructors returning S/Option<S>/Result<S, String>, got:\n%s", formatDiags(diags))
		}
	})

	t.Run("rejected_sensitive_err_in_Result", func(t *testing.T) {
		src := `module test.sens.ctor_bad_err

@sensitive
pub type ApiToken(String) where value.len() >= 16

pub struct CustomerSecret {
    pub id: String,
    @sensitive
    passwordHash: String,
}

pub fn CustomerSecret.bad(id: String, hash: String) -> Result<CustomerSecret, ApiToken> {
    return Ok(CustomerSecret { id: id, passwordHash: hash })
}
`
		prog := checkSingle(t, src, sir.LayerDomain)
		_, diags := Extract(prog, ExtractOptions{})
		if !hasSensitiveDiag(diags) {
			t.Fatalf("expected %s when Result<S, E> has sensitive E, got none", DiagCodeSensitiveLeak)
		}
	})

	t.Run("rejected_free_fn_returning_sensitive", func(t *testing.T) {
		src := `module test.sens.free_fn_bad

pub struct CustomerSecret {
    pub id: String,
    @sensitive
    passwordHash: String,
}

pub fn makeSecret(id: String, hash: String) -> CustomerSecret {
    return CustomerSecret { id: id, passwordHash: hash }
}
`
		prog := checkSingle(t, src, sir.LayerDomain)
		_, diags := Extract(prog, ExtractOptions{})
		if !hasSensitiveDiag(diags) {
			t.Fatalf("expected %s for non-associated pub fn returning CustomerSecret, got none", DiagCodeSensitiveLeak)
		}
	})
}

func TestSensitiveP08Case12_ContractRedaction(t *testing.T) {
	src := `module test.sens.contracts

@sensitive
pub type ApiToken(String) where value.len() >= 16

pub struct CustomerSecret {
    pub id: String,
    @sensitive
    passwordHash: String,
}

pub fn checkTokenLen(self: ApiToken) -> Bool
    requires self.value().len() >= 16
    ensures result == (self.value().len() >= 16)
{
    return true
}

pub fn hasNonEmptyHash(self: CustomerSecret) -> Bool
    requires self.passwordHash.len() > 0
{
    return true
}
`
	prog := checkSingle(t, src, sir.LayerDomain)
	g, diags := Extract(prog, ExtractOptions{})
	if len(diags) != 0 {
		t.Fatalf("expected ZERO %s diagnostics (booleans, no secret leaked in return), got:\n%s",
			DiagCodeSensitiveLeak, formatDiags(diags))
	}

	jsonBytes, err := RenderJSON(g)
	if err != nil {
		t.Fatalf("RenderJSON failed: %v", err)
	}
	jsonStr := string(jsonBytes)
	md := RenderMarkdown(g)

	// Sensitive contract expressions must never appear raw in JSON or Markdown.
	for _, forbidden := range []string{"self.value()", "passwordHash"} {
		if strings.Contains(jsonStr, forbidden) {
			t.Fatalf("sensitive contract expression %q leaked into SpecGraph JSON:\n%s", forbidden, jsonStr)
		}
		if strings.Contains(md, forbidden) {
			t.Fatalf("sensitive contract expression %q leaked into Markdown:\n%s", forbidden, md)
		}
	}

	if !strings.Contains(jsonStr, RedactedSensitiveExpr) {
		t.Fatalf("expected %q in SpecGraph JSON", RedactedSensitiveExpr)
	}
	if !strings.Contains(md, RedactedSensitiveExpr) {
		t.Fatalf("expected %q in Markdown", RedactedSensitiveExpr)
	}

	// Verify structured Redacted: true fields on both methods' contracts.
	checkedCount := 0
	for _, m := range g.Modules {
		for _, typ := range m.Types {
			for _, meth := range typ.Methods {
				for _, r := range meth.Requires {
					if !r.Redacted || r.Expr != RedactedSensitiveExpr {
						t.Fatalf("expected redacted requires on %s.%s, got %+v", typ.Name, meth.Name, r)
					}
					checkedCount++
				}
				for _, e := range meth.Ensures {
					if !e.Redacted || e.Expr != RedactedSensitiveExpr {
						t.Fatalf("expected redacted ensures on %s.%s, got %+v", typ.Name, meth.Name, e)
					}
					checkedCount++
				}
			}
		}
	}
	if checkedCount != 3 {
		t.Fatalf("expected 3 redacted contract clauses, verified %d", checkedCount)
	}
}

func TestSensitiveCycleSafetyAndAdditionalVectors(t *testing.T) {
	t.Run("recursive_types_cycle_safe", func(t *testing.T) {
		src := `module test.sens.cycle

@sensitive
pub type ApiToken(String) where value.len() >= 16

pub struct NodeA {
    pub next: List<NodeB>,
}

pub struct NodeB {
    pub back: List<NodeA>,
    token: ApiToken,
}
`
		prog := checkSingle(t, src, sir.LayerDomain)
		// NodeA has pub field next: List<NodeB>, and NodeB has private field token: ApiToken.
		// Cycle-safe ContainsSensitive(NodeB) == true, so NodeA.next must trigger SHR-DOC-SENS-001!
		_, diags := Extract(prog, ExtractOptions{})
		if !hasSensitiveDiag(diags) {
			t.Fatalf("expected %s for cyclic struct exposing sensitive transitively, got none", DiagCodeSensitiveLeak)
		}
	})

	t.Run("pub_enum_variant_and_effect_op", func(t *testing.T) {
		src := `module test.sens.enum_eff

@sensitive
pub type ApiToken(String) where value.len() >= 16

pub enum Event {
    Auth(ApiToken),
}

pub effect Vault {
    fn readToken() -> ApiToken
}
`
		prog := checkSingle(t, src, sir.LayerWorkflow)
		_, diags := Extract(prog, ExtractOptions{})
		if len(diags) < 2 {
			t.Fatalf("expected at least 2 %s diagnostics (enum variant + effect op), got %d:\n%s",
				DiagCodeSensitiveLeak, len(diags), formatDiags(diags))
		}
	})

	t.Run("actor_sensitive_state_and_invariant_redaction", func(t *testing.T) {
		src := `module test.sens.actor_redaction

@sensitive
pub type ApiToken(String) where value.len() >= 16

pub actor KeyVault(initialKey: ApiToken, maxKeys: Int32)
    requires maxKeys >= 1
{
    state masterKey: ApiToken = initialKey
    state count: Int32 = 0

    invariant self.masterKey.value().len() >= 16
    invariant self.count >= 0 && self.count <= maxKeys

    @exclusive
    pub fn keyCount(self) -> Int32 {
        return self.count
    }
}
`
		prog := checkSingle(t, src, sir.LayerWorkflow)
		g, diags := Extract(prog, ExtractOptions{})
		if len(diags) != 0 {
			t.Fatalf("expected ZERO diagnostics for safe workflow actor KeyVault, got:\n%s", formatDiags(diags))
		}
		jsonBytes, err := RenderJSON(g)
		if err != nil {
			t.Fatalf("RenderJSON failed: %v", err)
		}
		jsonStr := string(jsonBytes)
		md := RenderMarkdown(g)
		if strings.Contains(jsonStr, "masterKey") || strings.Contains(md, "masterKey") {
			t.Fatalf("sensitive actor state name leaked into SpecGraph/Markdown")
		}
		if len(g.Modules) != 1 || len(g.Modules[0].Actors) != 1 {
			t.Fatalf("expected 1 actor in SpecGraph")
		}
		act := g.Modules[0].Actors[0]
		if len(act.States) != 2 || !act.States[0].Redacted || !act.States[0].Sensitive || act.States[1].Redacted {
			t.Fatalf("unexpected actor state redaction: %+v", act.States)
		}
		if len(act.Invariants) != 2 || !act.Invariants[0].Redacted || act.Invariants[0].Expr != RedactedSensitiveExpr || act.Invariants[1].Redacted {
			t.Fatalf("unexpected actor invariant redaction: %+v", act.Invariants)
		}
	})
}

// -----------------------------------------------------------------------------
// P1-3 Regression Tests: @sensitive leaks through `impl` methods
// -----------------------------------------------------------------------------

func TestSensitiveP13_ImplMethodLeaks(t *testing.T) {
	t.Run("domain_impl_show_value_leak", func(t *testing.T) {
		src := `module test.sens.p13_dom_show

@sensitive
pub type ApiToken(String) where value.len() >= 16

pub interface Show {
    fn show(self) -> String
}

impl Show for ApiToken {
    fn show(self) -> String {
        return self.value()
    }
}
`
		prog := checkSingle(t, src, sir.LayerDomain)
		_, diags := Extract(prog, ExtractOptions{})
		if !hasSensitiveDiag(diags) {
			t.Fatalf("expected %s for domain impl Show for ApiToken returning self.value(), got none", DiagCodeSensitiveLeak)
		}
	})

	t.Run("service_impl_show_value_leak", func(t *testing.T) {
		src := `module test.sens.p13_svc_show

@sensitive
pub type ApiToken(String) where value.len() >= 16

pub interface Show {
    fn show(self) -> String
}

impl Show for ApiToken {
    fn show(self) -> String {
        return self.value()
    }
}
`
		prog := checkSingle(t, src, sir.LayerService)
		_, diags := Extract(prog, ExtractOptions{})
		if !hasSensitiveDiag(diags) {
			t.Fatalf("expected %s for service impl Show for ApiToken returning self.value(), got none", DiagCodeSensitiveLeak)
		}
	})

	t.Run("impl_method_returning_sensitive_type", func(t *testing.T) {
		src := `module test.sens.p13_ret_sens

@sensitive
pub type ApiToken(String) where value.len() >= 16

pub struct Holder {
    token: ApiToken,
}

interface Producer {
    fn produce(self) -> ApiToken
}

impl Producer for Holder {
    fn produce(self) -> ApiToken {
        return self.token
    }
}
`
		prog := checkSingle(t, src, sir.LayerDomain)
		_, diags := Extract(prog, ExtractOptions{})
		if !hasSensitiveDiag(diags) {
			t.Fatalf("expected %s for impl method returning sensitive ApiToken, got none", DiagCodeSensitiveLeak)
		}
	})

	t.Run("impl_method_accepting_sensitive_callback", func(t *testing.T) {
		src := `module test.sens.p13_cb

@sensitive
pub type ApiToken(String) where value.len() >= 16

pub struct Runner {
    pub id: String,
}

interface Hook {
    fn run(self, cb: fn(ApiToken) -> Unit)
}

impl Hook for Runner {
    fn run(self, cb: fn(ApiToken) -> Unit) {
    }
}
`
		prog := checkSingle(t, src, sir.LayerDomain)
		_, diags := Extract(prog, ExtractOptions{})
		if !hasSensitiveDiag(diags) {
			t.Fatalf("expected %s for impl method accepting callback fn(ApiToken) -> Unit, got none", DiagCodeSensitiveLeak)
		}
	})

	t.Run("impl_method_secret_field_let_mut_out_param_and_closure", func(t *testing.T) {
		src := `module test.sens.p13_intra

pub struct CustomerSecret {
    pub id: String,
    @sensitive
    secretField: String,
}

pub interface Dumper {
    fn dumpField(self) -> String
    fn dumpMut(self) -> String
    fn dumpOut(self, mut out: String)
    fn dumpClosure(self) -> String
}

impl Dumper for CustomerSecret {
    fn dumpField(self) -> String {
        return self.secretField
    }

    fn dumpMut(self) -> String {
        let mut s = ""
        s = self.secretField
        return s
    }

    fn dumpOut(self, mut out: String) {
        out = self.secretField
    }

    fn dumpClosure(self) -> String {
        let g = () => self.secretField
        return g()
    }
}
`
		prog := checkSingle(t, src, sir.LayerDomain)
		_, diags := Extract(prog, ExtractOptions{})
		if len(diags) < 4 {
			t.Fatalf("expected at least 4 %s diagnostics across impl method leaks, got %d:\n%s",
				DiagCodeSensitiveLeak, len(diags), formatDiags(diags))
		}
	})

	t.Run("legitimate_non_leaking_impl_method_allowed", func(t *testing.T) {
		src := `module test.sens.p13_clean

@sensitive
pub type ApiToken(String) where value.len() >= 16

pub interface Tagged {
    fn tag(self) -> String
}

impl Tagged for ApiToken {
    fn tag(self) -> String {
        return "redacted"
    }
}
`
		prog := checkSingle(t, src, sir.LayerDomain)
		_, diags := Extract(prog, ExtractOptions{})
		if len(diags) != 0 {
			t.Fatalf("expected ZERO diagnostics for non-leaking domain impl method, got:\n%s", formatDiags(diags))
		}
	})

	t.Run("impl_method_contract_redaction", func(t *testing.T) {
		src := `module test.sens.p13_contract_redact

@sensitive
pub type ApiToken(String) where value.len() >= 16

pub interface Checkable {
    fn ok(self) -> Bool
}

impl Checkable for ApiToken {
    fn ok(self) -> Bool
        requires self.value().len() >= 16
        ensures result == (self.value().len() >= 16)
    {
        return true
    }
}
`
		prog := checkSingle(t, src, sir.LayerDomain)
		g, diags := Extract(prog, ExtractOptions{})
		if len(diags) != 0 {
			t.Fatalf("expected ZERO diagnostics for non-leaking impl method with sensitive contracts, got:\n%s", formatDiags(diags))
		}
		jsonBytes, err := RenderJSON(g)
		if err != nil {
			t.Fatalf("RenderJSON failed: %v", err)
		}
		jsonStr := string(jsonBytes)
		md := RenderMarkdown(g)
		if strings.Contains(jsonStr, "self.value()") || strings.Contains(md, "self.value()") {
			t.Fatalf("sensitive contract on impl method leaked into SpecGraph/Markdown:\nJSON:\n%s\nMD:\n%s", jsonStr, md)
		}
		if !strings.Contains(jsonStr, RedactedSensitiveExpr) || !strings.Contains(md, RedactedSensitiveExpr) {
			t.Fatalf("expected %q in SpecGraph JSON and Markdown for redacted impl method contracts", RedactedSensitiveExpr)
		}
	})
}

// -----------------------------------------------------------------------------
// P1-4 Regression Tests: Leaks through local closures
// -----------------------------------------------------------------------------

func TestSensitiveP14_LocalClosureLeaks(t *testing.T) {
	t.Run("let_closure_then_call", func(t *testing.T) {
		src := `module test.sens.p14_let_call

@sensitive
pub type ApiToken(String) where value.len() >= 16

pub fn leak(t: ApiToken) -> String {
    let g = () => t.value()
    return g()
}
`
		prog := checkSingle(t, src, sir.LayerDomain)
		_, diags := Extract(prog, ExtractOptions{})
		if !hasSensitiveDiag(diags) {
			t.Fatalf("expected %s for `let g = () => t.value(); return g()`, got none", DiagCodeSensitiveLeak)
		}
	})

	t.Run("direct_iife", func(t *testing.T) {
		src := `module test.sens.p14_iife

@sensitive
pub type ApiToken(String) where value.len() >= 16

pub fn leak(t: ApiToken) -> String {
    return (() => t.value())()
}
`
		prog := checkSingle(t, src, sir.LayerDomain)
		_, diags := Extract(prog, ExtractOptions{})
		if !hasSensitiveDiag(diags) {
			t.Fatalf("expected %s for `return (() => t.value())()`, got none", DiagCodeSensitiveLeak)
		}
	})

	t.Run("nested_closure", func(t *testing.T) {
		src := `module test.sens.p14_nested

@sensitive
pub type ApiToken(String) where value.len() >= 16

pub fn leak(t: ApiToken) -> String {
    let f = () => () => t.value()
    return f()()
}
`
		prog := checkSingle(t, src, sir.LayerDomain)
		_, diags := Extract(prog, ExtractOptions{})
		if !hasSensitiveDiag(diags) {
			t.Fatalf("expected %s for `let f = () => () => t.value(); return f()()`, got none", DiagCodeSensitiveLeak)
		}
	})

	t.Run("block_body_closure_with_locals", func(t *testing.T) {
		src := `module test.sens.p14_block

@sensitive
pub type ApiToken(String) where value.len() >= 16

pub fn leak(t: ApiToken) -> String {
    let g = () => {
        let mut s = ""
        s = t.value()
        return s
    }
    return g()
}
`
		prog := checkSingle(t, src, sir.LayerDomain)
		_, diags := Extract(prog, ExtractOptions{})
		if !hasSensitiveDiag(diags) {
			t.Fatalf("expected %s for block-body closure leak, got none", DiagCodeSensitiveLeak)
		}
	})

	t.Run("let_mut_closure_reassigned", func(t *testing.T) {
		src := `module test.sens.p14_let_mut

@sensitive
pub type ApiToken(String) where value.len() >= 16

pub fn leak(t: ApiToken) -> String {
    let mut g = () => "safe"
    g = () => t.value()
    return g()
}
`
		prog := checkSingle(t, src, sir.LayerDomain)
		_, diags := Extract(prog, ExtractOptions{})
		if !hasSensitiveDiag(diags) {
			t.Fatalf("expected %s for let mut reassigned closure leak, got none", DiagCodeSensitiveLeak)
		}
	})

	t.Run("closure_through_if_and_match", func(t *testing.T) {
		src := `module test.sens.p14_if_match

@sensitive
pub type ApiToken(String) where value.len() >= 16

pub fn leakIf(t: ApiToken, b: Bool) -> String {
    let g = if b {
        () => t.value()
    } else {
        () => "safe"
    }
    return g()
}

pub fn leakMatch(t: ApiToken, b: Bool) -> String {
    let g = match b {
        true => () => t.value(),
        false => () => "safe",
    }
    return g()
}
`
		prog := checkSingle(t, src, sir.LayerDomain)
		_, diags := Extract(prog, ExtractOptions{})
		if len(diags) < 2 {
			t.Fatalf("expected at least 2 %s diagnostics for if/match closure leaks, got %d:\n%s",
				DiagCodeSensitiveLeak, len(diags), formatDiags(diags))
		}
	})

	t.Run("closure_with_tainted_arg", func(t *testing.T) {
		src := `module test.sens.p14_arg

@sensitive
pub type ApiToken(String) where value.len() >= 16

pub fn leakVar(t: ApiToken) -> String {
    let id = (x: String) => x
    return id(t.value())
}

pub fn leakIIFE(t: ApiToken) -> String {
    return ((x: String) => x)(t.value())
}
`
		prog := checkSingle(t, src, sir.LayerDomain)
		_, diags := Extract(prog, ExtractOptions{})
		if len(diags) < 2 {
			t.Fatalf("expected at least 2 %s diagnostics for closure argument taint leaks, got %d:\n%s",
				DiagCodeSensitiveLeak, len(diags), formatDiags(diags))
		}
	})

	t.Run("closure_to_mut_out_param", func(t *testing.T) {
		src := `module test.sens.p14_out_param

@sensitive
pub type ApiToken(String) where value.len() >= 16

pub fn leakOut(t: ApiToken, mut out: String) {
    let g = () => t.value()
    out = g()
}
`
		prog := checkSingle(t, src, sir.LayerDomain)
		_, diags := Extract(prog, ExtractOptions{})
		if !hasSensitiveDiag(diags) {
			t.Fatalf("expected %s for closure result assigned to mut out-param, got none", DiagCodeSensitiveLeak)
		}
	})

	t.Run("clean_closure_allowed", func(t *testing.T) {
		src := `module test.sens.p14_clean

@sensitive
pub type ApiToken(String) where value.len() >= 16

pub fn safe(t: ApiToken) -> String {
    let g = () => "safe"
    return g()
}

pub fn safeShadow(t: ApiToken) -> String {
    let s = "safe"
    let g = () => {
        let s = t.value()
        return "ok"
    }
    let _ = g()
    return s
}

pub fn safeIgnoreArg(t: ApiToken) -> String {
    let sink = (x: String) => "safe"
    return sink(t.value())
}
`
		prog := checkSingle(t, src, sir.LayerDomain)
		_, diags := Extract(prog, ExtractOptions{})
		if len(diags) != 0 {
			t.Fatalf("expected ZERO diagnostics for clean closures, got:\n%s", formatDiags(diags))
		}
	})
}

func TestExtractDoesNotDuplicateSirSensitiveDiagnostics(t *testing.T) {
	src := `module test.sens.nodup

@sensitive
pub type ApiToken(String) where value.len() >= 16

pub fn leak(t: ApiToken) -> String {
    return t.value()
}
`
	prog := checkSingle(t, src, sir.LayerDomain)
	sirCount := 0
	for _, d := range prog.Diagnostics {
		if d.Code == DiagCodeSensitiveLeak {
			sirCount++
		}
	}
	if sirCount != 1 {
		t.Fatalf("expected 1 %s in sir.CheckFiles diagnostics, got %d", DiagCodeSensitiveLeak, sirCount)
	}
	g, diags := Extract(prog, ExtractOptions{})
	if len(diags) != 1 || len(g.Diagnostics) != 1 {
		t.Fatalf("expected Extract to return 1 non-duplicated %s diagnostic, got diags=%d graph=%d",
			DiagCodeSensitiveLeak, len(diags), len(g.Diagnostics))
	}
}
