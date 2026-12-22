package vir

import (
	"fmt"
	"math"
	"math/big"
	"strconv"
	"strings"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/sir"
	"github.com/sheerlang/sheer/internal/stdembed"
)

// -----------------------------------------------------------------------------
// VC Kinds, Polarities, and Core Verification IR Types
// -----------------------------------------------------------------------------

// VCKind classifies a verification condition emitted by internal/vir.
type VCKind string

const (
	VCVacuity           VCKind = "VC-VACUITY" // VCPolaritySat
	VCWhere             VCKind = "VC-WHERE"
	VCAORTEOverflow     VCKind = "VC-AORTE-OVERFLOW"
	VCAORTEDivZero      VCKind = "VC-AORTE-DIVZERO"
	VCAORTEBounds       VCKind = "VC-AORTE-BOUNDS"
	VCAssert            VCKind = "VC-ASSERT"
	VCRequires          VCKind = "VC-REQUIRES"
	VCEnsures           VCKind = "VC-ENSURES"
	VCLoopInvInit       VCKind = "VC-LOOP-INV-INIT"
	VCLoopInvStep       VCKind = "VC-LOOP-INV-STEP"
	VCLoopDecreasesNeg  VCKind = "VC-LOOP-DECREASES-NONNEG"
	VCLoopDecreasesStep VCKind = "VC-LOOP-DECREASES-STEP"
	VCActorInit         VCKind = "VC-ACTOR-INIT"
	VCActorInv          VCKind = "VC-ACTOR-INV"
	VCLSPRequires       VCKind = "VC-LSP-REQUIRES"
	VCLSPEnsures        VCKind = "VC-LSP-ENSURES"
)

// VCPolarity determines whether a VC passes on UNSAT (validity proof) or SAT (non-vacuity).
type VCPolarity uint8

const (
	VCPolarityUnsat VCPolarity = iota // Prove Hypotheses => Goal by checking UNSAT(Hypotheses /\ !Goal)
	VCPolaritySat                     // Prove Hypotheses satisfiable by checking SAT(Hypotheses)
)

// String returns the canonical polarity label.
func (p VCPolarity) String() string {
	switch p {
	case VCPolarityUnsat:
		return "unsat"
	case VCPolaritySat:
		return "sat"
	default:
		return fmt.Sprintf("VCPolarity(%d)", uint8(p))
	}
}

// WitnessSym maps an SMT-LIB2 constant symbol back to a Sheer source variable/role
// for concrete counterexample decoding via `(get-value (...))`.
type WitnessSym struct {
	SMTSym     string   // e.g. "p_amount_0", "self_0", "state_available_0"
	Role       string   // "param" | "self" | "ctor_param" | "actor_state" | "effect_ret" | "result" | "value"
	SheerVar   string   // Source variable name
	Type       sir.Type // Semantic type for decoding
	ParamIndex int      // Positional index (>= 0 for params / ctor_params; -1 otherwise)
}

// SymDecl declares a VC-local SMT-LIB2 constant.
type SymDecl struct {
	Name string
	Sort string
	Type sir.Type
}

// VC represents a single self-contained SMT-LIB2 verification condition.
type VC struct {
	ID                string              // Deterministic: "<module>.<owner>#<index>:<kind>"
	Kind              VCKind
	Polarity          VCPolarity
	Module            string
	Package           string
	IsDependency      bool
	HostOp            stdembed.HostOpID   // Non-zero when VC originates from a closed Host ABI v1 declaration
	DeclName          string              // Owner declaration (e.g. "applyDiscount", "StockLedger.reserve")
	File              string
	Span              cst.Span
	Message           string
	Clause            *cst.ContractClause // Optional originating contract clause
	Decls             []SymDecl           // VC-local Skolem constants
	Hypotheses        []Expr              // Path conditions + TypeInv + assumed contracts
	Goal              Expr                // Omitted when Polarity == VCPolaritySat
	WitnessSyms       []WitnessSym        // Queried via (get-value (...)) on counterexample
	Script            string              // Ready-to-send SMT-LIB2 commands inside (push 1)/(pop 1)
	ExactForSat       bool                // M3: true ONLY when VC-VACUITY encoding is exact for SAT
	ExactUnderCap     bool                // M3: true ONLY when CappedRetryScript is fully exact under len<=2 cap
	CappedRetryScript string              // M3/P0-4: optional len<=2 fully unrolled retry script for VC-VACUITY
}

// -----------------------------------------------------------------------------
// ActorMachine & TLA+ Export Metadata
// -----------------------------------------------------------------------------

// TLAAction carries structured metadata for optional direct TLA+ export (`--emit-tla`).
type TLAAction struct {
	Name              string
	Params            []*sir.ParamInfo
	Requires          []*cst.ContractClause
	Ensures           []*cst.ContractClause
	Body              *cst.BlockExpr
	Supported         bool
	UnsupportedReason string
}

// ActorStateField describes a single mutable `state` field on an actor.
type ActorStateField struct {
	Name     string
	Type     sir.Type
	Init     Expr     // Lowered VIR initializer expression
	InitAST  cst.Expr // Original CST initializer for L3/TLA+ export
	Span     cst.Span
}

// ActorAction describes a single `@exclusive` transition method on an actor.
type ActorAction struct {
	ActionMod     string      // Actor module or same-module impl module
	ImplEffect    string      // "" for direct actor method; "Mod.Eff" for impl method
	Sig           *sir.FnSig  // Always IsExclusive == true
	NonSelfParams []*sir.ParamInfo
	Requires      []Expr      // Lowered VIR requires clauses
	Ensures       []Expr      // Lowered VIR ensures clauses
	BodyTLA       *TLAAction  // Nil when Body contains constructs outside TLA+ subset
}

// NonExclusiveNote documents a non-`@exclusive` method on an actor that L3 does not
// execute atomically (reported honestly per P0-6).
type NonExclusiveNote struct {
	MethodName string
	Span       cst.Span
	Reason     string // "degraded_to_l2_unbounded_effect_domain" | "degraded_to_l2_non_exclusive_orchestration"
}

// ActorMachine is the extracted state-machine representation of a Sheer `actor`
// consumed by both L2 verification and Wave 2B L3 / `--emit-tla`.
type ActorMachine struct {
	Module            string
	Name              string
	Package           string
	IsDependency      bool
	SkippedDependency bool
	File              string
	Span              cst.Span
	Decl             *cst.ActorDecl
	TypeInfo         *sir.TypeDeclInfo
	UnsupportedShape string             // Non-empty -> "degraded_to_l2_unsupported_actor_shape"
	CtorParams       []*sir.ParamInfo
	CtorRequires     []Expr
	States           []ActorStateField
	Invariants       []Expr
	ExclusiveActions []ActorAction      // ONLY @exclusive transitions (deterministic order)
	SkippedMethods   []NonExclusiveNote // Non-@exclusive methods reported honestly
}

// Program is the complete deterministic Verification IR produced by Lower.
type Program struct {
	Preamble    []string         // Deterministic SMT-LIB2 declarations (sorts, ADTs, shr_tdiv/tmod, helpers)
	VCs         []*VC            // Deterministic module -> decl -> VC order
	Actors      []*ActorMachine  // Deterministic module -> TypeOrder actor machines
	Diagnostics []cst.Diagnostic // Fail-closed static VIR errors (SHR-VERIFY-*)
	Registry    *TypeRegistry    // Shared monomorphized type table used to produce Preamble/VCs
}

// LowerOptions configures SIR -> VIR lowering.
type LowerOptions struct {
	// IncludeTests controls whether `*_test.sheer` modules are lowered into VCs and Actors.
	// Defaults to false per M6 (`sheer verify` skips `*_test.sheer` unless explicitly targeted).
	IncludeTests bool
	// TargetModules, if non-empty, restricts lowering to the linked reachability closure
	// rooted at modules whose Path is in this slice.
	TargetModules []string
	// VerifyDeps enables full L3 actor model checking on reachable external dependency actors
	// (in default mode, reachable dependency actors emit SkippedDependency stubs while L2
	// still proves all linked dependency VCs including VC-ACTOR-INIT and VC-ACTOR-INV).
	VerifyDeps bool
	// VerifyAll lowers all non-std production modules in prog.Modules (including unlinked
	// external modules) for both L2 and L3 verification.
	VerifyAll bool
	// ContractsOnly lowers module consts, type-wrapper `where` predicates, effect/interface
	// specs, and function/method/impl `requires`/`ensures` contracts (AoRTE, VC-VACUITY,
	// and `P implies Q` anti-vacuity) without unfolding function/loop bodies (`l2_algo_checked`).
	ContractsOnly bool
}

// -----------------------------------------------------------------------------
// VIR Expression AST (Typed S-Expression Terms)
// -----------------------------------------------------------------------------

// ExprKind identifies the kind of VIR SMT expression node.
type ExprKind uint8

const (
	ExprInvalid ExprKind = iota
	ExprBool
	ExprInt
	ExprFloat
	ExprString
	ExprSym
	ExprCall
	ExprLet
	ExprForall
	ExprExists
	ExprRaw
)

// LetBinding binds a local name to a value inside an ExprLet.
type LetBinding struct {
	Name  string
	Value Expr
	Type  sir.Type
}

// Expr is an immutable-by-convention VIR term that serializes directly to SMT-LIB2.
type Expr struct {
	Kind      ExprKind
	BoolVal   bool
	IntVal    *big.Int
	FloatBits uint64 // IEEE-754 bit pattern for ExprFloat
	StrVal    string // Raw Go UTF-8 bytes for ExprString, symbol name for ExprSym, raw SMT for ExprRaw
	Op        string // Operator / constructor / function name for ExprCall
	Args      []Expr // Arguments for ExprCall
	Bindings  []LetBinding
	Body      *Expr // Body for ExprLet, ExprForall, ExprExists
	Type      sir.Type

	// Bounded quantifier metadata (for ExprForall / ExprExists — M5 Skolemization & M3 Capped Unrolling).
	QVar      string
	QVarSort  string
	QElemType sir.Type
	QIsRange  bool
	QLo       *Expr
	QHi       *Expr
	QColl     *Expr
	QCollType sir.Type
}

// IsValid reports whether e is a populated expression node.
func (e Expr) IsValid() bool {
	return e.Kind != ExprInvalid
}

// BoolExpr returns a boolean literal expression.
func BoolExpr(v bool) Expr {
	return Expr{Kind: ExprBool, BoolVal: v, Type: sir.TypeBool}
}

// IntExpr returns an integer literal expression from int64.
func IntExpr(v int64) Expr {
	return Expr{Kind: ExprInt, IntVal: big.NewInt(v)}
}

// BigIntExpr returns an integer literal expression from *big.Int.
func BigIntExpr(v *big.Int) Expr {
	cp := new(big.Int)
	if v != nil {
		cp.Set(v)
	}
	return Expr{Kind: ExprInt, IntVal: cp}
}

// FloatExpr returns an IEEE-754 Float64 literal expression.
func FloatExpr(v float64) Expr {
	return Expr{Kind: ExprFloat, FloatBits: math.Float64bits(v), Type: sir.TypeFloat64}
}

// StringExpr returns a byte-encoded SMT string literal expression.
func StringExpr(s string) Expr {
	return Expr{Kind: ExprString, StrVal: s, Type: sir.TypeString}
}

// SymExpr returns a symbol reference expression.
func SymExpr(name string, t sir.Type) Expr {
	return Expr{Kind: ExprSym, StrVal: name, Type: t}
}

// RawExpr returns a raw SMT-LIB2 token expression (e.g. "(as seq.empty (Seq Int))").
func RawExpr(raw string, t sir.Type) Expr {
	return Expr{Kind: ExprRaw, StrVal: raw, Type: t}
}

// CallExpr returns an SMT-LIB2 function/operator application `(op args...)`.
func CallExpr(op string, t sir.Type, args ...Expr) Expr {
	return Expr{Kind: ExprCall, Op: op, Args: args, Type: t}
}

// LetExpr returns an SMT-LIB2 `(let ((k v) ...) body)` expression.
func LetExpr(bindings []LetBinding, body Expr) Expr {
	b := body
	return Expr{Kind: ExprLet, Bindings: bindings, Body: &b, Type: body.Type}
}

// RangeForallExpr constructs a range-bounded universal quantifier `forall v in lo..<hi => body`.
func RangeForallExpr(v string, elemType sir.Type, lo, hi, body Expr) Expr {
	loC, hiC, bodyC := lo, hi, body
	return Expr{
		Kind:      ExprForall,
		QVar:      v,
		QVarSort:  "Int",
		QElemType: elemType,
		QIsRange:  true,
		QLo:       &loC,
		QHi:       &hiC,
		Body:      &bodyC,
		Type:      sir.TypeBool,
	}
}

// RangeExistsExpr constructs a range-bounded existential quantifier `exists v in lo..<hi => body`.
func RangeExistsExpr(v string, elemType sir.Type, lo, hi, body Expr) Expr {
	loC, hiC, bodyC := lo, hi, body
	return Expr{
		Kind:      ExprExists,
		QVar:      v,
		QVarSort:  "Int",
		QElemType: elemType,
		QIsRange:  true,
		QLo:       &loC,
		QHi:       &hiC,
		Body:      &bodyC,
		Type:      sir.TypeBool,
	}
}

// CollForallExpr constructs a collection-bounded universal quantifier `forall v in coll => body`.
func CollForallExpr(v, elemSort string, elemType sir.Type, coll Expr, collType sir.Type, body Expr) Expr {
	collC, bodyC := coll, body
	return Expr{
		Kind:      ExprForall,
		QVar:      v,
		QVarSort:  elemSort,
		QElemType: elemType,
		QIsRange:  false,
		QColl:     &collC,
		QCollType: collType,
		Body:      &bodyC,
		Type:      sir.TypeBool,
	}
}

// CollExistsExpr constructs a collection-bounded existential quantifier `exists v in coll => body`.
func CollExistsExpr(v, elemSort string, elemType sir.Type, coll Expr, collType sir.Type, body Expr) Expr {
	collC, bodyC := coll, body
	return Expr{
		Kind:      ExprExists,
		QVar:      v,
		QVarSort:  elemSort,
		QElemType: elemType,
		QIsRange:  false,
		QColl:     &collC,
		QCollType: collType,
		Body:      &bodyC,
		Type:      sir.TypeBool,
	}
}

// Common expression constructors.
func Not(e Expr) Expr          { return CallExpr("not", sir.TypeBool, e) }
func Implies(a, b Expr) Expr   { return CallExpr("=>", sir.TypeBool, a, b) }
func Ite(c, t, e Expr) Expr    { return CallExpr("ite", t.Type, c, t, e) }
func Eq(a, b Expr) Expr        { return CallExpr("=", sir.TypeBool, a, b) }
func Neq(a, b Expr) Expr       { return Not(Eq(a, b)) }
func FPEq(a, b Expr) Expr      { return CallExpr("fp.eq", sir.TypeBool, a, b) }
func Lt(a, b Expr) Expr        { return CallExpr("<", sir.TypeBool, a, b) }
func Le(a, b Expr) Expr        { return CallExpr("<=", sir.TypeBool, a, b) }
func Gt(a, b Expr) Expr        { return CallExpr(">", sir.TypeBool, a, b) }
func Ge(a, b Expr) Expr        { return CallExpr(">=", sir.TypeBool, a, b) }
func Add(a, b Expr) Expr       { return CallExpr("+", a.Type, a, b) }
func Sub(a, b Expr) Expr       { return CallExpr("-", a.Type, a, b) }
func Mul(a, b Expr) Expr       { return CallExpr("*", a.Type, a, b) }
func TDiv(a, b Expr) Expr      { return CallExpr("shr_tdiv", a.Type, a, b) }
func TMod(a, b Expr) Expr      { return CallExpr("shr_tmod", a.Type, a, b) }
func Neg(a Expr) Expr          { return CallExpr("-", a.Type, a) }
func InI32(a Expr) Expr        { return CallExpr("shr_in_i32", sir.TypeBool, a) }
func InI64(a Expr) Expr        { return CallExpr("shr_in_i64", sir.TypeBool, a) }
func SeqLen(s Expr) Expr       { return CallExpr("seq.len", sir.TypeInt32, s) }
func SeqNth(s, i Expr, elemType sir.Type) Expr {
	return CallExpr("seq.nth", elemType, s, i)
}
func SeqUnit(v Expr) Expr { return CallExpr("seq.unit", nil, v) }
func SeqConcat(args ...Expr) Expr {
	if len(args) == 1 {
		return args[0]
	}
	return CallExpr("seq.++", args[0].Type, args...)
}
func SeqExtract(s, off, ln Expr) Expr { return CallExpr("seq.extract", s.Type, s, off, ln) }
func SeqContains(s, sub Expr) Expr    { return CallExpr("seq.contains", sir.TypeBool, s, sub) }
func SeqIndexOf(s, sub, off Expr) Expr {
	return CallExpr("seq.indexof", sir.TypeInt32, s, sub, off)
}
func StrLen(s Expr) Expr          { return CallExpr("str.len", sir.TypeInt32, s) }
func StrConcat(args ...Expr) Expr { return CallExpr("str.++", sir.TypeString, args...) }
func StrContains(s, sub Expr) Expr {
	return CallExpr("str.contains", sir.TypeBool, s, sub)
}
func StrPrefixOf(p, s Expr) Expr {
	return CallExpr("str.prefixof", sir.TypeBool, p, s)
}
func StrSuffixOf(suf, s Expr) Expr {
	return CallExpr("str.suffixof", sir.TypeBool, suf, s)
}
func StrReplaceAll(s, old, repl Expr) Expr {
	return CallExpr("str.replace_all", sir.TypeString, s, old, repl)
}
func StrIndexOf(s, sub, off Expr) Expr {
	return CallExpr("str.indexof", sir.TypeInt32, s, sub, off)
}
func StrAt(s, i Expr) Expr           { return CallExpr("str.at", sir.TypeString, s, i) }
func StrSubstr(s, off, ln Expr) Expr { return CallExpr("str.substr", sir.TypeString, s, off, ln) }
func StrToCode(s Expr) Expr          { return CallExpr("str.to_code", sir.TypeInt32, s) }
func StrFromCode(c Expr) Expr        { return CallExpr("str.from_code", sir.TypeString, c) }
func StrInByteRe(s Expr) Expr {
	return CallExpr("str.in_re", sir.TypeBool, s, SymExpr("shr_byte_re", nil))
}
func StrInUtf8Re(s Expr) Expr {
	return CallExpr("str.in_re", sir.TypeBool, s, SymExpr("shr_utf8_re", nil))
}

// And combines boolean expressions into a conjunction.
func And(args ...Expr) Expr {
	var flat []Expr
	for _, a := range args {
		if !a.IsValid() {
			continue
		}
		if a.Kind == ExprBool {
			if !a.BoolVal {
				return BoolExpr(false)
			}
			continue
		}
		if a.Kind == ExprCall && a.Op == "and" {
			flat = append(flat, a.Args...)
			continue
		}
		flat = append(flat, a)
	}
	switch len(flat) {
	case 0:
		return BoolExpr(true)
	case 1:
		return flat[0]
	default:
		return CallExpr("and", sir.TypeBool, flat...)
	}
}

// Or combines boolean expressions into a disjunction.
func Or(args ...Expr) Expr {
	var flat []Expr
	for _, a := range args {
		if !a.IsValid() {
			continue
		}
		if a.Kind == ExprBool {
			if a.BoolVal {
				return BoolExpr(true)
			}
			continue
		}
		if a.Kind == ExprCall && a.Op == "or" {
			flat = append(flat, a.Args...)
			continue
		}
		flat = append(flat, a)
	}
	switch len(flat) {
	case 0:
		return BoolExpr(false)
	case 1:
		return flat[0]
	default:
		return CallExpr("or", sir.TypeBool, flat...)
	}
}

// -----------------------------------------------------------------------------
// SMT-LIB2 Formatting
// -----------------------------------------------------------------------------

// FormatStringLiteral formats Go UTF-8 bytes as a portable SMT-LIB2 v2.6 string
// literal using byte-per-char `[0x00..0xFF]` encoding (matching String.len() byte length).
func FormatStringLiteral(s string) string {
	var b strings.Builder
	b.Grow(len(s) + 2)
	b.WriteByte('"')
	for i := 0; i < len(s); i++ {
		c := s[i]
		switch {
		case c == '"':
			b.WriteString(`""`)
		case c == '\\':
			b.WriteString(`\u{5c}`)
		case c >= 0x20 && c <= 0x7e:
			b.WriteByte(c)
		default:
			fmt.Fprintf(&b, `\u{%02x}`, c)
		}
	}
	b.WriteByte('"')
	return b.String()
}

// FormatFloat64Bits formats an IEEE-754 Float64 bit pattern as an exact portable
// SMT-LIB2 floating-point literal `(fp #bS #bEXP #bSIG)`.
func FormatFloat64Bits(bits uint64) string {
	sign := (bits >> 63) & 1
	exp := (bits >> 52) & 0x7ff
	sig := bits & 0xfffffffffffff
	return fmt.Sprintf("(fp #b%01b #b%011b #b%052b)", sign, exp, sig)
}

// FormatFloat64Literal formats a Go float64 as an exact SMT-LIB2 FP literal.
func FormatFloat64Literal(v float64) string {
	return FormatFloat64Bits(math.Float64bits(v))
}

// FormatBigInt formats a *big.Int as a valid SMT-LIB2 integer term (`(- N)` when negative).
func FormatBigInt(v *big.Int) string {
	if v == nil {
		return "0"
	}
	if v.Sign() < 0 {
		abs := new(big.Int).Neg(v)
		return "(- " + abs.String() + ")"
	}
	return v.String()
}

// CollQuantAccessors supplies datatype selector/constructor names needed when
// serializing non-Skolemized collection quantifiers over Set<T> and Map<K, V>.
type CollQuantAccessors struct {
	SetSeq    func(sir.Type) string
	MapAccess func(collType, elemType sir.Type) (keysSel, valsSel, entryCtor string)
}

// SMT serializes e into canonical SMT-LIB2 syntax.
func (e Expr) SMT() string {
	var b strings.Builder
	e.writeSMT(&b, nil)
	return b.String()
}

// SMTWithSeqAccessor serializes e into canonical SMT-LIB2 syntax, using setSeqAccessor
// to extract the underlying `(Seq ...)` from a `Set` term inside non-Skolemized quantifiers.
func (e Expr) SMTWithSeqAccessor(setSeqAccessor func(sir.Type) string) string {
	var acc *CollQuantAccessors
	if setSeqAccessor != nil {
		acc = &CollQuantAccessors{SetSeq: setSeqAccessor}
	}
	var b strings.Builder
	e.writeSMT(&b, acc)
	return b.String()
}

// SMTWithCollAccessors serializes e into canonical SMT-LIB2 syntax using acc for
// Set and Map collection quantifiers.
func (e Expr) SMTWithCollAccessors(acc *CollQuantAccessors) string {
	var b strings.Builder
	e.writeSMT(&b, acc)
	return b.String()
}

func (e Expr) writeSMT(b *strings.Builder, acc *CollQuantAccessors) {
	switch e.Kind {
	case ExprBool:
		if e.BoolVal {
			b.WriteString("true")
		} else {
			b.WriteString("false")
		}
	case ExprInt:
		b.WriteString(FormatBigInt(e.IntVal))
	case ExprFloat:
		b.WriteString(FormatFloat64Bits(e.FloatBits))
	case ExprString:
		b.WriteString(FormatStringLiteral(e.StrVal))
	case ExprSym, ExprRaw:
		b.WriteString(e.StrVal)
	case ExprCall:
		if len(e.Args) == 0 {
			b.WriteString(e.Op)
			return
		}
		b.WriteByte('(')
		b.WriteString(e.Op)
		for _, arg := range e.Args {
			b.WriteByte(' ')
			arg.writeSMT(b, acc)
		}
		b.WriteByte(')')
	case ExprLet:
		if len(e.Bindings) == 0 {
			if e.Body != nil {
				e.Body.writeSMT(b, acc)
			}
			return
		}
		b.WriteString("(let (")
		for i, bind := range e.Bindings {
			if i > 0 {
				b.WriteByte(' ')
			}
			b.WriteByte('(')
			b.WriteString(bind.Name)
			b.WriteByte(' ')
			bind.Value.writeSMT(b, acc)
			b.WriteByte(')')
		}
		b.WriteString(") ")
		if e.Body != nil {
			e.Body.writeSMT(b, acc)
		}
		b.WriteByte(')')
	case ExprForall, ExprExists:
		qOp := "forall"
		comb := "=>"
		if e.Kind == ExprExists {
			qOp = "exists"
			comb = "and"
		}
		if e.QIsRange {
			b.WriteByte('(')
			b.WriteString(qOp)
			b.WriteString(" ((")
			b.WriteString(e.QVar)
			b.WriteString(" Int)) (")
			b.WriteString(comb)
			b.WriteString(" (and (<= ")
			if e.QLo != nil {
				e.QLo.writeSMT(b, acc)
			} else {
				b.WriteByte('0')
			}
			b.WriteByte(' ')
			b.WriteString(e.QVar)
			b.WriteString(") (< ")
			b.WriteString(e.QVar)
			b.WriteByte(' ')
			if e.QHi != nil {
				e.QHi.writeSMT(b, acc)
			} else {
				b.WriteByte('0')
			}
			b.WriteString(")) ")
			if e.Body != nil {
				e.Body.writeSMT(b, acc)
			} else {
				b.WriteString("true")
			}
			b.WriteString("))")
			return
		}
		// Collection quantifier: iterate index __qi over underlying (Seq ...), or Map keys/vals.
		idxVar := "__qi_" + e.QVar
		collExpr := Expr{}
		if e.QColl != nil {
			collExpr = *e.QColl
		}
		if _, _, isMap := sir.IsMapType(e.QCollType); isMap && acc != nil && acc.MapAccess != nil {
			keysSel, valsSel, entryCtor := acc.MapAccess(e.QCollType, e.QElemType)
			if keysSel != "" && valsSel != "" && entryCtor != "" {
				ksExpr := CallExpr(keysSel, nil, collExpr)
				vsExpr := CallExpr(valsSel, nil, collExpr)
				b.WriteByte('(')
				b.WriteString(qOp)
				b.WriteString(" ((")
				b.WriteString(idxVar)
				b.WriteString(" Int)) (")
				b.WriteString(comb)
				b.WriteString(" (and (<= 0 ")
				b.WriteString(idxVar)
				b.WriteString(") (< ")
				b.WriteString(idxVar)
				b.WriteString(" (seq.len ")
				ksExpr.writeSMT(b, acc)
				b.WriteString("))) (let ((")
				b.WriteString(e.QVar)
				b.WriteString(" (")
				b.WriteString(entryCtor)
				b.WriteString(" (seq.nth ")
				ksExpr.writeSMT(b, acc)
				b.WriteByte(' ')
				b.WriteString(idxVar)
				b.WriteString(") (seq.nth ")
				vsExpr.writeSMT(b, acc)
				b.WriteByte(' ')
				b.WriteString(idxVar)
				b.WriteString(")))) ")
				if e.Body != nil {
					e.Body.writeSMT(b, acc)
				} else {
					b.WriteString("true")
				}
				b.WriteString(")))")
				return
			}
		}
		seqExpr := collExpr
		if _, isSet := sir.IsSetType(e.QCollType); isSet && acc != nil && acc.SetSeq != nil {
			if sAcc := acc.SetSeq(e.QCollType); sAcc != "" {
				seqExpr = CallExpr(sAcc, nil, seqExpr)
			}
		}
		b.WriteByte('(')
		b.WriteString(qOp)
		b.WriteString(" ((")
		b.WriteString(idxVar)
		b.WriteString(" Int)) (")
		b.WriteString(comb)
		b.WriteString(" (and (<= 0 ")
		b.WriteString(idxVar)
		b.WriteString(") (< ")
		b.WriteString(idxVar)
		b.WriteString(" (seq.len ")
		seqExpr.writeSMT(b, acc)
		b.WriteString("))) (let ((")
		b.WriteString(e.QVar)
		b.WriteString(" (seq.nth ")
		seqExpr.writeSMT(b, acc)
		b.WriteByte(' ')
		b.WriteString(idxVar)
		b.WriteString("))) ")
		if e.Body != nil {
			e.Body.writeSMT(b, acc)
		} else {
			b.WriteString("true")
		}
		b.WriteString(")))")
	default:
		b.WriteString("false")
	}
}

// SanitizeIdent converts an arbitrary Sheer module/type/variable identifier into a
// deterministic, collision-free SMT-LIB2 simple symbol fragment.
func SanitizeIdent(s string) string {
	var b strings.Builder
	b.Grow(len(s))
	for i := 0; i < len(s); i++ {
		c := s[i]
		if (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') {
			b.WriteByte(c)
		} else if c == '_' {
			b.WriteString("_u")
		} else if c == '.' {
			b.WriteString("_d")
		} else {
			b.WriteString("_x")
			b.WriteString(strconv.FormatInt(int64(c), 16))
		}
	}
	if b.Len() == 0 {
		return "empty"
	}
	return b.String()
}

// SubstExpr replaces free occurrences of symName with replacement in e.
func SubstExpr(e Expr, symName string, replacement Expr) Expr {
	switch e.Kind {
	case ExprSym:
		if e.StrVal == symName {
			return replacement
		}
		return e
	case ExprCall:
		if len(e.Args) == 0 {
			return e
		}
		args := make([]Expr, len(e.Args))
		changed := false
		for i, a := range e.Args {
			na := SubstExpr(a, symName, replacement)
			args[i] = na
			if !exprShallowEqual(na, a) {
				changed = true
			}
		}
		if !changed {
			return e
		}
		out := e
		out.Args = args
		return out
	case ExprLet:
		shadowed := false
		binds := make([]LetBinding, len(e.Bindings))
		for i, bd := range e.Bindings {
			binds[i] = LetBinding{Name: bd.Name, Value: SubstExpr(bd.Value, symName, replacement), Type: bd.Type}
			if bd.Name == symName {
				shadowed = true
			}
		}
		out := e
		out.Bindings = binds
		if !shadowed && e.Body != nil {
			nb := SubstExpr(*e.Body, symName, replacement)
			out.Body = &nb
		}
		return out
	case ExprForall, ExprExists:
		out := e
		if e.QLo != nil {
			nl := SubstExpr(*e.QLo, symName, replacement)
			out.QLo = &nl
		}
		if e.QHi != nil {
			nh := SubstExpr(*e.QHi, symName, replacement)
			out.QHi = &nh
		}
		if e.QColl != nil {
			nc := SubstExpr(*e.QColl, symName, replacement)
			out.QColl = &nc
		}
		if e.QVar != symName && e.Body != nil {
			nb := SubstExpr(*e.Body, symName, replacement)
			out.Body = &nb
		}
		return out
	default:
		return e
	}
}

func exprShallowEqual(a, b Expr) bool {
	if a.Kind != b.Kind || a.BoolVal != b.BoolVal || a.FloatBits != b.FloatBits || a.StrVal != b.StrVal || a.Op != b.Op {
		return false
	}
	if a.Kind == ExprInt {
		if (a.IntVal == nil) != (b.IntVal == nil) {
			return false
		}
		if a.IntVal != nil && a.IntVal.Cmp(b.IntVal) != 0 {
			return false
		}
	}
	if len(a.Args) != len(b.Args) || len(a.Bindings) != len(b.Bindings) {
		return false
	}
	return len(a.Args) == 0 && len(a.Bindings) == 0 && a.Body == nil && b.Body == nil
}
