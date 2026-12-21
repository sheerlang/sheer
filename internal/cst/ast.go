package cst

import "fmt"

// Node is implemented by every CST/AST node.
type Node interface {
	NodeSpan() Span
}

// Decl is implemented by all top-level declarations.
type Decl interface {
	Node
	declNode()
}

// Stmt is implemented by all statements inside blocks.
type Stmt interface {
	Node
	stmtNode()
}

// Expr is implemented by all expressions.
type Expr interface {
	Node
	exprNode()
}

// TypeExpr is implemented by all type expressions.
type TypeExpr interface {
	Node
	typeExprNode()
}

// Pattern is implemented by all match and let patterns.
type Pattern interface {
	Node
	patternNode()
}

// File represents a complete parsed Sheer source file.
type File struct {
	Path    string
	Module  *ModuleDecl
	Imports []*ImportDecl
	Decls   []Decl
	Span    Span
}

func (n *File) NodeSpan() Span { return n.Span }

// Attr represents a structured attribute such as @doc("..."), @sensitive, or @exclusive.
// Name is stored without the leading '@'. HasParens and Args allow the parser to accept
// arbitrary @name(...) syntax so the linter can enforce exact argument rules.
type Attr struct {
	Name      string
	HasParens bool
	Args      []Expr
	Span      Span
}

func (n *Attr) NodeSpan() Span { return n.Span }

// ModuleDecl represents `[@doc(...)] module a.b.c`.
type ModuleDecl struct {
	Attrs []*Attr
	Path  []string
	Span  Span
}

func (n *ModuleDecl) NodeSpan() Span { return n.Span }

// ImportDecl represents either `import a.b.X [as Alias]` (Items == nil)
// or `import a.b.{X, Y as Z}` (Items != nil).
type ImportDecl struct {
	Path  []string
	Items []*ImportItem
	Alias string
	Span  Span
}

func (n *ImportDecl) NodeSpan() Span { return n.Span }

// ImportItem represents a single imported symbol inside `import a.b.{...}`.
type ImportItem struct {
	Name  string
	Alias string
	Span  Span
}

func (n *ImportItem) NodeSpan() Span { return n.Span }

// TypeParam represents a generic type parameter (`T`, `T: Codec<T>`) or
// an effect row parameter (`effects Eff`).
type TypeParam struct {
	Name        string
	IsEffectRow bool
	Bounds      []TypeExpr
	Span        Span
}

func (n *TypeParam) NodeSpan() Span { return n.Span }

// Param represents a function, method, or actor constructor parameter.
// For untyped `self` in impl/actor/interface methods, IsSelf is true and Type is nil.
type Param struct {
	Name          string
	IsSelf        bool
	Mutable       bool
	MutBeforeName bool
	Type          TypeExpr
	Span          Span
}

func (n *Param) NodeSpan() Span { return n.Span }

// EffectItemKind classifies an entry in an `effects { ... }` clause.
type EffectItemKind int

const (
	EffectNamed EffectItemKind = iota
	EffectSuspends
	EffectStateful
	EffectUses
)

func (k EffectItemKind) String() string {
	switch k {
	case EffectNamed:
		return "named"
	case EffectSuspends:
		return "suspends"
	case EffectStateful:
		return "stateful"
	case EffectUses:
		return "uses"
	default:
		return fmt.Sprintf("EffectItemKind(%d)", int(k))
	}
}

// EffectItem represents a single entry in an `effects { ... }` clause:
// a named effect or row variable (`Db`, `std.time.clock.Clock`, `Eff`),
// `suspends`, `stateful`, or `uses(param)`.
type EffectItem struct {
	Kind      EffectItemKind
	Path      []string
	UsesParam string
	Span      Span
}

func (n *EffectItem) NodeSpan() Span { return n.Span }

// EffectClause represents `effects { ... }`.
type EffectClause struct {
	Items []*EffectItem
	Span  Span
}

func (n *EffectClause) NodeSpan() Span { return n.Span }

// ContractKind identifies the kind of specification contract clause.
type ContractKind int

const (
	ClauseRequires ContractKind = iota
	ClauseEnsures
	ClauseInvariant
	ClauseDecreases
)

func (k ContractKind) String() string {
	switch k {
	case ClauseRequires:
		return "requires"
	case ClauseEnsures:
		return "ensures"
	case ClauseInvariant:
		return "invariant"
	case ClauseDecreases:
		return "decreases"
	default:
		return fmt.Sprintf("ContractKind(%d)", int(k))
	}
}

// ContractClause represents a `requires`, `ensures`, `invariant`, or `decreases` clause.
type ContractClause struct {
	Kind ContractKind
	Expr Expr
	Span Span
}

func (n *ContractClause) NodeSpan() Span { return n.Span }

// -----------------------------------------------------------------------------
// Top-Level Declarations
// -----------------------------------------------------------------------------

// StructDecl represents `[pub] struct Name<...> { ... }`.
type StructDecl struct {
	Attrs      []*Attr
	Pub        bool
	Name       string
	TypeParams []*TypeParam
	Fields     []*FieldDecl
	Span       Span
}

func (n *StructDecl) NodeSpan() Span { return n.Span }
func (n *StructDecl) declNode()      {}

// FieldDecl represents a field inside a StructDecl.
type FieldDecl struct {
	Attrs []*Attr
	Pub   bool
	Name  string
	Type  TypeExpr
	Span  Span
}

func (n *FieldDecl) NodeSpan() Span { return n.Span }

// EnumDecl represents `[pub] enum Name<...> { ... }`.
type EnumDecl struct {
	Attrs      []*Attr
	Pub        bool
	Name       string
	TypeParams []*TypeParam
	Variants   []*VariantDecl
	Span       Span
}

func (n *EnumDecl) NodeSpan() Span { return n.Span }
func (n *EnumDecl) declNode()      {}

// VariantDecl represents a variant inside an EnumDecl.
type VariantDecl struct {
	Attrs   []*Attr
	Name    string
	Payload []TypeExpr
	Span    Span
}

func (n *VariantDecl) NodeSpan() Span { return n.Span }

// TypeDecl represents `[pub] type Name<...>(Inner) [where expr]`.
type TypeDecl struct {
	Attrs      []*Attr
	Pub        bool
	Name       string
	TypeParams []*TypeParam
	Inner      TypeExpr
	Where      Expr
	Span       Span
}

func (n *TypeDecl) NodeSpan() Span { return n.Span }
func (n *TypeDecl) declNode()      {}

// ConstDecl represents `[pub] const NAME: Type = expr`.
type ConstDecl struct {
	Attrs []*Attr
	Pub   bool
	Name  string
	Type  TypeExpr
	Value Expr
	Span  Span
}

func (n *ConstDecl) NodeSpan() Span { return n.Span }
func (n *ConstDecl) declNode()      {}

// EffectDecl represents `[pub] effect Name { ... }`.
type EffectDecl struct {
	Attrs []*Attr
	Pub   bool
	Name  string
	Ops   []*FnDecl
	Span  Span
}

func (n *EffectDecl) NodeSpan() Span { return n.Span }
func (n *EffectDecl) declNode()      {}

// InterfaceDecl represents `[pub] interface Name<...> { ... }`.
type InterfaceDecl struct {
	Attrs      []*Attr
	Pub        bool
	Name       string
	TypeParams []*TypeParam
	Methods    []*FnDecl
	Span       Span
}

func (n *InterfaceDecl) NodeSpan() Span { return n.Span }
func (n *InterfaceDecl) declNode()      {}

// ImplDecl represents `impl Target for ForType [effects { ... }] { ... }`.
// Pub is captured syntactically so the linter can reject `pub impl`.
type ImplDecl struct {
	Attrs   []*Attr
	Pub     bool
	Target  TypeExpr
	ForType TypeExpr
	Effects *EffectClause
	Methods []*FnDecl
	Span    Span
}

func (n *ImplDecl) NodeSpan() Span { return n.Span }
func (n *ImplDecl) declNode()      {}

// ActorDecl represents `[pub] actor Name<...>(params...) [requires ...] { states; invariants; methods }`.
type ActorDecl struct {
	Attrs      []*Attr
	Pub        bool
	Name       string
	TypeParams []*TypeParam
	Params     []*Param
	Requires   []*ContractClause
	States     []*StateDecl
	Invariants []*ContractClause
	Methods    []*FnDecl
	Span       Span
}

func (n *ActorDecl) NodeSpan() Span { return n.Span }
func (n *ActorDecl) declNode()      {}

// StateDecl represents `state name: Type = init` inside an ActorDecl.
type StateDecl struct {
	Attrs []*Attr
	Name  string
	Type  TypeExpr
	Init  Expr
	Span  Span
}

func (n *StateDecl) NodeSpan() Span { return n.Span }

// FnDecl represents a function, associated function (`Type.name`), value method,
// actor method, impl method, or effect/interface operation signature (`Body == nil`).
type FnDecl struct {
	Attrs        []*Attr
	Pub          bool
	ReceiverType string
	Name         string
	TypeParams   []*TypeParam
	Params       []*Param
	ReturnType   TypeExpr
	Contracts    []*ContractClause
	Effects      *EffectClause
	Body         *BlockExpr
	Span         Span
}

func (n *FnDecl) NodeSpan() Span { return n.Span }
func (n *FnDecl) declNode()      {}

// -----------------------------------------------------------------------------
// Type Expressions
// -----------------------------------------------------------------------------

// NamedType represents a named or path-qualified type with optional type arguments,
// such as `Int32`, `List<T>`, or `std.time.clock.Clock`.
type NamedType struct {
	Path     []string
	TypeArgs []TypeExpr
	Span     Span
}

func (n *NamedType) NodeSpan() Span { return n.Span }
func (n *NamedType) typeExprNode()  {}

// FnType represents a function type such as `fn(A, B) -> R effects { Eff }`.
type FnType struct {
	Params     []TypeExpr
	ReturnType TypeExpr
	Effects    *EffectClause
	Span       Span
}

func (n *FnType) NodeSpan() Span { return n.Span }
func (n *FnType) typeExprNode()  {}

// ParenType represents a parenthesized type expression such as
// `(fn(Int32) -> Int32 effects { Db })`.
type ParenType struct {
	Inner TypeExpr
	Span  Span
}

func (n *ParenType) NodeSpan() Span { return n.Span }
func (n *ParenType) typeExprNode()  {}

// -----------------------------------------------------------------------------
// Statements
// -----------------------------------------------------------------------------

// LetStmt represents `let [mut] pattern [: Type] = value`.
type LetStmt struct {
	Mutable     bool
	Pattern     Pattern
	Type        TypeExpr
	Value       Expr
	BlankBefore bool
	Span        Span
}

func (n *LetStmt) NodeSpan() Span { return n.Span }
func (n *LetStmt) stmtNode()      {}

// AssignStmt represents `target = value`, `target += value`, or `target -= value`.
type AssignStmt struct {
	Target      Expr
	Op          TokenKind
	Value       Expr
	BlankBefore bool
	Span        Span
}

func (n *AssignStmt) NodeSpan() Span { return n.Span }
func (n *AssignStmt) stmtNode()      {}

// ReturnStmt represents `return [value]`.
type ReturnStmt struct {
	Value       Expr
	BlankBefore bool
	Span        Span
}

func (n *ReturnStmt) NodeSpan() Span { return n.Span }
func (n *ReturnStmt) stmtNode()      {}

// WhileStmt represents `while cond [invariant ...] [decreases ...] { ... }`.
type WhileStmt struct {
	Cond        Expr
	Contracts   []*ContractClause
	Body        *BlockExpr
	BlankBefore bool
	Span        Span
}

func (n *WhileStmt) NodeSpan() Span { return n.Span }
func (n *WhileStmt) stmtNode()      {}

// ForStmt represents `for var in iter [invariant ...] [decreases ...] { ... }`.
type ForStmt struct {
	Var         string
	Iter        Expr
	Contracts   []*ContractClause
	Body        *BlockExpr
	BlankBefore bool
	Span        Span
}

func (n *ForStmt) NodeSpan() Span { return n.Span }
func (n *ForStmt) stmtNode()      {}

// AssertStmt represents `assert expr`.
type AssertStmt struct {
	Expr        Expr
	BlankBefore bool
	Span        Span
}

func (n *AssertStmt) NodeSpan() Span { return n.Span }
func (n *AssertStmt) stmtNode()      {}

// ExprStmt represents an expression evaluated as a statement (including tail expressions).
type ExprStmt struct {
	Expr        Expr
	BlankBefore bool
	Span        Span
}

func (n *ExprStmt) NodeSpan() Span { return n.Span }
func (n *ExprStmt) stmtNode()      {}

// -----------------------------------------------------------------------------
// Expressions
// -----------------------------------------------------------------------------

// IdentExpr represents an identifier reference.
type IdentExpr struct {
	Name string
	Span Span
}

func (n *IdentExpr) NodeSpan() Span { return n.Span }
func (n *IdentExpr) exprNode()      {}

// SelfExpr represents the `self` expression.
type SelfExpr struct {
	Span Span
}

func (n *SelfExpr) NodeSpan() Span { return n.Span }
func (n *SelfExpr) exprNode()      {}

// IntLit represents an integer literal.
type IntLit struct {
	Raw  string
	Span Span
}

func (n *IntLit) NodeSpan() Span { return n.Span }
func (n *IntLit) exprNode()      {}

// FloatLit represents a floating-point literal.
type FloatLit struct {
	Raw  string
	Span Span
}

func (n *FloatLit) NodeSpan() Span { return n.Span }
func (n *FloatLit) exprNode()      {}

// BoolLit represents `true` or `false`.
type BoolLit struct {
	Value bool
	Span  Span
}

func (n *BoolLit) NodeSpan() Span { return n.Span }
func (n *BoolLit) exprNode()      {}

// StringLit represents a single-line `"..."` or multiline `"""..."""` string literal.
// Raw includes the surrounding quote delimiters.
type StringLit struct {
	Raw       string
	Multiline bool
	Span      Span
}

func (n *StringLit) NodeSpan() Span { return n.Span }
func (n *StringLit) exprNode()      {}

// UnitLit represents `()`.
type UnitLit struct {
	Span Span
}

func (n *UnitLit) NodeSpan() Span { return n.Span }
func (n *UnitLit) exprNode()      {}

// ListLit represents `[e1, e2, ...]`.
type ListLit struct {
	Elements []Expr
	Span     Span
}

func (n *ListLit) NodeSpan() Span { return n.Span }
func (n *ListLit) exprNode()      {}

// StructLit represents `TypePath { field1: v1, field2: v2 }`.
type StructLit struct {
	TypePath []string
	Fields   []*StructLitField
	Span     Span
}

func (n *StructLit) NodeSpan() Span { return n.Span }
func (n *StructLit) exprNode()      {}

// StructLitField represents `name: value` inside a StructLit.
type StructLitField struct {
	Name  string
	Value Expr
	Span  Span
}

func (n *StructLitField) NodeSpan() Span { return n.Span }

// ParenExpr represents `(inner)`.
type ParenExpr struct {
	Inner Expr
	Span  Span
}

func (n *ParenExpr) NodeSpan() Span { return n.Span }
func (n *ParenExpr) exprNode()      {}

// UnaryExpr represents a prefix unary expression (`!x`, `-x`).
type UnaryExpr struct {
	Op      TokenKind
	Operand Expr
	Span    Span
}

func (n *UnaryExpr) NodeSpan() Span { return n.Span }
func (n *UnaryExpr) exprNode()      {}

// BinaryExpr represents a binary operation, including contextual `implies`
// (where OpText is `"implies"` and Op is TokIdent).
type BinaryExpr struct {
	Left   Expr
	Op     TokenKind
	OpText string
	Right  Expr
	Span   Span
}

func (n *BinaryExpr) NodeSpan() Span { return n.Span }
func (n *BinaryExpr) exprNode()      {}

// RangeExpr represents `start..<end`.
type RangeExpr struct {
	Start Expr
	End   Expr
	Span  Span
}

func (n *RangeExpr) NodeSpan() Span { return n.Span }
func (n *RangeExpr) exprNode()      {}

// CallExpr represents `callee(arg1, label: arg2, ...)`.
type CallExpr struct {
	Callee Expr
	Args   []*CallArg
	Span   Span
}

func (n *CallExpr) NodeSpan() Span { return n.Span }
func (n *CallExpr) exprNode()      {}

// CallArg represents a single argument in a CallExpr.
type CallArg struct {
	Label   string
	Mutable bool
	Value   Expr
	Span    Span
}

func (n *CallArg) NodeSpan() Span { return n.Span }

// FieldExpr represents `x.field`.
type FieldExpr struct {
	X     Expr
	Field string
	Span  Span
}

func (n *FieldExpr) NodeSpan() Span { return n.Span }
func (n *FieldExpr) exprNode()      {}

// AwaitExpr represents `x.await`.
type AwaitExpr struct {
	X    Expr
	Span Span
}

func (n *AwaitExpr) NodeSpan() Span { return n.Span }
func (n *AwaitExpr) exprNode()      {}

// TryExpr represents `x?`.
type TryExpr struct {
	X    Expr
	Span Span
}

func (n *TryExpr) NodeSpan() Span { return n.Span }
func (n *TryExpr) exprNode()      {}

// IndexExpr represents `x[index]`.
type IndexExpr struct {
	X     Expr
	Index Expr
	Span  Span
}

func (n *IndexExpr) NodeSpan() Span { return n.Span }
func (n *IndexExpr) exprNode()      {}

// BlockExpr represents `{ stmt1; stmt2; ... }`.
type BlockExpr struct {
	Stmts []Stmt
	Span  Span
}

func (n *BlockExpr) NodeSpan() Span { return n.Span }
func (n *BlockExpr) exprNode()      {}

// IfExpr represents `if cond { ... } [else { ... } | else if ...]`.
// Else is nil, *IfExpr, or *BlockExpr.
type IfExpr struct {
	Cond Expr
	Then *BlockExpr
	Else Expr
	Span Span
}

func (n *IfExpr) NodeSpan() Span { return n.Span }
func (n *IfExpr) exprNode()      {}

// MatchExpr represents `match scrutinee { arm1, arm2, ... }`.
type MatchExpr struct {
	Scrutinee Expr
	Arms      []*MatchArm
	Span      Span
}

func (n *MatchExpr) NodeSpan() Span { return n.Span }
func (n *MatchExpr) exprNode()      {}

// MatchArm represents `pat1 | pat2 => body`.
type MatchArm struct {
	Patterns []Pattern
	Body     Expr
	Span     Span
}

func (n *MatchArm) NodeSpan() Span { return n.Span }

// WithExpr represents `[@why(...)] with { E1: h1, E2: h2 } { body }`.
type WithExpr struct {
	Attrs    []*Attr
	Bindings []*WithBinding
	Body     *BlockExpr
	Span     Span
}

func (n *WithExpr) NodeSpan() Span { return n.Span }
func (n *WithExpr) exprNode()      {}

// WithBinding represents `Effect: handlerExpr` inside a WithExpr.
type WithBinding struct {
	Effect  string
	Handler Expr
	Span    Span
}

func (n *WithBinding) NodeSpan() Span { return n.Span }

// TaskScopeExpr represents `task scope { ... }`.
type TaskScopeExpr struct {
	Body *BlockExpr
	Span Span
}

func (n *TaskScopeExpr) NodeSpan() Span { return n.Span }
func (n *TaskScopeExpr) exprNode()      {}

// SpawnExpr represents `spawn { ... }`.
type SpawnExpr struct {
	Body *BlockExpr
	Span Span
}

func (n *SpawnExpr) NodeSpan() Span { return n.Span }
func (n *SpawnExpr) exprNode()      {}

// ClosureExpr represents `(p1, p2: T) => body`.
type ClosureExpr struct {
	Params []*ClosureParam
	Body   Expr
	Span   Span
}

func (n *ClosureExpr) NodeSpan() Span { return n.Span }
func (n *ClosureExpr) exprNode()      {}

// ClosureParam represents a single parameter of a ClosureExpr.
type ClosureParam struct {
	Name string
	Type TypeExpr
	Span Span
}

func (n *ClosureParam) NodeSpan() Span { return n.Span }

// ReturnExpr represents `return [value]` used in expression position (e.g. inside a match arm).
type ReturnExpr struct {
	Value Expr
	Span  Span
}

func (n *ReturnExpr) NodeSpan() Span { return n.Span }
func (n *ReturnExpr) exprNode()      {}

// QuantifierExpr represents `forall x: T => body`, `forall x in domain => body`,
// or the corresponding `exists` quantifier in contracts.
type QuantifierExpr struct {
	Kind   string // "forall" or "exists"
	Var    string
	Type   TypeExpr
	Domain Expr
	Body   Expr
	Span   Span
}

func (n *QuantifierExpr) NodeSpan() Span { return n.Span }
func (n *QuantifierExpr) exprNode()      {}

// -----------------------------------------------------------------------------
// Patterns
// -----------------------------------------------------------------------------

// WildcardPattern represents `_`.
type WildcardPattern struct {
	Span Span
}

func (n *WildcardPattern) NodeSpan() Span { return n.Span }
func (n *WildcardPattern) patternNode()   {}

// IdentPattern represents a binding identifier pattern such as `x`.
type IdentPattern struct {
	Name string
	Span Span
}

func (n *IdentPattern) NodeSpan() Span { return n.Span }
func (n *IdentPattern) patternNode()   {}

// LiteralPattern represents a literal match pattern such as `0`, `-1`, `true`, or `"ok"`.
type LiteralPattern struct {
	Negated bool
	Literal Expr
	Span    Span
}

func (n *LiteralPattern) NodeSpan() Span { return n.Span }
func (n *LiteralPattern) patternNode()   {}

// VariantPattern represents an enum variant pattern such as `Tier.Standard`,
// `Ok(val)`, or `Tier.Vip(extra)`.
type VariantPattern struct {
	Path      []string
	Args      []Pattern
	HasParens bool
	Span      Span
}

func (n *VariantPattern) NodeSpan() Span { return n.Span }
func (n *VariantPattern) patternNode()   {}
