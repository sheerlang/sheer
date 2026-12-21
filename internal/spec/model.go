// Package spec implements protocol-neutral specification extraction (SpecGraph JSON
// and Markdown) and static @sensitive public-boundary enforcement (SHR-DOC-SENS-001).
package spec

import "github.com/sheerlang/sheer/internal/cst"

const (
	// SchemaVersion is the versioned schema identifier for SpecGraph JSON.
	SchemaVersion = "sheer.specgraph/v2"

	// RedactedSensitiveExpr is the canonical replacement string for redacted
	// @sensitive expressions and internals in SpecGraph JSON and Markdown.
	RedactedSensitiveExpr = "<redacted: @sensitive>"
)

// ExtractOptions controls which modules and declarations are included in SpecGraph.
type ExtractOptions struct {
	IncludeStd      bool
	IncludeExternal bool
	IncludeTests    bool
	IncludePrivate  bool
}

// SpecGraph is the top-level protocol-neutral specification model serialized to JSON
// and rendered to Markdown. Every collection uses deterministic slices (zero maps).
type SpecGraph struct {
	Schema      string           `json:"schemaVersion"`
	Package     PackageInfo      `json:"package"`
	Modules     []ModuleSpec     `json:"modules"`
	EffectGraph EffectGraphSpec  `json:"effectGraph"`
	Diagnostics []cst.Diagnostic `json:"diagnostics,omitempty"`
}

// PackageInfo summarizes sheer.toml package metadata, layer rules, and dependencies.
type PackageInfo struct {
	Name          string           `json:"name"`
	CanonicalName string           `json:"canonicalName"`
	Version       string           `json:"version"`
	Edition       string           `json:"edition"`
	Layered       bool             `json:"layered"`
	Layers        []LayerSpec      `json:"layers,omitempty"`
	Dependencies  []DependencySpec `json:"dependencies,omitempty"`
}

// LayerSpec holds a single [layers.<name>] definition from sheer.toml in
// canonical topological order.
type LayerSpec struct {
	Name             string   `json:"name"`
	Paths            []string `json:"paths"`
	DependsOn        []string `json:"dependsOn,omitempty"`
	AllowStd         []string `json:"allowStd,omitempty"`
	AllowDeps        []string `json:"allowDeps,omitempty"`
	AllowEffects     []string `json:"allowEffects,omitempty"`
	AllowEffectDecls bool     `json:"allowEffectDecls"`
	AllowActors      bool     `json:"allowActors"`
	AllowMain        bool     `json:"allowMain"`
	PublicBoundary   bool     `json:"publicBoundary"`
}

// DependencySpec summarizes a declared package dependency from sheer.toml.
type DependencySpec struct {
	Alias         string `json:"alias"`
	CanonicalName string `json:"canonicalName"`
	Source        string `json:"source"`
	Target        string `json:"target"`
	Subdir        string `json:"subdir,omitempty"`
	Rev           string `json:"rev,omitempty"`
	ContentHash   string `json:"contentHash,omitempty"`
}

// ModuleSpec represents the extracted public specification of a single Sheer module.
type ModuleSpec struct {
	Path           string          `json:"path"`
	Package        string          `json:"package"`
	Layer          string          `json:"layer,omitempty"`
	PublicBoundary bool            `json:"publicBoundary,omitempty"`
	File           string          `json:"file"`
	Doc            string          `json:"doc,omitempty"`
	Why            string          `json:"why,omitempty"`
	Types          []TypeSpec      `json:"types,omitempty"`
	Consts         []ConstSpec     `json:"consts,omitempty"`
	Interfaces     []InterfaceSpec `json:"interfaces,omitempty"`
	Effects        []EffectSpec    `json:"effects,omitempty"`
	Actors         []ActorSpec     `json:"actors,omitempty"`
	Functions      []FunctionSpec  `json:"functions,omitempty"`
	Impls          []ImplSpec      `json:"impls,omitempty"`
}

// TypeParamSpec represents a generic type parameter or effect row parameter.
type TypeParamSpec struct {
	Name        string   `json:"name"`
	IsEffectRow bool     `json:"isEffectRow,omitempty"`
	Bounds      []string `json:"bounds,omitempty"`
}

// ContractClauseSpec represents a contract predicate (`requires`, `ensures`,
// `invariant`, or `where`), with sensitive redaction metadata.
type ContractClauseSpec struct {
	Kind     string `json:"kind"`
	Expr     string `json:"expr"`
	Redacted bool   `json:"redacted,omitempty"`
}

// FieldSpec describes a public field on a struct.
type FieldSpec struct {
	Name      string `json:"name"`
	Type      string `json:"type"`
	Doc       string `json:"doc,omitempty"`
	Why       string `json:"why,omitempty"`
	Sensitive bool   `json:"sensitive,omitempty"`
}

// VariantSpec describes an enum variant and its payload types.
type VariantSpec struct {
	Name    string   `json:"name"`
	Payload []string `json:"payload,omitempty"`
	Doc     string   `json:"doc,omitempty"`
	Why     string   `json:"why,omitempty"`
}

// TypeSpec represents a nominal data type (`struct`, `enum`, or refined `type` wrapper).
type TypeSpec struct {
	Name                string              `json:"name"`
	Kind                string              `json:"kind"` // "struct" | "enum" | "type"
	Doc                 string              `json:"doc,omitempty"`
	Why                 string              `json:"why,omitempty"`
	Sensitive           bool                `json:"sensitive,omitempty"`
	Redacted            bool                `json:"redacted,omitempty"`
	TypeParams          []TypeParamSpec     `json:"typeParams,omitempty"`
	Fields              []FieldSpec         `json:"fields,omitempty"`
	OmittedPrivateCount int                 `json:"omittedPrivateCount,omitempty"`
	Variants            []VariantSpec       `json:"variants,omitempty"`
	InnerType           string              `json:"innerType,omitempty"`
	Where               *ContractClauseSpec `json:"where,omitempty"`
	Methods             []FunctionSpec      `json:"methods,omitempty"`
}

// ConstSpec represents a module-level constant declaration.
type ConstSpec struct {
	Name     string `json:"name"`
	Type     string `json:"type"`
	Value    string `json:"value"`
	Doc      string `json:"doc,omitempty"`
	Why      string `json:"why,omitempty"`
	Redacted bool   `json:"redacted,omitempty"`
}

// ParamSpec represents a function, method, or actor constructor parameter.
type ParamSpec struct {
	Name    string `json:"name"`
	Type    string `json:"type,omitempty"`
	IsSelf  bool   `json:"isSelf,omitempty"`
	Mutable bool   `json:"mutable,omitempty"`
}

// FunctionSpec represents a function, method, associated function, actor method,
// effect operation, or interface method.
type FunctionSpec struct {
	Name         string               `json:"name"`
	ReceiverType string               `json:"receiverType,omitempty"`
	HasSelf      bool                 `json:"hasSelf,omitempty"`
	SelfMutable  bool                 `json:"selfMutable,omitempty"`
	Doc          string               `json:"doc,omitempty"`
	Why          string               `json:"why,omitempty"`
	TypeParams   []TypeParamSpec      `json:"typeParams,omitempty"`
	Params       []ParamSpec          `json:"params,omitempty"`
	Return       string               `json:"return"`
	Effects      []string             `json:"effects,omitempty"`
	Exclusive    bool                 `json:"exclusive,omitempty"`
	Idempotent   bool                 `json:"idempotent,omitempty"`
	Requires     []ContractClauseSpec `json:"requires,omitempty"`
	Ensures      []ContractClauseSpec `json:"ensures,omitempty"`
}

// InterfaceSpec represents a pure data polymorphism interface declaration.
type InterfaceSpec struct {
	Name       string          `json:"name"`
	Doc        string          `json:"doc,omitempty"`
	Why        string          `json:"why,omitempty"`
	TypeParams []TypeParamSpec `json:"typeParams,omitempty"`
	Methods    []FunctionSpec  `json:"methods,omitempty"`
}

// EffectSpec represents a scoped algebraic effect port declaration.
type EffectSpec struct {
	Name   string         `json:"name"`
	Doc    string         `json:"doc,omitempty"`
	Why    string         `json:"why,omitempty"`
	Sealed bool           `json:"sealed,omitempty"`
	Ops    []FunctionSpec `json:"ops,omitempty"`
}

// StateSpec represents an encapsulated actor state field (redacted when sensitive).
type StateSpec struct {
	Name      string `json:"name"`
	Type      string `json:"type"`
	Doc       string `json:"doc,omitempty"`
	Why       string `json:"why,omitempty"`
	Sensitive bool   `json:"sensitive,omitempty"`
	Redacted  bool   `json:"redacted,omitempty"`
}

// ActorSpec represents a leaf-only @exclusive actor declaration.
type ActorSpec struct {
	Name         string               `json:"name"`
	Doc          string               `json:"doc,omitempty"`
	Why          string               `json:"why,omitempty"`
	TypeParams   []TypeParamSpec      `json:"typeParams,omitempty"`
	CtorParams   []ParamSpec          `json:"ctorParams,omitempty"`
	CtorRequires []ContractClauseSpec `json:"ctorRequires,omitempty"`
	States       []StateSpec          `json:"states,omitempty"`
	Invariants   []ContractClauseSpec `json:"invariants,omitempty"`
	Methods      []FunctionSpec       `json:"methods,omitempty"`
}

// ImplSpec summarizes a handler or interface implementation for wiring visibility.
type ImplSpec struct {
	Target            string         `json:"target"`
	ForType           string         `json:"forType"`
	BackgroundEffects []string       `json:"backgroundEffects,omitempty"`
	Doc               string         `json:"doc,omitempty"`
	Why               string         `json:"why,omitempty"`
	Methods           []string       `json:"methods,omitempty"`
	MethodSpecs       []FunctionSpec `json:"methodSpecs,omitempty"`
}

// EffectGraphSpec summarizes declared effect call dependencies and `with` handler wiring.
type EffectGraphSpec struct {
	CallEdges   []EffectCallEdge   `json:"callEdges"`
	WiringEdges []EffectWiringEdge `json:"wiringEdges"`
}

// EffectCallEdge links a public callable to an effect atom in its declared effect row.
type EffectCallEdge struct {
	FromModule   string `json:"fromModule"`
	FromCallable string `json:"fromCallable"`
	Effect       string `json:"effect"`
	Kind         string `json:"kind"`
}

// EffectWiringEdge links a caller function's `with` binding to its handler type.
type EffectWiringEdge struct {
	Module      string `json:"module"`
	CallerFn    string `json:"callerFn"`
	Effect      string `json:"effect"`
	HandlerType string `json:"handlerType"`
	IsDerived   bool   `json:"isDerived,omitempty"`
	HasWhy      bool   `json:"hasWhy,omitempty"`
}
