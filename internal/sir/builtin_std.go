package sir

import "strings"

// StdModuleMinLayer returns the minimum architectural layer permitted to import
// the given hierarchical `std.*` module path (01_stdlib_and_layers.md section 1.1).
func StdModuleMinLayer(modPath string) (Layer, bool) {
	switch {
	case modPath == "std.text" || strings.HasPrefix(modPath, "std.text."),
		modPath == "std.collections" || strings.HasPrefix(modPath, "std.collections."),
		modPath == "std.encoding" || strings.HasPrefix(modPath, "std.encoding."):
		return LayerDomain, true
	case modPath == "std.time.clock",
		modPath == "std.random":
		return LayerWorkflow, true
	case modPath == "std.os.env",
		modPath == "std.os.io",
		modPath == "std.os.fs",
		modPath == "std.os.net",
		modPath == "std.net.http":
		return LayerService, true
	default:
		return LayerUnknown, false
	}
}

// IsExternalDriverPath reports whether modPath belongs to external infrastructure
// drivers (`ext` or `ext.*`), which are restricted to the `service` layer.
func IsExternalDriverPath(modPath string) bool {
	return modPath == "ext" || strings.HasPrefix(modPath, "ext.")
}

// IsMainRootEffect reports whether (modPath, name) is one of the 6 standard root
// effects automatically supplied by the runtime when declared on `pub fn main()`.
// `std.net.http.Http` is explicitly NOT a root effect (it must be wired via `with`).
func IsMainRootEffect(modPath, name string) bool {
	switch modPath {
	case "std.os.env":
		return name == "Env"
	case "std.os.io":
		return name == "Stdio"
	case "std.os.fs":
		return name == "Fs"
	case "std.os.net":
		return name == "Net"
	case "std.time.clock":
		return name == "Clock"
	case "std.random":
		return name == "Random"
	default:
		return false
	}
}

// -----------------------------------------------------------------------------
// Built-in std.* Modules & Standard Impls
// -----------------------------------------------------------------------------

func namedResult(ok, err Type) *NamedType {
	return &NamedType{
		Name: "Result",
		Kind: SymEnum,
		Args: []Type{ok, err},
	}
}

func namedOption(inner Type) *NamedType {
	return &NamedType{
		Name: "Option",
		Kind: SymEnum,
		Args: []Type{inner},
	}
}

func namedList(elem Type) *NamedType {
	return &NamedType{
		Name: "List",
		Kind: SymBuiltin,
		Args: []Type{elem},
	}
}

func namedMap(k, v Type) *NamedType {
	return &NamedType{
		Name: "Map",
		Kind: SymBuiltin,
		Args: []Type{k, v},
	}
}

func namedSet(elem Type) *NamedType {
	return &NamedType{
		Name: "Set",
		Kind: SymBuiltin,
		Args: []Type{elem},
	}
}

func namedRange(elem Type) *NamedType {
	return &NamedType{
		Name: "Range",
		Kind: SymBuiltin,
		Args: []Type{elem},
	}
}

func buildStdModulesAndImpls() ([]*Module, []*ImplRecord) {
	// Pure domain std.* utility stubs.
	modText := NewModule("std.text", "std", "<std:std.text>", LayerDomain)
	modCollections := NewModule("std.collections", "std", "<std:std.collections>", LayerDomain)
	modEncoding := NewModule("std.encoding", "std", "<std:std.encoding>", LayerDomain)

	// std.time.clock (workflow+)
	modClock := NewModule("std.time.clock", "std", "<std:std.time.clock>", LayerWorkflow)
	modClock.AddType(&TypeDeclInfo{
		Module:  "std.time.clock",
		Package: "std",
		Name:    "Clock",
		Kind:    SymEffect,
		Pub:     true,
		Ops: []*FnSig{
			{
				Module:       "std.time.clock",
				ReceiverType: "Clock",
				Name:         "nowMillis",
				Return:       TypeInt64,
				Effects:      EmptyEffectRow(),
				Pub:          true,
				IsBuiltin:    true,
			},
		},
	})

	// std.random (workflow+)
	modRandom := NewModule("std.random", "std", "<std:std.random>", LayerWorkflow)
	modRandom.AddType(&TypeDeclInfo{
		Module:  "std.random",
		Package: "std",
		Name:    "Random",
		Kind:    SymEffect,
		Pub:     true,
		Ops: []*FnSig{
			{
				Module:       "std.random",
				ReceiverType: "Random",
				Name:         "nextInt32",
				Return:       TypeInt32,
				Effects:      EmptyEffectRow(),
				Pub:          true,
				IsBuiltin:    true,
			},
			{
				Module:       "std.random",
				ReceiverType: "Random",
				Name:         "nextInt64",
				Return:       TypeInt64,
				Effects:      EmptyEffectRow(),
				Pub:          true,
				IsBuiltin:    true,
			},
			{
				Module:       "std.random",
				ReceiverType: "Random",
				Name:         "nextBytes",
				Params:       []*ParamInfo{{Name: "length", Type: TypeInt32}},
				Return:       TypeBytes,
				Effects:      EmptyEffectRow(),
				Pub:          true,
				IsBuiltin:    true,
			},
		},
	})

	// std.os.env (service)
	modEnv := NewModule("std.os.env", "std", "<std:std.os.env>", LayerService)
	modEnv.AddType(&TypeDeclInfo{
		Module:  "std.os.env",
		Package: "std",
		Name:    "Env",
		Kind:    SymEffect,
		Pub:     true,
		Ops: []*FnSig{
			{
				Module:       "std.os.env",
				ReceiverType: "Env",
				Name:         "get",
				Params:       []*ParamInfo{{Name: "name", Type: TypeString}},
				Return:       namedResult(TypeString, TypeString),
				Effects:      EmptyEffectRow(),
				Pub:          true,
				IsBuiltin:    true,
			},
		},
	})

	// std.os.io (service)
	modIO := NewModule("std.os.io", "std", "<std:std.os.io>", LayerService)
	modIO.AddType(&TypeDeclInfo{
		Module:  "std.os.io",
		Package: "std",
		Name:    "Stdio",
		Kind:    SymEffect,
		Pub:     true,
		Ops: []*FnSig{
			{
				Module:       "std.os.io",
				ReceiverType: "Stdio",
				Name:         "println",
				Params:       []*ParamInfo{{Name: "line", Type: TypeString}},
				Return:       TypeUnit,
				Effects:      EmptyEffectRow(),
				Pub:          true,
				IsBuiltin:    true,
			},
			{
				Module:       "std.os.io",
				ReceiverType: "Stdio",
				Name:         "print",
				Params:       []*ParamInfo{{Name: "text", Type: TypeString}},
				Return:       TypeUnit,
				Effects:      EmptyEffectRow(),
				Pub:          true,
				IsBuiltin:    true,
			},
			{
				Module:       "std.os.io",
				ReceiverType: "Stdio",
				Name:         "eprintln",
				Params:       []*ParamInfo{{Name: "line", Type: TypeString}},
				Return:       TypeUnit,
				Effects:      EmptyEffectRow(),
				Pub:          true,
				IsBuiltin:    true,
			},
			{
				Module:       "std.os.io",
				ReceiverType: "Stdio",
				Name:         "readLine",
				Return:       namedResult(TypeString, TypeString),
				Effects:      NewEffectRow(SuspendsAtom()),
				Pub:          true,
				IsBuiltin:    true,
			},
		},
	})

	// std.os.fs (service)
	modFS := NewModule("std.os.fs", "std", "<std:std.os.fs>", LayerService)
	modFS.AddType(&TypeDeclInfo{
		Module:  "std.os.fs",
		Package: "std",
		Name:    "Fs",
		Kind:    SymEffect,
		Pub:     true,
		Ops: []*FnSig{
			{
				Module:       "std.os.fs",
				ReceiverType: "Fs",
				Name:         "readText",
				Params:       []*ParamInfo{{Name: "path", Type: TypeString}},
				Return:       namedResult(TypeString, TypeString),
				Effects:      NewEffectRow(SuspendsAtom()),
				Pub:          true,
				IsBuiltin:    true,
			},
			{
				Module:       "std.os.fs",
				ReceiverType: "Fs",
				Name:         "writeText",
				Params: []*ParamInfo{
					{Name: "path", Type: TypeString},
					{Name: "content", Type: TypeString},
				},
				Return:    namedResult(TypeUnit, TypeString),
				Effects:   NewEffectRow(SuspendsAtom()),
				Pub:       true,
				IsBuiltin: true,
			},
			{
				Module:       "std.os.fs",
				ReceiverType: "Fs",
				Name:         "readBytes",
				Params:       []*ParamInfo{{Name: "path", Type: TypeString}},
				Return:       namedResult(TypeBytes, TypeString),
				Effects:      NewEffectRow(SuspendsAtom()),
				Pub:          true,
				IsBuiltin:    true,
			},
			{
				Module:       "std.os.fs",
				ReceiverType: "Fs",
				Name:         "writeBytes",
				Params: []*ParamInfo{
					{Name: "path", Type: TypeString},
					{Name: "content", Type: TypeBytes},
				},
				Return:    namedResult(TypeUnit, TypeString),
				Effects:   NewEffectRow(SuspendsAtom()),
				Pub:       true,
				IsBuiltin: true,
			},
			{
				Module:       "std.os.fs",
				ReceiverType: "Fs",
				Name:         "exists",
				Params:       []*ParamInfo{{Name: "path", Type: TypeString}},
				Return:       namedResult(TypeBool, TypeString),
				Effects:      NewEffectRow(SuspendsAtom()),
				Pub:          true,
				IsBuiltin:    true,
			},
		},
	})

	// std.os.net (service)
	modNet := NewModule("std.os.net", "std", "<std:std.os.net>", LayerService)
	modNet.AddType(&TypeDeclInfo{
		Module:  "std.os.net",
		Package: "std",
		Name:    "Net",
		Kind:    SymEffect,
		Pub:     true,
		Ops: []*FnSig{
			{
				Module:       "std.os.net",
				ReceiverType: "Net",
				Name:         "connect",
				Params:       []*ParamInfo{{Name: "addr", Type: TypeString}},
				Return:       namedResult(TypeUnit, TypeString),
				Effects:      NewEffectRow(SuspendsAtom()),
				Pub:          true,
				IsBuiltin:    true,
			},
			{
				Module:       "std.os.net",
				ReceiverType: "Net",
				Name:         "send",
				Params: []*ParamInfo{
					{Name: "addr", Type: TypeString},
					{Name: "payload", Type: TypeBytes},
				},
				Return:    namedResult(TypeBytes, TypeString),
				Effects:   NewEffectRow(SuspendsAtom()),
				Pub:       true,
				IsBuiltin: true,
			},
		},
	})

	// std.net.http (service)
	modHTTP := NewModule("std.net.http", "std", "<std:std.net.http>", LayerService)
	httpReqType := &NamedType{Module: "std.net.http", Name: "HttpRequest", Kind: SymStruct}
	httpRespType := &NamedType{Module: "std.net.http", Name: "HttpResponse", Kind: SymStruct}
	httpServerType := &NamedType{Module: "std.net.http", Name: "HttpServer", Kind: SymStruct}
	httpEffectType := &NamedType{Module: "std.net.http", Name: "Http", Kind: SymEffect}

	modHTTP.AddType(&TypeDeclInfo{
		Module:  "std.net.http",
		Package: "std",
		Name:    "HttpRequest",
		Kind:    SymStruct,
		Pub:     true,
		Fields: []*FieldInfo{
			{Name: "method", Type: TypeString, Pub: true},
			{Name: "path", Type: TypeString, Pub: true},
			{Name: "body", Type: TypeString, Pub: true},
			{Name: "headers", Type: namedMap(TypeString, TypeString), Pub: true},
		},
	})
	modHTTP.AddType(&TypeDeclInfo{
		Module:  "std.net.http",
		Package: "std",
		Name:    "HttpResponse",
		Kind:    SymStruct,
		Pub:     true,
		Fields: []*FieldInfo{
			{Name: "status", Type: TypeInt32, Pub: true},
			{Name: "contentType", Type: TypeString, Pub: true},
			{Name: "body", Type: TypeString, Pub: true},
		},
	})
	modHTTP.AddType(&TypeDeclInfo{
		Module:  "std.net.http",
		Package: "std",
		Name:    "HttpServer",
		Kind:    SymStruct,
		Pub:     true,
		Methods: []*FnSig{
			{
				Module:       "std.net.http",
				ReceiverType: "HttpServer",
				Name:         "default",
				Return:       httpServerType,
				Effects:      EmptyEffectRow(),
				Pub:          true,
				IsBuiltin:    true,
			},
		},
	})

	httpListenSig := &FnSig{
		Module:       "std.net.http",
		ReceiverType: "Http",
		Name:         "listen",
		TypeParams: []*TypeParamInfo{
			{Name: "E", IsEffectRow: true},
		},
		Params: []*ParamInfo{
			{Name: "addr", Type: TypeString},
			{
				Name: "handler",
				Type: &FnType{
					Params:  []FnParamType{{Name: "req", Type: httpReqType}},
					Return:  httpRespType,
					Effects: NewEffectRow(SuspendsAtom(), RowVarAtom("E")),
				},
			},
		},
		Return:    namedResult(TypeUnit, TypeString),
		Effects:   NewEffectRow(SuspendsAtom(), RowVarAtom("E")),
		Pub:       true,
		IsBuiltin: true,
	}

	modHTTP.AddType(&TypeDeclInfo{
		Module:  "std.net.http",
		Package: "std",
		Name:    "Http",
		Kind:    SymEffect,
		Pub:     true,
		Ops:     []*FnSig{httpListenSig},
	})

	httpImplListen := &FnSig{
		Module:       "std.net.http",
		ReceiverType: "HttpServer",
		HasSelf:      true,
		Name:         "listen",
		TypeParams: []*TypeParamInfo{
			{Name: "E", IsEffectRow: true},
		},
		Params: []*ParamInfo{
			{Name: "self", IsSelf: true, Type: httpServerType},
			{Name: "addr", Type: TypeString},
			{
				Name: "handler",
				Type: &FnType{
					Params:  []FnParamType{{Name: "req", Type: httpReqType}},
					Return:  httpRespType,
					Effects: NewEffectRow(SuspendsAtom(), RowVarAtom("E")),
				},
			},
		},
		Return:    namedResult(TypeUnit, TypeString),
		Effects:   NewEffectRow(NamedEffectAtom("std.os.net", "Net"), SuspendsAtom(), RowVarAtom("E")),
		IsBuiltin: true,
	}

	httpImpl := &ImplRecord{
		Package:           "std",
		Module:            "std.net.http",
		Target:            httpEffectType,
		ForType:           httpServerType,
		BackgroundEffects: NewEffectRow(NamedEffectAtom("std.os.net", "Net")),
		Methods:           []*FnSig{httpImplListen},
	}
	modHTTP.Impls = append(modHTTP.Impls, httpImpl)

	modules := []*Module{
		modCollections,
		modEncoding,
		modHTTP,
		modEnv,
		modFS,
		modIO,
		modNet,
		modRandom,
		modText,
		modClock,
	}
	impls := []*ImplRecord{httpImpl}
	return modules, impls
}

// BuiltinStdModules returns fresh deterministic built-in *Module definitions for
// all standard library namespaces in canonical order.
func BuiltinStdModules() []*Module {
	mods, _ := buildStdModulesAndImpls()
	return mods
}

// BuiltinImpls returns fresh deterministic built-in *ImplRecord definitions
// (such as `impl Http for HttpServer effects { std.os.net.Net }`).
func BuiltinImpls() []*ImplRecord {
	_, impls := buildStdModulesAndImpls()
	return impls
}

// -----------------------------------------------------------------------------
// Prelude Built-in Types, Constructors, Methods & Associated Functions
// -----------------------------------------------------------------------------

var (
	tpT   = &TypeParamType{Name: "T"}
	tpTEq = &TypeParamType{Name: "T", Bounds: []*NamedType{{Name: "Eq", Kind: SymInterface}}}
	tpE   = &TypeParamType{Name: "E"}
	tpK   = &TypeParamType{Name: "K", Bounds: []*NamedType{{Name: "Eq", Kind: SymInterface}}}
	tpV   = &TypeParamType{Name: "V"}
)

var preludeTypes = map[string]*TypeDeclInfo{
	"Unit":    {Name: "Unit", Kind: SymBuiltin, Pub: true},
	"Bool":    {Name: "Bool", Kind: SymBuiltin, Pub: true},
	"Int32":   {Name: "Int32", Kind: SymBuiltin, Pub: true},
	"Int64":   {Name: "Int64", Kind: SymBuiltin, Pub: true},
	"Float64": {Name: "Float64", Kind: SymBuiltin, Pub: true},
	"String":  {Name: "String", Kind: SymBuiltin, Pub: true},
	"Bytes":   {Name: "Bytes", Kind: SymBuiltin, Pub: true},
	"Range": {
		Name:       "Range",
		Kind:       SymBuiltin,
		Pub:        true,
		TypeParams: []*TypeParamInfo{{Name: "T"}},
	},
	"List": {
		Name:       "List",
		Kind:       SymBuiltin,
		Pub:        true,
		TypeParams: []*TypeParamInfo{{Name: "T"}},
	},
	"Map": {
		Name: "Map",
		Kind: SymBuiltin,
		Pub:  true,
		TypeParams: []*TypeParamInfo{
			{Name: "K", Bounds: []*NamedType{{Name: "Eq", Kind: SymInterface}}},
			{Name: "V"},
		},
	},
	"Set": {
		Name: "Set",
		Kind: SymBuiltin,
		Pub:  true,
		TypeParams: []*TypeParamInfo{
			{Name: "T", Bounds: []*NamedType{{Name: "Eq", Kind: SymInterface}}},
		},
	},
	"Option": {
		Name:       "Option",
		Kind:       SymEnum,
		Pub:        true,
		TypeParams: []*TypeParamInfo{{Name: "T"}},
		Variants: []*VariantInfo{
			{Name: "Some", Payload: []Type{tpT}},
			{Name: "None"},
		},
	},
	"Result": {
		Name:       "Result",
		Kind:       SymEnum,
		Pub:        true,
		TypeParams: []*TypeParamInfo{{Name: "T"}, {Name: "E"}},
		Variants: []*VariantInfo{
			{Name: "Ok", Payload: []Type{tpT}},
			{Name: "Err", Payload: []Type{tpE}},
		},
	},
	"Task": {
		Name:       "Task",
		Kind:       SymBuiltin,
		Pub:        true,
		TypeParams: []*TypeParamInfo{{Name: "T"}},
	},
	"Eq": {
		Name: "Eq",
		Kind: SymInterface,
		Pub:  true,
	},
	"Ord": {
		Name: "Ord",
		Kind: SymInterface,
		Pub:  true,
	},
}

// LookupBuiltinType returns the Prelude TypeDeclInfo for a built-in type or interface name.
func LookupBuiltinType(name string) (*TypeDeclInfo, bool) {
	info, ok := preludeTypes[name]
	return info, ok
}

// LookupPreludeVariant resolves a Prelude enum constructor (Some, None, Ok, Err)
// to its parent enum TypeDeclInfo and VariantInfo.
func LookupPreludeVariant(name string) (*TypeDeclInfo, *VariantInfo, bool) {
	switch name {
	case "Some":
		opt := preludeTypes["Option"]
		return opt, opt.Variants[0], true
	case "None":
		opt := preludeTypes["Option"]
		return opt, opt.Variants[1], true
	case "Ok":
		res := preludeTypes["Result"]
		return res, res.Variants[0], true
	case "Err":
		res := preludeTypes["Result"]
		return res, res.Variants[1], true
	default:
		return nil, nil, false
	}
}

var preludeMethods = map[string]map[string]*FnSig{
	"String": {
		"len": {
			ReceiverType: "String",
			HasSelf:      true,
			Name:         "len",
			Params:       []*ParamInfo{{Name: "self", IsSelf: true, Type: TypeString}},
			Return:       TypeInt32,
			Effects:      EmptyEffectRow(),
			Pub:          true,
			IsBuiltin:    true,
		},
		"startsWith": {
			ReceiverType: "String",
			HasSelf:      true,
			Name:         "startsWith",
			Params: []*ParamInfo{
				{Name: "self", IsSelf: true, Type: TypeString},
				{Name: "prefix", Type: TypeString},
			},
			Return:    TypeBool,
			Effects:   EmptyEffectRow(),
			Pub:       true,
			IsBuiltin: true,
		},
		"contains": {
			ReceiverType: "String",
			HasSelf:      true,
			Name:         "contains",
			Params: []*ParamInfo{
				{Name: "self", IsSelf: true, Type: TypeString},
				{Name: "substr", Type: TypeString},
			},
			Return:    TypeBool,
			Effects:   EmptyEffectRow(),
			Pub:       true,
			IsBuiltin: true,
		},
		"isEmpty": {
			ReceiverType: "String",
			HasSelf:      true,
			Name:         "isEmpty",
			Params:       []*ParamInfo{{Name: "self", IsSelf: true, Type: TypeString}},
			Return:       TypeBool,
			Effects:      EmptyEffectRow(),
			Pub:          true,
			IsBuiltin:    true,
		},
		"trim": {
			ReceiverType: "String",
			HasSelf:      true,
			Name:         "trim",
			Params:       []*ParamInfo{{Name: "self", IsSelf: true, Type: TypeString}},
			Return:       TypeString,
			Effects:      EmptyEffectRow(),
			Pub:          true,
			IsBuiltin:    true,
		},
	},
	"Bytes": {
		"len": {
			ReceiverType: "Bytes",
			HasSelf:      true,
			Name:         "len",
			Params:       []*ParamInfo{{Name: "self", IsSelf: true, Type: TypeBytes}},
			Return:       TypeInt32,
			Effects:      EmptyEffectRow(),
			Pub:          true,
			IsBuiltin:    true,
		},
		"slice": {
			ReceiverType: "Bytes",
			HasSelf:      true,
			Name:         "slice",
			Params: []*ParamInfo{
				{Name: "self", IsSelf: true, Type: TypeBytes},
				{Name: "range", Type: namedRange(TypeInt32)},
			},
			Return:    TypeBytes,
			Effects:   EmptyEffectRow(),
			Pub:       true,
			IsBuiltin: true,
		},
		"compact": {
			ReceiverType: "Bytes",
			HasSelf:      true,
			Name:         "compact",
			Params:       []*ParamInfo{{Name: "self", IsSelf: true, Type: TypeBytes}},
			Return:       TypeBytes,
			Effects:      EmptyEffectRow(),
			Pub:          true,
			IsBuiltin:    true,
		},
	},
	"List": {
		"len": {
			ReceiverType: "List",
			HasSelf:      true,
			Name:         "len",
			TypeParams:   []*TypeParamInfo{{Name: "T"}},
			Params:       []*ParamInfo{{Name: "self", IsSelf: true, Type: namedList(tpT)}},
			Return:       TypeInt32,
			Effects:      EmptyEffectRow(),
			Pub:          true,
			IsBuiltin:    true,
		},
		"push": {
			ReceiverType: "List",
			HasSelf:      true,
			SelfMutable:  true,
			Name:         "push",
			TypeParams:   []*TypeParamInfo{{Name: "T"}},
			Params: []*ParamInfo{
				{Name: "self", IsSelf: true, Mutable: true, Type: namedList(tpT)},
				{Name: "item", Type: tpT},
			},
			Return:    TypeUnit,
			Effects:   EmptyEffectRow(),
			Pub:       true,
			IsBuiltin: true,
		},
		"slice": {
			ReceiverType: "List",
			HasSelf:      true,
			Name:         "slice",
			TypeParams:   []*TypeParamInfo{{Name: "T"}},
			Params: []*ParamInfo{
				{Name: "self", IsSelf: true, Type: namedList(tpT)},
				{Name: "range", Type: namedRange(TypeInt32)},
			},
			Return:    namedList(tpT),
			Effects:   EmptyEffectRow(),
			Pub:       true,
			IsBuiltin: true,
		},
		"compact": {
			ReceiverType: "List",
			HasSelf:      true,
			Name:         "compact",
			TypeParams:   []*TypeParamInfo{{Name: "T"}},
			Params:       []*ParamInfo{{Name: "self", IsSelf: true, Type: namedList(tpT)}},
			Return:       namedList(tpT),
			Effects:      EmptyEffectRow(),
			Pub:          true,
			IsBuiltin:    true,
		},
		"isEmpty": {
			ReceiverType: "List",
			HasSelf:      true,
			Name:         "isEmpty",
			TypeParams:   []*TypeParamInfo{{Name: "T"}},
			Params:       []*ParamInfo{{Name: "self", IsSelf: true, Type: namedList(tpT)}},
			Return:       TypeBool,
			Effects:      EmptyEffectRow(),
			Pub:          true,
			IsBuiltin:    true,
		},
		"get": {
			ReceiverType: "List",
			HasSelf:      true,
			Name:         "get",
			TypeParams:   []*TypeParamInfo{{Name: "T"}},
			Params: []*ParamInfo{
				{Name: "self", IsSelf: true, Type: namedList(tpT)},
				{Name: "index", Type: TypeInt32},
			},
			Return:    namedOption(tpT),
			Effects:   EmptyEffectRow(),
			Pub:       true,
			IsBuiltin: true,
		},
	},
	"Map": {
		"len": {
			ReceiverType: "Map",
			HasSelf:      true,
			Name:         "len",
			TypeParams: []*TypeParamInfo{
				{Name: "K", Bounds: []*NamedType{{Name: "Eq", Kind: SymInterface}}},
				{Name: "V"},
			},
			Params:    []*ParamInfo{{Name: "self", IsSelf: true, Type: namedMap(tpK, tpV)}},
			Return:    TypeInt32,
			Effects:   EmptyEffectRow(),
			Pub:       true,
			IsBuiltin: true,
		},
		"insert": {
			ReceiverType: "Map",
			HasSelf:      true,
			SelfMutable:  true,
			Name:         "insert",
			TypeParams: []*TypeParamInfo{
				{Name: "K", Bounds: []*NamedType{{Name: "Eq", Kind: SymInterface}}},
				{Name: "V"},
			},
			Params: []*ParamInfo{
				{Name: "self", IsSelf: true, Mutable: true, Type: namedMap(tpK, tpV)},
				{Name: "key", Type: tpK},
				{Name: "value", Type: tpV},
			},
			Return:    TypeUnit,
			Effects:   EmptyEffectRow(),
			Pub:       true,
			IsBuiltin: true,
		},
		"get": {
			ReceiverType: "Map",
			HasSelf:      true,
			Name:         "get",
			TypeParams: []*TypeParamInfo{
				{Name: "K", Bounds: []*NamedType{{Name: "Eq", Kind: SymInterface}}},
				{Name: "V"},
			},
			Params: []*ParamInfo{
				{Name: "self", IsSelf: true, Type: namedMap(tpK, tpV)},
				{Name: "key", Type: tpK},
			},
			Return:    namedOption(tpV),
			Effects:   EmptyEffectRow(),
			Pub:       true,
			IsBuiltin: true,
		},
		"containsKey": {
			ReceiverType: "Map",
			HasSelf:      true,
			Name:         "containsKey",
			TypeParams: []*TypeParamInfo{
				{Name: "K", Bounds: []*NamedType{{Name: "Eq", Kind: SymInterface}}},
				{Name: "V"},
			},
			Params: []*ParamInfo{
				{Name: "self", IsSelf: true, Type: namedMap(tpK, tpV)},
				{Name: "key", Type: tpK},
			},
			Return:    TypeBool,
			Effects:   EmptyEffectRow(),
			Pub:       true,
			IsBuiltin: true,
		},
		"remove": {
			ReceiverType: "Map",
			HasSelf:      true,
			SelfMutable:  true,
			Name:         "remove",
			TypeParams: []*TypeParamInfo{
				{Name: "K", Bounds: []*NamedType{{Name: "Eq", Kind: SymInterface}}},
				{Name: "V"},
			},
			Params: []*ParamInfo{
				{Name: "self", IsSelf: true, Mutable: true, Type: namedMap(tpK, tpV)},
				{Name: "key", Type: tpK},
			},
			Return:    namedOption(tpV),
			Effects:   EmptyEffectRow(),
			Pub:       true,
			IsBuiltin: true,
		},
		"sameEntries": {
			ReceiverType: "Map",
			HasSelf:      true,
			Name:         "sameEntries",
			TypeParams: []*TypeParamInfo{
				{Name: "K", Bounds: []*NamedType{{Name: "Eq", Kind: SymInterface}}},
				{Name: "V"},
			},
			Params: []*ParamInfo{
				{Name: "self", IsSelf: true, Type: namedMap(tpK, tpV)},
				{Name: "other", Type: namedMap(tpK, tpV)},
			},
			Return:    TypeBool,
			Effects:   EmptyEffectRow(),
			Pub:       true,
			IsBuiltin: true,
		},
		"isEmpty": {
			ReceiverType: "Map",
			HasSelf:      true,
			Name:         "isEmpty",
			TypeParams: []*TypeParamInfo{
				{Name: "K", Bounds: []*NamedType{{Name: "Eq", Kind: SymInterface}}},
				{Name: "V"},
			},
			Params:    []*ParamInfo{{Name: "self", IsSelf: true, Type: namedMap(tpK, tpV)}},
			Return:    TypeBool,
			Effects:   EmptyEffectRow(),
			Pub:       true,
			IsBuiltin: true,
		},
	},
	"Set": {
		"len": {
			ReceiverType: "Set",
			HasSelf:      true,
			Name:         "len",
			TypeParams: []*TypeParamInfo{
				{Name: "T", Bounds: []*NamedType{{Name: "Eq", Kind: SymInterface}}},
			},
			Params:    []*ParamInfo{{Name: "self", IsSelf: true, Type: namedSet(tpTEq)}},
			Return:    TypeInt32,
			Effects:   EmptyEffectRow(),
			Pub:       true,
			IsBuiltin: true,
		},
		"insert": {
			ReceiverType: "Set",
			HasSelf:      true,
			SelfMutable:  true,
			Name:         "insert",
			TypeParams: []*TypeParamInfo{
				{Name: "T", Bounds: []*NamedType{{Name: "Eq", Kind: SymInterface}}},
			},
			Params: []*ParamInfo{
				{Name: "self", IsSelf: true, Mutable: true, Type: namedSet(tpTEq)},
				{Name: "value", Type: tpTEq},
			},
			Return:    TypeUnit,
			Effects:   EmptyEffectRow(),
			Pub:       true,
			IsBuiltin: true,
		},
		"contains": {
			ReceiverType: "Set",
			HasSelf:      true,
			Name:         "contains",
			TypeParams: []*TypeParamInfo{
				{Name: "T", Bounds: []*NamedType{{Name: "Eq", Kind: SymInterface}}},
			},
			Params: []*ParamInfo{
				{Name: "self", IsSelf: true, Type: namedSet(tpTEq)},
				{Name: "value", Type: tpTEq},
			},
			Return:    TypeBool,
			Effects:   EmptyEffectRow(),
			Pub:       true,
			IsBuiltin: true,
		},
		"remove": {
			ReceiverType: "Set",
			HasSelf:      true,
			SelfMutable:  true,
			Name:         "remove",
			TypeParams: []*TypeParamInfo{
				{Name: "T", Bounds: []*NamedType{{Name: "Eq", Kind: SymInterface}}},
			},
			Params: []*ParamInfo{
				{Name: "self", IsSelf: true, Mutable: true, Type: namedSet(tpTEq)},
				{Name: "value", Type: tpTEq},
			},
			Return:    TypeBool,
			Effects:   EmptyEffectRow(),
			Pub:       true,
			IsBuiltin: true,
		},
		"sameElements": {
			ReceiverType: "Set",
			HasSelf:      true,
			Name:         "sameElements",
			TypeParams: []*TypeParamInfo{
				{Name: "T", Bounds: []*NamedType{{Name: "Eq", Kind: SymInterface}}},
			},
			Params: []*ParamInfo{
				{Name: "self", IsSelf: true, Type: namedSet(tpTEq)},
				{Name: "other", Type: namedSet(tpTEq)},
			},
			Return:    TypeBool,
			Effects:   EmptyEffectRow(),
			Pub:       true,
			IsBuiltin: true,
		},
		"isEmpty": {
			ReceiverType: "Set",
			HasSelf:      true,
			Name:         "isEmpty",
			TypeParams: []*TypeParamInfo{
				{Name: "T", Bounds: []*NamedType{{Name: "Eq", Kind: SymInterface}}},
			},
			Params:    []*ParamInfo{{Name: "self", IsSelf: true, Type: namedSet(tpTEq)}},
			Return:    TypeBool,
			Effects:   EmptyEffectRow(),
			Pub:       true,
			IsBuiltin: true,
		},
	},
}

// LookupPreludeMethod resolves a built-in value method on a Prelude type.
func LookupPreludeMethod(typeName, methodName string) (*FnSig, bool) {
	byMethod, ok := preludeMethods[typeName]
	if !ok {
		return nil, false
	}
	sig, ok := byMethod[methodName]
	return sig, ok
}

var preludeAssocFns = map[string]map[string]*FnSig{
	"List": {
		"new": {
			ReceiverType: "List",
			Name:         "new",
			TypeParams:   []*TypeParamInfo{{Name: "T"}},
			Return:       namedList(tpT),
			Effects:      EmptyEffectRow(),
			Pub:          true,
			IsBuiltin:    true,
		},
		"withCapacity": {
			ReceiverType: "List",
			Name:         "withCapacity",
			TypeParams:   []*TypeParamInfo{{Name: "T"}},
			Params:       []*ParamInfo{{Name: "capacity", Type: TypeInt32}},
			Return:       namedList(tpT),
			Effects:      EmptyEffectRow(),
			Pub:          true,
			IsBuiltin:    true,
		},
	},
	"Map": {
		"new": {
			ReceiverType: "Map",
			Name:         "new",
			TypeParams: []*TypeParamInfo{
				{Name: "K", Bounds: []*NamedType{{Name: "Eq", Kind: SymInterface}}},
				{Name: "V"},
			},
			Return:    namedMap(tpK, tpV),
			Effects:   EmptyEffectRow(),
			Pub:       true,
			IsBuiltin: true,
		},
	},
	"Set": {
		"new": {
			ReceiverType: "Set",
			Name:         "new",
			TypeParams: []*TypeParamInfo{
				{Name: "T", Bounds: []*NamedType{{Name: "Eq", Kind: SymInterface}}},
			},
			Return:    namedSet(tpTEq),
			Effects:   EmptyEffectRow(),
			Pub:       true,
			IsBuiltin: true,
		},
	},
}

// LookupPreludeAssocFn resolves a built-in associated function on a Prelude type.
func LookupPreludeAssocFn(typeName, fnName string) (*FnSig, bool) {
	byFn, ok := preludeAssocFns[typeName]
	if !ok {
		return nil, false
	}
	sig, ok := byFn[fnName]
	return sig, ok
}
