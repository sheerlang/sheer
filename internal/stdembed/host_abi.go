package stdembed

import (
	"fmt"
	"slices"
)

// HostOpID identifies one of the closed Host ABI v1 runtime operations (1..18).
// HostOpNone (0) indicates a pure Sheer declaration with no host binding.
type HostOpID uint8

const (
	HostOpNone HostOpID = iota
	HostOpEnvGet
	HostOpStdioPrintln
	HostOpStdioPrint
	HostOpStdioEprintln
	HostOpStdioReadLine
	HostOpFsReadText
	HostOpFsWriteText
	HostOpFsReadBytes
	HostOpFsWriteBytes
	HostOpFsExists
	HostOpNetConnect
	HostOpNetSend
	HostOpClockNowMillis
	HostOpRandomNextInt32
	HostOpRandomNextInt64
	HostOpRandomNextBytes
	HostOpHttpServerListen
	HostOpHttpServerDefault
)

// String returns the canonical symbolic name for id.
func (id HostOpID) String() string {
	switch id {
	case HostOpNone:
		return "HostOpNone"
	case HostOpEnvGet:
		return "HostOpEnvGet"
	case HostOpStdioPrintln:
		return "HostOpStdioPrintln"
	case HostOpStdioPrint:
		return "HostOpStdioPrint"
	case HostOpStdioEprintln:
		return "HostOpStdioEprintln"
	case HostOpStdioReadLine:
		return "HostOpStdioReadLine"
	case HostOpFsReadText:
		return "HostOpFsReadText"
	case HostOpFsWriteText:
		return "HostOpFsWriteText"
	case HostOpFsReadBytes:
		return "HostOpFsReadBytes"
	case HostOpFsWriteBytes:
		return "HostOpFsWriteBytes"
	case HostOpFsExists:
		return "HostOpFsExists"
	case HostOpNetConnect:
		return "HostOpNetConnect"
	case HostOpNetSend:
		return "HostOpNetSend"
	case HostOpClockNowMillis:
		return "HostOpClockNowMillis"
	case HostOpRandomNextInt32:
		return "HostOpRandomNextInt32"
	case HostOpRandomNextInt64:
		return "HostOpRandomNextInt64"
	case HostOpRandomNextBytes:
		return "HostOpRandomNextBytes"
	case HostOpHttpServerListen:
		return "HostOpHttpServerListen"
	case HostOpHttpServerDefault:
		return "HostOpHttpServerDefault"
	default:
		return fmt.Sprintf("HostOpID(%d)", uint8(id))
	}
}

// HostBindingKind classifies how a closed Host ABI v1 operation is declared in std.*.
type HostBindingKind uint8

const (
	HostBindingEffectOp HostBindingKind = iota + 1
	HostBindingImplMethod
	HostBindingAssocFn
)

// String returns a human-readable label for k.
func (k HostBindingKind) String() string {
	switch k {
	case HostBindingEffectOp:
		return "effect_op"
	case HostBindingImplMethod:
		return "impl_method"
	case HostBindingAssocFn:
		return "assoc_fn"
	default:
		return fmt.Sprintf("HostBindingKind(%d)", uint8(k))
	}
}

// HostABIEntry describes a single closed Host ABI v1 operation binding.
type HostABIEntry struct {
	ID          HostOpID
	Module      string
	Kind        HostBindingKind
	Owner       string // Effect name (EffectOp), ForType name (ImplMethod), or ReceiverType name (AssocFn)
	Target      string // Implemented effect/interface name for ImplMethod (e.g. "Http"); empty otherwise
	OpName      string // Operation, method, or associated function name
	HasContract bool   // True if the embedded declaration specifies requires/ensures clauses
}

var hostABITable = []HostABIEntry{
	{
		ID:          HostOpEnvGet,
		Module:      "std.os.env",
		Kind:        HostBindingEffectOp,
		Owner:       "Env",
		OpName:      "get",
		HasContract: false,
	},
	{
		ID:          HostOpStdioPrintln,
		Module:      "std.os.io",
		Kind:        HostBindingEffectOp,
		Owner:       "Stdio",
		OpName:      "println",
		HasContract: false,
	},
	{
		ID:          HostOpStdioPrint,
		Module:      "std.os.io",
		Kind:        HostBindingEffectOp,
		Owner:       "Stdio",
		OpName:      "print",
		HasContract: false,
	},
	{
		ID:          HostOpStdioEprintln,
		Module:      "std.os.io",
		Kind:        HostBindingEffectOp,
		Owner:       "Stdio",
		OpName:      "eprintln",
		HasContract: false,
	},
	{
		ID:          HostOpStdioReadLine,
		Module:      "std.os.io",
		Kind:        HostBindingEffectOp,
		Owner:       "Stdio",
		OpName:      "readLine",
		HasContract: false,
	},
	{
		ID:          HostOpFsReadText,
		Module:      "std.os.fs",
		Kind:        HostBindingEffectOp,
		Owner:       "Fs",
		OpName:      "readText",
		HasContract: false,
	},
	{
		ID:          HostOpFsWriteText,
		Module:      "std.os.fs",
		Kind:        HostBindingEffectOp,
		Owner:       "Fs",
		OpName:      "writeText",
		HasContract: false,
	},
	{
		ID:          HostOpFsReadBytes,
		Module:      "std.os.fs",
		Kind:        HostBindingEffectOp,
		Owner:       "Fs",
		OpName:      "readBytes",
		HasContract: false,
	},
	{
		ID:          HostOpFsWriteBytes,
		Module:      "std.os.fs",
		Kind:        HostBindingEffectOp,
		Owner:       "Fs",
		OpName:      "writeBytes",
		HasContract: false,
	},
	{
		ID:          HostOpFsExists,
		Module:      "std.os.fs",
		Kind:        HostBindingEffectOp,
		Owner:       "Fs",
		OpName:      "exists",
		HasContract: false,
	},
	{
		ID:          HostOpNetConnect,
		Module:      "std.os.net",
		Kind:        HostBindingEffectOp,
		Owner:       "Net",
		OpName:      "connect",
		HasContract: false,
	},
	{
		ID:          HostOpNetSend,
		Module:      "std.os.net",
		Kind:        HostBindingEffectOp,
		Owner:       "Net",
		OpName:      "send",
		HasContract: false,
	},
	{
		ID:          HostOpClockNowMillis,
		Module:      "std.time.clock",
		Kind:        HostBindingEffectOp,
		Owner:       "Clock",
		OpName:      "nowMillis",
		HasContract: false,
	},
	{
		ID:          HostOpRandomNextInt32,
		Module:      "std.random",
		Kind:        HostBindingEffectOp,
		Owner:       "Random",
		OpName:      "nextInt32",
		HasContract: false,
	},
	{
		ID:          HostOpRandomNextInt64,
		Module:      "std.random",
		Kind:        HostBindingEffectOp,
		Owner:       "Random",
		OpName:      "nextInt64",
		HasContract: false,
	},
	{
		ID:          HostOpRandomNextBytes,
		Module:      "std.random",
		Kind:        HostBindingEffectOp,
		Owner:       "Random",
		OpName:      "nextBytes",
		HasContract: true,
	},
	{
		ID:          HostOpHttpServerListen,
		Module:      "std.net.http",
		Kind:        HostBindingImplMethod,
		Owner:       "HttpServer",
		Target:      "Http",
		OpName:      "listen",
		HasContract: false,
	},
	{
		ID:          HostOpHttpServerDefault,
		Module:      "std.net.http",
		Kind:        HostBindingAssocFn,
		Owner:       "HttpServer",
		OpName:      "default",
		HasContract: false,
	},
}

// AllHostABIOps returns a defensive copy of all closed Host ABI v1 entries
// ordered deterministically by HostOpID (1..18).
func AllHostABIOps() []HostABIEntry {
	return slices.Clone(hostABITable)
}

// LookupHostABIByID looks up a Host ABI v1 entry by its numeric HostOpID.
func LookupHostABIByID(id HostOpID) (HostABIEntry, bool) {
	if id == HostOpNone || int(id) > len(hostABITable) {
		return HostABIEntry{}, false
	}
	entry := hostABITable[int(id)-1]
	if entry.ID != id {
		return HostABIEntry{}, false
	}
	return entry, true
}

// LookupEffectHostOp looks up a root-effect operation binding in Host ABI v1.
func LookupEffectHostOp(modPath, effectName, opName string) (HostABIEntry, bool) {
	for _, entry := range hostABITable {
		if entry.Kind == HostBindingEffectOp &&
			entry.Module == modPath &&
			entry.Owner == effectName &&
			entry.OpName == opName {
			return entry, true
		}
	}
	return HostABIEntry{}, false
}

// LookupImplHostOp looks up a bodyless impl-method binding in Host ABI v1.
func LookupImplHostOp(modPath, ifaceName, typeName, methodName string) (HostABIEntry, bool) {
	for _, entry := range hostABITable {
		if entry.Kind == HostBindingImplMethod &&
			entry.Module == modPath &&
			entry.Target == ifaceName &&
			entry.Owner == typeName &&
			entry.OpName == methodName {
			return entry, true
		}
	}
	return HostABIEntry{}, false
}

// LookupAssocHostOp looks up a bodyless associated-function binding in Host ABI v1.
func LookupAssocHostOp(modPath, typeName, fnName string) (HostABIEntry, bool) {
	for _, entry := range hostABITable {
		if entry.Kind == HostBindingAssocFn &&
			entry.Module == modPath &&
			entry.Owner == typeName &&
			entry.OpName == fnName {
			return entry, true
		}
	}
	return HostABIEntry{}, false
}

// ModuleHasHostBindings reports whether modPath declares at least one closed Host ABI v1 operation.
func ModuleHasHostBindings(modPath string) bool {
	for _, entry := range hostABITable {
		if entry.Module == modPath {
			return true
		}
	}
	return false
}

// IsRootEffectModule reports whether (modPath, effectName) is one of the root
// effects backed directly by Host ABI v1 effect operations (Env, Stdio, Fs, Net,
// Clock, Random). Non-root effects such as std.net.http.Http return false.
func IsRootEffectModule(modPath, effectName string) bool {
	for _, entry := range hostABITable {
		if entry.Kind == HostBindingEffectOp &&
			entry.Module == modPath &&
			entry.Owner == effectName {
			return true
		}
	}
	return false
}
