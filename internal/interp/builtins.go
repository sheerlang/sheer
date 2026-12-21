package interp

import (
	"fmt"
	"math"
	"strings"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/sir"
)

const maxListWithCapacity = 16 * 1024 * 1024

// EvalPreludeAssocFn evaluates built-in Prelude and standard-library associated
// functions matching `internal/sir/builtin_std.go`.
func EvalPreludeAssocFn(typeName, fnName string, args []Value, span cst.Span) (Value, *TrapError) {
	switch typeName {
	case "List":
		switch fnName {
		case "new":
			if len(args) != 0 {
				return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("List.new expects 0 arguments, got %d", len(args)))
			}
			return &ListVal{}, nil
		case "withCapacity":
			if len(args) != 1 {
				return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("List.withCapacity expects 1 argument, got %d", len(args)))
			}
			capVal, ok := args[0].(Int32Val)
			if !ok {
				return nil, NewTrap(TrapRuntime, span, "List.withCapacity expects an Int32 capacity")
			}
			if capVal < 0 || int64(capVal) > maxListWithCapacity {
				return nil, NewTrap(TrapBounds, span, fmt.Sprintf("List.withCapacity capacity out of bounds: %d", capVal))
			}
			return &ListVal{Elems: make([]Value, 0, int(capVal))}, nil
		}
	case "Map":
		if fnName == "new" {
			if len(args) != 0 {
				return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Map.new expects 0 arguments, got %d", len(args)))
			}
			return &MapVal{}, nil
		}
	case "Set":
		if fnName == "new" {
			if len(args) != 0 {
				return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Set.new expects 0 arguments, got %d", len(args)))
			}
			return &SetVal{}, nil
		}
	case "HttpServer":
		if fnName == "default" {
			if len(args) != 0 {
				return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("HttpServer.default expects 0 arguments, got %d", len(args)))
			}
			return &StructVal{
				Module: "std.net.http",
				Name:   "HttpServer",
			}, nil
		}
	}
	return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("unknown built-in associated function `%s.%s`", typeName, fnName))
}

// EvalPreludeMethod evaluates a built-in value method on a Prelude type.
// For `mut self` methods, updatedRecv is a freshly CoW-cloned receiver so shared
// values are never aliased or mutated in place.
func EvalPreludeMethod(recv Value, methodName string, args []Value, span cst.Span) (updatedRecv Value, ret Value, trap *TrapError) {
	switch r := recv.(type) {
	case StringVal:
		ret, trap = evalStringMethod(r, methodName, args, span)
		return recv, ret, trap
	case *BytesVal:
		ret, trap = evalBytesMethod(r, methodName, args, span)
		return recv, ret, trap
	case *ListVal:
		return evalListMethod(r, methodName, args, span)
	case *MapVal:
		return evalMapMethod(r, methodName, args, span)
	case *SetVal:
		return evalSetMethod(r, methodName, args, span)
	default:
		return recv, nil, NewTrap(TrapRuntime, span, fmt.Sprintf("unsupported receiver for built-in method `%s`", methodName))
	}
}

func checkedLenInt32(n int, span cst.Span, kind string) (Int32Val, *TrapError) {
	if n > math.MaxInt32 {
		return 0, NewTrap(TrapOverflow, span, fmt.Sprintf("%s length %d overflows Int32", kind, n))
	}
	return Int32Val(int32(n)), nil
}

func evalStringMethod(s StringVal, methodName string, args []Value, span cst.Span) (Value, *TrapError) {
	switch methodName {
	case "len":
		if len(args) != 0 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("String.len expects 0 arguments, got %d", len(args)))
		}
		return checkedLenInt32(len(s), span, "String")
	case "startsWith":
		if len(args) != 1 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("String.startsWith expects 1 argument, got %d", len(args)))
		}
		prefix, ok := args[0].(StringVal)
		if !ok {
			return nil, NewTrap(TrapRuntime, span, "String.startsWith expects a String prefix")
		}
		return BoolVal(strings.HasPrefix(string(s), string(prefix))), nil
	case "contains":
		if len(args) != 1 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("String.contains expects 1 argument, got %d", len(args)))
		}
		sub, ok := args[0].(StringVal)
		if !ok {
			return nil, NewTrap(TrapRuntime, span, "String.contains expects a String substring")
		}
		return BoolVal(strings.Contains(string(s), string(sub))), nil
	case "isEmpty":
		if len(args) != 0 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("String.isEmpty expects 0 arguments, got %d", len(args)))
		}
		return BoolVal(len(s) == 0), nil
	case "trim":
		if len(args) != 0 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("String.trim expects 0 arguments, got %d", len(args)))
		}
		return StringVal(strings.TrimSpace(string(s))), nil
	default:
		return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("unknown String method `%s`", methodName))
	}
}

func evalBytesMethod(b *BytesVal, methodName string, args []Value, span cst.Span) (Value, *TrapError) {
	var data []byte
	if b != nil {
		data = b.Data
	}
	switch methodName {
	case "len":
		if len(args) != 0 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Bytes.len expects 0 arguments, got %d", len(args)))
		}
		return checkedLenInt32(len(data), span, "Bytes")
	case "slice":
		if len(args) != 1 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Bytes.slice expects 1 argument, got %d", len(args)))
		}
		rng, ok := args[0].(*RangeVal)
		if !ok || rng == nil {
			return nil, NewTrap(TrapRuntime, span, "Bytes.slice expects a Range<Int32> argument")
		}
		if rng.Start < 0 || rng.End < rng.Start || rng.End > int64(len(data)) {
			return nil, NewTrap(TrapBounds, span, fmt.Sprintf("Bytes.slice range %d..<%d out of bounds for length %d", rng.Start, rng.End, len(data)))
		}
		out := make([]byte, rng.End-rng.Start)
		copy(out, data[rng.Start:rng.End])
		return &BytesVal{Data: out}, nil
	case "compact":
		if len(args) != 0 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Bytes.compact expects 0 arguments, got %d", len(args)))
		}
		out := make([]byte, len(data))
		copy(out, data)
		return &BytesVal{Data: out}, nil
	default:
		return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("unknown Bytes method `%s`", methodName))
	}
}

func evalListMethod(l *ListVal, methodName string, args []Value, span cst.Span) (Value, Value, *TrapError) {
	var elems []Value
	if l != nil {
		elems = l.Elems
	}
	switch methodName {
	case "len":
		if len(args) != 0 {
			return l, nil, NewTrap(TrapRuntime, span, fmt.Sprintf("List.len expects 0 arguments, got %d", len(args)))
		}
		n, trap := checkedLenInt32(len(elems), span, "List")
		return l, n, trap
	case "isEmpty":
		if len(args) != 0 {
			return l, nil, NewTrap(TrapRuntime, span, fmt.Sprintf("List.isEmpty expects 0 arguments, got %d", len(args)))
		}
		return l, BoolVal(len(elems) == 0), nil
	case "push":
		if len(args) != 1 {
			return l, nil, NewTrap(TrapRuntime, span, fmt.Sprintf("List.push expects 1 argument, got %d", len(args)))
		}
		next := make([]Value, len(elems)+1)
		for i, e := range elems {
			next[i] = cloneVal(e)
		}
		next[len(elems)] = cloneVal(args[0])
		var ta []sir.Type
		if l != nil {
			ta = cloneTypeArgs(l.TypeArgs)
		}
		return &ListVal{Elems: next, TypeArgs: ta}, UnitValue, nil
	case "slice":
		if len(args) != 1 {
			return l, nil, NewTrap(TrapRuntime, span, fmt.Sprintf("List.slice expects 1 argument, got %d", len(args)))
		}
		rng, ok := args[0].(*RangeVal)
		if !ok || rng == nil {
			return l, nil, NewTrap(TrapRuntime, span, "List.slice expects a Range<Int32> argument")
		}
		if rng.Start < 0 || rng.End < rng.Start || rng.End > int64(len(elems)) {
			return l, nil, NewTrap(TrapBounds, span, fmt.Sprintf("List.slice range %d..<%d out of bounds for length %d", rng.Start, rng.End, len(elems)))
		}
		out := make([]Value, rng.End-rng.Start)
		for i := range out {
			out[i] = cloneVal(elems[int(rng.Start)+i])
		}
		var ta []sir.Type
		if l != nil {
			ta = cloneTypeArgs(l.TypeArgs)
		}
		return l, &ListVal{Elems: out, TypeArgs: ta}, nil
	case "compact":
		if len(args) != 0 {
			return l, nil, NewTrap(TrapRuntime, span, fmt.Sprintf("List.compact expects 0 arguments, got %d", len(args)))
		}
		out := make([]Value, len(elems))
		for i, e := range elems {
			out[i] = cloneVal(e)
		}
		var ta []sir.Type
		if l != nil {
			ta = cloneTypeArgs(l.TypeArgs)
		}
		return l, &ListVal{Elems: out, TypeArgs: ta}, nil
	case "get":
		if len(args) != 1 {
			return l, nil, NewTrap(TrapRuntime, span, fmt.Sprintf("List.get expects 1 argument, got %d", len(args)))
		}
		idx, ok := args[0].(Int32Val)
		if !ok {
			return l, nil, NewTrap(TrapRuntime, span, "List.get expects an Int32 index")
		}
		if idx < 0 || int(idx) >= len(elems) {
			return l, NewNone(), nil
		}
		return l, NewSome(cloneVal(elems[int(idx)])), nil
	default:
		return l, nil, NewTrap(TrapRuntime, span, fmt.Sprintf("unknown List method `%s`", methodName))
	}
}

func evalMapMethod(m *MapVal, methodName string, args []Value, span cst.Span) (Value, Value, *TrapError) {
	var entries []MapEntry
	if m != nil {
		entries = m.Entries
	}
	switch methodName {
	case "len":
		if len(args) != 0 {
			return m, nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Map.len expects 0 arguments, got %d", len(args)))
		}
		n, trap := checkedLenInt32(len(entries), span, "Map")
		return m, n, trap
	case "isEmpty":
		if len(args) != 0 {
			return m, nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Map.isEmpty expects 0 arguments, got %d", len(args)))
		}
		return m, BoolVal(len(entries) == 0), nil
	case "insert":
		if len(args) != 2 {
			return m, nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Map.insert expects 2 arguments, got %d", len(args)))
		}
		updated := m.Clone().(*MapVal)
		updated.Insert(args[0], args[1])
		return updated, UnitValue, nil
	case "get":
		if len(args) != 1 {
			return m, nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Map.get expects 1 argument, got %d", len(args)))
		}
		if val, ok := m.Get(args[0]); ok {
			return m, NewSome(val), nil
		}
		return m, NewNone(), nil
	case "containsKey":
		if len(args) != 1 {
			return m, nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Map.containsKey expects 1 argument, got %d", len(args)))
		}
		return m, BoolVal(m.ContainsKey(args[0])), nil
	case "remove":
		if len(args) != 1 {
			return m, nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Map.remove expects 1 argument, got %d", len(args)))
		}
		updated := m.Clone().(*MapVal)
		if removed, ok := updated.Remove(args[0]); ok {
			return updated, NewSome(removed), nil
		}
		return updated, NewNone(), nil
	case "sameEntries":
		if len(args) != 1 {
			return m, nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Map.sameEntries expects 1 argument, got %d", len(args)))
		}
		other, ok := args[0].(*MapVal)
		if !ok {
			return m, nil, NewTrap(TrapRuntime, span, "Map.sameEntries expects a Map argument")
		}
		return m, BoolVal(MapSameEntries(m, other)), nil
	default:
		return m, nil, NewTrap(TrapRuntime, span, fmt.Sprintf("unknown Map method `%s`", methodName))
	}
}

func evalSetMethod(s *SetVal, methodName string, args []Value, span cst.Span) (Value, Value, *TrapError) {
	var elems []Value
	if s != nil {
		elems = s.Elems
	}
	switch methodName {
	case "len":
		if len(args) != 0 {
			return s, nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Set.len expects 0 arguments, got %d", len(args)))
		}
		n, trap := checkedLenInt32(len(elems), span, "Set")
		return s, n, trap
	case "isEmpty":
		if len(args) != 0 {
			return s, nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Set.isEmpty expects 0 arguments, got %d", len(args)))
		}
		return s, BoolVal(len(elems) == 0), nil
	case "insert":
		if len(args) != 1 {
			return s, nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Set.insert expects 1 argument, got %d", len(args)))
		}
		updated := s.Clone().(*SetVal)
		updated.Insert(args[0])
		return updated, UnitValue, nil
	case "contains":
		if len(args) != 1 {
			return s, nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Set.contains expects 1 argument, got %d", len(args)))
		}
		return s, BoolVal(s.Contains(args[0])), nil
	case "remove":
		if len(args) != 1 {
			return s, nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Set.remove expects 1 argument, got %d", len(args)))
		}
		updated := s.Clone().(*SetVal)
		removed := updated.Remove(args[0])
		return updated, BoolVal(removed), nil
	case "sameElements":
		if len(args) != 1 {
			return s, nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Set.sameElements expects 1 argument, got %d", len(args)))
		}
		other, ok := args[0].(*SetVal)
		if !ok {
			return s, nil, NewTrap(TrapRuntime, span, "Set.sameElements expects a Set argument")
		}
		return s, BoolVal(SetSameElements(s, other)), nil
	default:
		return s, nil, NewTrap(TrapRuntime, span, fmt.Sprintf("unknown Set method `%s`", methodName))
	}
}

func extractIndex(index Value, span cst.Span) (int64, *TrapError) {
	switch idx := index.(type) {
	case Int32Val:
		return int64(idx), nil
	case Int64Val:
		return int64(idx), nil
	default:
		return 0, NewTrap(TrapRuntime, span, "index expression must evaluate to an integer")
	}
}

// EvalIndex performs bounds-checked indexing (`target[index]`) on List and Bytes.
func EvalIndex(target Value, index Value, span cst.Span) (Value, *TrapError) {
	idx, trap := extractIndex(index, span)
	if trap != nil {
		return nil, trap
	}
	switch t := target.(type) {
	case *ListVal:
		var elems []Value
		if t != nil {
			elems = t.Elems
		}
		if idx < 0 || idx >= int64(len(elems)) {
			return nil, NewTrap(TrapBounds, span, fmt.Sprintf("List index %d out of bounds for length %d", idx, len(elems)))
		}
		return cloneVal(elems[int(idx)]), nil
	case *BytesVal:
		var data []byte
		if t != nil {
			data = t.Data
		}
		if idx < 0 || idx >= int64(len(data)) {
			return nil, NewTrap(TrapBounds, span, fmt.Sprintf("Bytes index %d out of bounds for length %d", idx, len(data)))
		}
		return Int32Val(int32(data[int(idx)])), nil
	default:
		return nil, NewTrap(TrapRuntime, span, "cannot index into non-indexable value")
	}
}

// EvalIndexAssign performs bounds-checked CoW index assignment (`target[index] = val`)
// on List and Bytes, returning the updated container without mutating shared copies.
func EvalIndexAssign(target Value, index Value, val Value, span cst.Span) (Value, *TrapError) {
	idx, trap := extractIndex(index, span)
	if trap != nil {
		return nil, trap
	}
	switch t := target.(type) {
	case *ListVal:
		var elems []Value
		if t != nil {
			elems = t.Elems
		}
		if idx < 0 || idx >= int64(len(elems)) {
			return nil, NewTrap(TrapBounds, span, fmt.Sprintf("List index %d out of bounds for length %d", idx, len(elems)))
		}
		updated := t.Clone().(*ListVal)
		updated.Elems[int(idx)] = cloneVal(val)
		return updated, nil
	case *BytesVal:
		var data []byte
		if t != nil {
			data = t.Data
		}
		if idx < 0 || idx >= int64(len(data)) {
			return nil, NewTrap(TrapBounds, span, fmt.Sprintf("Bytes index %d out of bounds for length %d", idx, len(data)))
		}
		bv, ok := val.(Int32Val)
		if !ok {
			return nil, NewTrap(TrapRuntime, span, "Bytes index assignment expects an Int32 byte value (0..255)")
		}
		if bv < 0 || bv > 255 {
			return nil, NewTrap(TrapBounds, span, fmt.Sprintf("Bytes element value %d out of range 0..255", bv))
		}
		updated := t.Clone().(*BytesVal)
		updated.Data[int(idx)] = byte(bv)
		return updated, nil
	default:
		return nil, NewTrap(TrapRuntime, span, "cannot assign index on non-indexable value")
	}
}
