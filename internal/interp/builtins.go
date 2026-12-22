package interp

import (
	"fmt"
	"math"
	"math/bits"
	"strings"
	"unicode/utf8"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/sir"
)

const (
	maxListWithCapacity  = 16 * 1024 * 1024
	maxBytesWithCapacity = 67108864 // 64 MiB (Opus L6)
)

func nextGrowCap(curCap, needed, minCap int) int {
	if needed <= 0 {
		return 0
	}
	next := curCap * 2
	if next < minCap {
		next = minCap
	}
	if next < needed {
		next = needed
	}
	if next > math.MaxInt32 {
		next = needed
	}
	return next
}

// EvalPreludeAssocFn evaluates built-in Prelude and standard-library associated
// functions matching `internal/sir/builtin_std.go`.
func EvalPreludeAssocFn(typeName, fnName string, args []Value, span cst.Span) (Value, *TrapError) {
	switch typeName {
	case "Int32":
		switch fnName {
		case "truncFrom":
			if len(args) != 1 {
				return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Int32.truncFrom expects 1 argument, got %d", len(args)))
			}
			v, ok := args[0].(Int64Val)
			if !ok {
				return nil, NewTrap(TrapRuntime, span, "Int32.truncFrom expects an Int64 argument")
			}
			return Int32Val(int32(uint32(uint64(v)))), nil
		case "tryFrom":
			if len(args) != 1 {
				return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Int32.tryFrom expects 1 argument, got %d", len(args)))
			}
			v, ok := args[0].(Int64Val)
			if !ok {
				return nil, NewTrap(TrapRuntime, span, "Int32.tryFrom expects an Int64 argument")
			}
			if int64(v) < math.MinInt32 || int64(v) > math.MaxInt32 {
				return NewNone(), nil
			}
			return NewSome(Int32Val(int32(v))), nil
		}

	case "Int64":
		switch fnName {
		case "fromInt32":
			if len(args) != 1 {
				return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Int64.fromInt32 expects 1 argument, got %d", len(args)))
			}
			v, ok := args[0].(Int32Val)
			if !ok {
				return nil, NewTrap(TrapRuntime, span, "Int64.fromInt32 expects an Int32 argument")
			}
			return Int64Val(int64(v)), nil
		case "fromInt32Unsigned":
			if len(args) != 1 {
				return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Int64.fromInt32Unsigned expects 1 argument, got %d", len(args)))
			}
			v, ok := args[0].(Int32Val)
			if !ok {
				return nil, NewTrap(TrapRuntime, span, "Int64.fromInt32Unsigned expects an Int32 argument")
			}
			return Int64Val(int64(uint32(v))), nil
		case "fromHiLo":
			if len(args) != 2 {
				return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Int64.fromHiLo expects 2 arguments, got %d", len(args)))
			}
			hi, ok1 := args[0].(Int32Val)
			lo, ok2 := args[1].(Int32Val)
			if !ok1 || !ok2 {
				return nil, NewTrap(TrapRuntime, span, "Int64.fromHiLo expects two Int32 arguments")
			}
			return Int64Val(int64(uint64(uint32(hi))<<32 | uint64(uint32(lo)))), nil
		}

	case "Float64":
		if fnName == "fromBits" {
			if len(args) != 1 {
				return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Float64.fromBits expects 1 argument, got %d", len(args)))
			}
			b, ok := args[0].(Int64Val)
			if !ok {
				return nil, NewTrap(TrapRuntime, span, "Float64.fromBits expects an Int64 argument")
			}
			u := uint64(b)
			// Opus B5: canonicalize every NaN bit-pattern (qNaN, sNaN, negative NaN, payload NaN).
			if (u&0x7FF0000000000000 == 0x7FF0000000000000) && (u&0x000FFFFFFFFFFFFF != 0) {
				return Float64Val(math.Float64frombits(canonicalNaNBits)), nil
			}
			return Float64Val(math.Float64frombits(u)), nil
		}

	case "String":
		if fnName == "fromUtf8" {
			if len(args) != 1 {
				return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("String.fromUtf8 expects 1 argument, got %d", len(args)))
			}
			bv, ok := args[0].(*BytesVal)
			if !ok {
				return nil, NewTrap(TrapRuntime, span, "String.fromUtf8 expects a Bytes argument")
			}
			data := bv.view()
			if !utf8.Valid(data) {
				return NewErr(StringVal("invalid UTF-8 byte sequence")), nil
			}
			return NewOk(StringVal(string(data))), nil
		}

	case "Bytes":
		switch fnName {
		case "new":
			if len(args) != 0 {
				return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Bytes.new expects 0 arguments, got %d", len(args)))
			}
			return &BytesVal{}, nil
		case "withCapacity":
			if len(args) != 1 {
				return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Bytes.withCapacity expects 1 argument, got %d", len(args)))
			}
			capVal, ok := args[0].(Int32Val)
			if !ok {
				return nil, NewTrap(TrapRuntime, span, "Bytes.withCapacity expects an Int32 capacity")
			}
			if capVal < 0 || int64(capVal) > maxBytesWithCapacity {
				return nil, NewTrap(TrapBounds, span, fmt.Sprintf("Bytes.withCapacity capacity out of bounds: %d", capVal))
			}
			if capVal == 0 {
				return &BytesVal{}, nil
			}
			buf := newBytesBuf(int(capVal))
			return makeBytesFromBuf(buf, 0, 0), nil
		case "fromList":
			if len(args) != 1 {
				return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Bytes.fromList expects 1 argument, got %d", len(args)))
			}
			lv, ok := args[0].(*ListVal)
			if !ok {
				return nil, NewTrap(TrapRuntime, span, "Bytes.fromList expects a List<Int32> argument")
			}
			elems := lv.view()
			if len(elems) > math.MaxInt32 {
				return nil, NewTrap(TrapOverflow, span, fmt.Sprintf("Bytes.fromList length %d overflows Int32", len(elems)))
			}
			if len(elems) == 0 {
				return NewOk(&BytesVal{}), nil
			}
			buf := newBytesBuf(len(elems))
			for i, el := range elems {
				iv, ok := el.(Int32Val)
				if !ok {
					return nil, NewTrap(TrapRuntime, span, "Bytes.fromList expects Int32 elements")
				}
				if iv < 0 || iv > 255 {
					return NewErr(StringVal("byte value out of range 0..255")), nil
				}
				buf.data[i] = byte(iv)
			}
			buf.claimed.Store(int64(len(elems)))
			return NewOk(makeBytesFromBuf(buf, 0, len(elems))), nil
		}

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
			if capVal == 0 {
				return &ListVal{}, nil
			}
			buf := newListBuf(int(capVal))
			return makeListFromBuf(buf, 0, 0, nil), nil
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
// For `mut self` methods, updatedRecv is a freshly CoW-updated receiver so shared
// values are never aliased or mutated in place.
func EvalPreludeMethod(recv Value, methodName string, args []Value, span cst.Span) (updatedRecv Value, ret Value, trap *TrapError) {
	switch r := recv.(type) {
	case Int32Val:
		ret, trap = evalInt32Method(r, methodName, args, span)
		return recv, ret, trap
	case Int64Val:
		ret, trap = evalInt64Method(r, methodName, args, span)
		return recv, ret, trap
	case Float64Val:
		ret, trap = evalFloat64Method(r, methodName, args, span)
		return recv, ret, trap
	case StringVal:
		ret, trap = evalStringMethod(r, methodName, args, span)
		return recv, ret, trap
	case *BytesVal:
		return evalBytesMethod(r, methodName, args, span)
	case *ListVal:
		return evalListMethod(r, methodName, args, span)
	case *MapVal:
		return evalMapMethod(r, methodName, args, span)
	case *SetVal:
		return evalSetMethod(r, methodName, args, span)
	case *EnumVal:
		if r != nil && r.Module == "" {
			switch r.EnumName {
			case "Option":
				ret, trap = evalOptionMethod(r, methodName, args, span)
				return recv, ret, trap
			case "Result":
				ret, trap = evalResultMethod(r, methodName, args, span)
				return recv, ret, trap
			}
		}
		return recv, nil, NewTrap(TrapRuntime, span, fmt.Sprintf("unsupported receiver for built-in method `%s`", methodName))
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

func evalInt32Method(a Int32Val, methodName string, args []Value, span cst.Span) (Value, *TrapError) {
	switch methodName {
	case "wrappingAdd":
		if len(args) != 1 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Int32.wrappingAdd expects 1 argument, got %d", len(args)))
		}
		b, ok := args[0].(Int32Val)
		if !ok {
			return nil, NewTrap(TrapRuntime, span, "Int32.wrappingAdd expects an Int32 argument")
		}
		return Int32Val(int32(uint32(a) + uint32(b))), nil
	case "wrappingSub":
		if len(args) != 1 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Int32.wrappingSub expects 1 argument, got %d", len(args)))
		}
		b, ok := args[0].(Int32Val)
		if !ok {
			return nil, NewTrap(TrapRuntime, span, "Int32.wrappingSub expects an Int32 argument")
		}
		return Int32Val(int32(uint32(a) - uint32(b))), nil
	case "wrappingMul":
		if len(args) != 1 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Int32.wrappingMul expects 1 argument, got %d", len(args)))
		}
		b, ok := args[0].(Int32Val)
		if !ok {
			return nil, NewTrap(TrapRuntime, span, "Int32.wrappingMul expects an Int32 argument")
		}
		return Int32Val(int32(uint32(a) * uint32(b))), nil
	case "toFloat64":
		if len(args) != 0 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Int32.toFloat64 expects 0 arguments, got %d", len(args)))
		}
		return Float64Val(float64(a)), nil
	case "bitAnd":
		if len(args) != 1 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Int32.bitAnd expects 1 argument, got %d", len(args)))
		}
		b, ok := args[0].(Int32Val)
		if !ok {
			return nil, NewTrap(TrapRuntime, span, "Int32.bitAnd expects an Int32 argument")
		}
		return Int32Val(a & b), nil
	case "bitOr":
		if len(args) != 1 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Int32.bitOr expects 1 argument, got %d", len(args)))
		}
		b, ok := args[0].(Int32Val)
		if !ok {
			return nil, NewTrap(TrapRuntime, span, "Int32.bitOr expects an Int32 argument")
		}
		return Int32Val(a | b), nil
	case "bitXor":
		if len(args) != 1 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Int32.bitXor expects 1 argument, got %d", len(args)))
		}
		b, ok := args[0].(Int32Val)
		if !ok {
			return nil, NewTrap(TrapRuntime, span, "Int32.bitXor expects an Int32 argument")
		}
		return Int32Val(a ^ b), nil
	case "bitNot":
		if len(args) != 0 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Int32.bitNot expects 0 arguments, got %d", len(args)))
		}
		return Int32Val(^a), nil
	case "shl", "shrU", "shrS", "rotl", "rotr":
		if len(args) != 1 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Int32.%s expects 1 argument, got %d", methodName, len(args)))
		}
		shift, ok := args[0].(Int32Val)
		if !ok {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Int32.%s expects an Int32 shift count", methodName))
		}
		if shift < 0 || shift >= 32 {
			return nil, NewTrap(TrapBounds, span, fmt.Sprintf("Int32.%s shift count %d out of bounds (must be 0..<32)", methodName, shift))
		}
		switch methodName {
		case "shl":
			return Int32Val(int32(uint32(a) << uint(shift))), nil
		case "shrU":
			return Int32Val(int32(uint32(a) >> uint(shift))), nil
		case "shrS":
			return Int32Val(int32(a) >> uint(shift)), nil
		case "rotl":
			return Int32Val(int32(bits.RotateLeft32(uint32(a), int(shift)))), nil
		case "rotr":
			return Int32Val(int32(bits.RotateLeft32(uint32(a), -int(shift)))), nil
		}
	}
	return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("unknown Int32 method `%s`", methodName))
}

func evalInt64Method(a Int64Val, methodName string, args []Value, span cst.Span) (Value, *TrapError) {
	switch methodName {
	case "wrappingAdd":
		if len(args) != 1 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Int64.wrappingAdd expects 1 argument, got %d", len(args)))
		}
		b, ok := args[0].(Int64Val)
		if !ok {
			return nil, NewTrap(TrapRuntime, span, "Int64.wrappingAdd expects an Int64 argument")
		}
		return Int64Val(int64(uint64(a) + uint64(b))), nil
	case "wrappingSub":
		if len(args) != 1 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Int64.wrappingSub expects 1 argument, got %d", len(args)))
		}
		b, ok := args[0].(Int64Val)
		if !ok {
			return nil, NewTrap(TrapRuntime, span, "Int64.wrappingSub expects an Int64 argument")
		}
		return Int64Val(int64(uint64(a) - uint64(b))), nil
	case "wrappingMul":
		if len(args) != 1 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Int64.wrappingMul expects 1 argument, got %d", len(args)))
		}
		b, ok := args[0].(Int64Val)
		if !ok {
			return nil, NewTrap(TrapRuntime, span, "Int64.wrappingMul expects an Int64 argument")
		}
		return Int64Val(int64(uint64(a) * uint64(b))), nil
	case "mulHiU":
		if len(args) != 1 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Int64.mulHiU expects 1 argument, got %d", len(args)))
		}
		b, ok := args[0].(Int64Val)
		if !ok {
			return nil, NewTrap(TrapRuntime, span, "Int64.mulHiU expects an Int64 argument")
		}
		hi, _ := bits.Mul64(uint64(a), uint64(b))
		return Int64Val(int64(hi)), nil
	case "toFloat64":
		if len(args) != 0 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Int64.toFloat64 expects 0 arguments, got %d", len(args)))
		}
		return Float64Val(float64(a)), nil
	case "bitAnd":
		if len(args) != 1 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Int64.bitAnd expects 1 argument, got %d", len(args)))
		}
		b, ok := args[0].(Int64Val)
		if !ok {
			return nil, NewTrap(TrapRuntime, span, "Int64.bitAnd expects an Int64 argument")
		}
		return Int64Val(a & b), nil
	case "bitOr":
		if len(args) != 1 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Int64.bitOr expects 1 argument, got %d", len(args)))
		}
		b, ok := args[0].(Int64Val)
		if !ok {
			return nil, NewTrap(TrapRuntime, span, "Int64.bitOr expects an Int64 argument")
		}
		return Int64Val(a | b), nil
	case "bitXor":
		if len(args) != 1 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Int64.bitXor expects 1 argument, got %d", len(args)))
		}
		b, ok := args[0].(Int64Val)
		if !ok {
			return nil, NewTrap(TrapRuntime, span, "Int64.bitXor expects an Int64 argument")
		}
		return Int64Val(a ^ b), nil
	case "bitNot":
		if len(args) != 0 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Int64.bitNot expects 0 arguments, got %d", len(args)))
		}
		return Int64Val(^a), nil
	case "shl", "shrU", "shrS", "rotl", "rotr":
		if len(args) != 1 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Int64.%s expects 1 argument, got %d", methodName, len(args)))
		}
		shift, ok := args[0].(Int32Val)
		if !ok {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Int64.%s expects an Int32 shift count", methodName))
		}
		if shift < 0 || shift >= 64 {
			return nil, NewTrap(TrapBounds, span, fmt.Sprintf("Int64.%s shift count %d out of bounds (must be 0..<64)", methodName, shift))
		}
		switch methodName {
		case "shl":
			return Int64Val(int64(uint64(a) << uint(shift))), nil
		case "shrU":
			return Int64Val(int64(uint64(a) >> uint(shift))), nil
		case "shrS":
			return Int64Val(int64(a) >> uint(shift)), nil
		case "rotl":
			return Int64Val(int64(bits.RotateLeft64(uint64(a), int(shift)))), nil
		case "rotr":
			return Int64Val(int64(bits.RotateLeft64(uint64(a), -int(shift)))), nil
		}
	}
	return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("unknown Int64 method `%s`", methodName))
}

func evalFloat64Method(v Float64Val, methodName string, args []Value, span cst.Span) (Value, *TrapError) {
	f := float64(v)
	switch methodName {
	case "toBits":
		if len(args) != 0 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Float64.toBits expects 0 arguments, got %d", len(args)))
		}
		// Opus B5: canonicalize NaN on toBits as well.
		if f != f {
			return Int64Val(int64(canonicalNaNBits)), nil
		}
		return Int64Val(int64(math.Float64bits(f))), nil
	case "isNaN":
		if len(args) != 0 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Float64.isNaN expects 0 arguments, got %d", len(args)))
		}
		return BoolVal(math.IsNaN(f)), nil
	case "isInfinite":
		if len(args) != 0 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Float64.isInfinite expects 0 arguments, got %d", len(args)))
		}
		return BoolVal(math.IsInf(f, 0)), nil
	case "isFinite":
		if len(args) != 0 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Float64.isFinite expects 0 arguments, got %d", len(args)))
		}
		return BoolVal(!math.IsNaN(f) && !math.IsInf(f, 0)), nil
	default:
		return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("unknown Float64 method `%s`", methodName))
	}
}

func isUTF8ScalarBoundary(s string, idx int) bool {
	return idx == 0 || idx == len(s) || (s[idx]&0xC0) != 0x80
}

func evalStringMethod(s StringVal, methodName string, args []Value, span cst.Span) (Value, *TrapError) {
	str := string(s)
	switch methodName {
	case "len":
		if len(args) != 0 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("String.len expects 0 arguments, got %d", len(args)))
		}
		return checkedLenInt32(len(str), span, "String")
	case "startsWith":
		if len(args) != 1 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("String.startsWith expects 1 argument, got %d", len(args)))
		}
		prefix, ok := args[0].(StringVal)
		if !ok {
			return nil, NewTrap(TrapRuntime, span, "String.startsWith expects a String prefix")
		}
		return BoolVal(strings.HasPrefix(str, string(prefix))), nil
	case "endsWith":
		if len(args) != 1 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("String.endsWith expects 1 argument, got %d", len(args)))
		}
		suffix, ok := args[0].(StringVal)
		if !ok {
			return nil, NewTrap(TrapRuntime, span, "String.endsWith expects a String suffix")
		}
		return BoolVal(strings.HasSuffix(str, string(suffix))), nil
	case "contains":
		if len(args) != 1 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("String.contains expects 1 argument, got %d", len(args)))
		}
		sub, ok := args[0].(StringVal)
		if !ok {
			return nil, NewTrap(TrapRuntime, span, "String.contains expects a String substring")
		}
		return BoolVal(strings.Contains(str, string(sub))), nil
	case "isEmpty":
		if len(args) != 0 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("String.isEmpty expects 0 arguments, got %d", len(args)))
		}
		return BoolVal(len(str) == 0), nil
	case "trim":
		if len(args) != 0 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("String.trim expects 0 arguments, got %d", len(args)))
		}
		return StringVal(strings.TrimSpace(str)), nil
	case "byteAt":
		if len(args) != 1 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("String.byteAt expects 1 argument, got %d", len(args)))
		}
		idx, ok := args[0].(Int32Val)
		if !ok {
			return nil, NewTrap(TrapRuntime, span, "String.byteAt expects an Int32 index")
		}
		if idx < 0 || int(idx) >= len(str) {
			return nil, NewTrap(TrapBounds, span, fmt.Sprintf("String.byteAt index %d out of bounds for length %d", idx, len(str)))
		}
		return Int32Val(int32(str[int(idx)])), nil
	case "getByte":
		if len(args) != 1 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("String.getByte expects 1 argument, got %d", len(args)))
		}
		idx, ok := args[0].(Int32Val)
		if !ok {
			return nil, NewTrap(TrapRuntime, span, "String.getByte expects an Int32 index")
		}
		if idx < 0 || int(idx) >= len(str) {
			return NewNone(), nil
		}
		return NewSome(Int32Val(int32(str[int(idx)]))), nil
	case "slice":
		if len(args) != 1 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("String.slice expects 1 argument, got %d", len(args)))
		}
		rng, ok := args[0].(*RangeVal)
		if !ok || rng == nil {
			return nil, NewTrap(TrapRuntime, span, "String.slice expects a Range<Int32> argument")
		}
		if rng.Start < 0 || rng.End < rng.Start || rng.End > int64(len(str)) {
			return nil, NewTrap(TrapBounds, span, fmt.Sprintf("String.slice range %d..<%d out of bounds for length %d", rng.Start, rng.End, len(str)))
		}
		lo, hi := int(rng.Start), int(rng.End)
		if !isUTF8ScalarBoundary(str, lo) || !isUTF8ScalarBoundary(str, hi) {
			return nil, NewTrap(TrapBounds, span, fmt.Sprintf("String.slice range %d..<%d does not lie on UTF-8 scalar boundaries", lo, hi))
		}
		return StringVal(str[lo:hi]), nil
	case "toBytes":
		if len(args) != 0 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("String.toBytes expects 0 arguments, got %d", len(args)))
		}
		return NewBytesVal([]byte(str)), nil
	case "indexOf":
		if len(args) != 1 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("String.indexOf expects 1 argument, got %d", len(args)))
		}
		sub, ok := args[0].(StringVal)
		if !ok {
			return nil, NewTrap(TrapRuntime, span, "String.indexOf expects a String substring")
		}
		idx := strings.Index(str, string(sub))
		if idx < 0 {
			return NewNone(), nil
		}
		if idx > math.MaxInt32 {
			return nil, NewTrap(TrapOverflow, span, fmt.Sprintf("String.indexOf index %d overflows Int32", idx))
		}
		return NewSome(Int32Val(int32(idx))), nil
	case "split":
		if len(args) != 1 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("String.split expects 1 argument, got %d", len(args)))
		}
		sep, ok := args[0].(StringVal)
		if !ok {
			return nil, NewTrap(TrapRuntime, span, "String.split expects a String separator")
		}
		// Opus B3: empty separator traps deterministically with SHR-TRAP-BOUNDS.
		if len(sep) == 0 {
			return nil, NewTrap(TrapBounds, span, "String.split: empty separator")
		}
		parts := strings.Split(str, string(sep))
		if len(parts) > math.MaxInt32 {
			return nil, NewTrap(TrapOverflow, span, fmt.Sprintf("String.split result length %d overflows Int32", len(parts)))
		}
		buf := newListBuf(len(parts))
		for i, p := range parts {
			buf.data[i] = StringVal(p)
		}
		buf.claimed.Store(int64(len(parts)))
		return makeListFromBuf(buf, 0, len(parts), []sir.Type{sir.TypeString}), nil
	case "replace":
		if len(args) != 2 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("String.replace expects 2 arguments, got %d", len(args)))
		}
		oldSub, ok1 := args[0].(StringVal)
		newSub, ok2 := args[1].(StringVal)
		if !ok1 || !ok2 {
			return nil, NewTrap(TrapRuntime, span, "String.replace expects String arguments")
		}
		// Opus B3: empty old substring traps deterministically with SHR-TRAP-BOUNDS.
		if len(oldSub) == 0 {
			return nil, NewTrap(TrapBounds, span, "String.replace: empty old substring")
		}
		return StringVal(strings.ReplaceAll(str, string(oldSub), string(newSub))), nil
	default:
		return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("unknown String method `%s`", methodName))
	}
}

func evalBytesMethod(b *BytesVal, methodName string, args []Value, span cst.Span) (Value, Value, *TrapError) {
	data := b.view()
	switch methodName {
	case "len":
		if len(args) != 0 {
			return b, nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Bytes.len expects 0 arguments, got %d", len(args)))
		}
		n, trap := checkedLenInt32(len(data), span, "Bytes")
		return b, n, trap
	case "isEmpty":
		if len(args) != 0 {
			return b, nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Bytes.isEmpty expects 0 arguments, got %d", len(args)))
		}
		return b, BoolVal(len(data) == 0), nil
	case "get":
		if len(args) != 1 {
			return b, nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Bytes.get expects 1 argument, got %d", len(args)))
		}
		idx, ok := args[0].(Int32Val)
		if !ok {
			return b, nil, NewTrap(TrapRuntime, span, "Bytes.get expects an Int32 index")
		}
		if idx < 0 || int(idx) >= len(data) {
			return b, NewNone(), nil
		}
		return b, NewSome(Int32Val(int32(data[int(idx)]))), nil
	case "byteAt":
		if len(args) != 1 {
			return b, nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Bytes.byteAt expects 1 argument, got %d", len(args)))
		}
		idx, ok := args[0].(Int32Val)
		if !ok {
			return b, nil, NewTrap(TrapRuntime, span, "Bytes.byteAt expects an Int32 index")
		}
		if idx < 0 || int(idx) >= len(data) {
			return b, nil, NewTrap(TrapBounds, span, fmt.Sprintf("Bytes.byteAt index %d out of bounds for length %d", idx, len(data)))
		}
		return b, Int32Val(int32(data[int(idx)])), nil
	case "slice":
		if len(args) != 1 {
			return b, nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Bytes.slice expects 1 argument, got %d", len(args)))
		}
		rng, ok := args[0].(*RangeVal)
		if !ok || rng == nil {
			return b, nil, NewTrap(TrapRuntime, span, "Bytes.slice expects a Range<Int32> argument")
		}
		if rng.Start < 0 || rng.End < rng.Start || rng.End > int64(len(data)) {
			return b, nil, NewTrap(TrapBounds, span, fmt.Sprintf("Bytes.slice range %d..<%d out of bounds for length %d", rng.Start, rng.End, len(data)))
		}
		start := int(rng.Start)
		subLen := int(rng.End - rng.Start)
		if subLen == 0 {
			return b, &BytesVal{}, nil
		}
		// Opus L2: slice NEVER decrements buf.claimed; O(1) view share when buf != nil.
		if b != nil && b.buf != nil {
			return b, makeBytesFromBuf(b.buf, b.off+start, subLen), nil
		}
		return b, NewBytesVal(data[start : start+subLen]), nil
	case "compact":
		if len(args) != 0 {
			return b, nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Bytes.compact expects 0 arguments, got %d", len(args)))
		}
		return b, NewBytesVal(data), nil
	case "push":
		if len(args) != 1 {
			return b, nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Bytes.push expects 1 argument, got %d", len(args)))
		}
		bv, ok := args[0].(Int32Val)
		if !ok {
			return b, nil, NewTrap(TrapRuntime, span, "Bytes.push expects an Int32 byte value (0..255)")
		}
		if bv < 0 || bv > 255 {
			return b, nil, NewTrap(TrapBounds, span, fmt.Sprintf("Bytes.push value %d out of range 0..255", bv))
		}
		if len(data) >= math.MaxInt32 {
			return b, nil, NewTrap(TrapOverflow, span, "Bytes.push length overflows Int32")
		}
		// Opus L2: compute element BEFORE CAS.
		bt := byte(bv)
		if b != nil && b.buf != nil {
			end := int64(b.off + b.ln)
			newEnd := end + 1
			if newEnd <= int64(len(b.buf.data)) && b.buf.claimed.CompareAndSwap(end, newEnd) {
				b.buf.data[end] = bt
				return makeBytesFromBuf(b.buf, b.off, b.ln+1), UnitValue, nil
			}
		}
		newLen := len(data) + 1
		curCap := 0
		if b != nil && b.buf != nil {
			curCap = len(b.buf.data)
		}
		newBuf := newBytesBuf(nextGrowCap(curCap, newLen, 16))
		copy(newBuf.data, data)
		newBuf.data[len(data)] = bt
		newBuf.claimed.Store(int64(newLen))
		return makeBytesFromBuf(newBuf, 0, newLen), UnitValue, nil
	case "append":
		if len(args) != 1 {
			return b, nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Bytes.append expects 1 argument, got %d", len(args)))
		}
		other, ok := args[0].(*BytesVal)
		if !ok {
			return b, nil, NewTrap(TrapRuntime, span, "Bytes.append expects a Bytes argument")
		}
		// Snapshot otherView BEFORE writing so b.append(b) is 100% safe.
		otherView := other.view()
		if int64(len(data))+int64(len(otherView)) > math.MaxInt32 {
			return b, nil, NewTrap(TrapOverflow, span, fmt.Sprintf("Bytes.append length %d overflows Int32", int64(len(data))+int64(len(otherView))))
		}
		if len(otherView) == 0 {
			if b == nil {
				return &BytesVal{}, UnitValue, nil
			}
			return b, UnitValue, nil
		}
		if b != nil && b.buf != nil {
			end := int64(b.off + b.ln)
			newEnd := end + int64(len(otherView))
			if newEnd <= int64(len(b.buf.data)) && b.buf.claimed.CompareAndSwap(end, newEnd) {
				copy(b.buf.data[end:newEnd], otherView)
				return makeBytesFromBuf(b.buf, b.off, b.ln+len(otherView)), UnitValue, nil
			}
		}
		newLen := len(data) + len(otherView)
		curCap := 0
		if b != nil && b.buf != nil {
			curCap = len(b.buf.data)
		}
		newBuf := newBytesBuf(nextGrowCap(curCap, newLen, 16))
		copy(newBuf.data, data)
		copy(newBuf.data[len(data):newLen], otherView)
		newBuf.claimed.Store(int64(newLen))
		return makeBytesFromBuf(newBuf, 0, newLen), UnitValue, nil
	case "concat":
		if len(args) != 1 {
			return b, nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Bytes.concat expects 1 argument, got %d", len(args)))
		}
		other, ok := args[0].(*BytesVal)
		if !ok {
			return b, nil, NewTrap(TrapRuntime, span, "Bytes.concat expects a Bytes argument")
		}
		otherView := other.view()
		if int64(len(data))+int64(len(otherView)) > math.MaxInt32 {
			return b, nil, NewTrap(TrapOverflow, span, fmt.Sprintf("Bytes.concat length %d overflows Int32", int64(len(data))+int64(len(otherView))))
		}
		total := len(data) + len(otherView)
		if total == 0 {
			return b, &BytesVal{}, nil
		}
		newBuf := newBytesBuf(total)
		copy(newBuf.data, data)
		copy(newBuf.data[len(data):total], otherView)
		newBuf.claimed.Store(int64(total))
		return b, makeBytesFromBuf(newBuf, 0, total), nil
	default:
		return b, nil, NewTrap(TrapRuntime, span, fmt.Sprintf("unknown Bytes method `%s`", methodName))
	}
}

func evalListMethod(l *ListVal, methodName string, args []Value, span cst.Span) (Value, Value, *TrapError) {
	elems := l.view()
	var ta []sir.Type
	if l != nil {
		ta = l.TypeArgs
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
		if len(elems) >= math.MaxInt32 {
			return l, nil, NewTrap(TrapOverflow, span, "List.push length overflows Int32")
		}
		// Opus L2: compute/clone element BEFORE CAS.
		item := cloneVal(args[0])
		if l != nil && l.buf != nil {
			end := int64(l.off + l.ln)
			newEnd := end + 1
			if newEnd <= int64(len(l.buf.data)) && l.buf.claimed.CompareAndSwap(end, newEnd) {
				l.buf.data[end] = item
				return makeListFromBuf(l.buf, l.off, l.ln+1, ta), UnitValue, nil
			}
		}
		newLen := len(elems) + 1
		curCap := 0
		if l != nil && l.buf != nil {
			curCap = len(l.buf.data)
		}
		newBuf := newListBuf(nextGrowCap(curCap, newLen, 8))
		for i, e := range elems {
			newBuf.data[i] = cloneVal(e)
		}
		newBuf.data[len(elems)] = item
		newBuf.claimed.Store(int64(newLen))
		return makeListFromBuf(newBuf, 0, newLen, ta), UnitValue, nil
	case "pop":
		if len(args) != 0 {
			return l, nil, NewTrap(TrapRuntime, span, fmt.Sprintf("List.pop expects 0 arguments, got %d", len(args)))
		}
		if len(elems) == 0 {
			if l == nil {
				return &ListVal{}, NewNone(), nil
			}
			return l, NewNone(), nil
		}
		last := cloneVal(elems[len(elems)-1])
		// Opus L2: pop NEVER decrements buf.claimed.
		if l != nil && l.buf != nil {
			return makeListFromBuf(l.buf, l.off, l.ln-1, ta), NewSome(last), nil
		}
		return NewListVal(elems[:len(elems)-1], ta), NewSome(last), nil
	case "append":
		if len(args) != 1 {
			return l, nil, NewTrap(TrapRuntime, span, fmt.Sprintf("List.append expects 1 argument, got %d", len(args)))
		}
		other, ok := args[0].(*ListVal)
		if !ok {
			return l, nil, NewTrap(TrapRuntime, span, "List.append expects a List argument")
		}
		// Snapshot otherView BEFORE writing so xs.append(xs) is 100% safe.
		otherView := other.view()
		if int64(len(elems))+int64(len(otherView)) > math.MaxInt32 {
			return l, nil, NewTrap(TrapOverflow, span, fmt.Sprintf("List.append length %d overflows Int32", int64(len(elems))+int64(len(otherView))))
		}
		if len(otherView) == 0 {
			if l == nil {
				return &ListVal{TypeArgs: cloneTypeArgs(ta)}, UnitValue, nil
			}
			return l, UnitValue, nil
		}
		toAppend := make([]Value, len(otherView))
		for i, e := range otherView {
			toAppend[i] = cloneVal(e)
		}
		if l != nil && l.buf != nil {
			end := int64(l.off + l.ln)
			newEnd := end + int64(len(toAppend))
			if newEnd <= int64(len(l.buf.data)) && l.buf.claimed.CompareAndSwap(end, newEnd) {
				copy(l.buf.data[end:newEnd], toAppend)
				return makeListFromBuf(l.buf, l.off, l.ln+len(toAppend), ta), UnitValue, nil
			}
		}
		newLen := len(elems) + len(toAppend)
		curCap := 0
		if l != nil && l.buf != nil {
			curCap = len(l.buf.data)
		}
		newBuf := newListBuf(nextGrowCap(curCap, newLen, 8))
		for i, e := range elems {
			newBuf.data[i] = cloneVal(e)
		}
		copy(newBuf.data[len(elems):newLen], toAppend)
		newBuf.claimed.Store(int64(newLen))
		return makeListFromBuf(newBuf, 0, newLen, ta), UnitValue, nil
	case "concat":
		if len(args) != 1 {
			return l, nil, NewTrap(TrapRuntime, span, fmt.Sprintf("List.concat expects 1 argument, got %d", len(args)))
		}
		other, ok := args[0].(*ListVal)
		if !ok {
			return l, nil, NewTrap(TrapRuntime, span, "List.concat expects a List argument")
		}
		otherView := other.view()
		if int64(len(elems))+int64(len(otherView)) > math.MaxInt32 {
			return l, nil, NewTrap(TrapOverflow, span, fmt.Sprintf("List.concat length %d overflows Int32", int64(len(elems))+int64(len(otherView))))
		}
		total := len(elems) + len(otherView)
		if total == 0 {
			return l, &ListVal{TypeArgs: cloneTypeArgs(ta)}, nil
		}
		newBuf := newListBuf(total)
		for i, e := range elems {
			newBuf.data[i] = cloneVal(e)
		}
		for i, e := range otherView {
			newBuf.data[len(elems)+i] = cloneVal(e)
		}
		newBuf.claimed.Store(int64(total))
		return l, makeListFromBuf(newBuf, 0, total, ta), nil
	case "clear":
		if len(args) != 0 {
			return l, nil, NewTrap(TrapRuntime, span, fmt.Sprintf("List.clear expects 0 arguments, got %d", len(args)))
		}
		// Opus L2: clear NEVER decrements buf.claimed.
		return &ListVal{TypeArgs: cloneTypeArgs(ta)}, UnitValue, nil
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
		start := int(rng.Start)
		subLen := int(rng.End - rng.Start)
		if subLen == 0 {
			return l, &ListVal{TypeArgs: cloneTypeArgs(ta)}, nil
		}
		// Opus L2: slice NEVER decrements buf.claimed; O(1) view share when buf != nil.
		if l != nil && l.buf != nil {
			return l, makeListFromBuf(l.buf, l.off+start, subLen, ta), nil
		}
		return l, NewListVal(elems[start:start+subLen], ta), nil
	case "compact":
		if len(args) != 0 {
			return l, nil, NewTrap(TrapRuntime, span, fmt.Sprintf("List.compact expects 0 arguments, got %d", len(args)))
		}
		return l, NewListVal(elems, ta), nil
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
	var mapTypeArgs []sir.Type
	if m != nil {
		entries = m.Entries
		mapTypeArgs = m.TypeArgs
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
		if len(entries) >= math.MaxInt32 && !m.ContainsKey(args[0]) {
			return m, nil, NewTrap(TrapOverflow, span, "Map.insert length overflows Int32")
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
		if !m.ContainsKey(args[0]) {
			return m, NewNone(), nil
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
	case "keys":
		if len(args) != 0 {
			return m, nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Map.keys expects 0 arguments, got %d", len(args)))
		}
		var keyTypeArgs []sir.Type
		if len(mapTypeArgs) == 2 {
			keyTypeArgs = []sir.Type{mapTypeArgs[0]}
		}
		if len(entries) == 0 {
			return m, &ListVal{TypeArgs: keyTypeArgs}, nil
		}
		buf := newListBuf(len(entries))
		for i, e := range entries {
			buf.data[i] = cloneVal(e.Key)
		}
		buf.claimed.Store(int64(len(entries)))
		return m, makeListFromBuf(buf, 0, len(entries), keyTypeArgs), nil
	case "values":
		if len(args) != 0 {
			return m, nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Map.values expects 0 arguments, got %d", len(args)))
		}
		var valTypeArgs []sir.Type
		if len(mapTypeArgs) == 2 {
			valTypeArgs = []sir.Type{mapTypeArgs[1]}
		}
		if len(entries) == 0 {
			return m, &ListVal{TypeArgs: valTypeArgs}, nil
		}
		buf := newListBuf(len(entries))
		for i, e := range entries {
			buf.data[i] = cloneVal(e.Val)
		}
		buf.claimed.Store(int64(len(entries)))
		return m, makeListFromBuf(buf, 0, len(entries), valTypeArgs), nil
	case "entries":
		if len(args) != 0 {
			return m, nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Map.entries expects 0 arguments, got %d", len(args)))
		}
		var entryListTypeArgs []sir.Type
		if len(mapTypeArgs) == 2 {
			entryListTypeArgs = []sir.Type{
				&sir.NamedType{
					Module: "",
					Name:   "MapEntry",
					Kind:   sir.SymStruct,
					Args:   cloneTypeArgs(mapTypeArgs),
				},
			}
		}
		if len(entries) == 0 {
			return m, &ListVal{TypeArgs: entryListTypeArgs}, nil
		}
		buf := newListBuf(len(entries))
		for i, e := range entries {
			buf.data[i] = newMapEntryStructVal(e.Key, e.Val, mapTypeArgs)
		}
		buf.claimed.Store(int64(len(entries)))
		return m, makeListFromBuf(buf, 0, len(entries), entryListTypeArgs), nil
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
		if s.Contains(args[0]) {
			return s, UnitValue, nil
		}
		if len(elems) >= math.MaxInt32 {
			return s, nil, NewTrap(TrapOverflow, span, "Set.insert length overflows Int32")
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
		if !s.Contains(args[0]) {
			return s, FalseValue, nil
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

func evalOptionMethod(opt *EnumVal, methodName string, args []Value, span cst.Span) (Value, *TrapError) {
	switch methodName {
	case "isSome":
		if len(args) != 0 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Option.isSome expects 0 arguments, got %d", len(args)))
		}
		return BoolVal(opt.Variant == "Some"), nil
	case "isNone":
		if len(args) != 0 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Option.isNone expects 0 arguments, got %d", len(args)))
		}
		return BoolVal(opt.Variant == "None"), nil
	case "unwrapOr":
		if len(args) != 1 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Option.unwrapOr expects 1 argument, got %d", len(args)))
		}
		if opt.Variant == "Some" && len(opt.Payload) == 1 {
			return cloneVal(opt.Payload[0]), nil
		}
		return cloneVal(args[0]), nil
	default:
		return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("unknown Option method `%s`", methodName))
	}
}

func evalResultMethod(res *EnumVal, methodName string, args []Value, span cst.Span) (Value, *TrapError) {
	switch methodName {
	case "isOk":
		if len(args) != 0 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Result.isOk expects 0 arguments, got %d", len(args)))
		}
		return BoolVal(res.Variant == "Ok"), nil
	case "isErr":
		if len(args) != 0 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Result.isErr expects 0 arguments, got %d", len(args)))
		}
		return BoolVal(res.Variant == "Err"), nil
	case "ok":
		if len(args) != 0 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Result.ok expects 0 arguments, got %d", len(args)))
		}
		if res.Variant == "Ok" && len(res.Payload) == 1 {
			return NewSome(res.Payload[0]), nil
		}
		return NewNone(), nil
	case "err":
		if len(args) != 0 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Result.err expects 0 arguments, got %d", len(args)))
		}
		if res.Variant == "Err" && len(res.Payload) == 1 {
			return NewSome(res.Payload[0]), nil
		}
		return NewNone(), nil
	case "unwrapOr":
		if len(args) != 1 {
			return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("Result.unwrapOr expects 1 argument, got %d", len(args)))
		}
		if res.Variant == "Ok" && len(res.Payload) == 1 {
			return cloneVal(res.Payload[0]), nil
		}
		return cloneVal(args[0]), nil
	default:
		return nil, NewTrap(TrapRuntime, span, fmt.Sprintf("unknown Result method `%s`", methodName))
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
		elems := t.view()
		if idx < 0 || idx >= int64(len(elems)) {
			return nil, NewTrap(TrapBounds, span, fmt.Sprintf("List index %d out of bounds for length %d", idx, len(elems)))
		}
		return cloneVal(elems[int(idx)]), nil
	case *BytesVal:
		data := t.view()
		if idx < 0 || idx >= int64(len(data)) {
			return nil, NewTrap(TrapBounds, span, fmt.Sprintf("Bytes index %d out of bounds for length %d", idx, len(data)))
		}
		return Int32Val(int32(data[int(idx)])), nil
	default:
		return nil, NewTrap(TrapRuntime, span, "cannot index into non-indexable value")
	}
}

// EvalIndexAssign performs bounds-checked honest O(N) CoW index assignment
// (`target[index] = val`) on List and Bytes, always allocating a fresh buffer
// so shared copies are never mutated in place.
func EvalIndexAssign(target Value, index Value, val Value, span cst.Span) (Value, *TrapError) {
	idx, trap := extractIndex(index, span)
	if trap != nil {
		return nil, trap
	}
	switch t := target.(type) {
	case *ListVal:
		elems := t.view()
		if idx < 0 || idx >= int64(len(elems)) {
			return nil, NewTrap(TrapBounds, span, fmt.Sprintf("List index %d out of bounds for length %d", idx, len(elems)))
		}
		var ta []sir.Type
		if t != nil {
			ta = t.TypeArgs
		}
		newBuf := newListBuf(len(elems))
		for i, e := range elems {
			if i == int(idx) {
				newBuf.data[i] = cloneVal(val)
			} else {
				newBuf.data[i] = cloneVal(e)
			}
		}
		newBuf.claimed.Store(int64(len(elems)))
		return makeListFromBuf(newBuf, 0, len(elems), ta), nil
	case *BytesVal:
		data := t.view()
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
		newBuf := newBytesBuf(len(data))
		copy(newBuf.data, data)
		newBuf.data[int(idx)] = byte(bv)
		newBuf.claimed.Store(int64(len(data)))
		return makeBytesFromBuf(newBuf, 0, len(data)), nil
	default:
		return nil, NewTrap(TrapRuntime, span, "cannot assign index on non-indexable value")
	}
}
