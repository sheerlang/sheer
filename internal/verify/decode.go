package verify

import (
	"math"
	"math/big"
	"strconv"
	"strings"
	"unicode/utf8"

	"github.com/sheerlang/sheer/internal/interp"
	"github.com/sheerlang/sheer/internal/sir"
)

// DecodeSMTValue decodes an SMT-LIB2 model S-expression into a concrete Sheer interp.Value
// guided by its expected SIR type and program type declarations.
func DecodeSMTValue(expr *SExpr, typ sir.Type, prog *sir.Program) (interp.Value, bool) {
	if expr == nil || typ == nil {
		return nil, false
	}
	expanded := expandSMTLetsScoped(expr, nil, 0)
	return decodeSMTValueRec(expanded, sir.Prune(typ), prog, 0)
}

// FormatSMTValueDisplay formats an SMT-LIB2 model S-expression into a human-readable
// Sheer display string. It tries exact DecodeSMTValue first; if an unconstrained nested
// Map has mismatched key/val sequence lengths in a solver counterexample, it still
// formats the structure cleanly for display without forging a concrete interp.Value.
func FormatSMTValueDisplay(expr *SExpr, typ sir.Type, prog *sir.Program) (string, bool) {
	if expr == nil || typ == nil {
		return "", false
	}
	expanded := expandSMTLetsScoped(expr, nil, 0)
	if val, ok := decodeSMTValueRec(expanded, sir.Prune(typ), prog, 0); ok && val != nil {
		return val.String(), true
	}
	return formatSMTDisplayRec(expanded, sir.Prune(typ), prog, 0)
}

func formatSMTDisplayRec(expr *SExpr, typ sir.Type, prog *sir.Program, depth int) (string, bool) {
	if expr == nil || typ == nil || depth > 128 {
		return "", false
	}
	if val, ok := decodeSMTValueRec(expr, typ, prog, depth); ok && val != nil {
		return val.String(), true
	}
	typ = sir.Prune(typ)
	nt, ok := typ.(*sir.NamedType)
	if !ok {
		return "", false
	}
	if nt.Module == "" {
		switch nt.Name {
		case "Map":
			if len(nt.Args) != 2 {
				return "", false
			}
			ctor, args, cok := splitCtorApp(expr)
			if !cok || isBottomCtor(ctor) || !matchesCtorWithID(ctor, "mk_map") || len(args) != 2 {
				return "", false
			}
			rawKeys, ok1 := decodeSMTRawSeqElems(args[0], depth+1)
			rawVals, ok2 := decodeSMTRawSeqElems(args[1], depth+1)
			if !ok1 || !ok2 {
				return "", false
			}
			var b strings.Builder
			b.WriteString("Map{")
			n := len(rawKeys)
			for i := 0; i < n; i++ {
				if i > 0 {
					b.WriteString(", ")
				}
				kd, kOk := formatSMTDisplayRec(rawKeys[i], nt.Args[0], prog, depth+1)
				if !kOk {
					kd = rawKeys[i].String()
				}
				vd := "<unconstrained>"
				if i < len(rawVals) {
					if s, vOk := formatSMTDisplayRec(rawVals[i], nt.Args[1], prog, depth+1); vOk {
						vd = s
					} else {
						vd = rawVals[i].String()
					}
				}
				b.WriteString(kd)
				b.WriteString(": ")
				b.WriteString(vd)
			}
			b.WriteByte('}')
			return b.String(), true
		case "List":
			if len(nt.Args) != 1 {
				return "", false
			}
			rawElems, ok := decodeSMTRawSeqElems(expr, depth+1)
			if !ok {
				return "", false
			}
			var b strings.Builder
			b.WriteByte('[')
			for i, re := range rawElems {
				if i > 0 {
					b.WriteString(", ")
				}
				if s, eOk := formatSMTDisplayRec(re, nt.Args[0], prog, depth+1); eOk {
					b.WriteString(s)
				} else {
					b.WriteString(re.String())
				}
			}
			b.WriteByte(']')
			return b.String(), true
		case "Set":
			if len(nt.Args) != 1 {
				return "", false
			}
			ctor, args, cok := splitCtorApp(expr)
			if !cok || isBottomCtor(ctor) || !matchesCtorWithID(ctor, "mk_set") || len(args) != 1 {
				return "", false
			}
			rawElems, ok := decodeSMTRawSeqElems(args[0], depth+1)
			if !ok {
				return "", false
			}
			var b strings.Builder
			b.WriteString("Set{")
			for i, re := range rawElems {
				if i > 0 {
					b.WriteString(", ")
				}
				if s, eOk := formatSMTDisplayRec(re, nt.Args[0], prog, depth+1); eOk {
					b.WriteString(s)
				} else {
					b.WriteString(re.String())
				}
			}
			b.WriteByte('}')
			return b.String(), true
		case "MapEntry":
			if len(nt.Args) != 2 {
				return "", false
			}
			ctor, args, cok := splitCtorApp(expr)
			if !cok || isBottomCtor(ctor) || len(args) != 2 {
				return "", false
			}
			if ctor != "MapEntry" && !matchesCtorWithID(ctor, "mk_MapEntry") && !matchesCtorWithID(ctor, "mk_struct") {
				return "", false
			}
			kd, kOk := formatSMTDisplayRec(args[0], nt.Args[0], prog, depth+1)
			if !kOk {
				kd = args[0].String()
			}
			vd, vOk := formatSMTDisplayRec(args[1], nt.Args[1], prog, depth+1)
			if !vOk {
				vd = args[1].String()
			}
			return "MapEntry { key: " + kd + ", value: " + vd + " }", true
		}
	}
	return "", false
}

type letScope struct {
	name   string
	val    *SExpr
	parent *letScope
}

func (s *letScope) lookup(name string) (*SExpr, bool) {
	for cur := s; cur != nil; cur = cur.parent {
		if cur.name == name {
			return cur.val, true
		}
	}
	return nil, false
}

func expandSMTLetsScoped(expr *SExpr, scope *letScope, depth int) *SExpr {
	if expr == nil || depth > 256 {
		return expr
	}
	switch expr.Kind {
	case SExprAtom:
		if v, ok := scope.lookup(expr.Value); ok {
			return v
		}
		return expr
	case SExprString:
		return expr
	case SExprList:
		if len(expr.List) == 3 && expr.List[0].IsAtom("let") && expr.List[1] != nil && expr.List[1].Kind == SExprList {
			nextScope := scope
			for _, binding := range expr.List[1].List {
				if binding == nil || binding.Kind != SExprList || len(binding.List) != 2 {
					continue
				}
				if binding.List[0] == nil || binding.List[0].Kind != SExprAtom {
					continue
				}
				val := expandSMTLetsScoped(binding.List[1], scope, depth+1)
				nextScope = &letScope{
					name:   binding.List[0].Value,
					val:    val,
					parent: nextScope,
				}
			}
			return expandSMTLetsScoped(expr.List[2], nextScope, depth+1)
		}
		out := make([]*SExpr, len(expr.List))
		for i, elem := range expr.List {
			out[i] = expandSMTLetsScoped(elem, scope, depth+1)
		}
		return &SExpr{Kind: SExprList, List: out}
	default:
		return expr
	}
}

func decodeSMTValueRec(expr *SExpr, typ sir.Type, prog *sir.Program, depth int) (interp.Value, bool) {
	if expr == nil || typ == nil || depth > 128 {
		return nil, false
	}
	// Evaluate simple SMT model ite / seq.nth wrappers before sort-guided decoding.
	if expr.Kind == SExprList && len(expr.List) == 4 && expr.List[0].IsAtom("ite") {
		if cond, ok := decodeBool(expr.List[1]); ok {
			if cond == interp.TrueValue {
				return decodeSMTValueRec(expr.List[2], typ, prog, depth+1)
			}
			return decodeSMTValueRec(expr.List[3], typ, prog, depth+1)
		}
	}
	if expr.Kind == SExprList && len(expr.List) == 3 && expr.List[0].IsAtom("seq.nth") {
		idx, okIdx := decodeSMTInt(expr.List[2])
		if okIdx && idx >= 0 {
			elems, okSeq := decodeSMTSeq(expr.List[1], typ, prog, depth+1)
			if okSeq && int(idx) < len(elems) {
				return elems[idx], true
			}
		}
	}
	typ = sir.Prune(typ)

	switch t := typ.(type) {
	case *sir.PrimType:
		switch t.Kind {
		case sir.PrimUnit:
			return decodeUnit(expr)
		case sir.PrimBool:
			return decodeBool(expr)
		case sir.PrimInt32:
			v, ok := decodeSMTInt(expr)
			if !ok || v < math.MinInt32 || v > math.MaxInt32 {
				return nil, false
			}
			return interp.Int32Val(int32(v)), true
		case sir.PrimInt64:
			v, ok := decodeSMTInt(expr)
			if !ok {
				return nil, false
			}
			return interp.Int64Val(v), true
		case sir.PrimFloat64:
			f, ok := decodeFloat64(expr)
			if !ok {
				return nil, false
			}
			return interp.Float64Val(f), true
		case sir.PrimString:
			s, ok := decodeSMTString(expr)
			if !ok {
				return nil, false
			}
			return interp.StringVal(s), true
		case sir.PrimBytes:
			b, ok := decodeSMTBytes(expr)
			if !ok {
				return nil, false
			}
			return &interp.BytesVal{Data: b}, true
		default:
			return nil, false
		}

	case *sir.NamedType:
		// Built-in Prelude primitive and generic types (Module == "").
		if t.Module == "" {
			switch t.Name {
			case "Unit":
				return decodeUnit(expr)
			case "Bool":
				return decodeBool(expr)
			case "Int32":
				v, ok := decodeSMTInt(expr)
				if !ok || v < math.MinInt32 || v > math.MaxInt32 {
					return nil, false
				}
				return interp.Int32Val(int32(v)), true
			case "Int64":
				v, ok := decodeSMTInt(expr)
				if !ok {
					return nil, false
				}
				return interp.Int64Val(v), true
			case "Float64":
				f, ok := decodeFloat64(expr)
				if !ok {
					return nil, false
				}
				return interp.Float64Val(f), true
			case "String":
				s, ok := decodeSMTString(expr)
				if !ok {
					return nil, false
				}
				return interp.StringVal(s), true
			case "Bytes":
				b, ok := decodeSMTBytes(expr)
				if !ok {
					return nil, false
				}
				return &interp.BytesVal{Data: b}, true
			case "List":
				if len(t.Args) != 1 {
					return nil, false
				}
				elems, ok := decodeSMTSeq(expr, t.Args[0], prog, depth+1)
				if !ok {
					return nil, false
				}
				return &interp.ListVal{Elems: elems, TypeArgs: []sir.Type{t.Args[0]}}, true

			case "Set":
				if len(t.Args) != 1 {
					return nil, false
				}
				return decodeSMTSet(expr, t.Args[0], prog, depth+1)

			case "Map":
				if len(t.Args) != 2 {
					return nil, false
				}
				return decodeSMTMap(expr, t.Args[0], t.Args[1], prog, depth+1)

			case "Option":
				if len(t.Args) != 1 {
					return nil, false
				}
				return decodeSMTOption(expr, t.Args[0], prog, depth+1)

			case "Result":
				if len(t.Args) != 2 {
					return nil, false
				}
				return decodeSMTResult(expr, t.Args[0], t.Args[1], prog, depth+1)

			case "Range":
				if len(t.Args) != 1 {
					return nil, false
				}
				return decodeSMTRange(expr, t.Args[0])

			case "MapEntry":
				if len(t.Args) != 2 {
					return nil, false
				}
				decl, ok := sir.LookupBuiltinType("MapEntry")
				if !ok || decl == nil {
					return nil, false
				}
				return decodeSMTStruct(expr, t, decl, prog, depth+1)
			}
		}

		if prog == nil {
			return nil, false
		}
		decl := prog.LookupType(t.Module, t.Name)
		if decl == nil {
			return nil, false
		}
		switch decl.Kind {
		case sir.SymStruct:
			return decodeSMTStruct(expr, t, decl, prog, depth+1)
		case sir.SymEnum:
			return decodeSMTEnum(expr, t, decl, prog, depth+1)
		case sir.SymTypeWrapper:
			return decodeSMTWrapper(expr, t, decl, prog, depth+1)
		default:
			return nil, false
		}

	default:
		return nil, false
	}
}

func decodeUnit(expr *SExpr) (interp.Value, bool) {
	ctor, args, ok := splitCtorApp(expr)
	if !ok || len(args) != 0 {
		if expr.Kind == SExprList && len(expr.List) == 0 {
			return interp.UnitValue, true
		}
		return nil, false
	}
	if ctor == "mk_unit" || strings.HasPrefix(ctor, "mk_unit_") || ctor == "unit" || ctor == "Unit" {
		return interp.UnitValue, true
	}
	return nil, false
}

func decodeBool(expr *SExpr) (interp.Value, bool) {
	if expr.IsAtom("true") {
		return interp.TrueValue, true
	}
	if expr.IsAtom("false") {
		return interp.FalseValue, true
	}
	return nil, false
}

func decodeSMTInt(expr *SExpr) (int64, bool) {
	if expr == nil {
		return 0, false
	}
	if expr.Kind == SExprAtom {
		v, err := strconv.ParseInt(expr.Value, 10, 64)
		if err != nil {
			return 0, false
		}
		return v, true
	}
	if expr.Kind == SExprList && len(expr.List) == 2 {
		if expr.List[0].IsAtom("-") {
			arg := expr.List[1]
			if arg != nil && arg.Kind == SExprAtom {
				u, err := strconv.ParseUint(arg.Value, 10, 64)
				if err == nil {
					if u == uint64(1)<<63 {
						return math.MinInt64, true
					}
					if u <= math.MaxInt64 {
						return -int64(u), true
					}
					return 0, false
				}
			}
			inner, ok := decodeSMTInt(arg)
			if !ok || inner == math.MinInt64 {
				return 0, false
			}
			return -inner, true
		}
		if expr.List[0].IsAtom("+") {
			return decodeSMTInt(expr.List[1])
		}
	}
	return 0, false
}

func decodeFloat64(expr *SExpr) (float64, bool) {
	if expr == nil {
		return 0, false
	}
	// Bare numeric atom (e.g. 3.5 or 0).
	if expr.Kind == SExprAtom {
		f, err := strconv.ParseFloat(expr.Value, 64)
		if err == nil {
			return f, true
		}
		return 0, false
	}
	if expr.Kind != SExprList || len(expr.List) == 0 {
		return 0, false
	}

	head := expr.List[0]

	// Indexed floating-point constants: (_ NaN 11 53), (_ +oo 11 53), (_ -oo 11 53), (_ +zero 11 53), (_ -zero 11 53)
	if head.IsAtom("_") && len(expr.List) >= 2 && expr.List[1] != nil && expr.List[1].Kind == SExprAtom {
		switch expr.List[1].Value {
		case "NaN":
			return math.NaN(), true
		case "+oo":
			return math.Inf(1), true
		case "-oo":
			return math.Inf(-1), true
		case "+zero":
			return math.Float64frombits(0), true
		case "-zero":
			return math.Float64frombits(uint64(1) << 63), true
		}
	}

	// IEEE-754 bit triple: (fp <sign_bv1> <exp_bv11> <sig_bv52>)
	if head.IsAtom("fp") && len(expr.List) == 4 {
		sign, sw, ok1 := decodeSMTBits(expr.List[1])
		exp, ew, ok2 := decodeSMTBits(expr.List[2])
		sig, mw, ok3 := decodeSMTBits(expr.List[3])
		if !ok1 || !ok2 || !ok3 {
			return 0, false
		}
		if sw != 1 || ew != 11 || mw != 52 {
			return 0, false
		}
		bits := ((sign & 1) << 63) | ((exp & 0x7ff) << 52) | (sig & ((uint64(1) << 52) - 1))
		return math.Float64frombits(bits), true
	}

	// (fp.neg <expr>)
	if head.IsAtom("fp.neg") && len(expr.List) == 2 {
		f, ok := decodeFloat64(expr.List[1])
		if !ok {
			return 0, false
		}
		return math.Float64frombits(math.Float64bits(f) ^ (uint64(1) << 63)), true
	}

	// ((_ to_fp 11 53) <bv64>) or ((_ to_fp 11 53) <rm> <real>)
	if head != nil && head.Kind == SExprList && len(head.List) >= 2 &&
		head.List[0].IsAtom("_") && head.List[1].IsAtom("to_fp") {
		if len(expr.List) == 2 {
			bits, w, ok := decodeSMTBits(expr.List[1])
			if ok && w == 64 {
				return math.Float64frombits(bits), true
			}
			if r, ok := decodeSMTRational(expr.List[1]); ok {
				f, _ := r.Float64()
				return f, true
			}
			return 0, false
		}
		if len(expr.List) == 3 {
			if r, ok := decodeSMTRational(expr.List[2]); ok {
				f, _ := r.Float64()
				return f, true
			}
			return 0, false
		}
	}

	// Rational / negated real forms: (- 3.5), (/ 7 2), (/ 7.0 2.0), (- (/ 7 2))
	if r, ok := decodeSMTRational(expr); ok {
		f, _ := r.Float64()
		return f, true
	}

	return 0, false
}

func decodeSMTBits(expr *SExpr) (uint64, int, bool) {
	if expr == nil {
		return 0, 0, false
	}
	if expr.Kind == SExprAtom {
		s := expr.Value
		if strings.HasPrefix(s, "#b") && len(s) > 2 {
			bits := s[2:]
			if len(bits) > 64 {
				return 0, 0, false
			}
			v, err := strconv.ParseUint(bits, 2, 64)
			if err != nil {
				return 0, 0, false
			}
			return v, len(bits), true
		}
		if strings.HasPrefix(s, "#x") && len(s) > 2 {
			hexStr := s[2:]
			if len(hexStr)*4 > 64 {
				return 0, 0, false
			}
			v, err := strconv.ParseUint(hexStr, 16, 64)
			if err != nil {
				return 0, 0, false
			}
			return v, len(hexStr) * 4, true
		}
		return 0, 0, false
	}
	// (_ bv<dec> <width>)
	if expr.Kind == SExprList && len(expr.List) == 3 && expr.List[0].IsAtom("_") &&
		expr.List[1] != nil && expr.List[1].Kind == SExprAtom &&
		expr.List[2] != nil && expr.List[2].Kind == SExprAtom &&
		strings.HasPrefix(expr.List[1].Value, "bv") {
		decStr := expr.List[1].Value[2:]
		w, werr := strconv.Atoi(expr.List[2].Value)
		if werr != nil || w <= 0 || w > 64 {
			return 0, 0, false
		}
		v, err := strconv.ParseUint(decStr, 10, 64)
		if err != nil {
			return 0, 0, false
		}
		return v, w, true
	}
	return 0, 0, false
}

func decodeSMTRational(expr *SExpr) (*big.Rat, bool) {
	if expr == nil {
		return nil, false
	}
	if expr.Kind == SExprAtom {
		r, ok := new(big.Rat).SetString(expr.Value)
		return r, ok
	}
	if expr.Kind == SExprList {
		if len(expr.List) == 2 && expr.List[0].IsAtom("-") {
			inner, ok := decodeSMTRational(expr.List[1])
			if !ok {
				return nil, false
			}
			return new(big.Rat).Neg(inner), true
		}
		if len(expr.List) == 3 && expr.List[0].IsAtom("/") {
			num, ok1 := decodeSMTRational(expr.List[1])
			den, ok2 := decodeSMTRational(expr.List[2])
			if !ok1 || !ok2 || den.Sign() == 0 {
				return nil, false
			}
			return new(big.Rat).Quo(num, den), true
		}
	}
	return nil, false
}

func decodeSMTString(expr *SExpr) (string, bool) {
	if expr == nil {
		return "", false
	}
	if expr.Kind == SExprString {
		return unescapeSMTString(expr.Value), true
	}
	if expr.Kind == SExprList && len(expr.List) >= 1 && expr.List[0].IsAtom("str.++") {
		var sb strings.Builder
		for _, part := range expr.List[1:] {
			s, ok := decodeSMTString(part)
			if !ok {
				return "", false
			}
			sb.WriteString(s)
		}
		return sb.String(), true
	}
	if expr.Kind == SExprList && len(expr.List) == 3 && expr.List[0].IsAtom("str.at") {
		s, ok1 := decodeSMTString(expr.List[1])
		idx, ok2 := decodeSMTInt(expr.List[2])
		if !ok1 || !ok2 {
			return "", false
		}
		if idx < 0 || int(idx) >= len(s) {
			return "", true
		}
		return s[idx : idx+1], true
	}
	if expr.Kind == SExprList && len(expr.List) == 4 && expr.List[0].IsAtom("str.substr") {
		s, ok1 := decodeSMTString(expr.List[1])
		off, ok2 := decodeSMTInt(expr.List[2])
		n, ok3 := decodeSMTInt(expr.List[3])
		if !ok1 || !ok2 || !ok3 {
			return "", false
		}
		if off < 0 || n <= 0 || int(off) >= len(s) {
			return "", true
		}
		end := int(off + n)
		if end > len(s) {
			end = len(s)
		}
		return s[off:end], true
	}
	return "", false
}

func decodeSMTBytes(expr *SExpr) ([]byte, bool) {
	if expr == nil {
		return nil, false
	}
	if expr.Kind == SExprString {
		return unescapeSMTStringToBytes(expr.Value), true
	}
	ctor, args, ok := splitCtorApp(expr)
	if ok && len(args) == 1 && (ctor == "mk_bytes" || matchesCtorWithID(ctor, "mk_bytes")) {
		if args[0] != nil && args[0].Kind == SExprString {
			return unescapeSMTStringToBytes(args[0].Value), true
		}
		s, sok := decodeSMTString(args[0])
		if !sok {
			return nil, false
		}
		return []byte(s), true
	}
	return nil, false
}

// unescapeSMTString decodes SMT-LIB2 string theory escape sequences (\u{...}, \uXXXX, \xHH).
// Note that S-expression "" quote doubling is already decoded by the S-expr lexer.
// Byte-per-char models (codepoints in 0x00..0xFF) reconstruct exact byte sequences,
// while codepoints > 0xFF are UTF-8 encoded.
func unescapeSMTString(raw string) string {
	cps := parseSMTStringCodepoints(raw)
	hasHigh := false
	for _, cp := range cps {
		if cp > 0xFF {
			hasHigh = true
			break
		}
	}
	if !hasHigh {
		out := make([]byte, len(cps))
		for i, cp := range cps {
			out[i] = byte(cp)
		}
		return string(out)
	}
	var sb strings.Builder
	for _, cp := range cps {
		sb.WriteRune(cp)
	}
	return sb.String()
}

func unescapeSMTStringToBytes(raw string) []byte {
	cps := parseSMTStringCodepoints(raw)
	out := make([]byte, 0, len(cps))
	for _, cp := range cps {
		if cp <= 0xFF {
			out = append(out, byte(cp))
		} else {
			out = utf8.AppendRune(out, cp)
		}
	}
	return out
}

func parseSMTStringCodepoints(raw string) []rune {
	cps := make([]rune, 0, len(raw))
	for i := 0; i < len(raw); {
		if raw[i] == '\\' && i+1 < len(raw) {
			next := raw[i+1]
			if next == 'u' {
				// \u{h..hhhhh}
				if i+2 < len(raw) && raw[i+2] == '{' {
					end := strings.IndexByte(raw[i+3:], '}')
					if end >= 1 && end <= 6 {
						hexStr := raw[i+3 : i+3+end]
						if v, err := strconv.ParseUint(hexStr, 16, 32); err == nil && v <= 0x10FFFF {
							cps = append(cps, rune(v))
							i = i + 3 + end + 1
							continue
						}
					}
				}
				// \uHHHH (4 hex digits)
				if i+6 <= len(raw) {
					hexStr := raw[i+2 : i+6]
					if isAllHex(hexStr) {
						if v, err := strconv.ParseUint(hexStr, 16, 32); err == nil {
							cps = append(cps, rune(v))
							i += 6
							continue
						}
					}
				}
			} else if next == 'x' && i+4 <= len(raw) {
				// Legacy \xHH escape
				hexStr := raw[i+2 : i+4]
				if isAllHex(hexStr) {
					if v, err := strconv.ParseUint(hexStr, 16, 32); err == nil {
						cps = append(cps, rune(v))
						i += 4
						continue
					}
				}
			}
		}
		r, size := utf8.DecodeRuneInString(raw[i:])
		if r == utf8.RuneError && size == 1 {
			cps = append(cps, rune(raw[i]))
			i++
		} else {
			cps = append(cps, r)
			i += size
		}
	}
	return cps
}

func isAllHex(s string) bool {
	if len(s) == 0 {
		return false
	}
	for i := 0; i < len(s); i++ {
		c := s[i]
		if !((c >= '0' && c <= '9') || (c >= 'a' && c <= 'f') || (c >= 'A' && c <= 'F')) {
			return false
		}
	}
	return true
}

func decodeSMTSeq(expr *SExpr, elemType sir.Type, prog *sir.Program, depth int) ([]interp.Value, bool) {
	if expr == nil || depth > 128 {
		return nil, false
	}
	// Bare seq.empty
	if expr.IsAtom("seq.empty") {
		return []interp.Value{}, true
	}
	if expr.Kind != SExprList || len(expr.List) == 0 {
		return nil, false
	}
	head := expr.List[0]

	// (as seq.empty (Seq ...))
	if head.IsAtom("as") && len(expr.List) == 3 && expr.List[1].IsAtom("seq.empty") {
		return []interp.Value{}, true
	}
	// ((as seq.empty (Seq ...)))
	if ctor, args, ok := splitCtorApp(expr); ok && ctor == "seq.empty" && len(args) == 0 {
		return []interp.Value{}, true
	}

	// (seq.unit <elem>)
	if head.IsAtom("seq.unit") && len(expr.List) == 2 {
		v, ok := decodeSMTValueRec(expr.List[1], elemType, prog, depth+1)
		if !ok {
			return nil, false
		}
		return []interp.Value{v}, true
	}

	// (seq.++ <s1> <s2> ...)
	if head.IsAtom("seq.++") {
		if len(expr.List) == 1 {
			return []interp.Value{}, true
		}
		var out []interp.Value
		for _, part := range expr.List[1:] {
			sub, ok := decodeSMTSeq(part, elemType, prog, depth+1)
			if !ok {
				return nil, false
			}
			out = append(out, sub...)
		}
		return out, true
	}

	// (seq.at <s> <idx>)
	if head.IsAtom("seq.at") && len(expr.List) == 3 {
		sub, ok1 := decodeSMTSeq(expr.List[1], elemType, prog, depth+1)
		idx, ok2 := decodeSMTInt(expr.List[2])
		if !ok1 || !ok2 {
			return nil, false
		}
		if idx < 0 || int(idx) >= len(sub) {
			return []interp.Value{}, true
		}
		return []interp.Value{sub[idx]}, true
	}

	// (seq.update <s> <idx> <subseq>)
	if head.IsAtom("seq.update") && len(expr.List) == 4 {
		base, ok1 := decodeSMTSeq(expr.List[1], elemType, prog, depth+1)
		idx, ok2 := decodeSMTInt(expr.List[2])
		repl, ok3 := decodeSMTSeq(expr.List[3], elemType, prog, depth+1)
		if !ok1 || !ok2 || !ok3 {
			return nil, false
		}
		out := make([]interp.Value, len(base))
		copy(out, base)
		if idx >= 0 && int(idx) < len(out) {
			for j := 0; j < len(repl) && int(idx)+j < len(out); j++ {
				out[int(idx)+j] = repl[j]
			}
		}
		return out, true
	}

	// Unreduced datatype sequence selectors: (map_keys_<id> m), (map_vals_<id> m), (set_seq_<id> s)
	if len(expr.List) == 2 && head != nil && head.Kind == SExprAtom {
		if matchesCtorWithID(head.Value, "map_keys") {
			if mctor, margs, mok := splitCtorApp(expr.List[1]); mok && matchesCtorWithID(mctor, "mk_map") && len(margs) == 2 {
				return decodeSMTSeq(margs[0], elemType, prog, depth+1)
			}
		}
		if matchesCtorWithID(head.Value, "map_vals") {
			if mctor, margs, mok := splitCtorApp(expr.List[1]); mok && matchesCtorWithID(mctor, "mk_map") && len(margs) == 2 {
				return decodeSMTSeq(margs[1], elemType, prog, depth+1)
			}
		}
		if matchesCtorWithID(head.Value, "set_seq") {
			if sctor, sargs, sok := splitCtorApp(expr.List[1]); sok && matchesCtorWithID(sctor, "mk_set") && len(sargs) == 1 {
				return decodeSMTSeq(sargs[0], elemType, prog, depth+1)
			}
		}
	}

	// (seq.rev <s>)
	if head.IsAtom("seq.rev") && len(expr.List) == 2 {
		sub, ok := decodeSMTSeq(expr.List[1], elemType, prog, depth+1)
		if !ok {
			return nil, false
		}
		for i, j := 0, len(sub)-1; i < j; i, j = i+1, j-1 {
			sub[i], sub[j] = sub[j], sub[i]
		}
		return sub, true
	}

	// (seq.extract <s> <off> <len>)
	if head.IsAtom("seq.extract") && len(expr.List) == 4 {
		sub, ok := decodeSMTSeq(expr.List[1], elemType, prog, depth+1)
		off, ok1 := decodeSMTInt(expr.List[2])
		n, ok2 := decodeSMTInt(expr.List[3])
		if !ok || !ok1 || !ok2 {
			return nil, false
		}
		if off < 0 || n <= 0 || int(off) >= len(sub) {
			return []interp.Value{}, true
		}
		end := int(off + n)
		if end > len(sub) {
			end = len(sub)
		}
		cp := make([]interp.Value, end-int(off))
		copy(cp, sub[off:end])
		return cp, true
	}

	return nil, false
}

func decodeSMTSet(expr *SExpr, elemType sir.Type, prog *sir.Program, depth int) (interp.Value, bool) {
	ctor, args, ok := splitCtorApp(expr)
	if !ok || isBottomCtor(ctor) || len(args) != 1 {
		return nil, false
	}
	if !matchesCtorWithID(ctor, "mk_set") {
		return nil, false
	}
	elems, ok := decodeSMTSeq(args[0], elemType, prog, depth+1)
	if !ok {
		return nil, false
	}
	return &interp.SetVal{Elems: elems, TypeArgs: []sir.Type{elemType}}, true
}

func decodeSMTMap(expr *SExpr, keyType, valType sir.Type, prog *sir.Program, depth int) (interp.Value, bool) {
	ctor, args, ok := splitCtorApp(expr)
	if !ok || isBottomCtor(ctor) || !matchesCtorWithID(ctor, "mk_map") {
		return nil, false
	}
	// Parallel-sequence representation (Blueprint Rev 2): (mk_map_<id> <keys_seq> <vals_seq>)
	if len(args) == 2 {
		keys, ok1 := decodeSMTSeq(args[0], keyType, prog, depth+1)
		vals, ok2 := decodeSMTSeq(args[1], valType, prog, depth+1)
		if !ok1 || !ok2 || len(keys) != len(vals) {
			return nil, false
		}
		entries := make([]interp.MapEntry, len(keys))
		for i := range keys {
			entries[i] = interp.MapEntry{Key: keys[i], Val: vals[i]}
		}
		return &interp.MapVal{Entries: entries, TypeArgs: []sir.Type{keyType, valType}}, true
	}
	// Entry-sequence fallback representation: (mk_map_<id> <entries_seq>)
	if len(args) == 1 {
		rawEntries, ok := decodeSMTRawSeqElems(args[0], depth+1)
		if !ok {
			return nil, false
		}
		entries := make([]interp.MapEntry, len(rawEntries))
		for i, re := range rawEntries {
			_, eargs, eok := splitCtorApp(re)
			if !eok || len(eargs) != 2 {
				return nil, false
			}
			k, kok := decodeSMTValueRec(eargs[0], keyType, prog, depth+1)
			v, vok := decodeSMTValueRec(eargs[1], valType, prog, depth+1)
			if !kok || !vok {
				return nil, false
			}
			entries[i] = interp.MapEntry{Key: k, Val: v}
		}
		return &interp.MapVal{Entries: entries, TypeArgs: []sir.Type{keyType, valType}}, true
	}
	return nil, false
}

func decodeSMTRawSeqElems(expr *SExpr, depth int) ([]*SExpr, bool) {
	if expr == nil || depth > 128 {
		return nil, false
	}
	if expr.IsAtom("seq.empty") {
		return nil, true
	}
	if expr.Kind != SExprList || len(expr.List) == 0 {
		return nil, false
	}
	head := expr.List[0]
	if head.IsAtom("as") && len(expr.List) == 3 && expr.List[1].IsAtom("seq.empty") {
		return nil, true
	}
	if head.IsAtom("seq.unit") && len(expr.List) == 2 {
		return []*SExpr{expr.List[1]}, true
	}
	if head.IsAtom("seq.++") {
		if len(expr.List) == 1 {
			return nil, true
		}
		var out []*SExpr
		for _, part := range expr.List[1:] {
			sub, ok := decodeSMTRawSeqElems(part, depth+1)
			if !ok {
				return nil, false
			}
			out = append(out, sub...)
		}
		return out, true
	}
	if head.IsAtom("seq.update") && len(expr.List) == 4 {
		base, ok1 := decodeSMTRawSeqElems(expr.List[1], depth+1)
		idx, ok2 := decodeSMTInt(expr.List[2])
		repl, ok3 := decodeSMTRawSeqElems(expr.List[3], depth+1)
		if !ok1 || !ok2 || !ok3 {
			return nil, false
		}
		out := make([]*SExpr, len(base))
		copy(out, base)
		if idx >= 0 && int(idx) < len(out) {
			for j := 0; j < len(repl) && int(idx)+j < len(out); j++ {
				out[int(idx)+j] = repl[j]
			}
		}
		return out, true
	}
	return nil, false
}

func decodeSMTOption(expr *SExpr, elemType sir.Type, prog *sir.Program, depth int) (interp.Value, bool) {
	ctor, args, ok := splitCtorApp(expr)
	if !ok || isBottomCtor(ctor) {
		return nil, false
	}
	if len(args) == 0 && (ctor == "None" || matchesCtorWithID(ctor, "mk_None")) {
		return &interp.EnumVal{
			EnumName: "Option",
			Variant:  "None",
			TypeArgs: []sir.Type{elemType},
		}, true
	}
	if len(args) == 1 && (ctor == "Some" || matchesCtorWithID(ctor, "mk_Some")) {
		v, ok := decodeSMTValueRec(args[0], elemType, prog, depth+1)
		if !ok {
			return nil, false
		}
		return &interp.EnumVal{
			EnumName: "Option",
			Variant:  "Some",
			TypeArgs: []sir.Type{elemType},
			Payload:  []interp.Value{v},
		}, true
	}
	return nil, false
}

func decodeSMTResult(expr *SExpr, okType, errType sir.Type, prog *sir.Program, depth int) (interp.Value, bool) {
	ctor, args, ok := splitCtorApp(expr)
	if !ok || isBottomCtor(ctor) || len(args) != 1 {
		return nil, false
	}
	if ctor == "Ok" || matchesCtorWithID(ctor, "mk_Ok") {
		v, ok := decodeSMTValueRec(args[0], okType, prog, depth+1)
		if !ok {
			return nil, false
		}
		return &interp.EnumVal{
			EnumName: "Result",
			Variant:  "Ok",
			TypeArgs: []sir.Type{okType, errType},
			Payload:  []interp.Value{v},
		}, true
	}
	if ctor == "Err" || matchesCtorWithID(ctor, "mk_Err") {
		v, ok := decodeSMTValueRec(args[0], errType, prog, depth+1)
		if !ok {
			return nil, false
		}
		return &interp.EnumVal{
			EnumName: "Result",
			Variant:  "Err",
			TypeArgs: []sir.Type{okType, errType},
			Payload:  []interp.Value{v},
		}, true
	}
	return nil, false
}

func decodeSMTRange(expr *SExpr, elemType sir.Type) (interp.Value, bool) {
	ctor, args, ok := splitCtorApp(expr)
	if !ok || len(args) != 2 {
		return nil, false
	}
	if !matchesCtorWithID(ctor, "mk_range") && !matchesCtorWithID(ctor, "mk_Range") && ctor != "Range" {
		return nil, false
	}
	start, ok1 := decodeSMTInt(args[0])
	end, ok2 := decodeSMTInt(args[1])
	if !ok1 || !ok2 {
		return nil, false
	}
	is64 := false
	if pt, ok := sir.Prune(elemType).(*sir.PrimType); ok && pt.Kind == sir.PrimInt64 {
		is64 = true
	} else {
		if start < math.MinInt32 || start > math.MaxInt32 || end < math.MinInt32 || end > math.MaxInt32 {
			return nil, false
		}
	}
	return &interp.RangeVal{Start: start, End: end, IsInt64: is64}, true
}

func decodeSMTStruct(expr *SExpr, nt *sir.NamedType, decl *sir.TypeDeclInfo, prog *sir.Program, depth int) (interp.Value, bool) {
	ctor, args, ok := splitCtorApp(expr)
	if !ok || isBottomCtor(ctor) {
		return nil, false
	}
	if ctor != nt.Name && !matchesCtorWithID(ctor, "mk_"+nt.Name) && !matchesCtorWithID(ctor, "mk_struct") {
		return nil, false
	}
	if len(args) != len(decl.Fields) {
		return nil, false
	}
	fields := make([]interp.NamedField, len(decl.Fields))
	for i, f := range decl.Fields {
		ft := substTypeParams(f.Type, decl.TypeParams, nt.Args)
		v, ok := decodeSMTValueRec(args[i], ft, prog, depth+1)
		if !ok {
			return nil, false
		}
		fields[i] = interp.NamedField{Name: f.Name, Val: v}
	}
	return &interp.StructVal{
		Module:   nt.Module,
		Name:     nt.Name,
		TypeArgs: cloneTypes(nt.Args),
		Fields:   fields,
	}, true
}

func decodeSMTEnum(expr *SExpr, nt *sir.NamedType, decl *sir.TypeDeclInfo, prog *sir.Program, depth int) (interp.Value, bool) {
	ctor, args, ok := splitCtorApp(expr)
	if !ok || isBottomCtor(ctor) {
		return nil, false
	}
	var matched *sir.VariantInfo
	for vi, v := range decl.Variants {
		if v == nil {
			continue
		}
		if ctor == v.Name ||
			matchesCtorWithID(ctor, "mk_"+v.Name) ||
			matchesCtorWithID(ctor, "mk_"+nt.Name+"_"+v.Name) ||
			matchesEnumVarCtor(ctor, vi, v.Name) {
			matched = v
			break
		}
	}
	if matched == nil || len(args) != len(matched.Payload) {
		return nil, false
	}
	var payload []interp.Value
	if len(matched.Payload) > 0 {
		payload = make([]interp.Value, len(matched.Payload))
		for i, pt := range matched.Payload {
			sub := substTypeParams(pt, decl.TypeParams, nt.Args)
			val, ok := decodeSMTValueRec(args[i], sub, prog, depth+1)
			if !ok {
				return nil, false
			}
			payload[i] = val
		}
	}
	return &interp.EnumVal{
		Module:   nt.Module,
		EnumName: nt.Name,
		TypeArgs: cloneTypes(nt.Args),
		Variant:  matched.Name,
		Payload:  payload,
	}, true
}

func decodeSMTWrapper(expr *SExpr, nt *sir.NamedType, decl *sir.TypeDeclInfo, prog *sir.Program, depth int) (interp.Value, bool) {
	ctor, args, ok := splitCtorApp(expr)
	if !ok || isBottomCtor(ctor) || len(args) != 1 {
		return nil, false
	}
	if ctor != nt.Name && !matchesCtorWithID(ctor, "mk_"+nt.Name) && !matchesCtorWithID(ctor, "mk_wrap") {
		return nil, false
	}
	innerType := substTypeParams(decl.InnerType, decl.TypeParams, nt.Args)
	inner, ok := decodeSMTValueRec(args[0], innerType, prog, depth+1)
	if !ok {
		return nil, false
	}
	return &interp.WrappedVal{
		Module:   nt.Module,
		TypeName: nt.Name,
		TypeArgs: cloneTypes(nt.Args),
		Inner:    inner,
	}, true
}

// splitCtorApp extracts the constructor atom name and argument list from:
//   - bare atom: `mk_None_2` -> ("mk_None_2", nil, true)
//   - `(as mk_None_2 ShrOpt_2)` -> ("mk_None_2", nil, true)
//   - `(mk_Some_2 42)` -> ("mk_Some_2", [42], true)
//   - `((as mk_Some_2 ShrOpt_2) 42)` -> ("mk_Some_2", [42], true)
func splitCtorApp(expr *SExpr) (string, []*SExpr, bool) {
	if expr == nil {
		return "", nil, false
	}
	if expr.Kind == SExprAtom {
		return expr.Value, nil, true
	}
	if expr.Kind != SExprList || len(expr.List) == 0 {
		return "", nil, false
	}
	if expr.List[0].IsAtom("as") && len(expr.List) == 3 && expr.List[1] != nil && expr.List[1].Kind == SExprAtom {
		return expr.List[1].Value, nil, true
	}
	if expr.List[0] != nil && expr.List[0].Kind == SExprAtom {
		return expr.List[0].Value, expr.List[1:], true
	}
	if expr.List[0] != nil && expr.List[0].Kind == SExprList &&
		len(expr.List[0].List) == 3 && expr.List[0].List[0].IsAtom("as") &&
		expr.List[0].List[1] != nil && expr.List[0].List[1].Kind == SExprAtom {
		return expr.List[0].List[1].Value, expr.List[1:], true
	}
	return "", nil, false
}

// matchesCtorWithID reports whether ctor equals base or base + "_" + <digits> (or base + "_" + suffix when non-ambiguous).
func matchesCtorWithID(ctor, base string) bool {
	if ctor == base {
		return true
	}
	if !strings.HasPrefix(ctor, base+"_") {
		return false
	}
	rest := ctor[len(base)+1:]
	if len(rest) == 0 {
		return false
	}
	// Accept numeric TypeID suffix (e.g. mk_None_2, mk_Point_5) as well as type-name suffix (e.g. mk_set_Int32).
	if isAllDigits(rest) {
		return true
	}
	// For built-in generic prefixes (mk_set, mk_map, mk_None, mk_Some, mk_Ok, mk_Err, mk_bytes, mk_range, mk_Range),
	// also accept non-empty descriptive suffixes.
	switch base {
	case "mk_set", "mk_map", "mk_None", "mk_Some", "mk_Ok", "mk_Err", "mk_bytes", "mk_range", "mk_Range":
		return true
	}
	return false
}

func isBottomCtor(ctor string) bool {
	return ctor == "mk_bottom" || strings.HasPrefix(ctor, "mk_bottom_")
}

// matchesEnumVarCtor matches VIR's globally unique enum variant constructor format
// `mk_var_<typeID>_<variantIdx>_<variantName>`.
func matchesEnumVarCtor(ctor string, variantIdx int, variantName string) bool {
	if !strings.HasPrefix(ctor, "mk_var_") {
		return false
	}
	rest := ctor[len("mk_var_"):]
	sep1 := strings.IndexByte(rest, '_')
	if sep1 <= 0 || !isAllDigits(rest[:sep1]) {
		return false
	}
	rest = rest[sep1+1:]
	sep2 := strings.IndexByte(rest, '_')
	if sep2 <= 0 || !isAllDigits(rest[:sep2]) {
		return false
	}
	idx, err := strconv.Atoi(rest[:sep2])
	if err != nil || idx != variantIdx {
		return false
	}
	suffix := rest[sep2+1:]
	return suffix == variantName
}

func isAllDigits(s string) bool {
	if len(s) == 0 {
		return false
	}
	for i := 0; i < len(s); i++ {
		if s[i] < '0' || s[i] > '9' {
			return false
		}
	}
	return true
}

func substTypeParams(t sir.Type, params []*sir.TypeParamInfo, args []sir.Type) sir.Type {
	if t == nil || len(params) == 0 || len(args) == 0 {
		return t
	}
	t = sir.Prune(t)
	switch v := t.(type) {
	case *sir.TypeParamType:
		argIdx := 0
		for _, p := range params {
			if p.IsEffectRow {
				continue
			}
			if p.Name == v.Name && argIdx < len(args) {
				return args[argIdx]
			}
			argIdx++
		}
		return v
	case *sir.NamedType:
		if len(v.Args) == 0 {
			return v
		}
		newArgs := make([]sir.Type, len(v.Args))
		changed := false
		for i, a := range v.Args {
			sub := substTypeParams(a, params, args)
			newArgs[i] = sub
			if sub != a {
				changed = true
			}
		}
		if !changed {
			return v
		}
		return &sir.NamedType{
			Module: v.Module,
			Name:   v.Name,
			Kind:   v.Kind,
			Args:   newArgs,
		}
	case *sir.FnType:
		newParams := make([]sir.FnParamType, len(v.Params))
		changed := false
		for i, p := range v.Params {
			sub := substTypeParams(p.Type, params, args)
			newParams[i] = sir.FnParamType{Name: p.Name, Type: sub, Mutable: p.Mutable}
			if sub != p.Type {
				changed = true
			}
		}
		newRet := substTypeParams(v.Return, params, args)
		if newRet != v.Return {
			changed = true
		}
		if !changed {
			return v
		}
		return &sir.FnType{Params: newParams, Return: newRet, Effects: v.Effects}
	default:
		return t
	}
}

func cloneTypes(in []sir.Type) []sir.Type {
	if len(in) == 0 {
		return nil
	}
	cp := make([]sir.Type, len(in))
	copy(cp, in)
	return cp
}
