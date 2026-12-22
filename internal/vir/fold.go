package vir

import (
	"math"
	"math/big"
	"math/bits"
	"strings"
	"unicode/utf8"

	"github.com/sheerlang/sheer/internal/sir"
)

const canonicalNaNBits uint64 = 0x7FF8000000000000

var (
	bigMinInt32 = big.NewInt(minInt32Val)
	bigMaxInt32 = big.NewInt(maxInt32Val)
	bigMinInt64 = big.NewInt(minInt64Val)
	bigMaxInt64 = big.NewInt(maxInt64Val)
	bigPow2_31  = new(big.Int).Lsh(big.NewInt(1), 31)
	bigPow2_32  = new(big.Int).Lsh(big.NewInt(1), 32)
	bigPow2_53  = new(big.Int).Lsh(big.NewInt(1), 53)
	bigNegPow53 = new(big.Int).Neg(new(big.Int).Lsh(big.NewInt(1), 53))
	bigPow2_64  = new(big.Int).Lsh(big.NewInt(1), 64)
)

func foldInt32Arg(e Expr) (int32, bool) {
	if e.Kind != ExprInt || e.IntVal == nil {
		return 0, false
	}
	if e.IntVal.Cmp(bigMinInt32) < 0 || e.IntVal.Cmp(bigMaxInt32) > 0 {
		return 0, false
	}
	return int32(e.IntVal.Int64()), true
}

func foldInt64Arg(e Expr) (int64, bool) {
	if e.Kind != ExprInt || e.IntVal == nil {
		return 0, false
	}
	if e.IntVal.Cmp(bigMinInt64) < 0 || e.IntVal.Cmp(bigMaxInt64) > 0 {
		return 0, false
	}
	return e.IntVal.Int64(), true
}

func foldShiftArg(e Expr, width int64) (uint, bool) {
	if e.Kind != ExprInt || e.IntVal == nil || !e.IntVal.IsInt64() {
		return 0, false
	}
	v := e.IntVal.Int64()
	if v < 0 || v >= width {
		return 0, false
	}
	return uint(v), true
}

func isF64NaNBitsInt64(b int64) bool {
	return (b > 9218868437227405312 && b <= 9223372036854775807) ||
		(b > -4503599627370496 && b <= -1)
}

// Fold performs minimal local literal simplification ONLY to keep SMT-LIB2 terms
// compact. It NEVER bypasses the external SMT solver.
func Fold(e Expr) Expr {
	switch e.Kind {
	case ExprCall:
		if len(e.Args) == 0 {
			return e
		}
		args := make([]Expr, len(e.Args))
		for i, a := range e.Args {
			args[i] = Fold(a)
		}
		return foldCall(e.Op, e.Type, args)
	case ExprLet:
		if len(e.Bindings) == 0 {
			if e.Body != nil {
				return Fold(*e.Body)
			}
			return e
		}
		binds := make([]LetBinding, len(e.Bindings))
		for i, bd := range e.Bindings {
			binds[i] = LetBinding{Name: bd.Name, Value: Fold(bd.Value), Type: bd.Type}
		}
		var body Expr
		if e.Body != nil {
			body = Fold(*e.Body)
		}
		return LetExpr(binds, body)
	case ExprForall, ExprExists:
		out := e
		if e.QLo != nil {
			nl := Fold(*e.QLo)
			out.QLo = &nl
		}
		if e.QHi != nil {
			nh := Fold(*e.QHi)
			out.QHi = &nh
		}
		if e.QColl != nil {
			nc := Fold(*e.QColl)
			out.QColl = &nc
		}
		if e.Body != nil {
			nb := Fold(*e.Body)
			out.Body = &nb
		}
		return out
	default:
		return e
	}
}

func foldCall(op string, typ sir.Type, args []Expr) Expr {
	switch op {
	case "not":
		if len(args) == 1 {
			if args[0].Kind == ExprBool {
				return BoolExpr(!args[0].BoolVal)
			}
			if args[0].Kind == ExprCall && args[0].Op == "not" && len(args[0].Args) == 1 {
				return args[0].Args[0]
			}
		}
	case "and":
		return And(args...)
	case "or":
		return Or(args...)
	case "=>":
		if len(args) == 2 {
			if args[0].Kind == ExprBool {
				if args[0].BoolVal {
					return args[1]
				}
				return BoolExpr(true)
			}
			if args[1].Kind == ExprBool {
				if args[1].BoolVal {
					return BoolExpr(true)
				}
				return Fold(Not(args[0]))
			}
		}
	case "ite":
		if len(args) == 3 {
			if args[0].Kind == ExprBool {
				if args[0].BoolVal {
					return args[1]
				}
				return args[2]
			}
			if args[1].Kind == ExprBool && args[2].Kind == ExprBool {
				if args[1].BoolVal == args[2].BoolVal {
					return args[1]
				}
				if args[1].BoolVal && !args[2].BoolVal {
					return args[0]
				}
				if !args[1].BoolVal && args[2].BoolVal {
					return Fold(Not(args[0]))
				}
			}
			if exprExactLiteralEqual(args[1], args[2]) {
				return args[1]
			}
		}
	case "=":
		if len(args) == 2 {
			if args[0].Kind == ExprInt && args[1].Kind == ExprInt && args[0].IntVal != nil && args[1].IntVal != nil {
				return BoolExpr(args[0].IntVal.Cmp(args[1].IntVal) == 0)
			}
			if args[0].Kind == ExprBool && args[1].Kind == ExprBool {
				return BoolExpr(args[0].BoolVal == args[1].BoolVal)
			}
			if args[0].Kind == ExprString && args[1].Kind == ExprString {
				return BoolExpr(args[0].StrVal == args[1].StrVal)
			}
			// Safe: SMT `=` is always reflexive (Float64 uses `fp.eq`, never `=`).
			if args[0].Kind == ExprSym && args[1].Kind == ExprSym && args[0].StrVal == args[1].StrVal {
				return BoolExpr(true)
			}
		}
	case "<", "<=", ">", ">=":
		if len(args) == 2 && args[0].Kind == ExprInt && args[1].Kind == ExprInt && args[0].IntVal != nil && args[1].IntVal != nil {
			c := args[0].IntVal.Cmp(args[1].IntVal)
			switch op {
			case "<":
				return BoolExpr(c < 0)
			case "<=":
				return BoolExpr(c <= 0)
			case ">":
				return BoolExpr(c > 0)
			case ">=":
				return BoolExpr(c >= 0)
			}
		}
	case "+":
		if len(args) == 2 {
			if args[0].Kind == ExprInt && args[1].Kind == ExprInt && args[0].IntVal != nil && args[1].IntVal != nil {
				return BigIntExpr(new(big.Int).Add(args[0].IntVal, args[1].IntVal))
			}
			if args[1].Kind == ExprInt && args[1].IntVal != nil && args[1].IntVal.Sign() == 0 {
				return args[0]
			}
			if args[0].Kind == ExprInt && args[0].IntVal != nil && args[0].IntVal.Sign() == 0 {
				return args[1]
			}
		}
	case "-":
		if len(args) == 1 {
			if args[0].Kind == ExprInt && args[0].IntVal != nil {
				return BigIntExpr(new(big.Int).Neg(args[0].IntVal))
			}
		} else if len(args) == 2 {
			if args[0].Kind == ExprInt && args[1].Kind == ExprInt && args[0].IntVal != nil && args[1].IntVal != nil {
				return BigIntExpr(new(big.Int).Sub(args[0].IntVal, args[1].IntVal))
			}
			if args[1].Kind == ExprInt && args[1].IntVal != nil && args[1].IntVal.Sign() == 0 {
				return args[0]
			}
		}
	case "*":
		if len(args) == 2 {
			if args[0].Kind == ExprInt && args[1].Kind == ExprInt && args[0].IntVal != nil && args[1].IntVal != nil {
				return BigIntExpr(new(big.Int).Mul(args[0].IntVal, args[1].IntVal))
			}
			if args[0].Kind == ExprInt && args[0].IntVal != nil {
				if args[0].IntVal.Sign() == 0 {
					return IntExpr(0)
				}
				if args[0].IntVal.Cmp(big.NewInt(1)) == 0 {
					return args[1]
				}
			}
			if args[1].Kind == ExprInt && args[1].IntVal != nil {
				if args[1].IntVal.Sign() == 0 {
					return IntExpr(0)
				}
				if args[1].IntVal.Cmp(big.NewInt(1)) == 0 {
					return args[0]
				}
			}
		}
	case "shr_tdiv":
		if len(args) == 2 && args[0].Kind == ExprInt && args[1].Kind == ExprInt && args[0].IntVal != nil && args[1].IntVal != nil && args[1].IntVal.Sign() != 0 {
			return BigIntExpr(new(big.Int).Quo(args[0].IntVal, args[1].IntVal))
		}
	case "shr_tmod":
		if len(args) == 2 && args[0].Kind == ExprInt && args[1].Kind == ExprInt && args[0].IntVal != nil && args[1].IntVal != nil && args[1].IntVal.Sign() != 0 {
			return BigIntExpr(new(big.Int).Rem(args[0].IntVal, args[1].IntVal))
		}
	case "div":
		if len(args) == 2 && args[0].Kind == ExprInt && args[1].Kind == ExprInt && args[0].IntVal != nil && args[1].IntVal != nil && args[1].IntVal.Sign() > 0 {
			return BigIntExpr(new(big.Int).Div(args[0].IntVal, args[1].IntVal))
		}
	case "mod":
		if len(args) == 2 && args[0].Kind == ExprInt && args[1].Kind == ExprInt && args[0].IntVal != nil && args[1].IntVal != nil && args[1].IntVal.Sign() > 0 {
			return BigIntExpr(new(big.Int).Mod(args[0].IntVal, args[1].IntVal))
		}
	case "bytes_raw":
		if len(args) == 1 && args[0].Kind == ExprCall && args[0].Op == "mk_bytes" && len(args[0].Args) == 1 {
			return args[0].Args[0]
		}
	case "shr_wadd_i32":
		if len(args) == 2 {
			if a, ok1 := foldInt32Arg(args[0]); ok1 {
				if b, ok2 := foldInt32Arg(args[1]); ok2 {
					return IntExpr(int64(int32(uint32(a) + uint32(b))))
				}
			}
		}
	case "shr_wsub_i32":
		if len(args) == 2 {
			if a, ok1 := foldInt32Arg(args[0]); ok1 {
				if b, ok2 := foldInt32Arg(args[1]); ok2 {
					return IntExpr(int64(int32(uint32(a) - uint32(b))))
				}
			}
		}
	case "shr_wmul_i32":
		if len(args) == 2 {
			if a, ok1 := foldInt32Arg(args[0]); ok1 {
				if b, ok2 := foldInt32Arg(args[1]); ok2 {
					return IntExpr(int64(int32(uint32(a) * uint32(b))))
				}
			}
		}
	case "shr_wadd_i64":
		if len(args) == 2 {
			if a, ok1 := foldInt64Arg(args[0]); ok1 {
				if b, ok2 := foldInt64Arg(args[1]); ok2 {
					return IntExpr(int64(uint64(a) + uint64(b)))
				}
			}
		}
	case "shr_wsub_i64":
		if len(args) == 2 {
			if a, ok1 := foldInt64Arg(args[0]); ok1 {
				if b, ok2 := foldInt64Arg(args[1]); ok2 {
					return IntExpr(int64(uint64(a) - uint64(b)))
				}
			}
		}
	case "shr_wmul_i64":
		if len(args) == 2 {
			if a, ok1 := foldInt64Arg(args[0]); ok1 {
				if b, ok2 := foldInt64Arg(args[1]); ok2 {
					return IntExpr(int64(uint64(a) * uint64(b)))
				}
			}
		}
	case "shr_trunc_i64_to_i32":
		if len(args) == 1 && args[0].Kind == ExprInt && args[0].IntVal != nil {
			u := new(big.Int).Mod(args[0].IntVal, bigPow2_32)
			if u.Cmp(bigPow2_31) >= 0 {
				u.Sub(u, bigPow2_32)
			}
			return BigIntExpr(u)
		}
	case "shr_band_i32":
		if len(args) == 2 {
			if a, ok1 := foldInt32Arg(args[0]); ok1 {
				if b, ok2 := foldInt32Arg(args[1]); ok2 {
					return IntExpr(int64(a & b))
				}
			}
		}
	case "shr_band_i64":
		if len(args) == 2 {
			if a, ok1 := foldInt64Arg(args[0]); ok1 {
				if b, ok2 := foldInt64Arg(args[1]); ok2 {
					return IntExpr(a & b)
				}
			}
		}
	case "shr_bor_i32":
		if len(args) == 2 {
			if a, ok1 := foldInt32Arg(args[0]); ok1 {
				if b, ok2 := foldInt32Arg(args[1]); ok2 {
					return IntExpr(int64(a | b))
				}
			}
		}
	case "shr_bor_i64":
		if len(args) == 2 {
			if a, ok1 := foldInt64Arg(args[0]); ok1 {
				if b, ok2 := foldInt64Arg(args[1]); ok2 {
					return IntExpr(a | b)
				}
			}
		}
	case "shr_bxor_i32":
		if len(args) == 2 {
			if a, ok1 := foldInt32Arg(args[0]); ok1 {
				if b, ok2 := foldInt32Arg(args[1]); ok2 {
					return IntExpr(int64(a ^ b))
				}
			}
		}
	case "shr_bxor_i64":
		if len(args) == 2 {
			if a, ok1 := foldInt64Arg(args[0]); ok1 {
				if b, ok2 := foldInt64Arg(args[1]); ok2 {
					return IntExpr(a ^ b)
				}
			}
		}
	case "shr_shl_i32":
		if len(args) == 2 {
			if a, ok1 := foldInt32Arg(args[0]); ok1 {
				if k, ok2 := foldShiftArg(args[1], 32); ok2 {
					return IntExpr(int64(int32(uint32(a) << k)))
				}
			}
		}
	case "shr_shl_i64":
		if len(args) == 2 {
			if a, ok1 := foldInt64Arg(args[0]); ok1 {
				if k, ok2 := foldShiftArg(args[1], 64); ok2 {
					return IntExpr(int64(uint64(a) << k))
				}
			}
		}
	case "shr_shru_i32":
		if len(args) == 2 {
			if a, ok1 := foldInt32Arg(args[0]); ok1 {
				if k, ok2 := foldShiftArg(args[1], 32); ok2 {
					return IntExpr(int64(int32(uint32(a) >> k)))
				}
			}
		}
	case "shr_shru_i64":
		if len(args) == 2 {
			if a, ok1 := foldInt64Arg(args[0]); ok1 {
				if k, ok2 := foldShiftArg(args[1], 64); ok2 {
					return IntExpr(int64(uint64(a) >> k))
				}
			}
		}
	case "shr_shrs_i32":
		if len(args) == 2 {
			if a, ok1 := foldInt32Arg(args[0]); ok1 {
				if k, ok2 := foldShiftArg(args[1], 32); ok2 {
					return IntExpr(int64(a >> k))
				}
			}
		}
	case "shr_shrs_i64":
		if len(args) == 2 {
			if a, ok1 := foldInt64Arg(args[0]); ok1 {
				if k, ok2 := foldShiftArg(args[1], 64); ok2 {
					return IntExpr(a >> k)
				}
			}
		}
	case "shr_rotl_i32":
		if len(args) == 2 {
			if a, ok1 := foldInt32Arg(args[0]); ok1 {
				if k, ok2 := foldShiftArg(args[1], 32); ok2 {
					return IntExpr(int64(int32(bits.RotateLeft32(uint32(a), int(k)))))
				}
			}
		}
	case "shr_rotl_i64":
		if len(args) == 2 {
			if a, ok1 := foldInt64Arg(args[0]); ok1 {
				if k, ok2 := foldShiftArg(args[1], 64); ok2 {
					return IntExpr(int64(bits.RotateLeft64(uint64(a), int(k))))
				}
			}
		}
	case "shr_rotr_i32":
		if len(args) == 2 {
			if a, ok1 := foldInt32Arg(args[0]); ok1 {
				if k, ok2 := foldShiftArg(args[1], 32); ok2 {
					return IntExpr(int64(int32(bits.RotateLeft32(uint32(a), -int(k)))))
				}
			}
		}
	case "shr_rotr_i64":
		if len(args) == 2 {
			if a, ok1 := foldInt64Arg(args[0]); ok1 {
				if k, ok2 := foldShiftArg(args[1], 64); ok2 {
					return IntExpr(int64(bits.RotateLeft64(uint64(a), -int(k))))
				}
			}
		}
	case "shr_mul_hi_u64":
		if len(args) == 2 {
			if a, ok1 := foldInt64Arg(args[0]); ok1 {
				if b, ok2 := foldInt64Arg(args[1]); ok2 {
					hi, _ := bits.Mul64(uint64(a), uint64(b))
					return IntExpr(int64(hi))
				}
			}
		}
	case "shr_i64_to_f64":
		if len(args) == 1 {
			if a, ok := foldInt64Arg(args[0]); ok {
				return FloatExpr(float64(a))
			}
		}
	case "(_ to_fp 11 53)":
		if len(args) == 2 && args[0].Kind == ExprSym && args[0].StrVal == "RNE" &&
			args[1].Kind == ExprCall && args[1].Op == "to_real" && len(args[1].Args) == 1 &&
			args[1].Args[0].Kind == ExprInt && args[1].Args[0].IntVal != nil {
			iv := args[1].Args[0].IntVal
			if iv.Cmp(bigNegPow53) >= 0 && iv.Cmp(bigPow2_53) <= 0 {
				return FloatExpr(float64(iv.Int64()))
			}
		}
	case "fp.isNaN":
		if len(args) == 1 && args[0].Kind == ExprFloat {
			return BoolExpr(math.IsNaN(math.Float64frombits(args[0].FloatBits)))
		}
	case "fp.isInfinite":
		if len(args) == 1 && args[0].Kind == ExprFloat {
			return BoolExpr(math.IsInf(math.Float64frombits(args[0].FloatBits), 0))
		}
	case "shr_is_f64_nan_bits":
		if len(args) == 1 {
			if b, ok := foldInt64Arg(args[0]); ok {
				return BoolExpr(isF64NaNBitsInt64(b))
			}
		}
	case "shr_f64_to_bits":
		if len(args) == 1 && args[0].Kind == ExprFloat {
			if math.IsNaN(math.Float64frombits(args[0].FloatBits)) {
				return IntExpr(int64(canonicalNaNBits))
			}
			return IntExpr(int64(args[0].FloatBits))
		}
	case "shr_f64_from_bits":
		if len(args) == 1 {
			if b, ok := foldInt64Arg(args[0]); ok {
				u := uint64(b)
				if math.IsNaN(math.Float64frombits(u)) {
					u = canonicalNaNBits
				}
				return Expr{Kind: ExprFloat, FloatBits: u, Type: sir.TypeFloat64}
			}
		}
	case "shr_utf8_valid":
		if len(args) == 1 && args[0].Kind == ExprString {
			return BoolExpr(utf8.ValidString(args[0].StrVal))
		}
	case "shr_is_utf8_boundary":
		if len(args) == 2 && args[0].Kind == ExprString && args[1].Kind == ExprInt && args[1].IntVal != nil && args[1].IntVal.IsInt64() {
			s := args[0].StrVal
			idx := args[1].IntVal.Int64()
			if idx < 0 || idx > int64(len(s)) {
				return BoolExpr(false)
			}
			if idx == 0 || idx == int64(len(s)) {
				return BoolExpr(true)
			}
			return BoolExpr((s[idx] & 0xC0) != 0x80)
		}
	case "shr_str_split":
		if len(args) == 2 && args[0].Kind == ExprString && args[1].Kind == ExprString && args[1].StrVal != "" {
			parts := strings.Split(args[0].StrVal, args[1].StrVal)
			units := make([]Expr, len(parts))
			for i, p := range parts {
				units[i] = SeqUnit(StringExpr(p))
			}
			res := SeqConcat(units...)
			res.Type = typ
			return res
		}
	case "str.replace_all":
		if len(args) == 3 && args[0].Kind == ExprString && args[1].Kind == ExprString && args[2].Kind == ExprString && args[1].StrVal != "" {
			return StringExpr(strings.ReplaceAll(args[0].StrVal, args[1].StrVal, args[2].StrVal))
		}
	case "str.suffixof":
		if len(args) == 2 && args[0].Kind == ExprString && args[1].Kind == ExprString {
			return BoolExpr(strings.HasSuffix(args[1].StrVal, args[0].StrVal))
		}
	case "str.prefixof":
		if len(args) == 2 && args[0].Kind == ExprString && args[1].Kind == ExprString {
			return BoolExpr(strings.HasPrefix(args[1].StrVal, args[0].StrVal))
		}
	case "str.contains":
		if len(args) == 2 && args[0].Kind == ExprString && args[1].Kind == ExprString {
			return BoolExpr(strings.Contains(args[0].StrVal, args[1].StrVal))
		}
	case "str.indexof":
		if len(args) == 3 && args[0].Kind == ExprString && args[1].Kind == ExprString && args[2].Kind == ExprInt && args[2].IntVal != nil && args[2].IntVal.IsInt64() {
			s := args[0].StrVal
			sub := args[1].StrVal
			off := args[2].IntVal.Int64()
			if off < 0 || off > int64(len(s)) {
				return IntExpr(-1)
			}
			idx := strings.Index(s[off:], sub)
			if idx < 0 {
				return IntExpr(-1)
			}
			return IntExpr(off + int64(idx))
		}
	case "str.++":
		var out []Expr
		for _, a := range args {
			if a.Kind == ExprString && a.StrVal == "" {
				continue
			}
			if a.Kind == ExprString && len(out) > 0 && out[len(out)-1].Kind == ExprString {
				out[len(out)-1] = StringExpr(out[len(out)-1].StrVal + a.StrVal)
				continue
			}
			out = append(out, a)
		}
		if len(out) == 0 {
			return StringExpr("")
		}
		if len(out) == 1 {
			return out[0]
		}
		args = out
	case "str.len":
		if len(args) == 1 && args[0].Kind == ExprString {
			return IntExpr(int64(len(args[0].StrVal)))
		}
	case "shr_str_trim":
		if len(args) == 1 && args[0].Kind == ExprString {
			return StringExpr(strings.TrimSpace(args[0].StrVal))
		}
	case "shr_int_str":
		if len(args) == 1 && args[0].Kind == ExprInt && args[0].IntVal != nil {
			return StringExpr(args[0].IntVal.String())
		}
	case "shr_in_i32":
		if len(args) == 1 && args[0].Kind == ExprInt && args[0].IntVal != nil {
			return BoolExpr(args[0].IntVal.Cmp(big.NewInt(-2147483648)) >= 0 && args[0].IntVal.Cmp(big.NewInt(2147483647)) <= 0)
		}
	case "shr_in_i64":
		if len(args) == 1 && args[0].Kind == ExprInt && args[0].IntVal != nil {
			min64 := new(big.Int).SetInt64(-9223372036854775808)
			max64 := new(big.Int).SetInt64(9223372036854775807)
			return BoolExpr(args[0].IntVal.Cmp(min64) >= 0 && args[0].IntVal.Cmp(max64) <= 0)
		}
	default:
		// Fold exact datatype selector(ctor(...)) reductions for Result, Option, and Range.
		if len(args) == 1 && args[0].Kind == ExprCall {
			if strings.HasPrefix(op, "sel_Ok_") && strings.HasSuffix(op, "_0") && len(args[0].Args) == 1 {
				idStr := op[len("sel_Ok_") : len(op)-2]
				if args[0].Op == "mk_Ok_"+idStr {
					return args[0].Args[0]
				}
			} else if strings.HasPrefix(op, "sel_Err_") && strings.HasSuffix(op, "_0") && len(args[0].Args) == 1 {
				idStr := op[len("sel_Err_") : len(op)-2]
				if args[0].Op == "mk_Err_"+idStr {
					return args[0].Args[0]
				}
			} else if strings.HasPrefix(op, "sel_Some_") && strings.HasSuffix(op, "_0") && len(args[0].Args) == 1 {
				idStr := op[len("sel_Some_") : len(op)-2]
				if args[0].Op == "mk_Some_"+idStr {
					return args[0].Args[0]
				}
			} else if strings.HasPrefix(op, "sel_Range_") && strings.HasSuffix(op, "_start") && len(args[0].Args) == 2 {
				idStr := op[len("sel_Range_") : len(op)-len("_start")]
				if args[0].Op == "mk_Range_"+idStr {
					return args[0].Args[0]
				}
			} else if strings.HasPrefix(op, "sel_Range_") && strings.HasSuffix(op, "_end") && len(args[0].Args) == 2 {
				idStr := op[len("sel_Range_") : len(op)-len("_end")]
				if args[0].Op == "mk_Range_"+idStr {
					return args[0].Args[1]
				}
			}
		}
	}
	return CallExpr(op, typ, args...)
}

func exprExactLiteralEqual(a, b Expr) bool {
	if a.Kind != b.Kind {
		return false
	}
	switch a.Kind {
	case ExprBool:
		return a.BoolVal == b.BoolVal
	case ExprInt:
		return a.IntVal != nil && b.IntVal != nil && a.IntVal.Cmp(b.IntVal) == 0
	case ExprString:
		return a.StrVal == b.StrVal
	case ExprSym:
		return a.StrVal == b.StrVal
	default:
		return false
	}
}
