package vir

import (
	"math/big"
	"strings"

	"github.com/sheerlang/sheer/internal/sir"
)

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
