package vir

import (
	"strings"
	"testing"
)

func TestAddByteRegexLenCapsSkipsLetAndQuantifierBoundTargets(t *testing.T) {
	freeStr := SymExpr("free_s", nil)
	letVar := SymExpr("x_let", nil)
	qVar := SymExpr("q_i", nil)

	letExpr := LetExpr(
		[]LetBinding{{Name: "x_let", Value: SymExpr("outer_s", nil)}},
		And(
			StrInByteRe(letVar),
			StrInByteRe(freeStr),
		),
	)
	forallExpr := Expr{
		Kind: ExprForall,
		QVar: "q_i",
		Body: func() *Expr {
			e := StrInByteRe(CallExpr("str.at", nil, SymExpr("arr_s", nil), qVar))
			return &e
		}(),
	}

	assertions := []Expr{letExpr, forallExpr}
	addByteRegexLenCaps(&assertions, 4)

	if len(assertions) != 3 {
		t.Fatalf("expected exactly 1 cap added (for free_s only), got %d total assertions: %+v", len(assertions), assertions)
	}
	capSMT := assertions[2].SMT()
	if capSMT != "(<= (str.len free_s) 4)" {
		t.Fatalf("unexpected cap assertion: %s", capSMT)
	}
	if strings.Contains(capSMT, "x_let") || strings.Contains(capSMT, "q_i") {
		t.Fatalf("cap assertion must not reference bound variables: %s", capSMT)
	}
}
