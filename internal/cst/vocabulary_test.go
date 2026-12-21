package cst_test

import (
	"path/filepath"
	"slices"
	"testing"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/gate"
)

func TestVocabularyMatchesKeywordsTOML(t *testing.T) {
	spec, err := gate.LoadKeywordSpec(filepath.Join("..", ".."))
	if err != nil {
		t.Fatalf("failed to load spec/keywords.toml: %v", err)
	}

	assertEqual := func(name string, got, want []string) {
		t.Helper()
		if !slices.Equal(got, want) {
			t.Errorf("%s mismatch:\n got: %v\nwant: %v", name, got, want)
		}
	}

	assertEqual("HardKeywords", cst.HardKeywords, spec.Hard)
	assertEqual("ContextualDeclarationKeywords", cst.ContextualDeclarationKeywords, spec.ContextualDeclaration)
	assertEqual("ContextualClauseKeywords", cst.ContextualClauseKeywords, spec.ContextualClauseEffect)
	assertEqual("ForbiddenAsMemberNames", cst.ForbiddenAsMemberNames, spec.ForbiddenAsMemberName)
	assertEqual("StandardAttributes", cst.StandardAttributes, spec.StandardAttributes)
	assertEqual("RetiredForbidden", cst.RetiredForbidden, spec.RetiredForbidden)

	for _, kw := range cst.HardKeywords {
		kind, ok := cst.LookupHardKeyword(kw)
		if !ok {
			t.Errorf("LookupHardKeyword(%q) = false, want true", kw)
		}
		if kind.String() != kw {
			t.Errorf("TokenKind(%q).String() = %q, want %q", kw, kind.String(), kw)
		}
	}
	for _, kw := range cst.ContextualDeclarationKeywords {
		if !cst.IsContextualKeyword(kw) {
			t.Errorf("IsContextualKeyword(%q) = false, want true", kw)
		}
		if _, ok := cst.LookupHardKeyword(kw); ok {
			t.Errorf("contextual keyword %q must not be a hard keyword", kw)
		}
	}
	for _, kw := range cst.ContextualClauseKeywords {
		if !cst.IsContextualKeyword(kw) {
			t.Errorf("IsContextualKeyword(%q) = false, want true", kw)
		}
		if _, ok := cst.LookupHardKeyword(kw); ok {
			t.Errorf("contextual keyword %q must not be a hard keyword", kw)
		}
	}
	if !cst.IsForbiddenMemberName("await") {
		t.Errorf("IsForbiddenMemberName(\"await\") = false, want true")
	}
	if cst.IsForbiddenMemberName("state") {
		t.Errorf("IsForbiddenMemberName(\"state\") = true, want false")
	}
	for _, attr := range cst.StandardAttributes {
		if !cst.IsStandardAttribute(attr) {
			t.Errorf("IsStandardAttribute(%q) = false, want true", attr)
		}
	}
	if cst.IsStandardAttribute("@doc") {
		t.Errorf("IsStandardAttribute(\"@doc\") = true, want false (expects name without '@')")
	}
	for _, ret := range cst.RetiredForbidden {
		if !cst.IsRetiredToken(ret) {
			t.Errorf("IsRetiredToken(%q) = false, want true", ret)
		}
	}
}
