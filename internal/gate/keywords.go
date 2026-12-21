package gate

import (
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strings"

	"github.com/sheerlang/sheer/internal/cst"
)

const (
	ExpectedHardKeywordCount        = 15
	ExpectedContextualDeclCount     = 12
	ExpectedContextualClauseCount   = 19
	ExpectedContextualKeywordCount  = 31
	ExpectedStandardAttributeCount  = 7
	keywordsRelativePath            = "spec/keywords.toml"
)

// KeywordSpec mirrors spec/keywords.toml.
type KeywordSpec struct {
	Hard                   []string
	ContextualDeclaration  []string
	ContextualClauseEffect []string
	ForbiddenAsMemberName  []string
	StandardAttributes     []string
	RetiredForbidden       []string
}

// LoadKeywordSpec reads and parses spec/keywords.toml from root.
func LoadKeywordSpec(root string) (KeywordSpec, error) {
	p := filepath.Join(root, filepath.FromSlash(keywordsRelativePath))
	data, err := os.ReadFile(p)
	if err != nil {
		return KeywordSpec{}, err
	}
	return ParseKeywordSpec(string(data))
}

// ParseKeywordSpec parses the raw TOML content of spec/keywords.toml.
func ParseKeywordSpec(content string) (KeywordSpec, error) {
	doc, err := parseSimpleTOML(content)
	if err != nil {
		return KeywordSpec{}, err
	}

	getArr := func(sec, key string) ([]string, error) {
		s, ok := doc[sec]
		if !ok {
			return nil, fmt.Errorf("missing section [%s]", sec)
		}
		v, ok := s[key]
		if !ok || !v.isArray {
			return nil, fmt.Errorf("missing array [%s].%s", sec, key)
		}
		return v.arr, nil
	}

	var spec KeywordSpec
	if spec.Hard, err = getArr("hard", "keywords"); err != nil {
		return KeywordSpec{}, err
	}
	if spec.ContextualDeclaration, err = getArr("contextual", "declaration"); err != nil {
		return KeywordSpec{}, err
	}
	if spec.ContextualClauseEffect, err = getArr("contextual", "clause_and_effect"); err != nil {
		return KeywordSpec{}, err
	}
	if spec.ForbiddenAsMemberName, err = getArr("contextual", "forbidden_as_member_name"); err != nil {
		return KeywordSpec{}, err
	}
	if spec.StandardAttributes, err = getArr("attributes", "standard"); err != nil {
		return KeywordSpec{}, err
	}
	if spec.RetiredForbidden, err = getArr("retired", "forbidden"); err != nil {
		return KeywordSpec{}, err
	}
	return spec, nil
}

// CheckKeywords validates spec/keywords.toml under root and verifies exact
// parity with internal/cst vocabulary tables.
func CheckKeywords(root string) []Violation {
	p := filepath.Join(root, filepath.FromSlash(keywordsRelativePath))
	data, err := os.ReadFile(p)
	if err != nil {
		return []Violation{{
			Code:    "SHR-GATE-KW-001",
			Check:   "keywords",
			File:    keywordsRelativePath,
			Message: fmt.Sprintf("unable to read %s: %v", keywordsRelativePath, err),
		}}
	}
	content := string(data)
	if vs := CheckKeywordsContent(keywordsRelativePath, content); len(vs) > 0 {
		return vs
	}
	spec, err := ParseKeywordSpec(content)
	if err != nil {
		return []Violation{{
			Code:    "SHR-GATE-KW-002",
			Check:   "keywords",
			File:    keywordsRelativePath,
			Message: fmt.Sprintf("invalid TOML: %v", err),
		}}
	}
	return CheckKeywordsMatchesCST(keywordsRelativePath, spec)
}

// CheckKeywordsMatchesCST verifies exact parity between a parsed KeywordSpec
// and the vocabulary slices exported by internal/cst.
func CheckKeywordsMatchesCST(relPath string, spec KeywordSpec) []Violation {
	checks := []struct {
		label    string
		specList []string
		cstList  []string
	}{
		{"hard.keywords", spec.Hard, cst.HardKeywords},
		{"contextual.declaration", spec.ContextualDeclaration, cst.ContextualDeclarationKeywords},
		{"contextual.clause_and_effect", spec.ContextualClauseEffect, cst.ContextualClauseKeywords},
		{"contextual.forbidden_as_member_name", spec.ForbiddenAsMemberName, cst.ForbiddenAsMemberNames},
		{"attributes.standard", spec.StandardAttributes, cst.StandardAttributes},
		{"retired.forbidden", spec.RetiredForbidden, cst.RetiredForbidden},
	}

	var vs []Violation
	for _, c := range checks {
		if !slices.Equal(c.specList, c.cstList) {
			vs = append(vs, Violation{
				Code:    "SHR-GATE-KW-011",
				Check:   "keywords",
				File:    relPath,
				Message: fmt.Sprintf("%s diverges from internal/cst table (spec=%v, cst=%v)", c.label, c.specList, c.cstList),
			})
		}
	}
	return vs
}

// CheckKeywordsContent validates a spec/keywords.toml document in memory.
func CheckKeywordsContent(relPath, content string) []Violation {
	spec, err := ParseKeywordSpec(content)
	if err != nil {
		return []Violation{{
			Code:    "SHR-GATE-KW-002",
			Check:   "keywords",
			File:    relPath,
			Message: fmt.Sprintf("invalid TOML: %v", err),
		}}
	}

	var vs []Violation
	add := func(code, msg string) {
		vs = append(vs, Violation{
			Code:    code,
			Check:   "keywords",
			File:    relPath,
			Message: msg,
		})
	}

	if len(spec.Hard) != ExpectedHardKeywordCount {
		add("SHR-GATE-KW-003", fmt.Sprintf("hard keyword count must be %d, got %d", ExpectedHardKeywordCount, len(spec.Hard)))
	}
	if len(spec.ContextualDeclaration) != ExpectedContextualDeclCount {
		add("SHR-GATE-KW-004", fmt.Sprintf("contextual.declaration count must be %d, got %d", ExpectedContextualDeclCount, len(spec.ContextualDeclaration)))
	}
	if len(spec.ContextualClauseEffect) != ExpectedContextualClauseCount {
		add("SHR-GATE-KW-004", fmt.Sprintf("contextual.clause_and_effect count must be %d, got %d", ExpectedContextualClauseCount, len(spec.ContextualClauseEffect)))
	}
	totalContextual := len(spec.ContextualDeclaration) + len(spec.ContextualClauseEffect)
	if totalContextual != ExpectedContextualKeywordCount {
		add("SHR-GATE-KW-004", fmt.Sprintf("total contextual keyword count must be %d, got %d", ExpectedContextualKeywordCount, totalContextual))
	}
	if len(spec.StandardAttributes) != ExpectedStandardAttributeCount {
		add("SHR-GATE-KW-005", fmt.Sprintf("standard attribute count must be %d, got %d", ExpectedStandardAttributeCount, len(spec.StandardAttributes)))
	}
	if len(spec.RetiredForbidden) == 0 {
		add("SHR-GATE-KW-006", "retired.forbidden list must not be empty")
	}

	checkDups := func(label string, items []string) map[string]bool {
		seen := make(map[string]bool, len(items))
		for _, item := range items {
			if item == "" {
				add("SHR-GATE-KW-007", fmt.Sprintf("empty entry in %s", label))
				continue
			}
			if seen[item] {
				add("SHR-GATE-KW-007", fmt.Sprintf("duplicate entry %q in %s", item, label))
			}
			seen[item] = true
		}
		return seen
	}

	_ = checkDups("hard.keywords", spec.Hard)
	allContextual := make([]string, 0, totalContextual)
	allContextual = append(allContextual, spec.ContextualDeclaration...)
	allContextual = append(allContextual, spec.ContextualClauseEffect...)
	ctxSet := checkDups("contextual", allContextual)
	_ = checkDups("attributes.standard", spec.StandardAttributes)
	retiredSet := checkDups("retired.forbidden", spec.RetiredForbidden)
	memberForbiddenSet := checkDups("contextual.forbidden_as_member_name", spec.ForbiddenAsMemberName)

	for _, kw := range spec.Hard {
		if ctxSet[kw] {
			add("SHR-GATE-KW-008", fmt.Sprintf("keyword %q overlaps between hard and contextual", kw))
		}
		if retiredSet[kw] {
			add("SHR-GATE-KW-008", fmt.Sprintf("keyword %q overlaps between hard and retired", kw))
		}
	}
	for _, kw := range allContextual {
		if retiredSet[kw] {
			add("SHR-GATE-KW-008", fmt.Sprintf("keyword %q overlaps between contextual and retired", kw))
		}
	}
	for _, attr := range spec.StandardAttributes {
		if retiredSet[attr] || retiredSet["@"+attr] {
			add("SHR-GATE-KW-008", fmt.Sprintf("attribute %q overlaps with retired.forbidden", attr))
		}
	}

	if !memberForbiddenSet["await"] {
		add("SHR-GATE-KW-009", "contextual.forbidden_as_member_name must include \"await\"")
	}
	for _, m := range spec.ForbiddenAsMemberName {
		if !ctxSet[m] {
			add("SHR-GATE-KW-009", fmt.Sprintf("contextual.forbidden_as_member_name entry %q must be a contextual keyword", m))
		}
	}

	for _, attr := range spec.StandardAttributes {
		if strings.HasPrefix(attr, "@") {
			add("SHR-GATE-KW-010", fmt.Sprintf("standard attribute %q should be stored without leading '@'", attr))
		}
	}

	return vs
}
