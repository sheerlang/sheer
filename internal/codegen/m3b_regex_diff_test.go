package codegen_test

import (
	"fmt"
	"regexp"
	"strings"
	"testing"
)

func sheerMatchListExpr(input string, spans [][]int) string {
	if len(spans) == 0 {
		return "[]"
	}
	var b strings.Builder
	b.WriteByte('[')
	for i, sp := range spans {
		if i > 0 {
			b.WriteString(", ")
		}
		fmt.Fprintf(&b, "Match { start: %d, end: %d, text: %s }", sp[0], sp[1], sheerStringLit(input[sp[0]:sp[1]]))
	}
	b.WriteByte(']')
	return b.String()
}

func TestM3B_Regex_GoOracle_CoreAndEmptyMatches(t *testing.T) {
	type regexCase struct {
		name  string
		pat   string
		input string
		repl  string
	}

	cases := []regexCase{
		// Opus #4 mandatory empty-match & tricky nested-quantifier parity cases
		{name: "astar_baaac", pat: "a*", input: "baaac", repl: "X"},
		{name: "astar_empty", pat: "a*", input: "", repl: "X"},
		{name: "astar_only_a", pat: "a*", input: "aaa", repl: "[$1]"},
		{name: "astar_no_a", pat: "a*", input: "bc", repl: "-"},
		{name: "empty_pat_hello_utf8", pat: "", input: "héllo", repl: "-"},
		{name: "empty_pat_empty_in", pat: "", input: "", repl: "X"},
		{name: "empty_pat_emoji_cjk", pat: "", input: "🌍世界", repl: "|"},
		{name: "nested_astar_star_empty", pat: "(a*)*", input: "", repl: "X"},
		{name: "nested_astar_star_a", pat: "(a*)*", input: "a", repl: "X"},
		{name: "nested_astar_star_baaac", pat: "(a*)*", input: "baaac", repl: "X"},
		{name: "alt_empty_left_star_empty", pat: "(|a)*", input: "", repl: "X"},
		{name: "alt_empty_left_star_a", pat: "(|a)*", input: "a", repl: "X"},
		{name: "alt_empty_left_star_aa", pat: "(|a)*", input: "aa", repl: "X"},
		{name: "alt_empty_left_star_baaac", pat: "(|a)*", input: "baaac", repl: "X"},
		{name: "alt_empty_right_star_empty", pat: "(a|)*", input: "", repl: "X"},
		{name: "alt_empty_right_star_a", pat: "(a|)*", input: "a", repl: "X"},
		{name: "alt_empty_right_star_baaac", pat: "(a|)*", input: "baaac", repl: "X"},
		{name: "nested_astar_plus_empty", pat: "(a*)+", input: "", repl: "X"},
		{name: "nested_astar_plus_baaac", pat: "(a*)+", input: "baaac", repl: "X"},
		{name: "nested_aquest_star_empty", pat: "(a?)*", input: "", repl: "X"},
		{name: "nested_aquest_star_baaac", pat: "(a?)*", input: "baaac", repl: "X"},
		{name: "nested_astar_or_b_star_empty", pat: "(a*|b)*", input: "", repl: "X"},
		{name: "nested_astar_or_b_star_ab", pat: "(a*|b)*", input: "ab", repl: "X"},
		{name: "nested_astar_or_b_star_caabdc", pat: "(a*|b)*", input: "caabdc", repl: "X"},
		{name: "empty_group", pat: "()", input: "ab", repl: "."},
		{name: "empty_group_empty_in", pat: "()", input: "", repl: "."},
		{name: "empty_alt_middle", pat: "a||b", input: "ab", repl: "#"},
		{name: "empty_alt_left", pat: "(|a)", input: "ab", repl: "#"},
		{name: "empty_alt_right", pat: "(a|)", input: "ab", repl: "#"},
		{name: "repeat_zero", pat: "a{0}", input: "ba", repl: "*"},
		{name: "repeat_zero_unbounded", pat: "a{0,}", input: "baaac", repl: "X"},
		{name: "repeat_zero_two", pat: "a{0,2}", input: "baaac", repl: "X"},

		// Opus #3 anchored isFullMatch & leftmost-first alternation priority
		{name: "leftmost_first_a_or_ab", pat: "a|ab", input: "ab", repl: "[$0]"},
		{name: "leftmost_first_ab_or_a", pat: "ab|a", input: "ab", repl: "[$0]"},
		{name: "leftmost_first_foo_foobar", pat: "foo|foobar", input: "foobar", repl: "X"},
		{name: "leftmost_first_group_tail", pat: "(a|ab)c", input: "abc", repl: "X"},
		{name: "anchors_full_match", pat: "^abc$", input: "abc", repl: "Z"},
		{name: "anchors_full_mismatch", pat: "^abc$", input: "xabc", repl: "Z"},
		{name: "anchor_start_only", pat: "^", input: "abc", repl: ">"},
		{name: "anchor_start_empty", pat: "^", input: "", repl: ">"},
		{name: "anchor_end_only", pat: "$", input: "abc", repl: "<"},
		{name: "anchor_end_empty", pat: "$", input: "", repl: "<"},
		{name: "anchor_both_empty", pat: "^$", input: "", repl: "!"},
		{name: "anchor_both_nonempty", pat: "^$", input: "a", repl: "!"},
		{name: "anchor_start_star", pat: "^*", input: "abc", repl: "X"},
		{name: "anchor_start_plus", pat: "^+", input: "abc", repl: "X"},
		{name: "anchor_in_alt", pat: "^a|b$", input: "ab", repl: "X"},
		{name: "non_capturing_group", pat: "(?:ab|cd)+", input: "xxabcdabyycd", repl: "-"},

		// Opus #1 Unicode multi-byte scalar matching (zero byte-splitting)
		{name: "utf8_dot_scalars", pat: ".", input: "héllo 🌍 世界", repl: "*"},
		{name: "utf8_dot_no_lf_yes_cr", pat: ".+", input: "héllo\r🌍\n世界", repl: "X"},
		{name: "utf8_neg_class", pat: "[^a]", input: "aé🌍世b", repl: "_"},
		{name: "utf8_non_digit", pat: `\D+`, input: "12héllo34🌍56世界", repl: "|"},
		{name: "utf8_non_word", pat: `\W+`, input: "abc_123 é🌍世!", repl: "|"},
		{name: "utf8_non_space", pat: `\S+`, input: "  héllo\t🌍\n世界\f\r x", repl: "#"},
		{name: "utf8_space_no_vt", pat: `\s+`, input: "a \t\n\f\r\x0bb", repl: "_"},
		{name: "utf8_class_literals", pat: "[é世]+", input: "héllo 世世界界!", repl: "X"},
		{name: "utf8_greek_range", pat: "[α-ω]+", input: "abc αβγδεω 123", repl: "G"},
		{name: "utf8_emoji_plus", pat: "🌍+", input: "a🌍🌍b🌍c", repl: "!"},

		// Opus #5 syntax edge cases: repeats, bare '{', classes, escapes
		{name: "repeat_exact_3", pat: "a{3}", input: "aa aaa aaaa", repl: "3"},
		{name: "repeat_at_least_2", pat: "a{2,}", input: "a aa aaa aaaa", repl: "2+"},
		{name: "repeat_range_2_4", pat: "a{2,4}", input: "a aa aaa aaaa aaaaa", repl: "R"},
		{name: "repeat_group_2_3", pat: "(ab){2,3}", input: "ab abab ababab abababab", repl: "G"},
		{name: "bare_lbrace_eof", pat: "a{", input: "xa{y", repl: "B"},
		{name: "bare_lbrace_comma_n", pat: "a{,3}", input: "xa{,3}y", repl: "B"},
		{name: "bare_lbrace_alpha", pat: "a{x}", input: "xa{x}y", repl: "B"},
		{name: "bare_lbrace_unclosed", pat: "a{1,2", input: "xa{1,2y", repl: "B"},
		{name: "bare_lbrace_empty", pat: "a{}", input: "xa{}y", repl: "B"},
		{name: "bare_lbrace_leading", pat: "{x}", input: "a{x}b", repl: "B"},
		{name: "bare_lbrace_after_star", pat: "a*{", input: "aa{b{", repl: "B"},
		{name: "bare_lbrace_after_repeat", pat: "a{2}{x}", input: "aa{x}a{x}", repl: "B"},
		{name: "class_rbracket_first", pat: "[]a]+", input: "x]a]a]y", repl: "C"},
		{name: "class_neg_rbracket_first", pat: "[^]a]+", input: "]ab]c", repl: "C"},
		{name: "class_dash_end", pat: "[a-]+", input: "xa-a-y", repl: "C"},
		{name: "class_dash_start", pat: "[-a]+", input: "x-a-ay", repl: "C"},
		{name: "class_dash_range", pat: "[--0]+", input: "x-./01y", repl: "C"},
		{name: "class_double_dash_literal", pat: "[a-b-c]+", input: "xa-b-cz", repl: "C"},
		{name: "class_escaped_dash", pat: `[a\-z]+`, input: "xa-bz", repl: "C"},
		{name: "class_shorthand_then_dash", pat: `[\d-]+`, input: "x12-34y", repl: "C"},
		{name: "class_union_shorthand_complement", pat: `[a\D]+`, input: "01a2b3", repl: "C"},
		{name: "class_neg_shorthand_complement", pat: `[^a\D]+`, input: "01a2b3", repl: "C"},
		{name: "class_range_to_escaped_rbracket", pat: `[A-\]]+`, input: `xAZ[\]y`, repl: "C"},
		{name: "class_literal_lbracket", pat: `[a[b]+`, input: "x[ab]y", repl: "C"},
		{name: "escapes_ws_and_punct", pat: `\n\r\t\.\*\+\?\(\)\[\]\{\}\|\^\$\\\/\-`, input: "\n\r\t.*+?()[]{}|^$\\/-", repl: "OK"},
		{name: "digits_and_words", pat: `\w+-\d+`, input: "foo_1-42 bar-99 !", repl: "$1"},
	}

	var sb strings.Builder
	sb.WriteString(`module app.m3b_std_regex_oracle_test

import std.regex.{
    MAX_PATTERN_LEN,
    MAX_STATES,
    MAX_REPEAT,
    MAX_NESTING,
    Regex,
    Match,
    compile,
    isMatch,
    isFullMatch,
    find,
    findAll,
    replaceAll,
    split
}

fn mustCompile(pat: String) -> Regex {
    match compile(pat) {
        Ok(re) => { return re },
        Err(_) => {
            assert false
            match compile("") {
                Ok(emptyRe) => { return emptyRe },
                Err(_) => {
                    assert false
                    return mustCompile("")
                },
            }
        },
    }
}

@test
fn testRegexConstantsAndGoOracle() {
    assert MAX_PATTERN_LEN == 4096
    assert MAX_STATES == 4096
    assert MAX_REPEAT == 256
    assert MAX_NESTING == 128

`)

	for idx, tc := range cases {
		goRe, err := regexp.Compile(tc.pat)
		if err != nil {
			t.Fatalf("case %s (%q): Go regexp.Compile failed: %v", tc.name, tc.pat, err)
		}
		goFullRe, err := regexp.Compile("^(?:" + tc.pat + ")$")
		if err != nil {
			t.Fatalf("case %s (%q): Go full regexp.Compile failed: %v", tc.name, tc.pat, err)
		}

		wantMatch := goRe.MatchString(tc.input)
		wantFull := goFullRe.MatchString(tc.input)
		wantFind := goRe.FindStringIndex(tc.input)
		wantAll := goRe.FindAllStringIndex(tc.input, -1)
		wantRepl := goRe.ReplaceAllLiteralString(tc.input, tc.repl)
		wantSplit := goRe.Split(tc.input, -1)

		fmt.Fprintf(&sb, "    let re%d = mustCompile(%s)\n", idx, sheerStringLit(tc.pat))
		fmt.Fprintf(&sb, "    let in%d = %s\n", idx, sheerStringLit(tc.input))
		fmt.Fprintf(&sb, "    assert isMatch(re: re%d, input: in%d) == %v\n", idx, idx, wantMatch)
		fmt.Fprintf(&sb, "    assert isFullMatch(re: re%d, input: in%d) == %v\n", idx, idx, wantFull)
		if wantFind == nil {
			fmt.Fprintf(&sb, "    assert find(re: re%d, input: in%d) == None\n", idx, idx)
		} else {
			fmt.Fprintf(&sb, "    assert find(re: re%d, input: in%d) == Some(Match { start: %d, end: %d, text: %s })\n",
				idx, idx, wantFind[0], wantFind[1], sheerStringLit(tc.input[wantFind[0]:wantFind[1]]))
		}
		fmt.Fprintf(&sb, "    let wantAll%d: List<Match> = %s\n", idx, sheerMatchListExpr(tc.input, wantAll))
		fmt.Fprintf(&sb, "    assert findAll(re: re%d, input: in%d) == wantAll%d\n", idx, idx, idx)
		fmt.Fprintf(&sb, "    assert replaceAll(re: re%d, input: in%d, replacement: %s) == %s\n",
			idx, idx, sheerStringLit(tc.repl), sheerStringLit(wantRepl))
		fmt.Fprintf(&sb, "    let wantSplit%d: List<String> = %s\n", idx, sheerStringListExpr(wantSplit))
		fmt.Fprintf(&sb, "    assert split(re: re%d, input: in%d) == wantSplit%d\n", idx, idx, idx)
	}

	sb.WriteString("}\n")

	prog := checkSingleTestProg(t, sb.String(), "domain", true)
	assertDiffTestProgram(t, prog, nil)
}

func TestM3B_Regex_RejectionsAndLimits(t *testing.T) {
	rejectPatterns := []string{
		// Consecutive and lazy quantifiers (Opus #5)
		"a**",
		"a++",
		"a??",
		"a*?",
		"a+?",
		"a*+",
		"a+*",
		"a{2}{3}",
		"a{1,2}?",
		"a*{2}",
		"a?{1}",
		// Invalid character classes
		"[z-a]",
		"[a--z]",
		`[\d-z]`,
		`[a-\d]`,
		`[\w-z]`,
		`[a-\s]`,
		"[[:alpha:]]",
		"[[:digit:]]",
		"[[:]",
		"[",
		"[^",
		"[]",
		"[^]",
		`[a\`,
		// Unsupported letter/digit/trailing escapes (Opus #5)
		`\b`,
		`\B`,
		`\A`,
		`\z`,
		`\Z`,
		`\x41`,
		`\pL`,
		`\PL`,
		`\Q`,
		`\E`,
		`\f`,
		`\v`,
		`\0`,
		`\1`,
		`\9`,
		`\a`,
		`\c`,
		`\g`,
		`\`,
		`[\b]`,
		`[\f]`,
		`[\v]`,
		`[\1]`,
		`[\x41]`,
		// Unsupported group extensions (Opus #5)
		"(?i)a",
		"(?m)a",
		"(?s)a",
		"(?P<name>a)",
		"(?=a)",
		"(?!a)",
		"(?<=a)",
		"(?",
		// Unbalanced groups and dangling quantifiers
		"(abc",
		"abc)",
		")(",
		"*a",
		"+a",
		"?a",
		"(*a)",
		"a|*b",
		"{2}",
		"({2})",
		"a|{2}",
		// Repeat range & MAX_REPEAT (256) violations
		"a{3,2}",
		"a{257}",
		"a{0,257}",
		"a{257,}",
		"a{99999999999999999999}",
		// Opus #2 state-count overflow protection (must return Err without Int32 overflow)
		"(a{256}){256}{256}",
		"((a{256}){256}){256}",
		"(a{0,100}){100}",
		"(a{256}){16}",
		// Opus #2 nesting depth cap (129 > MAX_NESTING=128)
		strings.Repeat("(", 129) + "a" + strings.Repeat(")", 129),
		// Pattern length > MAX_PATTERN_LEN (4096)
		strings.Repeat("a", 4097),
	}

	var sb strings.Builder
	sb.WriteString(`module app.m3b_std_regex_reject_test

import std.regex.{compile, isFullMatch, find}

@test
fn testRegexRejectsInvalidAndOverLimitPatterns() {
`)

	for _, pat := range rejectPatterns {
		fmt.Fprintf(&sb, "    assert compile(%s).isErr()\n", sheerStringLit(pat))
	}

	// Verify exact boundary acceptance: 128 nested parens succeeds, repeat 256 succeeds!
	nest128 := strings.Repeat("(", 128) + "ab" + strings.Repeat(")", 128)
	fmt.Fprintf(&sb, "    match compile(%s) {\n", sheerStringLit(nest128))
	sb.WriteString("        Ok(re) => {\n")
	sb.WriteString("            assert isFullMatch(re: re, input: \"ab\")\n")
	sb.WriteString("            assert find(re: re, input: \"xxabyy\") != None\n")
	sb.WriteString("        },\n")
	sb.WriteString("        Err(_) => { assert false },\n")
	sb.WriteString("    }\n")

	sb.WriteString(`    match compile("a{256}") {
        Ok(re) => {
            assert !isFullMatch(re: re, input: "aaa")
        },
        Err(_) => { assert false },
    }
    match compile("(a{0}){256}") {
        Ok(re) => {
            assert isFullMatch(re: re, input: "")
        },
        Err(_) => { assert false },
    }
}
`)

	prog := checkSingleTestProg(t, sb.String(), "domain", true)
	assertDiffTestProgram(t, prog, nil)
}

func TestM3B_Regex_ReDoSAndDeepEpsilonChain(t *testing.T) {
	// Cross-backend (interp + codegen): ReDoS resistance on 60 'a's!
	t.Run("ReDoS_CrossBackend_60A", func(t *testing.T) {
		a60 := strings.Repeat("a", 60)
		a50 := strings.Repeat("a", 50)
		src := fmt.Sprintf(`module app.m3b_std_regex_redos_diff_test

import std.regex.{compile, isMatch, isFullMatch, find}

@test
fn testReDoSLinearTimeCrossBackend() {
    match compile("(a+)+b") {
        Ok(re) => {
            let noMatch = %s
            let withB = %s
            assert !isMatch(re: re, input: noMatch)
            assert !isFullMatch(re: re, input: noMatch)
            assert find(re: re, input: noMatch) == None
            assert isMatch(re: re, input: withB)
            assert isFullMatch(re: re, input: withB)
            match find(re: re, input: withB) {
                Some(m) => {
                    assert m.start == 0
                    assert m.end == 61
                },
                None => { assert false },
            }
        },
        Err(_) => { assert false },
    }
    match compile("(a|a)+b") {
        Ok(re) => {
            assert !isMatch(re: re, input: %s)
        },
        Err(_) => { assert false },
    }
}
`, sheerStringLit(a60), sheerStringLit(a60+"b"), sheerStringLit(a50))

		prog := checkSingleTestProg(t, src, "domain", true)
		assertDiffTestProgram(t, prog, nil)
	})

	// Codegen-only heavy linear-time & non-recursive explicit-stack proof:
	// 1) (a+)+b against 200 'a's
	// 2) Deep epsilon chain: 650 x "a?" (1301 NFA states > Sheer's 1024-frame stack limit!)
	// 3) Deep alternation chain: 700 branches (1400 NFA states > 1024)
	t.Run("ReDoS200A_And_DeepEpsilonChain_CodegenOnly", func(t *testing.T) {
		a200 := strings.Repeat("a", 200)
		epsChain := strings.Repeat("a?", 650) // 1301 NFA states!
		a650 := strings.Repeat("a", 650)
		a300 := strings.Repeat("a", 300)
		altParts := make([]string, 700)
		for i := 0; i < 699; i++ {
			altParts[i] = "a"
		}
		altParts[699] = "z"
		altChain := strings.Join(altParts, "|") // 1400 NFA states!

		// Sanity-check against Go regexp oracle.
		goEps := regexp.MustCompile(epsChain)
		if !goEps.MatchString("") || goEps.FindString(a650) != a650 || goEps.FindString(a300+"b") != a300 {
			t.Fatalf("Go oracle sanity check failed on deep epsilon chain")
		}

		src := fmt.Sprintf(`module app.m3b_std_regex_stress_codegen_test

import std.regex.{compile, isMatch, isFullMatch, find}

@test
fn testReDoS200AndDeepEpsilonStacks() {
    match compile("(a+)+b") {
        Ok(re) => {
            let s200 = %s
            assert !isMatch(re: re, input: s200)
            assert !isFullMatch(re: re, input: s200)
            assert find(re: re, input: s200) == None
            assert isFullMatch(re: re, input: %s)
        },
        Err(_) => { assert false },
    }

    match compile(%s) {
        Ok(reEps) => {
            assert isFullMatch(re: reEps, input: "")
            assert isFullMatch(re: reEps, input: %s)
            assert !isFullMatch(re: reEps, input: %s)
            match find(re: reEps, input: %s) {
                Some(m) => {
                    assert m.start == 0
                    assert m.end == 300
                },
                None => { assert false },
            }
        },
        Err(_) => { assert false },
    }

    match compile(%s) {
        Ok(reAlt) => {
            assert isFullMatch(re: reAlt, input: "z")
            assert isFullMatch(re: reAlt, input: "a")
            assert !isMatch(re: reAlt, input: "x")
        },
        Err(_) => { assert false },
    }
}
`,
			sheerStringLit(a200),
			sheerStringLit(a200+"b"),
			sheerStringLit(epsChain),
			sheerStringLit(a650),
			sheerStringLit(a300+"b"),
			sheerStringLit(a300+"b"),
			sheerStringLit(altChain),
		)

		prog := checkSingleTestProg(t, src, "domain", true)
		assertCodegenOnlyTestProgram(t, prog)
	})
}
