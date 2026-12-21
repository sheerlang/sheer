package codegen

import (
	"bytes"
	"go/token"
	"strings"
	"testing"
)

func TestMangleInjectivity(t *testing.T) {
	t.Run("ManglePath canonical collisions", func(t *testing.T) {
		pairs := [][2]string{
			{"A._b", "A_.b"},
			{"a.b_c", "a_b.c"},
			{"a.b", "a_0b"},
			{"a_b", "a_1b"},
			{"a.b.c", "a_0b.c"},
			{"a._0", "a_0"},
			{"a_1.b", "a._1b"},
			{"_", "_1"},
			{"a-0", "a-.0"},
			{"a-_b", "a-._b"},
			{"app.order_service", "app_order.service"},
		}
		for _, p := range pairs {
			m1 := ManglePath(p[0])
			m2 := ManglePath(p[1])
			if m1 == m2 {
				t.Fatalf("ManglePath collision: %q and %q both mangled to %q", p[0], p[1], m1)
			}
		}
		if got, want := ManglePath("A._b"), "A_0_1b"; got != want {
			t.Fatalf("ManglePath(%q) = %q, want %q", "A._b", got, want)
		}
		if got, want := ManglePath("A_.b"), "A_1_0b"; got != want {
			t.Fatalf("ManglePath(%q) = %q, want %q", "A_.b", got, want)
		}
	})

	t.Run("MangleIdent pairwise injectivity", func(t *testing.T) {
		idents := []string{
			"", "_", "__", "_0", "_1", "_2", "_x", "_x2d_",
			"a", "a_", "_a", "a_b", "a_0b", "a_1b", "a_2b",
			"a-b", "a-0", "a-1", "a-2", "a-_", "a.b", "a$b", "a b",
			"0", "1", "2", "10", "01",
		}
		seen := make(map[string]string, len(idents))
		for _, id := range idents {
			m := MangleIdent(id)
			if prev, dup := seen[m]; dup {
				t.Fatalf("MangleIdent collision: %q and %q both -> %q", prev, id, m)
			}
			seen[m] = id
		}
	})

	t.Run("MangleFn tuple injectivity", func(t *testing.T) {
		tuples := [][2]string{
			{"a.b", "c"},
			{"a", "b.c"},
			{"a_b", "c"},
			{"a", "b_c"},
			{"a_2b", "c"},
			{"a", "b_2c"},
			{"A._b", "c"},
			{"A_.b", "c"},
			{"a", "b_0c"},
			{"a.b_c", "d"},
			{"a_b.c", "d"},
			{"", "a"},
			{"a", ""},
		}
		seen := make(map[string][2]string, len(tuples))
		for _, tup := range tuples {
			m := MangleFn(tup[0], tup[1])
			if prev, dup := seen[m]; dup {
				t.Fatalf("MangleFn collision: %v and %v both -> %q", prev, tup, m)
			}
			seen[m] = tup
		}
	})

	t.Run("MangleLocal injectivity", func(t *testing.T) {
		pairs := []struct {
			name string
			slot int
		}{
			{"x", 0},
			{"x", 1},
			{"x_20", 1},
			{"x", 201},
			{"x_2", 0},
			{"x", -1},
			{"x_x2d_1", 0},
		}
		seen := make(map[string]string, len(pairs))
		for _, p := range pairs {
			m := MangleLocal(p.name, p.slot)
			desc := p.name + "#" + string(rune('0'+p.slot))
			if prev, dup := seen[m]; dup {
				t.Fatalf("MangleLocal collision: %s and %s both -> %q", prev, desc, m)
			}
			seen[m] = desc
		}
	})

	t.Run("Disjoint namespaces", func(t *testing.T) {
		all := []string{
			MangleStruct("app.core", "Order"),
			MangleEnum("app.core", "Order"),
			MangleTypeWrapper("app.core", "Order"),
			MangleActor("app.core", "Order"),
			MangleEffect("app.core", "Order"),
			MangleIface("app.core", "Order"),
			MangleHandler("app.core", "Order", "app.core", "Order"),
			MangleFn("app.core", "Order"),
			MangleAssocFn("app.core", "Order", "Order"),
			MangleMethod("app.core", "Order", "Order"),
			MangleImplFn("app.core", "Order", "app.core", "Order", "Order"),
			MangleConst("app.core", "Order"),
			MangleField("Order"),
			MangleLocal("Order", 0),
			MangleRowVar("Order"),
			MangleTypeParam("Order"),
			MangleOp("Order"),
			MangleEnumVariant("app.core", "Order", "Order"),
		}
		seen := make(map[string]bool, len(all))
		for _, sym := range all {
			if seen[sym] {
				t.Fatalf("cross-namespace collision on %q", sym)
			}
			seen[sym] = true
			if !token.IsIdentifier(sym) || token.IsKeyword(sym) {
				t.Fatalf("mangled symbol %q is not a valid non-keyword Go identifier", sym)
			}
		}
	})
}

func TestMangleGoKeywordSafety(t *testing.T) {
	keywords := []string{
		"break", "case", "chan", "const", "continue",
		"default", "defer", "else", "fallthrough", "for",
		"func", "go", "goto", "if", "import",
		"interface", "map", "package", "range", "return",
		"select", "struct", "switch", "type", "var",
		"init", "main", "error", "string", "any", "nil", "true", "false", "_",
	}
	for _, kw := range keywords {
		syms := []string{
			MangleStruct("pkg", kw),
			MangleEnum("pkg", kw),
			MangleTypeWrapper("pkg", kw),
			MangleActor("pkg", kw),
			MangleEffect("pkg", kw),
			MangleIface("pkg", kw),
			MangleFn("pkg", kw),
			MangleAssocFn("pkg", kw, kw),
			MangleMethod("pkg", kw, kw),
			MangleConst("pkg", kw),
			MangleField(kw),
			MangleLocal(kw, 0),
			MangleRowVar(kw),
			MangleTypeParam(kw),
			MangleOp(kw),
		}
		for _, sym := range syms {
			if !token.IsIdentifier(sym) {
				t.Fatalf("keyword %q mangled to invalid Go identifier %q", kw, sym)
			}
			if token.IsKeyword(sym) {
				t.Fatalf("keyword %q mangled to Go keyword %q", kw, sym)
			}
		}
	}
}

func TestModuleFileNameSafety(t *testing.T) {
	cases := []string{
		"",
		"app.main",
		"app.order_test",
		"sys.linux",
		"sys.windows",
		"sys.darwin",
		"arch.amd64",
		"arch.arm64",
		"App.Order",
		"app.order",
		"APP.ORDER",
		"...",
		strings.Repeat("very_long_segment.", 10) + "leaf",
	}

	seenLower := make(map[string]string, len(cases))
	forbiddenSuffixes := []string{
		"_test.go",
		"_linux.go",
		"_windows.go",
		"_darwin.go",
		"_amd64.go",
		"_arm64.go",
	}

	for i, modPath := range cases {
		fname := ModuleFileName(i, modPath)
		if !strings.HasSuffix(fname, "_shr.go") {
			t.Fatalf("ModuleFileName(%d, %q) = %q: must end with _shr.go", i, modPath, fname)
		}
		for _, bad := range forbiddenSuffixes {
			if strings.HasSuffix(fname, bad) {
				t.Fatalf("ModuleFileName(%d, %q) = %q: must not end with %q", i, modPath, fname, bad)
			}
		}
		if fname != strings.ToLower(fname) {
			t.Fatalf("ModuleFileName(%d, %q) = %q: must be lowercase ASCII", i, modPath, fname)
		}
		if len(fname) > 80 {
			t.Fatalf("ModuleFileName(%d, %q) = %q: unexpectedly long (%d bytes)", i, modPath, fname, len(fname))
		}
		lower := strings.ToLower(fname)
		if prev, dup := seenLower[lower]; dup {
			t.Fatalf("case-insensitive filename collision: %q and %q both -> %q", prev, modPath, fname)
		}
		seenLower[lower] = modPath
	}
}

func TestGoModContent(t *testing.T) {
	def := GoModContent("")
	wantDef := []byte("module sheer_app\n\ngo 1.24\n")
	if !bytes.Equal(def, wantDef) {
		t.Fatalf("GoModContent(\"\") = %q, want %q", def, wantDef)
	}
	if bytes.Contains(def, []byte("\r")) {
		t.Fatalf("GoModContent must be LF-only")
	}

	custom := GoModContent("  example.com/my_app\r\n")
	wantCustom := []byte("module example.com/my_app\n\ngo 1.24\n")
	if !bytes.Equal(custom, wantCustom) {
		t.Fatalf("GoModContent(custom) = %q, want %q", custom, wantCustom)
	}
}
