package spec

import (
	"cmp"
	"fmt"
	"slices"
	"strings"
)

// RenderMarkdown renders g into a deterministic, protocol-neutral, LF-only
// Markdown API and specification document. Unlayered packages render modules
// sorted by path under "## Modules"; layered packages render layers in
// canonical topological order followed by unclassified test modules.
func RenderMarkdown(g *SpecGraph) string {
	if g == nil {
		return ""
	}

	var b strings.Builder

	title := "Sheer Specification"
	if g.Package.Name != "" {
		title = fmt.Sprintf("%s Specification", g.Package.Name)
	}
	b.WriteString("# ")
	b.WriteString(title)
	b.WriteByte('\n')

	if g.Package.Version != "" || g.Package.Edition != "" {
		b.WriteByte('\n')
		var meta []string
		if g.Package.Version != "" {
			meta = append(meta, fmt.Sprintf("Version: `%s`", g.Package.Version))
		}
		if g.Package.Edition != "" {
			meta = append(meta, fmt.Sprintf("Edition: `%s`", g.Package.Edition))
		}
		meta = append(meta, fmt.Sprintf("Schema: `%s`", g.Schema))
		b.WriteString(strings.Join(meta, " | "))
		b.WriteByte('\n')
	}

	if !g.Package.Layered || len(g.Package.Layers) == 0 {
		if len(g.Modules) > 0 {
			mods := slices.Clone(g.Modules)
			slices.SortFunc(mods, func(a, b ModuleSpec) int {
				return cmp.Compare(a.Path, b.Path)
			})
			b.WriteString("\n## Modules\n")
			for _, m := range mods {
				renderModuleMarkdown(&b, m)
			}
		}
	} else {
		rendered := make([]bool, len(g.Modules))
		for _, layer := range g.Package.Layers {
			var mods []ModuleSpec
			for i, m := range g.Modules {
				if m.Layer == layer.Name {
					mods = append(mods, m)
					rendered[i] = true
				}
			}
			if len(mods) == 0 {
				continue
			}
			slices.SortFunc(mods, func(a, b ModuleSpec) int {
				return cmp.Compare(a.Path, b.Path)
			})
			b.WriteString("\n## Layer: `")
			b.WriteString(layer.Name)
			b.WriteString("`\n")
			for _, m := range mods {
				renderModuleMarkdown(&b, m)
			}
		}

		var extraLayerNames []string
		extraLayerSeen := make(map[string]bool)
		var testMods []ModuleSpec
		var unlayeredMods []ModuleSpec
		for i, m := range g.Modules {
			if rendered[i] {
				continue
			}
			if m.Layer != "" {
				if !extraLayerSeen[m.Layer] {
					extraLayerSeen[m.Layer] = true
					extraLayerNames = append(extraLayerNames, m.Layer)
				}
				continue
			}
			if strings.HasSuffix(m.File, "_test.sheer") {
				testMods = append(testMods, m)
			} else {
				unlayeredMods = append(unlayeredMods, m)
			}
		}

		slices.Sort(extraLayerNames)
		for _, layerName := range extraLayerNames {
			var mods []ModuleSpec
			for i, m := range g.Modules {
				if !rendered[i] && m.Layer == layerName {
					mods = append(mods, m)
					rendered[i] = true
				}
			}
			if len(mods) == 0 {
				continue
			}
			slices.SortFunc(mods, func(a, b ModuleSpec) int {
				return cmp.Compare(a.Path, b.Path)
			})
			b.WriteString("\n## Layer: `")
			b.WriteString(layerName)
			b.WriteString("`\n")
			for _, m := range mods {
				renderModuleMarkdown(&b, m)
			}
		}

		if len(testMods) > 0 {
			slices.SortFunc(testMods, func(a, b ModuleSpec) int {
				return cmp.Compare(a.Path, b.Path)
			})
			b.WriteString("\n## Test Modules\n")
			for _, m := range testMods {
				renderModuleMarkdown(&b, m)
			}
		}

		if len(unlayeredMods) > 0 {
			slices.SortFunc(unlayeredMods, func(a, b ModuleSpec) int {
				return cmp.Compare(a.Path, b.Path)
			})
			b.WriteString("\n## Modules\n")
			for _, m := range unlayeredMods {
				renderModuleMarkdown(&b, m)
			}
		}
	}

	// Render effect & wiring graph as a deterministic Mermaid diagram when present.
	if len(g.EffectGraph.CallEdges) > 0 || len(g.EffectGraph.WiringEdges) > 0 {
		renderEffectGraphMarkdown(&b, g.EffectGraph)
	}

	out := normalizeLF(b.String())
	if !strings.HasSuffix(out, "\n") {
		out += "\n"
	}
	return out
}

func renderModuleMarkdown(b *strings.Builder, m ModuleSpec) {
	b.WriteString("\n### Module `")
	b.WriteString(m.Path)
	b.WriteString("`\n")
	if m.File != "" {
		b.WriteString("\nSource: `")
		b.WriteString(m.File)
		b.WriteString("`\n")
	}
	writeDocWhyMarkdown(b, m.Doc, m.Why)

	if len(m.Types) > 0 {
		b.WriteString("\n#### Types\n")
		for _, t := range m.Types {
			renderTypeMarkdown(b, t)
		}
	}

	if len(m.Consts) > 0 {
		b.WriteString("\n#### Constants\n")
		for _, c := range m.Consts {
			b.WriteString("\n- `pub const ")
			b.WriteString(c.Name)
			b.WriteString(": ")
			b.WriteString(c.Type)
			b.WriteString(" = ")
			b.WriteString(c.Value)
			b.WriteByte('`')
			if c.Redacted {
				b.WriteString(" *(redacted)*")
			}
			b.WriteByte('\n')
			writeDocWhyMarkdown(b, c.Doc, c.Why)
		}
	}

	if len(m.Interfaces) > 0 {
		b.WriteString("\n#### Interfaces\n")
		for _, iface := range m.Interfaces {
			b.WriteString("\n##### `interface ")
			b.WriteString(iface.Name)
			b.WriteString(formatTypeParamSpecs(iface.TypeParams))
			b.WriteString("`\n")
			writeDocWhyMarkdown(b, iface.Doc, iface.Why)
			for _, fn := range iface.Methods {
				renderFnMarkdown(b, fn, "######")
			}
		}
	}

	if len(m.Effects) > 0 {
		b.WriteString("\n#### Effects\n")
		for _, eff := range m.Effects {
			b.WriteString("\n##### `effect ")
			b.WriteString(eff.Name)
			b.WriteByte('`')
			if eff.Sealed {
				b.WriteString(" `@sealed`")
			}
			b.WriteByte('\n')
			writeDocWhyMarkdown(b, eff.Doc, eff.Why)
			for _, op := range eff.Ops {
				renderFnMarkdown(b, op, "######")
			}
		}
	}

	if len(m.Actors) > 0 {
		b.WriteString("\n#### Actors\n")
		for _, act := range m.Actors {
			renderActorMarkdown(b, act)
		}
	}

	if len(m.Functions) > 0 {
		b.WriteString("\n#### Functions\n")
		for _, fn := range m.Functions {
			renderFnMarkdown(b, fn, "#####")
		}
	}

	if len(m.Impls) > 0 {
		b.WriteString("\n#### Implementations\n\n")
		for _, imp := range m.Impls {
			b.WriteString("- `impl ")
			b.WriteString(imp.Target)
			b.WriteString(" for ")
			b.WriteString(imp.ForType)
			if len(imp.BackgroundEffects) > 0 {
				b.WriteString(" effects { ")
				b.WriteString(strings.Join(imp.BackgroundEffects, ", "))
				b.WriteString(" }")
			}
			b.WriteByte('`')
			if len(imp.Methods) > 0 {
				b.WriteString(" — methods: `")
				b.WriteString(strings.Join(imp.Methods, "`, `"))
				b.WriteByte('`')
			}
			b.WriteByte('\n')
			for _, ms := range imp.MethodSpecs {
				if len(ms.Requires) > 0 || len(ms.Ensures) > 0 {
					renderFnMarkdown(b, ms, "#####")
				}
			}
		}
	}
}

func renderTypeMarkdown(b *strings.Builder, t TypeSpec) {
	b.WriteString("\n##### `")
	b.WriteString(t.Kind)
	b.WriteByte(' ')
	b.WriteString(t.Name)
	b.WriteString(formatTypeParamSpecs(t.TypeParams))
	b.WriteByte('`')
	if t.Sensitive {
		b.WriteString(" `@sensitive`")
	}
	if t.Redacted {
		b.WriteString(" *(redacted)*")
	}
	b.WriteByte('\n')
	writeDocWhyMarkdown(b, t.Doc, t.Why)

	switch t.Kind {
	case "struct":
		if t.Redacted {
			b.WriteString("\nFields: `")
			b.WriteString(RedactedSensitiveExpr)
			b.WriteString("`\n")
		} else if len(t.Fields) > 0 {
			b.WriteString("\n| Field | Type | Description |\n|---|---|---|\n")
			for _, f := range t.Fields {
				b.WriteString("| `")
				b.WriteString(f.Name)
				b.WriteString("` | `")
				b.WriteString(escapeMarkdownCell(f.Type))
				b.WriteString("` | ")
				b.WriteString(escapeMarkdownCell(f.Doc))
				b.WriteString(" |\n")
			}
		}

	case "enum":
		if t.Redacted {
			b.WriteString("\nVariants: `")
			b.WriteString(RedactedSensitiveExpr)
			b.WriteString("`\n")
		} else if len(t.Variants) > 0 {
			b.WriteByte('\n')
			for _, v := range t.Variants {
				b.WriteString("- `")
				b.WriteString(v.Name)
				if len(v.Payload) > 0 {
					b.WriteByte('(')
					b.WriteString(strings.Join(v.Payload, ", "))
					b.WriteByte(')')
				}
				b.WriteByte('`')
				if v.Doc != "" {
					b.WriteString(": ")
					b.WriteString(v.Doc)
				}
				b.WriteByte('\n')
			}
		}

	case "type":
		if t.InnerType != "" {
			b.WriteString("\nInner type: `")
			b.WriteString(t.InnerType)
			b.WriteString("`\n")
		}
		if t.Where != nil {
			b.WriteString("\n```sheer\nwhere ")
			b.WriteString(t.Where.Expr)
			b.WriteString("\n```\n")
		}
	}

	for _, m := range t.Methods {
		renderFnMarkdown(b, m, "######")
	}
}

func renderActorMarkdown(b *strings.Builder, act ActorSpec) {
	b.WriteString("\n##### `actor ")
	b.WriteString(act.Name)
	b.WriteString(formatTypeParamSpecs(act.TypeParams))
	b.WriteByte('(')
	b.WriteString(formatParamSpecs(act.CtorParams))
	b.WriteString(")`\n")
	writeDocWhyMarkdown(b, act.Doc, act.Why)

	if len(act.CtorRequires) > 0 {
		b.WriteString("\n```sheer\n")
		for _, c := range act.CtorRequires {
			b.WriteString("requires ")
			b.WriteString(c.Expr)
			b.WriteByte('\n')
		}
		b.WriteString("```\n")
	}

	if len(act.States) > 0 {
		b.WriteString("\nState fields:\n")
		for _, st := range act.States {
			b.WriteString("- `")
			b.WriteString(st.Name)
			b.WriteString(": ")
			b.WriteString(st.Type)
			b.WriteByte('`')
			if st.Redacted {
				b.WriteString(" *(redacted)*")
			}
			b.WriteByte('\n')
		}
	}

	if len(act.Invariants) > 0 {
		b.WriteString("\n```sheer\n")
		for _, inv := range act.Invariants {
			b.WriteString("invariant ")
			b.WriteString(inv.Expr)
			b.WriteByte('\n')
		}
		b.WriteString("```\n")
	}

	for _, m := range act.Methods {
		renderFnMarkdown(b, m, "######")
	}
}

func renderFnMarkdown(b *strings.Builder, fn FunctionSpec, heading string) {
	b.WriteByte('\n')
	b.WriteString(heading)
	b.WriteString(" `")
	b.WriteString(formatFnSignature(fn))
	b.WriteByte('`')
	if fn.Exclusive {
		b.WriteString(" `@exclusive`")
	}
	if fn.Idempotent {
		b.WriteString(" `@idempotent`")
	}
	b.WriteByte('\n')

	writeDocWhyMarkdown(b, fn.Doc, fn.Why)

	if len(fn.Requires) > 0 || len(fn.Ensures) > 0 {
		b.WriteString("\n```sheer\n")
		for _, r := range fn.Requires {
			b.WriteString("requires ")
			b.WriteString(r.Expr)
			b.WriteByte('\n')
		}
		for _, e := range fn.Ensures {
			b.WriteString("ensures ")
			b.WriteString(e.Expr)
			b.WriteByte('\n')
		}
		b.WriteString("```\n")
	}
}

func renderEffectGraphMarkdown(b *strings.Builder, eg EffectGraphSpec) {
	b.WriteString("\n## Effect & Wiring Graph\n\n```mermaid\nflowchart LR\n")

	nodeIDs := make(map[string]string)
	nextID := 0
	idFor := func(label string) string {
		if id, ok := nodeIDs[label]; ok {
			return id
		}
		id := fmt.Sprintf("N%d", nextID)
		nextID++
		nodeIDs[label] = id
		return id
	}

	for _, e := range eg.CallEdges {
		srcLabel := e.FromModule + "." + e.FromCallable
		dstLabel := e.Effect
		srcID := idFor(srcLabel)
		dstID := idFor(dstLabel)
		b.WriteString(fmt.Sprintf("    %s[%q] --> %s[%q]\n", srcID, srcLabel, dstID, dstLabel))
	}

	for _, w := range eg.WiringEdges {
		srcLabel := w.Module + "." + w.CallerFn
		dstLabel := w.HandlerType
		srcID := idFor(srcLabel)
		dstID := idFor(dstLabel)
		b.WriteString(fmt.Sprintf("    %s[%q] -. %q .-> %s[%q]\n", srcID, srcLabel, "with "+w.Effect, dstID, dstLabel))
	}

	b.WriteString("```\n")
}

func writeDocWhyMarkdown(b *strings.Builder, doc, why string) {
	if doc != "" {
		b.WriteByte('\n')
		b.WriteString(doc)
		b.WriteByte('\n')
	}
	if why != "" {
		b.WriteString("\n> **Why:** ")
		b.WriteString(strings.ReplaceAll(why, "\n", "\n> "))
		b.WriteByte('\n')
	}
}

func formatFnSignature(fn FunctionSpec) string {
	var b strings.Builder
	b.WriteString("fn ")
	if fn.ReceiverType != "" && !fn.HasSelf {
		b.WriteString(fn.ReceiverType)
		b.WriteByte('.')
	}
	b.WriteString(fn.Name)
	b.WriteString(formatTypeParamSpecs(fn.TypeParams))
	b.WriteByte('(')
	b.WriteString(formatParamSpecs(fn.Params))
	b.WriteByte(')')
	if fn.Return != "" && fn.Return != "Unit" {
		b.WriteString(" -> ")
		b.WriteString(fn.Return)
	}
	if len(fn.Effects) > 0 {
		b.WriteString(" effects { ")
		b.WriteString(strings.Join(fn.Effects, ", "))
		b.WriteString(" }")
	}
	return b.String()
}

func formatTypeParamSpecs(tps []TypeParamSpec) string {
	if len(tps) == 0 {
		return ""
	}
	var parts []string
	for _, tp := range tps {
		if tp.IsEffectRow {
			parts = append(parts, "effects "+tp.Name)
		} else if len(tp.Bounds) > 0 {
			parts = append(parts, tp.Name+": "+strings.Join(tp.Bounds, " + "))
		} else {
			parts = append(parts, tp.Name)
		}
	}
	return "<" + strings.Join(parts, ", ") + ">"
}

func formatParamSpecs(params []ParamSpec) string {
	if len(params) == 0 {
		return ""
	}
	var parts []string
	for _, p := range params {
		var sb strings.Builder
		if p.Mutable {
			sb.WriteString("mut ")
		}
		if p.IsSelf {
			sb.WriteString("self")
		} else {
			sb.WriteString(p.Name)
		}
		if p.Type != "" {
			sb.WriteString(": ")
			sb.WriteString(p.Type)
		}
		parts = append(parts, sb.String())
	}
	return strings.Join(parts, ", ")
}

func escapeMarkdownCell(s string) string {
	s = strings.ReplaceAll(s, "\n", " ")
	s = strings.ReplaceAll(s, "|", "\\|")
	return s
}
