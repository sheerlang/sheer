package cst

import "fmt"

// Parse lexes and parses a Sheer source file into a CST/AST File and a
// deterministically sorted list of lexical and syntax diagnostics.
func Parse(filename, src string) (*File, []Diagnostic) {
	tokens, lexDiags := Lex(filename, src)
	p := &parser{
		file:   filename,
		tokens: tokens,
	}
	file := p.parseFile()

	diags := make([]Diagnostic, 0, len(lexDiags)+len(p.diags))
	diags = append(diags, lexDiags...)
	diags = append(diags, p.diags...)
	SortDiagnostics(diags)
	return file, diags
}

type fnParseMode int

const (
	fnModeTopLevel fnParseMode = iota
	fnModeMethod
	fnModeImplMethod
	fnModeSigOnly
)

const maxParseDepth = 256

type parser struct {
	file               string
	tokens             []Token
	pos                int
	diags              []Diagnostic
	inQuantifierDomain bool
	inMatchArm         bool
	delimDepth         int
	depth              int
	depthExceeded      bool
}

func (p *parser) enterDepth() bool {
	if p.depth >= maxParseDepth {
		if !p.depthExceeded {
			p.depthExceeded = true
			p.errorf("SHR-PARSE-DEPTH-001", p.cur().Span, "maximum nesting depth (%d) exceeded", maxParseDepth)
			// Fast-forward to EOF to unwind cleanly without cascading errors or stalls.
			p.pos = len(p.tokens) - 1
		}
		return false
	}
	p.depth++
	return true
}

func (p *parser) leaveDepth() {
	p.depth--
}

// peekCont returns the current token when it is not a newline, or when inside
// delimiters (delimDepth > 0) returns the next non-newline token along with
// skippedNL=true so callers can decide whether to consume the newlines.
func (p *parser) peekCont() (Token, bool) {
	if p.cur().Kind != TokNewline {
		return p.cur(), false
	}
	if p.delimDepth > 0 {
		return p.peekNonNL(0), true
	}
	return p.cur(), false
}

// consumeGtOrSplitGe consumes `>`, or splits `>=` in-place into `>` + `=` so
// generic types immediately followed by `=` (e.g. `const X: List<Int32>= []`)
// parse cleanly.
func (p *parser) consumeGtOrSplitGe() (Token, bool) {
	tok := p.cur()
	if tok.Kind == TokGt {
		p.advance()
		return tok, true
	}
	if tok.Kind == TokGe {
		gtEnd := Pos{
			Offset: tok.Span.Start.Offset + 1,
			Line:   tok.Span.Start.Line,
			Column: tok.Span.Start.Column + 1,
		}
		gtTok := Token{
			Kind:    TokGt,
			Literal: ">",
			Span:    Span{Start: tok.Span.Start, End: gtEnd},
		}
		eqTok := Token{
			Kind:    TokAssign,
			Literal: "=",
			Span:    Span{Start: gtEnd, End: tok.Span.End},
		}
		p.tokens = append(p.tokens, Token{})
		copy(p.tokens[p.pos+2:], p.tokens[p.pos+1:])
		p.tokens[p.pos] = gtTok
		p.tokens[p.pos+1] = eqTok
		p.advance()
		return gtTok, true
	}
	return p.expect(TokGt)
}

func (p *parser) expectTopLevelSep() {
	if p.depthExceeded {
		return
	}
	if p.cur().Kind == TokSemicolon {
		p.consumeStraySemicolons()
		return
	}
	if p.cur().Kind != TokNewline && p.cur().Kind != TokEOF {
		p.errorf("SHR-PARSE-SYNTAX-001", p.cur().Span, "expected newline after top-level declaration, got %s", formatToken(p.cur()))
	}
}

func (p *parser) cur() Token {
	if p.pos >= len(p.tokens) {
		return p.tokens[len(p.tokens)-1]
	}
	return p.tokens[p.pos]
}

func (p *parser) peek(delta int) Token {
	idx := p.pos + delta
	if idx < 0 {
		return p.tokens[0]
	}
	if idx >= len(p.tokens) {
		return p.tokens[len(p.tokens)-1]
	}
	return p.tokens[idx]
}

// peekNonNL returns the n-th (0-indexed) non-newline token at or after p.pos.
func (p *parser) peekNonNL(n int) Token {
	i := p.pos
	seen := 0
	for i < len(p.tokens) {
		if p.tokens[i].Kind != TokNewline {
			if seen == n {
				return p.tokens[i]
			}
			seen++
		}
		i++
	}
	return p.tokens[len(p.tokens)-1]
}

func (p *parser) advance() Token {
	tok := p.cur()
	if p.pos < len(p.tokens)-1 {
		p.pos++
	}
	return tok
}

func (p *parser) skipNewlines() int {
	count := 0
	for p.cur().Kind == TokNewline {
		p.advance()
		count++
	}
	return count
}

func (p *parser) errorf(code string, span Span, format string, args ...any) {
	p.diags = append(p.diags, Diagnostic{
		Code:     code,
		Severity: SeverityError,
		File:     p.file,
		Span:     span,
		Message:  fmt.Sprintf(format, args...),
	})
}

func (p *parser) expect(kind TokenKind) (Token, bool) {
	tok := p.cur()
	if tok.Kind == kind {
		p.advance()
		return tok, true
	}
	p.errorf("SHR-PARSE-SYNTAX-001", tok.Span, "expected %s, got %s", kind.String(), formatToken(tok))
	return tok, false
}

func (p *parser) expectContextual(word string) (Token, bool) {
	tok := p.cur()
	if tok.IsContextual(word) {
		p.advance()
		return tok, true
	}
	p.errorf("SHR-PARSE-SYNTAX-001", tok.Span, "expected `%s`, got %s", word, formatToken(tok))
	return tok, false
}

func (p *parser) checkForbiddenMemberName(tok Token, kindDesc string) {
	if tok.Kind == TokIdent && IsForbiddenMemberName(tok.Literal) {
		p.errorf(
			"SHR-PARSE-MEMBER-001",
			tok.Span,
			"%s name %q is forbidden because `.%s` is reserved",
			kindDesc,
			tok.Literal,
			tok.Literal,
		)
	}
}

func (p *parser) consumeStraySemicolons() {
	for p.cur().Kind == TokSemicolon {
		tok := p.advance()
		p.errorf("SHR-PARSE-SEMI-001", tok.Span, "semicolons are not used in Sheer; use newlines to terminate statements")
	}
}

func formatToken(tok Token) string {
	switch tok.Kind {
	case TokEOF:
		return "end of file"
	case TokNewline:
		return "newline"
	case TokIdent, TokInt, TokFloat, TokString, TokMultilineString, TokAttr, TokIllegal:
		return fmt.Sprintf("%s (%q)", tok.Kind.String(), tok.Literal)
	default:
		return fmt.Sprintf("`%s`", tok.Kind.String())
	}
}

func mergeNodeSpan(base Span, node Node) Span {
	if node == nil {
		return base
	}
	return base.Merge(node.NodeSpan())
}

// -----------------------------------------------------------------------------
// File, Attributes, Module, Imports
// -----------------------------------------------------------------------------

func (p *parser) parseFile() *File {
	file := &File{
		Path: p.file,
		Span: Span{
			Start: p.tokens[0].Span.Start,
			End:   p.tokens[len(p.tokens)-1].Span.End,
		},
	}

	p.skipNewlines()
	p.consumeStraySemicolons()
	p.skipNewlines()

	leadingAttrs := p.parseAttrs()

	var pendingAttrs []*Attr
	if p.cur().IsContextual("module") {
		file.Module = p.parseModuleDecl(leadingAttrs)
		p.expectTopLevelSep()
	} else {
		p.errorf("SHR-PARSE-SYNTAX-001", p.cur().Span, "expected `module` declaration at start of file, got %s", formatToken(p.cur()))
		pendingAttrs = leadingAttrs
	}

	// Parse zero or more import declarations.
	for {
		p.skipNewlines()
		p.consumeStraySemicolons()
		p.skipNewlines()
		if !p.cur().IsContextual("import") {
			break
		}
		imp := p.parseImportDecl()
		if imp != nil {
			file.Imports = append(file.Imports, imp)
		}
		p.expectTopLevelSep()
	}

	// Parse zero or more top-level declarations.
	for {
		p.skipNewlines()
		p.consumeStraySemicolons()
		p.skipNewlines()
		if p.cur().Kind == TokEOF || p.depthExceeded {
			break
		}

		startPos := p.pos
		var attrs []*Attr
		if len(pendingAttrs) > 0 {
			attrs = pendingAttrs
			pendingAttrs = nil
		}
		moreAttrs := p.parseAttrs()
		if len(moreAttrs) > 0 {
			attrs = append(attrs, moreAttrs...)
		}

		if p.cur().Kind == TokEOF {
			if len(attrs) > 0 {
				p.errorf("SHR-PARSE-SYNTAX-001", p.cur().Span, "expected declaration after attribute, got end of file")
			}
			break
		}

		decl := p.parseDecl(attrs)
		if decl != nil {
			file.Decls = append(file.Decls, decl)
			p.expectTopLevelSep()
		} else {
			p.consumeStraySemicolons()
		}

		if p.pos == startPos {
			p.advance()
		}
	}

	return file
}

func (p *parser) parseAttrs() []*Attr {
	var attrs []*Attr
	for {
		p.skipNewlines()
		if p.cur().Kind != TokAttr {
			break
		}
		tok := p.advance()
		attr := &Attr{
			Name: tok.AttrName(),
			Span: tok.Span,
		}
		if p.cur().Kind == TokLParen {
			attr.HasParens = true
			p.advance() // '('
			p.delimDepth++
			prevQuant := p.inQuantifierDomain
			p.inQuantifierDomain = false
			for {
				p.skipNewlines()
				if p.cur().Kind == TokRParen || p.cur().Kind == TokEOF {
					break
				}
				startPos := p.pos
				arg := p.parseExpr(true)
				if arg != nil {
					attr.Args = append(attr.Args, arg)
				}
				p.skipNewlines()
				if p.cur().Kind == TokComma {
					p.advance()
					continue
				}
				if p.cur().Kind == TokRParen || p.cur().Kind == TokEOF {
					break
				}
				p.errorf("SHR-PARSE-SYNTAX-001", p.cur().Span, "expected `,` or `)` in attribute arguments, got %s", formatToken(p.cur()))
				if p.pos == startPos {
					p.advance()
				}
				p.recoverUntil(TokComma, TokRParen)
				if p.cur().Kind == TokComma {
					p.advance()
					continue
				}
				break
			}
			p.inQuantifierDomain = prevQuant
			p.delimDepth--
			if !p.depthExceeded {
				if rp, ok := p.expect(TokRParen); ok {
					attr.Span = attr.Span.Merge(rp.Span)
				}
			}
		}
		attrs = append(attrs, attr)
	}
	return attrs
}

func (p *parser) parseModuleDecl(attrs []*Attr) *ModuleDecl {
	kw, _ := p.expectContextual("module")
	span := kw.Span
	if len(attrs) > 0 {
		span = attrs[0].Span.Merge(span)
	}

	var path []string
	seg, ok := p.expect(TokIdent)
	if ok {
		path = append(path, seg.Literal)
		span = span.Merge(seg.Span)
	}
	for p.cur().Kind == TokDot {
		p.advance()
		nextSeg, ok := p.expect(TokIdent)
		if !ok {
			break
		}
		path = append(path, nextSeg.Literal)
		span = span.Merge(nextSeg.Span)
	}

	return &ModuleDecl{
		Attrs: attrs,
		Path:  path,
		Span:  span,
	}
}

func (p *parser) parseImportDecl() *ImportDecl {
	kw, _ := p.expectContextual("import")
	decl := &ImportDecl{
		Span: kw.Span,
	}

	seg, ok := p.expect(TokIdent)
	if !ok {
		p.recoverToNextLine()
		return decl
	}
	decl.Path = append(decl.Path, seg.Literal)
	decl.Span = decl.Span.Merge(seg.Span)

	for p.cur().Kind == TokDot {
		p.advance()
		if p.cur().Kind == TokLBrace {
			p.advance() // '{'
			p.delimDepth++
			decl.Items = make([]*ImportItem, 0)
			for {
				p.skipNewlines()
				if p.cur().Kind == TokRBrace || p.cur().Kind == TokEOF {
					break
				}
				startPos := p.pos
				nameTok, ok := p.expect(TokIdent)
				if !ok {
					if p.pos == startPos {
						p.advance()
					}
					p.recoverUntil(TokComma, TokRBrace)
					if p.cur().Kind == TokComma {
						p.advance()
						continue
					}
					break
				}
				item := &ImportItem{
					Name: nameTok.Literal,
					Span: nameTok.Span,
				}
				if p.cur().IsContextual("as") {
					p.advance()
					if aliasTok, ok := p.expect(TokIdent); ok {
						item.Alias = aliasTok.Literal
						item.Span = item.Span.Merge(aliasTok.Span)
					}
				}
				decl.Items = append(decl.Items, item)
				p.skipNewlines()
				if p.cur().Kind == TokComma {
					p.advance()
					continue
				}
				if p.cur().Kind == TokRBrace || p.cur().Kind == TokEOF {
					break
				}
				p.errorf("SHR-PARSE-SYNTAX-001", p.cur().Span, "expected `,` or `}` in import list, got %s", formatToken(p.cur()))
				p.recoverUntil(TokComma, TokRBrace)
				if p.cur().Kind == TokComma {
					p.advance()
					continue
				}
				break
			}
			p.delimDepth--
			if rb, ok := p.expect(TokRBrace); ok {
				decl.Span = decl.Span.Merge(rb.Span)
			}
			return decl
		}

		nextSeg, ok := p.expect(TokIdent)
		if !ok {
			break
		}
		decl.Path = append(decl.Path, nextSeg.Literal)
		decl.Span = decl.Span.Merge(nextSeg.Span)
	}

	if decl.Items == nil && p.cur().IsContextual("as") {
		p.advance()
		if aliasTok, ok := p.expect(TokIdent); ok {
			decl.Alias = aliasTok.Literal
			decl.Span = decl.Span.Merge(aliasTok.Span)
		}
	}

	return decl
}

// -----------------------------------------------------------------------------
// Top-Level Declarations
// -----------------------------------------------------------------------------

func (p *parser) parseDecl(attrs []*Attr) Decl {
	startSpan := p.cur().Span
	if len(attrs) > 0 {
		startSpan = attrs[0].Span
	}

	pub := false
	if p.cur().IsContextual("pub") {
		pubTok := p.advance()
		if len(attrs) == 0 {
			startSpan = pubTok.Span
		}
		pub = true
	}

	tok := p.cur()
	switch {
	case tok.Kind == TokFn:
		return p.parseFnDecl(attrs, pub, startSpan, fnModeTopLevel)
	case tok.IsContextual("struct"):
		return p.parseStructDecl(attrs, pub, startSpan)
	case tok.IsContextual("enum"):
		return p.parseEnumDecl(attrs, pub, startSpan)
	case tok.IsContextual("type"):
		return p.parseTypeDecl(attrs, pub, startSpan)
	case tok.IsContextual("const"):
		return p.parseConstDecl(attrs, pub, startSpan)
	case tok.IsContextual("effect"):
		return p.parseEffectDecl(attrs, pub, startSpan)
	case tok.IsContextual("interface"):
		return p.parseInterfaceDecl(attrs, pub, startSpan)
	case tok.IsContextual("impl"):
		return p.parseImplDecl(attrs, pub, startSpan)
	case tok.IsContextual("actor"):
		return p.parseActorDecl(attrs, pub, startSpan)
	default:
		p.errorf("SHR-PARSE-SYNTAX-001", tok.Span, "expected top-level declaration, got %s", formatToken(tok))
		p.recoverToNextLine()
		return nil
	}
}

func (p *parser) parseStructDecl(attrs []*Attr, pub bool, startSpan Span) *StructDecl {
	kw, _ := p.expectContextual("struct")
	decl := &StructDecl{
		Attrs: attrs,
		Pub:   pub,
		Span:  startSpan.Merge(kw.Span),
	}

	if nameTok, ok := p.expect(TokIdent); ok {
		decl.Name = nameTok.Literal
		decl.Span = decl.Span.Merge(nameTok.Span)
	}
	if p.cur().Kind == TokLt {
		tps, tpSpan := p.parseTypeParams()
		decl.TypeParams = tps
		decl.Span = decl.Span.Merge(tpSpan)
	}

	p.skipNewlines()
	if _, ok := p.expect(TokLBrace); !ok {
		return decl
	}
	p.delimDepth++

	for {
		p.skipNewlines()
		p.consumeStraySemicolons()
		p.skipNewlines()
		if p.cur().Kind == TokRBrace || p.cur().Kind == TokEOF {
			break
		}

		startPos := p.pos
		fAttrs := p.parseAttrs()
		fStart := p.cur().Span
		if len(fAttrs) > 0 {
			fStart = fAttrs[0].Span
		}

		fPub := false
		if p.cur().IsContextual("pub") && p.peekNonNL(1).Kind != TokColon {
			pubTok := p.advance()
			if len(fAttrs) == 0 {
				fStart = pubTok.Span
			}
			fPub = true
		}

		nameTok, ok := p.expect(TokIdent)
		if !ok {
			if p.pos == startPos {
				p.advance()
			}
			p.recoverUntil(TokComma, TokRBrace, TokNewline)
			if p.cur().Kind == TokComma {
				p.advance()
			}
			continue
		}
		p.checkForbiddenMemberName(nameTok, "field")

		field := &FieldDecl{
			Attrs: fAttrs,
			Pub:   fPub,
			Name:  nameTok.Literal,
			Span:  fStart.Merge(nameTok.Span),
		}

		if _, ok := p.expect(TokColon); ok {
			p.skipNewlines()
			field.Type = p.parseTypeExpr()
			field.Span = mergeNodeSpan(field.Span, field.Type)
		}
		decl.Fields = append(decl.Fields, field)

		p.skipNewlines()
		if p.cur().Kind == TokComma {
			p.advance()
			continue
		}
		if p.cur().Kind == TokRBrace || p.cur().Kind == TokEOF {
			break
		}
		if p.cur().Kind == TokSemicolon {
			p.consumeStraySemicolons()
			continue
		}
		p.errorf("SHR-PARSE-SYNTAX-001", p.cur().Span, "expected `,` or `}` after struct field, got %s", formatToken(p.cur()))
	}

	p.delimDepth--
	if !p.depthExceeded {
		if rb, ok := p.expect(TokRBrace); ok {
			decl.Span = decl.Span.Merge(rb.Span)
		}
	}
	return decl
}

func (p *parser) parseEnumDecl(attrs []*Attr, pub bool, startSpan Span) *EnumDecl {
	kw, _ := p.expectContextual("enum")
	decl := &EnumDecl{
		Attrs: attrs,
		Pub:   pub,
		Span:  startSpan.Merge(kw.Span),
	}

	if nameTok, ok := p.expect(TokIdent); ok {
		decl.Name = nameTok.Literal
		decl.Span = decl.Span.Merge(nameTok.Span)
	}
	if p.cur().Kind == TokLt {
		tps, tpSpan := p.parseTypeParams()
		decl.TypeParams = tps
		decl.Span = decl.Span.Merge(tpSpan)
	}

	p.skipNewlines()
	if _, ok := p.expect(TokLBrace); !ok {
		return decl
	}
	p.delimDepth++

	for {
		p.skipNewlines()
		p.consumeStraySemicolons()
		p.skipNewlines()
		if p.cur().Kind == TokRBrace || p.cur().Kind == TokEOF {
			break
		}

		startPos := p.pos
		vAttrs := p.parseAttrs()
		vStart := p.cur().Span
		if len(vAttrs) > 0 {
			vStart = vAttrs[0].Span
		}

		nameTok, ok := p.expect(TokIdent)
		if !ok {
			if p.pos == startPos {
				p.advance()
			}
			p.recoverUntil(TokComma, TokRBrace, TokNewline)
			if p.cur().Kind == TokComma {
				p.advance()
			}
			continue
		}
		p.checkForbiddenMemberName(nameTok, "enum variant")

		variant := &VariantDecl{
			Attrs: vAttrs,
			Name:  nameTok.Literal,
			Span:  vStart.Merge(nameTok.Span),
		}

		if p.cur().Kind == TokLParen {
			lp := p.advance() // '('
			p.delimDepth++
			hadPayloadErr := false
			for {
				p.skipNewlines()
				if p.cur().Kind == TokRParen || p.cur().Kind == TokEOF {
					break
				}
				argStart := p.pos
				ty := p.parseTypeExpr()
				if ty != nil {
					variant.Payload = append(variant.Payload, ty)
				} else {
					hadPayloadErr = true
				}
				p.skipNewlines()
				if p.cur().Kind == TokComma {
					p.advance()
					continue
				}
				if p.cur().Kind == TokRParen || p.cur().Kind == TokEOF {
					break
				}
				hadPayloadErr = true
				p.errorf("SHR-PARSE-SYNTAX-001", p.cur().Span, "expected `,` or `)` in enum variant payload, got %s", formatToken(p.cur()))
				if p.pos == argStart {
					p.advance()
				}
				p.recoverUntil(TokComma, TokRParen)
				if p.cur().Kind == TokComma {
					p.advance()
					continue
				}
				break
			}
			p.delimDepth--
			closeSpan := lp.Span
			if !p.depthExceeded {
				if rp, ok := p.expect(TokRParen); ok {
					closeSpan = rp.Span
					variant.Span = variant.Span.Merge(rp.Span)
				}
			}
			if len(variant.Payload) == 0 && !hadPayloadErr && !p.depthExceeded {
				p.errorf("SHR-PARSE-SYNTAX-001", lp.Span.Merge(closeSpan), "empty payload list `()` on enum variant %q is not allowed; omit parentheses for unit variants", variant.Name)
			}
		}

		decl.Variants = append(decl.Variants, variant)

		p.skipNewlines()
		if p.cur().Kind == TokComma {
			p.advance()
			continue
		}
		if p.cur().Kind == TokRBrace || p.cur().Kind == TokEOF {
			break
		}
		if p.cur().Kind == TokSemicolon {
			p.consumeStraySemicolons()
			continue
		}
		p.errorf("SHR-PARSE-SYNTAX-001", p.cur().Span, "expected `,` or `}` after enum variant, got %s", formatToken(p.cur()))
	}

	p.delimDepth--
	if !p.depthExceeded {
		if rb, ok := p.expect(TokRBrace); ok {
			decl.Span = decl.Span.Merge(rb.Span)
		}
	}
	return decl
}

func (p *parser) parseTypeDecl(attrs []*Attr, pub bool, startSpan Span) *TypeDecl {
	kw, _ := p.expectContextual("type")
	decl := &TypeDecl{
		Attrs: attrs,
		Pub:   pub,
		Span:  startSpan.Merge(kw.Span),
	}

	if nameTok, ok := p.expect(TokIdent); ok {
		decl.Name = nameTok.Literal
		decl.Span = decl.Span.Merge(nameTok.Span)
	}
	if p.cur().Kind == TokLt {
		tps, tpSpan := p.parseTypeParams()
		decl.TypeParams = tps
		decl.Span = decl.Span.Merge(tpSpan)
	}

	if _, ok := p.expect(TokLParen); ok {
		p.delimDepth++
		p.skipNewlines()
		decl.Inner = p.parseTypeExpr()
		decl.Span = mergeNodeSpan(decl.Span, decl.Inner)
		p.skipNewlines()
		p.delimDepth--
		if !p.depthExceeded {
			if rp, ok := p.expect(TokRParen); ok {
				decl.Span = decl.Span.Merge(rp.Span)
			}
		}
	}

	if p.peekNonNL(0).IsContextual("where") {
		p.skipNewlines()
		whereKw := p.advance()
		decl.Span = decl.Span.Merge(whereKw.Span)
		decl.Where = p.parseExpr(false)
		decl.Span = mergeNodeSpan(decl.Span, decl.Where)
	}

	return decl
}

func (p *parser) parseConstDecl(attrs []*Attr, pub bool, startSpan Span) *ConstDecl {
	kw, _ := p.expectContextual("const")
	decl := &ConstDecl{
		Attrs: attrs,
		Pub:   pub,
		Span:  startSpan.Merge(kw.Span),
	}

	if nameTok, ok := p.expect(TokIdent); ok {
		decl.Name = nameTok.Literal
		decl.Span = decl.Span.Merge(nameTok.Span)
	}
	if _, ok := p.expect(TokColon); ok {
		p.skipNewlines()
		decl.Type = p.parseTypeExpr()
		decl.Span = mergeNodeSpan(decl.Span, decl.Type)
	}
	if _, ok := p.expect(TokAssign); ok {
		p.skipNewlines()
		decl.Value = p.parseExpr(true)
		decl.Span = mergeNodeSpan(decl.Span, decl.Value)
	}
	return decl
}

func (p *parser) parseEffectDecl(attrs []*Attr, pub bool, startSpan Span) *EffectDecl {
	kw, _ := p.expectContextual("effect")
	decl := &EffectDecl{
		Attrs: attrs,
		Pub:   pub,
		Span:  startSpan.Merge(kw.Span),
	}

	if nameTok, ok := p.expect(TokIdent); ok {
		decl.Name = nameTok.Literal
		decl.Span = decl.Span.Merge(nameTok.Span)
	}

	p.skipNewlines()
	if _, ok := p.expect(TokLBrace); !ok {
		return decl
	}

	for {
		p.skipNewlines()
		p.consumeStraySemicolons()
		p.skipNewlines()
		if p.cur().Kind == TokRBrace || p.cur().Kind == TokEOF {
			break
		}

		startPos := p.pos
		opAttrs := p.parseAttrs()
		opStart := p.cur().Span
		if len(opAttrs) > 0 {
			opStart = opAttrs[0].Span
		}

		opPub := false
		if p.cur().IsContextual("pub") {
			pubTok := p.advance()
			if len(opAttrs) == 0 {
				opStart = pubTok.Span
			}
			opPub = true
		}

		if p.cur().Kind == TokFn {
			op := p.parseFnDecl(opAttrs, opPub, opStart, fnModeSigOnly)
			decl.Ops = append(decl.Ops, op)
		} else {
			p.errorf("SHR-PARSE-SYNTAX-001", p.cur().Span, "expected `fn` operation signature inside `effect`, got %s", formatToken(p.cur()))
			p.recoverToNextLine()
		}

		if p.pos == startPos {
			p.advance()
		}
	}

	if rb, ok := p.expect(TokRBrace); ok {
		decl.Span = decl.Span.Merge(rb.Span)
	}
	return decl
}

func (p *parser) parseInterfaceDecl(attrs []*Attr, pub bool, startSpan Span) *InterfaceDecl {
	kw, _ := p.expectContextual("interface")
	decl := &InterfaceDecl{
		Attrs: attrs,
		Pub:   pub,
		Span:  startSpan.Merge(kw.Span),
	}

	if nameTok, ok := p.expect(TokIdent); ok {
		decl.Name = nameTok.Literal
		decl.Span = decl.Span.Merge(nameTok.Span)
	}
	if p.cur().Kind == TokLt {
		tps, tpSpan := p.parseTypeParams()
		decl.TypeParams = tps
		decl.Span = decl.Span.Merge(tpSpan)
	}

	p.skipNewlines()
	if _, ok := p.expect(TokLBrace); !ok {
		return decl
	}

	for {
		p.skipNewlines()
		p.consumeStraySemicolons()
		p.skipNewlines()
		if p.cur().Kind == TokRBrace || p.cur().Kind == TokEOF {
			break
		}

		startPos := p.pos
		mAttrs := p.parseAttrs()
		mStart := p.cur().Span
		if len(mAttrs) > 0 {
			mStart = mAttrs[0].Span
		}

		mPub := false
		if p.cur().IsContextual("pub") {
			pubTok := p.advance()
			if len(mAttrs) == 0 {
				mStart = pubTok.Span
			}
			mPub = true
		}

		if p.cur().Kind == TokFn {
			method := p.parseFnDecl(mAttrs, mPub, mStart, fnModeSigOnly)
			decl.Methods = append(decl.Methods, method)
		} else {
			p.errorf("SHR-PARSE-SYNTAX-001", p.cur().Span, "expected `fn` method signature inside `interface`, got %s", formatToken(p.cur()))
			p.recoverToNextLine()
		}

		if p.pos == startPos {
			p.advance()
		}
	}

	if rb, ok := p.expect(TokRBrace); ok {
		decl.Span = decl.Span.Merge(rb.Span)
	}
	return decl
}

func (p *parser) parseImplDecl(attrs []*Attr, pub bool, startSpan Span) *ImplDecl {
	kw, _ := p.expectContextual("impl")
	decl := &ImplDecl{
		Attrs: attrs,
		Pub:   pub,
		Span:  startSpan.Merge(kw.Span),
	}

	decl.Target = p.parseTypeExpr()
	decl.Span = mergeNodeSpan(decl.Span, decl.Target)

	if _, ok := p.expect(TokFor); ok {
		decl.ForType = p.parseTypeExpr()
		decl.Span = mergeNodeSpan(decl.Span, decl.ForType)
	}

	if p.peekNonNL(0).IsContextual("effects") {
		p.skipNewlines()
		decl.Effects = p.parseEffectClause()
		decl.Span = mergeNodeSpan(decl.Span, decl.Effects)
	}

	p.skipNewlines()
	if _, ok := p.expect(TokLBrace); !ok {
		return decl
	}

	for {
		p.skipNewlines()
		p.consumeStraySemicolons()
		p.skipNewlines()
		if p.cur().Kind == TokRBrace || p.cur().Kind == TokEOF {
			break
		}

		startPos := p.pos
		mAttrs := p.parseAttrs()
		mStart := p.cur().Span
		if len(mAttrs) > 0 {
			mStart = mAttrs[0].Span
		}

		mPub := false
		if p.cur().IsContextual("pub") {
			pubTok := p.advance()
			if len(mAttrs) == 0 {
				mStart = pubTok.Span
			}
			mPub = true
		}

		if p.cur().Kind == TokFn {
			method := p.parseFnDecl(mAttrs, mPub, mStart, fnModeImplMethod)
			decl.Methods = append(decl.Methods, method)
		} else {
			p.errorf("SHR-PARSE-SYNTAX-001", p.cur().Span, "expected `fn` method inside `impl`, got %s", formatToken(p.cur()))
			p.recoverToNextLine()
		}

		if p.pos == startPos {
			p.advance()
		}
	}

	if rb, ok := p.expect(TokRBrace); ok {
		decl.Span = decl.Span.Merge(rb.Span)
	}
	return decl
}

func (p *parser) parseActorDecl(attrs []*Attr, pub bool, startSpan Span) *ActorDecl {
	kw, _ := p.expectContextual("actor")
	decl := &ActorDecl{
		Attrs: attrs,
		Pub:   pub,
		Span:  startSpan.Merge(kw.Span),
	}

	if nameTok, ok := p.expect(TokIdent); ok {
		decl.Name = nameTok.Literal
		decl.Span = decl.Span.Merge(nameTok.Span)
	}
	if p.cur().Kind == TokLt {
		tps, tpSpan := p.parseTypeParams()
		decl.TypeParams = tps
		decl.Span = decl.Span.Merge(tpSpan)
	}

	params, paramSpan := p.parseParamList()
	decl.Params = params
	decl.Span = decl.Span.Merge(paramSpan)

	for p.peekNonNL(0).IsContextual("requires") {
		p.skipNewlines()
		reqKw := p.advance()
		expr := p.parseExpr(false)
		clause := &ContractClause{
			Kind: ClauseRequires,
			Expr: expr,
			Span: mergeNodeSpan(reqKw.Span, expr),
		}
		decl.Requires = append(decl.Requires, clause)
		decl.Span = decl.Span.Merge(clause.Span)
	}

	p.skipNewlines()
	if _, ok := p.expect(TokLBrace); !ok {
		return decl
	}

	// Enforce spec §3.4 actor member ordering: state* -> invariant* -> fn*.
	section := 0 // 0 = state, 1 = invariant, 2 = method
	for {
		p.skipNewlines()
		p.consumeStraySemicolons()
		p.skipNewlines()
		if p.cur().Kind == TokRBrace || p.cur().Kind == TokEOF || p.depthExceeded {
			break
		}

		startPos := p.pos
		mAttrs := p.parseAttrs()
		mStart := p.cur().Span
		if len(mAttrs) > 0 {
			mStart = mAttrs[0].Span
		}

		switch {
		case p.cur().IsContextual("state"):
			if section > 0 {
				p.errorf("SHR-PARSE-ORDER-001", mStart, "`state` declaration must appear before `invariant` clauses and methods in `actor`")
			}
			st := p.parseStateDecl(mAttrs, mStart)
			decl.States = append(decl.States, st)
		case p.cur().IsContextual("invariant"):
			if section > 1 {
				p.errorf("SHR-PARSE-ORDER-001", p.cur().Span, "`invariant` clause must appear before methods in `actor`")
			} else {
				section = 1
			}
			if len(mAttrs) > 0 {
				p.errorf("SHR-PARSE-SYNTAX-001", mAttrs[0].Span, "attributes are not allowed on `invariant` clauses")
			}
			invKw := p.advance()
			expr := p.parseExpr(false)
			decl.Invariants = append(decl.Invariants, &ContractClause{
				Kind: ClauseInvariant,
				Expr: expr,
				Span: mergeNodeSpan(invKw.Span, expr),
			})
		case p.cur().IsContextual("pub") || p.cur().Kind == TokFn:
			section = 2
			mPub := false
			if p.cur().IsContextual("pub") {
				pubTok := p.advance()
				if len(mAttrs) == 0 {
					mStart = pubTok.Span
				}
				mPub = true
			}
			if p.cur().Kind == TokFn {
				method := p.parseFnDecl(mAttrs, mPub, mStart, fnModeMethod)
				decl.Methods = append(decl.Methods, method)
			} else {
				p.errorf("SHR-PARSE-SYNTAX-001", p.cur().Span, "expected `fn` after `pub` inside `actor`, got %s", formatToken(p.cur()))
				p.recoverToNextLine()
			}
		default:
			p.errorf("SHR-PARSE-SYNTAX-001", p.cur().Span, "expected `state`, `invariant`, or `fn` inside `actor`, got %s", formatToken(p.cur()))
			p.recoverToNextLine()
		}

		if p.pos == startPos {
			p.advance()
		}
	}

	if rb, ok := p.expect(TokRBrace); ok {
		decl.Span = decl.Span.Merge(rb.Span)
	}
	return decl
}

func (p *parser) parseStateDecl(attrs []*Attr, startSpan Span) *StateDecl {
	kw, _ := p.expectContextual("state")
	st := &StateDecl{
		Attrs: attrs,
		Span:  startSpan.Merge(kw.Span),
	}

	if nameTok, ok := p.expect(TokIdent); ok {
		p.checkForbiddenMemberName(nameTok, "state field")
		st.Name = nameTok.Literal
		st.Span = st.Span.Merge(nameTok.Span)
	}
	if _, ok := p.expect(TokColon); ok {
		p.skipNewlines()
		st.Type = p.parseTypeExpr()
		st.Span = mergeNodeSpan(st.Span, st.Type)
	}
	if _, ok := p.expect(TokAssign); ok {
		p.skipNewlines()
		st.Init = p.parseExpr(true)
		st.Span = mergeNodeSpan(st.Span, st.Init)
	}
	return st
}

func (p *parser) parseFnDecl(attrs []*Attr, pub bool, startSpan Span, mode fnParseMode) *FnDecl {
	fnKw, _ := p.expect(TokFn)
	decl := &FnDecl{
		Attrs: attrs,
		Pub:   pub,
		Span:  startSpan.Merge(fnKw.Span),
	}

	var nameTok Token
	if first, ok := p.expect(TokIdent); ok {
		if mode == fnModeTopLevel && p.cur().Kind == TokDot {
			p.advance() // '.'
			decl.ReceiverType = first.Literal
			if second, ok2 := p.expect(TokIdent); ok2 {
				nameTok = second
				decl.Name = second.Literal
				decl.Span = decl.Span.Merge(second.Span)
				p.checkForbiddenMemberName(second, "associated function")
			}
		} else {
			nameTok = first
			decl.Name = first.Literal
			decl.Span = decl.Span.Merge(first.Span)
			if mode == fnModeMethod || mode == fnModeImplMethod || mode == fnModeSigOnly {
				p.checkForbiddenMemberName(first, "method")
			}
		}
	}

	if p.cur().Kind == TokLt {
		tps, tpSpan := p.parseTypeParams()
		decl.TypeParams = tps
		decl.Span = decl.Span.Merge(tpSpan)
	}

	params, paramSpan := p.parseParamList()
	decl.Params = params
	decl.Span = decl.Span.Merge(paramSpan)

	// Top-level value method (first parameter is `self: Type` or `mut self: Type`).
	if mode == fnModeTopLevel && decl.ReceiverType == "" && len(decl.Params) > 0 && decl.Params[0].IsSelf {
		p.checkForbiddenMemberName(nameTok, "method")
	}

	if p.cur().Kind == TokArrow {
		p.advance()
		p.skipNewlines()
		decl.ReturnType = p.parseTypeExprImpl(false)
		decl.Span = mergeNodeSpan(decl.Span, decl.ReturnType)
	}

	// Parse header clauses (requires, ensures, effects) in any order across lines.
	for {
		next := p.peekNonNL(0)
		switch {
		case next.IsContextual("requires"):
			p.skipNewlines()
			kw := p.advance()
			expr := p.parseExpr(false)
			clause := &ContractClause{
				Kind: ClauseRequires,
				Expr: expr,
				Span: mergeNodeSpan(kw.Span, expr),
			}
			decl.Contracts = append(decl.Contracts, clause)
			decl.Span = decl.Span.Merge(clause.Span)
		case next.IsContextual("ensures"):
			p.skipNewlines()
			kw := p.advance()
			expr := p.parseExpr(false)
			clause := &ContractClause{
				Kind: ClauseEnsures,
				Expr: expr,
				Span: mergeNodeSpan(kw.Span, expr),
			}
			decl.Contracts = append(decl.Contracts, clause)
			decl.Span = decl.Span.Merge(clause.Span)
		case next.IsContextual("effects"):
			p.skipNewlines()
			ec := p.parseEffectClause()
			if decl.Effects != nil {
				p.errorf("SHR-PARSE-SYNTAX-001", ec.Span, "duplicate `effects` clause")
			}
			decl.Effects = ec
			decl.Span = decl.Span.Merge(ec.Span)
		default:
			goto doneClauses
		}
	}
doneClauses:

	if mode == fnModeSigOnly {
		if p.peekNonNL(0).Kind == TokLBrace {
			p.skipNewlines()
			p.errorf("SHR-PARSE-SYNTAX-001", p.cur().Span, "operation signature must not have a body")
			body := p.parseBlock()
			decl.Body = body
			decl.Span = mergeNodeSpan(decl.Span, body)
		}
		return decl
	}

	allowBodyless := mode == fnModeImplMethod || (mode == fnModeTopLevel && decl.ReceiverType != "")
	if allowBodyless && p.peekNonNL(0).Kind != TokLBrace && p.canEndBodylessFn(mode) {
		return decl
	}

	p.skipNewlines()
	body := p.parseBlock()
	decl.Body = body
	decl.Span = mergeNodeSpan(decl.Span, body)
	return decl
}

func isTopLevelDeclStart(tok Token) bool {
	if tok.Kind == TokAttr || tok.Kind == TokFn {
		return true
	}
	if tok.Kind != TokIdent {
		return false
	}
	switch tok.Literal {
	case "pub", "struct", "enum", "type", "const", "effect", "interface", "impl", "actor", "import", "module":
		return true
	default:
		return false
	}
}

func isImplMemberStart(tok Token) bool {
	return tok.Kind == TokAttr || tok.Kind == TokFn || tok.IsContextual("pub")
}

func (p *parser) canEndBodylessFn(mode fnParseMode) bool {
	cur := p.cur()
	switch mode {
	case fnModeImplMethod:
		if cur.Kind == TokRBrace || cur.Kind == TokEOF {
			return true
		}
		if cur.Kind == TokNewline {
			next := p.peekNonNL(0)
			return next.Kind == TokRBrace || next.Kind == TokEOF || isImplMemberStart(next)
		}
		return false
	case fnModeTopLevel:
		if cur.Kind == TokEOF {
			return true
		}
		if cur.Kind == TokNewline {
			next := p.peekNonNL(0)
			return next.Kind == TokEOF || isTopLevelDeclStart(next)
		}
		return false
	default:
		return false
	}
}

// -----------------------------------------------------------------------------
// Type Parameters, Parameters, Type Expressions, Effect Clauses
// -----------------------------------------------------------------------------

func (p *parser) parseTypeParams() ([]*TypeParam, Span) {
	lt, ok := p.expect(TokLt)
	span := lt.Span
	if !ok {
		return nil, span
	}
	p.delimDepth++
	hadErr := false

	var params []*TypeParam
	for {
		p.skipNewlines()
		if p.cur().Kind == TokGt || p.cur().Kind == TokGe || p.cur().Kind == TokEOF {
			break
		}
		startPos := p.pos

		if p.cur().IsContextual("effects") {
			kw := p.advance()
			tp := &TypeParam{
				IsEffectRow: true,
				Span:        kw.Span,
			}
			if nameTok, ok := p.expect(TokIdent); ok {
				tp.Name = nameTok.Literal
				tp.Span = tp.Span.Merge(nameTok.Span)
			} else {
				hadErr = true
			}
			params = append(params, tp)
		} else {
			nameTok, ok := p.expect(TokIdent)
			if !ok {
				hadErr = true
				if p.pos == startPos {
					p.advance()
				}
				p.recoverUntil(TokComma, TokGt, TokGe)
				if p.cur().Kind == TokComma {
					p.advance()
					continue
				}
				break
			}
			tp := &TypeParam{
				Name: nameTok.Literal,
				Span: nameTok.Span,
			}
			if p.cur().Kind == TokColon {
				p.advance()
				p.skipNewlines()
				if b := p.parseTypeExpr(); b != nil {
					tp.Bounds = append(tp.Bounds, b)
					tp.Span = tp.Span.Merge(b.NodeSpan())
				}
				for p.cur().Kind == TokPlus {
					p.advance()
					p.skipNewlines()
					if b := p.parseTypeExpr(); b != nil {
						tp.Bounds = append(tp.Bounds, b)
						tp.Span = tp.Span.Merge(b.NodeSpan())
					}
				}
			}
			params = append(params, tp)
		}

		p.skipNewlines()
		if p.cur().Kind == TokComma {
			p.advance()
			continue
		}
		if p.cur().Kind == TokGt || p.cur().Kind == TokGe || p.cur().Kind == TokEOF {
			break
		}
		hadErr = true
		p.errorf("SHR-PARSE-SYNTAX-001", p.cur().Span, "expected `,` or `>` in type parameter list, got %s", formatToken(p.cur()))
		if p.pos == startPos {
			p.advance()
		}
		p.recoverUntil(TokComma, TokGt, TokGe)
		if p.cur().Kind == TokComma {
			p.advance()
			continue
		}
		break
	}

	p.delimDepth--
	if !p.depthExceeded {
		if gt, ok := p.consumeGtOrSplitGe(); ok {
			span = span.Merge(gt.Span)
		}
		if len(params) == 0 && !hadErr {
			p.errorf("SHR-PARSE-SYNTAX-001", span, "empty type parameter list `<>` is not allowed")
		}
	}
	return params, span
}

func (p *parser) parseParamList() ([]*Param, Span) {
	lp, ok := p.expect(TokLParen)
	span := lp.Span
	if !ok {
		return nil, span
	}
	p.delimDepth++

	var params []*Param
	for {
		p.skipNewlines()
		if p.cur().Kind == TokRParen || p.cur().Kind == TokEOF {
			break
		}
		startPos := p.pos
		param := p.parseParam()
		if param != nil {
			params = append(params, param)
		}
		p.skipNewlines()
		if p.cur().Kind == TokComma {
			p.advance()
			continue
		}
		if p.cur().Kind == TokRParen || p.cur().Kind == TokEOF {
			break
		}
		p.errorf("SHR-PARSE-SYNTAX-001", p.cur().Span, "expected `,` or `)` in parameter list, got %s", formatToken(p.cur()))
		if p.pos == startPos {
			p.advance()
		}
		p.recoverUntil(TokComma, TokRParen)
		if p.cur().Kind == TokComma {
			p.advance()
			continue
		}
		break
	}

	p.delimDepth--
	if !p.depthExceeded {
		if rp, ok := p.expect(TokRParen); ok {
			span = span.Merge(rp.Span)
		}
	}
	return params, span
}

func (p *parser) parseParam() *Param {
	startSpan := p.cur().Span
	mutBefore := false
	if p.cur().Kind == TokMut {
		p.advance()
		mutBefore = true
	}

	if p.cur().Kind == TokSelf {
		selfTok := p.advance()
		param := &Param{
			Name:          "self",
			IsSelf:        true,
			Mutable:       mutBefore,
			MutBeforeName: mutBefore,
			Span:          startSpan.Merge(selfTok.Span),
		}
		if p.cur().Kind == TokColon {
			p.advance()
			p.skipNewlines()
			if p.cur().Kind == TokMut {
				mutTok := p.advance()
				if mutBefore {
					p.errorf("SHR-PARSE-MUT-001", mutTok.Span, "duplicate `mut` modifier on parameter `self`; use `mut self: Type`")
				} else {
					p.errorf("SHR-PARSE-MUT-001", mutTok.Span, "mutable parameter syntax is `mut name: Type`, not `name: mut Type`")
				}
				param.Mutable = true
				param.MutBeforeName = false
			}
			param.Type = p.parseTypeExpr()
			param.Span = mergeNodeSpan(param.Span, param.Type)
		}
		return param
	}

	nameTok, ok := p.expect(TokIdent)
	if !ok {
		return nil
	}
	param := &Param{
		Name:          nameTok.Literal,
		Mutable:       mutBefore,
		MutBeforeName: mutBefore,
		Span:          startSpan.Merge(nameTok.Span),
	}

	if _, ok := p.expect(TokColon); ok {
		p.skipNewlines()
		if p.cur().Kind == TokMut {
			mutTok := p.advance()
			if mutBefore {
				p.errorf("SHR-PARSE-MUT-001", mutTok.Span, "duplicate `mut` modifier on parameter %q; use `mut %s: Type`", param.Name, param.Name)
			} else {
				p.errorf("SHR-PARSE-MUT-001", mutTok.Span, "mutable parameter syntax is `mut name: Type`, not `name: mut Type`")
			}
			param.Mutable = true
			param.MutBeforeName = false
		}
		param.Type = p.parseTypeExpr()
		param.Span = mergeNodeSpan(param.Span, param.Type)
	}
	return param
}

func (p *parser) parseTypeExpr() TypeExpr {
	return p.parseTypeExprImpl(true)
}

func (p *parser) parseTypeExprImpl(allowInlineFnEffects bool) TypeExpr {
	if !p.enterDepth() {
		return nil
	}
	defer p.leaveDepth()

	if p.cur().Kind == TokLParen {
		lp := p.advance() // '('
		p.delimDepth++
		p.skipNewlines()
		inner := p.parseTypeExprImpl(true)
		p.skipNewlines()
		p.delimDepth--
		span := mergeNodeSpan(lp.Span, inner)
		if !p.depthExceeded {
			if rp, ok := p.expect(TokRParen); ok {
				span = span.Merge(rp.Span)
			}
		}
		return &ParenType{
			Inner: inner,
			Span:  span,
		}
	}

	if p.cur().Kind == TokFn {
		return p.parseFnType(allowInlineFnEffects)
	}

	first, ok := p.expect(TokIdent)
	if !ok {
		return nil
	}
	nt := &NamedType{
		Path: []string{first.Literal},
		Span: first.Span,
	}

	for p.cur().Kind == TokDot {
		p.advance()
		seg, ok := p.expect(TokIdent)
		if !ok {
			break
		}
		nt.Path = append(nt.Path, seg.Literal)
		nt.Span = nt.Span.Merge(seg.Span)
	}

	if p.cur().Kind == TokLt {
		lt := p.advance() // '<'
		p.delimDepth++
		hadErr := false
		for {
			p.skipNewlines()
			if p.cur().Kind == TokGt || p.cur().Kind == TokGe || p.cur().Kind == TokEOF {
				break
			}
			startPos := p.pos
			arg := p.parseTypeExprImpl(true)
			if arg != nil {
				nt.TypeArgs = append(nt.TypeArgs, arg)
			} else {
				hadErr = true
			}
			p.skipNewlines()
			if p.cur().Kind == TokComma {
				p.advance()
				continue
			}
			if p.cur().Kind == TokGt || p.cur().Kind == TokGe || p.cur().Kind == TokEOF {
				break
			}
			hadErr = true
			p.errorf("SHR-PARSE-SYNTAX-001", p.cur().Span, "expected `,` or `>` in generic type arguments, got %s", formatToken(p.cur()))
			if p.pos == startPos {
				p.advance()
			}
			p.recoverUntil(TokComma, TokGt, TokGe)
			if p.cur().Kind == TokComma {
				p.advance()
				continue
			}
			break
		}
		p.delimDepth--
		closeSpan := lt.Span
		if !p.depthExceeded {
			if gt, ok := p.consumeGtOrSplitGe(); ok {
				closeSpan = gt.Span
				nt.Span = nt.Span.Merge(gt.Span)
			}
			if len(nt.TypeArgs) == 0 && !hadErr {
				p.errorf("SHR-PARSE-SYNTAX-001", lt.Span.Merge(closeSpan), "empty type argument list `<>` is not allowed")
			}
		}
	}

	return nt
}

func (p *parser) parseFnType(allowInlineFnEffects bool) *FnType {
	fnKw := p.advance()
	ft := &FnType{
		Span: fnKw.Span,
	}

	if _, ok := p.expect(TokLParen); ok {
		p.delimDepth++
		for {
			p.skipNewlines()
			if p.cur().Kind == TokRParen || p.cur().Kind == TokEOF {
				break
			}
			startPos := p.pos
			paramTy := p.parseTypeExprImpl(true)
			if paramTy != nil {
				ft.Params = append(ft.Params, paramTy)
			}
			p.skipNewlines()
			if p.cur().Kind == TokComma {
				p.advance()
				continue
			}
			if p.cur().Kind == TokRParen || p.cur().Kind == TokEOF {
				break
			}
			p.errorf("SHR-PARSE-SYNTAX-001", p.cur().Span, "expected `,` or `)` in function type parameters, got %s", formatToken(p.cur()))
			if p.pos == startPos {
				p.advance()
			}
			p.recoverUntil(TokComma, TokRParen)
			if p.cur().Kind == TokComma {
				p.advance()
				continue
			}
			break
		}
		p.delimDepth--
		if !p.depthExceeded {
			if rp, ok := p.expect(TokRParen); ok {
				ft.Span = ft.Span.Merge(rp.Span)
			}
		}
	}

	if p.cur().Kind == TokArrow {
		p.advance()
		p.skipNewlines()
		ft.ReturnType = p.parseTypeExprImpl(allowInlineFnEffects)
		ft.Span = mergeNodeSpan(ft.Span, ft.ReturnType)
	}

	if allowInlineFnEffects {
		tok, skippedNL := p.peekCont()
		if tok.IsContextual("effects") {
			if skippedNL {
				p.skipNewlines()
			}
			ft.Effects = p.parseEffectClause()
			ft.Span = mergeNodeSpan(ft.Span, ft.Effects)
		}
	}

	return ft
}

func (p *parser) parseEffectClause() *EffectClause {
	kw, _ := p.expectContextual("effects")
	ec := &EffectClause{
		Span: kw.Span,
	}

	p.skipNewlines()
	if _, ok := p.expect(TokLBrace); !ok {
		return ec
	}
	p.delimDepth++

	for {
		p.skipNewlines()
		if p.cur().Kind == TokRBrace || p.cur().Kind == TokEOF {
			break
		}
		startPos := p.pos

		tok := p.cur()
		switch {
		case tok.IsContextual("suspends"):
			p.advance()
			ec.Items = append(ec.Items, &EffectItem{
				Kind: EffectSuspends,
				Span: tok.Span,
			})
		case tok.IsContextual("stateful"):
			p.advance()
			ec.Items = append(ec.Items, &EffectItem{
				Kind: EffectStateful,
				Span: tok.Span,
			})
		case tok.IsContextual("uses") && p.peek(1).Kind == TokLParen:
			usesTok := p.advance()
			p.advance() // '('
			p.delimDepth++
			p.skipNewlines()
			item := &EffectItem{
				Kind: EffectUses,
				Span: usesTok.Span,
			}
			if paramTok, ok := p.expect(TokIdent); ok {
				item.UsesParam = paramTok.Literal
				item.Span = item.Span.Merge(paramTok.Span)
			}
			p.skipNewlines()
			p.delimDepth--
			if rp, ok := p.expect(TokRParen); ok {
				item.Span = item.Span.Merge(rp.Span)
			}
			ec.Items = append(ec.Items, item)
		case tok.Kind == TokIdent:
			first := p.advance()
			item := &EffectItem{
				Kind: EffectNamed,
				Path: []string{first.Literal},
				Span: first.Span,
			}
			for p.cur().Kind == TokDot {
				p.advance()
				seg, ok := p.expect(TokIdent)
				if !ok {
					break
				}
				item.Path = append(item.Path, seg.Literal)
				item.Span = item.Span.Merge(seg.Span)
			}
			ec.Items = append(ec.Items, item)
		default:
			p.errorf("SHR-PARSE-SYNTAX-001", tok.Span, "expected effect item inside `effects { ... }`, got %s", formatToken(tok))
			if p.pos == startPos {
				p.advance()
			}
			p.recoverUntil(TokComma, TokRBrace)
		}

		p.skipNewlines()
		if p.cur().Kind == TokComma {
			p.advance()
			continue
		}
		if p.cur().Kind == TokRBrace || p.cur().Kind == TokEOF {
			break
		}
		p.errorf("SHR-PARSE-SYNTAX-001", p.cur().Span, "expected `,` or `}` in `effects` clause, got %s", formatToken(p.cur()))
		if p.pos == startPos {
			p.advance()
		}
		p.recoverUntil(TokComma, TokRBrace)
		if p.cur().Kind == TokComma {
			p.advance()
			continue
		}
		break
	}

	p.delimDepth--
	if !p.depthExceeded {
		if rb, ok := p.expect(TokRBrace); ok {
			ec.Span = ec.Span.Merge(rb.Span)
		}
	}
	return ec
}

// -----------------------------------------------------------------------------
// Blocks and Statements
// -----------------------------------------------------------------------------

func (p *parser) parseBlock() *BlockExpr {
	if !p.enterDepth() {
		return &BlockExpr{Span: p.cur().Span}
	}
	defer p.leaveDepth()

	lb, ok := p.expect(TokLBrace)
	block := &BlockExpr{
		Span: lb.Span,
	}
	if !ok {
		return block
	}

	// Reset delimDepth and inQuantifierDomain inside statement blocks so
	// newlines terminate statements normally even when a block appears inside
	// `(...)`, `[...]`, or a quantifier domain.
	prevDelim := p.delimDepth
	prevQuant := p.inQuantifierDomain
	prevMatchArm := p.inMatchArm
	p.delimDepth = 0
	p.inQuantifierDomain = false
	p.inMatchArm = false
	defer func() {
		p.delimDepth = prevDelim
		p.inQuantifierDomain = prevQuant
		p.inMatchArm = prevMatchArm
	}()

	prevStmtSeen := false
	for {
		nlCount := p.skipNewlines()
		if p.cur().Kind == TokRBrace || p.cur().Kind == TokEOF || p.depthExceeded {
			break
		}
		if p.cur().Kind == TokSemicolon {
			p.consumeStraySemicolons()
			continue
		}

		blankBefore := prevStmtSeen && nlCount >= 2
		startPos := p.pos
		stmt := p.parseStmt(blankBefore)
		if stmt != nil {
			block.Stmts = append(block.Stmts, stmt)
			prevStmtSeen = true
		}

		if p.depthExceeded {
			break
		}

		if p.cur().Kind == TokSemicolon {
			p.consumeStraySemicolons()
		} else if p.cur().Kind != TokNewline && p.cur().Kind != TokRBrace && p.cur().Kind != TokEOF {
			p.errorf("SHR-PARSE-SYNTAX-001", p.cur().Span, "expected newline or `}` after statement, got %s", formatToken(p.cur()))
			p.recoverUntil(TokNewline, TokRBrace)
		}

		if p.pos == startPos {
			p.advance()
		}
	}

	if !p.depthExceeded {
		if rb, ok := p.expect(TokRBrace); ok {
			block.Span = block.Span.Merge(rb.Span)
		}
	}
	return block
}

func (p *parser) parseStmt(blankBefore bool) Stmt {
	switch p.cur().Kind {
	case TokLet:
		return p.parseLetStmt(blankBefore)
	case TokReturn:
		return p.parseReturnStmt(blankBefore)
	case TokWhile:
		return p.parseWhileStmt(blankBefore)
	case TokFor:
		return p.parseForStmt(blankBefore)
	}

	if p.isAssertStmt() {
		return p.parseAssertStmt(blankBefore)
	}

	expr := p.parseExpr(true)
	if expr == nil {
		return nil
	}

	switch p.cur().Kind {
	case TokAssign, TokPlusAssign, TokMinusAssign:
		opTok := p.advance()
		p.skipNewlines()
		val := p.parseExpr(true)
		return &AssignStmt{
			Target:      expr,
			Op:          opTok.Kind,
			Value:       val,
			BlankBefore: blankBefore,
			Span:        mergeNodeSpan(expr.NodeSpan().Merge(opTok.Span), val),
		}
	default:
		return &ExprStmt{
			Expr:        expr,
			BlankBefore: blankBefore,
			Span:        expr.NodeSpan(),
		}
	}
}

func (p *parser) parseLetStmt(blankBefore bool) *LetStmt {
	letTok := p.advance()
	stmt := &LetStmt{
		BlankBefore: blankBefore,
		Span:        letTok.Span,
	}

	if p.cur().Kind == TokMut {
		p.advance()
		stmt.Mutable = true
	}

	if idTok, ok := p.expect(TokIdent); ok {
		if idTok.Literal == "_" {
			stmt.Pattern = &WildcardPattern{Span: idTok.Span}
		} else {
			stmt.Pattern = &IdentPattern{Name: idTok.Literal, Span: idTok.Span}
		}
		stmt.Span = stmt.Span.Merge(idTok.Span)
	}

	if p.cur().Kind == TokColon {
		p.advance()
		p.skipNewlines()
		stmt.Type = p.parseTypeExpr()
		stmt.Span = mergeNodeSpan(stmt.Span, stmt.Type)
	}

	if _, ok := p.expect(TokAssign); ok {
		p.skipNewlines()
		stmt.Value = p.parseExpr(true)
		stmt.Span = mergeNodeSpan(stmt.Span, stmt.Value)
	}
	return stmt
}

func (p *parser) parseReturnStmt(blankBefore bool) *ReturnStmt {
	retTok := p.advance()
	stmt := &ReturnStmt{
		BlankBefore: blankBefore,
		Span:        retTok.Span,
	}

	switch p.cur().Kind {
	case TokNewline, TokRBrace, TokComma, TokSemicolon, TokEOF:
		return stmt
	default:
		stmt.Value = p.parseExpr(true)
		stmt.Span = mergeNodeSpan(stmt.Span, stmt.Value)
		return stmt
	}
}

func (p *parser) parseWhileStmt(blankBefore bool) *WhileStmt {
	kw := p.advance()
	stmt := &WhileStmt{
		BlankBefore: blankBefore,
		Span:        kw.Span,
	}

	stmt.Cond = p.parseExpr(false)
	stmt.Span = mergeNodeSpan(stmt.Span, stmt.Cond)

	stmt.Contracts = p.parseLoopContracts()
	for _, c := range stmt.Contracts {
		stmt.Span = stmt.Span.Merge(c.Span)
	}

	p.skipNewlines()
	stmt.Body = p.parseBlock()
	stmt.Span = mergeNodeSpan(stmt.Span, stmt.Body)
	return stmt
}

func (p *parser) parseForStmt(blankBefore bool) *ForStmt {
	kw := p.advance()
	stmt := &ForStmt{
		BlankBefore: blankBefore,
		Span:        kw.Span,
	}

	if varTok, ok := p.expect(TokIdent); ok {
		stmt.Var = varTok.Literal
		stmt.Span = stmt.Span.Merge(varTok.Span)
	}
	if _, ok := p.expect(TokIn); ok {
		stmt.Iter = p.parseExpr(false)
		stmt.Span = mergeNodeSpan(stmt.Span, stmt.Iter)
	}

	stmt.Contracts = p.parseLoopContracts()
	for _, c := range stmt.Contracts {
		stmt.Span = stmt.Span.Merge(c.Span)
	}

	p.skipNewlines()
	stmt.Body = p.parseBlock()
	stmt.Span = mergeNodeSpan(stmt.Span, stmt.Body)
	return stmt
}

func (p *parser) parseLoopContracts() []*ContractClause {
	var clauses []*ContractClause
	for {
		next := p.peekNonNL(0)
		switch {
		case next.IsContextual("invariant"):
			p.skipNewlines()
			kw := p.advance()
			expr := p.parseExpr(false)
			clauses = append(clauses, &ContractClause{
				Kind: ClauseInvariant,
				Expr: expr,
				Span: mergeNodeSpan(kw.Span, expr),
			})
		case next.IsContextual("decreases"):
			p.skipNewlines()
			kw := p.advance()
			expr := p.parseExpr(false)
			clauses = append(clauses, &ContractClause{
				Kind: ClauseDecreases,
				Expr: expr,
				Span: mergeNodeSpan(kw.Span, expr),
			})
		default:
			return clauses
		}
	}
}

func (p *parser) isAssertStmt() bool {
	if !p.cur().IsContextual("assert") {
		return false
	}
	next := p.peek(1)
	if next.IsContextual("implies") {
		return false
	}
	switch next.Kind {
	case TokAssign, TokPlusAssign, TokMinusAssign,
		TokDot, TokQuestion,
		TokComma, TokRParen, TokRBrace, TokRBracket,
		TokSemicolon, TokNewline, TokEOF,
		TokPlus, TokStar, TokSlash, TokPercent,
		TokEq, TokNeq, TokLt, TokLe, TokGt, TokGe,
		TokAnd, TokOr, TokRange, TokColon, TokFatArrow, TokPipe:
		return false
	default:
		return true
	}
}

func (p *parser) parseAssertStmt(blankBefore bool) *AssertStmt {
	kw := p.advance()
	expr := p.parseExpr(true)
	return &AssertStmt{
		Expr:        expr,
		BlankBefore: blankBefore,
		Span:        mergeNodeSpan(kw.Span, expr),
	}
}

// -----------------------------------------------------------------------------
// Expressions
// -----------------------------------------------------------------------------

func (p *parser) parseExpr(allowStructLit bool) Expr {
	if !p.enterDepth() {
		return nil
	}
	defer p.leaveDepth()

	if p.isQuantifier() {
		return p.parseQuantifier(allowStructLit)
	}
	return p.parseImplies(allowStructLit)
}

func (p *parser) isQuantifier() bool {
	tok := p.cur()
	if !tok.IsContextual("forall") && !tok.IsContextual("exists") {
		return false
	}
	if p.peek(1).Kind != TokIdent {
		return false
	}
	switch p.peek(2).Kind {
	case TokColon, TokIn, TokFatArrow:
		return true
	default:
		return false
	}
}

func (p *parser) parseQuantifier(allowStructLit bool) *QuantifierExpr {
	kw := p.advance()
	q := &QuantifierExpr{
		Kind: kw.Literal,
		Span: kw.Span,
	}

	if varTok, ok := p.expect(TokIdent); ok {
		q.Var = varTok.Literal
		q.Span = q.Span.Merge(varTok.Span)
	}

	if p.cur().Kind == TokColon {
		p.advance()
		p.skipNewlines()
		q.Type = p.parseTypeExpr()
		q.Span = mergeNodeSpan(q.Span, q.Type)
	}

	if p.cur().Kind == TokIn {
		p.advance()
		p.skipNewlines()
		prev := p.inQuantifierDomain
		p.inQuantifierDomain = true
		q.Domain = p.parseExpr(false)
		p.inQuantifierDomain = prev
		q.Span = mergeNodeSpan(q.Span, q.Domain)
	}

	if _, ok := p.expect(TokFatArrow); ok {
		p.skipNewlines()
		q.Body = p.parseExpr(allowStructLit)
		q.Span = mergeNodeSpan(q.Span, q.Body)
	}
	return q
}

func (p *parser) parseImplies(allowStructLit bool) Expr {
	first := p.parseOr(allowStructLit)
	if first == nil {
		return nil
	}
	tok, _ := p.peekCont()
	if !tok.IsContextual("implies") {
		return first
	}

	operands := []Expr{first}
	var ops []Token
	for {
		tok, skippedNL := p.peekCont()
		if !tok.IsContextual("implies") {
			break
		}
		if skippedNL {
			p.skipNewlines()
		}
		op := p.advance()
		p.skipNewlines()
		ops = append(ops, op)
		// Allow quantifiers on RHS of `implies` (e.g. `n > 0 implies forall i in 0..<n => ...`).
		var rhs Expr
		if p.isQuantifier() {
			rhs = p.parseQuantifier(allowStructLit)
			operands = append(operands, rhs)
			break
		}
		rhs = p.parseOr(allowStructLit)
		operands = append(operands, rhs)
		if rhs == nil {
			break
		}
	}

	// Fold right-associatively: `p implies q implies r` => `p implies (q implies r)`.
	res := operands[len(operands)-1]
	for i := len(ops) - 1; i >= 0; i-- {
		left := operands[i]
		res = &BinaryExpr{
			Left:   left,
			Op:     TokIdent,
			OpText: "implies",
			Right:  res,
			Span:   mergeNodeSpan(left.NodeSpan().Merge(ops[i].Span), res),
		}
	}
	return res
}

func (p *parser) parseOr(allowStructLit bool) Expr {
	left := p.parseAnd(allowStructLit)
	if left == nil {
		return nil
	}
	for {
		tok, skippedNL := p.peekCont()
		if tok.Kind != TokOr {
			break
		}
		if skippedNL {
			p.skipNewlines()
		}
		op := p.advance()
		p.skipNewlines()
		right := p.parseAnd(allowStructLit)
		left = &BinaryExpr{
			Left:   left,
			Op:     op.Kind,
			OpText: op.Literal,
			Right:  right,
			Span:   mergeNodeSpan(left.NodeSpan().Merge(op.Span), right),
		}
	}
	return left
}

func (p *parser) parseAnd(allowStructLit bool) Expr {
	left := p.parseComparison(allowStructLit)
	if left == nil {
		return nil
	}
	for {
		tok, skippedNL := p.peekCont()
		if tok.Kind != TokAnd {
			break
		}
		if skippedNL {
			p.skipNewlines()
		}
		op := p.advance()
		p.skipNewlines()
		right := p.parseComparison(allowStructLit)
		left = &BinaryExpr{
			Left:   left,
			Op:     op.Kind,
			OpText: op.Literal,
			Right:  right,
			Span:   mergeNodeSpan(left.NodeSpan().Merge(op.Span), right),
		}
	}
	return left
}

func (p *parser) parseComparison(allowStructLit bool) Expr {
	left := p.parseRange(allowStructLit)
	if left == nil {
		return nil
	}
	for {
		tok, skippedNL := p.peekCont()
		switch tok.Kind {
		case TokEq, TokNeq, TokLt, TokLe, TokGt, TokGe:
			if skippedNL {
				p.skipNewlines()
			}
			op := p.advance()
			p.skipNewlines()
			right := p.parseRange(allowStructLit)
			left = &BinaryExpr{
				Left:   left,
				Op:     op.Kind,
				OpText: op.Literal,
				Right:  right,
				Span:   mergeNodeSpan(left.NodeSpan().Merge(op.Span), right),
			}
		default:
			return left
		}
	}
}

func (p *parser) parseRange(allowStructLit bool) Expr {
	left := p.parseAdditive(allowStructLit)
	if left == nil {
		return nil
	}
	tok, skippedNL := p.peekCont()
	if tok.Kind == TokRange {
		if skippedNL {
			p.skipNewlines()
		}
		op := p.advance()
		p.skipNewlines()
		right := p.parseAdditive(allowStructLit)
		return &RangeExpr{
			Start: left,
			End:   right,
			Span:  mergeNodeSpan(left.NodeSpan().Merge(op.Span), right),
		}
	}
	return left
}

func (p *parser) parseAdditive(allowStructLit bool) Expr {
	left := p.parseMultiplicative(allowStructLit)
	if left == nil {
		return nil
	}
	for {
		tok, skippedNL := p.peekCont()
		if tok.Kind != TokPlus && tok.Kind != TokMinus {
			break
		}
		// Do not greedily continue a block-bodied match arm across a newline into
		// a negative literal pattern like `-1 => ...` when comma was omitted.
		if skippedNL && p.inMatchArm && tok.Kind == TokMinus {
			if _, isBlock := left.(*BlockExpr); isBlock {
				break
			}
		}
		if skippedNL {
			p.skipNewlines()
		}
		op := p.advance()
		p.skipNewlines()
		right := p.parseMultiplicative(allowStructLit)
		left = &BinaryExpr{
			Left:   left,
			Op:     op.Kind,
			OpText: op.Literal,
			Right:  right,
			Span:   mergeNodeSpan(left.NodeSpan().Merge(op.Span), right),
		}
	}
	return left
}

func (p *parser) parseMultiplicative(allowStructLit bool) Expr {
	left := p.parseUnary(allowStructLit)
	if left == nil {
		return nil
	}
	for {
		tok, skippedNL := p.peekCont()
		if tok.Kind != TokStar && tok.Kind != TokSlash && tok.Kind != TokPercent {
			break
		}
		if skippedNL {
			p.skipNewlines()
		}
		op := p.advance()
		p.skipNewlines()
		right := p.parseUnary(allowStructLit)
		left = &BinaryExpr{
			Left:   left,
			Op:     op.Kind,
			OpText: op.Literal,
			Right:  right,
			Span:   mergeNodeSpan(left.NodeSpan().Merge(op.Span), right),
		}
	}
	return left
}

func (p *parser) parseUnary(allowStructLit bool) Expr {
	if p.cur().Kind == TokMinus || p.cur().Kind == TokBang {
		if !p.enterDepth() {
			return nil
		}
		defer p.leaveDepth()
		op := p.advance()
		operand := p.parseUnary(allowStructLit)
		return &UnaryExpr{
			Op:      op.Kind,
			Operand: operand,
			Span:    mergeNodeSpan(op.Span, operand),
		}
	}
	return p.parsePostfix(allowStructLit)
}

func (p *parser) parsePostfix(allowStructLit bool) Expr {
	expr := p.parsePrimary(allowStructLit)
	if expr == nil {
		return nil
	}

	for {
		switch p.cur().Kind {
		case TokLParen:
			expr = p.parseCallExpr(expr)
		case TokLBracket:
			expr = p.parseIndexExpr(expr)
		case TokQuestion:
			q := p.advance()
			expr = &TryExpr{
				X:    expr,
				Span: expr.NodeSpan().Merge(q.Span),
			}
		case TokDot:
			expr = p.parseDotPostfix(expr)
		case TokNewline:
			next := p.peekNonNL(0)
			// Rule 3: next line starts with `.` continues the postfix chain everywhere.
			if next.Kind == TokDot {
				p.skipNewlines()
				expr = p.parseDotPostfix(expr)
				continue
			}
			// Rule 1: inside (...), [...], or comma-separated {...}, postfix `(`, `[`, `?`
			// also continue across newlines.
			if p.delimDepth > 0 {
				switch next.Kind {
				case TokLParen:
					p.skipNewlines()
					expr = p.parseCallExpr(expr)
					continue
				case TokLBracket:
					p.skipNewlines()
					expr = p.parseIndexExpr(expr)
					continue
				case TokQuestion:
					p.skipNewlines()
					q := p.advance()
					expr = &TryExpr{
						X:    expr,
						Span: expr.NodeSpan().Merge(q.Span),
					}
					continue
				}
			}
			return expr
		case TokLBrace:
			path, ok := extractTypePath(expr)
			if !ok {
				return expr
			}
			if allowStructLit {
				expr = p.parseStructLit(path, expr.NodeSpan())
				continue
			}
			if p.looksLikeDisallowedStructLit() {
				p.errorf(
					"SHR-PARSE-STRUCTLIT-001",
					expr.NodeSpan().Merge(p.cur().Span),
					"bare struct literal is forbidden in control headers and contract clauses; wrap in parentheses `(...)`",
				)
				expr = p.parseStructLit(path, expr.NodeSpan())
				continue
			}
			return expr
		default:
			return expr
		}
	}
}

func (p *parser) parseCallExpr(callee Expr) *CallExpr {
	p.advance() // '('
	p.delimDepth++
	prevQuant := p.inQuantifierDomain
	p.inQuantifierDomain = false
	defer func() {
		p.inQuantifierDomain = prevQuant
		p.delimDepth--
	}()

	call := &CallExpr{
		Callee: callee,
		Span:   callee.NodeSpan(),
	}

	for {
		p.skipNewlines()
		if p.cur().Kind == TokRParen || p.cur().Kind == TokEOF || p.depthExceeded {
			break
		}
		startPos := p.pos
		arg := p.parseCallArg()
		if arg != nil {
			call.Args = append(call.Args, arg)
		}
		p.skipNewlines()
		if p.cur().Kind == TokComma {
			p.advance()
			continue
		}
		if p.cur().Kind == TokRParen || p.cur().Kind == TokEOF || p.depthExceeded {
			break
		}
		p.errorf("SHR-PARSE-SYNTAX-001", p.cur().Span, "expected `,` or `)` in call arguments, got %s", formatToken(p.cur()))
		if p.pos == startPos {
			p.advance()
		}
		p.recoverUntil(TokComma, TokRParen)
		if p.cur().Kind == TokComma {
			p.advance()
			continue
		}
		break
	}

	if !p.depthExceeded {
		if rp, ok := p.expect(TokRParen); ok {
			call.Span = call.Span.Merge(rp.Span)
		}
	}
	return call
}

func (p *parser) parseCallArg() *CallArg {
	argStart := p.cur().Span
	label := ""
	if p.cur().Kind == TokIdent && p.peek(1).Kind == TokColon {
		labelTok := p.advance()
		p.advance() // ':'
		p.skipNewlines()
		label = labelTok.Literal
	}

	mutable := false
	if p.cur().Kind == TokMut {
		p.advance()
		mutable = true
	}

	val := p.parseExpr(true)
	return &CallArg{
		Label:   label,
		Mutable: mutable,
		Value:   val,
		Span:    mergeNodeSpan(argStart, val),
	}
}

func (p *parser) parseIndexExpr(x Expr) *IndexExpr {
	p.advance() // '['
	p.delimDepth++
	prevQuant := p.inQuantifierDomain
	p.inQuantifierDomain = false
	p.skipNewlines()
	idx := p.parseExpr(true)
	p.skipNewlines()
	p.inQuantifierDomain = prevQuant
	p.delimDepth--
	span := mergeNodeSpan(x.NodeSpan(), idx)
	if !p.depthExceeded {
		if rb, ok := p.expect(TokRBracket); ok {
			span = span.Merge(rb.Span)
		}
	}
	return &IndexExpr{
		X:     x,
		Index: idx,
		Span:  span,
	}
}

func (p *parser) parseDotPostfix(x Expr) Expr {
	p.advance() // '.'
	memberTok, ok := p.expect(TokIdent)
	if !ok {
		return x
	}
	if memberTok.IsContextual("await") {
		return &AwaitExpr{
			X:    x,
			Span: x.NodeSpan().Merge(memberTok.Span),
		}
	}
	return &FieldExpr{
		X:     x,
		Field: memberTok.Literal,
		Span:  x.NodeSpan().Merge(memberTok.Span),
	}
}

func extractTypePath(expr Expr) ([]string, bool) {
	switch e := expr.(type) {
	case *IdentExpr:
		return []string{e.Name}, true
	case *FieldExpr:
		prefix, ok := extractTypePath(e.X)
		if !ok {
			return nil, false
		}
		return append(prefix, e.Field), true
	default:
		return nil, false
	}
}

// looksLikeDisallowedStructLit inspects a `{` token when allowStructLit is false
// to distinguish a bare struct literal (`Point { x: 1 }` or `Empty {} == e`)
// from a control-flow or declaration body block (`if cond { ... }`, `match x { ... }`).
func (p *parser) looksLikeDisallowedStructLit() bool {
	if p.cur().Kind != TokLBrace {
		return false
	}
	i := p.pos + 1
	for i < len(p.tokens) && p.tokens[i].Kind == TokNewline {
		i++
	}
	if i >= len(p.tokens) {
		return false
	}
	first := p.tokens[i]
	if first.Kind == TokIdent {
		j := i + 1
		for j < len(p.tokens) && p.tokens[j].Kind == TokNewline {
			j++
		}
		return j < len(p.tokens) && p.tokens[j].Kind == TokColon
	}
	if first.Kind == TokRBrace {
		// Only treat a following operator as an expression continuation if it appears
		// on the SAME line immediately after `}` AND a control/declaration body `{`,
		// header clause, or top-level boundary follows (so `if done {}\n-x`,
		// `if done {}.foo()`, `f(if done {} + 1)`, and `(match x {} - 1)` are never
		// misclassified as empty struct literals).
		if i+1 < len(p.tokens) && isExprContinuation(p.tokens[i+1]) {
			return p.hasHeaderBoundaryAfter(i + 1)
		}
		return false
	}
	return false
}

func (p *parser) hasHeaderBoundaryAfter(start int) bool {
	paren := 0
	brack := 0
	for j := start; j < len(p.tokens); j++ {
		tok := p.tokens[j]
		switch tok.Kind {
		case TokLParen:
			paren++
		case TokRParen:
			if paren == 0 {
				return false
			}
			paren--
		case TokLBracket:
			brack++
		case TokRBracket:
			if brack == 0 {
				return false
			}
			brack--
		case TokLBrace:
			if paren == 0 && brack == 0 {
				return true
			}
		case TokRBrace, TokComma, TokSemicolon:
			if paren == 0 && brack == 0 {
				return false
			}
		case TokNewline:
			if paren == 0 && brack == 0 {
				k := j + 1
				for k < len(p.tokens) && p.tokens[k].Kind == TokNewline {
					k++
				}
				if k >= len(p.tokens) {
					return p.delimDepth == 0
				}
				next := p.tokens[k]
				if next.Kind == TokLBrace || isHeaderClauseTok(next) {
					return true
				}
				if p.delimDepth == 0 && (next.Kind == TokEOF || isTopLevelStartTok(next)) {
					return true
				}
				return false
			}
		case TokEOF:
			return paren == 0 && brack == 0 && p.delimDepth == 0
		}
	}
	return false
}

func isHeaderClauseTok(tok Token) bool {
	return tok.IsContextual("requires") ||
		tok.IsContextual("ensures") ||
		tok.IsContextual("invariant") ||
		tok.IsContextual("decreases") ||
		tok.IsContextual("effects") ||
		tok.IsContextual("where")
}

func isTopLevelStartTok(tok Token) bool {
	return tok.Kind == TokFn ||
		tok.Kind == TokAttr ||
		tok.IsContextual("pub") ||
		tok.IsContextual("struct") ||
		tok.IsContextual("enum") ||
		tok.IsContextual("type") ||
		tok.IsContextual("const") ||
		tok.IsContextual("effect") ||
		tok.IsContextual("interface") ||
		tok.IsContextual("impl") ||
		tok.IsContextual("actor")
}

func isExprContinuation(tok Token) bool {
	if tok.IsContextual("implies") {
		return true
	}
	switch tok.Kind {
	case TokEq, TokNeq, TokLt, TokLe, TokGt, TokGe,
		TokPlus, TokMinus, TokStar, TokSlash, TokPercent,
		TokAnd, TokOr, TokDot, TokQuestion, TokRange:
		return true
	default:
		return false
	}
}

func (p *parser) parseStructLit(path []string, startSpan Span) *StructLit {
	p.advance() // '{'
	p.delimDepth++
	prevQuant := p.inQuantifierDomain
	p.inQuantifierDomain = false
	defer func() {
		p.inQuantifierDomain = prevQuant
		p.delimDepth--
	}()

	lit := &StructLit{
		TypePath: path,
		Span:     startSpan,
	}

	for {
		p.skipNewlines()
		if p.cur().Kind == TokRBrace || p.cur().Kind == TokEOF || p.depthExceeded {
			break
		}
		startPos := p.pos

		nameTok, ok := p.expect(TokIdent)
		if !ok {
			if p.pos == startPos {
				p.advance()
			}
			p.recoverUntil(TokComma, TokRBrace)
			if p.cur().Kind == TokComma {
				p.advance()
				continue
			}
			break
		}

		field := &StructLitField{
			Name: nameTok.Literal,
			Span: nameTok.Span,
		}
		if _, ok := p.expect(TokColon); ok {
			p.skipNewlines()
			field.Value = p.parseExpr(true)
			field.Span = mergeNodeSpan(field.Span, field.Value)
		}
		lit.Fields = append(lit.Fields, field)

		p.skipNewlines()
		if p.cur().Kind == TokComma {
			p.advance()
			continue
		}
		if p.cur().Kind == TokRBrace || p.cur().Kind == TokEOF || p.depthExceeded {
			break
		}
		p.errorf("SHR-PARSE-SYNTAX-001", p.cur().Span, "expected `,` or `}` in struct literal, got %s", formatToken(p.cur()))
		if p.pos == startPos {
			p.advance()
		}
		p.recoverUntil(TokComma, TokRBrace)
		if p.cur().Kind == TokComma {
			p.advance()
			continue
		}
		break
	}

	if !p.depthExceeded {
		if rb, ok := p.expect(TokRBrace); ok {
			lit.Span = lit.Span.Merge(rb.Span)
		}
	}
	return lit
}

func (p *parser) parsePrimary(allowStructLit bool) Expr {
	tok := p.cur()
	switch tok.Kind {
	case TokInt:
		p.advance()
		return &IntLit{Raw: tok.Literal, Span: tok.Span}
	case TokFloat:
		p.advance()
		return &FloatLit{Raw: tok.Literal, Span: tok.Span}
	case TokTrue:
		p.advance()
		return &BoolLit{Value: true, Span: tok.Span}
	case TokFalse:
		p.advance()
		return &BoolLit{Value: false, Span: tok.Span}
	case TokString:
		p.advance()
		return &StringLit{Raw: tok.Literal, Multiline: false, Span: tok.Span}
	case TokMultilineString:
		p.advance()
		return &StringLit{Raw: tok.Literal, Multiline: true, Span: tok.Span}
	case TokSelf:
		p.advance()
		return &SelfExpr{Span: tok.Span}
	case TokReturn:
		retTok := p.advance()
		switch p.cur().Kind {
		case TokNewline, TokRBrace, TokComma, TokRParen, TokRBracket, TokSemicolon, TokEOF:
			return &ReturnExpr{Span: retTok.Span}
		default:
			val := p.parseExpr(allowStructLit)
			return &ReturnExpr{
				Value: val,
				Span:  mergeNodeSpan(retTok.Span, val),
			}
		}
	case TokIf:
		return p.parseIfExpr()
	case TokMatch:
		return p.parseMatchExpr()
	case TokWith:
		return p.parseWithExpr(nil)
	case TokAttr:
		attrs := p.parseAttrs()
		if p.cur().Kind == TokWith {
			return p.parseWithExpr(attrs)
		}
		p.errorf("SHR-PARSE-SYNTAX-001", attrs[0].Span, "attributes in expression position are only allowed on `with` expressions")
		if p.cur().Kind == TokEOF || p.cur().Kind == TokRBrace {
			return nil
		}
		return p.parsePrimary(allowStructLit)
	case TokSpawn:
		spawnTok := p.advance()
		body := p.parseBlock()
		return &SpawnExpr{
			Body: body,
			Span: mergeNodeSpan(spawnTok.Span, body),
		}
	case TokLBracket:
		return p.parseListLit()
	case TokLBrace:
		return p.parseBlock()
	case TokLParen:
		return p.parseParenOrUnitOrClosure(allowStructLit)
	case TokIdent:
		if p.isQuantifier() {
			return p.parseQuantifier(allowStructLit)
		}
		if p.isTaskScope() {
			taskTok := p.advance()
			p.advance() // 'scope'
			p.skipNewlines()
			body := p.parseBlock()
			return &TaskScopeExpr{
				Body: body,
				Span: mergeNodeSpan(taskTok.Span, body),
			}
		}
		p.advance()
		return &IdentExpr{Name: tok.Literal, Span: tok.Span}
	default:
		p.errorf("SHR-PARSE-SYNTAX-001", tok.Span, "expected expression, got %s", formatToken(tok))
		return nil
	}
}

func (p *parser) isTaskScope() bool {
	if !p.cur().IsContextual("task") || !p.peek(1).IsContextual("scope") {
		return false
	}
	i := p.pos + 2
	for i < len(p.tokens) && p.tokens[i].Kind == TokNewline {
		i++
	}
	return i < len(p.tokens) && p.tokens[i].Kind == TokLBrace
}

func (p *parser) parseIfExpr() *IfExpr {
	if !p.enterDepth() {
		return nil
	}
	defer p.leaveDepth()

	ifTok := p.advance()
	expr := &IfExpr{
		Span: ifTok.Span,
	}

	expr.Cond = p.parseExpr(false)
	expr.Span = mergeNodeSpan(expr.Span, expr.Cond)

	if p.cur().Kind == TokNewline && p.peekNonNL(0).Kind == TokLBrace {
		p.skipNewlines()
	}
	expr.Then = p.parseBlock()
	expr.Span = mergeNodeSpan(expr.Span, expr.Then)

	// Rule 3: next line starting with `else` continues the `if` expression.
	if p.cur().Kind == TokElse || (p.cur().Kind == TokNewline && p.peekNonNL(0).Kind == TokElse) {
		p.skipNewlines()
		p.advance() // 'else'
		if p.cur().Kind == TokIf {
			expr.Else = p.parseIfExpr()
		} else {
			if p.cur().Kind == TokNewline && p.peekNonNL(0).Kind == TokLBrace {
				p.skipNewlines()
			}
			expr.Else = p.parseBlock()
		}
		expr.Span = mergeNodeSpan(expr.Span, expr.Else)
	}

	return expr
}

func (p *parser) parseMatchExpr() *MatchExpr {
	matchTok := p.advance()
	expr := &MatchExpr{
		Span: matchTok.Span,
	}

	expr.Scrutinee = p.parseExpr(false)
	expr.Span = mergeNodeSpan(expr.Span, expr.Scrutinee)

	if p.cur().Kind == TokNewline && p.peekNonNL(0).Kind == TokLBrace {
		p.skipNewlines()
	}
	if _, ok := p.expect(TokLBrace); !ok {
		return expr
	}
	p.delimDepth++
	prevQuant := p.inQuantifierDomain
	p.inQuantifierDomain = false
	defer func() {
		p.inQuantifierDomain = prevQuant
		p.delimDepth--
	}()

	for {
		p.skipNewlines()
		if p.cur().Kind == TokRBrace || p.cur().Kind == TokEOF || p.depthExceeded {
			break
		}
		startPos := p.pos

		arm := p.parseMatchArm()
		if arm != nil {
			expr.Arms = append(expr.Arms, arm)
		}

		if p.cur().Kind == TokComma {
			p.advance()
			continue
		}
		if p.cur().Kind == TokNewline && p.peekNonNL(0).Kind == TokComma {
			p.skipNewlines()
			p.advance()
			continue
		}
		if p.peekNonNL(0).Kind == TokRBrace || p.peekNonNL(0).Kind == TokEOF || p.depthExceeded {
			p.skipNewlines()
			break
		}
		// Allow omitting comma after a `{ ... }` block arm body.
		if arm != nil {
			if _, isBlock := arm.Body.(*BlockExpr); isBlock {
				continue
			}
		}
		p.errorf("SHR-PARSE-SYNTAX-001", p.cur().Span, "expected `,` or `}` after match arm, got %s", formatToken(p.cur()))
		if p.pos == startPos {
			p.advance()
		}
		p.recoverUntil(TokComma, TokRBrace, TokNewline)
		if p.cur().Kind == TokComma {
			p.advance()
		}
	}

	if !p.depthExceeded {
		if rb, ok := p.expect(TokRBrace); ok {
			expr.Span = expr.Span.Merge(rb.Span)
		}
	}
	return expr
}

func (p *parser) parseMatchArm() *MatchArm {
	armStart := p.cur().Span
	arm := &MatchArm{
		Span: armStart,
	}

	pat := p.parsePattern()
	if pat != nil {
		arm.Patterns = append(arm.Patterns, pat)
		arm.Span = arm.Span.Merge(pat.NodeSpan())
	}

	for p.cur().Kind == TokPipe || (p.cur().Kind == TokNewline && p.peekNonNL(0).Kind == TokPipe) {
		p.skipNewlines()
		p.advance() // '|'
		p.skipNewlines()
		nextPat := p.parsePattern()
		if nextPat != nil {
			arm.Patterns = append(arm.Patterns, nextPat)
			arm.Span = arm.Span.Merge(nextPat.NodeSpan())
		}
	}

	if _, ok := p.expect(TokFatArrow); ok {
		p.skipNewlines()
		prevMatchArm := p.inMatchArm
		p.inMatchArm = true
		arm.Body = p.parseExpr(true)
		p.inMatchArm = prevMatchArm
		arm.Span = mergeNodeSpan(arm.Span, arm.Body)
	}
	return arm
}

func (p *parser) parseWithExpr(attrs []*Attr) *WithExpr {
	withTok := p.advance()
	span := withTok.Span
	if len(attrs) > 0 {
		span = attrs[0].Span.Merge(span)
	}
	expr := &WithExpr{
		Attrs: attrs,
		Span:  span,
	}

	if _, ok := p.expect(TokLBrace); ok {
		p.delimDepth++
		prevQuant := p.inQuantifierDomain
		p.inQuantifierDomain = false
		for {
			p.skipNewlines()
			if p.cur().Kind == TokRBrace || p.cur().Kind == TokEOF || p.depthExceeded {
				break
			}
			startPos := p.pos

			effTok, ok := p.expect(TokIdent)
			if !ok {
				if p.pos == startPos {
					p.advance()
				}
				p.recoverUntil(TokComma, TokRBrace)
				if p.cur().Kind == TokComma {
					p.advance()
					continue
				}
				break
			}

			binding := &WithBinding{
				Effect: effTok.Literal,
				Span:   effTok.Span,
			}
			if _, ok := p.expect(TokColon); ok {
				p.skipNewlines()
				binding.Handler = p.parseExpr(true)
				binding.Span = mergeNodeSpan(binding.Span, binding.Handler)
			}
			expr.Bindings = append(expr.Bindings, binding)

			p.skipNewlines()
			if p.cur().Kind == TokComma {
				p.advance()
				continue
			}
			if p.cur().Kind == TokRBrace || p.cur().Kind == TokEOF || p.depthExceeded {
				break
			}
			p.errorf("SHR-PARSE-SYNTAX-001", p.cur().Span, "expected `,` or `}` in `with` bindings, got %s", formatToken(p.cur()))
			if p.pos == startPos {
				p.advance()
			}
			p.recoverUntil(TokComma, TokRBrace)
			if p.cur().Kind == TokComma {
				p.advance()
				continue
			}
			break
		}
		p.inQuantifierDomain = prevQuant
		p.delimDepth--
		if !p.depthExceeded {
			if rb, ok := p.expect(TokRBrace); ok {
				expr.Span = expr.Span.Merge(rb.Span)
			}
		}
	}

	if p.cur().Kind == TokNewline && p.peekNonNL(0).Kind == TokLBrace {
		p.skipNewlines()
	}
	expr.Body = p.parseBlock()
	expr.Span = mergeNodeSpan(expr.Span, expr.Body)
	return expr
}

func (p *parser) parseListLit() *ListLit {
	lb := p.advance()
	p.delimDepth++
	prevQuant := p.inQuantifierDomain
	p.inQuantifierDomain = false
	defer func() {
		p.inQuantifierDomain = prevQuant
		p.delimDepth--
	}()

	lit := &ListLit{
		Span: lb.Span,
	}

	for {
		p.skipNewlines()
		if p.cur().Kind == TokRBracket || p.cur().Kind == TokEOF || p.depthExceeded {
			break
		}
		startPos := p.pos
		elem := p.parseExpr(true)
		if elem != nil {
			lit.Elements = append(lit.Elements, elem)
		}
		p.skipNewlines()
		if p.cur().Kind == TokComma {
			p.advance()
			continue
		}
		if p.cur().Kind == TokRBracket || p.cur().Kind == TokEOF || p.depthExceeded {
			break
		}
		p.errorf("SHR-PARSE-SYNTAX-001", p.cur().Span, "expected `,` or `]` in list literal, got %s", formatToken(p.cur()))
		if p.pos == startPos {
			p.advance()
		}
		p.recoverUntil(TokComma, TokRBracket)
		if p.cur().Kind == TokComma {
			p.advance()
			continue
		}
		break
	}

	if !p.depthExceeded {
		if rb, ok := p.expect(TokRBracket); ok {
			lit.Span = lit.Span.Merge(rb.Span)
		}
	}
	return lit
}

func (p *parser) parseParenOrUnitOrClosure(allowStructLit bool) Expr {
	if p.looksLikeClosure() {
		return p.parseClosureExpr(allowStructLit)
	}

	lp := p.advance() // '('
	p.delimDepth++
	prevQuant := p.inQuantifierDomain
	p.inQuantifierDomain = false
	p.skipNewlines()
	if p.cur().Kind == TokRParen {
		rp := p.advance()
		p.inQuantifierDomain = prevQuant
		p.delimDepth--
		return &UnitLit{
			Span: lp.Span.Merge(rp.Span),
		}
	}

	inner := p.parseExpr(true)
	p.skipNewlines()
	p.inQuantifierDomain = prevQuant
	p.delimDepth--
	span := mergeNodeSpan(lp.Span, inner)
	if !p.depthExceeded {
		if rp, ok := p.expect(TokRParen); ok {
			span = span.Merge(rp.Span)
		}
	}
	return &ParenExpr{
		Inner: inner,
		Span:  span,
	}
}

// looksLikeClosure performs side-effect-free lookahead from `(` to determine
// whether the parenthesized token sequence is a closure `(p1, p2: T) => body`.
func (p *parser) looksLikeClosure() bool {
	if p.inQuantifierDomain || p.cur().Kind != TokLParen {
		return false
	}

	i := p.pos + 1
	skipNL := func() {
		for i < len(p.tokens) && p.tokens[i].Kind == TokNewline {
			i++
		}
	}

	skipNL()
	if i < len(p.tokens) && p.tokens[i].Kind == TokRParen {
		return i+1 < len(p.tokens) && p.tokens[i+1].Kind == TokFatArrow
	}

	for i < len(p.tokens) {
		skipNL()
		if i < len(p.tokens) && p.tokens[i].Kind == TokRParen {
			break
		}
		if i >= len(p.tokens) || p.tokens[i].Kind != TokIdent {
			return false
		}
		i++
		skipNL()

		if i < len(p.tokens) && p.tokens[i].Kind == TokColon {
			i++
			// Advance over the type annotation respecting nested delimiters.
			angleDepth := 0
			parenDepth := 0
			braceDepth := 0
			bracketDepth := 0
			for i < len(p.tokens) {
				k := p.tokens[i].Kind
				if k == TokEOF {
					return false
				}
				if angleDepth == 0 && parenDepth == 0 && braceDepth == 0 && bracketDepth == 0 {
					if k == TokComma || k == TokRParen {
						break
					}
				}
				switch k {
				case TokLt:
					angleDepth++
				case TokGt:
					if angleDepth > 0 {
						angleDepth--
					}
				case TokLParen:
					parenDepth++
				case TokRParen:
					if parenDepth > 0 {
						parenDepth--
					}
				case TokLBrace:
					braceDepth++
				case TokRBrace:
					if braceDepth > 0 {
						braceDepth--
					}
				case TokLBracket:
					bracketDepth++
				case TokRBracket:
					if bracketDepth > 0 {
						bracketDepth--
					}
				}
				i++
			}
		}

		skipNL()
		if i < len(p.tokens) && p.tokens[i].Kind == TokComma {
			i++
			continue
		}
		if i < len(p.tokens) && p.tokens[i].Kind == TokRParen {
			break
		}
		return false
	}

	if i >= len(p.tokens) || p.tokens[i].Kind != TokRParen {
		return false
	}
	return i+1 < len(p.tokens) && p.tokens[i+1].Kind == TokFatArrow
}

func (p *parser) parseClosureExpr(allowStructLit bool) *ClosureExpr {
	lp := p.advance() // '('
	p.delimDepth++
	closure := &ClosureExpr{
		Span: lp.Span,
	}

	for {
		p.skipNewlines()
		if p.cur().Kind == TokRParen || p.cur().Kind == TokEOF {
			break
		}
		startPos := p.pos
		nameTok, ok := p.expect(TokIdent)
		if !ok {
			if p.pos == startPos {
				p.advance()
			}
			p.recoverUntil(TokComma, TokRParen)
			if p.cur().Kind == TokComma {
				p.advance()
				continue
			}
			break
		}
		param := &ClosureParam{
			Name: nameTok.Literal,
			Span: nameTok.Span,
		}
		if p.cur().Kind == TokColon {
			p.advance()
			p.skipNewlines()
			param.Type = p.parseTypeExpr()
			param.Span = mergeNodeSpan(param.Span, param.Type)
		}
		closure.Params = append(closure.Params, param)

		p.skipNewlines()
		if p.cur().Kind == TokComma {
			p.advance()
			continue
		}
		if p.cur().Kind == TokRParen || p.cur().Kind == TokEOF {
			break
		}
		break
	}

	p.delimDepth--
	if !p.depthExceeded {
		if rp, ok := p.expect(TokRParen); ok {
			closure.Span = closure.Span.Merge(rp.Span)
		}
		if _, ok := p.expect(TokFatArrow); ok {
			p.skipNewlines()
			closure.Body = p.parseExpr(allowStructLit)
			closure.Span = mergeNodeSpan(closure.Span, closure.Body)
		}
	}
	return closure
}

// -----------------------------------------------------------------------------
// Patterns
// -----------------------------------------------------------------------------

func (p *parser) parsePattern() Pattern {
	if !p.enterDepth() {
		return nil
	}
	defer p.leaveDepth()

	tok := p.cur()
	switch tok.Kind {
	case TokTrue, TokFalse:
		p.advance()
		return &LiteralPattern{
			Literal: &BoolLit{Value: tok.Kind == TokTrue, Span: tok.Span},
			Span:    tok.Span,
		}
	case TokInt:
		p.advance()
		return &LiteralPattern{
			Literal: &IntLit{Raw: tok.Literal, Span: tok.Span},
			Span:    tok.Span,
		}
	case TokFloat:
		p.advance()
		return &LiteralPattern{
			Literal: &FloatLit{Raw: tok.Literal, Span: tok.Span},
			Span:    tok.Span,
		}
	case TokString, TokMultilineString:
		p.advance()
		return &LiteralPattern{
			Literal: &StringLit{Raw: tok.Literal, Multiline: tok.Kind == TokMultilineString, Span: tok.Span},
			Span:    tok.Span,
		}
	case TokMinus:
		minusTok := p.advance()
		switch p.cur().Kind {
		case TokInt:
			numTok := p.advance()
			return &LiteralPattern{
				Negated: true,
				Literal: &IntLit{Raw: numTok.Literal, Span: numTok.Span},
				Span:    minusTok.Span.Merge(numTok.Span),
			}
		case TokFloat:
			numTok := p.advance()
			return &LiteralPattern{
				Negated: true,
				Literal: &FloatLit{Raw: numTok.Literal, Span: numTok.Span},
				Span:    minusTok.Span.Merge(numTok.Span),
			}
		default:
			p.errorf("SHR-PARSE-SYNTAX-001", p.cur().Span, "expected numeric literal after `-` in pattern, got %s", formatToken(p.cur()))
			return nil
		}
	case TokIdent:
		first := p.advance()
		if first.Literal == "_" {
			return &WildcardPattern{Span: first.Span}
		}

		path := []string{first.Literal}
		span := first.Span
		for p.cur().Kind == TokDot {
			p.advance()
			seg, ok := p.expect(TokIdent)
			if !ok {
				break
			}
			path = append(path, seg.Literal)
			span = span.Merge(seg.Span)
		}

		if p.cur().Kind == TokLParen {
			p.advance() // '('
			p.delimDepth++
			var args []Pattern
			for {
				p.skipNewlines()
				if p.cur().Kind == TokRParen || p.cur().Kind == TokEOF || p.depthExceeded {
					break
				}
				startPos := p.pos
				arg := p.parsePattern()
				if arg != nil {
					args = append(args, arg)
				}
				p.skipNewlines()
				if p.cur().Kind == TokComma {
					p.advance()
					continue
				}
				if p.cur().Kind == TokRParen || p.cur().Kind == TokEOF || p.depthExceeded {
					break
				}
				p.errorf("SHR-PARSE-SYNTAX-001", p.cur().Span, "expected `,` or `)` in variant pattern, got %s", formatToken(p.cur()))
				if p.pos == startPos {
					p.advance()
				}
				p.recoverUntil(TokComma, TokRParen)
				if p.cur().Kind == TokComma {
					p.advance()
					continue
				}
				break
			}
			p.delimDepth--
			if !p.depthExceeded {
				if rp, ok := p.expect(TokRParen); ok {
					span = span.Merge(rp.Span)
				}
			}
			return &VariantPattern{
				Path:      path,
				Args:      args,
				HasParens: true,
				Span:      span,
			}
		}

		if len(path) > 1 {
			return &VariantPattern{
				Path:      path,
				HasParens: false,
				Span:      span,
			}
		}
		return &IdentPattern{
			Name: first.Literal,
			Span: first.Span,
		}
	default:
		p.errorf("SHR-PARSE-SYNTAX-001", tok.Span, "expected pattern, got %s", formatToken(tok))
		return nil
	}
}

// -----------------------------------------------------------------------------
// Recovery Helpers
// -----------------------------------------------------------------------------

func (p *parser) recoverUntil(stops ...TokenKind) {
	for p.cur().Kind != TokEOF {
		k := p.cur().Kind
		for _, stop := range stops {
			if k == stop {
				return
			}
		}
		p.advance()
	}
}

func (p *parser) recoverToNextLine() {
	for p.cur().Kind != TokEOF && p.cur().Kind != TokNewline {
		p.advance()
	}
}
