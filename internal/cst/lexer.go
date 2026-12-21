package cst

import (
	"fmt"
	"strings"
	"unicode/utf8"
)

type lexer struct {
	file   string
	src    string
	offset int
	line   int
	col    int
	tokens []Token
	diags  []Diagnostic
}

// Lex tokenizes a Sheer source file into a slice of Tokens ending with TokEOF,
// together with any lexical diagnostics. Line endings are normalized from CRLF
// and lone CR to LF deterministically and idempotently.
func Lex(filename, src string) ([]Token, []Diagnostic) {
	normalized := strings.ReplaceAll(src, "\r\n", "\n")
	normalized = strings.ReplaceAll(normalized, "\r", "\n")
	l := &lexer{
		file: filename,
		src:  normalized,
		line: 1,
		col:  1,
	}
	l.run()
	return l.tokens, l.diags
}

func (l *lexer) pos() Pos {
	return Pos{
		Offset: l.offset,
		Line:   l.line,
		Column: l.col,
	}
}

func (l *lexer) emit(kind TokenKind, lit string, start Pos) {
	l.tokens = append(l.tokens, Token{
		Kind:    kind,
		Literal: lit,
		Span:    Span{Start: start, End: l.pos()},
	})
}

func (l *lexer) errorf(code string, start Pos, format string, args ...any) {
	l.diags = append(l.diags, Diagnostic{
		Code:     code,
		Severity: SeverityError,
		File:     l.file,
		Span:     Span{Start: start, End: l.pos()},
		Message:  fmt.Sprintf(format, args...),
	})
}

func (l *lexer) advanceByte() byte {
	b := l.src[l.offset]
	l.offset++
	if b == '\n' {
		l.line++
		l.col = 1
	} else {
		l.col++
	}
	return b
}

func (l *lexer) advanceRune() (rune, int) {
	r, size := utf8.DecodeRuneInString(l.src[l.offset:])
	l.offset += size
	if r == '\n' {
		l.line++
		l.col = 1
	} else {
		l.col++
	}
	return r, size
}

func (l *lexer) advanceRuneChecked() (rune, int, bool) {
	start := l.pos()
	if l.src[l.offset] == 0 {
		l.advanceByte()
		l.errorf("SHR-LEX-UTF8-001", start, "NUL byte is not allowed in Sheer source files")
		return 0, 1, false
	}
	r, size := l.advanceRune()
	if r == utf8.RuneError && size == 1 {
		l.errorf("SHR-LEX-UTF8-001", start, "invalid UTF-8 byte sequence 0x%02X", l.src[start.Offset])
		return r, size, false
	}
	return r, size, true
}

func (l *lexer) peek(delta int) byte {
	idx := l.offset + delta
	if idx < 0 || idx >= len(l.src) {
		return 0
	}
	return l.src[idx]
}

func (l *lexer) run() {
	// Reject UTF-8 BOM at start of file with a single diagnostic and skip it cleanly.
	if strings.HasPrefix(l.src, "\xEF\xBB\xBF") {
		start := l.pos()
		l.advanceRune()
		l.errorf("SHR-LEX-UTF8-001", start, "UTF-8 BOM is not allowed in Sheer source files")
	}

	n := len(l.src)
	for l.offset < n {
		c := l.src[l.offset]

		// Horizontal whitespace.
		if c == ' ' || c == '\t' {
			l.advanceByte()
			continue
		}

		// Newline token (preserved so the parser can track line terminators and blank lines).
		if c == '\n' {
			start := l.pos()
			l.advanceByte()
			l.emit(TokNewline, "\n", start)
			continue
		}

		// Forbidden prose comments: // and /* ... */.
		if c == '/' && l.peek(1) == '/' {
			l.lexForbiddenLineComment()
			continue
		}
		if c == '/' && l.peek(1) == '*' {
			l.lexForbiddenBlockComment()
			continue
		}

		// Triple-quoted multiline string literal """...""".
		if c == '"' && l.peek(1) == '"' && l.peek(2) == '"' {
			l.lexMultilineString()
			continue
		}

		// Standard double-quoted string literal "...".
		if c == '"' {
			l.lexString()
			continue
		}

		// Numeric literals (Int / Float).
		if isDigit(c) {
			l.lexNumber()
			continue
		}

		// Attributes: @ident.
		if c == '@' {
			l.lexAttr()
			continue
		}

		// Identifiers and hard keywords.
		if isIdentStart(c) {
			l.lexIdentOrKeyword()
			continue
		}

		// Operators and delimiters.
		l.lexPunctOrOp()
	}

	eofPos := l.pos()
	l.tokens = append(l.tokens, Token{
		Kind:    TokEOF,
		Literal: "",
		Span:    Span{Start: eofPos, End: eofPos},
	})
}

func (l *lexer) lexForbiddenLineComment() {
	start := l.pos()
	l.advanceByte() // '/'
	l.advanceByte() // '/'
	for l.offset < len(l.src) && l.src[l.offset] != '\n' {
		l.advanceRuneChecked()
	}
	l.errorf("SHR-LEX-COMMENT-001", start, "prose comment `//` is forbidden; use @doc or @why instead")
}

func (l *lexer) lexForbiddenBlockComment() {
	start := l.pos()
	l.advanceByte() // '/'
	l.advanceByte() // '*'
	for l.offset < len(l.src) {
		if l.src[l.offset] == '*' && l.peek(1) == '/' {
			l.advanceByte()
			l.advanceByte()
			break
		}
		l.advanceRuneChecked()
	}
	l.errorf("SHR-LEX-COMMENT-002", start, "prose comment `/* ... */` is forbidden; use @doc or @why instead")
}

// lexMultilineString lexes a raw multi-line doc string literal (`"""..."""`).
// Multi-line strings are intentionally raw: no escape sequences or `${...}`
// interpolations are processed inside `"""..."""`. Line endings are normalized
// to LF before lexing, and invalid UTF-8 sequences or NUL bytes are rejected
// with SHR-LEX-UTF8-001.
func (l *lexer) lexMultilineString() {
	start := l.pos()
	l.advanceByte() // '"'
	l.advanceByte() // '"'
	l.advanceByte() // '"'

	for l.offset < len(l.src) {
		if l.src[l.offset] == '"' && l.peek(1) == '"' && l.peek(2) == '"' {
			l.advanceByte()
			l.advanceByte()
			l.advanceByte()
			l.emit(TokMultilineString, l.src[start.Offset:l.offset], start)
			return
		}
		l.advanceRuneChecked()
	}

	l.errorf("SHR-LEX-STR-001", start, "unterminated multiline string literal")
	l.emit(TokIllegal, l.src[start.Offset:l.offset], start)
}

func (l *lexer) lexString() {
	start := l.pos()
	l.advanceByte() // opening '"'

	for l.offset < len(l.src) {
		c := l.src[l.offset]
		if c == '"' {
			l.advanceByte()
			l.emit(TokString, l.src[start.Offset:l.offset], start)
			return
		}
		if c == '\n' {
			l.errorf("SHR-LEX-STR-001", start, "unterminated string literal")
			l.emit(TokIllegal, l.src[start.Offset:l.offset], start)
			return
		}
		if c == '\\' {
			escStart := l.pos()
			l.advanceByte() // '\'
			if l.offset >= len(l.src) || l.src[l.offset] == '\n' {
				l.errorf("SHR-LEX-STR-001", start, "unterminated string literal")
				l.emit(TokIllegal, l.src[start.Offset:l.offset], start)
				return
			}
			esc, _, ok := l.advanceRuneChecked()
			if !ok {
				continue
			}
			switch esc {
			case '"', '\\', 'n', 'r', 't', '0', '$':
				// valid escape
			default:
				l.errorf("SHR-LEX-STR-002", escStart, "invalid escape sequence `\\%c` in string literal", esc)
			}
			continue
		}
		if c == '$' && l.peek(1) == '{' {
			interpStart := l.pos()
			l.advanceByte() // '$'
			l.advanceByte() // '{'
			contentStart := l.offset
			closed := false
			hasUTF8Err := false
			for l.offset < len(l.src) {
				ch := l.src[l.offset]
				if ch == '}' {
					content := l.src[contentStart:l.offset]
					l.advanceByte() // '}'
					closed = true
					if !hasUTF8Err && !isValidInterpolationPath(content) {
						l.errorf("SHR-LEX-STR-002", interpStart, "string interpolation only supports identifiers and field paths (`${var.field}`)")
					}
					break
				}
				if ch == '"' || ch == '\n' {
					break
				}
				if _, _, ok := l.advanceRuneChecked(); !ok {
					hasUTF8Err = true
				}
			}
			if !closed {
				l.errorf("SHR-LEX-STR-002", interpStart, "unterminated string interpolation `${...}`")
			}
			continue
		}
		l.advanceRuneChecked()
	}

	l.errorf("SHR-LEX-STR-001", start, "unterminated string literal")
	l.emit(TokIllegal, l.src[start.Offset:l.offset], start)
}

// isValidInterpolationPath validates that content inside `${...}` matches
// <ident_or_self>(.<ident>)* where the first segment is a valid identifier or `self`
// (not any other hard keyword), and each subsequent segment is a valid identifier
// (not a hard keyword and not a forbidden member name such as `await`).
func isValidInterpolationPath(content string) bool {
	if content == "" {
		return false
	}
	parts := strings.Split(content, ".")
	for idx, seg := range parts {
		if !isValidIdent(seg) {
			return false
		}
		if idx == 0 {
			if _, isHard := LookupHardKeyword(seg); isHard && seg != "self" {
				return false
			}
		} else {
			if _, isHard := LookupHardKeyword(seg); isHard {
				return false
			}
			if IsForbiddenMemberName(seg) {
				return false
			}
		}
	}
	return true
}

func (l *lexer) hasFractionalPart() bool {
	if l.offset >= len(l.src) || l.src[l.offset] != '.' {
		return false
	}
	// Treat '.' as decimal point when followed by a digit, or by one or more
	// underscores followed by a digit (so `1._5` is diagnosed as an invalid float
	// literal rather than field access, while `0..<n` and `1.abs()` remain intact).
	delta := 1
	for l.peek(delta) == '_' {
		delta++
	}
	return isDigit(l.peek(delta))
}

func validateNumberLit(lit string, isFloat bool) (string, bool) {
	intPart := lit
	fracPart := ""
	if isFloat {
		intPart, fracPart, _ = strings.Cut(lit, ".")
	}

	if len(intPart) > 1 && intPart[0] == '0' {
		return fmt.Sprintf("leading zeros are not allowed in numeric literal %q", lit), false
	}
	if strings.HasSuffix(intPart, "_") {
		if isFloat {
			return fmt.Sprintf("underscore is not allowed immediately before decimal point in numeric literal %q", lit), false
		}
		return fmt.Sprintf("trailing underscore is not allowed in numeric literal %q", lit), false
	}
	if strings.Contains(intPart, "__") {
		return fmt.Sprintf("consecutive underscores are not allowed in numeric literal %q", lit), false
	}

	if isFloat {
		if strings.HasPrefix(fracPart, "_") {
			return fmt.Sprintf("underscore is not allowed immediately after decimal point in numeric literal %q", lit), false
		}
		if strings.HasSuffix(fracPart, "_") {
			return fmt.Sprintf("trailing underscore is not allowed in numeric literal %q", lit), false
		}
		if strings.Contains(fracPart, "__") {
			return fmt.Sprintf("consecutive underscores are not allowed in numeric literal %q", lit), false
		}
	}

	return "", true
}

func (l *lexer) lexNumber() {
	start := l.pos()
	l.advanceByte()
	for l.offset < len(l.src) && (isDigit(l.src[l.offset]) || l.src[l.offset] == '_') {
		l.advanceByte()
	}
	// Only treat '.' as a decimal point when followed by a digit (or `_`+digit),
	// so range expressions like `0..<n` lex as TokInt, TokRange, TokIdent.
	if l.hasFractionalPart() {
		l.advanceByte() // '.'
		for l.offset < len(l.src) && (isDigit(l.src[l.offset]) || l.src[l.offset] == '_') {
			l.advanceByte()
		}
		lit := l.src[start.Offset:l.offset]
		if msg, ok := validateNumberLit(lit, true); !ok {
			l.errorf("SHR-LEX-NUM-001", start, "%s", msg)
		}
		l.emit(TokFloat, lit, start)
		return
	}
	lit := l.src[start.Offset:l.offset]
	if msg, ok := validateNumberLit(lit, false); !ok {
		l.errorf("SHR-LEX-NUM-001", start, "%s", msg)
	}
	l.emit(TokInt, lit, start)
}

func (l *lexer) lexAttr() {
	start := l.pos()
	l.advanceByte() // '@'
	if l.offset < len(l.src) && isIdentStart(l.src[l.offset]) {
		l.advanceByte()
		for l.offset < len(l.src) && isIdentCont(l.src[l.offset]) {
			l.advanceByte()
		}
		l.emit(TokAttr, l.src[start.Offset:l.offset], start)
		return
	}
	l.errorf("SHR-LEX-CHAR-001", start, "unexpected character `@`; expected attribute identifier")
	l.emit(TokIllegal, "@", start)
}

func (l *lexer) lexIdentOrKeyword() {
	start := l.pos()
	l.advanceByte()
	for l.offset < len(l.src) && isIdentCont(l.src[l.offset]) {
		l.advanceByte()
	}
	lit := l.src[start.Offset:l.offset]
	if kind, ok := LookupHardKeyword(lit); ok {
		l.emit(kind, lit, start)
		return
	}
	l.emit(TokIdent, lit, start)
}

func (l *lexer) lexPunctOrOp() {
	start := l.pos()
	c := l.src[l.offset]

	switch c {
	case '(':
		l.advanceByte()
		l.emit(TokLParen, "(", start)
	case ')':
		l.advanceByte()
		l.emit(TokRParen, ")", start)
	case '{':
		l.advanceByte()
		l.emit(TokLBrace, "{", start)
	case '}':
		l.advanceByte()
		l.emit(TokRBrace, "}", start)
	case '[':
		l.advanceByte()
		l.emit(TokLBracket, "[", start)
	case ']':
		l.advanceByte()
		l.emit(TokRBracket, "]", start)
	case ',':
		l.advanceByte()
		l.emit(TokComma, ",", start)
	case ';':
		l.advanceByte()
		l.emit(TokSemicolon, ";", start)
	case '?':
		l.advanceByte()
		l.emit(TokQuestion, "?", start)
	case '*':
		l.advanceByte()
		l.emit(TokStar, "*", start)
	case '/':
		l.advanceByte()
		l.emit(TokSlash, "/", start)
	case '%':
		l.advanceByte()
		l.emit(TokPercent, "%", start)
	case '.':
		if l.peek(1) == '.' && l.peek(2) == '<' {
			l.advanceByte()
			l.advanceByte()
			l.advanceByte()
			l.emit(TokRange, "..<", start)
		} else if l.peek(1) == '.' {
			l.advanceByte()
			l.advanceByte()
			l.errorf("SHR-LEX-CHAR-001", start, "invalid range operator `..`; use half-open `..<`")
			l.emit(TokIllegal, "..", start)
		} else {
			l.advanceByte()
			l.emit(TokDot, ".", start)
		}
	case ':':
		if l.peek(1) == ':' {
			l.advanceByte()
			l.advanceByte()
			l.errorf("SHR-LEX-SEP-001", start, "separator `::` is forbidden; use `.` exclusively")
			l.emit(TokIllegal, "::", start)
		} else {
			l.advanceByte()
			l.emit(TokColon, ":", start)
		}
	case '+':
		if l.peek(1) == '=' {
			l.advanceByte()
			l.advanceByte()
			l.emit(TokPlusAssign, "+=", start)
		} else {
			l.advanceByte()
			l.emit(TokPlus, "+", start)
		}
	case '-':
		if l.peek(1) == '>' {
			l.advanceByte()
			l.advanceByte()
			l.emit(TokArrow, "->", start)
		} else if l.peek(1) == '=' {
			l.advanceByte()
			l.advanceByte()
			l.emit(TokMinusAssign, "-=", start)
		} else {
			l.advanceByte()
			l.emit(TokMinus, "-", start)
		}
	case '=':
		if l.peek(1) == '=' {
			l.advanceByte()
			l.advanceByte()
			l.emit(TokEq, "==", start)
		} else if l.peek(1) == '>' {
			l.advanceByte()
			l.advanceByte()
			l.emit(TokFatArrow, "=>", start)
		} else {
			l.advanceByte()
			l.emit(TokAssign, "=", start)
		}
	case '!':
		if l.peek(1) == '=' {
			l.advanceByte()
			l.advanceByte()
			l.emit(TokNeq, "!=", start)
		} else {
			l.advanceByte()
			l.emit(TokBang, "!", start)
		}
	case '<':
		if l.peek(1) == '=' {
			l.advanceByte()
			l.advanceByte()
			l.emit(TokLe, "<=", start)
		} else {
			l.advanceByte()
			l.emit(TokLt, "<", start)
		}
	case '>':
		// Always lex '>' individually (never '>>') so nested generic types parse cleanly.
		if l.peek(1) == '=' {
			l.advanceByte()
			l.advanceByte()
			l.emit(TokGe, ">=", start)
		} else {
			l.advanceByte()
			l.emit(TokGt, ">", start)
		}
	case '&':
		if l.peek(1) == '&' {
			l.advanceByte()
			l.advanceByte()
			l.emit(TokAnd, "&&", start)
		} else {
			l.advanceByte()
			l.errorf("SHR-LEX-CHAR-001", start, "unexpected character `&`; use `&&` for logical AND")
			l.emit(TokIllegal, "&", start)
		}
	case '|':
		if l.peek(1) == '|' {
			l.advanceByte()
			l.advanceByte()
			l.emit(TokOr, "||", start)
		} else {
			l.advanceByte()
			l.emit(TokPipe, "|", start)
		}
	default:
		if c == 0 {
			l.advanceByte()
			l.errorf("SHR-LEX-UTF8-001", start, "NUL byte is not allowed in Sheer source files")
			l.emit(TokIllegal, "\x00", start)
			return
		}
		r, size := l.advanceRune()
		lit := l.src[start.Offset:l.offset]
		if r == utf8.RuneError && size == 1 {
			l.errorf("SHR-LEX-UTF8-001", start, "invalid UTF-8 byte sequence 0x%02X", c)
			l.emit(TokIllegal, lit, start)
			return
		}
		l.errorf("SHR-LEX-CHAR-001", start, "unexpected character %q", r)
		l.emit(TokIllegal, lit, start)
	}
}

func isDigit(b byte) bool {
	return b >= '0' && b <= '9'
}

func isIdentStart(b byte) bool {
	return (b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z') || b == '_'
}

func isIdentCont(b byte) bool {
	return isIdentStart(b) || isDigit(b)
}

func isValidIdent(s string) bool {
	if s == "" || !isIdentStart(s[0]) {
		return false
	}
	for i := 1; i < len(s); i++ {
		if !isIdentCont(s[i]) {
			return false
		}
	}
	return true
}
