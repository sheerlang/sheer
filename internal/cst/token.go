package cst

import (
	"fmt"
	"strings"
)

// Vocabulary tables mirroring spec/keywords.toml (single source of truth).
// Verified against spec/keywords.toml in unit tests.
var (
	// HardKeywords lists the 15 hard keywords in exact spec/keywords.toml order.
	HardKeywords = []string{
		"fn",
		"let",
		"mut",
		"self",
		"if",
		"else",
		"match",
		"while",
		"for",
		"in",
		"return",
		"true",
		"false",
		"spawn",
		"with",
	}

	// ContextualDeclarationKeywords lists the 12 top-level declaration contextual keywords.
	ContextualDeclarationKeywords = []string{
		"module",
		"import",
		"as",
		"pub",
		"struct",
		"enum",
		"type",
		"const",
		"effect",
		"interface",
		"impl",
		"actor",
	}

	// ContextualClauseKeywords lists the 19 clause/effect/concurrency contextual keywords.
	ContextualClauseKeywords = []string{
		"where",
		"effects",
		"uses",
		"suspends",
		"stateful",
		"requires",
		"ensures",
		"result",
		"invariant",
		"decreases",
		"state",
		"old",
		"implies",
		"forall",
		"exists",
		"assert",
		"task",
		"scope",
		"await",
	}

	// ForbiddenAsMemberNames lists contextual keywords forbidden as field, method,
	// or associated-function names.
	ForbiddenAsMemberNames = []string{
		"await",
	}

	// StandardAttributes lists the 7 standard attributes (without leading '@').
	StandardAttributes = []string{
		"doc",
		"why",
		"sensitive",
		"test",
		"exclusive",
		"idempotent",
		"sealed",
	}

	// RetiredForbidden lists the 20 retired keywords and attributes from spec/keywords.toml.
	RetiredForbidden = []string{
		"move",
		"panics",
		"reads",
		"writes",
		"record",
		"newtype",
		"inout",
		"cap",
		"capability",
		"Host",
		"iff",
		"static",
		"component",
		"unsafe",
		"gc",
		"alloc",
		"Unique",
		"Frozen",
		"SecondClass",
		"@approved",
	}
)

// TokenKind identifies the lexical category of a Token.
type TokenKind int

const (
	TokEOF TokenKind = iota
	TokNewline
	TokIllegal

	// Literals, identifiers, and attributes.
	TokIdent
	TokInt
	TokFloat
	TokString
	TokMultilineString
	TokAttr

	// 15 hard keywords.
	TokFn
	TokLet
	TokMut
	TokSelf
	TokIf
	TokElse
	TokMatch
	TokWhile
	TokFor
	TokIn
	TokReturn
	TokTrue
	TokFalse
	TokSpawn
	TokWith

	// Delimiters and punctuation.
	TokLParen
	TokRParen
	TokLBrace
	TokRBrace
	TokLBracket
	TokRBracket
	TokComma
	TokDot
	TokColon
	TokSemicolon
	TokQuestion
	TokPipe

	// Multi-char and single-char operators.
	// Note: there is intentionally no ">>" token so nested generics like
	// List<Task<Result<Int32, String>>> lex as individual TokGt tokens.
	TokArrow
	TokFatArrow
	TokRange
	TokPlus
	TokMinus
	TokStar
	TokSlash
	TokPercent
	TokAssign
	TokPlusAssign
	TokMinusAssign
	TokEq
	TokNeq
	TokLt
	TokLe
	TokGt
	TokGe
	TokAnd
	TokOr
	TokBang
)

var tokenKindNames = [...]string{
	TokEOF:             "EOF",
	TokNewline:         "NEWLINE",
	TokIllegal:         "ILLEGAL",
	TokIdent:           "IDENT",
	TokInt:             "INT",
	TokFloat:           "FLOAT",
	TokString:          "STRING",
	TokMultilineString: "MULTILINE_STRING",
	TokAttr:            "ATTR",
	TokFn:              "fn",
	TokLet:             "let",
	TokMut:             "mut",
	TokSelf:            "self",
	TokIf:              "if",
	TokElse:            "else",
	TokMatch:           "match",
	TokWhile:           "while",
	TokFor:             "for",
	TokIn:              "in",
	TokReturn:          "return",
	TokTrue:            "true",
	TokFalse:           "false",
	TokSpawn:           "spawn",
	TokWith:            "with",
	TokLParen:          "(",
	TokRParen:          ")",
	TokLBrace:          "{",
	TokRBrace:          "}",
	TokLBracket:        "[",
	TokRBracket:        "]",
	TokComma:           ",",
	TokDot:             ".",
	TokColon:           ":",
	TokSemicolon:       ";",
	TokQuestion:        "?",
	TokPipe:            "|",
	TokArrow:           "->",
	TokFatArrow:        "=>",
	TokRange:           "..<",
	TokPlus:            "+",
	TokMinus:           "-",
	TokStar:            "*",
	TokSlash:           "/",
	TokPercent:         "%",
	TokAssign:          "=",
	TokPlusAssign:      "+=",
	TokMinusAssign:     "-=",
	TokEq:              "==",
	TokNeq:             "!=",
	TokLt:              "<",
	TokLe:              "<=",
	TokGt:              ">",
	TokGe:              ">=",
	TokAnd:             "&&",
	TokOr:              "||",
	TokBang:            "!",
}

// String returns a human-readable representation of k.
func (k TokenKind) String() string {
	if int(k) >= 0 && int(k) < len(tokenKindNames) {
		return tokenKindNames[k]
	}
	return fmt.Sprintf("TokenKind(%d)", int(k))
}

// Token represents a single lexed token with its exact source span.
type Token struct {
	Kind    TokenKind
	Literal string
	Span    Span
}

// IsContextual reports whether t is an identifier matching the given contextual keyword.
func (t Token) IsContextual(word string) bool {
	return t.Kind == TokIdent && t.Literal == word
}

// AttrName returns the attribute name without the leading '@' for TokAttr tokens,
// or an empty string for non-attribute tokens.
func (t Token) AttrName() string {
	if t.Kind != TokAttr {
		return ""
	}
	return strings.TrimPrefix(t.Literal, "@")
}

var hardKeywordKinds = map[string]TokenKind{
	"fn":     TokFn,
	"let":    TokLet,
	"mut":    TokMut,
	"self":   TokSelf,
	"if":     TokIf,
	"else":   TokElse,
	"match":  TokMatch,
	"while":  TokWhile,
	"for":    TokFor,
	"in":     TokIn,
	"return": TokReturn,
	"true":   TokTrue,
	"false":  TokFalse,
	"spawn":  TokSpawn,
	"with":   TokWith,
}

var (
	contextualKeywordSet   map[string]bool
	forbiddenMemberNameSet map[string]bool
	standardAttributeSet   map[string]bool
	retiredTokenSet        map[string]bool
)

func init() {
	contextualKeywordSet = make(map[string]bool, len(ContextualDeclarationKeywords)+len(ContextualClauseKeywords))
	for _, kw := range ContextualDeclarationKeywords {
		contextualKeywordSet[kw] = true
	}
	for _, kw := range ContextualClauseKeywords {
		contextualKeywordSet[kw] = true
	}

	forbiddenMemberNameSet = make(map[string]bool, len(ForbiddenAsMemberNames))
	for _, name := range ForbiddenAsMemberNames {
		forbiddenMemberNameSet[name] = true
	}

	standardAttributeSet = make(map[string]bool, len(StandardAttributes))
	for _, name := range StandardAttributes {
		standardAttributeSet[name] = true
	}

	retiredTokenSet = make(map[string]bool, len(RetiredForbidden))
	for _, tok := range RetiredForbidden {
		retiredTokenSet[tok] = true
	}
}

// LookupHardKeyword returns the TokenKind for ident if it is one of the 15 hard keywords.
func LookupHardKeyword(ident string) (TokenKind, bool) {
	kind, ok := hardKeywordKinds[ident]
	return kind, ok
}

// IsContextualKeyword reports whether ident is one of the 31 contextual keywords.
func IsContextualKeyword(ident string) bool {
	return contextualKeywordSet[ident]
}

// IsForbiddenMemberName reports whether ident is forbidden as a field, method,
// or associated-function name (e.g., "await").
func IsForbiddenMemberName(ident string) bool {
	return forbiddenMemberNameSet[ident]
}

// IsStandardAttribute reports whether name (without leading '@') is one of the 7 standard attributes.
func IsStandardAttribute(name string) bool {
	return standardAttributeSet[name]
}

// IsRetiredToken reports whether tok is in the retired forbidden vocabulary
// (matching both bare retired identifiers and retired attributes such as "@approved").
func IsRetiredToken(tok string) bool {
	return retiredTokenSet[tok]
}
