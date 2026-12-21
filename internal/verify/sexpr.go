package verify

import (
	"bufio"
	"errors"
	"fmt"
	"io"
	"strings"
)

// SExprKind classifies an SMT-LIB2 S-expression node.
type SExprKind uint8

const (
	SExprAtom SExprKind = iota
	SExprString
	SExprList
)

// SExpr represents a parsed SMT-LIB2 S-expression.
type SExpr struct {
	Kind   SExprKind
	Value  string
	Quoted bool
	List   []*SExpr
}

// IsAtom reports whether s is an atom with the exact given name.
func (s *SExpr) IsAtom(name string) bool {
	return s != nil && s.Kind == SExprAtom && s.Value == name
}

// IsError reports whether s is an SMT-LIB2 `(error ...)` response.
func (s *SExpr) IsError() bool {
	return s != nil && s.Kind == SExprList && len(s.List) > 0 && s.List[0].IsAtom("error")
}

// ErrorMessage returns the human-readable message carried by an `(error ...)` S-expr.
func (s *SExpr) ErrorMessage() string {
	if !s.IsError() {
		return ""
	}
	if len(s.List) == 1 {
		return "error"
	}
	parts := make([]string, 0, len(s.List)-1)
	for _, arg := range s.List[1:] {
		if arg == nil {
			continue
		}
		if arg.Kind == SExprString || arg.Kind == SExprAtom {
			parts = append(parts, arg.Value)
		} else {
			parts = append(parts, arg.String())
		}
	}
	return strings.Join(parts, " ")
}

// SentinelText normalizes an echo sentinel S-expression across Z3 (bare atom)
// and cvc5 (quoted string), returning "" for list nodes.
func (s *SExpr) SentinelText() string {
	if s == nil {
		return ""
	}
	switch s.Kind {
	case SExprAtom, SExprString:
		return strings.Trim(strings.TrimSpace(s.Value), "\"")
	default:
		return ""
	}
}

// String renders s back into canonical SMT-LIB2 S-expression text.
func (s *SExpr) String() string {
	if s == nil {
		return "<nil>"
	}
	switch s.Kind {
	case SExprAtom:
		if s.Quoted {
			return "|" + s.Value + "|"
		}
		return s.Value
	case SExprString:
		return `"` + strings.ReplaceAll(s.Value, `"`, `""`) + `"`
	case SExprList:
		var b strings.Builder
		b.WriteByte('(')
		for i, elem := range s.List {
			if i > 0 {
				b.WriteByte(' ')
			}
			b.WriteString(elem.String())
		}
		b.WriteByte(')')
		return b.String()
	default:
		return "<unknown>"
	}
}

// ParseSExprs parses all top-level SMT-LIB2 S-expressions from input.
func ParseSExprs(input string) ([]*SExpr, error) {
	r := bufio.NewReader(strings.NewReader(input))
	var out []*SExpr
	for {
		expr, err := ReadNextSExpr(r)
		if errors.Is(err, io.EOF) {
			return out, nil
		}
		if err != nil {
			return out, err
		}
		out = append(out, expr)
	}
}

// ParseSExpr parses exactly one SMT-LIB2 S-expression from input.
func ParseSExpr(input string) (*SExpr, error) {
	exprs, err := ParseSExprs(input)
	if err != nil {
		return nil, err
	}
	if len(exprs) == 0 {
		return nil, io.EOF
	}
	if len(exprs) > 1 {
		return nil, fmt.Errorf("expected single S-expression, got %d", len(exprs))
	}
	return exprs[0], nil
}

// ReadUntilSentinel reads complete S-expressions from r until an echo sentinel
// matching sentinel (normalizing quotes across Z3 and cvc5) is observed.
// The sentinel itself is not included in the returned slice.
func ReadUntilSentinel(r *bufio.Reader, sentinel string) ([]*SExpr, error) {
	want := strings.Trim(strings.TrimSpace(sentinel), "\"")
	var out []*SExpr
	for {
		expr, err := ReadNextSExpr(r)
		if err != nil {
			return out, err
		}
		if expr.SentinelText() == want {
			return out, nil
		}
		out = append(out, expr)
	}
}

// ReadNextSExpr reads and parses one complete SMT-LIB2 S-expression from r.
// Returns io.EOF if only whitespace/comments remain before EOF.
func ReadNextSExpr(r *bufio.Reader) (*SExpr, error) {
	b, err := skipWSAndComments(r)
	if err != nil {
		return nil, err
	}
	return readSExprFromFirstByte(r, b)
}

func skipWSAndComments(r *bufio.Reader) (byte, error) {
	for {
		b, err := r.ReadByte()
		if err != nil {
			return 0, err
		}
		if isSExprSpace(b) {
			continue
		}
		if b == ';' {
			for {
				cb, cerr := r.ReadByte()
				if cerr != nil {
					return 0, cerr
				}
				if cb == '\n' {
					break
				}
			}
			continue
		}
		return b, nil
	}
}

func readSExprFromFirstByte(r *bufio.Reader, first byte) (*SExpr, error) {
	switch first {
	case '(':
		var elems []*SExpr
		for {
			b, err := skipWSAndComments(r)
			if err != nil {
				if errors.Is(err, io.EOF) {
					return nil, fmt.Errorf("unexpected EOF inside S-expression list: %w", io.ErrUnexpectedEOF)
				}
				return nil, err
			}
			if b == ')' {
				return &SExpr{Kind: SExprList, List: elems}, nil
			}
			elem, err := readSExprFromFirstByte(r, b)
			if err != nil {
				return nil, err
			}
			elems = append(elems, elem)
		}
	case ')':
		return nil, errors.New("unexpected closing parenthesis ')'")
	case '"':
		var sb strings.Builder
		for {
			b, err := r.ReadByte()
			if err != nil {
				if errors.Is(err, io.EOF) {
					return nil, fmt.Errorf("unterminated SMT-LIB2 string literal: %w", io.ErrUnexpectedEOF)
				}
				return nil, err
			}
			if b == '"' {
				next, nerr := r.ReadByte()
				if nerr != nil {
					if errors.Is(nerr, io.EOF) {
						return &SExpr{Kind: SExprString, Value: sb.String()}, nil
					}
					return nil, nerr
				}
				if next == '"' {
					sb.WriteByte('"')
					continue
				}
				if uerr := r.UnreadByte(); uerr != nil {
					return nil, uerr
				}
				return &SExpr{Kind: SExprString, Value: sb.String()}, nil
			}
			sb.WriteByte(b)
		}
	case '|':
		var sb strings.Builder
		for {
			b, err := r.ReadByte()
			if err != nil {
				if errors.Is(err, io.EOF) {
					return nil, fmt.Errorf("unterminated SMT-LIB2 quoted symbol: %w", io.ErrUnexpectedEOF)
				}
				return nil, err
			}
			if b == '|' {
				return &SExpr{Kind: SExprAtom, Value: sb.String(), Quoted: true}, nil
			}
			sb.WriteByte(b)
		}
	default:
		var sb strings.Builder
		sb.WriteByte(first)
		for {
			b, err := r.ReadByte()
			if err != nil {
				if errors.Is(err, io.EOF) {
					return &SExpr{Kind: SExprAtom, Value: sb.String()}, nil
				}
				return nil, err
			}
			if isSExprDelim(b) {
				if uerr := r.UnreadByte(); uerr != nil {
					return nil, uerr
				}
				return &SExpr{Kind: SExprAtom, Value: sb.String()}, nil
			}
			sb.WriteByte(b)
		}
	}
}

func isSExprSpace(b byte) bool {
	return b == ' ' || b == '\t' || b == '\r' || b == '\n' || b == '\f' || b == '\v'
}

func isSExprDelim(b byte) bool {
	return isSExprSpace(b) || b == '(' || b == ')' || b == ';' || b == '"' || b == '|'
}
