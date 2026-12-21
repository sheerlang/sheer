package gate

import (
	"fmt"
	"strconv"
	"strings"
)

type tomlValue struct {
	isArray bool
	str     string
	arr     []string
}

type tomlDoc map[string]map[string]tomlValue

// parseSimpleTOML parses the clean subset of TOML used by spec/keywords.toml:
// [section] headers, key = "string", and key = ["a", "b", ...] (single or multi-line).
func parseSimpleTOML(src string) (tomlDoc, error) {
	doc := make(tomlDoc)
	lines := strings.Split(strings.ReplaceAll(src, "\r\n", "\n"), "\n")

	section := ""
	i := 0
	for i < len(lines) {
		lineNum := i + 1
		raw := stripTOMLComment(lines[i])
		trimmed := strings.TrimSpace(raw)
		i++
		if trimmed == "" {
			continue
		}

		if strings.HasPrefix(trimmed, "[") {
			if !strings.HasSuffix(trimmed, "]") {
				return nil, fmt.Errorf("line %d: unterminated section header", lineNum)
			}
			sec := strings.TrimSpace(trimmed[1 : len(trimmed)-1])
			if sec == "" {
				return nil, fmt.Errorf("line %d: empty section name", lineNum)
			}
			section = sec
			if _, ok := doc[section]; !ok {
				doc[section] = make(map[string]tomlValue)
			}
			continue
		}

		eq := strings.IndexByte(trimmed, '=')
		if eq < 0 {
			return nil, fmt.Errorf("line %d: expected key = value", lineNum)
		}
		key := strings.TrimSpace(trimmed[:eq])
		valPart := strings.TrimSpace(trimmed[eq+1:])
		if key == "" {
			return nil, fmt.Errorf("line %d: empty key", lineNum)
		}
		if _, ok := doc[section]; !ok {
			doc[section] = make(map[string]tomlValue)
		}
		if _, dup := doc[section][key]; dup {
			return nil, fmt.Errorf("line %d: duplicate key %q in section [%s]", lineNum, key, section)
		}

		if strings.HasPrefix(valPart, "\"") {
			s, err := parseTOMLString(valPart)
			if err != nil {
				return nil, fmt.Errorf("line %d: %w", lineNum, err)
			}
			doc[section][key] = tomlValue{str: s}
			continue
		}

		if strings.HasPrefix(valPart, "[") {
			var buf strings.Builder
			buf.WriteString(valPart)
			closed := hasClosingBracket(valPart)
			for !closed && i < len(lines) {
				next := strings.TrimSpace(stripTOMLComment(lines[i]))
				i++
				if next == "" {
					continue
				}
				buf.WriteByte(' ')
				buf.WriteString(next)
				if hasClosingBracket(next) {
					closed = true
				}
			}
			if !closed {
				return nil, fmt.Errorf("line %d: unterminated array for key %q", lineNum, key)
			}
			arr, err := parseTOMLStringArray(buf.String())
			if err != nil {
				return nil, fmt.Errorf("line %d: %w", lineNum, err)
			}
			doc[section][key] = tomlValue{isArray: true, arr: arr}
			continue
		}

		return nil, fmt.Errorf("line %d: unsupported TOML value %q", lineNum, valPart)
	}

	return doc, nil
}

func stripTOMLComment(line string) string {
	inStr := false
	escaped := false
	for i := 0; i < len(line); i++ {
		c := line[i]
		if inStr {
			if escaped {
				escaped = false
				continue
			}
			if c == '\\' {
				escaped = true
			} else if c == '"' {
				inStr = false
			}
			continue
		}
		if c == '"' {
			inStr = true
		} else if c == '#' {
			return line[:i]
		}
	}
	return line
}

func hasClosingBracket(s string) bool {
	inStr := false
	escaped := false
	for i := 0; i < len(s); i++ {
		c := s[i]
		if inStr {
			if escaped {
				escaped = false
				continue
			}
			if c == '\\' {
				escaped = true
			} else if c == '"' {
				inStr = false
			}
			continue
		}
		if c == '"' {
			inStr = true
		} else if c == ']' {
			return true
		}
	}
	return false
}

func parseTOMLString(s string) (string, error) {
	s = strings.TrimSpace(s)
	if len(s) < 2 || s[0] != '"' || s[len(s)-1] != '"' {
		return "", fmt.Errorf("invalid string literal %q", s)
	}
	unq, err := strconv.Unquote(s)
	if err != nil {
		return "", fmt.Errorf("invalid string literal %q: %w", s, err)
	}
	return unq, nil
}

func parseTOMLStringArray(s string) ([]string, error) {
	s = strings.TrimSpace(s)
	if !strings.HasPrefix(s, "[") || !strings.HasSuffix(s, "]") {
		return nil, fmt.Errorf("invalid array literal %q", s)
	}
	inner := strings.TrimSpace(s[1 : len(s)-1])
	if inner == "" {
		return []string{}, nil
	}

	var out []string
	i := 0
	for i < len(inner) {
		for i < len(inner) && (inner[i] == ' ' || inner[i] == '\t' || inner[i] == '\n') {
			i++
		}
		if i >= len(inner) {
			break
		}
		if inner[i] != '"' {
			return nil, fmt.Errorf("expected string element in array near %q", inner[i:])
		}
		start := i
		i++
		escaped := false
		for i < len(inner) {
			c := inner[i]
			if escaped {
				escaped = false
				i++
				continue
			}
			if c == '\\' {
				escaped = true
				i++
				continue
			}
			if c == '"' {
				i++
				break
			}
			i++
		}
		val, err := parseTOMLString(inner[start:i])
		if err != nil {
			return nil, err
		}
		out = append(out, val)

		for i < len(inner) && (inner[i] == ' ' || inner[i] == '\t' || inner[i] == '\n') {
			i++
		}
		if i < len(inner) {
			if inner[i] != ',' {
				return nil, fmt.Errorf("expected ',' between array elements near %q", inner[i:])
			}
			i++
		}
	}
	return out, nil
}
