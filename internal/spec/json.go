package spec

import (
	"bytes"
	"encoding/json"
	"fmt"
)

// RenderJSON deterministically serializes g into pretty-printed, LF-only JSON
// with HTML escaping disabled so expressions such as `<=`, `&&`, and
// `<redacted: @sensitive>` remain readable verbatim.
func RenderJSON(g *SpecGraph) ([]byte, error) {
	if g == nil {
		return nil, fmt.Errorf("spec: cannot render nil SpecGraph")
	}
	var buf bytes.Buffer
	enc := json.NewEncoder(&buf)
	enc.SetEscapeHTML(false)
	enc.SetIndent("", "  ")
	if err := enc.Encode(g); err != nil {
		return nil, err
	}
	// Ensure LF-only line endings.
	out := bytes.ReplaceAll(buf.Bytes(), []byte("\r\n"), []byte("\n"))
	out = bytes.ReplaceAll(out, []byte("\r"), []byte("\n"))
	return out, nil
}
