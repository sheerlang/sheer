// Package codegen lowers type-checked Sheer SIR programs into deterministic,
// self-contained Pure Go 1.24+ source files (`CGO_ENABLED=0`, zero external
// Go dependencies, zero `unsafe`, zero non-deterministic map iteration).
package codegen

// DefaultModuleName is used in emitted `go.mod` files when Options.ModuleName is empty.
const DefaultModuleName = "sheer_app"

// BuildMode controls whether code generation targets a standalone executable
// (`pub fn main()`) or an isolated test runner (`@test` functions).
type BuildMode int

const (
	// ModeMain generates a standalone executable invoking `pub fn main()`.
	ModeMain BuildMode = iota
	// ModeTest generates a deterministic isolated test runner for `@test` functions.
	ModeTest
)

// String returns the canonical lowercase name of the build mode.
func (m BuildMode) String() string {
	switch m {
	case ModeMain:
		return "main"
	case ModeTest:
		return "test"
	default:
		return "unknown"
	}
}

// Options configures Go 1.24+ source generation from a type-checked SIR program.
type Options struct {
	Mode       BuildMode
	MainModule string
	StepLimit  int64
	ModuleName string
}

// EffectiveModuleName returns Options.ModuleName or DefaultModuleName if unset.
func (o Options) EffectiveModuleName() string {
	if o.ModuleName == "" {
		return DefaultModuleName
	}
	return o.ModuleName
}

// GeneratedFile represents a single deterministic emitted Go or module file.
type GeneratedFile struct {
	Name    string
	Content []byte
}

// Output holds the complete deterministic set of generated files for a build.
type Output struct {
	Files []GeneratedFile
}
