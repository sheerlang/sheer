package pkg

import (
	"errors"
	"fmt"

	"github.com/sheerlang/sheer/internal/cst"
)

// Authoritative diagnostic codes emitted by internal/pkg.
const (
	CodePkgURL                 = "SHR-PKG-URL"
	CodePkgUnsafeFile          = "SHR-PKG-UNSAFE-FILE"
	CodePkgLimit               = "SHR-PKG-LIMIT"
	CodePkgUnreachableRev      = "SHR-PKG-UNREACHABLE-REV"
	CodePkgIdentity            = "SHR-PKG-IDENTITY"
	CodePkgConflict            = "SHR-PKG-CONFLICT"
	CodePkgCycle               = "SHR-PKG-CYCLE"
	CodePkgLockMissing         = "SHR-PKG-LOCK-MISSING"
	CodePkgLockOutdated        = "SHR-PKG-LOCK-OUTDATED"
	CodePkgCacheMiss           = "SHR-PKG-CACHE-MISS"
	CodePkgHashMismatch        = "SHR-PKG-HASH-MISMATCH"
	CodePkgUnreferencedNested  = "SHR-PKG-UNREFERENCED-NESTED"
	CodePkgNamespace           = "SHR-PKG-NAMESPACE"
	CodePkgGit                 = "SHR-PKG-GIT"
	CodeDiffGitBaseOutsideRepo = "SHR-DIFF-GITBASE-OUTSIDE-REPO"
	CodeManifestDep            = "SHR-MANIFEST-DEP"
	CodeManifestSyntax         = "SHR-MANIFEST-SYNTAX"
)

// PkgError represents a structured package engine error carrying a canonical
// Sheer diagnostic code, file location, and optional underlying cause.
type PkgError struct {
	Code     string
	File     string
	Line     int
	Message  string
	Severity cst.Severity
	Cause    error
}

func (e *PkgError) Error() string {
	if e == nil {
		return ""
	}
	prefix := ""
	if e.File != "" {
		line := e.Line
		if line <= 0 {
			line = 1
		}
		prefix = fmt.Sprintf("%s:%d:1: ", e.File, line)
	}
	if e.Cause != nil {
		return fmt.Sprintf("%s[%s] %s: %v", prefix, e.Code, e.Message, e.Cause)
	}
	return fmt.Sprintf("%s[%s] %s", prefix, e.Code, e.Message)
}

func (e *PkgError) Unwrap() error {
	if e == nil {
		return nil
	}
	return e.Cause
}

// ToDiagnostic converts a PkgError into a compiler cst.Diagnostic.
func (e *PkgError) ToDiagnostic() cst.Diagnostic {
	line := e.Line
	if line <= 0 {
		line = 1
	}
	msg := e.Message
	if e.Cause != nil {
		msg = fmt.Sprintf("%s: %v", e.Message, e.Cause)
	}
	return cst.Diagnostic{
		Code:     e.Code,
		Severity: e.Severity,
		File:     e.File,
		Span: cst.Span{
			Start: cst.Pos{Line: line, Column: 1},
			End:   cst.Pos{Line: line, Column: 1},
		},
		Message: msg,
	}
}

// NewError creates a PkgError with SeverityError.
func NewError(code, file, message string) *PkgError {
	return &PkgError{
		Code:     code,
		File:     file,
		Line:     1,
		Message:  message,
		Severity: cst.SeverityError,
	}
}

// NewErrorAt creates a PkgError with a specific 1-based line number.
func NewErrorAt(code, file string, line int, message string) *PkgError {
	if line <= 0 {
		line = 1
	}
	return &PkgError{
		Code:     code,
		File:     file,
		Line:     line,
		Message:  message,
		Severity: cst.SeverityError,
	}
}

// WrapError creates a PkgError wrapping an underlying cause.
func WrapError(code, file, message string, cause error) *PkgError {
	return &PkgError{
		Code:     code,
		File:     file,
		Line:     1,
		Message:  message,
		Severity: cst.SeverityError,
		Cause:    cause,
	}
}

// ErrorCode extracts the canonical Sheer diagnostic code from err, or "" if err
// is not (and does not wrap) a *PkgError.
func ErrorCode(err error) string {
	var pe *PkgError
	if errors.As(err, &pe) && pe != nil {
		return pe.Code
	}
	return ""
}
