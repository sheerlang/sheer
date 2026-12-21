package pkg

import (
	"bytes"
	"cmp"
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"unicode/utf8"

	"github.com/sheerlang/sheer/internal/sir"
)

// Package resource caps (P1-8).
const (
	MaxFileBytes    int64 = 16 * 1024 * 1024 // 16 MiB per file
	MaxPackageBytes int64 = 64 * 1024 * 1024 // 64 MiB total per package
	MaxPackageFiles       = 4096             // max manifest + .sheer files per package
)

// RawSourceFile holds a single normalized in-memory Sheer source file.
type RawSourceFile struct {
	RelPath    string
	Bytes      []byte
	IsTestFile bool
}

// RawPackageFiles holds the single-read, LF-normalized manifest and source
// buffers for a package together with its deterministic sheer-pkg-v1 content
// hash and any nested package directories that contain .sheer files.
type RawPackageFiles struct {
	Dir                string
	ManifestBytes      []byte
	SourceFiles        []RawSourceFile
	ContentHash        string
	UnreferencedNested []string
}

var windowsReservedDeviceStems = map[string]bool{
	"con":          true,
	"prn":          true,
	"aux":          true,
	"nul":          true,
	"com1":         true,
	"com2":         true,
	"com3":         true,
	"com4":         true,
	"com5":         true,
	"com6":         true,
	"com7":         true,
	"com8":         true,
	"com9":         true,
	"com\u00b9":    true, // com¹
	"com\u00b2":    true, // com²
	"com\u00b3":    true, // com³
	"lpt1":         true,
	"lpt2":         true,
	"lpt3":         true,
	"lpt4":         true,
	"lpt5":         true,
	"lpt6":         true,
	"lpt7":         true,
	"lpt8":         true,
	"lpt9":         true,
	"lpt\u00b9":    true, // lpt¹
	"lpt\u00b2":    true, // lpt²
	"lpt\u00b3":    true, // lpt³
}

// ValidatePackageRelPath enforces cross-OS path hygiene identically on Windows,
// Linux, and macOS (P1-7), failing closed with SHR-PKG-UNSAFE-FILE.
func ValidatePackageRelPath(rel string) error {
	if rel == "" || rel == "." || rel == ".." {
		return NewError(CodePkgUnsafeFile, rel, fmt.Sprintf("unsafe package relative path %q", rel))
	}
	if strings.HasPrefix(rel, "/") || strings.HasSuffix(rel, "/") {
		return NewError(CodePkgUnsafeFile, rel, fmt.Sprintf("package path %q must be a clean relative slash path", rel))
	}
	for i := 0; i < len(rel); i++ {
		c := rel[i]
		if c <= 0x1F || c == 0x7F {
			return NewError(CodePkgUnsafeFile, rel, fmt.Sprintf("package path %q contains control character 0x%02X", rel, c))
		}
		switch c {
		case '\\', ':', '<', '>', '"', '|', '?', '*':
			return NewError(CodePkgUnsafeFile, rel, fmt.Sprintf("package path %q contains forbidden character %q", rel, c))
		}
	}
	if !filepath.IsLocal(filepath.FromSlash(rel)) {
		return NewError(CodePkgUnsafeFile, rel, fmt.Sprintf("package path %q is not a local relative path", rel))
	}

	segs := strings.Split(rel, "/")
	for _, seg := range segs {
		if seg == "" || seg == "." || seg == ".." {
			return NewError(CodePkgUnsafeFile, rel, fmt.Sprintf("package path %q contains forbidden segment %q", rel, seg))
		}
		last := seg[len(seg)-1]
		if last == '.' || last == ' ' {
			return NewError(CodePkgUnsafeFile, rel, fmt.Sprintf("package path segment %q in %q must not end with '.' or space", seg, rel))
		}
		stem := seg
		if dot := strings.IndexByte(seg, '.'); dot >= 0 {
			stem = seg[:dot]
		}
		if windowsReservedDeviceStems[strings.ToLower(stem)] {
			return NewError(CodePkgUnsafeFile, rel, fmt.Sprintf("package path %q uses Windows reserved device name %q", rel, stem))
		}
	}

	base := segs[len(segs)-1]
	if strings.EqualFold(base, "sheer.toml") && base != "sheer.toml" {
		return NewError(CodePkgUnsafeFile, rel, fmt.Sprintf("manifest file %q must be exact lowercase \"sheer.toml\"", rel))
	}
	if len(base) >= 6 && strings.EqualFold(base[len(base)-6:], ".sheer") && !strings.HasSuffix(base, ".sheer") {
		return NewError(CodePkgUnsafeFile, rel, fmt.Sprintf("source file %q must use exact lowercase \".sheer\" extension", rel))
	}
	return nil
}

// ValidateNoCaseCollisions rejects any two distinct relative paths whose
// ASCII/Unicode lowercased forms collide (P1-7).
func ValidateNoCaseCollisions(relPaths []string) error {
	sorted := slices.Clone(relPaths)
	slices.Sort(sorted)
	seen := make(map[string]string, len(sorted))
	for _, p := range sorted {
		lower := strings.ToLower(p)
		if prev, exists := seen[lower]; exists && prev != p {
			return NewError(CodePkgUnsafeFile, p,
				fmt.Sprintf("case-folding path collision between %q and %q", prev, p))
		}
		seen[lower] = p
	}
	return nil
}

// NormalizeManifestBytes validates UTF-8, rejects NUL bytes and bare '\r'
// (C4 -> SHR-MANIFEST-SYNTAX), and normalizes '\r\n' to '\n' in memory.
func NormalizeManifestBytes(file string, raw []byte) ([]byte, error) {
	if !utf8.Valid(raw) {
		return nil, NewError(CodePkgUnsafeFile, file, "sheer.toml is not valid UTF-8")
	}
	if bytes.IndexByte(raw, 0x00) >= 0 {
		return nil, NewError(CodePkgUnsafeFile, file, "sheer.toml contains NUL byte")
	}
	line := 1
	for i := 0; i < len(raw); i++ {
		if raw[i] == '\n' {
			line++
			continue
		}
		if raw[i] == '\r' {
			if i+1 >= len(raw) || raw[i+1] != '\n' {
				return nil, NewErrorAt(CodeManifestSyntax, file, line,
					"bare carriage return (`\\r`) is forbidden in sheer.toml; use `\\n` or `\\r\\n`")
			}
		}
	}
	return bytes.ReplaceAll(raw, []byte("\r\n"), []byte("\n")), nil
}

// NormalizeSourceBytes validates UTF-8 and NUL absence (SHR-PKG-UNSAFE-FILE)
// and normalizes '\r\n' and standalone '\r' to '\n' in memory (C4).
func NormalizeSourceBytes(file string, raw []byte) ([]byte, error) {
	if !utf8.Valid(raw) {
		return nil, NewError(CodePkgUnsafeFile, file, fmt.Sprintf("source file %q is not valid UTF-8", file))
	}
	if bytes.IndexByte(raw, 0x00) >= 0 {
		return nil, NewError(CodePkgUnsafeFile, file, fmt.Sprintf("source file %q contains NUL byte", file))
	}
	norm := bytes.ReplaceAll(raw, []byte("\r\n"), []byte("\n"))
	norm = bytes.ReplaceAll(norm, []byte("\r"), []byte("\n"))
	return norm, nil
}

// ComputePackageHash computes the canonical sheer-pkg-v1 length-prefixed
// SHA-256 hash over normalized manifest bytes and sorted production source
// files (!IsTestFile).
func ComputePackageHash(manifestNorm []byte, files []RawSourceFile) string {
	prod := make([]RawSourceFile, 0, len(files))
	for _, f := range files {
		if f.IsTestFile {
			continue
		}
		prod = append(prod, f)
	}
	slices.SortFunc(prod, func(a, b RawSourceFile) int {
		return cmp.Compare(a.RelPath, b.RelPath)
	})

	h := sha256.New()
	var lenBuf [8]byte

	_, _ = h.Write([]byte("sheer-pkg-v1\x00manifest\x00sheer.toml\x00"))
	binary.BigEndian.PutUint64(lenBuf[:], uint64(len(manifestNorm)))
	_, _ = h.Write(lenBuf[:])
	_, _ = h.Write(manifestNorm)
	_, _ = h.Write([]byte{0x00})

	for _, f := range prod {
		_, _ = h.Write([]byte("file\x00"))
		_, _ = h.Write([]byte(f.RelPath))
		_, _ = h.Write([]byte{0x00})
		binary.BigEndian.PutUint64(lenBuf[:], uint64(len(f.Bytes)))
		_, _ = h.Write(lenBuf[:])
		_, _ = h.Write(f.Bytes)
		_, _ = h.Write([]byte{0x00})
	}

	return "sha256:" + hex.EncodeToString(h.Sum(nil))
}

func readBoundedRegularFile(fullPath, relPath string, totalBytes *int64) ([]byte, error) {
	f, err := os.Open(fullPath)
	if err != nil {
		return nil, WrapError(CodePkgUnsafeFile, relPath, fmt.Sprintf("failed to open %q", relPath), err)
	}
	defer func() { _ = f.Close() }()

	st, err := f.Stat()
	if err != nil {
		return nil, WrapError(CodePkgUnsafeFile, relPath, fmt.Sprintf("failed to stat %q", relPath), err)
	}
	if !st.Mode().IsRegular() {
		return nil, NewError(CodePkgUnsafeFile, relPath, fmt.Sprintf("file %q is not a regular file", relPath))
	}
	if st.Size() > MaxFileBytes {
		return nil, NewError(CodePkgLimit, relPath,
			fmt.Sprintf("file %q exceeds maximum file size (%d > %d bytes)", relPath, st.Size(), MaxFileBytes))
	}

	data, err := io.ReadAll(io.LimitReader(f, MaxFileBytes+1))
	if err != nil {
		return nil, WrapError(CodePkgUnsafeFile, relPath, fmt.Sprintf("failed to read %q", relPath), err)
	}
	if int64(len(data)) > MaxFileBytes {
		return nil, NewError(CodePkgLimit, relPath,
			fmt.Sprintf("file %q exceeds maximum file size (> %d bytes)", relPath, MaxFileBytes))
	}
	if *totalBytes+int64(len(data)) > MaxPackageBytes {
		return nil, NewError(CodePkgLimit, relPath,
			fmt.Sprintf("package exceeds maximum total size (%d > %d bytes)", *totalBytes+int64(len(data)), MaxPackageBytes))
	}
	*totalBytes += int64(len(data))
	return data, nil
}

// dirContainsSheerFile reports whether subDir contains at least one .sheer
// file (skipping .git, top-level vendor/testdata, and symlinks).
func dirContainsSheerFile(subDir string) bool {
	var found bool
	var walk func(cur string, depth int)
	walk = func(cur string, depth int) {
		if found {
			return
		}
		entries, err := os.ReadDir(cur)
		if err != nil {
			return
		}
		for _, entry := range entries {
			if found {
				return
			}
			name := entry.Name()
			if name == ".git" {
				continue
			}
			if depth == 0 && (name == "vendor" || name == "testdata") {
				continue
			}
			full := filepath.Join(cur, name)
			linfo, err := os.Lstat(full)
			if err != nil {
				continue
			}
			mode := linfo.Mode()
			if mode&os.ModeSymlink != 0 {
				continue
			}
			if mode.IsDir() {
				walk(full, depth+1)
				continue
			}
			if mode.IsRegular() && strings.HasSuffix(name, ".sheer") {
				found = true
				return
			}
		}
	}
	walk(subDir, 0)
	return found
}

// ReadLocalPackageFiles performs a single-read, zero-TOCTOU traversal of dir,
// enforcing cross-OS path hygiene, symlink/irregular-file rejection, case
// collision detection, resource caps, nested sheer.toml boundary exclusion,
// C4 line-ending normalization, P2 dependency test-file exclusion, and
// sheer-pkg-v1 content hashing.
func ReadLocalPackageFiles(dir string, isDependency bool) (*RawPackageFiles, error) {
	info, err := os.Stat(dir)
	if err != nil {
		return nil, WrapError(CodeManifestSyntax, filepath.Join(dir, "sheer.toml"),
			fmt.Sprintf("failed to stat package directory %q", dir), err)
	}
	if !info.IsDir() {
		return nil, NewError(CodeManifestSyntax, dir, fmt.Sprintf("package path %q is not a directory", dir))
	}

	var allRelPaths []string
	var manifestBytes []byte
	var hasManifest bool
	var sourceFiles []RawSourceFile
	var unrefNested []string
	var totalBytes int64
	fileCount := 0

	var walkDir func(curDir, relPrefix string, depth int) error
	walkDir = func(curDir, relPrefix string, depth int) error {
		entries, err := os.ReadDir(curDir)
		if err != nil {
			return WrapError(CodePkgUnsafeFile, relPrefix, fmt.Sprintf("failed to read directory %q", curDir), err)
		}
		// os.ReadDir already returns entries sorted by filename.
		for _, entry := range entries {
			name := entry.Name()
			if name == ".git" {
				continue
			}
			rel := name
			if relPrefix != "" {
				rel = relPrefix + "/" + name
			}
			if depth == 0 && (name == "vendor" || name == "testdata") {
				continue
			}

			fullPath := filepath.Join(curDir, name)
			linfo, err := os.Lstat(fullPath)
			if err != nil {
				return WrapError(CodePkgUnsafeFile, rel, fmt.Sprintf("failed to lstat %q", rel), err)
			}
			mode := linfo.Mode()
			if mode&os.ModeSymlink != 0 {
				return NewError(CodePkgUnsafeFile, rel, fmt.Sprintf("symlink %q is forbidden in Sheer packages", rel))
			}

			if mode.IsDir() {
				// Independent nested package boundary: child dir S != dir containing sheer.toml.
				nestedManifest := filepath.Join(fullPath, "sheer.toml")
				if nmInfo, nmErr := os.Lstat(nestedManifest); nmErr == nil && nmInfo.Mode().IsRegular() {
					if dirContainsSheerFile(fullPath) {
						unrefNested = append(unrefNested, rel)
					}
					continue
				}
				if err := ValidatePackageRelPath(rel); err != nil {
					return err
				}
				allRelPaths = append(allRelPaths, rel)
				if err := walkDir(fullPath, rel, depth+1); err != nil {
					return err
				}
				continue
			}

			if !mode.IsRegular() {
				return NewError(CodePkgUnsafeFile, rel, fmt.Sprintf("irregular file %q (mode %s) is forbidden in Sheer packages", rel, mode.String()))
			}
			if err := ValidatePackageRelPath(rel); err != nil {
				return err
			}
			allRelPaths = append(allRelPaths, rel)

			if rel == "sheer.toml" {
				fileCount++
				if fileCount > MaxPackageFiles {
					return NewError(CodePkgLimit, rel, fmt.Sprintf("package exceeds maximum file count (%d)", MaxPackageFiles))
				}
				raw, err := readBoundedRegularFile(fullPath, rel, &totalBytes)
				if err != nil {
					return err
				}
				norm, err := NormalizeManifestBytes(rel, raw)
				if err != nil {
					return err
				}
				manifestBytes = norm
				hasManifest = true
				continue
			}

			if strings.HasSuffix(rel, ".sheer") {
				isTest := sir.IsTestFilePath(rel)
				if isDependency && isTest {
					// P2: exclude *_test.sheer from both SourceFiles and ContentHash for dependencies.
					continue
				}
				fileCount++
				if fileCount > MaxPackageFiles {
					return NewError(CodePkgLimit, rel, fmt.Sprintf("package exceeds maximum file count (%d)", MaxPackageFiles))
				}
				raw, err := readBoundedRegularFile(fullPath, rel, &totalBytes)
				if err != nil {
					return err
				}
				norm, err := NormalizeSourceBytes(rel, raw)
				if err != nil {
					return err
				}
				sourceFiles = append(sourceFiles, RawSourceFile{
					RelPath:    rel,
					Bytes:      norm,
					IsTestFile: isTest,
				})
			}
		}
		return nil
	}

	if err := walkDir(dir, "", 0); err != nil {
		return nil, err
	}
	if err := ValidateNoCaseCollisions(allRelPaths); err != nil {
		return nil, err
	}
	if !hasManifest {
		return nil, NewError(CodeManifestSyntax, filepath.Join(dir, "sheer.toml"),
			fmt.Sprintf("sheer.toml not found in %q", dir))
	}

	slices.SortFunc(sourceFiles, func(a, b RawSourceFile) int {
		return cmp.Compare(a.RelPath, b.RelPath)
	})
	slices.Sort(unrefNested)

	return &RawPackageFiles{
		Dir:                dir,
		ManifestBytes:      manifestBytes,
		SourceFiles:        sourceFiles,
		ContentHash:        ComputePackageHash(manifestBytes, sourceFiles),
		UnreferencedNested: unrefNested,
	}, nil
}
