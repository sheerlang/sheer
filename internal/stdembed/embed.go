package stdembed

import (
	"cmp"
	"embed"
	"fmt"
	"io/fs"
	"path"
	"slices"
	"strings"
	"sync"
	"unicode/utf8"
)

//go:embed std
var stdFS embed.FS

const (
	sourceSuffix      = ".sheer.src"
	manifestEmbedPath = "std/verify_manifest.toml"
)

// EmbeddedFile represents a single embedded standard library Sheer source file
// with canonical normalized paths and LF-only UTF-8 source text.
type EmbeddedFile struct {
	RelPath    string // Canonical virtual path, e.g. "std/math.sheer"
	EmbedPath  string // Embedded FS path, e.g. "std/math.sheer.src"
	VirtualURI string // Diagnostic URI, e.g. "<std:std/math.sheer>"
	ModulePath string // Canonical Sheer module path, e.g. "std.math"
	Source     string // Valid UTF-8, NUL-free, LF-normalized Sheer source text
}

var (
	filesOnce       sync.Once
	cachedFiles     []EmbeddedFile
	cachedModPaths  []string
	cachedFilesErr  error
)

func loadFilesOnce() {
	filesOnce.Do(func() {
		files, err := walkEmbeddedFiles()
		if err != nil {
			cachedFilesErr = err
			return
		}
		cachedFiles = files
		mods := make([]string, len(files))
		for i, f := range files {
			mods[i] = f.ModulePath
		}
		slices.Sort(mods)
		cachedModPaths = mods
	})
}

func walkEmbeddedFiles() ([]EmbeddedFile, error) {
	var files []EmbeddedFile
	manifestSeen := false

	err := fs.WalkDir(stdFS, "std", func(p string, d fs.DirEntry, walkErr error) error {
		if walkErr != nil {
			return walkErr
		}
		if d.IsDir() {
			return nil
		}
		clean := path.Clean(p)
		if clean == manifestEmbedPath {
			raw, readErr := fs.ReadFile(stdFS, clean)
			if readErr != nil {
				return fmt.Errorf("read embedded manifest %q: %w", clean, readErr)
			}
			if _, normErr := normalizeEmbeddedText(clean, raw); normErr != nil {
				return normErr
			}
			manifestSeen = true
			return nil
		}
		if !strings.HasSuffix(clean, sourceSuffix) {
			return fmt.Errorf("unexpected non-%s file %q embedded under std/", sourceSuffix, clean)
		}

		raw, readErr := fs.ReadFile(stdFS, clean)
		if readErr != nil {
			return fmt.Errorf("read embedded std file %q: %w", clean, readErr)
		}
		src, normErr := normalizeEmbeddedText(clean, raw)
		if normErr != nil {
			return normErr
		}

		relPath := strings.TrimSuffix(clean, ".src")
		modPath, modErr := modulePathFromRelPath(relPath)
		if modErr != nil {
			return fmt.Errorf("invalid embedded std path %q: %w", clean, modErr)
		}
		files = append(files, EmbeddedFile{
			RelPath:    relPath,
			EmbedPath:  clean,
			VirtualURI: "<std:" + relPath + ">",
			ModulePath: modPath,
			Source:     src,
		})
		return nil
	})
	if err != nil {
		return nil, err
	}
	if !manifestSeen {
		return nil, fmt.Errorf("missing embedded verification manifest %q", manifestEmbedPath)
	}
	if len(files) == 0 {
		return nil, fmt.Errorf("no embedded std source files found under std/")
	}

	slices.SortFunc(files, func(a, b EmbeddedFile) int {
		return cmp.Compare(a.RelPath, b.RelPath)
	})

	seenRel := make(map[string]bool, len(files))
	seenMod := make(map[string]bool, len(files))
	for _, f := range files {
		if seenRel[f.RelPath] {
			return nil, fmt.Errorf("duplicate embedded std relative path %q", f.RelPath)
		}
		seenRel[f.RelPath] = true
		if seenMod[f.ModulePath] {
			return nil, fmt.Errorf("duplicate embedded std module path %q", f.ModulePath)
		}
		seenMod[f.ModulePath] = true
	}
	return files, nil
}

func normalizeEmbeddedText(name string, raw []byte) (string, error) {
	if !utf8.Valid(raw) {
		return "", fmt.Errorf("embedded file %q contains invalid UTF-8", name)
	}
	s := string(raw)
	if strings.HasPrefix(s, "\xEF\xBB\xBF") {
		return "", fmt.Errorf("embedded file %q must not contain a UTF-8 BOM", name)
	}
	if strings.IndexByte(s, 0) >= 0 {
		return "", fmt.Errorf("embedded file %q contains a NUL byte", name)
	}
	s = strings.ReplaceAll(s, "\r\n", "\n")
	s = strings.ReplaceAll(s, "\r", "\n")
	return s, nil
}

func modulePathFromRelPath(relPath string) (string, error) {
	if !strings.HasPrefix(relPath, "std/") || !strings.HasSuffix(relPath, ".sheer") {
		return "", fmt.Errorf("relative path %q must have prefix std/ and suffix .sheer", relPath)
	}
	trimmed := strings.TrimSuffix(relPath, ".sheer")
	segs := strings.Split(trimmed, "/")
	if len(segs) < 2 || segs[0] != "std" {
		return "", fmt.Errorf("relative path %q must contain at least one segment under std/", relPath)
	}
	for _, seg := range segs {
		if seg == "" || strings.Contains(seg, ".") {
			return "", fmt.Errorf("invalid module segment %q in %q", seg, relPath)
		}
	}
	return strings.Join(segs, "."), nil
}

// Files returns a defensive copy of all embedded std.* Sheer source files
// sorted deterministically by RelPath. Normalized bytes are cached once;
// callers must parse a fresh CST per compilation program.
func Files() ([]EmbeddedFile, error) {
	loadFilesOnce()
	if cachedFilesErr != nil {
		return nil, cachedFilesErr
	}
	return slices.Clone(cachedFiles), nil
}

// ModulePaths returns a fresh deterministically sorted list of all embedded
// std.* module paths.
func ModulePaths() []string {
	loadFilesOnce()
	if cachedFilesErr != nil {
		return nil
	}
	return slices.Clone(cachedModPaths)
}

// IsKnownStdModule reports whether modPath is one of the embedded std.* modules.
func IsKnownStdModule(modPath string) bool {
	loadFilesOnce()
	if cachedFilesErr != nil {
		return false
	}
	_, found := slices.BinarySearch(cachedModPaths, modPath)
	return found
}

// FileByModule returns the embedded file for modPath if present.
func FileByModule(modPath string) (EmbeddedFile, bool) {
	loadFilesOnce()
	if cachedFilesErr != nil {
		return EmbeddedFile{}, false
	}
	for _, f := range cachedFiles {
		if f.ModulePath == modPath {
			return f, true
		}
	}
	return EmbeddedFile{}, false
}
