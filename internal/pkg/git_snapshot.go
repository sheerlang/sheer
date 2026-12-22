package pkg

import (
	"bufio"
	"bytes"
	"cmp"
	"context"
	"fmt"
	"io"
	"slices"
	"strconv"
	"strings"

	"github.com/sheerlang/sheer/internal/sir"
)

// GitTreeEntry represents a single entry emitted by `git ls-tree -r -z --full-tree`.
type GitTreeEntry struct {
	Mode    string
	ObjType string
	OID     string
	RawPath string
}

// SelectedGitBlob identifies a Git blob object to retrieve via `cat-file --batch`.
type SelectedGitBlob struct {
	RelPath string
	OID     string
}

// ResolveGitCommitOID resolves gitRef in repoDir to its 40-char lowercase commit
// OID using `--no-replace-objects` and `--end-of-options`.
func ResolveGitCommitOID(ctx context.Context, repoDir, gitRef, hooksDir string) (string, error) {
	if strings.TrimSpace(gitRef) == "" {
		return "", NewError(CodePkgGit, repoDir, "git ref must not be empty")
	}
	if strings.HasPrefix(gitRef, "-") {
		return "", NewError(CodePkgGit, repoDir, fmt.Sprintf("invalid git ref %q: must not start with '-'", gitRef))
	}
	out, err := runGitCommand(ctx, GitCmdOptions{
		WorkDir:  repoDir,
		HooksDir: hooksDir,
		Online:   false,
	}, "rev-parse", "--verify", "--quiet", "--end-of-options", gitRef+"^{commit}")
	if err != nil {
		return "", WrapError(CodePkgGit, repoDir, fmt.Sprintf("failed to resolve git ref %q", gitRef), err)
	}
	oid := strings.TrimSpace(string(out))
	if err := ValidateGitRev(oid); err != nil {
		return "", NewError(CodePkgGit, repoDir, fmt.Sprintf("git rev-parse %q returned invalid commit OID %q", gitRef, oid))
	}
	return oid, nil
}

// ResolveGitRepoPrefix resolves the subdirectory prefix of repoDir within its
// enclosing Git repository via `rev-parse --show-prefix` ("" at repo root or
// "sub/dir" without trailing slash).
func ResolveGitRepoPrefix(ctx context.Context, repoDir, hooksDir string) (string, error) {
	out, err := runGitCommand(ctx, GitCmdOptions{
		WorkDir:  repoDir,
		HooksDir: hooksDir,
		Online:   false,
	}, "rev-parse", "--show-prefix")
	if err != nil {
		return "", WrapError(CodePkgGit, repoDir, "failed to resolve git repository prefix", err)
	}
	prefix := strings.TrimRight(string(out), "\r\n")
	if prefix == "" {
		return "", nil
	}
	prefix = strings.ReplaceAll(prefix, "\\", "/")
	prefix = strings.TrimSuffix(prefix, "/")
	if prefix == "" {
		return "", nil
	}
	if err := ValidateSubdir(prefix); err != nil {
		return "", NewError(CodePkgUnsafeFile, repoDir, fmt.Sprintf("invalid git repository prefix %q", prefix))
	}
	return prefix, nil
}

// ParseLsTreeZ parses NUL-delimited `git ls-tree -r -z --full-tree` output.
func ParseLsTreeZ(data []byte) ([]GitTreeEntry, error) {
	if len(data) == 0 {
		return nil, nil
	}
	var entries []GitTreeEntry
	for len(data) > 0 {
		nulIdx := bytes.IndexByte(data, 0)
		var rec []byte
		if nulIdx < 0 {
			rec = data
			data = nil
		} else {
			rec = data[:nulIdx]
			data = data[nulIdx+1:]
		}
		if len(rec) == 0 {
			continue
		}
		tabIdx := bytes.IndexByte(rec, '\t')
		if tabIdx < 0 {
			return nil, NewError(CodePkgUnsafeFile, "", fmt.Sprintf("malformed git ls-tree record %q: missing tab", string(rec)))
		}
		meta := string(rec[:tabIdx])
		rawPath := string(rec[tabIdx+1:])
		fields := strings.Split(meta, " ")
		if len(fields) != 3 {
			return nil, NewError(CodePkgUnsafeFile, rawPath, fmt.Sprintf("malformed git ls-tree metadata %q", meta))
		}
		if ValidateGitRev(fields[2]) != nil {
			return nil, NewError(CodePkgUnsafeFile, rawPath, fmt.Sprintf("malformed git ls-tree OID %q", fields[2]))
		}
		entries = append(entries, GitTreeEntry{
			Mode:    fields[0],
			ObjType: fields[1],
			OID:     fields[2],
			RawPath: rawPath,
		})
	}
	return entries, nil
}

// MaxGitLsTreeBytes caps raw `git ls-tree -r -z` stdout buffering to prevent
// memory exhaustion on repositories containing millions of non-Sheer entries.
const MaxGitLsTreeBytes = 64 * 1024 * 1024

// ReadGitTreeEntries reads all tree entries for commitOID in repoDir using
// `--no-replace-objects ls-tree -r -z --full-tree` with a bounded stdout cap.
func ReadGitTreeEntries(ctx context.Context, repoDir, commitOID, hooksDir string) ([]GitTreeEntry, error) {
	if err := ValidateGitRev(commitOID); err != nil {
		return nil, err
	}
	out, err := runGitCommandLimited(ctx, GitCmdOptions{
		WorkDir:  repoDir,
		HooksDir: hooksDir,
		Online:   false,
	}, MaxGitLsTreeBytes, "ls-tree", "-r", "-z", "--full-tree", commitOID)
	if err != nil {
		if ErrorCode(err) == CodePkgLimit {
			return nil, err
		}
		return nil, WrapError(CodePkgGit, repoDir, fmt.Sprintf("git ls-tree failed for %s", commitOID), err)
	}
	return ParseLsTreeZ(out)
}

// FetchGitBlobsBatch streams raw blob bytes for blobs from repoDir using
// `--no-replace-objects cat-file --batch`, failing immediately on `<oid> missing`
// or resource cap violations (SHR-PKG-LIMIT).
func FetchGitBlobsBatch(ctx context.Context, repoDir string, blobs []SelectedGitBlob, hooksDir string) ([][]byte, error) {
	if len(blobs) == 0 {
		return nil, nil
	}
	cmd, err := newHardenedGitCmd(ctx, GitCmdOptions{
		WorkDir:  repoDir,
		HooksDir: hooksDir,
		Online:   false,
	}, "cat-file", "--batch")
	if err != nil {
		return nil, err
	}

	stdinPipe, err := cmd.StdinPipe()
	if err != nil {
		return nil, WrapError(CodePkgGit, repoDir, "git cat-file --batch stdin pipe failed", err)
	}
	stdoutPipe, err := cmd.StdoutPipe()
	if err != nil {
		_ = stdinPipe.Close()
		return nil, WrapError(CodePkgGit, repoDir, "git cat-file --batch stdout pipe failed", err)
	}
	var stderrBuf bytes.Buffer
	cmd.Stderr = &stderrBuf

	if err := cmd.Start(); err != nil {
		return nil, WrapError(CodePkgGit, repoDir, "failed to start git cat-file --batch", err)
	}

	writeErrCh := make(chan error, 1)
	go func() {
		bw := bufio.NewWriter(stdinPipe)
		var wErr error
		for _, b := range blobs {
			if _, err := bw.WriteString(b.OID); err != nil {
				wErr = err
				break
			}
			if err := bw.WriteByte('\n'); err != nil {
				wErr = err
				break
			}
		}
		if wErr == nil {
			wErr = bw.Flush()
		}
		if closeErr := stdinPipe.Close(); wErr == nil && closeErr != nil {
			wErr = closeErr
		}
		writeErrCh <- wErr
	}()

	abort := func(cause error) ([][]byte, error) {
		if cmd.Process != nil {
			_ = cmd.Process.Kill()
		}
		_ = stdoutPipe.Close()
		<-writeErrCh
		_ = cmd.Wait()
		return nil, cause
	}

	br := bufio.NewReader(stdoutPipe)
	contents := make([][]byte, len(blobs))
	var totalBytes int64

	for i, b := range blobs {
		headerLine, err := br.ReadString('\n')
		if err != nil {
			return abort(WrapError(CodePkgGit, b.RelPath, fmt.Sprintf("cat-file --batch header read failed for %s", b.OID), err))
		}
		headerLine = strings.TrimSuffix(headerLine, "\n")
		parts := strings.Split(headerLine, " ")
		if len(parts) == 2 && parts[1] == "missing" {
			return abort(NewError(CodePkgGit, b.RelPath, fmt.Sprintf("missing git blob object %s for %q", b.OID, b.RelPath)))
		}
		if len(parts) != 3 {
			return abort(NewError(CodePkgGit, b.RelPath, fmt.Sprintf("unexpected cat-file --batch header %q", headerLine)))
		}
		if parts[0] != b.OID {
			return abort(NewError(CodePkgGit, b.RelPath, fmt.Sprintf("cat-file OID mismatch: want %s, got %s", b.OID, parts[0])))
		}
		if parts[1] != "blob" {
			return abort(NewError(CodePkgUnsafeFile, b.RelPath, fmt.Sprintf("expected blob object for %q, got %q", b.RelPath, parts[1])))
		}
		size, err := strconv.ParseInt(parts[2], 10, 64)
		if err != nil || size < 0 {
			return abort(NewError(CodePkgGit, b.RelPath, fmt.Sprintf("invalid blob size %q for %q", parts[2], b.RelPath)))
		}
		if size > MaxFileBytes {
			return abort(NewError(CodePkgLimit, b.RelPath,
				fmt.Sprintf("git blob %q exceeds maximum file size (%d > %d bytes)", b.RelPath, size, MaxFileBytes)))
		}
		if totalBytes+size > MaxPackageBytes {
			return abort(NewError(CodePkgLimit, b.RelPath,
				fmt.Sprintf("git package exceeds maximum total size (%d > %d bytes)", totalBytes+size, MaxPackageBytes)))
		}

		buf := make([]byte, size)
		if _, err := io.ReadFull(br, buf); err != nil {
			return abort(WrapError(CodePkgGit, b.RelPath, fmt.Sprintf("cat-file --batch body read failed for %s", b.OID), err))
		}
		termByte, err := br.ReadByte()
		if err != nil || termByte != '\n' {
			return abort(NewError(CodePkgGit, b.RelPath, fmt.Sprintf("missing trailing LF after blob %s", b.OID)))
		}

		totalBytes += size
		contents[i] = buf
	}

	writeErr := <-writeErrCh
	waitErr := cmd.Wait()
	if waitErr != nil {
		msg := strings.TrimSpace(stderrBuf.String())
		if msg != "" {
			return nil, WrapError(CodePkgGit, repoDir, fmt.Sprintf("git cat-file --batch failed: %s", msg), waitErr)
		}
		return nil, WrapError(CodePkgGit, repoDir, "git cat-file --batch failed", waitErr)
	}
	if writeErr != nil {
		return nil, WrapError(CodePkgGit, repoDir, "git cat-file --batch stdin write failed", writeErr)
	}
	return contents, nil
}

func shouldSkipGitRelPath(relPath string) bool {
	if relPath == "" {
		return true
	}
	segs := strings.Split(relPath, "/")
	if segs[0] == "vendor" || segs[0] == "testdata" {
		return true
	}
	for _, seg := range segs {
		if seg == ".git" {
			return true
		}
	}
	return false
}

// CheckGitPathNoUnsafePrefix checks that neither repoRelDir itself nor any of
// its ancestor prefixes is a symlink (120000) or submodule (160000) in entries.
func CheckGitPathNoUnsafePrefix(entries []GitTreeEntry, repoRelDir string) error {
	if repoRelDir == "" {
		return nil
	}
	segs := strings.Split(repoRelDir, "/")
	prefixes := make(map[string]bool, len(segs))
	cur := ""
	for _, seg := range segs {
		if cur == "" {
			cur = seg
		} else {
			cur += "/" + seg
		}
		prefixes[cur] = true
	}
	for _, e := range entries {
		if prefixes[e.RawPath] {
			switch e.Mode {
			case "120000":
				return NewError(CodePkgUnsafeFile, e.RawPath, fmt.Sprintf("symlink %q blocks path dependency traversal", e.RawPath))
			case "160000":
				return NewError(CodePkgUnsafeFile, e.RawPath, fmt.Sprintf("gitlink/submodule %q blocks path dependency traversal", e.RawPath))
			}
		}
	}
	return nil
}

// ReadGitPackageFilesFromEntries extracts, validates, normalizes, and hashes a
// Sheer package scoped to subdir from pre-read Git tree entries (P0-3, C2).
func ReadGitPackageFilesFromEntries(
	ctx context.Context,
	repoDir string,
	entries []GitTreeEntry,
	subdir string,
	isDependency bool,
	hooksDir string,
) (*RawPackageFiles, error) {
	if subdir != "" {
		if err := ValidateSubdir(subdir); err != nil {
			return nil, err
		}
		if err := CheckGitPathNoUnsafePrefix(entries, subdir); err != nil {
			return nil, err
		}
	}
	prefix := ""
	if subdir != "" {
		prefix = subdir + "/"
	}

	type scopedEntry struct {
		entry   GitTreeEntry
		relPath string
	}

	// Pass 1: Scope entries to subdir and skip .git / top-level vendor & testdata.
	var scoped []scopedEntry
	nestedDirsMap := make(map[string]bool)
	for _, e := range entries {
		var rel string
		if prefix != "" {
			if !strings.HasPrefix(e.RawPath, prefix) {
				continue
			}
			rel = strings.TrimPrefix(e.RawPath, prefix)
		} else {
			rel = e.RawPath
		}
		if shouldSkipGitRelPath(rel) {
			continue
		}
		scoped = append(scoped, scopedEntry{entry: e, relPath: rel})

		// Detect child directory S != root containing sheer.toml (regular file blob).
		if strings.HasSuffix(rel, "/sheer.toml") && (e.Mode == "100644" || e.Mode == "100755") {
			childDir := strings.TrimSuffix(rel, "/sheer.toml")
			if childDir != "" {
				nestedDirsMap[childDir] = true
			}
		}
	}

	// Compute minimal top-level nested package dirs (ignore nested-inside-nested)
	// in deterministic sorted order.
	nestedDirs := make([]string, 0, len(nestedDirsMap))
	for _, item := range scoped {
		if strings.HasSuffix(item.relPath, "/sheer.toml") && (item.entry.Mode == "100644" || item.entry.Mode == "100755") {
			childDir := strings.TrimSuffix(item.relPath, "/sheer.toml")
			if childDir != "" && nestedDirsMap[childDir] {
				nestedDirs = append(nestedDirs, childDir)
				nestedDirsMap[childDir] = false
			}
		}
	}
	slices.Sort(nestedDirs)
	var topNested []string
	for _, d := range nestedDirs {
		covered := false
		for _, prev := range topNested {
			if strings.HasPrefix(d, prev+"/") {
				covered = true
				break
			}
		}
		if !covered {
			topNested = append(topNested, d)
		}
	}

	matchNestedOwner := func(rel string) string {
		for _, nd := range topNested {
			if rel == nd || strings.HasPrefix(rel, nd+"/") {
				return nd
			}
		}
		return ""
	}

	// Pass 2: Validate all non-nested entries (including every directory prefix
	// for cross-OS case-collision parity with ReadLocalPackageFiles) before
	// extracting any blobs.
	var allRelPaths []string
	seenExactPaths := make(map[string]bool)
	recordRelPathAndDirs := func(p string) {
		if !seenExactPaths[p] {
			seenExactPaths[p] = true
			allRelPaths = append(allRelPaths, p)
		}
		for idx := strings.LastIndexByte(p, '/'); idx > 0; idx = strings.LastIndexByte(p[:idx], '/') {
			dir := p[:idx]
			if !seenExactPaths[dir] {
				seenExactPaths[dir] = true
				allRelPaths = append(allRelPaths, dir)
			}
		}
	}

	var selected []SelectedGitBlob
	hasManifest := false
	nestedHasSheer := make(map[string]bool)

	for _, item := range scoped {
		if owner := matchNestedOwner(item.relPath); owner != "" {
			recordRelPathAndDirs(owner)
			if strings.HasSuffix(item.relPath, ".sheer") && (item.entry.Mode == "100644" || item.entry.Mode == "100755") {
				nestedHasSheer[owner] = true
			}
			continue
		}

		e := item.entry
		rel := item.relPath
		switch e.Mode {
		case "120000":
			return nil, NewError(CodePkgUnsafeFile, rel, fmt.Sprintf("symlink %q is forbidden in git package snapshot", rel))
		case "160000":
			return nil, NewError(CodePkgUnsafeFile, rel, fmt.Sprintf("gitlink/submodule %q is forbidden in git package snapshot", rel))
		case "100644", "100755":
			// Regular file modes allowed.
		default:
			return nil, NewError(CodePkgUnsafeFile, rel, fmt.Sprintf("unsupported git entry mode %q for %q", e.Mode, rel))
		}
		if e.ObjType != "blob" {
			return nil, NewError(CodePkgUnsafeFile, rel, fmt.Sprintf("expected blob object for %q, got %q", rel, e.ObjType))
		}
		if err := ValidatePackageRelPath(rel); err != nil {
			return nil, err
		}
		recordRelPathAndDirs(rel)

		if rel == "sheer.toml" {
			hasManifest = true
			selected = append(selected, SelectedGitBlob{RelPath: rel, OID: e.OID})
			continue
		}
		if strings.HasSuffix(rel, ".sheer") {
			if isDependency && sir.IsTestFilePath(rel) {
				// P2: exclude *_test.sheer from both SourceFiles and ContentHash for dependencies.
				continue
			}
			selected = append(selected, SelectedGitBlob{RelPath: rel, OID: e.OID})
		}
	}

	if err := ValidateNoCaseCollisions(allRelPaths); err != nil {
		return nil, err
	}
	if !hasManifest {
		target := "sheer.toml"
		if subdir != "" {
			target = subdir + "/sheer.toml"
		}
		return nil, NewError(CodeManifestSyntax, target, fmt.Sprintf("sheer.toml not found in git snapshot at subdir %q", subdir))
	}
	if len(selected) > MaxPackageFiles {
		return nil, NewError(CodePkgLimit, subdir,
			fmt.Sprintf("git package exceeds maximum file count (%d > %d)", len(selected), MaxPackageFiles))
	}

	slices.SortFunc(selected, func(a, b SelectedGitBlob) int {
		return cmp.Compare(a.RelPath, b.RelPath)
	})

	rawBlobs, err := FetchGitBlobsBatch(ctx, repoDir, selected, hooksDir)
	if err != nil {
		return nil, err
	}

	var manifestBytes []byte
	sourceFiles := make([]RawSourceFile, 0, len(selected))
	for i, sel := range selected {
		if sel.RelPath == "sheer.toml" {
			norm, err := NormalizeManifestBytes(sel.RelPath, rawBlobs[i])
			if err != nil {
				return nil, err
			}
			manifestBytes = norm
			continue
		}
		norm, err := NormalizeSourceBytes(sel.RelPath, rawBlobs[i])
		if err != nil {
			return nil, err
		}
		sourceFiles = append(sourceFiles, RawSourceFile{
			RelPath:    sel.RelPath,
			Bytes:      norm,
			IsTestFile: sir.IsTestFilePath(sel.RelPath),
		})
	}

	var unrefNested []string
	for _, nd := range topNested {
		if nestedHasSheer[nd] {
			unrefNested = append(unrefNested, nd)
		}
	}

	return &RawPackageFiles{
		Dir:                subdir,
		ManifestBytes:      manifestBytes,
		SourceFiles:        sourceFiles,
		ContentHash:        ComputePackageHash(manifestBytes, sourceFiles),
		UnreferencedNested: unrefNested,
	}, nil
}

// ReadGitPackageFiles reads a Sheer package directly from commitOID at subdir
// inside repoDir using raw `ls-tree` + `cat-file --batch` (P0-3).
func ReadGitPackageFiles(
	ctx context.Context,
	repoDir, commitOID, subdir string,
	isDependency bool,
	hooksDir string,
) (*RawPackageFiles, error) {
	entries, err := ReadGitTreeEntries(ctx, repoDir, commitOID, hooksDir)
	if err != nil {
		return nil, err
	}
	return ReadGitPackageFilesFromEntries(ctx, repoDir, entries, subdir, isDependency, hooksDir)
}

// ReadGitOptionalFileFromEntries reads a single optional file (such as
// sheer.lock) from pre-read Git tree entries, rejecting symlinks/gitlinks.
func ReadGitOptionalFileFromEntries(
	ctx context.Context,
	repoDir string,
	entries []GitTreeEntry,
	rawPath string,
	hooksDir string,
) ([]byte, bool, error) {
	for _, e := range entries {
		if e.RawPath != rawPath {
			continue
		}
		switch e.Mode {
		case "120000":
			return nil, false, NewError(CodePkgUnsafeFile, rawPath, fmt.Sprintf("symlink %q is forbidden in git snapshot", rawPath))
		case "160000":
			return nil, false, NewError(CodePkgUnsafeFile, rawPath, fmt.Sprintf("gitlink/submodule %q is forbidden in git snapshot", rawPath))
		case "100644", "100755":
		default:
			return nil, false, NewError(CodePkgUnsafeFile, rawPath, fmt.Sprintf("unsupported git mode %q for %q", e.Mode, rawPath))
		}
		if e.ObjType != "blob" {
			return nil, false, NewError(CodePkgUnsafeFile, rawPath, fmt.Sprintf("expected blob for %q, got %q", rawPath, e.ObjType))
		}
		blobs, err := FetchGitBlobsBatch(ctx, repoDir, []SelectedGitBlob{{RelPath: rawPath, OID: e.OID}}, hooksDir)
		if err != nil {
			return nil, false, err
		}
		return blobs[0], true, nil
	}
	return nil, false, nil
}
