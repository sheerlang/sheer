package pkg

import (
	"cmp"
	"context"
	"fmt"
	"maps"
	"os"
	"path/filepath"
	"slices"
	"strings"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/sir"
)

func cloneDepTargetsSorted(src map[string]string) map[string]string {
	if len(src) == 0 {
		return nil
	}
	out := make(map[string]string, len(src))
	for _, alias := range slices.Sorted(maps.Keys(src)) {
		out[alias] = src[alias]
	}
	return out
}

func packageRecordSource(kind PackageSourceKind) string {
	switch kind {
	case SourceRoot:
		return "root"
	case SourcePath:
		return "path"
	case SourceGit:
		return "git"
	case SourceGitSubdir:
		return "git-subdir"
	default:
		return string(kind)
	}
}

// CheckWorkspace lowers an already-loaded LoadedWorkspace into sir.CheckFiles
// using the single-read, LF-normalized RawPackageFiles buffers with zero disk
// re-reading (P1-8, C4). External package files receive package-qualified
// DisplayPath (`<pkg>:<relPath>`, M8) while keeping package-relative RelPath
// for layer glob classification (M6).
func CheckWorkspace(ws *LoadedWorkspace, asDependency bool) *sir.Program {
	if ws == nil || ws.Root == nil {
		return sir.NewProgram(nil)
	}

	lockByNS := make(map[string]LockedPackage)
	if ws.LockFile != nil {
		for _, lp := range ws.LockFile.Packages {
			lockByNS[lp.Name] = lp
		}
	}

	pkgRecords := make([]*sir.PackageRecord, 0, len(ws.Packages))
	var rootInputs []*sir.FileInput
	var extInputs []*sir.FileInput

	for _, lp := range ws.Packages {
		if lp == nil {
			continue
		}
		depAliases := cloneDepTargetsSorted(lp.DepTargets)

		var version string
		if lp.Manifest != nil {
			version = lp.Manifest.Version
		}
		var contentHash string
		if lp.Raw != nil {
			contentHash = lp.Raw.ContentHash
		}
		var target string
		switch lp.Source {
		case SourcePath:
			target = lp.PathRel
		case SourceGit, SourceGitSubdir:
			target = lp.GitURL
		}

		rec := &sir.PackageRecord{
			CanonicalName: lp.CanonicalName,
			PackageName:   lp.PackageName,
			Version:       version,
			Source:        packageRecordSource(lp.Source),
			Target:        target,
			Subdir:        lp.GitSubdir,
			Rev:           lp.GitRev,
			ContentHash:   contentHash,
			IsExternal:    !lp.IsRoot,
			Manifest:      lp.Manifest,
			DepAliases:    depAliases,
		}
		if locked, ok := lockByNS[lp.CanonicalName]; ok {
			rec.RequestedRefs = slices.Clone(locked.RequestedRefs)
			rec.ViaParent = locked.ViaParent
			rec.ViaPath = locked.ViaPath
		}
		pkgRecords = append(pkgRecords, rec)

		if lp.Raw == nil {
			continue
		}
		for _, sf := range lp.Raw.SourceFiles {
			displayPath := sf.RelPath
			if !lp.IsRoot {
				displayPath = fmt.Sprintf("%s:%s", lp.CanonicalName, sf.RelPath)
			}
			in := &sir.FileInput{
				RelPath:         sf.RelPath,
				DisplayPath:     displayPath,
				Source:          string(sf.Bytes),
				Package:         lp.CanonicalName,
				PackageManifest: lp.Manifest,
				DepAliases:      depAliases,
				IsTestFile:      sf.IsTestFile,
				IsExternal:      !lp.IsRoot,
			}
			if lp.IsRoot {
				rootInputs = append(rootInputs, in)
			} else {
				extInputs = append(extInputs, in)
			}
		}
	}

	slices.SortFunc(pkgRecords, func(a, b *sir.PackageRecord) int {
		return cmp.Compare(a.CanonicalName, b.CanonicalName)
	})

	prog := sir.CheckFiles(ws.Root.Manifest, rootInputs, sir.CheckOptions{
		ExternalInputs: extInputs,
		Packages:       pkgRecords,
		AsDependency:   asDependency,
	})

	if len(ws.Diagnostics) > 0 {
		prog.Diagnostics = append(prog.Diagnostics, ws.Diagnostics...)
		cst.SortDiagnostics(prog.Diagnostics)
	}
	return prog
}

// CheckDir loads a workspace directory offline and runs full multi-package SIR checking.
func CheckDir(root string, opts LoadOptions) (*sir.Program, *LoadedWorkspace, error) {
	ws, err := LoadWorkspace(root, opts)
	if err != nil {
		return nil, nil, err
	}
	prog := CheckWorkspace(ws, opts.AsDependency)
	return prog, ws, nil
}

// findEnclosingManifestDir walks upward from startDir looking for a regular
// non-symlink sheer.toml file. Returns ("", false) if none exists.
func findEnclosingManifestDir(startDir string) (string, bool) {
	cur := canonicalFSPath(startDir)
	for {
		cand := filepath.Join(cur, "sheer.toml")
		if linfo, err := os.Lstat(cand); err == nil && linfo.Mode().IsRegular() {
			return cur, true
		}
		parent := filepath.Dir(cur)
		if parent == cur {
			return "", false
		}
		cur = parent
	}
}

func isIgnoredWorkspaceSubtree(relSlash string) bool {
	segs := strings.Split(relSlash, "/")
	if len(segs) == 0 {
		return false
	}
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

// CheckTarget checks either a workspace directory or a single `.sheer` file.
// When target is a `.sheer` file inside an enclosing package containing sheer.toml,
// the full enclosing workspace is loaded and checked so dependencies and layers
// resolve accurately, and ws.TargetModule / ws.TargetFile record the targeted file.
// Otherwise, target is loaded as an unlayered standalone single-file program.
func CheckTarget(target string, opts LoadOptions) (*sir.Program, *LoadedWorkspace, error) {
	if strings.TrimSpace(target) == "" {
		return nil, nil, NewError(CodeManifestSyntax, "", "target path must not be empty")
	}
	absPath, err := filepath.Abs(target)
	if err != nil {
		return nil, nil, WrapError(CodeManifestSyntax, target, "failed to resolve target path", err)
	}
	info, err := os.Stat(absPath)
	if err != nil {
		return nil, nil, WrapError(CodeManifestSyntax, absPath, "failed to stat target path", err)
	}
	if info.IsDir() {
		return CheckDir(absPath, opts)
	}

	base := filepath.Base(absPath)
	if !strings.HasSuffix(base, ".sheer") {
		return nil, nil, NewError(CodeManifestSyntax, absPath,
			fmt.Sprintf("target %q must be a workspace directory or a `.sheer` file", target))
	}

	canonFile := canonicalFSPath(absPath)
	if wsRoot, found := findEnclosingManifestDir(filepath.Dir(canonFile)); found {
		if rel, relErr := filepath.Rel(wsRoot, canonFile); relErr == nil {
			relSlash := filepath.ToSlash(rel)
			if relSlash != "" && !strings.HasPrefix(relSlash, "../") && relSlash != ".." && !isIgnoredWorkspaceSubtree(relSlash) {
				ws, loadErr := LoadWorkspace(wsRoot, opts)
				if loadErr != nil {
					return nil, nil, loadErr
				}
				prog := CheckWorkspace(ws, opts.AsDependency)
				ws.TargetFile = relSlash
				for _, m := range prog.Modules {
					if m != nil && !m.IsExternal && m.SourceRelPath == relSlash {
						ws.TargetModule = m.Path
						break
					}
				}
				return prog, ws, nil
			}
		}
	}

	ws, err := LoadTarget(absPath, opts)
	if err != nil {
		return nil, nil, err
	}
	prog := CheckWorkspace(ws, opts.AsDependency)
	ws.TargetFile = base
	if len(prog.Modules) == 1 && prog.Modules[0] != nil {
		ws.TargetModule = prog.Modules[0].Path
	}
	return prog, ws, nil
}

// CheckGitRef loads a historical Git commit snapshot of repoDir at gitRef
// completely offline (C2) and runs full multi-package SIR checking.
func CheckGitRef(repoDir, gitRef string, opts LoadOptions) (*sir.Program, *LoadedWorkspace, error) {
	ws, err := LoadGitRefWorkspace(repoDir, gitRef, opts)
	if err != nil {
		return nil, nil, err
	}
	prog := CheckWorkspace(ws, opts.AsDependency)
	return prog, ws, nil
}

// CheckSingleFileFromGitRef extracts a single `.sheer` file from gitRef in
// gitRoot using raw `ls-tree -r -z --full-tree` + `cat-file --batch`, rejecting
// symlinks (120000) and submodules (160000) with SHR-PKG-UNSAFE-FILE, and checks
// it as an unlayered single-file program.
func CheckSingleFileFromGitRef(gitRoot, gitRef, relSlashPath string) (*sir.Program, *LoadedWorkspace, error) {
	if strings.TrimSpace(gitRoot) == "" {
		gitRoot = "."
	}
	absRepo := canonicalFSPath(gitRoot)
	normRel := strings.ReplaceAll(strings.TrimSpace(relSlashPath), "\\", "/")
	for strings.HasPrefix(normRel, "./") {
		normRel = normRel[2:]
	}
	if err := ValidatePackageRelPath(normRel); err != nil {
		return nil, nil, err
	}
	if !strings.HasSuffix(normRel, ".sheer") {
		return nil, nil, NewError(CodeManifestSyntax, normRel,
			fmt.Sprintf("git target %q must be a `.sheer` file", relSlashPath))
	}

	ctx := context.Background()
	var ws *LoadedWorkspace
	runErr := withTempEmptyHooksDir(func(hooksDir string) error {
		commitOID, err := ResolveGitCommitOID(ctx, absRepo, gitRef, hooksDir)
		if err != nil {
			return err
		}
		entries, err := ReadGitTreeEntries(ctx, absRepo, commitOID, hooksDir)
		if err != nil {
			return err
		}
		if err := CheckGitPathNoUnsafePrefix(entries, normRel); err != nil {
			return err
		}
		rawBytes, found, err := ReadGitOptionalFileFromEntries(ctx, absRepo, entries, normRel, hooksDir)
		if err != nil {
			return err
		}
		if !found {
			return NewError(CodePkgGit, normRel,
				fmt.Sprintf("file %q not found in git ref %q", normRel, gitRef))
		}
		normSrc, err := NormalizeSourceBytes(normRel, rawBytes)
		if err != nil {
			return err
		}

		normManifest := []byte(singleFileSyntheticManifest)
		manifest, err := parseManifestStrict("sheer.toml", normManifest)
		if err != nil {
			return err
		}

		srcFile := RawSourceFile{
			RelPath:    normRel,
			Bytes:      normSrc,
			IsTestFile: sir.IsTestFilePath(normRel),
		}
		rawPkg := &RawPackageFiles{
			Dir:           absRepo,
			ManifestBytes: normManifest,
			SourceFiles:   []RawSourceFile{srcFile},
			ContentHash:   ComputePackageHash(normManifest, []RawSourceFile{srcFile}),
		}
		rootPkg := &LoadedPackage{
			CanonicalName: manifest.CanonicalName,
			PackageName:   manifest.PackageName,
			Dir:           absRepo,
			IsRoot:        true,
			Source:        SourceRoot,
			Manifest:      manifest,
			Raw:           rawPkg,
			DepTargets:    make(map[string]string),
		}
		ws = &LoadedWorkspace{
			RootDir:      absRepo,
			Root:         rootPkg,
			Packages:     []*LoadedPackage{rootPkg},
			PackageByNS:  map[string]*LoadedPackage{rootPkg.CanonicalName: rootPkg},
			GitRef:       gitRef,
			GitCommitOID: commitOID,
			TargetFile:   normRel,
		}
		return nil
	})
	if runErr != nil {
		return nil, nil, runErr
	}

	prog := CheckWorkspace(ws, false)
	if len(prog.Modules) == 1 && prog.Modules[0] != nil {
		ws.TargetModule = prog.Modules[0].Path
	}
	return prog, ws, nil
}
