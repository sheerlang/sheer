package pkg

import (
	"cmp"
	"context"
	"fmt"
	"os"
	"path/filepath"
	"runtime"
	"slices"
	"strings"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/sir"
)

// PackageSourceKind identifies how a package in a LoadedWorkspace was sourced.
type PackageSourceKind string

const (
	SourceRoot      PackageSourceKind = "root"
	SourcePath      PackageSourceKind = "path"
	SourceGit       PackageSourceKind = "git"
	SourceGitSubdir PackageSourceKind = "git-path"
)

// LoadedPackage represents a single validated, single-read package in a workspace.
type LoadedPackage struct {
	CanonicalName string            // canonical <ns> (e.g. "acme_money")
	PackageName   string            // raw [package].name (e.g. "acme-money")
	Dir           string            // filesystem directory (or repo-relative path for git-ref)
	IsRoot        bool
	Source        PackageSourceKind
	GitURL        string            // canonical git URL for git / git-path packages
	GitRev        string            // 40-char lowercase commit SHA for git / git-path packages
	GitSubdir     string            // normalized subdir within git repo
	PathRel       string            // declared relative path if sourced via path
	Manifest      *sir.Manifest
	Raw           *RawPackageFiles  // single-read normalized manifest + source buffers + ContentHash
	DepTargets    map[string]string // declared alias -> resolved target CanonicalName
}

// LoadedWorkspace represents a fully resolved, verified package graph ready
// for sir.CheckProgram, verify, interp, and codegen.
type LoadedWorkspace struct {
	RootDir      string
	Root         *LoadedPackage
	Packages     []*LoadedPackage          // deterministic: Root first, then deps sorted by CanonicalName
	PackageByNS  map[string]*LoadedPackage // CanonicalName -> *LoadedPackage
	LockFile     *LockFile                 // non-nil when git deps exist
	Diagnostics  []cst.Diagnostic          // non-fatal warnings (e.g. SHR-PKG-UNREFERENCED-NESTED)
	GitRef       string                    // non-empty when loaded via LoadGitRefWorkspace
	GitCommitOID string                    // non-empty when loaded via LoadGitRefWorkspace
	TargetModule string                    // canonical module path when targeted at a single .sheer file
	TargetFile   string                    // package-relative slash path when targeted at a single .sheer file
}

// LoadOptions controls offline workspace loading (LoadWorkspace / LoadTarget / LoadGitRefWorkspace).
type LoadOptions struct {
	AsDependency bool   // reject root [overrides], forbid file:/// URLs, exclude root *_test.sheer
	Locked       bool   // enforce strict lockfile consistency (always enforced when git deps exist)
	CacheDir     string // optional cache root override (defaults to ResolveCacheRoot)
}

// LockOptions controls online dependency resolution and sheer.lock generation (LockWorkspace).
type LockOptions struct {
	AsDependency bool
	CacheDir     string
}

// FetchOptions controls online dependency fetching and cache repair (FetchWorkspace).
type FetchOptions struct {
	Locked       bool   // never mutate sheer.lock; re-verify upstream ls-remote tag peels match locked rev
	GitBase      string // C3: read sheer.lock & manifests from <GitBase> commit tree and fetch all locked git deps
	AsDependency bool
	CacheDir     string
}

type resolveMode int

const (
	modeOffline resolveMode = iota
	modeLock
	modeFetch
)

type pkgIdentity struct {
	kind         PackageSourceKind // SourceRoot / SourcePath share local/repo-path identity; SourceGit / SourceGitSubdir share git identity
	canonicalDir string
	gitURL       string
	gitRev       string
	gitSubdir    string
}

func identitiesEqual(a, b pkgIdentity) bool {
	aIsPath := a.kind == SourceRoot || a.kind == SourcePath
	bIsPath := b.kind == SourceRoot || b.kind == SourcePath
	if aIsPath && bIsPath {
		if runtime.GOOS == "windows" {
			return strings.EqualFold(a.canonicalDir, b.canonicalDir)
		}
		return a.canonicalDir == b.canonicalDir
	}
	aIsGit := a.kind == SourceGit || a.kind == SourceGitSubdir
	bIsGit := b.kind == SourceGit || b.kind == SourceGitSubdir
	if aIsGit && bIsGit {
		return a.gitURL == b.gitURL && a.gitRev == b.gitRev && a.gitSubdir == b.gitSubdir
	}
	return false
}

type viaEdge struct {
	parentNS string
	relPath  string
}

type resolvedNode struct {
	pkg           *LoadedPackage
	identity      pkgIdentity
	allowFile     bool
	requestedRefs []string
	viaEdges      []viaEdge
	gitDepNames   []string
	// For local mode: abs filesystem dir. For git-ref mode: repo-relative subdir ("" at repo root).
	pathBase string
}

type gitRefSource struct {
	repoDir   string
	gitRef    string
	commitOID string
	pkgPrefix string // "" or "a/b"
	entries   []GitTreeEntry
	hooksDir  string
}

type resolver struct {
	ctx          context.Context
	mode         resolveMode
	asDependency bool
	lockedFlag   bool
	cacheRoot    string
	hooksDir     string

	localRootDir string        // set when loading from local filesystem
	gitRefSrc    *gitRefSource // set when loading from a historical Git commit (--git-base)

	rootManifest  *sir.Manifest
	existingLock  *LockFile
	lockByName    map[string]LockedPackage
	usedOverrides map[string]bool

	nodesOrder  []string
	nodesByNS   map[string]*resolvedNode
	visitState  map[string]int // 0=unvisited, 1=visiting, 2=visited
	visitStack  []string
	loadedPaths []string // canonical dirs (or repo subdirs in git-ref mode) of loaded SourcePath packages

	// Per-invocation network memoization for modeLock / modeFetch.
	tagCache     map[string]string // canonicalURL + "\x00" + tag -> sha40
	fetchedCache map[string]bool   // canonicalURL + "\x00" + rev -> verified
}

func (r *resolver) ensureCacheAndHooks() error {
	if r.cacheRoot != "" && r.hooksDir != "" {
		return nil
	}
	cr, err := resolveEffectiveCacheRoot(r.cacheRoot)
	if err != nil {
		return err
	}
	r.cacheRoot = cr
	if r.mode != modeOffline && r.hooksDir == "" {
		hd, err := CacheEmptyHooksDir(r.cacheRoot)
		if err != nil {
			return err
		}
		r.hooksDir = hd
	}
	return nil
}

func canonicalFSPath(p string) string {
	abs, err := filepath.Abs(p)
	if err != nil {
		return filepath.Clean(p)
	}
	if resolved, err := filepath.EvalSymlinks(abs); err == nil {
		abs = resolved
	}
	clean := filepath.Clean(abs)
	if runtime.GOOS == "windows" && len(clean) >= 2 && clean[1] == ':' {
		clean = strings.ToUpper(clean[:1]) + clean[1:]
	}
	return clean
}

func samePathKey(a, b string) bool {
	if runtime.GOOS == "windows" {
		return strings.EqualFold(a, b)
	}
	return a == b
}

func parseManifestStrict(manifestPath string, normBytes []byte) (*sir.Manifest, error) {
	m, diags := sir.ParseManifestBytes(manifestPath, normBytes)
	if len(diags) > 0 {
		d := diags[0]
		return nil, NewErrorAt(d.Code, d.File, d.Span.Start.Line, d.Message)
	}
	return m, nil
}

func (r *resolver) resolve() (*LoadedWorkspace, error) {
	// 1. Read and parse root package.
	var rawRoot *RawPackageFiles
	var rootManifestPath string
	var rootPathBase string
	var rootDirDisplay string
	var err error

	if r.gitRefSrc != nil {
		rawRoot, err = ReadGitPackageFilesFromEntries(
			r.ctx, r.gitRefSrc.repoDir, r.gitRefSrc.entries, r.gitRefSrc.pkgPrefix, r.asDependency, r.gitRefSrc.hooksDir,
		)
		if err != nil {
			return nil, err
		}
		rootPathBase = r.gitRefSrc.pkgPrefix
		rootDirDisplay = r.gitRefSrc.pkgPrefix
		if r.gitRefSrc.pkgPrefix == "" {
			rootManifestPath = "sheer.toml"
		} else {
			rootManifestPath = r.gitRefSrc.pkgPrefix + "/sheer.toml"
		}
	} else {
		rawRoot, err = ReadLocalPackageFiles(r.localRootDir, r.asDependency)
		if err != nil {
			return nil, err
		}
		rootPathBase = canonicalFSPath(r.localRootDir)
		rootDirDisplay = rootPathBase
		rootManifestPath = filepath.Join(rootPathBase, "sheer.toml")
	}

	rootManifest, err := parseManifestStrict(rootManifestPath, rawRoot.ManifestBytes)
	if err != nil {
		return nil, err
	}
	r.rootManifest = rootManifest

	// Enforce root-only [overrides] and --as-dependency rules.
	if r.asDependency && len(rootManifest.Overrides) > 0 {
		return nil, NewErrorAt(CodeManifestDep, rootManifestPath, rootManifest.Overrides[0].Line,
			"`[overrides]` is forbidden in --as-dependency mode")
	}
	for _, ov := range rootManifest.Overrides {
		if ov.CanonicalName == rootManifest.CanonicalName {
			return nil, NewErrorAt(CodeManifestDep, rootManifestPath, ov.Line,
				fmt.Sprintf("cannot override root package %q in `[overrides]`", ov.CanonicalName))
		}
		if err := r.validateOverrideSpec(ov, rootManifestPath); err != nil {
			return nil, err
		}
	}

	// 2. Load existing sheer.lock (for modeOffline & modeFetch).
	if r.mode == modeOffline || r.mode == modeFetch {
		if err := r.loadExistingLock(); err != nil {
			return nil, err
		}
	}

	// 3. Register root node and run deterministic DFS graph walk.
	rootPkg := &LoadedPackage{
		CanonicalName: rootManifest.CanonicalName,
		PackageName:   rootManifest.PackageName,
		Dir:           rootDirDisplay,
		IsRoot:        true,
		Source:        SourceRoot,
		Manifest:      rootManifest,
		Raw:           rawRoot,
		DepTargets:    make(map[string]string, len(rootManifest.Deps)),
	}
	rootNode := &resolvedNode{
		pkg:       rootPkg,
		identity:  pkgIdentity{kind: SourceRoot, canonicalDir: rootPathBase},
		allowFile: !r.asDependency,
		pathBase:  rootPathBase,
	}
	r.nodesOrder = append(r.nodesOrder, rootPkg.CanonicalName)
	r.nodesByNS[rootPkg.CanonicalName] = rootNode

	if err := r.visitNode(rootNode); err != nil {
		return nil, err
	}

	// 4. Reject dead/unused [overrides] (SHR-MANIFEST-DEP).
	for _, ov := range rootManifest.Overrides {
		if !r.usedOverrides[ov.CanonicalName] {
			return nil, NewErrorAt(CodeManifestDep, rootManifestPath, ov.Line,
				fmt.Sprintf("unused `[overrides.%s]` does not match any dependency in the resolved graph", ov.CanonicalName))
		}
	}

	// 5. Build expected LockFile from all resolved git / git-path packages.
	expectedLock := r.buildExpectedLockFile()
	hasGitDeps := len(expectedLock.Packages) > 0

	switch r.mode {
	case modeOffline, modeFetch:
		if !hasGitDeps {
			// P1-6: stale sheer.lock with entries on a 0-git-dep workspace fails closed.
			if r.existingLock != nil && len(r.existingLock.Packages) > 0 {
				return nil, NewError(CodePkgLockOutdated, r.lockFileDisplayPath(),
					"stale sheer.lock contains locked git packages but workspace has zero git dependencies (run `sheer lock` to clean up)")
			}
			expectedLock = nil
		} else {
			if r.existingLock == nil {
				return nil, NewError(CodePkgLockMissing, r.lockFileDisplayPath(),
					"sheer.lock is required when workspace has git dependencies (run `sheer lock`)")
			}
			if !EqualLockFiles(r.existingLock, expectedLock) {
				return nil, NewError(CodePkgLockOutdated, r.lockFileDisplayPath(),
					"sheer.lock does not match current manifest dependency graph (run `sheer lock` to update)")
			}
		}
	case modeLock:
		if !hasGitDeps {
			expectedLock = nil
		}
	}

	// 6. Build deterministic LoadedWorkspace (Root first, then deps sorted by CanonicalName).
	depNames := make([]string, 0, len(r.nodesOrder)-1)
	for _, ns := range r.nodesOrder {
		if ns == rootPkg.CanonicalName {
			continue
		}
		depNames = append(depNames, ns)
	}
	slices.Sort(depNames)

	pkgs := make([]*LoadedPackage, 0, len(r.nodesOrder))
	pkgByNS := make(map[string]*LoadedPackage, len(r.nodesOrder))
	pkgs = append(pkgs, rootPkg)
	pkgByNS[rootPkg.CanonicalName] = rootPkg
	for _, ns := range depNames {
		p := r.nodesByNS[ns].pkg
		pkgs = append(pkgs, p)
		pkgByNS[ns] = p
	}

	// 7. Emit SHR-PKG-UNREFERENCED-NESTED warnings (P2) for root's unreferenced nested sheer.toml dirs.
	var diags []cst.Diagnostic
	for _, nestedRel := range rootPkg.Raw.UnreferencedNested {
		if !r.isNestedDirReferenced(nestedRel, rootPathBase) {
			diags = append(diags, cst.Diagnostic{
				Code:     CodePkgUnreferencedNested,
				Severity: cst.SeverityWarning,
				File:     nestedRel + "/sheer.toml",
				Span: cst.Span{
					Start: cst.Pos{Line: 1, Column: 1},
					End:   cst.Pos{Line: 1, Column: 1},
				},
				Message: fmt.Sprintf("nested package directory %q contains sheer.toml and .sheer files but is not referenced by any path dependency", nestedRel),
			})
		}
	}
	cst.SortDiagnostics(diags)

	ws := &LoadedWorkspace{
		RootDir:     rootDirDisplay,
		Root:        rootPkg,
		Packages:    pkgs,
		PackageByNS: pkgByNS,
		LockFile:    expectedLock,
		Diagnostics: diags,
	}
	if r.gitRefSrc != nil {
		ws.GitRef = r.gitRefSrc.gitRef
		ws.GitCommitOID = r.gitRefSrc.commitOID
	}
	return ws, nil
}

func (r *resolver) lockFileDisplayPath() string {
	if r.gitRefSrc != nil {
		if r.gitRefSrc.pkgPrefix == "" {
			return "sheer.lock"
		}
		return r.gitRefSrc.pkgPrefix + "/sheer.lock"
	}
	return filepath.Join(r.localRootDir, "sheer.lock")
}

func (r *resolver) loadExistingLock() error {
	if r.gitRefSrc != nil {
		lockTreePath := "sheer.lock"
		if r.gitRefSrc.pkgPrefix != "" {
			lockTreePath = r.gitRefSrc.pkgPrefix + "/sheer.lock"
		}
		data, found, err := ReadGitOptionalFileFromEntries(
			r.ctx, r.gitRefSrc.repoDir, r.gitRefSrc.entries, lockTreePath, r.gitRefSrc.hooksDir,
		)
		if err != nil {
			return err
		}
		if !found {
			return nil
		}
		lf, err := ParseLockFileBytes(lockTreePath, data)
		if err != nil {
			return err
		}
		r.existingLock = lf
		r.indexExistingLock()
		return nil
	}

	lockPath := filepath.Join(r.localRootDir, "sheer.lock")
	linfo, err := os.Lstat(lockPath)
	if err != nil {
		if os.IsNotExist(err) {
			return nil
		}
		return WrapError(CodeManifestSyntax, lockPath, "failed to stat sheer.lock", err)
	}
	if linfo.Mode()&os.ModeSymlink != 0 {
		return NewError(CodePkgUnsafeFile, lockPath, "sheer.lock must not be a symlink")
	}
	if !linfo.Mode().IsRegular() {
		return NewError(CodePkgUnsafeFile, lockPath, "sheer.lock must be a regular file")
	}
	data, err := os.ReadFile(lockPath)
	if err != nil {
		return WrapError(CodeManifestSyntax, lockPath, "failed to read sheer.lock", err)
	}
	lf, err := ParseLockFileBytes(lockPath, data)
	if err != nil {
		return err
	}
	r.existingLock = lf
	r.indexExistingLock()
	return nil
}

func (r *resolver) indexExistingLock() {
	r.lockByName = make(map[string]LockedPackage, len(r.existingLock.Packages))
	for _, lp := range r.existingLock.Packages {
		r.lockByName[lp.Name] = lp
	}
}

func (r *resolver) validateOverrideSpec(ov sir.OverrideSpec, manifestPath string) error {
	switch ov.Source {
	case "path":
		if err := ValidateRelativePath(ov.Path); err != nil {
			return NewErrorAt(ErrorCode(err), manifestPath, ov.Line, err.Error())
		}
	case "git":
		_, scheme, _, err := ValidateGitURL(ov.Git)
		if err != nil {
			return NewErrorAt(CodePkgURL, manifestPath, ov.Line, err.Error())
		}
		if err := CheckURLScope(scheme, !r.asDependency, ov.Git, manifestPath); err != nil {
			return NewErrorAt(CodePkgURL, manifestPath, ov.Line, err.Error())
		}
		if ov.Tag != "" {
			if err := ValidateGitTag(ov.Tag); err != nil {
				return NewErrorAt(CodePkgURL, manifestPath, ov.Line, err.Error())
			}
		} else if err := ValidateGitRev(ov.Rev); err != nil {
			return NewErrorAt(CodeManifestDep, manifestPath, ov.Line, err.Error())
		}
		if ov.Subdir != "" {
			if err := ValidateSubdir(ov.Subdir); err != nil {
				return NewErrorAt(CodeManifestDep, manifestPath, ov.Line, err.Error())
			}
		}
	default:
		return NewErrorAt(CodeManifestDep, manifestPath, ov.Line, fmt.Sprintf("unsupported override source %q", ov.Source))
	}
	return nil
}

type edgeResolution struct {
	expectedNS   string
	sourceKind   PackageSourceKind
	allowFile    bool
	identity     pkgIdentity
	requestedRef string
	via          *viaEdge
	// Additional fields used when loading a new node:
	pathBase string // abs dir (local) or repo subdir (git-ref)
	pathRel  string
	gitURL   string
	gitRev   string
	gitSubdir string
	gitTag   string // non-empty when edge used a tag (needed for --locked re-verification)
}

func (r *resolver) visitNode(parent *resolvedNode) error {
	parentNS := parent.pkg.CanonicalName
	r.visitState[parentNS] = 1
	r.visitStack = append(r.visitStack, parentNS)

	manifestPath := parent.pkg.Manifest.Path

	for _, dep := range parent.pkg.Manifest.Deps {
		// Enforce no self-alias in every package.
		if dep.Alias == parentNS {
			return NewErrorAt(CodePkgNamespace, manifestPath, dep.Line,
				fmt.Sprintf("dependency alias %q cannot match package's own canonical namespace %q", dep.Alias, parentNS))
		}

		expectedNS := dep.ExpectedCanonicalName()
		if expectedNS == parentNS {
			return NewErrorAt(CodePkgCycle, manifestPath, dep.Line,
				fmt.Sprintf("package %q cannot depend on itself", parentNS))
		}

		edge, err := r.resolveEdge(parent, dep, expectedNS)
		if err != nil {
			return err
		}

		// Always record the parent -> alias mapping.
		parent.pkg.DepTargets[dep.Alias] = expectedNS
		if edge.sourceKind == SourceGit || edge.sourceKind == SourceGitSubdir {
			parent.gitDepNames = append(parent.gitDepNames, expectedNS)
		}

		// If expectedNS already exists in the graph, verify identity coherence & check cycles.
		if existing, exists := r.nodesByNS[expectedNS]; exists {
			if !identitiesEqual(existing.identity, edge.identity) {
				return NewErrorAt(CodePkgConflict, manifestPath, dep.Line,
					fmt.Sprintf("package %q resolved to conflicting sources (%s vs %s); use root `[overrides.%s]` to unify",
						expectedNS, describeIdentity(existing.identity), describeIdentity(edge.identity), expectedNS))
			}
			if edge.requestedRef != "" {
				existing.requestedRefs = append(existing.requestedRefs, edge.requestedRef)
			}
			if edge.via != nil {
				existing.viaEdges = append(existing.viaEdges, *edge.via)
			}
			// Under FetchWorkspace(Locked: true), verify every tag edge even on revisited nodes.
			if r.mode == modeFetch && r.lockedFlag && edge.gitTag != "" {
				if err := r.verifyLockedTagMatchesRev(edge.gitURL, edge.gitTag, edge.gitRev, edge.allowFile, manifestPath, dep.Line); err != nil {
					return err
				}
			}
			if r.visitState[expectedNS] == 1 {
				cycle := append(slices.Clone(r.visitStack), expectedNS)
				return NewErrorAt(CodePkgCycle, manifestPath, dep.Line,
					fmt.Sprintf("cyclic package dependency detected: %s", strings.Join(cycle, " -> ")))
			}
			continue
		}

		// Load new target package node.
		targetNode, err := r.loadNodeForEdge(edge, manifestPath, dep.Line)
		if err != nil {
			return err
		}

		// Verify target [package].name canonicalizes to expectedNS (SHR-PKG-IDENTITY).
		if targetNode.pkg.CanonicalName != expectedNS {
			return NewErrorAt(CodePkgIdentity, manifestPath, dep.Line,
				fmt.Sprintf("dependency %q expected package namespace %q, but target sheer.toml declares %q (%q)",
					dep.Alias, expectedNS, targetNode.pkg.CanonicalName, targetNode.pkg.PackageName))
		}

		// Reject [overrides] in any dependency package (root-only).
		if len(targetNode.pkg.Manifest.Overrides) > 0 {
			return NewErrorAt(CodeManifestDep, targetNode.pkg.Manifest.Path, targetNode.pkg.Manifest.Overrides[0].Line,
				fmt.Sprintf("`[overrides]` is only allowed in the root package manifest (found in dependency %q)", expectedNS))
		}

		if edge.requestedRef != "" {
			targetNode.requestedRefs = append(targetNode.requestedRefs, edge.requestedRef)
		}
		if edge.via != nil {
			targetNode.viaEdges = append(targetNode.viaEdges, *edge.via)
		}

		r.nodesOrder = append(r.nodesOrder, expectedNS)
		r.nodesByNS[expectedNS] = targetNode

		if err := r.visitNode(targetNode); err != nil {
			return err
		}
	}

	r.visitStack = r.visitStack[:len(r.visitStack)-1]
	r.visitState[parentNS] = 2
	return nil
}

func (r *resolver) resolveEdge(parent *resolvedNode, dep sir.DepSpec, expectedNS string) (edgeResolution, error) {
	manifestPath := parent.pkg.Manifest.Path

	// Check root [overrides] interception pre-fetch!
	if ov, overridden := r.rootManifest.OverrideByName[expectedNS]; overridden {
		r.usedOverrides[expectedNS] = true
		return r.resolveOverrideEdge(*ov, expectedNS)
	}

	switch dep.Source {
	case "path":
		if err := ValidateRelativePath(dep.Path); err != nil {
			return edgeResolution{}, NewErrorAt(ErrorCode(err), manifestPath, dep.Line, err.Error())
		}
		normRel := NormalizeRelativeSlashPath(dep.Path)

		// C5: path dependency inside a git (or git-path) package stays inside that git repo!
		if parent.pkg.Source == SourceGit || parent.pkg.Source == SourceGitSubdir {
			joinedSubdir, ok := JoinContainedSubdir(parent.pkg.GitSubdir, normRel)
			if !ok {
				return edgeResolution{}, NewErrorAt(CodePkgURL, manifestPath, dep.Line,
					fmt.Sprintf("path dependency %q inside git package %q escapes repository root", dep.Path, parent.pkg.CanonicalName))
			}
			if joinedSubdir != "" {
				if err := ValidateSubdir(joinedSubdir); err != nil {
					return edgeResolution{}, NewErrorAt(CodePkgURL, manifestPath, dep.Line, err.Error())
				}
			}
			if r.mode == modeOffline || r.mode == modeFetch {
				if r.existingLock == nil {
					return edgeResolution{}, NewError(CodePkgLockMissing, r.lockFileDisplayPath(),
						"sheer.lock is required when workspace has git dependencies (run `sheer lock`)")
				}
				lp, found := r.lockByName[expectedNS]
				if !found {
					return edgeResolution{}, NewErrorAt(CodePkgLockOutdated, r.lockFileDisplayPath(), 1,
						fmt.Sprintf("package %q (path %q inside git package %q) is missing from sheer.lock (run `sheer lock`)",
							expectedNS, dep.Path, parent.pkg.CanonicalName))
				}
				if lp.URL != parent.pkg.GitURL || lp.Rev != parent.pkg.GitRev || lp.Subdir != joinedSubdir {
					return edgeResolution{}, NewErrorAt(CodePkgLockOutdated, r.lockFileDisplayPath(), 1,
						fmt.Sprintf("sheer.lock entry for %q does not match path-in-git source (%s @ %s subdir %q)",
							expectedNS, parent.pkg.GitURL, parent.pkg.GitRev, joinedSubdir))
				}
			}
			return edgeResolution{
				expectedNS: expectedNS,
				sourceKind: SourceGitSubdir,
				allowFile:  false,
				identity: pkgIdentity{
					kind:      SourceGit,
					gitURL:    parent.pkg.GitURL,
					gitRev:    parent.pkg.GitRev,
					gitSubdir: joinedSubdir,
				},
				via: &viaEdge{
					parentNS: parent.pkg.CanonicalName,
					relPath:  normRel,
				},
				pathRel:   normRel,
				gitURL:    parent.pkg.GitURL,
				gitRev:    parent.pkg.GitRev,
				gitSubdir: joinedSubdir,
			}, nil
		}

		// C2: path dependency inside a historical Git commit (--git-base).
		if r.gitRefSrc != nil {
			joinedSubdir, ok := JoinContainedSubdir(parent.pathBase, normRel)
			if !ok {
				return edgeResolution{}, NewErrorAt(CodeDiffGitBaseOutsideRepo, manifestPath, dep.Line,
					fmt.Sprintf("path dependency %q from %q escapes git repository root under --git-base %s",
						dep.Path, parent.pkg.CanonicalName, r.gitRefSrc.gitRef))
			}
			if joinedSubdir != "" {
				if err := ValidateSubdir(joinedSubdir); err != nil {
					return edgeResolution{}, NewErrorAt(CodePkgUnsafeFile, manifestPath, dep.Line, err.Error())
				}
			}
			return edgeResolution{
				expectedNS: expectedNS,
				sourceKind: SourcePath,
				allowFile:  parent.allowFile,
				identity: pkgIdentity{
					kind:         SourcePath,
					canonicalDir: joinedSubdir,
				},
				pathBase: joinedSubdir,
				pathRel:  normRel,
			}, nil
		}

		// Normal local filesystem relative path dependency.
		targetDir := canonicalFSPath(filepath.Join(parent.pathBase, filepath.FromSlash(normRel)))
		return edgeResolution{
			expectedNS: expectedNS,
			sourceKind: SourcePath,
			allowFile:  parent.allowFile,
			identity: pkgIdentity{
				kind:         SourcePath,
				canonicalDir: targetDir,
			},
			pathBase: targetDir,
			pathRel:  normRel,
		}, nil

	case "git":
		return r.resolveGitEdge(expectedNS, dep.Git, dep.Tag, dep.Rev, dep.Subdir, false, parent.allowFile, manifestPath, dep.Line)

	default:
		return edgeResolution{}, NewErrorAt(CodeManifestDep, manifestPath, dep.Line,
			fmt.Sprintf("unsupported dependency source %q for %q", dep.Source, dep.Alias))
	}
}

func (r *resolver) resolveOverrideEdge(ov sir.OverrideSpec, expectedNS string) (edgeResolution, error) {
	rootManifestPath := r.rootManifest.Path
	rootAllowFile := !r.asDependency

	switch ov.Source {
	case "path":
		normRel := NormalizeRelativeSlashPath(ov.Path)
		if r.gitRefSrc != nil {
			joinedSubdir, ok := JoinContainedSubdir(r.gitRefSrc.pkgPrefix, normRel)
			if !ok {
				return edgeResolution{}, NewErrorAt(CodeDiffGitBaseOutsideRepo, rootManifestPath, ov.Line,
					fmt.Sprintf("path override %q for %q escapes git repository root under --git-base %s",
						ov.Path, expectedNS, r.gitRefSrc.gitRef))
			}
			if joinedSubdir != "" {
				if err := ValidateSubdir(joinedSubdir); err != nil {
					return edgeResolution{}, NewErrorAt(CodePkgUnsafeFile, rootManifestPath, ov.Line, err.Error())
				}
			}
			return edgeResolution{
				expectedNS: expectedNS,
				sourceKind: SourcePath,
				allowFile:  rootAllowFile,
				identity: pkgIdentity{
					kind:         SourcePath,
					canonicalDir: joinedSubdir,
				},
				pathBase: joinedSubdir,
				pathRel:  normRel,
			}, nil
		}

		targetDir := canonicalFSPath(filepath.Join(canonicalFSPath(r.localRootDir), filepath.FromSlash(normRel)))
		return edgeResolution{
			expectedNS: expectedNS,
			sourceKind: SourcePath,
			allowFile:  rootAllowFile,
			identity: pkgIdentity{
				kind:         SourcePath,
				canonicalDir: targetDir,
			},
			pathBase: targetDir,
			pathRel:  normRel,
		}, nil

	case "git":
		return r.resolveGitEdge(expectedNS, ov.Git, ov.Tag, ov.Rev, ov.Subdir, true, rootAllowFile, rootManifestPath, ov.Line)

	default:
		return edgeResolution{}, NewErrorAt(CodeManifestDep, rootManifestPath, ov.Line,
			fmt.Sprintf("unsupported override source %q for %q", ov.Source, expectedNS))
	}
}

func (r *resolver) resolveGitEdge(
	expectedNS, rawURL, tag, rev, subdir string,
	isOverride bool,
	edgeAllowFile bool,
	manifestPath string,
	line int,
) (edgeResolution, error) {
	canonicalURL, scheme, _, err := ValidateGitURL(rawURL)
	if err != nil {
		return edgeResolution{}, NewErrorAt(CodePkgURL, manifestPath, line, err.Error())
	}
	if err := CheckURLScope(scheme, edgeAllowFile, rawURL, manifestPath); err != nil {
		return edgeResolution{}, NewErrorAt(CodePkgURL, manifestPath, line, err.Error())
	}
	if tag != "" {
		if err := ValidateGitTag(tag); err != nil {
			return edgeResolution{}, NewErrorAt(CodePkgURL, manifestPath, line, err.Error())
		}
	} else if err := ValidateGitRev(rev); err != nil {
		return edgeResolution{}, NewErrorAt(CodeManifestDep, manifestPath, line, err.Error())
	}
	if subdir != "" {
		if err := ValidateSubdir(subdir); err != nil {
			return edgeResolution{}, NewErrorAt(CodeManifestDep, manifestPath, line, err.Error())
		}
	}

	reqRef := ""
	if tag != "" {
		reqRef = "tag:" + tag
	} else {
		reqRef = "rev:" + rev
	}
	if isOverride {
		reqRef = "override:" + reqRef
	}

	var resolvedRev string
	switch r.mode {
	case modeOffline, modeFetch:
		if r.existingLock == nil {
			return edgeResolution{}, NewError(CodePkgLockMissing, r.lockFileDisplayPath(),
				"sheer.lock is required when workspace has git dependencies (run `sheer lock`)")
		}
		lp, found := r.lockByName[expectedNS]
		if !found {
			return edgeResolution{}, NewErrorAt(CodePkgLockOutdated, r.lockFileDisplayPath(), 1,
				fmt.Sprintf("git dependency %q is missing from sheer.lock (run `sheer lock`)", expectedNS))
		}
		// Detect explicit conflicts before lock mismatch if another node already pinned a different URL/subdir/rev.
		if existing, exists := r.nodesByNS[expectedNS]; exists {
			candidateRev := lp.Rev
			if rev != "" {
				candidateRev = rev
			}
			candID := pkgIdentity{kind: SourceGit, gitURL: canonicalURL, gitRev: candidateRev, gitSubdir: subdir}
			if !identitiesEqual(existing.identity, candID) {
				return edgeResolution{}, NewErrorAt(CodePkgConflict, manifestPath, line,
					fmt.Sprintf("package %q resolved to conflicting sources (%s vs %s); use root `[overrides.%s]` to unify",
						expectedNS, describeIdentity(existing.identity), describeIdentity(candID), expectedNS))
			}
		}
		if lp.URL != canonicalURL || lp.Subdir != subdir {
			return edgeResolution{}, NewErrorAt(CodePkgLockOutdated, r.lockFileDisplayPath(), 1,
				fmt.Sprintf("sheer.lock entry for %q does not match manifest url/subdir (%q, subdir %q)",
					expectedNS, canonicalURL, subdir))
		}
		if rev != "" && lp.Rev != rev {
			return edgeResolution{}, NewErrorAt(CodePkgLockOutdated, r.lockFileDisplayPath(), 1,
				fmt.Sprintf("sheer.lock rev %s for %q does not match manifest rev %s", lp.Rev, expectedNS, rev))
		}
		resolvedRev = lp.Rev

	case modeLock:
		if err := r.ensureCacheAndHooks(); err != nil {
			return edgeResolution{}, err
		}
		if tag != "" {
			sha, err := r.resolveRemoteTagCached(canonicalURL, tag, edgeAllowFile && scheme == "file")
			if err != nil {
				return edgeResolution{}, err
			}
			resolvedRev = sha
		} else {
			resolvedRev = rev
		}
	}

	return edgeResolution{
		expectedNS:   expectedNS,
		sourceKind:   SourceGit,
		allowFile:    edgeAllowFile && scheme == "file",
		requestedRef: reqRef,
		identity: pkgIdentity{
			kind:      SourceGit,
			gitURL:    canonicalURL,
			gitRev:    resolvedRev,
			gitSubdir: subdir,
		},
		gitURL:    canonicalURL,
		gitRev:    resolvedRev,
		gitSubdir: subdir,
		gitTag:    tag,
	}, nil
}

func (r *resolver) resolveRemoteTagCached(canonicalURL, tag string, allowFile bool) (string, error) {
	key := canonicalURL + "\x00" + tag
	if sha, ok := r.tagCache[key]; ok {
		return sha, nil
	}
	sha, err := ResolveRemoteTag(r.ctx, canonicalURL, tag, allowFile, r.hooksDir)
	if err != nil {
		return "", err
	}
	r.tagCache[key] = sha
	return sha, nil
}

func (r *resolver) verifyLockedTagMatchesRev(canonicalURL, tag, lockedRev string, allowFile bool, manifestPath string, line int) error {
	if err := r.ensureCacheAndHooks(); err != nil {
		return err
	}
	remoteSHA, err := r.resolveRemoteTagCached(canonicalURL, tag, allowFile)
	if err != nil {
		return err
	}
	if remoteSHA != lockedRev {
		return NewErrorAt(CodePkgLockOutdated, manifestPath, line,
			fmt.Sprintf("upstream tag %q on %q moved to %s (sheer.lock pins %s)", tag, canonicalURL, remoteSHA, lockedRev))
	}
	return nil
}

func (r *resolver) loadNodeForEdge(edge edgeResolution, manifestPath string, line int) (*resolvedNode, error) {
	switch edge.sourceKind {
	case SourcePath:
		var raw *RawPackageFiles
		var targetManifestPath string
		var displayDir string
		var err error

		if r.gitRefSrc != nil {
			raw, err = ReadGitPackageFilesFromEntries(
				r.ctx, r.gitRefSrc.repoDir, r.gitRefSrc.entries, edge.pathBase, true, r.gitRefSrc.hooksDir,
			)
			if err != nil {
				return nil, err
			}
			displayDir = edge.pathBase
			if edge.pathBase == "" {
				targetManifestPath = "sheer.toml"
			} else {
				targetManifestPath = edge.pathBase + "/sheer.toml"
			}
		} else {
			raw, err = ReadLocalPackageFiles(edge.pathBase, true)
			if err != nil {
				return nil, err
			}
			displayDir = edge.pathBase
			targetManifestPath = filepath.Join(edge.pathBase, "sheer.toml")
		}

		manifest, err := parseManifestStrict(targetManifestPath, raw.ManifestBytes)
		if err != nil {
			return nil, err
		}
		r.loadedPaths = append(r.loadedPaths, edge.pathBase)

		return &resolvedNode{
			pkg: &LoadedPackage{
				CanonicalName: manifest.CanonicalName,
				PackageName:   manifest.PackageName,
				Dir:           displayDir,
				IsRoot:        false,
				Source:        SourcePath,
				PathRel:       edge.pathRel,
				Manifest:      manifest,
				Raw:           raw,
				DepTargets:    make(map[string]string, len(manifest.Deps)),
			},
			identity:  edge.identity,
			allowFile: edge.allowFile,
			pathBase:  edge.pathBase,
		}, nil

	case SourceGit, SourceGitSubdir:
		if err := r.ensureCacheAndHooks(); err != nil {
			return nil, err
		}
		raw, checkoutDir, err := r.loadGitPackage(edge, manifestPath, line)
		if err != nil {
			return nil, err
		}
		targetManifestPath := filepath.Join(checkoutDir, "sheer.toml")
		manifest, err := parseManifestStrict(targetManifestPath, raw.ManifestBytes)
		if err != nil {
			return nil, err
		}
		return &resolvedNode{
			pkg: &LoadedPackage{
				CanonicalName: manifest.CanonicalName,
				PackageName:   manifest.PackageName,
				Dir:           checkoutDir,
				IsRoot:        false,
				Source:        edge.sourceKind,
				GitURL:        edge.gitURL,
				GitRev:        edge.gitRev,
				GitSubdir:     edge.gitSubdir,
				PathRel:       edge.pathRel,
				Manifest:      manifest,
				Raw:           raw,
				DepTargets:    make(map[string]string, len(manifest.Deps)),
			},
			identity:  edge.identity,
			allowFile: false, // git and path-in-git packages can NEVER declare file:/// deps
		}, nil

	default:
		return nil, NewErrorAt(CodePkgGit, manifestPath, line, fmt.Sprintf("unknown source kind %q", edge.sourceKind))
	}
}

func (r *resolver) loadGitPackage(edge edgeResolution, manifestPath string, line int) (*RawPackageFiles, string, error) {
	switch r.mode {
	case modeOffline:
		lp, found := r.lockByName[edge.expectedNS]
		if !found {
			return nil, "", NewError(CodePkgLockOutdated, r.lockFileDisplayPath(),
				fmt.Sprintf("git package %q is missing from sheer.lock", edge.expectedNS))
		}
		gitBaseHint := ""
		if r.gitRefSrc != nil {
			gitBaseHint = r.gitRefSrc.gitRef
		}
		raw, err := VerifyCachedCheckout(r.cacheRoot, edge.expectedNS, edge.gitRev, lp.ContentHash, gitBaseHint)
		if err != nil {
			return nil, "", err
		}
		return raw, CacheCheckoutDir(r.cacheRoot, edge.expectedNS, edge.gitRev, lp.ContentHash), nil

	case modeLock, modeFetch:
		// Under FetchWorkspace(Locked: true), re-verify upstream tag peel matches locked rev.
		if r.mode == modeFetch && r.lockedFlag && edge.gitTag != "" {
			if err := r.verifyLockedTagMatchesRev(edge.gitURL, edge.gitTag, edge.gitRev, edge.allowFile, manifestPath, line); err != nil {
				return nil, "", err
			}
		}

		lockPath := CacheLockPath(r.cacheRoot, edge.gitURL)
		unlock, err := AcquireFileLock(r.ctx, lockPath)
		if err != nil {
			return nil, "", err
		}
		defer unlock()

		mirrorDir := CacheMirrorDir(r.cacheRoot, edge.gitURL)
		fetchKey := edge.gitURL + "\x00" + edge.gitRev
		if !r.fetchedCache[fetchKey] {
			if err := FetchMirrorAndVerifyRev(r.ctx, mirrorDir, edge.gitURL, edge.gitRev, edge.allowFile, r.hooksDir); err != nil {
				return nil, "", err
			}
			r.fetchedCache[fetchKey] = true
		}

		raw, err := ReadGitPackageFiles(r.ctx, mirrorDir, edge.gitRev, edge.gitSubdir, true, r.hooksDir)
		if err != nil {
			return nil, "", err
		}

		// In modeFetch, verify ContentHash matches sheer.lock before materializing!
		if r.mode == modeFetch {
			lp, found := r.lockByName[edge.expectedNS]
			if !found {
				return nil, "", NewError(CodePkgLockOutdated, r.lockFileDisplayPath(),
					fmt.Sprintf("git package %q is missing from sheer.lock", edge.expectedNS))
			}
			if raw.ContentHash != lp.ContentHash {
				return nil, "", NewError(CodePkgHashMismatch, r.lockFileDisplayPath(),
					fmt.Sprintf("content hash mismatch for %q: sheer.lock expects %s, fetched %s",
						edge.expectedNS, lp.ContentHash, raw.ContentHash))
			}
		}

		checkoutDir, err := MaterializeCheckout(r.cacheRoot, edge.expectedNS, edge.gitRev, raw)
		if err != nil {
			return nil, "", err
		}
		raw.Dir = checkoutDir
		return raw, checkoutDir, nil

	default:
		return nil, "", NewError(CodePkgGit, "", "invalid resolver mode")
	}
}

func (r *resolver) buildExpectedLockFile() *LockFile {
	var locked []LockedPackage
	for _, ns := range r.nodesOrder {
		node := r.nodesByNS[ns]
		if node.pkg.Source != SourceGit && node.pkg.Source != SourceGitSubdir {
			continue
		}
		var viaParent, viaPath string
		if len(node.viaEdges) > 0 {
			sortedVia := slices.Clone(node.viaEdges)
			slices.SortFunc(sortedVia, func(a, b viaEdge) int {
				if c := cmp.Compare(a.parentNS, b.parentNS); c != 0 {
					return c
				}
				return cmp.Compare(a.relPath, b.relPath)
			})
			viaParent = sortedVia[0].parentNS
			viaPath = sortedVia[0].relPath
		}
		locked = append(locked, LockedPackage{
			Name:          node.pkg.CanonicalName,
			Source:        "git",
			URL:           node.pkg.GitURL,
			Subdir:        node.pkg.GitSubdir,
			RequestedRefs: dedupSortedStrings(node.requestedRefs),
			ViaParent:     viaParent,
			ViaPath:       viaPath,
			Rev:           node.pkg.GitRev,
			ContentHash:   node.pkg.Raw.ContentHash,
			Dependencies:  dedupSortedStrings(node.gitDepNames),
		})
	}
	slices.SortFunc(locked, func(a, b LockedPackage) int {
		return cmp.Compare(a.Name, b.Name)
	})
	return &LockFile{
		Version:  LockFileVersion,
		Packages: locked,
	}
}

func (r *resolver) isNestedDirReferenced(nestedRel, rootPathBase string) bool {
	if r.gitRefSrc != nil {
		nestedRepoPath := nestedRel
		if rootPathBase != "" {
			nestedRepoPath = rootPathBase + "/" + nestedRel
		}
		for _, loaded := range r.loadedPaths {
			if loaded == nestedRepoPath || strings.HasPrefix(loaded, nestedRepoPath+"/") {
				return true
			}
		}
		return false
	}

	nestedAbs := canonicalFSPath(filepath.Join(rootPathBase, filepath.FromSlash(nestedRel)))
	nestedPrefix := nestedAbs + string(filepath.Separator)
	for _, loaded := range r.loadedPaths {
		if samePathKey(loaded, nestedAbs) {
			return true
		}
		if runtime.GOOS == "windows" {
			if strings.HasPrefix(strings.ToLower(loaded), strings.ToLower(nestedPrefix)) {
				return true
			}
		} else if strings.HasPrefix(loaded, nestedPrefix) {
			return true
		}
	}
	return false
}

func describeIdentity(id pkgIdentity) string {
	switch id.kind {
	case SourceRoot, SourcePath:
		return fmt.Sprintf("path:%s", id.canonicalDir)
	default:
		if id.gitSubdir != "" {
			return fmt.Sprintf("git:%s@%s#%s", id.gitURL, id.gitRev, id.gitSubdir)
		}
		return fmt.Sprintf("git:%s@%s", id.gitURL, id.gitRev)
	}
}
