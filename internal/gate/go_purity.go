package gate

import (
	"fmt"
	"go/ast"
	"go/build"
	"go/importer"
	"go/parser"
	"go/token"
	"go/types"
	"io/fs"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"sync"

	"github.com/sheerlang/sheer/internal/codegen"
)

var deterministicCorePrefixes = []string{
	"internal/cst/",
	"internal/sir/",
	"internal/interp/",
	"internal/vir/",
	"internal/codegen/",
	"internal/spec/",
	"internal/stdembed/",
	"internal/verify/",
	"internal/pkg/",
}

type pkgImportInfo struct {
	aliases     map[string]bool
	dotImported bool
}

type parsedGoFile struct {
	relPath       string
	fset          *token.FileSet
	file          *ast.File
	mapsImports   pkgImportInfo
	slicesImports pkgImportInfo
}

type pkgGroupKey struct {
	dir     string
	pkgName string
}

type stdlibImporter struct {
	mu       sync.Mutex
	primary  types.Importer
	fallback types.Importer
	cache    map[string]*types.Package
	errCache map[string]error
}

var (
	globalStdlibOnce sync.Once
	globalStdlibImp  *stdlibImporter
)

func sharedStdlibImporter() types.Importer {
	globalStdlibOnce.Do(func() {
		fset := token.NewFileSet()
		globalStdlibImp = &stdlibImporter{
			primary:  importer.Default(),
			fallback: importer.ForCompiler(fset, "source", nil),
			cache:    make(map[string]*types.Package),
			errCache: make(map[string]error),
		}
	})
	return globalStdlibImp
}

func isStdlibImportPath(importPath string) bool {
	if importPath == "" {
		return false
	}
	first := importPath
	if idx := strings.IndexByte(importPath, '/'); idx >= 0 {
		first = importPath[:idx]
	}
	return !strings.ContainsRune(first, '.')
}

func (s *stdlibImporter) Import(path string) (*types.Package, error) {
	if !isStdlibImportPath(path) {
		return nil, fmt.Errorf("non-stdlib import %q cannot be resolved by stdlib importer", path)
	}
	s.mu.Lock()
	defer s.mu.Unlock()

	if pkg, ok := s.cache[path]; ok {
		return pkg, nil
	}
	if err, ok := s.errCache[path]; ok {
		return nil, err
	}
	if s.primary != nil {
		if pkg, err := s.primary.Import(path); err == nil && pkg != nil {
			s.cache[path] = pkg
			return pkg, nil
		}
	}
	if s.fallback != nil {
		pkg, err := s.fallback.Import(path)
		if err == nil && pkg != nil {
			s.cache[path] = pkg
			return pkg, nil
		}
		s.errCache[path] = err
		return nil, err
	}
	err := fmt.Errorf("unable to import stdlib package %q", path)
	s.errCache[path] = err
	return nil, err
}

type repoImporter struct {
	root       string
	modulePath string
	fset       *token.FileSet
	stdlib     types.Importer
	cache      map[string]*types.Package
	errCache   map[string]error
	inProgress map[string]bool
}

func newRepoImporter(root string) *repoImporter {
	return &repoImporter{
		root:       root,
		modulePath: readModulePath(root),
		fset:       token.NewFileSet(),
		stdlib:     sharedStdlibImporter(),
		cache:      make(map[string]*types.Package),
		errCache:   make(map[string]error),
		inProgress: make(map[string]bool),
	}
}

func readModulePath(root string) string {
	data, err := os.ReadFile(filepath.Join(root, "go.mod"))
	if err != nil {
		return ""
	}
	for _, line := range strings.Split(string(data), "\n") {
		if idx := strings.Index(line, "//"); idx >= 0 {
			line = line[:idx]
		}
		line = strings.TrimSpace(line)
		if !strings.HasPrefix(line, "module") {
			continue
		}
		rest := strings.TrimPrefix(line, "module")
		if len(rest) == 0 || (rest[0] != ' ' && rest[0] != '\t') {
			continue
		}
		mod := strings.TrimSpace(rest)
		if len(mod) >= 2 && ((mod[0] == '"' && mod[len(mod)-1] == '"') || (mod[0] == '`' && mod[len(mod)-1] == '`')) {
			if unq, err := strconv.Unquote(mod); err == nil {
				return unq
			}
		}
		return mod
	}
	return ""
}

func (r *repoImporter) isLocalImport(importPath string) bool {
	if r.modulePath == "" {
		return false
	}
	return importPath == r.modulePath || strings.HasPrefix(importPath, r.modulePath+"/")
}

func (r *repoImporter) Import(importPath string) (*types.Package, error) {
	if pkg, ok := r.cache[importPath]; ok {
		return pkg, nil
	}
	if err, ok := r.errCache[importPath]; ok {
		return nil, err
	}
	if r.isLocalImport(importPath) {
		if r.inProgress[importPath] {
			return nil, fmt.Errorf("import cycle involving %q", importPath)
		}
		r.inProgress[importPath] = true
		defer delete(r.inProgress, importPath)

		sub := strings.TrimPrefix(importPath, r.modulePath)
		sub = strings.TrimPrefix(sub, "/")
		dir := r.root
		if sub != "" {
			dir = filepath.Join(r.root, filepath.FromSlash(sub))
		}
		pkg, err := r.loadLocalPackage(importPath, dir)
		if err != nil {
			r.errCache[importPath] = err
			return nil, err
		}
		r.cache[importPath] = pkg
		return pkg, nil
	}
	pkg, err := r.stdlib.Import(importPath)
	if err != nil {
		r.errCache[importPath] = err
		return nil, err
	}
	r.cache[importPath] = pkg
	return pkg, nil
}

func (r *repoImporter) loadLocalPackage(importPath, dir string) (*types.Package, error) {
	entries, err := os.ReadDir(dir)
	if err != nil {
		return nil, err
	}

	buildCtx := build.Default
	buildCtx.CgoEnabled = false

	var astFiles []*ast.File
	for _, entry := range entries {
		if entry.IsDir() {
			continue
		}
		name := entry.Name()
		if !strings.HasSuffix(name, ".go") || strings.HasSuffix(name, "_test.go") {
			continue
		}
		match, matchErr := buildCtx.MatchFile(dir, name)
		if matchErr == nil && !match {
			continue
		}
		fullPath := filepath.Join(dir, name)
		src, readErr := os.ReadFile(fullPath)
		if readErr != nil {
			return nil, readErr
		}
		f, parseErr := parser.ParseFile(r.fset, fullPath, src, parser.SkipObjectResolution)
		if parseErr != nil {
			return nil, parseErr
		}
		astFiles = append(astFiles, f)
	}
	if len(astFiles) == 0 {
		return nil, fmt.Errorf("no non-test Go files in %s", dir)
	}

	var firstErr error
	cfg := types.Config{
		GoVersion: "go1.24",
		Importer:  r,
		Error: func(err error) {
			if firstErr == nil {
				firstErr = err
			}
		},
		DisableUnusedImportCheck: true,
	}
	pkg, checkErr := cfg.Check(importPath, r.fset, astFiles, nil)
	if checkErr != nil {
		return nil, checkErr
	}
	if firstErr != nil {
		return nil, firstErr
	}
	return pkg, nil
}

// CheckGoPurity walks all .go files under root and enforces Go purity rules.
func CheckGoPurity(root string) []Violation {
	var vs []Violation
	var groupOrder []pkgGroupKey
	coreByGroup := make(map[pkgGroupKey][]parsedGoFile)
	dirFsets := make(map[string]*token.FileSet)

	err := filepath.WalkDir(root, func(path string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if d.IsDir() {
			name := d.Name()
			if name == ".git" || name == "vendor" || name == "testdata" {
				return filepath.SkipDir
			}
			return nil
		}
		if !strings.HasSuffix(d.Name(), ".go") {
			return nil
		}
		rel, err := filepath.Rel(root, path)
		if err != nil {
			rel = path
		}
		rel = filepath.ToSlash(rel)
		src, err := os.ReadFile(path)
		if err != nil {
			vs = append(vs, Violation{
				Code:    "SHR-GATE-GO-000",
				Check:   "go-purity",
				File:    rel,
				Message: fmt.Sprintf("failed to read file: %v", err),
			})
			return nil
		}

		isCore := isDeterministicCoreFile(rel)
		var fset *token.FileSet
		var dir string
		if isCore {
			dir = filepath.ToSlash(filepath.Dir(rel))
			fset = dirFsets[dir]
			if fset == nil {
				fset = token.NewFileSet()
				dirFsets[dir] = fset
			}
		} else {
			fset = token.NewFileSet()
		}

		file, parseErr := parser.ParseFile(fset, rel, src, parser.SkipObjectResolution)
		if parseErr != nil {
			vs = append(vs, Violation{
				Code:    "SHR-GATE-GO-000",
				Check:   "go-purity",
				File:    rel,
				Message: fmt.Sprintf("go/parser error: %v", parseErr),
			})
			return nil
		}

		vs = append(vs, checkForbiddenImports(fset, rel, file)...)

		if isCore {
			key := pkgGroupKey{dir: dir, pkgName: file.Name.Name}
			if _, exists := coreByGroup[key]; !exists {
				groupOrder = append(groupOrder, key)
			}
			coreByGroup[key] = append(coreByGroup[key], parsedGoFile{
				relPath:       rel,
				fset:          fset,
				file:          file,
				mapsImports:   collectPkgImports(file, "maps"),
				slicesImports: collectPkgImports(file, "slices"),
			})
		}
		return nil
	})
	if err != nil {
		vs = append(vs, Violation{
			Code:    "SHR-GATE-GO-000",
			Check:   "go-purity",
			File:    ".",
			Message: fmt.Sprintf("walk failed: %v", err),
		})
	}

	repoImp := newRepoImporter(root)
	for _, key := range groupOrder {
		pkgPath := key.dir
		if repoImp.modulePath != "" {
			if key.dir == "." || key.dir == "" {
				pkgPath = repoImp.modulePath
			} else {
				pkgPath = repoImp.modulePath + "/" + key.dir
			}
		}
		vs = append(vs, checkPackageNoRawMapRange(pkgPath, coreByGroup[key], repoImp, true)...)
	}

	return vs
}

func isDeterministicCoreFile(relPath string) bool {
	if strings.HasSuffix(relPath, "_test.go") {
		return false
	}
	for _, prefix := range deterministicCorePrefixes {
		if strings.HasPrefix(relPath, prefix) {
			return true
		}
	}
	return false
}

// CheckGoFile checks a single Go source file against purity and determinism rules.
func CheckGoFile(relPath string, src []byte) []Violation {
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, relPath, src, parser.SkipObjectResolution)
	if err != nil {
		return []Violation{{
			Code:    "SHR-GATE-GO-000",
			Check:   "go-purity",
			File:    relPath,
			Message: fmt.Sprintf("go/parser error: %v", err),
		}}
	}

	vs := checkForbiddenImports(fset, relPath, file)

	if isDeterministicCoreFile(relPath) {
		dir := filepath.ToSlash(filepath.Dir(relPath))
		vs = append(vs, checkPackageNoRawMapRange(dir, []parsedGoFile{{
			relPath:       relPath,
			fset:          fset,
			file:          file,
			mapsImports:   collectPkgImports(file, "maps"),
			slicesImports: collectPkgImports(file, "slices"),
		}}, sharedStdlibImporter(), false)...)
	}

	return vs
}

func checkForbiddenImports(fset *token.FileSet, relPath string, file *ast.File) []Violation {
	return checkForbiddenImportsWithCode(fset, relPath, file, "SHR-GATE-GO-001", "go-purity")
}

func checkForbiddenImportsWithCode(fset *token.FileSet, relPath string, file *ast.File, code, check string) []Violation {
	var vs []Violation
	for _, imp := range file.Imports {
		importPath, err := strconv.Unquote(imp.Path.Value)
		if err != nil {
			continue
		}
		if importPath == "C" || importPath == "unsafe" {
			pos := fset.Position(imp.Pos())
			vs = append(vs, Violation{
				Code:    code,
				Check:   check,
				File:    relPath,
				Line:    pos.Line,
				Message: fmt.Sprintf("forbidden import %q (Sheer is pure Go with CGO_ENABLED=0 and zero unsafe)", importPath),
			})
		}
	}
	return vs
}

// CheckGeneratedGoFiles verifies a set of emitted standalone Go 1.24+ source
// files against Go purity rules (no `import "C"` or `import "unsafe"`, no raw
// map `for ... range`, no unsorted `maps.Keys`/`Values`/`All`) and runs
// in-memory `go/types` checking with GoVersion "go1.24" and unused-import
// checking enabled.
func CheckGeneratedGoFiles(files []codegen.GeneratedFile) []Violation {
	var vs []Violation
	fset := token.NewFileSet()
	var astFiles []*ast.File
	var parsed []parsedGoFile

	for _, f := range files {
		if !strings.HasSuffix(f.Name, ".go") {
			continue
		}
		file, parseErr := parser.ParseFile(fset, f.Name, f.Content, parser.SkipObjectResolution)
		if parseErr != nil {
			vs = append(vs, Violation{
				Code:    "SHR-GATE-CG-003",
				Check:   "codegen",
				File:    f.Name,
				Message: fmt.Sprintf("go/parser error: %v", parseErr),
			})
			continue
		}
		vs = append(vs, checkForbiddenImportsWithCode(fset, f.Name, file, "SHR-GATE-CG-003", "codegen")...)
		astFiles = append(astFiles, file)
		parsed = append(parsed, parsedGoFile{
			relPath:       f.Name,
			fset:          fset,
			file:          file,
			mapsImports:   collectPkgImports(file, "maps"),
			slicesImports: collectPkgImports(file, "slices"),
		})
	}

	if len(astFiles) == 0 {
		if len(vs) == 0 {
			vs = append(vs, Violation{
				Code:    "SHR-GATE-CG-003",
				Check:   "codegen",
				File:    "main",
				Message: "no generated .go files found",
			})
		}
		return vs
	}

	info := &types.Info{
		Types: make(map[ast.Expr]types.TypeAndValue),
		Defs:  make(map[*ast.Ident]types.Object),
		Uses:  make(map[*ast.Ident]types.Object),
	}
	var typeErrs []error
	cfg := types.Config{
		GoVersion: "go1.24",
		Importer:  sharedStdlibImporter(),
		Error: func(err error) {
			typeErrs = append(typeErrs, err)
		},
		DisableUnusedImportCheck: false,
	}
	_, checkErr := cfg.Check("main", fset, astFiles, info)
	if len(typeErrs) == 0 && checkErr != nil {
		typeErrs = append(typeErrs, checkErr)
	}
	for _, err := range typeErrs {
		fileName := "main"
		line := 0
		msg := err.Error()
		if te, ok := err.(types.Error); ok {
			pos := fset.Position(te.Pos)
			if pos.Filename != "" {
				fileName = pos.Filename
			}
			line = pos.Line
			msg = te.Msg
		}
		vs = append(vs, Violation{
			Code:    "SHR-GATE-CG-003",
			Check:   "codegen",
			File:    fileName,
			Line:    line,
			Message: fmt.Sprintf("go/types (go1.24) error: %s", msg),
		})
	}

	vs = append(vs, inspectNoRawMapRange(parsed, info, true, "SHR-GATE-CG-003", "codegen")...)
	return vs
}

func collectPkgImports(file *ast.File, targetPkg string) pkgImportInfo {
	info := pkgImportInfo{
		aliases: make(map[string]bool),
	}
	for _, imp := range file.Imports {
		importPath, err := strconv.Unquote(imp.Path.Value)
		if err != nil || importPath != targetPkg {
			continue
		}
		if imp.Name == nil {
			info.aliases[targetPkg] = true
		} else if imp.Name.Name == "." {
			info.dotImported = true
		} else if imp.Name.Name != "_" {
			info.aliases[imp.Name.Name] = true
		}
	}
	return info
}

func checkPackageNoRawMapRange(pkgPath string, files []parsedGoFile, imp types.Importer, failClosedOnUnresolved bool) []Violation {
	if len(files) == 0 {
		return nil
	}

	fset := files[0].fset
	astFiles := make([]*ast.File, len(files))
	for i, pf := range files {
		astFiles[i] = pf.file
	}

	info := &types.Info{
		Types: make(map[ast.Expr]types.TypeAndValue),
		Defs:  make(map[*ast.Ident]types.Object),
		Uses:  make(map[*ast.Ident]types.Object),
	}
	var firstErr error
	var versionErrs []types.Error
	cfg := types.Config{
		GoVersion: "go1.24",
		Error: func(err error) {
			if firstErr == nil {
				firstErr = err
			}
			if te, ok := err.(types.Error); ok && strings.Contains(te.Msg, "requires go") {
				versionErrs = append(versionErrs, te)
			}
		},
		Importer:                 imp,
		DisableUnusedImportCheck: true,
	}

	var repoImp *repoImporter
	if ri, ok := imp.(*repoImporter); ok {
		repoImp = ri
		repoImp.inProgress[pkgPath] = true
		defer delete(repoImp.inProgress, pkgPath)
	}

	pkg, checkErr := cfg.Check(pkgPath, fset, astFiles, info)
	if repoImp != nil && checkErr == nil && firstErr == nil && pkg != nil {
		if _, exists := repoImp.cache[pkgPath]; !exists {
			repoImp.cache[pkgPath] = pkg
		}
	}

	var vs []Violation
	for _, te := range versionErrs {
		pos := fset.Position(te.Pos)
		fileName := pos.Filename
		if fileName == "" {
			fileName = files[0].relPath
		}
		vs = append(vs, Violation{
			Code:    "SHR-GATE-GO-000",
			Check:   "go-purity",
			File:    fileName,
			Line:    pos.Line,
			Message: fmt.Sprintf("Go 1.24 compatibility error: %s", te.Msg),
		})
	}
	vs = append(vs, inspectNoRawMapRange(files, info, failClosedOnUnresolved, "SHR-GATE-GO-002", "go-purity")...)
	return vs
}

func inspectNoRawMapRange(files []parsedGoFile, info *types.Info, failClosedOnUnresolved bool, code, check string) []Violation {
	var vs []Violation
	for _, pf := range files {
		var stack []ast.Node
		ast.Inspect(pf.file, func(n ast.Node) bool {
			if n == nil {
				stack = stack[:len(stack)-1]
				return false
			}

			switch node := n.(type) {
			case *ast.RangeStmt:
				typ := info.TypeOf(node.X)
				if isMapType(typ) {
					pos := pf.fset.Position(node.Pos())
					vs = append(vs, Violation{
						Code:    code,
						Check:   check,
						File:    pf.relPath,
						Line:    pos.Line,
						Message: "raw `for ... range` over a map is forbidden in deterministic core packages; sort keys first (e.g., slices.Sorted(maps.Keys(m)))",
					})
				} else if failClosedOnUnresolved && isUnresolvedType(typ) && !isIntLiteral(node.X) {
					pos := pf.fset.Position(node.Pos())
					vs = append(vs, Violation{
						Code:    code,
						Check:   check,
						File:    pf.relPath,
						Line:    pos.Line,
						Message: "unable to resolve range operand type; determinism gate fails closed",
					})
				}
			case *ast.CallExpr:
				if fn, ok := matchStdlibPkgCall(node.Fun, "maps", pf.mapsImports, info); ok {
					switch fn {
					case "Keys", "Values", "All":
						if !isDirectArgOfSlicesSorted(node, stack, pf.slicesImports, info) {
							pos := pf.fset.Position(node.Pos())
							vs = append(vs, Violation{
								Code:    code,
								Check:   check,
								File:    pf.relPath,
								Line:    pos.Line,
								Message: "unsorted map iterator `maps.Keys`/`maps.Values`/`maps.All` must be passed directly to `slices.Sorted` / `slices.SortedFunc`",
							})
						}
					}
				}
			case *ast.SelectorExpr:
				if !isCallFunExpr(node, stack) {
					if fn, ok := matchStdlibPkgCall(node, "maps", pf.mapsImports, info); ok {
						switch fn {
						case "Keys", "Values", "All":
							pos := pf.fset.Position(node.Pos())
							vs = append(vs, Violation{
								Code:    code,
								Check:   check,
								File:    pf.relPath,
								Line:    pos.Line,
								Message: "unsorted map iterator `maps.Keys`/`maps.Values`/`maps.All` must be passed directly to `slices.Sorted` / `slices.SortedFunc`",
							})
						}
					}
				}
			case *ast.Ident:
				if !isSelectorSel(node, stack) && !isCallFunExpr(node, stack) {
					if fn, ok := matchStdlibPkgCall(node, "maps", pf.mapsImports, info); ok {
						switch fn {
						case "Keys", "Values", "All":
							pos := pf.fset.Position(node.Pos())
							vs = append(vs, Violation{
								Code:    code,
								Check:   check,
								File:    pf.relPath,
								Line:    pos.Line,
								Message: "unsorted map iterator `maps.Keys`/`maps.Values`/`maps.All` must be passed directly to `slices.Sorted` / `slices.SortedFunc`",
							})
						}
					}
				}
			}

			stack = append(stack, n)
			return true
		})
	}
	return vs
}

func isMapType(t types.Type) bool {
	return isMapTypeRec(t, make(map[types.Type]bool))
}

func isMapTypeRec(t types.Type, seen map[types.Type]bool) bool {
	if t == nil {
		return false
	}
	t = types.Unalias(t)
	if t == nil || seen[t] {
		return false
	}
	seen[t] = true

	switch x := t.(type) {
	case *types.Map:
		return true
	case *types.Pointer:
		return isMapTypeRec(x.Elem(), seen)
	case *types.TypeParam:
		return isMapTypeRec(x.Constraint(), seen)
	case *types.Named:
		return isMapTypeRec(x.Underlying(), seen)
	case *types.Interface:
		for i := 0; i < x.NumEmbeddeds(); i++ {
			if isMapTypeRec(x.EmbeddedType(i), seen) {
				return true
			}
		}
		return false
	case *types.Union:
		for i := 0; i < x.Len(); i++ {
			if isMapTypeRec(x.Term(i).Type(), seen) {
				return true
			}
		}
		return false
	default:
		u := t.Underlying()
		if u != nil && u != t {
			return isMapTypeRec(u, seen)
		}
		return false
	}
}

func isUnresolvedType(t types.Type) bool {
	return isUnresolvedTypeRec(t, make(map[types.Type]bool))
}

func isUnresolvedTypeRec(t types.Type, seen map[types.Type]bool) bool {
	if t == nil {
		return true
	}
	t = types.Unalias(t)
	if t == nil {
		return true
	}
	if seen[t] {
		return false
	}
	seen[t] = true

	switch x := t.(type) {
	case *types.Basic:
		return x.Kind() == types.Invalid
	case *types.Pointer:
		return isUnresolvedTypeRec(x.Elem(), seen)
	case *types.TypeParam:
		return isUnresolvedTypeRec(x.Constraint(), seen)
	case *types.Named:
		return isUnresolvedTypeRec(x.Underlying(), seen)
	case *types.Interface:
		for i := 0; i < x.NumEmbeddeds(); i++ {
			if isUnresolvedTypeRec(x.EmbeddedType(i), seen) {
				return true
			}
		}
		return false
	case *types.Union:
		for i := 0; i < x.Len(); i++ {
			if isUnresolvedTypeRec(x.Term(i).Type(), seen) {
				return true
			}
		}
		return false
	default:
		return false
	}
}

func isIntLiteral(expr ast.Expr) bool {
	lit, ok := unwrapParens(expr).(*ast.BasicLit)
	return ok && lit.Kind == token.INT
}

func unwrapParens(expr ast.Expr) ast.Expr {
	for {
		p, ok := expr.(*ast.ParenExpr)
		if !ok {
			return expr
		}
		expr = p.X
	}
}

func unwrapGenericFun(fun ast.Expr) ast.Expr {
	fun = unwrapParens(fun)
	switch f := fun.(type) {
	case *ast.IndexExpr:
		return unwrapParens(f.X)
	case *ast.IndexListExpr:
		return unwrapParens(f.X)
	default:
		return fun
	}
}

func matchStdlibPkgCall(fun ast.Expr, targetPkgPath string, pkg pkgImportInfo, info *types.Info) (string, bool) {
	fun = unwrapGenericFun(fun)
	if id, ok := fun.(*ast.Ident); ok {
		if info != nil {
			if obj := info.Uses[id]; obj != nil {
				if obj.Pkg() != nil && obj.Pkg().Path() == targetPkgPath {
					return obj.Name(), true
				}
				return "", false
			}
		}
		if pkg.dotImported {
			return id.Name, true
		}
		return "", false
	}
	sel, ok := fun.(*ast.SelectorExpr)
	if !ok {
		return "", false
	}
	if info != nil {
		if obj := info.Uses[sel.Sel]; obj != nil {
			if obj.Pkg() != nil && obj.Pkg().Path() == targetPkgPath {
				return obj.Name(), true
			}
			return "", false
		}
		if pkgID, ok := unwrapParens(sel.X).(*ast.Ident); ok {
			if pkgObj := info.Uses[pkgID]; pkgObj != nil {
				if pkgName, isPkg := pkgObj.(*types.PkgName); isPkg {
					if pkgName.Imported() != nil && pkgName.Imported().Path() == targetPkgPath {
						return sel.Sel.Name, true
					}
					return "", false
				}
				return "", false
			}
		}
	}
	pkgID, ok := unwrapParens(sel.X).(*ast.Ident)
	if !ok || !pkg.aliases[pkgID.Name] {
		return "", false
	}
	return sel.Sel.Name, true
}

func isSelectorSel(id *ast.Ident, parents []ast.Node) bool {
	if len(parents) == 0 {
		return false
	}
	sel, ok := parents[len(parents)-1].(*ast.SelectorExpr)
	return ok && sel.Sel == id
}

func isCallFunExpr(expr ast.Expr, parents []ast.Node) bool {
	child := expr
	for i := len(parents) - 1; i >= 0; i-- {
		switch p := parents[i].(type) {
		case *ast.ParenExpr:
			if p.X != child {
				return false
			}
			child = p
		case *ast.IndexExpr:
			if p.X != child {
				return false
			}
			child = p
		case *ast.IndexListExpr:
			if p.X != child {
				return false
			}
			child = p
		case *ast.CallExpr:
			return p.Fun == child
		default:
			return false
		}
	}
	return false
}

func isDirectArgOfSlicesSorted(call *ast.CallExpr, parents []ast.Node, slicesImports pkgImportInfo, info *types.Info) bool {
	child := ast.Expr(call)
	for i := len(parents) - 1; i >= 0; i-- {
		if p, ok := parents[i].(*ast.ParenExpr); ok {
			child = p
			continue
		}
		parentCall, ok := parents[i].(*ast.CallExpr)
		if !ok || len(parentCall.Args) == 0 || parentCall.Args[0] != child {
			return false
		}
		fn, ok := matchStdlibPkgCall(parentCall.Fun, "slices", slicesImports, info)
		if !ok {
			return false
		}
		switch fn {
		case "Sorted", "SortedFunc", "SortedStableFunc":
			return true
		default:
			return false
		}
	}
	return false
}
