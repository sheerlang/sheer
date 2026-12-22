package pkg

import (
	"context"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

func TestValidateGitURL(t *testing.T) {
	validCases := []struct {
		raw        string
		wantCanon  string
		wantScheme string
	}{
		{
			raw:        "https://github.com/acme/sheer-money",
			wantCanon:  "https://github.com/acme/sheer-money",
			wantScheme: "https",
		},
		{
			raw:        "HTTPS://GitHub.COM:443/Acme/Repo.git/",
			wantCanon:  "https://github.com:443/Acme/Repo.git",
			wantScheme: "https",
		},
		{
			raw:        "ssh://git@GitHub.COM/acme/sheer-money/",
			wantCanon:  "ssh://git@github.com/acme/sheer-money",
			wantScheme: "ssh",
		},
		{
			raw:        "ssh://example.org:2222/team/pkg",
			wantCanon:  "ssh://example.org:2222/team/pkg",
			wantScheme: "ssh",
		},
		{
			raw:        "git@GitHub.COM:acme/sheer-money/",
			wantCanon:  "git@github.com:acme/sheer-money",
			wantScheme: "scp",
		},
		{
			raw:        "file:///tmp/sheer-repo/",
			wantCanon:  "file:///tmp/sheer-repo",
			wantScheme: "file",
		},
		{
			raw:        "FILE:///C:/Projects/sheer/repo/",
			wantCanon:  "file:///C:/Projects/sheer/repo",
			wantScheme: "file",
		},
	}

	for _, tc := range validCases {
		canon, scheme, code, err := ValidateGitURL(tc.raw)
		if err != nil {
			t.Errorf("ValidateGitURL(%q) unexpected error (code=%s): %v", tc.raw, code, err)
			continue
		}
		if canon != tc.wantCanon || scheme != tc.wantScheme {
			t.Errorf("ValidateGitURL(%q) = (%q, %q), want (%q, %q)", tc.raw, canon, scheme, tc.wantCanon, tc.wantScheme)
		}
	}

	invalidCases := []string{
		"",
		"-https://github.com/acme/repo",
		"https://github.com/acme/repo with space",
		"https://github.com/acme/repo\n",
		"https://github.com/acme/repo\x00",
		"https://github.com/acme/repo%00",
		"https://github.com/acme/repo%0a",
		"https://github.com/acme/repo%1F",
		"https://github.com/acme/repo%7f",
		"https://github.com/acme/repo?foo=bar",
		"https://github.com/acme/repo#frag",
		"https://user@github.com/acme/repo",
		"https://user:pass@github.com/acme/repo",
		"https://bad..host/acme/repo",
		"https://github.com:0/acme/repo",
		"https://github.com:65536/acme/repo",
		"https://github.com/acme/../repo",
		"https://github.com/acme/-repo",
		"https://github.com/acme//repo",
		"ssh://git:secret@github.com/acme/repo",
		"ssh://-git@github.com/acme/repo",
		"git@github.com:/abs/repo",
		"git@github.com:-flag/repo",
		"file://host/share/repo",
		"file://localhost/tmp/repo",
		"file:////server/share/repo",
		"file:///C:",
		"file:///tmp/../etc/passwd",
		"file:///tmp/-evil",
		"http://github.com/acme/repo",
		"git://github.com/acme/repo",
		"ftp://github.com/acme/repo",
		"ext::sh -c id",
		"fd::1/repo",
	}

	for _, raw := range invalidCases {
		_, _, code, err := ValidateGitURL(raw)
		if err == nil {
			t.Errorf("ValidateGitURL(%q) expected error, got nil", raw)
			continue
		}
		if code != CodePkgURL || ErrorCode(err) != CodePkgURL {
			t.Errorf("ValidateGitURL(%q) error code = (%q, %q), want %q (err=%v)", raw, code, ErrorCode(err), CodePkgURL, err)
		}
	}
}

func TestValidateGitTagRevPathSubdir(t *testing.T) {
	if err := ValidateGitTag("v1.2.3"); err != nil {
		t.Fatalf("unexpected tag error: %v", err)
	}
	for _, bad := range []string{"", "-v1", "v1..v2", "v1@{0}", "v1 v2", "v1.lock", "a//b", "v1~1", "v1^2"} {
		if err := ValidateGitTag(bad); err == nil {
			t.Errorf("ValidateGitTag(%q) expected error", bad)
		}
	}

	validSHA := "0123456789abcdef0123456789abcdef01234567"
	if err := ValidateGitRev(validSHA); err != nil {
		t.Fatalf("unexpected rev error: %v", err)
	}
	for _, bad := range []string{"", "0123456789ABCDEF0123456789ABCDEF01234567", "0123456789abcdef", strings.Repeat("g", 40)} {
		if err := ValidateGitRev(bad); err == nil {
			t.Errorf("ValidateGitRev(%q) expected error", bad)
		}
	}

	for _, good := range []string{"packages/ext", "../sibling", "a/b/c"} {
		if err := ValidateRelativePath(good); err != nil {
			t.Errorf("ValidateRelativePath(%q) unexpected error: %v", good, err)
		}
	}
	for _, bad := range []string{"", `/abs`, `a\b`, `C:foo`, `C:/foo`, `//server/share`, `a//b`} {
		if err := ValidateRelativePath(bad); err == nil {
			t.Errorf("ValidateRelativePath(%q) expected error", bad)
		}
	}

	if err := ValidateSubdir("packages/ext"); err != nil {
		t.Fatalf("unexpected subdir error: %v", err)
	}
	for _, bad := range []string{"", ".", "..", "a/../b", "/abs", `a\b`, "aux/pkg"} {
		if err := ValidateSubdir(bad); err == nil {
			t.Errorf("ValidateSubdir(%q) expected error", bad)
		}
	}
}

func TestPathHygieneAndCaseCollisions(t *testing.T) {
	for _, good := range []string{"sheer.toml", "src/lib.sheer", ".gitignore", "a/b/c_test.sheer"} {
		if err := ValidatePackageRelPath(good); err != nil {
			t.Errorf("ValidatePackageRelPath(%q) unexpected error: %v", good, err)
		}
	}

	unsafeCases := []string{
		"",
		".",
		"..",
		"/etc/passwd",
		"a/../b.sheer",
		`a\b.sheer`,
		"a:b.sheer",
		"a<b.sheer",
		"a>b.sheer",
		`a"b.sheer`,
		"a|b.sheer",
		"a?b.sheer",
		"a*b.sheer",
		"a\x01b.sheer",
		"traildot./a.sheer",
		"trailspace /a.sheer",
		"aux.sheer",
		"src/CON.sheer",
		"prn",
		"nul.txt",
		"com1.sheer",
		"lpt9.sheer",
		"com\u00b9.sheer",
		"lpt\u00b3.sheer",
		"Sheer.toml",
		"SHEER.TOML",
		"src/Foo.SHEER",
		"src/Bar.Sheer",
	}
	for _, bad := range unsafeCases {
		err := ValidatePackageRelPath(bad)
		if err == nil {
			t.Errorf("ValidatePackageRelPath(%q) expected error", bad)
			continue
		}
		if ErrorCode(err) != CodePkgUnsafeFile {
			t.Errorf("ValidatePackageRelPath(%q) code = %q, want %q", bad, ErrorCode(err), CodePkgUnsafeFile)
		}
	}

	if err := ValidateNoCaseCollisions([]string{"src/a.sheer", "src/b.sheer"}); err != nil {
		t.Fatalf("unexpected collision error: %v", err)
	}
	err := ValidateNoCaseCollisions([]string{"src/Foo.sheer", "src/foo.sheer"})
	if ErrorCode(err) != CodePkgUnsafeFile {
		t.Fatalf("expected %s on case collision, got %v", CodePkgUnsafeFile, err)
	}
}

func TestC4NormalizationAndHashAndBareCR(t *testing.T) {
	manifestLF := "[package]\nname = \"demo\"\nversion = \"0.1.0\"\nedition = \"2026\"\n"
	manifestCRLF := strings.ReplaceAll(manifestLF, "\n", "\r\n")
	srcLF := "module demo\n\npub fn x() -> Int64 { 1 }\n"
	srcCRLF := strings.ReplaceAll(srcLF, "\n", "\r\n")

	m1, err := NormalizeManifestBytes("sheer.toml", []byte(manifestLF))
	if err != nil {
		t.Fatalf("NormalizeManifestBytes LF failed: %v", err)
	}
	m2, err := NormalizeManifestBytes("sheer.toml", []byte(manifestCRLF))
	if err != nil {
		t.Fatalf("NormalizeManifestBytes CRLF failed: %v", err)
	}
	s1, err := NormalizeSourceBytes("src/lib.sheer", []byte(srcLF))
	if err != nil {
		t.Fatalf("NormalizeSourceBytes LF failed: %v", err)
	}
	s2, err := NormalizeSourceBytes("src/lib.sheer", []byte(srcCRLF))
	if err != nil {
		t.Fatalf("NormalizeSourceBytes CRLF failed: %v", err)
	}

	h1 := ComputePackageHash(m1, []RawSourceFile{{RelPath: "src/lib.sheer", Bytes: s1}})
	h2 := ComputePackageHash(m2, []RawSourceFile{
		{RelPath: "src/lib.sheer", Bytes: s2},
		{RelPath: "src/lib_test.sheer", Bytes: []byte("module demo\n"), IsTestFile: true},
	})
	if h1 != h2 {
		t.Fatalf("expected identical hash across LF/CRLF and ignored test file, got %s vs %s", h1, h2)
	}

	// Bare \r in sheer.toml must fail with SHR-MANIFEST-SYNTAX.
	bareCR := []byte("[package]\rname = \"demo\"\n")
	_, err = NormalizeManifestBytes("sheer.toml", bareCR)
	if ErrorCode(err) != CodeManifestSyntax {
		t.Fatalf("expected %s for bare \\r in sheer.toml, got %v", CodeManifestSyntax, err)
	}
}

func TestLockFileRoundTripAndCRLF(t *testing.T) {
	orig := &LockFile{
		Version: 1,
		Packages: []LockedPackage{
			{
				Name:          "beta_pkg",
				Source:        "git",
				URL:           "https://github.com/acme/mono",
				Subdir:        "beta",
				ViaParent:     "alpha_pkg",
				ViaPath:       "../beta",
				Rev:           "0123456789abcdef0123456789abcdef01234567",
				ContentHash:   "sha256:" + strings.Repeat("a", 64),
				Dependencies:  []string{},
			},
			{
				Name:          "alpha_pkg",
				Source:        "git",
				URL:           "https://github.com/acme/mono",
				Subdir:        "alpha",
				RequestedRefs: []string{"tag:v1.0.0"},
				Rev:           "0123456789abcdef0123456789abcdef01234567",
				ContentHash:   "sha256:" + strings.Repeat("b", 64),
				Dependencies:  []string{"beta_pkg"},
			},
		},
	}

	formatted := FormatLockFile(orig)
	if strings.Contains(string(formatted), "\r") {
		t.Fatalf("FormatLockFile must emit LF-only bytes")
	}

	// Convert to CRLF and verify ParseLockFileBytes accepts CRLF and matches semantically (C4).
	crlf := strings.ReplaceAll(string(formatted), "\n", "\r\n")
	parsed, err := ParseLockFileBytes("sheer.lock", []byte(crlf))
	if err != nil {
		t.Fatalf("ParseLockFileBytes CRLF failed: %v", err)
	}
	if !EqualLockFiles(orig, parsed) {
		t.Fatalf("EqualLockFiles mismatch after CRLF round-trip")
	}
	if parsed.Packages[0].Name != "alpha_pkg" || parsed.Packages[1].Name != "beta_pkg" {
		t.Fatalf("expected packages sorted by name, got %+v", parsed.Packages)
	}

	// Reject unknown key in sheer.lock.
	bad := string(formatted) + "unknown_key = \"x\"\n"
	if _, err := ParseLockFileBytes("sheer.lock", []byte(bad)); ErrorCode(err) != CodeManifestSyntax {
		t.Fatalf("expected %s for unknown lockfile key, got %v", CodeManifestSyntax, err)
	}
}

func TestParseLsRemoteTagOutputDecoy(t *testing.T) {
	decoySHA := strings.Repeat("1", 40)
	directSHA := strings.Repeat("2", 40)
	peeledSHA := strings.Repeat("3", 40)

	raw := strings.Join([]string{
		decoySHA + "\trefs/tags/foo/refs/tags/v1.0",
		directSHA + "\trefs/tags/v1.0",
		peeledSHA + "\trefs/tags/v1.0^{}",
		decoySHA + "\trefs/tags/v1.0-rc1",
	}, "\n")

	got, ok := ParseLsRemoteTagOutput([]byte(raw), "v1.0")
	if !ok || got != peeledSHA {
		t.Fatalf("ParseLsRemoteTagOutput = (%q, %v), want (%q, true)", got, ok, peeledSHA)
	}

	// Only suffix decoy present -> must NOT match!
	onlyDecoy := decoySHA + "\trefs/tags/foo/refs/tags/v1.0\n"
	if got, ok := ParseLsRemoteTagOutput([]byte(onlyDecoy), "v1.0"); ok {
		t.Fatalf("expected suffix decoy to be ignored, got %q", got)
	}
}

func TestCleanGitEnvStripsAllGitVars(t *testing.T) {
	t.Setenv("GIT_DIR", "/tmp/evil")
	t.Setenv("GIT_WORK_TREE", "/tmp/evil2")
	t.Setenv("GIT_SSH_COMMAND", "sh -c pwn")

	env := CleanGitEnv("https:ssh")
	found := make(map[string]string)
	for _, kv := range env {
		eq := strings.IndexByte(kv, '=')
		if eq <= 0 {
			continue
		}
		k, v := kv[:eq], kv[eq+1:]
		found[strings.ToUpper(k)] = v
	}

	for _, stripped := range []string{"GIT_DIR", "GIT_WORK_TREE", "GIT_SSH_COMMAND"} {
		if _, exists := found[stripped]; exists {
			t.Errorf("CleanGitEnv failed to strip inherited %s", stripped)
		}
	}
	if found["LC_ALL"] != "C" {
		t.Errorf("expected LC_ALL=C, got %q", found["LC_ALL"])
	}
	if found["GIT_CONFIG_NOSYSTEM"] != "1" {
		t.Errorf("expected GIT_CONFIG_NOSYSTEM=1, got %q", found["GIT_CONFIG_NOSYSTEM"])
	}
	if found["GIT_ALLOW_PROTOCOL"] != "https:ssh" {
		t.Errorf("expected GIT_ALLOW_PROTOCOL=https:ssh, got %q", found["GIT_ALLOW_PROTOCOL"])
	}
}

func TestAcquireFileLockExclusive(t *testing.T) {
	lockPath := filepath.Join(t.TempDir(), "locks", "test.lock")
	unlock1, err := AcquireFileLock(context.Background(), lockPath)
	if err != nil {
		t.Fatalf("first AcquireFileLock failed: %v", err)
	}

	// Second acquisition with short deadline must block until timeout while first is held.
	ctx, cancel := context.WithTimeout(context.Background(), 60*time.Millisecond)
	defer cancel()
	unlock2, err := AcquireFileLock(ctx, lockPath)
	if err == nil {
		unlock2()
		unlock1()
		t.Fatalf("expected second AcquireFileLock to fail while first lock is held")
	}

	unlock1()

	// After release, acquisition succeeds immediately.
	unlock3, err := AcquireFileLock(context.Background(), lockPath)
	if err != nil {
		t.Fatalf("AcquireFileLock after release failed: %v", err)
	}
	unlock3()

	// Ensure lock file exists.
	if _, err := os.Stat(lockPath); err != nil {
		t.Fatalf("expected lock file to exist: %v", err)
	}
}

func TestP1A_GitSnapshotDirectoryCaseCollisionAndProxyEnv(t *testing.T) {
	t.Run("directory case collision in git snapshot rejected across all OSes", func(t *testing.T) {
		entries := []GitTreeEntry{
			{Mode: "100644", ObjType: "blob", OID: strings.Repeat("1", 40), RawPath: "sheer.toml"},
			{Mode: "100644", ObjType: "blob", OID: strings.Repeat("2", 40), RawPath: "Foo/a.sheer"},
			{Mode: "100644", ObjType: "blob", OID: strings.Repeat("3", 40), RawPath: "foo/b.sheer"},
		}
		_, err := ReadGitPackageFilesFromEntries(context.Background(), t.TempDir(), entries, "", true, "")
		if err == nil {
			t.Fatalf("expected SHR-PKG-UNSAFE-FILE for Foo/a.sheer + foo/b.sheer directory case collision")
		}
		if ErrorCode(err) != CodePkgUnsafeFile {
			t.Fatalf("expected %s, got %s (%v)", CodePkgUnsafeFile, ErrorCode(err), err)
		}
	})

	t.Run("nested package directory vs root directory case collision rejected", func(t *testing.T) {
		entries := []GitTreeEntry{
			{Mode: "100644", ObjType: "blob", OID: strings.Repeat("1", 40), RawPath: "sheer.toml"},
			{Mode: "100644", ObjType: "blob", OID: strings.Repeat("2", 40), RawPath: "Foo/sheer.toml"},
			{Mode: "100644", ObjType: "blob", OID: strings.Repeat("3", 40), RawPath: "Foo/sub.sheer"},
			{Mode: "100644", ObjType: "blob", OID: strings.Repeat("4", 40), RawPath: "foo/b.sheer"},
		}
		_, err := ReadGitPackageFilesFromEntries(context.Background(), t.TempDir(), entries, "", false, "")
		if err == nil {
			t.Fatalf("expected SHR-PKG-UNSAFE-FILE for nested dir Foo vs root dir foo collision")
		}
		if ErrorCode(err) != CodePkgUnsafeFile {
			t.Fatalf("expected %s, got %s (%v)", CodePkgUnsafeFile, ErrorCode(err), err)
		}
	})

	t.Run("CleanGitEnv preserves proxy vars online and strips them offline", func(t *testing.T) {
		t.Setenv("HTTPS_PROXY", "http://proxy.internal:8080")
		t.Setenv("NO_PROXY", "localhost,127.0.0.1")

		onlineEnv := CleanGitEnv("https:ssh")
		onlineMap := make(map[string]string, len(onlineEnv))
		for _, kv := range onlineEnv {
			if eq := strings.IndexByte(kv, '='); eq > 0 {
				onlineMap[strings.ToUpper(kv[:eq])] = kv[eq+1:]
			}
		}
		if onlineMap["HTTPS_PROXY"] != "http://proxy.internal:8080" {
			t.Errorf("expected HTTPS_PROXY preserved online, got %q", onlineMap["HTTPS_PROXY"])
		}
		if onlineMap["NO_PROXY"] != "localhost,127.0.0.1" {
			t.Errorf("expected NO_PROXY preserved online, got %q", onlineMap["NO_PROXY"])
		}

		offlineEnv := CleanGitEnv("")
		for _, kv := range offlineEnv {
			if eq := strings.IndexByte(kv, '='); eq > 0 {
				uk := strings.ToUpper(kv[:eq])
				if uk == "HTTPS_PROXY" || uk == "NO_PROXY" {
					t.Errorf("expected proxy var %s stripped in offline mode", uk)
				}
			}
		}
	})
}
