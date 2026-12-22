package codegen_test

import (
	"bytes"
	"crypto/hkdf"
	"crypto/hmac"
	"crypto/sha256"
	"crypto/subtle"
	"encoding/hex"
	"fmt"
	"strings"
	"testing"

	"github.com/sheerlang/sheer/internal/codegen"
	"github.com/sheerlang/sheer/internal/sir"
)

func assertCodegenOnlyTestProgram(t *testing.T, prog *sir.Program) {
	t.Helper()
	stdout, stderr, exitCode := buildAndRun(t, prog, codegen.Options{Mode: codegen.ModeTest}, nil, nil)
	if stderr != "" {
		t.Fatalf("compiled ModeTest binary produced unexpected stderr:\n%s\nstdout:\n%s", stderr, stdout)
	}
	bResults, bPassed, bFailed := parseBinaryTestOutput(t, stdout)
	if exitCode != 0 || bFailed != 0 || bPassed == 0 || len(bResults) != bPassed {
		t.Fatalf("codegen-only tests failed: exit=%d passed=%d failed=%d results=%d\nstdout:\n%s",
			exitCode, bPassed, bFailed, len(bResults), stdout)
	}
}

func mustHexBytes(t *testing.T, s string) []byte {
	t.Helper()
	b, err := hex.DecodeString(s)
	if err != nil {
		t.Fatalf("invalid test hex %q: %v", s, err)
	}
	return b
}

func TestM3B_Crypto_ConstantTime_Oracle(t *testing.T) {
	var sb strings.Builder
	sb.WriteString(`module app.m3b_std_crypto_constant_time_test

import std.crypto.constant_time.{constantTimeEq, constantTimeByteEq, constantTimeSelect}

fn mkBytes(xs: List<Int32>) -> Bytes {
    match Bytes.fromList(xs) {
        Ok(b) => { return b },
        Err(_) => {
            assert false
            return Bytes.new()
        },
    }
}

@test
fn testConstantTimeEqOracle() {
`)

	eqPairs := [][2][]byte{
		{{}, {}},
		{{}, {0x00}},
		{{0x00}, {}},
		{{0x00}, {0x00}},
		{{0x00}, {0x01}},
		{{0xFF}, {0xFF}},
		{{0xFF}, {0xFE}},
		{{1, 2, 3}, {1, 2, 3}},
		{{1, 2, 3}, {1, 2, 3, 0}},
		{{1, 2, 3, 0}, {1, 2, 3}},
		{bytes.Repeat([]byte{0xA5}, 32), bytes.Repeat([]byte{0xA5}, 32)},
	}
	// Add 32-byte first/middle/last single-bit mismatch vectors.
	base32 := make([]byte, 32)
	for i := range base32 {
		base32[i] = byte(i * 7)
	}
	for _, diffIdx := range []int{0, 1, 15, 16, 30, 31} {
		mut := append([]byte(nil), base32...)
		mut[diffIdx] ^= 0x01
		eqPairs = append(eqPairs, [2][]byte{base32, mut})
		mutHi := append([]byte(nil), base32...)
		mutHi[diffIdx] ^= 0x80
		eqPairs = append(eqPairs, [2][]byte{base32, mutHi})
	}
	eqPairs = append(eqPairs, [2][]byte{base32, base32[:31]})
	eqPairs = append(eqPairs, [2][]byte{base32, append(append([]byte(nil), base32...), 0x00)})

	for _, p := range eqPairs {
		want := subtle.ConstantTimeCompare(p[0], p[1]) == 1
		fmt.Fprintf(&sb, "    assert constantTimeEq(a: %s, b: %s) == %v\n",
			sheerBytesExpr(p[0]), sheerBytesExpr(p[1]), want)
	}

	sb.WriteString(`}

@test
fn testConstantTimeByteEqOracle() {
`)

	byteVals := []uint8{0, 1, 2, 31, 63, 64, 127, 128, 170, 200, 254, 255}
	for _, a := range byteVals {
		for _, b := range byteVals {
			want := subtle.ConstantTimeByteEq(a, b)
			fmt.Fprintf(&sb, "    assert constantTimeByteEq(a: %d, b: %d) == %d\n", int(a), int(b), want)
		}
	}

	sb.WriteString(`}

@test
fn testConstantTimeSelectOracle() {
`)

	intVals := []int32{
		-2147483648,
		-1431655766,
		-42,
		-1,
		0,
		1,
		42,
		1431655765,
		2147483647,
	}
	for _, cond := range []int{0, 1} {
		for _, a := range intVals {
			for _, b := range intVals {
				want := int32(subtle.ConstantTimeSelect(cond, int(a), int(b)))
				fmt.Fprintf(&sb, "    assert constantTimeSelect(cond: %d, a: %d, b: %d) == %d\n", cond, a, b, want)
			}
		}
	}

	sb.WriteString("}\n")

	prog := checkSingleTestProg(t, sb.String(), "domain", true)
	assertDiffTestProgram(t, prog, nil)
}

func TestM3B_Crypto_Sha256_OracleAndFIPS180_4(t *testing.T) {
	var sb strings.Builder
	sb.WriteString(`module app.m3b_std_crypto_sha256_test

import std.crypto.sha256.{DIGEST_LEN, BLOCK_LEN, hash, hashString, hashHex}

fn mkBytes(xs: List<Int32>) -> Bytes {
    match Bytes.fromList(xs) {
        Ok(b) => { return b },
        Err(_) => {
            assert false
            return Bytes.new()
        },
    }
}

fn makePatternBytes(n: Int32) -> Bytes {
    let mut out = Bytes.withCapacity(n)
    let mut i: Int32 = 0
    while i < n {
        out.push((i * 31 + 17) % 256)
        i += 1
    }
    return out
}

@test
fn testSha256ConstantsAndFIPS180_4Vectors() {
    assert DIGEST_LEN == 32
    assert BLOCK_LEN == 64
`)

	nistStringVectors := []struct {
		input string
		want  string
	}{
		{"", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"},
		{"abc", "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"},
		{"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq", "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"},
		{"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu", "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1"},
		{"héllo 🚀 sheer crypto", ""},
	}
	for _, tc := range nistStringVectors {
		sum := sha256.Sum256([]byte(tc.input))
		gotHex := hex.EncodeToString(sum[:])
		if tc.want != "" && gotHex != tc.want {
			t.Fatalf("NIST vector mismatch against Go sha256 on %q: got %s, want %s", tc.input, gotHex, tc.want)
		}
		fmt.Fprintf(&sb, "    assert hashString(%s) == %s\n", sheerStringLit(tc.input), sheerBytesExpr(sum[:]))
		fmt.Fprintf(&sb, "    assert hash(%s.toBytes()) == %s\n", sheerStringLit(tc.input), sheerBytesExpr(sum[:]))
		fmt.Fprintf(&sb, "    assert hashHex(%s.toBytes()) == %s\n", sheerStringLit(tc.input), sheerStringLit(gotHex))
	}

	sb.WriteString(`}

@test
fn testSha256BlockBoundariesAndMultiBlockOracle() {
`)

	boundaryLens := []int{0, 1, 2, 54, 55, 56, 57, 63, 64, 65, 118, 119, 120, 121, 127, 128, 129, 191, 192, 256, 512, 1024, 4096}
	for _, n := range boundaryLens {
		buf := make([]byte, n)
		for i := 0; i < n; i++ {
			buf[i] = byte((i*31 + 17) % 256)
		}
		sum := sha256.Sum256(buf)
		hexStr := hex.EncodeToString(sum[:])
		fmt.Fprintf(&sb, "    let p%d = makePatternBytes(%d)\n", n, n)
		fmt.Fprintf(&sb, "    assert hashHex(p%d) == %s\n", n, sheerStringLit(hexStr))
		if n <= 129 {
			fmt.Fprintf(&sb, "    assert hash(p%d) == %s\n", n, sheerBytesExpr(sum[:]))
		}
	}

	sb.WriteString("}\n")

	prog := checkSingleTestProg(t, sb.String(), "domain", true)
	assertDiffTestProgram(t, prog, nil)

	// Opus #14: NIST FIPS 180-4 1,000,000 'a' vector on codegen backend ONLY.
	t.Run("NIST_OneMillionA_CodegenOnly", func(t *testing.T) {
		millionA := bytes.Repeat([]byte{'a'}, 1_000_000)
		sum := sha256.Sum256(millionA)
		gotHex := hex.EncodeToString(sum[:])
		const nistExpected = "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0"
		if gotHex != nistExpected {
			t.Fatalf("Go sha256 oracle mismatch on 1M 'a': got %s, want %s", gotHex, nistExpected)
		}
		src := fmt.Sprintf(`module app.m3b_std_crypto_sha256_1m_test

import std.crypto.sha256.{hash, hashHex}

@test
fn testSha256OneMillionA() {
    let mut chunk = Bytes.withCapacity(1000)
    let mut i: Int32 = 0
    while i < 1000 {
        chunk.push(97)
        i += 1
    }
    let mut big = Bytes.withCapacity(1000000)
    let mut j: Int32 = 0
    while j < 1000 {
        big.append(chunk)
        j += 1
    }
    assert big.len() == 1000000
    assert hashHex(big) == %s
    assert hash(big).len() == 32
}
`, sheerStringLit(nistExpected))
		cgProg := checkSingleTestProg(t, src, "domain", true)
		assertCodegenOnlyTestProgram(t, cgProg)
	})
}

func TestM3B_Crypto_Hmac_OracleAndRFC4231(t *testing.T) {
	var sb strings.Builder
	sb.WriteString(`module app.m3b_std_crypto_hmac_test

import std.crypto.hmac.{sha256, sha256Hex, verifySha256}

fn mkBytes(xs: List<Int32>) -> Bytes {
    match Bytes.fromList(xs) {
        Ok(b) => { return b },
        Err(_) => {
            assert false
            return Bytes.new()
        },
    }
}

@test
fn testHmacRFC4231Cases1To7Oracle() {
`)

	rfc4231Cases := []struct {
		name      string
		key       []byte
		msg       []byte
		wantHex   string
		truncLen  int // non-zero for RFC 4231 Case 5 (16-byte truncated comparison)
	}{
		{
			name:    "RFC4231_Case1",
			key:     bytes.Repeat([]byte{0x0b}, 20),
			msg:     []byte("Hi There"),
			wantHex: "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7",
		},
		{
			name:    "RFC4231_Case2",
			key:     []byte("Jefe"),
			msg:     []byte("what do ya want for nothing?"),
			wantHex: "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843",
		},
		{
			name:    "RFC4231_Case3",
			key:     bytes.Repeat([]byte{0xaa}, 20),
			msg:     bytes.Repeat([]byte{0xdd}, 50),
			wantHex: "773ea91e36800e46854db8ebd09181a72959098b3ef8c122d9635514ced565fe",
		},
		{
			name:    "RFC4231_Case4",
			key:     mustHexBytes(t, "0102030405060708090a0b0c0d0e0f10111213141516171819"),
			msg:     bytes.Repeat([]byte{0xcd}, 50),
			wantHex: "82558a389a443c0ea4cc819899f2083a85f0faa3e578f8077a2e3ff46729665b",
		},
		{
			name:     "RFC4231_Case5_Truncated16",
			key:      bytes.Repeat([]byte{0x0c}, 20),
			msg:      []byte("Test With Truncation"),
			wantHex:  "a3b6167473100ee06e0c796c2955552b",
			truncLen: 16,
		},
		{
			name:    "RFC4231_Case6",
			key:     bytes.Repeat([]byte{0xaa}, 131),
			msg:     []byte("Test Using Larger Than Block-Size Key - Hash Key First"),
			wantHex: "60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54",
		},
		{
			name:    "RFC4231_Case7",
			key:     bytes.Repeat([]byte{0xaa}, 131),
			msg:     []byte("This is a test using a larger than block-size key and a larger than block-size data. The key needs to be hashed before being used by the HMAC algorithm."),
			wantHex: "9b09ffa71b942fcb27635fbcd5b0e944bfdc63644f0713938a7f51535c3a35e2",
		},
	}

	for idx, tc := range rfc4231Cases {
		mac := hmac.New(sha256.New, tc.key)
		mac.Write(tc.msg)
		full := mac.Sum(nil)
		fullHex := hex.EncodeToString(full)
		if tc.truncLen > 0 {
			if hex.EncodeToString(full[:tc.truncLen]) != tc.wantHex {
				t.Fatalf("%s truncated oracle mismatch: got %s, want %s", tc.name, hex.EncodeToString(full[:tc.truncLen]), tc.wantHex)
			}
		} else if fullHex != tc.wantHex {
			t.Fatalf("%s oracle mismatch: got %s, want %s", tc.name, fullHex, tc.wantHex)
		}

		kExpr := sheerBytesExpr(tc.key)
		mExpr := sheerBytesExpr(tc.msg)
		fmt.Fprintf(&sb, "    let k%d = %s\n", idx, kExpr)
		fmt.Fprintf(&sb, "    let m%d = %s\n", idx, mExpr)
		fmt.Fprintf(&sb, "    let tag%d = sha256(key: k%d, msg: m%d)\n", idx, idx, idx)
		fmt.Fprintf(&sb, "    assert tag%d == %s\n", idx, sheerBytesExpr(full))
		fmt.Fprintf(&sb, "    assert sha256Hex(key: k%d, msg: m%d) == %s\n", idx, idx, sheerStringLit(fullHex))
		fmt.Fprintf(&sb, "    assert verifySha256(key: k%d, msg: m%d, expectedMac: tag%d)\n", idx, idx, idx)
		if tc.truncLen > 0 {
			fmt.Fprintf(&sb, "    assert tag%d.slice(0..<%d) == %s\n", idx, tc.truncLen, sheerBytesExpr(full[:tc.truncLen]))
		}
	}

	sb.WriteString(`}

@test
fn testHmacKeyBoundariesAndVerifyRejectionsOracle() {
`)

	keyLens := []int{0, 1, 31, 32, 63, 64, 65, 131}
	msgs := [][]byte{{}, []byte("a"), []byte("block-boundary-check-payload-0123456789")}
	for ki, klen := range keyLens {
		key := make([]byte, klen)
		for i := range key {
			key[i] = byte((i*13 + 5) & 0xFF)
		}
		for mi, msg := range msgs {
			h := hmac.New(sha256.New, key)
			h.Write(msg)
			want := h.Sum(nil)
			kExpr := sheerBytesExpr(key)
			mExpr := sheerBytesExpr(msg)
			fmt.Fprintf(&sb, "    assert sha256Hex(key: %s, msg: %s) == %s\n", kExpr, mExpr, sheerStringLit(hex.EncodeToString(want)))
			if mi == 0 && (klen == 0 || klen == 64 || klen == 65) {
				tamperedFirst := append([]byte(nil), want...)
				tamperedFirst[0] ^= 0x01
				tamperedMid := append([]byte(nil), want...)
				tamperedMid[15] ^= 0x80
				tamperedLast := append([]byte(nil), want...)
				tamperedLast[31] ^= 0x01
				fmt.Fprintf(&sb, "    let vk%d = %s\n", ki, kExpr)
				fmt.Fprintf(&sb, "    let vm%d = %s\n", ki, mExpr)
				fmt.Fprintf(&sb, "    assert verifySha256(key: vk%d, msg: vm%d, expectedMac: %s)\n", ki, ki, sheerBytesExpr(want))
				fmt.Fprintf(&sb, "    assert !verifySha256(key: vk%d, msg: vm%d, expectedMac: %s)\n", ki, ki, sheerBytesExpr(tamperedFirst))
				fmt.Fprintf(&sb, "    assert !verifySha256(key: vk%d, msg: vm%d, expectedMac: %s)\n", ki, ki, sheerBytesExpr(tamperedMid))
				fmt.Fprintf(&sb, "    assert !verifySha256(key: vk%d, msg: vm%d, expectedMac: %s)\n", ki, ki, sheerBytesExpr(tamperedLast))
				fmt.Fprintf(&sb, "    assert !verifySha256(key: vk%d, msg: vm%d, expectedMac: %s)\n", ki, ki, sheerBytesExpr(want[:31]))
				fmt.Fprintf(&sb, "    assert !verifySha256(key: vk%d, msg: vm%d, expectedMac: %s)\n", ki, ki, sheerBytesExpr(append(append([]byte(nil), want...), 0x00)))
				fmt.Fprintf(&sb, "    assert !verifySha256(key: vk%d, msg: vm%d, expectedMac: Bytes.new())\n", ki, ki)
			}
		}
	}

	sb.WriteString("}\n")

	prog := checkSingleTestProg(t, sb.String(), "domain", true)
	assertDiffTestProgram(t, prog, nil)
}

func TestM3B_Crypto_Hkdf_OracleAndRFC5869(t *testing.T) {
	var sb strings.Builder
	sb.WriteString(`module app.m3b_std_crypto_hkdf_test

import std.crypto.hkdf.{MAX_OUTPUT_LEN, extractSha256, expandSha256, deriveSha256}

fn mkBytes(xs: List<Int32>) -> Bytes {
    match Bytes.fromList(xs) {
        Ok(b) => { return b },
        Err(_) => {
            assert false
            return Bytes.new()
        },
    }
}

@test
fn testHkdfRFC5869AppendixACases1To3Oracle() {
    assert MAX_OUTPUT_LEN == 8160
`)

	rfc5869Cases := []struct {
		name    string
		ikm     []byte
		salt    []byte
		info    []byte
		length  int
		wantPrk string
		wantOkm string
	}{
		{
			name:    "RFC5869_A1",
			ikm:     mustHexBytes(t, "0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b"),
			salt:    mustHexBytes(t, "000102030405060708090a0b0c"),
			info:    mustHexBytes(t, "f0f1f2f3f4f5f6f7f8f9"),
			length:  42,
			wantPrk: "077709362c2e32df0ddc3f0dc47bba6390b6c73bb50f9c3122ec844ad7c2b3e5",
			wantOkm: "3cb25f25faacd57a90434f64d0362f2a2d2d0a90cf1a5a4c5db02d56ecc4c5bf34007208d5b887185865",
		},
		{
			name: "RFC5869_A2",
			ikm: mustHexBytes(t,
				"000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f"+
					"202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f"+
					"404142434445464748494a4b4c4d4e4f"),
			salt: mustHexBytes(t,
				"606162636465666768696a6b6c6d6e6f707172737475767778797a7b7c7d7e7f"+
					"808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f"+
					"a0a1a2a3a4a5a6a7a8a9aaabacadaeaf"),
			info: mustHexBytes(t,
				"b0b1b2b3b4b5b6b7b8b9babbbcbdbebfc0c1c2c3c4c5c6c7c8c9cacbcccdcecf"+
					"d0d1d2d3d4d5d6d7d8d9dadbdcdddedfe0e1e2e3e4e5e6e7e8e9eaebecedeeef"+
					"f0f1f2f3f4f5f6f7f8f9fafbfcfdfeff"),
			length:  82,
			wantPrk: "06a6b88c5853361a06104c9ceb35b45cef760014904671014a193f40c15fc244",
			wantOkm: "b11e398dc80327a1c8e7f78c596a49344f012eda2d4efad8a050cc4c19afa97c" +
				"59045a99cac7827271cb41c65e590e09da3275600c2f09b8367793a9aca3db71" +
				"cc30c58179ec3e87c14c01d5c1f3434f1d87",
		},
		{
			name:    "RFC5869_A3_EmptySaltAndInfo",
			ikm:     mustHexBytes(t, "0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b"),
			salt:    nil,
			info:    nil,
			length:  42,
			wantPrk: "19ef24a32c717b167f33a91d6f648bdf96596776afdb6377ac434c1c293ccb04",
			wantOkm: "8da4e775a563c18f715f802a063c5a31b8a11f5c5ee1879ec3454e5f3c738d2d9d201395faa4b61a96c8",
		},
	}

	for idx, tc := range rfc5869Cases {
		prk, err := hkdf.Extract(sha256.New, tc.ikm, tc.salt)
		if err != nil {
			t.Fatalf("%s Go hkdf.Extract failed: %v", tc.name, err)
		}
		if hex.EncodeToString(prk) != tc.wantPrk {
			t.Fatalf("%s Go hkdf.Extract mismatch: got %s, want %s", tc.name, hex.EncodeToString(prk), tc.wantPrk)
		}
		okm, err := hkdf.Expand(sha256.New, prk, string(tc.info), tc.length)
		if err != nil {
			t.Fatalf("%s Go hkdf.Expand failed: %v", tc.name, err)
		}
		if hex.EncodeToString(okm) != tc.wantOkm {
			t.Fatalf("%s Go hkdf.Expand mismatch: got %s, want %s", tc.name, hex.EncodeToString(okm), tc.wantOkm)
		}
		key, err := hkdf.Key(sha256.New, tc.ikm, tc.salt, string(tc.info), tc.length)
		if err != nil || !bytes.Equal(key, okm) {
			t.Fatalf("%s Go hkdf.Key mismatch: %v", tc.name, err)
		}

		fmt.Fprintf(&sb, "    let salt%d = %s\n", idx, sheerBytesExpr(tc.salt))
		fmt.Fprintf(&sb, "    let ikm%d = %s\n", idx, sheerBytesExpr(tc.ikm))
		fmt.Fprintf(&sb, "    let info%d = %s\n", idx, sheerBytesExpr(tc.info))
		fmt.Fprintf(&sb, "    let prk%d = extractSha256(salt: salt%d, ikm: ikm%d)\n", idx, idx, idx)
		fmt.Fprintf(&sb, "    assert prk%d == %s\n", idx, sheerBytesExpr(prk))
		fmt.Fprintf(&sb, "    assert expandSha256(prk: prk%d, info: info%d, length: %d) == Ok(%s)\n", idx, idx, tc.length, sheerBytesExpr(okm))
		fmt.Fprintf(&sb, "    assert deriveSha256(salt: salt%d, ikm: ikm%d, info: info%d, length: %d) == Ok(%s)\n", idx, idx, idx, tc.length, sheerBytesExpr(okm))
	}

	sb.WriteString(`}

@test
fn testHkdfBoundariesZeroLenAndErrorsOracle() {
`)

	prk32 := make([]byte, 32)
	for i := range prk32 {
		prk32[i] = byte(i + 1)
	}
	prk64 := make([]byte, 64)
	for i := range prk64 {
		prk64[i] = byte(i + 65)
	}
	info := []byte("sheer-hkdf-info")

	// Zero-length output (Opus #11) and block-boundary lengths against Go crypto/hkdf.
	fmt.Fprintf(&sb, "    let prk32 = %s\n", sheerBytesExpr(prk32))
	fmt.Fprintf(&sb, "    let prk64 = %s\n", sheerBytesExpr(prk64))
	fmt.Fprintf(&sb, "    let info = %s\n", sheerBytesExpr(info))
	fmt.Fprintf(&sb, "    assert expandSha256(prk: prk32, info: info, length: 0) == Ok(Bytes.new())\n")
	fmt.Fprintf(&sb, "    assert expandSha256(prk: prk64, info: Bytes.new(), length: 0) == Ok(Bytes.new())\n")
	fmt.Fprintf(&sb, "    assert deriveSha256(salt: Bytes.new(), ikm: prk32, info: info, length: 0) == Ok(Bytes.new())\n")

	for _, n := range []int{1, 31, 32, 33, 64, 65} {
		out32, err := hkdf.Expand(sha256.New, prk32, string(info), n)
		if err != nil {
			t.Fatalf("Go hkdf.Expand(prk32, %d) failed: %v", n, err)
		}
		fmt.Fprintf(&sb, "    assert expandSha256(prk: prk32, info: info, length: %d) == Ok(%s)\n", n, sheerBytesExpr(out32))

		out64, err := hkdf.Expand(sha256.New, prk64, string(info), n)
		if err != nil {
			t.Fatalf("Go hkdf.Expand(prk64, %d) failed: %v", n, err)
		}
		fmt.Fprintf(&sb, "    assert expandSha256(prk: prk64, info: info, length: %d) == Ok(%s)\n", n, sheerBytesExpr(out64))
	}

	// Error rejections: short PRK (< 32, even when length == 0) and out-of-range length.
	fmt.Fprintf(&sb, "    let shortPrk31 = %s\n", sheerBytesExpr(prk32[:31]))
	sb.WriteString(`    assert expandSha256(prk: Bytes.new(), info: info, length: 32).isErr()
    assert expandSha256(prk: Bytes.new(), info: info, length: 0).isErr()
    assert expandSha256(prk: shortPrk31, info: info, length: 32).isErr()
    assert expandSha256(prk: shortPrk31, info: info, length: 0).isErr()
    assert expandSha256(prk: prk32, info: info, length: -1).isErr()
    assert expandSha256(prk: prk32, info: info, length: -100).isErr()
    assert expandSha256(prk: prk32, info: info, length: 8161).isErr()
    assert expandSha256(prk: prk32, info: info, length: 100000).isErr()
    assert deriveSha256(salt: Bytes.new(), ikm: prk32, info: info, length: -1).isErr()
    assert deriveSha256(salt: Bytes.new(), ikm: prk32, info: info, length: 8161).isErr()
}
`)

	prog := checkSingleTestProg(t, sb.String(), "domain", true)
	assertDiffTestProgram(t, prog, nil)

	// Codegen-only max RFC 5869 output boundary (length == 8160, 255 blocks).
	t.Run("MaxOutputLen8160_CodegenOnly", func(t *testing.T) {
		salt := []byte("sheer-max-salt")
		ikm := []byte("sheer-max-ikm-material")
		info := []byte("sheer-max-info")
		maxOkm, err := hkdf.Key(sha256.New, ikm, salt, string(info), 8160)
		if err != nil {
			t.Fatalf("Go hkdf.Key(8160) failed: %v", err)
		}
		okmDigest := sha256.Sum256(maxOkm)
		okmDigestHex := hex.EncodeToString(okmDigest[:])

		src := fmt.Sprintf(`module app.m3b_std_crypto_hkdf_max_test

import std.crypto.hkdf.{MAX_OUTPUT_LEN, deriveSha256, expandSha256, extractSha256}
import std.crypto.sha256.{hashHex}

@test
fn testHkdfMaxOutputLen8160() {
    let salt = %s.toBytes()
    let ikm = %s.toBytes()
    let info = %s.toBytes()
    let prk = extractSha256(salt: salt, ikm: ikm)
    match expandSha256(prk: prk, info: info, length: MAX_OUTPUT_LEN) {
        Ok(okm) => {
            assert okm.len() == 8160
            assert hashHex(okm) == %s
        },
        Err(_) => { assert false },
    }
    match deriveSha256(salt: salt, ikm: ikm, info: info, length: 8160) {
        Ok(okm2) => {
            assert okm2.len() == 8160
            assert hashHex(okm2) == %s
        },
        Err(_) => { assert false },
    }
}
`, sheerStringLit(string(salt)), sheerStringLit(string(ikm)), sheerStringLit(string(info)),
			sheerStringLit(okmDigestHex), sheerStringLit(okmDigestHex))

		cgProg := checkSingleTestProg(t, src, "domain", true)
		assertCodegenOnlyTestProgram(t, cgProg)
	})
}
