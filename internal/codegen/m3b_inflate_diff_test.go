package codegen_test

import (
	"bytes"
	"compress/flate"
	"compress/gzip"
	"compress/zlib"
	"encoding/binary"
	"fmt"
	"hash/adler32"
	"hash/crc32"
	"io"
	"strings"
	"testing"
	"time"
)

// deflateBitWriter packs RFC 1951 bitstreams: LSB-first for data elements and
// MSB-first for Huffman codes.
type deflateBitWriter struct {
	buf      []byte
	cur      byte
	bitCount uint
}

func (w *deflateBitWriter) writeBitsLSB(val uint32, n uint) {
	for i := uint(0); i < n; i++ {
		if (val>>i)&1 != 0 {
			w.cur |= 1 << w.bitCount
		}
		w.bitCount++
		if w.bitCount == 8 {
			w.buf = append(w.buf, w.cur)
			w.cur = 0
			w.bitCount = 0
		}
	}
}

func (w *deflateBitWriter) writeBitsMSB(val uint32, n uint) {
	for i := int(n) - 1; i >= 0; i-- {
		if (val>>uint(i))&1 != 0 {
			w.cur |= 1 << w.bitCount
		}
		w.bitCount++
		if w.bitCount == 8 {
			w.buf = append(w.buf, w.cur)
			w.cur = 0
			w.bitCount = 0
		}
	}
}

func (w *deflateBitWriter) alignByte() {
	if w.bitCount > 0 {
		w.buf = append(w.buf, w.cur)
		w.cur = 0
		w.bitCount = 0
	}
}

func (w *deflateBitWriter) bytes() []byte {
	out := append([]byte(nil), w.buf...)
	if w.bitCount > 0 {
		out = append(out, w.cur)
	}
	return out
}

// writeFixedLit writes an RFC 1951 §3.2.6 fixed Huffman lit/len symbol.
func (w *deflateBitWriter) writeFixedLit(sym uint32) {
	switch {
	case sym <= 143:
		w.writeBitsMSB(0x30+sym, 8)
	case sym <= 255:
		w.writeBitsMSB(0x190+(sym-144), 9)
	case sym <= 279:
		w.writeBitsMSB(sym-256, 7)
	case sym <= 287:
		w.writeBitsMSB(0xC0+(sym-280), 8)
	default:
		panic(fmt.Sprintf("invalid fixed lit symbol %d", sym))
	}
}

func flateCompress(t *testing.T, data []byte, level int) []byte {
	t.Helper()
	var buf bytes.Buffer
	w, err := flate.NewWriter(&buf, level)
	if err != nil {
		t.Fatalf("flate.NewWriter(level=%d): %v", level, err)
	}
	if _, err := w.Write(data); err != nil {
		t.Fatalf("flate.Write: %v", err)
	}
	if err := w.Close(); err != nil {
		t.Fatalf("flate.Close: %v", err)
	}
	return buf.Bytes()
}

func zlibCompress(t *testing.T, data []byte, level int) []byte {
	t.Helper()
	var buf bytes.Buffer
	w, err := zlib.NewWriterLevel(&buf, level)
	if err != nil {
		t.Fatalf("zlib.NewWriterLevel(level=%d): %v", level, err)
	}
	if _, err := w.Write(data); err != nil {
		t.Fatalf("zlib.Write: %v", err)
	}
	if err := w.Close(); err != nil {
		t.Fatalf("zlib.Close: %v", err)
	}
	return buf.Bytes()
}

func gzipCompressWithHeader(t *testing.T, data []byte, name, comment string, extra []byte, modTime time.Time) []byte {
	t.Helper()
	var buf bytes.Buffer
	w := gzip.NewWriter(&buf)
	w.Name = name
	w.Comment = comment
	w.Extra = extra
	w.ModTime = modTime
	if _, err := w.Write(data); err != nil {
		t.Fatalf("gzip.Write: %v", err)
	}
	if err := w.Close(); err != nil {
		t.Fatalf("gzip.Close: %v", err)
	}
	return buf.Bytes()
}

// buildGzipWithFHCRC builds a compliant RFC 1952 gzip member with FEXTRA, FNAME,
// FCOMMENT, and a computed FHCRC (low 16 bits of IEEE CRC-32 over the header).
func buildGzipWithFHCRC(t *testing.T, payload []byte, extra []byte, name, comment string) []byte {
	t.Helper()
	var hdr bytes.Buffer
	// ID1, ID2, CM=8, FLG = FHCRC(2)|FEXTRA(4)|FNAME(8)|FCOMMENT(16) = 30
	hdr.Write([]byte{0x1f, 0x8b, 0x08, 0x1e})
	// MTIME (4), XFL (1), OS (1)
	hdr.Write([]byte{0x01, 0x02, 0x03, 0x04, 0x00, 0x03})
	// FEXTRA
	var xlen [2]byte
	binary.LittleEndian.PutUint16(xlen[:], uint16(len(extra)))
	hdr.Write(xlen[:])
	hdr.Write(extra)
	// FNAME (NUL-terminated)
	hdr.WriteString(name)
	hdr.WriteByte(0)
	// FCOMMENT (NUL-terminated)
	hdr.WriteString(comment)
	hdr.WriteByte(0)
	// FHCRC = low 16 bits of CRC32(hdr)
	hdrCRC := uint16(crc32.ChecksumIEEE(hdr.Bytes()) & 0xffff)
	var crc16 [2]byte
	binary.LittleEndian.PutUint16(crc16[:], hdrCRC)

	var out bytes.Buffer
	out.Write(hdr.Bytes())
	out.Write(crc16[:])
	out.Write(flateCompress(t, payload, flate.DefaultCompression))
	var trailer [8]byte
	binary.LittleEndian.PutUint32(trailer[0:4], crc32.ChecksumIEEE(payload))
	binary.LittleEndian.PutUint32(trailer[4:8], uint32(len(payload)))
	out.Write(trailer[:])
	return out.Bytes()
}

// buildDynamicOnlyEOB builds a valid dynamic DEFLATE stream whose lit/len tree
// contains ONLY EOB symbol 256 with length 1 (testing single length-1 lit/len tree).
// If badBit is true, it emits the unused 1-bit code `1` instead of `0`.
func buildDynamicOnlyEOB(badBit bool) []byte {
	var bw2 deflateBitWriter
	bw2.writeBitsLSB(1, 1)  // BFINAL = 1
	bw2.writeBitsLSB(2, 2)  // BTYPE = 2
	bw2.writeBitsLSB(0, 5)  // HLIT = 257
	bw2.writeBitsLSB(0, 5)  // HDIST = 1
	bw2.writeBitsLSB(14, 4) // HCLEN = 18
	clLens2 := make([]uint32, 18)
	clLens2[1] = 2  // sym 17
	clLens2[2] = 2  // sym 18
	clLens2[3] = 2  // sym 0
	clLens2[17] = 2 // sym 1
	// Canonical order of len 2 symbols sorted by symbol value:
	// sym 0 -> 00, sym 1 -> 01, sym 17 -> 10, sym 18 -> 11
	for _, l := range clLens2 {
		bw2.writeBitsLSB(l, 3)
	}
	// 138 zeros + 118 zeros = 256 zeros
	bw2.writeBitsMSB(3, 2)   // sym 18
	bw2.writeBitsLSB(127, 7) // 138
	bw2.writeBitsMSB(3, 2)   // sym 18
	bw2.writeBitsLSB(107, 7) // 118
	// lit 256 = len 1
	bw2.writeBitsMSB(1, 2) // sym 1
	// dist 0 = len 0 (empty distance tree!)
	bw2.writeBitsMSB(0, 2) // sym 0
	// Block data: single length-1 lit tree has sym 256 = code 0; unused code is 1
	if badBit {
		bw2.writeBitsMSB(1, 1)
	} else {
		bw2.writeBitsMSB(0, 1)
	}
	return bw2.bytes()
}

// buildDynamicLiteralsEmptyDistTree builds a dynamic block with literals 'H','i'
// and an empty distance tree (HDIST=1, distLen[0]=0).
func buildDynamicLiteralsEmptyDistTree() []byte {
	var bw deflateBitWriter
	bw.writeBitsLSB(1, 1)  // BFINAL = 1
	bw.writeBitsLSB(2, 2)  // BTYPE = 2
	bw.writeBitsLSB(0, 5)  // HLIT = 257
	bw.writeBitsLSB(0, 5)  // HDIST = 1
	bw.writeBitsLSB(14, 4) // HCLEN = 18
	// Code-length symbols: sym 0 (idx 3), sym 1 (idx 17), sym 2 (idx 15), sym 18 (idx 2) -> all len 2
	// Canonical: sym 0=00, sym 1=01, sym 2=10, sym 18=11
	clLens := make([]uint32, 18)
	clLens[2] = 2  // sym 18
	clLens[3] = 2  // sym 0
	clLens[15] = 2 // sym 2
	clLens[17] = 2 // sym 1
	for _, l := range clLens {
		bw.writeBitsLSB(l, 3)
	}
	// Lit lengths: 'H'=72 (len 2), 'i'=105 (len 2), EOB=256 (len 1). Complete: 1/2 + 1/4 + 1/4 = 1.
	// 0..71 (72 zeros): sym 18, extra=61
	bw.writeBitsMSB(3, 2)
	bw.writeBitsLSB(61, 7)
	// 72 ('H'): len 2
	bw.writeBitsMSB(2, 2)
	// 73..104 (32 zeros): sym 18, extra=21
	bw.writeBitsMSB(3, 2)
	bw.writeBitsLSB(21, 7)
	// 105 ('i'): len 2
	bw.writeBitsMSB(2, 2)
	// 106..255 (150 zeros): 138 (extra=127) + 12 (extra=1)
	bw.writeBitsMSB(3, 2)
	bw.writeBitsLSB(127, 7)
	bw.writeBitsMSB(3, 2)
	bw.writeBitsLSB(1, 7)
	// 256 (EOB): len 1
	bw.writeBitsMSB(1, 2)
	// dist 0: len 0 (empty distance tree!)
	bw.writeBitsMSB(0, 2)
	// Lit tree codes: EOB(256)=0, 'H'(72)=10, 'i'(105)=11
	bw.writeBitsMSB(2, 2) // 'H'
	bw.writeBitsMSB(3, 2) // 'i'
	bw.writeBitsMSB(0, 1) // EOB
	return bw.bytes()
}

// buildDynamicSingleCodeDistTree builds a dynamic block emitting "AAAAA" using
// a single length-1 distance tree (dist 0 = code 0; if badDistBit, emits unused bit 1).
func buildDynamicSingleCodeDistTree(badDistBit bool) []byte {
	var bw deflateBitWriter
	bw.writeBitsLSB(1, 1)  // BFINAL = 1
	bw.writeBitsLSB(2, 2)  // BTYPE = 2
	bw.writeBitsLSB(2, 5)  // HLIT = 259 (up to sym 258 = length 4)
	bw.writeBitsLSB(0, 5)  // HDIST = 1
	bw.writeBitsLSB(14, 4) // HCLEN = 18
	clLens := make([]uint32, 18)
	clLens[2] = 2  // sym 18
	clLens[3] = 2  // sym 0
	clLens[15] = 2 // sym 2
	clLens[17] = 2 // sym 1
	for _, l := range clLens {
		bw.writeBitsLSB(l, 3)
	}
	// Lit lengths: 'A'=65 (len 1), 256 EOB (len 2), 258 len=4 (len 2) -> 1/2 + 1/4 + 1/4 = 1
	// 0..64 (65 zeros): sym 18, extra=54
	bw.writeBitsMSB(3, 2)
	bw.writeBitsLSB(54, 7)
	// 65 ('A'): len 1
	bw.writeBitsMSB(1, 2)
	// 66..255 (190 zeros): 138 (extra=127) + 52 (extra=41)
	bw.writeBitsMSB(3, 2)
	bw.writeBitsLSB(127, 7)
	bw.writeBitsMSB(3, 2)
	bw.writeBitsLSB(41, 7)
	// 256 (EOB): len 2
	bw.writeBitsMSB(2, 2)
	// 257: len 0
	bw.writeBitsMSB(0, 2)
	// 258 (length 4): len 2
	bw.writeBitsMSB(2, 2)
	// dist 0: len 1 (single length-1 distance tree!)
	bw.writeBitsMSB(1, 2)
	// Codes: 'A'=0, EOB=10, sym258=11; dist0=0
	bw.writeBitsMSB(0, 1) // 'A'
	bw.writeBitsMSB(3, 2) // length 4
	if badDistBit {
		bw.writeBitsMSB(1, 1) // unused dist code 1 -> Err!
	} else {
		bw.writeBitsMSB(0, 1) // dist 0 (distance 1)
	}
	bw.writeBitsMSB(2, 2) // EOB
	return bw.bytes()
}

// buildFixedBlockWithLen285 builds a hand-crafted fixed Huffman block emitting
// 'X' followed by symbol 285 (length 258, 0 extra bits) at distance 1 -> 259 'X's.
func buildFixedBlockWithLen285() []byte {
	var bw deflateBitWriter
	bw.writeBitsLSB(1, 1) // BFINAL = 1
	bw.writeBitsLSB(1, 2) // BTYPE = 1 (fixed)
	bw.writeFixedLit('X')
	bw.writeFixedLit(285) // length 258, 0 extra bits!
	bw.writeBitsMSB(0, 5) // dist symbol 0 -> distance 1, 0 extra bits
	bw.writeFixedLit(256) // EOB
	return bw.bytes()
}

func TestM3B_Inflate_Adler32AndCrc32_Oracle(t *testing.T) {
	allBytes := make([]byte, 256)
	for i := range allBytes {
		allBytes[i] = byte(i)
	}
	pattern2k := make([]byte, 2048)
	for i := range pattern2k {
		pattern2k[i] = byte((i*37 + 13) & 0xff)
	}
	// 6000 bytes of 0xFF exceeds Adler-32's 5552-byte NMAX wraparound threshold!
	ff6k := bytes.Repeat([]byte{0xff}, 6000)

	vectors := []struct {
		name string
		data []byte
	}{
		{"empty", nil},
		{"rfc_check", []byte("123456789")},
		{"zero_byte", []byte{0x00}},
		{"high_byte", []byte{0xff}},
		{"mid_byte", []byte{0x80}},
		{"abc", []byte("abc")},
		{"hello", []byte("hello world, sheer std.compress.inflate!")},
		{"all_256", allBytes},
		{"pattern_2k", pattern2k},
		{"ff_6k", ff6k},
	}

	// Verify standard check values directly in Go test setup.
	if got := adler32.Checksum([]byte("123456789")); got != 0x091E01DE {
		t.Fatalf("unexpected Go adler32 check value: 0x%x", got)
	}
	if got := crc32.ChecksumIEEE([]byte("123456789")); got != 0xCBF43926 {
		t.Fatalf("unexpected Go crc32 check value: 0x%x", got)
	}

	var sb strings.Builder
	sb.WriteString(`module app.m3b_std_compress_checksum_test

import std.compress.inflate.{DEFAULT_MAX_OUTPUT, HARD_MAX_OUTPUT, adler32, crc32}

fn mkBytes(xs: List<Int32>) -> Bytes {
    match Bytes.fromList(xs) {
        Ok(b) => { return b },
        Err(_) => {
            assert false
            return Bytes.new()
        },
    }
}

fn repeatByte(b: Int32, count: Int32) -> Bytes {
    let mut out = Bytes.new()
    let mut i: Int32 = 0
    while i < count {
        out.push(b)
        i += 1
    }
    return out
}

fn makePattern2k() -> Bytes {
    let mut out = Bytes.new()
    let mut i: Int32 = 0
    while i < 2048 {
        out.push((i * 37 + 13) % 256)
        i += 1
    }
    return out
}

@test
fn testAdler32AndCrc32Oracle() {
    assert DEFAULT_MAX_OUTPUT == 16777216
    assert HARD_MAX_OUTPUT == 67108864
    assert adler32(Bytes.new()) == 1
    assert crc32(Bytes.new()) == 0
    assert adler32("123456789".toBytes()) == 152961502
    assert crc32("123456789".toBytes()) == 3421780262
`)

	for _, v := range vectors {
		wantAdler := adler32.Checksum(v.data)
		wantCRC := crc32.ChecksumIEEE(v.data)
		var expr string
		switch v.name {
		case "pattern_2k":
			expr = "makePattern2k()"
		case "ff_6k":
			expr = "repeatByte(b: 255, count: 6000)"
		default:
			expr = sheerBytesExpr(v.data)
		}
		fmt.Fprintf(&sb, "    assert adler32(%s) == %d\n", expr, wantAdler)
		fmt.Fprintf(&sb, "    assert crc32(%s) == %d\n", expr, wantCRC)
	}
	sb.WriteString("}\n")

	prog := checkSingleTestProg(t, sb.String(), "domain", true)
	assertDiffTestProgram(t, prog, nil)
}

func TestM3B_Inflate_RawDeflate_OracleAndEdgeCases(t *testing.T) {
	allBytes := make([]byte, 256)
	for i := range allBytes {
		allBytes[i] = byte(i)
	}
	rleA := bytes.Repeat([]byte("A"), 4096)
	rleABC := bytes.Repeat([]byte("ABC"), 2000)
	mixed := make([]byte, 3000)
	for i := range mixed {
		if i%3 == 0 {
			mixed[i] = byte('a' + (i % 26))
		} else {
			mixed[i] = byte((i * 29) & 0xff)
		}
	}

	type rawCase struct {
		name       string
		compressed []byte
		expected   []byte
	}

	levels := []struct {
		name  string
		level int
	}{
		{"stored", flate.NoCompression},
		{"best_speed", flate.BestSpeed},
		{"default", flate.DefaultCompression},
		{"best_comp", flate.BestCompression},
		{"huffman_only", flate.HuffmanOnly},
	}

	payloads := []struct {
		name string
		data []byte
	}{
		{"empty", []byte{}},
		{"small", []byte("Hello, RFC 1951 DEFLATE from Sheer!")},
		{"all256", allBytes},
		{"rle_a_4096", rleA},
		{"rle_abc_6000", rleABC},
		{"mixed_3000", mixed},
	}

	var cases []rawCase
	for _, lv := range levels {
		for _, pl := range payloads {
			// Skip huge uncompressed stored literals in interpreter AST size; keep stored <= 300 bytes + empty.
			if lv.level == flate.NoCompression && len(pl.data) > 300 {
				continue
			}
			comp := flateCompress(t, pl.data, lv.level)
			cases = append(cases, rawCase{
				name:       lv.name + "_" + pl.name,
				compressed: comp,
				expected:   pl.data,
			})
		}
	}

	// Add hand-crafted RFC 1951 streams and verify EVERY ONE against Go flate.NewReader first!
	handCrafted := []rawCase{
		{
			name:       "fixed_len285_rle",
			compressed: buildFixedBlockWithLen285(),
			expected:   bytes.Repeat([]byte("X"), 259),
		},
		{
			name:       "dynamic_only_eob_single_len1_lit_tree",
			compressed: buildDynamicOnlyEOB(false),
			expected:   []byte{},
		},
		{
			name:       "dynamic_literals_empty_dist_tree",
			compressed: buildDynamicLiteralsEmptyDistTree(),
			expected:   []byte("Hi"),
		},
		{
			name:       "dynamic_single_len1_dist_tree",
			compressed: buildDynamicSingleCodeDistTree(false),
			expected:   []byte("AAAAA"),
		},
	}
	for _, hc := range handCrafted {
		r := flate.NewReader(bytes.NewReader(hc.compressed))
		got, err := io.ReadAll(r)
		_ = r.Close()
		if err != nil {
			t.Fatalf("Go flate.NewReader rejected hand-crafted case %s: %v", hc.name, err)
		}
		if !bytes.Equal(got, hc.expected) {
			t.Fatalf("Go flate.NewReader mismatch on %s: got %d bytes, want %d bytes", hc.name, len(got), len(hc.expected))
		}
		cases = append(cases, hc)
	}

	var sb strings.Builder
	sb.WriteString(`module app.m3b_std_compress_raw_test

import std.compress.inflate.{DEFAULT_MAX_OUTPUT, crc32, adler32, inflateRaw}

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
fn testInflateRawOracle() {
`)

	for i, tc := range cases {
		fmt.Fprintf(&sb, "    let c%d = %s\n", i, sheerBytesExpr(tc.compressed))
		fmt.Fprintf(&sb, "    match inflateRaw(data: c%d, maxOutput: DEFAULT_MAX_OUTPUT) {\n", i)
		fmt.Fprintf(&sb, "        Ok(out) => {\n")
		fmt.Fprintf(&sb, "            assert out.len() == %d\n", len(tc.expected))
		fmt.Fprintf(&sb, "            assert crc32(out) == %d\n", crc32.ChecksumIEEE(tc.expected))
		fmt.Fprintf(&sb, "            assert adler32(out) == %d\n", adler32.Checksum(tc.expected))
		if len(tc.expected) <= 64 {
			fmt.Fprintf(&sb, "            assert out == %s\n", sheerBytesExpr(tc.expected))
		}
		fmt.Fprintf(&sb, "        },\n")
		fmt.Fprintf(&sb, "        Err(_) => { assert false },\n")
		fmt.Fprintf(&sb, "    }\n")
	}

	// Verify exact maxOutput boundary on a non-empty stream and maxOutput=0 on empty stream!
	smallComp := flateCompress(t, []byte("ABCDEF"), flate.DefaultCompression)
	emptyComp := flateCompress(t, []byte{}, flate.DefaultCompression)
	fmt.Fprintf(&sb, "    assert inflateRaw(data: %s, maxOutput: 6) == Ok(\"ABCDEF\".toBytes())\n", sheerBytesExpr(smallComp))
	fmt.Fprintf(&sb, "    assert inflateRaw(data: %s, maxOutput: 5).isErr()\n", sheerBytesExpr(smallComp))
	fmt.Fprintf(&sb, "    assert inflateRaw(data: %s, maxOutput: 0) == Ok(Bytes.new())\n", sheerBytesExpr(emptyComp))
	sb.WriteString("}\n")

	prog := checkSingleTestProg(t, sb.String(), "domain", true)
	assertDiffTestProgram(t, prog, nil)
}

func TestM3B_Inflate_Zlib_OracleAndRejections(t *testing.T) {
	allBytes := make([]byte, 256)
	for i := range allBytes {
		allBytes[i] = byte(i)
	}
	rleZ := bytes.Repeat([]byte("Z"), 4096)
	// Multi-block ~16 KiB text+binary payload for cross-backend parity.
	multi16k := bytes.Repeat([]byte("The quick brown fox jumps over the lazy dog 0123456789!\n"), 300) // 16800 bytes

	validPayloads := []struct {
		name  string
		data  []byte
		level int
	}{
		{"empty_default", []byte{}, zlib.DefaultCompression},
		{"empty_stored", []byte{}, zlib.NoCompression},
		{"small_stored", []byte("stored zlib block!"), zlib.NoCompression},
		{"small_best", []byte("hello RFC 1950 zlib"), zlib.BestCompression},
		{"all256_fast", allBytes, zlib.BestSpeed},
		{"rle_4096", rleZ, zlib.DefaultCompression},
		{"multi_16k", multi16k, zlib.DefaultCompression},
	}

	// Build malformed zlib streams.
	goodSmall := zlibCompress(t, []byte("hello zlib"), zlib.DefaultCompression)
	badChecksum := append([]byte(nil), goodSmall...)
	badChecksum[1] ^= 0x01 // breaks (cmf*256+flg)%31 == 0

	badCM := append([]byte(nil), goodSmall...)
	badCM[0] = 0x79 // CM=9 instead of 8; pick FLG so checksum passes: (0x7900 + flg) % 31 == 0
	badCM[1] = byte((31 - (int(badCM[0])*256)%31) % 31)

	badCINFO := append([]byte(nil), goodSmall...)
	badCINFO[0] = 0x88 // CINFO=8 (>7), CM=8
	badCINFO[1] = byte((31 - (int(badCINFO[0])*256)%31) % 31)

	fdictSet := append([]byte(nil), goodSmall...)
	fdictSet[0] = 0x78
	// Need FDICT bit (0x20) set AND (0x78*256 + flg) % 31 == 0 -> 0x78BB: (30720+187)=30907, 30907%31=0!
	fdictSet[1] = 0xBB

	badAdler := append([]byte(nil), goodSmall...)
	badAdler[len(badAdler)-1] ^= 0x01

	truncTrailer := append([]byte(nil), goodSmall[:len(goodSmall)-1]...)
	trailingGarbage := append(append([]byte(nil), goodSmall...), 0x42)

	rejectZlib := [][]byte{
		{},
		{0x78, 0x9c, 0x03, 0x00, 0x00}, // too short (< 6)
		badChecksum,
		badCM,
		badCINFO,
		fdictSet,
		badAdler,
		truncTrailer,
		trailingGarbage,
	}

	var sb strings.Builder
	sb.WriteString(`module app.m3b_std_compress_zlib_test

import std.compress.inflate.{DEFAULT_MAX_OUTPUT, crc32, adler32, inflateZlib}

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
fn testInflateZlibOracleAndRejections() {
`)

	for i, pl := range validPayloads {
		comp := zlibCompress(t, pl.data, pl.level)
		// Verify against Go zlib.NewReader oracle.
		zr, err := zlib.NewReader(bytes.NewReader(comp))
		if err != nil {
			t.Fatalf("Go zlib.NewReader(%s): %v", pl.name, err)
		}
		got, err := io.ReadAll(zr)
		_ = zr.Close()
		if err != nil || !bytes.Equal(got, pl.data) {
			t.Fatalf("Go zlib oracle mismatch for %s: err=%v len=%d", pl.name, err, len(got))
		}
		fmt.Fprintf(&sb, "    match inflateZlib(data: %s, maxOutput: DEFAULT_MAX_OUTPUT) {\n", sheerBytesExpr(comp))
		fmt.Fprintf(&sb, "        Ok(out) => {\n")
		fmt.Fprintf(&sb, "            assert out.len() == %d\n", len(pl.data))
		fmt.Fprintf(&sb, "            assert crc32(out) == %d\n", crc32.ChecksumIEEE(pl.data))
		fmt.Fprintf(&sb, "            assert adler32(out) == %d\n", adler32.Checksum(pl.data))
		fmt.Fprintf(&sb, "        },\n")
		fmt.Fprintf(&sb, "        Err(_) => { assert false },\n")
		fmt.Fprintf(&sb, "    }\n")
		_ = i
	}

	for _, bad := range rejectZlib {
		fmt.Fprintf(&sb, "    assert inflateZlib(data: %s, maxOutput: DEFAULT_MAX_OUTPUT).isErr()\n", sheerBytesExpr(bad))
	}
	sb.WriteString("}\n")

	prog := checkSingleTestProg(t, sb.String(), "domain", true)
	assertDiffTestProgram(t, prog, nil)

	// Codegen-only ~64 KiB zlib stress vector.
	t.Run("Zlib64KiB_CodegenOnly", func(t *testing.T) {
		data64k := make([]byte, 65536)
		for i := range data64k {
			data64k[i] = byte((i*17 + (i >> 6)) & 0xff)
		}
		comp64k := zlibCompress(t, data64k, zlib.DefaultCompression)
		src := fmt.Sprintf(`module app.m3b_std_compress_zlib_64k_test

import std.compress.inflate.{DEFAULT_MAX_OUTPUT, crc32, adler32, inflateZlib}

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
fn testZlib64KiBCodegen() {
    let z = %s
    match inflateZlib(data: z, maxOutput: DEFAULT_MAX_OUTPUT) {
        Ok(out) => {
            assert out.len() == 65536
            assert crc32(out) == %d
            assert adler32(out) == %d
        },
        Err(_) => { assert false },
    }
}
`, sheerBytesExpr(comp64k), crc32.ChecksumIEEE(data64k), adler32.Checksum(data64k))
		prog64 := checkSingleTestProg(t, src, "domain", true)
		assertCodegenOnlyTestProgram(t, prog64)
	})
}

func TestM3B_Inflate_Gzip_OracleMultiMemberAndRejections(t *testing.T) {
	p1 := []byte("First gzip member payload!")
	p2 := []byte{}
	p3 := bytes.Repeat([]byte("SheerGzip-"), 120)
	mod := time.Unix(1700000000, 0).UTC()

	gzEmpty := gzipCompressWithHeader(t, p2, "", "", nil, time.Time{})
	gzFullHdr := gzipCompressWithHeader(t, p1, "report.txt", "audit comment", []byte{0xAA, 0xBB, 0xCC, 0xDD}, mod)
	gzRle := gzipCompressWithHeader(t, p3, "", "", nil, time.Time{})

	// Multi-member gzip: 2 members and 3 members (including an empty middle member).
	multi2 := append(append([]byte(nil), gzFullHdr...), gzRle...)
	multi3 := append(append(append([]byte(nil), gzFullHdr...), gzEmpty...), gzRle...)

	// Hand-crafted FHCRC valid & corrupted!
	fhcrcPayload := []byte("Header CRC verified payload 12345")
	gzValidFHCRC := buildGzipWithFHCRC(t, fhcrcPayload, []byte{1, 2, 3}, "fhcrc.bin", "with header crc")
	// Verify valid FHCRC against Go gzip.NewReader!
	{
		gr, err := gzip.NewReader(bytes.NewReader(gzValidFHCRC))
		if err != nil {
			t.Fatalf("Go gzip.NewReader rejected valid FHCRC: %v", err)
		}
		got, err := io.ReadAll(gr)
		_ = gr.Close()
		if err != nil || !bytes.Equal(got, fhcrcPayload) {
			t.Fatalf("Go gzip FHCRC mismatch: err=%v got=%q", err, string(got))
		}
	}
	// Verify multi3 against Go gzip.NewReader!
	{
		gr, err := gzip.NewReader(bytes.NewReader(multi3))
		if err != nil {
			t.Fatalf("Go gzip.NewReader rejected multi3: %v", err)
		}
		got, err := io.ReadAll(gr)
		_ = gr.Close()
		wantMulti3 := append(append([]byte(nil), p1...), p3...)
		if err != nil || !bytes.Equal(got, wantMulti3) {
			t.Fatalf("Go gzip multi3 mismatch: err=%v len=%d want=%d", err, len(got), len(wantMulti3))
		}
	}

	// Corrupt FHCRC: locate the 2 FHCRC bytes right after FCOMMENT's NUL!
	// Header layout: 10 + 2(xlen) + 3(extra) + len("fhcrc.bin")+1 + len("with header crc")+1 = 15 + 10 + 16 = 41
	gzBadFHCRC := append([]byte(nil), gzValidFHCRC...)
	gzBadFHCRC[41] ^= 0x01
	if _, err := gzip.NewReader(bytes.NewReader(gzBadFHCRC)); err == nil {
		t.Fatalf("expected Go gzip.NewReader to reject corrupted FHCRC")
	}

	// Other malformed gzip streams.
	badMagic := append([]byte(nil), gzEmpty...)
	badMagic[1] = 0x8c

	badCM := append([]byte(nil), gzEmpty...)
	badCM[2] = 0x09

	reservedFlg := append([]byte(nil), gzEmpty...)
	reservedFlg[3] |= 0x20 // bit 5 is reserved

	badCRC := append([]byte(nil), gzFullHdr...)
	badCRC[len(badCRC)-8] ^= 0x01

	badISIZE := append([]byte(nil), gzFullHdr...)
	badISIZE[len(badISIZE)-1] ^= 0x01

	truncTrailer := append([]byte(nil), gzFullHdr[:len(gzFullHdr)-2]...)
	trailingShortGarbage := append(append([]byte(nil), gzEmpty...), 0x00, 0x01, 0x02)
	trailingLongGarbage := append(append([]byte(nil), gzEmpty...), bytes.Repeat([]byte{0x99}, 24)...)

	// Unterminated FNAME (FLG=8, no NUL byte)
	untermFNAME := append([]byte{0x1f, 0x8b, 0x08, 0x08, 0, 0, 0, 0, 0, 3}, bytes.Repeat([]byte{'a'}, 20)...)
	// Unterminated FCOMMENT (FLG=16, no NUL byte)
	untermFCOMMENT := append([]byte{0x1f, 0x8b, 0x08, 0x10, 0, 0, 0, 0, 0, 3}, bytes.Repeat([]byte{'b'}, 20)...)
	// Truncated FEXTRA (FLG=4, xlen=500)
	truncFEXTRA := append([]byte{0x1f, 0x8b, 0x08, 0x04, 0, 0, 0, 0, 0, 3, 0xf4, 0x01}, bytes.Repeat([]byte{0}, 10)...)

	validGzip := []struct {
		name string
		gz   []byte
		want []byte
	}{
		{"empty", gzEmpty, []byte{}},
		{"full_hdr", gzFullHdr, p1},
		{"multi2", multi2, append(append([]byte(nil), p1...), p3...)},
		{"multi3", multi3, append(append([]byte(nil), p1...), p3...)},
		{"valid_fhcrc", gzValidFHCRC, fhcrcPayload},
	}

	rejectGzip := [][]byte{
		{},
		{0x1f, 0x8b, 0x08, 0x00}, // too short (< 18)
		badMagic,
		badCM,
		reservedFlg,
		gzBadFHCRC,
		badCRC,
		badISIZE,
		truncTrailer,
		trailingShortGarbage,
		trailingLongGarbage,
		untermFNAME,
		untermFCOMMENT,
		truncFEXTRA,
	}

	var sb strings.Builder
	sb.WriteString(`module app.m3b_std_compress_gzip_test

import std.compress.inflate.{DEFAULT_MAX_OUTPUT, crc32, inflateGzip}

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
fn testInflateGzipOracleMultiMemberAndRejections() {
`)

	for _, tc := range validGzip {
		fmt.Fprintf(&sb, "    match inflateGzip(data: %s, maxOutput: DEFAULT_MAX_OUTPUT) {\n", sheerBytesExpr(tc.gz))
		fmt.Fprintf(&sb, "        Ok(out) => {\n")
		fmt.Fprintf(&sb, "            assert out.len() == %d\n", len(tc.want))
		fmt.Fprintf(&sb, "            assert crc32(out) == %d\n", crc32.ChecksumIEEE(tc.want))
		fmt.Fprintf(&sb, "        },\n")
		fmt.Fprintf(&sb, "        Err(_) => { assert false },\n")
		fmt.Fprintf(&sb, "    }\n")
	}

	// Multi-member budget enforcement: multi2 output is len(p1)+len(p3), cap at len(p1)+10 -> Err!
	fmt.Fprintf(&sb, "    assert inflateGzip(data: %s, maxOutput: %d).isErr()\n", sheerBytesExpr(multi2), len(p1)+10)

	for _, bad := range rejectGzip {
		fmt.Fprintf(&sb, "    assert inflateGzip(data: %s, maxOutput: DEFAULT_MAX_OUTPUT).isErr()\n", sheerBytesExpr(bad))
	}
	sb.WriteString("}\n")

	prog := checkSingleTestProg(t, sb.String(), "domain", true)
	assertDiffTestProgram(t, prog, nil)
}

func TestM3B_Inflate_BombCapAndMalformedDeflate(t *testing.T) {
	// 100 KB of zeros compresses to ~120 bytes!
	bombPlain := make([]byte, 102400)
	bombRaw := flateCompress(t, bombPlain, flate.BestCompression)
	bombZlib := zlibCompress(t, bombPlain, zlib.BestCompression)
	bombGzip := gzipCompressWithHeader(t, bombPlain, "", "", nil, time.Time{})

	// Valid small raw stream + 1 trailing byte (Opus #9 strict trailing-byte rejection).
	validRaw := flateCompress(t, []byte("ok"), flate.DefaultCompression)
	rawWithTrailing := append(append([]byte(nil), validRaw...), 0x00)

	// Hand-crafted malformed raw DEFLATE bitstreams:
	var malformed [][]byte

	// 1. Empty input
	malformed = append(malformed, []byte{})

	// 2. BTYPE == 3
	{
		var bw deflateBitWriter
		bw.writeBitsLSB(1, 1) // BFINAL=1
		bw.writeBitsLSB(3, 2) // BTYPE=3 (invalid!)
		malformed = append(malformed, bw.bytes())
	}

	// 3. Stored block LEN != ~NLEN
	malformed = append(malformed, []byte{0x01, 0x02, 0x00, 0x00, 0x00, 'a', 'b'})

	// 4. Stored block truncated payload (LEN=5, NLEN=0xFFFA, only 2 bytes follow)
	malformed = append(malformed, []byte{0x01, 0x05, 0x00, 0xfa, 0xff, 'a', 'b'})

	// 5. Dynamic block HLIT > 286 (hlitRaw = 30 -> HLIT = 287)
	{
		var bw deflateBitWriter
		bw.writeBitsLSB(1, 1)
		bw.writeBitsLSB(2, 2)
		bw.writeBitsLSB(30, 5) // HLIT = 287 > 286!
		bw.writeBitsLSB(0, 5)
		bw.writeBitsLSB(0, 4)
		malformed = append(malformed, bw.bytes())
	}

	// 6. Dynamic block HDIST > 30 (hdistRaw = 30 -> HDIST = 31)
	{
		var bw deflateBitWriter
		bw.writeBitsLSB(1, 1)
		bw.writeBitsLSB(2, 2)
		bw.writeBitsLSB(0, 5)  // HLIT = 257
		bw.writeBitsLSB(30, 5) // HDIST = 31 > 30!
		bw.writeBitsLSB(0, 4)
		malformed = append(malformed, bw.bytes())
	}

	// 7. Dynamic block repeat code 16 with no previous length (at index 0)
	{
		var bw deflateBitWriter
		bw.writeBitsLSB(1, 1)
		bw.writeBitsLSB(2, 2)
		bw.writeBitsLSB(0, 5) // HLIT = 257
		bw.writeBitsLSB(0, 5) // HDIST = 1
		bw.writeBitsLSB(0, 4) // HCLEN = 4 (order: 16, 17, 18, 0)
		// Give sym 16 len=1 (single length-1 clTree! sym 16 = code 0)
		bw.writeBitsLSB(1, 3) // sym 16
		bw.writeBitsLSB(0, 3) // sym 17
		bw.writeBitsLSB(0, 3) // sym 18
		bw.writeBitsLSB(0, 3) // sym 0
		bw.writeBitsMSB(0, 1) // emit sym 16 at index 0 -> Err!
		bw.writeBitsLSB(0, 2)
		malformed = append(malformed, bw.bytes())
	}

	// 8. Dynamic block repeat code 18 exceeding HLIT + HDIST (258)
	{
		var bw deflateBitWriter
		bw.writeBitsLSB(1, 1)
		bw.writeBitsLSB(2, 2)
		bw.writeBitsLSB(0, 5) // HLIT = 257
		bw.writeBitsLSB(0, 5) // HDIST = 1 (total = 258)
		bw.writeBitsLSB(0, 4) // HCLEN = 4
		bw.writeBitsLSB(0, 3) // sym 16
		bw.writeBitsLSB(0, 3) // sym 17
		bw.writeBitsLSB(1, 3) // sym 18 = len 1 (code 0)
		bw.writeBitsLSB(0, 3) // sym 0
		// 138 + 138 = 276 > 258!
		bw.writeBitsMSB(0, 1)
		bw.writeBitsLSB(127, 7)
		bw.writeBitsMSB(0, 1)
		bw.writeBitsLSB(127, 7)
		malformed = append(malformed, bw.bytes())
	}

	// 9. Dynamic block with EOB symbol 256 length == 0
	{
		var bw deflateBitWriter
		bw.writeBitsLSB(1, 1)
		bw.writeBitsLSB(2, 2)
		bw.writeBitsLSB(0, 5)  // HLIT = 257
		bw.writeBitsLSB(0, 5)  // HDIST = 1 (total = 258)
		bw.writeBitsLSB(14, 4) // HCLEN = 18
		clLens := make([]uint32, 18)
		clLens[2] = 2  // sym 18
		clLens[3] = 2  // sym 0
		clLens[15] = 2 // sym 2
		clLens[17] = 2 // sym 1
		for _, l := range clLens {
			bw.writeBitsLSB(l, 3)
		}
		// Give lit 0 len 1, lit 1 len 1, lit 2..256 len 0 (EOB=0!), dist 0 len 0
		bw.writeBitsMSB(1, 2)   // sym 1 -> lit 0 = 1
		bw.writeBitsMSB(1, 2)   // sym 1 -> lit 1 = 1
		bw.writeBitsMSB(3, 2)   // sym 18
		bw.writeBitsLSB(127, 7) // 138 zeros
		bw.writeBitsMSB(3, 2)   // sym 18
		bw.writeBitsLSB(107, 7) // 118 zeros (total 2 + 138 + 118 = 258; EOB=0!)
		malformed = append(malformed, bw.bytes())
	}

	// 10. Oversubscribed code-length Huffman tree (3 symbols of length 1!)
	{
		var bw deflateBitWriter
		bw.writeBitsLSB(1, 1)
		bw.writeBitsLSB(2, 2)
		bw.writeBitsLSB(0, 5)
		bw.writeBitsLSB(0, 5)
		bw.writeBitsLSB(0, 4) // HCLEN = 4
		bw.writeBitsLSB(1, 3) // sym 16 len=1
		bw.writeBitsLSB(1, 3) // sym 17 len=1
		bw.writeBitsLSB(1, 3) // sym 18 len=1 -> oversubscribed!
		bw.writeBitsLSB(0, 3)
		malformed = append(malformed, bw.bytes())
	}

	// 11. Incomplete code-length Huffman tree (1 symbol of length 2 -> NOT single length-1!)
	{
		var bw deflateBitWriter
		bw.writeBitsLSB(1, 1)
		bw.writeBitsLSB(2, 2)
		bw.writeBitsLSB(0, 5)
		bw.writeBitsLSB(0, 5)
		bw.writeBitsLSB(0, 4) // HCLEN = 4
		bw.writeBitsLSB(2, 3) // sym 16 len=2 (incomplete!)
		bw.writeBitsLSB(0, 3)
		bw.writeBitsLSB(0, 3)
		bw.writeBitsLSB(0, 3)
		malformed = append(malformed, bw.bytes())
	}

	// 12. Unused code bit `1` in single length-1 lit/len tree
	malformed = append(malformed, buildDynamicOnlyEOB(true))

	// 13. Unused code bit `1` in single length-1 dist tree
	malformed = append(malformed, buildDynamicSingleCodeDistTree(true))

	// 14. Unused code bit `1` in single length-1 code-length tree
	{
		var bw deflateBitWriter
		bw.writeBitsLSB(1, 1)
		bw.writeBitsLSB(2, 2)
		bw.writeBitsLSB(0, 5)
		bw.writeBitsLSB(0, 5)
		bw.writeBitsLSB(0, 4) // HCLEN = 4
		bw.writeBitsLSB(0, 3)
		bw.writeBitsLSB(0, 3)
		bw.writeBitsLSB(1, 3) // sym 18 = len 1 (code 0; unused = 1)
		bw.writeBitsLSB(0, 3)
		bw.writeBitsMSB(1, 1) // emit unused bit 1 -> Err!
		malformed = append(malformed, bw.bytes())
	}

	// 15. Empty distance tree used when a length/distance symbol is decoded
	{
		var bw deflateBitWriter
		bw.writeBitsLSB(1, 1)
		bw.writeBitsLSB(2, 2)
		bw.writeBitsLSB(1, 5)  // HLIT = 258 (includes sym 257 = length 3)
		bw.writeBitsLSB(0, 5)  // HDIST = 1
		bw.writeBitsLSB(14, 4) // HCLEN = 18
		clLens := make([]uint32, 18)
		clLens[2] = 2  // sym 18
		clLens[3] = 2  // sym 0
		clLens[15] = 2 // sym 2
		clLens[17] = 2 // sym 1
		for _, l := range clLens {
			bw.writeBitsLSB(l, 3)
		}
		// Lit 'A'=65 (len 1), EOB=256 (len 2), sym 257=len3 (len 2); dist 0 = 0 (empty!)
		bw.writeBitsMSB(3, 2)
		bw.writeBitsLSB(54, 7) // 65 zeros
		bw.writeBitsMSB(1, 2)  // 'A' = len 1
		bw.writeBitsMSB(3, 2)
		bw.writeBitsLSB(127, 7) // 138 zeros
		bw.writeBitsMSB(3, 2)
		bw.writeBitsLSB(41, 7) // 52 zeros
		bw.writeBitsMSB(2, 2)  // 256 = len 2
		bw.writeBitsMSB(2, 2)  // 257 = len 2
		bw.writeBitsMSB(0, 2)  // dist 0 = 0 (empty dist tree!)
		bw.writeBitsMSB(0, 1)  // 'A'
		bw.writeBitsMSB(3, 2)  // sym 257 -> tries to decode from empty dist tree!
		bw.writeBitsMSB(2, 2)  // EOB
		malformed = append(malformed, bw.bytes())
	}

	// 16. Fixed block: invalid back-reference distance > out.len()
	{
		var bw deflateBitWriter
		bw.writeBitsLSB(1, 1) // BFINAL=1
		bw.writeBitsLSB(1, 2) // BTYPE=1 (fixed)
		bw.writeFixedLit('A')
		bw.writeFixedLit(257) // length 3
		bw.writeBitsMSB(1, 5) // dist symbol 1 -> distance 2 > out.len() == 1!
		bw.writeFixedLit(256)
		malformed = append(malformed, bw.bytes())
	}

	// 17. Fixed block: invalid lit/len symbol 286
	{
		var bw deflateBitWriter
		bw.writeBitsLSB(1, 1)
		bw.writeBitsLSB(1, 2)
		bw.writeFixedLit(286)
		bw.writeFixedLit(256)
		malformed = append(malformed, bw.bytes())
	}

	// 18. Fixed block: invalid lit/len symbol 287
	{
		var bw deflateBitWriter
		bw.writeBitsLSB(1, 1)
		bw.writeBitsLSB(1, 2)
		bw.writeFixedLit(287)
		bw.writeFixedLit(256)
		malformed = append(malformed, bw.bytes())
	}

	// 19. Fixed block: invalid distance symbol 30
	{
		var bw deflateBitWriter
		bw.writeBitsLSB(1, 1)
		bw.writeBitsLSB(1, 2)
		bw.writeFixedLit('A')
		bw.writeFixedLit(257)  // length 3
		bw.writeBitsMSB(30, 5) // invalid dist symbol 30!
		bw.writeFixedLit(256)
		malformed = append(malformed, bw.bytes())
	}

	// 20. Fixed block: invalid distance symbol 31
	{
		var bw deflateBitWriter
		bw.writeBitsLSB(1, 1)
		bw.writeBitsLSB(1, 2)
		bw.writeFixedLit('A')
		bw.writeFixedLit(257)  // length 3
		bw.writeBitsMSB(31, 5) // invalid dist symbol 31!
		bw.writeFixedLit(256)
		malformed = append(malformed, bw.bytes())
	}

	// 21. Truncated stream (missing EOB)
	{
		var bw deflateBitWriter
		bw.writeBitsLSB(1, 1)
		bw.writeBitsLSB(1, 2)
		bw.writeFixedLit('A')
		malformed = append(malformed, bw.bytes())
	}

	// Sanity-check that Go flate.NewReader ALSO rejects every malformed stream!
	for idx, bad := range malformed {
		r := flate.NewReader(bytes.NewReader(bad))
		_, err := io.ReadAll(r)
		_ = r.Close()
		if err == nil {
			t.Fatalf("expected Go flate.NewReader to reject malformed stream #%d (%x)", idx+1, bad)
		}
	}

	var sb strings.Builder
	sb.WriteString(`module app.m3b_std_compress_bomb_malformed_test

import std.compress.inflate.{DEFAULT_MAX_OUTPUT, HARD_MAX_OUTPUT, inflateRaw, inflateZlib, inflateGzip}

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
fn testBombCapAndMalformedDeflate() {
`)

	// Bomb cap protection across raw, zlib, and gzip (cross-backend!)
	fmt.Fprintf(&sb, "    let bombRaw = %s\n", sheerBytesExpr(bombRaw))
	fmt.Fprintf(&sb, "    let bombZlib = %s\n", sheerBytesExpr(bombZlib))
	fmt.Fprintf(&sb, "    let bombGzip = %s\n", sheerBytesExpr(bombGzip))
	sb.WriteString(`    assert inflateRaw(data: bombRaw, maxOutput: 1024).isErr()
    assert inflateZlib(data: bombZlib, maxOutput: 1024).isErr()
    assert inflateGzip(data: bombGzip, maxOutput: 1024).isErr()
    assert inflateRaw(data: bombRaw, maxOutput: -1).isErr()
    assert inflateRaw(data: bombRaw, maxOutput: HARD_MAX_OUTPUT + 1).isErr()
    assert inflateZlib(data: bombZlib, maxOutput: -1).isErr()
    assert inflateZlib(data: bombZlib, maxOutput: HARD_MAX_OUTPUT + 1).isErr()
    assert inflateGzip(data: bombGzip, maxOutput: -1).isErr()
    assert inflateGzip(data: bombGzip, maxOutput: HARD_MAX_OUTPUT + 1).isErr()
`)

	// Strict trailing bytes rejection on inflateRaw (Opus #9)
	fmt.Fprintf(&sb, "    assert inflateRaw(data: %s, maxOutput: DEFAULT_MAX_OUTPUT).isErr()\n", sheerBytesExpr(rawWithTrailing))

	// Malformed DEFLATE streams
	for _, bad := range malformed {
		fmt.Fprintf(&sb, "    assert inflateRaw(data: %s, maxOutput: DEFAULT_MAX_OUTPUT).isErr()\n", sheerBytesExpr(bad))
	}
	sb.WriteString("}\n")

	prog := checkSingleTestProg(t, sb.String(), "domain", true)
	assertDiffTestProgram(t, prog, nil)

	// Codegen-only: inflate full 100 KB bomb when maxOutput == 102400 succeeds!
	t.Run("Bomb100KB_Allowed_CodegenOnly", func(t *testing.T) {
		src := fmt.Sprintf(`module app.m3b_std_compress_bomb_ok_codegen_test

import std.compress.inflate.{inflateRaw, inflateZlib, inflateGzip}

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
fn testBomb100KBAllowedWhenBudgetSufficient() {
    let bombRaw = %s
    let bombZlib = %s
    let bombGzip = %s
    match inflateRaw(data: bombRaw, maxOutput: 102400) {
        Ok(out) => { assert out.len() == 102400 },
        Err(_) => { assert false },
    }
    match inflateZlib(data: bombZlib, maxOutput: 102400) {
        Ok(out) => { assert out.len() == 102400 },
        Err(_) => { assert false },
    }
    match inflateGzip(data: bombGzip, maxOutput: 102400) {
        Ok(out) => { assert out.len() == 102400 },
        Err(_) => { assert false },
    }
    assert inflateRaw(data: bombRaw, maxOutput: 102399).isErr()
    assert inflateZlib(data: bombZlib, maxOutput: 102399).isErr()
    assert inflateGzip(data: bombGzip, maxOutput: 102399).isErr()
}
`, sheerBytesExpr(bombRaw), sheerBytesExpr(bombZlib), sheerBytesExpr(bombGzip))
		progOk := checkSingleTestProg(t, src, "domain", true)
		assertCodegenOnlyTestProgram(t, progOk)
	})
}
