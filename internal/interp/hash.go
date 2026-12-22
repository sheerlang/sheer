package interp

import (
	"crypto/rand"
	"encoding/binary"
	"math"
	"math/bits"
)

const canonicalNaNBits uint64 = 0x7FF8000000000000

var (
	interpHashK0 uint64
	interpHashK1 uint64
)

func init() {
	var seed [16]byte
	_, _ = rand.Read(seed[:])
	interpHashK0 = binary.LittleEndian.Uint64(seed[0:8])
	interpHashK1 = binary.LittleEndian.Uint64(seed[8:16])
}

// interpHasher implements streaming SipHash-2-4 seeded per-process via crypto/rand.
type interpHasher struct {
	v0       uint64
	v1       uint64
	v2       uint64
	v3       uint64
	buf      [8]byte
	bufLen   int
	totalLen uint64
}

func newInterpHasher() interpHasher {
	return interpHasher{
		v0: 0x736f6d6570736575 ^ interpHashK0,
		v1: 0x646f72616e646f6d ^ interpHashK1,
		v2: 0x6c7967656e657261 ^ interpHashK0,
		v3: 0x7465646279746573 ^ interpHashK1,
	}
}

func (h *interpHasher) sipRound() {
	h.v0 += h.v1
	h.v1 = bits.RotateLeft64(h.v1, 13)
	h.v1 ^= h.v0
	h.v0 = bits.RotateLeft64(h.v0, 32)
	h.v2 += h.v3
	h.v3 = bits.RotateLeft64(h.v3, 16)
	h.v3 ^= h.v2
	h.v0 += h.v3
	h.v3 = bits.RotateLeft64(h.v3, 21)
	h.v3 ^= h.v0
	h.v2 += h.v1
	h.v1 = bits.RotateLeft64(h.v1, 17)
	h.v1 ^= h.v2
	h.v2 = bits.RotateLeft64(h.v2, 32)
}

func (h *interpHasher) absorbBlock(m uint64) {
	h.v3 ^= m
	h.sipRound()
	h.sipRound()
	h.v0 ^= m
}

func (h *interpHasher) writeByte(b byte) {
	h.totalLen++
	h.buf[h.bufLen] = b
	h.bufLen++
	if h.bufLen == 8 {
		h.absorbBlock(binary.LittleEndian.Uint64(h.buf[:]))
		h.bufLen = 0
	}
}

func (h *interpHasher) writeRawBytes(p []byte) {
	h.totalLen += uint64(len(p))
	if h.bufLen > 0 {
		n := copy(h.buf[h.bufLen:], p)
		h.bufLen += n
		p = p[n:]
		if h.bufLen == 8 {
			h.absorbBlock(binary.LittleEndian.Uint64(h.buf[:]))
			h.bufLen = 0
		}
	}
	for len(p) >= 8 {
		h.absorbBlock(binary.LittleEndian.Uint64(p[:8]))
		p = p[8:]
	}
	if len(p) > 0 {
		h.bufLen = copy(h.buf[:], p)
	}
}

func (h *interpHasher) writeUint64(u uint64) {
	var tmp [8]byte
	binary.LittleEndian.PutUint64(tmp[:], u)
	h.writeRawBytes(tmp[:])
}

func (h *interpHasher) writeBytes(p []byte) {
	h.writeUint64(uint64(len(p)))
	h.writeRawBytes(p)
}

func (h *interpHasher) writeString(s string) {
	h.writeUint64(uint64(len(s)))
	if len(s) == 0 {
		return
	}
	// Avoid allocation for short strings by chunking through a small stack buffer.
	var tmp [64]byte
	for len(s) > 0 {
		n := copy(tmp[:], s)
		h.writeRawBytes(tmp[:n])
		s = s[n:]
	}
}

func (h *interpHasher) sum64() uint64 {
	b := h.totalLen << 56
	for i := 0; i < h.bufLen; i++ {
		b |= uint64(h.buf[i]) << (uint(i) * 8)
	}
	h.absorbBlock(b)
	h.v2 ^= 0xff
	h.sipRound()
	h.sipRound()
	h.sipRound()
	h.sipRound()
	return h.v0 ^ h.v1 ^ h.v2 ^ h.v3
}

// hashValueRoot computes the per-process seeded SipHash-2-4 digest of v,
// consistent with EqualValues(a, b).
func hashValueRoot(v Value) uint64 {
	h := newInterpHasher()
	hashValue(&h, v)
	return h.sum64()
}

// hashValue feeds a domain-tagged structural representation of v into h.
// It is guaranteed that EqualValues(a, b) => hashValueRoot(a) == hashValueRoot(b).
func hashValue(h *interpHasher, v Value) {
	if v == nil {
		h.writeByte(0)
		return
	}
	switch x := v.(type) {
	case UnitVal:
		h.writeByte(1)
	case BoolVal:
		h.writeByte(2)
		if x {
			h.writeByte(1)
		} else {
			h.writeByte(0)
		}
	case Int32Val:
		h.writeByte(3)
		h.writeUint64(uint64(int64(x)))
	case Int64Val:
		h.writeByte(4)
		h.writeUint64(uint64(x))
	case Float64Val:
		h.writeByte(5)
		f := float64(x)
		switch {
		case f == 0:
			// Normalize -0.0 and +0.0 to the same hash so EqualValues(-0.0, +0.0) holds.
			h.writeUint64(0)
		case math.IsNaN(f):
			h.writeUint64(canonicalNaNBits)
		default:
			h.writeUint64(math.Float64bits(f))
		}
	case StringVal:
		h.writeByte(6)
		h.writeString(string(x))
	case *BytesVal:
		h.writeByte(7)
		if x == nil {
			h.writeByte(0)
			return
		}
		h.writeByte(1)
		h.writeBytes(x.view())
	case *RangeVal:
		h.writeByte(8)
		if x == nil {
			h.writeByte(0)
			return
		}
		h.writeByte(1)
		h.writeUint64(uint64(x.Start))
		h.writeUint64(uint64(x.End))
		if x.IsInt64 {
			h.writeByte(1)
		} else {
			h.writeByte(0)
		}
	case *ListVal:
		h.writeByte(9)
		elems := x.view()
		h.writeUint64(uint64(len(elems)))
		for _, el := range elems {
			hashValue(h, el)
		}
	case *MapVal:
		h.writeByte(10)
		var entries []MapEntry
		if x != nil {
			entries = x.Entries
		}
		h.writeUint64(uint64(len(entries)))
		for _, e := range entries {
			hashValue(h, e.Key)
			hashValue(h, e.Val)
		}
	case *SetVal:
		h.writeByte(11)
		var elems []Value
		if x != nil {
			elems = x.Elems
		}
		h.writeUint64(uint64(len(elems)))
		for _, el := range elems {
			hashValue(h, el)
		}
	case *StructVal:
		h.writeByte(12)
		if x == nil {
			h.writeByte(0)
			return
		}
		h.writeByte(1)
		h.writeString(x.Module)
		h.writeString(x.Name)
		h.writeUint64(uint64(len(x.Fields)))
		for _, f := range x.Fields {
			h.writeString(f.Name)
			hashValue(h, f.Val)
		}
	case *EnumVal:
		h.writeByte(13)
		if x == nil {
			h.writeByte(0)
			return
		}
		h.writeByte(1)
		h.writeString(x.Module)
		h.writeString(x.EnumName)
		h.writeString(x.Variant)
		h.writeUint64(uint64(len(x.Payload)))
		for _, p := range x.Payload {
			hashValue(h, p)
		}
	case *WrappedVal:
		h.writeByte(14)
		if x == nil {
			h.writeByte(0)
			return
		}
		h.writeByte(1)
		h.writeString(x.Module)
		h.writeString(x.TypeName)
		hashValue(h, x.Inner)
	default:
		h.writeByte(255)
	}
}
