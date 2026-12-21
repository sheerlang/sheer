package verify

import (
	"bytes"
	"encoding/binary"
	"math"

	"github.com/sheerlang/sheer/internal/interp"
)

const (
	canonicalStateMagic   byte = 0xFD
	canonicalStateVersion byte = 0x01

	canonicalNaNBits uint64 = 0x7ff8000000000000

	tagNil         byte = 0x00
	tagUnit        byte = 0x01
	tagBool        byte = 0x02
	tagInt32       byte = 0x03
	tagInt64       byte = 0x04
	tagFloat64     byte = 0x05
	tagString      byte = 0x06
	tagBytes       byte = 0x07
	tagRange       byte = 0x08
	tagList        byte = 0x09
	tagSet         byte = 0x0A
	tagMap         byte = 0x0B
	tagStruct      byte = 0x0C
	tagEnum        byte = 0x0D
	tagTypeWrapper byte = 0x0E
	tagActorHandle byte = 0x0F
	tagOther       byte = 0xFF
)

// EncodeCanonicalState encodes an actor's constructor parameters and current state
// into a deterministic, collision-free, length-prefixed binary state key.
//
// Float64 rule (P1-11):
//   - All NaN bit patterns collapse to canonical NaN 0x7ff8000000000000.
//   - All non-NaN values use exact math.Float64bits(f), keeping -0.0 and +0.0 distinct.
func EncodeCanonicalState(ctorParams, state []interp.NamedField) string {
	var buf bytes.Buffer
	buf.WriteByte(canonicalStateMagic)
	buf.WriteByte(canonicalStateVersion)
	encodeNamedFields(&buf, ctorParams)
	encodeNamedFields(&buf, state)
	return buf.String()
}

// EncodeCanonicalValue encodes a single interp.Value into a deterministic binary key.
func EncodeCanonicalValue(v interp.Value) string {
	var buf bytes.Buffer
	encodeValue(&buf, v)
	return buf.String()
}

func encodeNamedFields(buf *bytes.Buffer, fields []interp.NamedField) {
	writeUint32(buf, uint32(len(fields)))
	for _, f := range fields {
		writeLenString(buf, f.Name)
		encodeValue(buf, f.Val)
	}
}

func encodeValue(buf *bytes.Buffer, v interp.Value) {
	if v == nil {
		buf.WriteByte(tagNil)
		return
	}
	switch val := v.(type) {
	case interp.UnitVal:
		buf.WriteByte(tagUnit)

	case interp.BoolVal:
		buf.WriteByte(tagBool)
		if val {
			buf.WriteByte(1)
		} else {
			buf.WriteByte(0)
		}

	case interp.Int32Val:
		buf.WriteByte(tagInt32)
		writeUint32(buf, uint32(val))

	case interp.Int64Val:
		buf.WriteByte(tagInt64)
		writeUint64(buf, uint64(val))

	case interp.Float64Val:
		buf.WriteByte(tagFloat64)
		f := float64(val)
		var bits uint64
		if math.IsNaN(f) {
			bits = canonicalNaNBits
		} else {
			bits = math.Float64bits(f)
		}
		writeUint64(buf, bits)

	case interp.StringVal:
		buf.WriteByte(tagString)
		writeLenString(buf, string(val))

	case *interp.BytesVal:
		buf.WriteByte(tagBytes)
		if val == nil {
			writeUint32(buf, 0)
			return
		}
		writeUint32(buf, uint32(len(val.Data)))
		buf.Write(val.Data)

	case *interp.RangeVal:
		buf.WriteByte(tagRange)
		if val == nil {
			buf.WriteByte(0)
			writeUint64(buf, 0)
			writeUint64(buf, 0)
			return
		}
		if val.IsInt64 {
			buf.WriteByte(1)
		} else {
			buf.WriteByte(0)
		}
		writeUint64(buf, uint64(val.Start))
		writeUint64(buf, uint64(val.End))

	case *interp.ListVal:
		buf.WriteByte(tagList)
		if val == nil {
			writeUint32(buf, 0)
			return
		}
		writeUint32(buf, uint32(len(val.Elems)))
		for _, elem := range val.Elems {
			encodeValue(buf, elem)
		}

	case *interp.SetVal:
		buf.WriteByte(tagSet)
		if val == nil {
			writeUint32(buf, 0)
			return
		}
		writeUint32(buf, uint32(len(val.Elems)))
		for _, elem := range val.Elems {
			encodeValue(buf, elem)
		}

	case *interp.MapVal:
		buf.WriteByte(tagMap)
		if val == nil {
			writeUint32(buf, 0)
			return
		}
		writeUint32(buf, uint32(len(val.Entries)))
		for _, entry := range val.Entries {
			encodeValue(buf, entry.Key)
			encodeValue(buf, entry.Val)
		}

	case *interp.StructVal:
		buf.WriteByte(tagStruct)
		if val == nil {
			writeLenString(buf, "")
			writeLenString(buf, "")
			writeUint32(buf, 0)
			return
		}
		writeLenString(buf, val.Module)
		writeLenString(buf, val.Name)
		encodeNamedFields(buf, val.Fields)

	case *interp.EnumVal:
		buf.WriteByte(tagEnum)
		if val == nil {
			writeLenString(buf, "")
			writeLenString(buf, "")
			writeLenString(buf, "")
			writeUint32(buf, 0)
			return
		}
		writeLenString(buf, val.Module)
		writeLenString(buf, val.EnumName)
		writeLenString(buf, val.Variant)
		writeUint32(buf, uint32(len(val.Payload)))
		for _, p := range val.Payload {
			encodeValue(buf, p)
		}

	case *interp.WrappedVal:
		buf.WriteByte(tagTypeWrapper)
		if val == nil {
			writeLenString(buf, "")
			writeLenString(buf, "")
			buf.WriteByte(tagNil)
			return
		}
		writeLenString(buf, val.Module)
		writeLenString(buf, val.TypeName)
		encodeValue(buf, val.Inner)

	case *interp.ActorHandle:
		buf.WriteByte(tagActorHandle)
		if val == nil {
			writeLenString(buf, "")
			writeLenString(buf, "")
			writeUint32(buf, 0)
			writeUint32(buf, 0)
			return
		}
		writeLenString(buf, val.Module)
		writeLenString(buf, val.Name)
		encodeNamedFields(buf, val.CtorParams)
		encodeNamedFields(buf, val.State)

	default:
		buf.WriteByte(tagOther)
		writeLenString(buf, val.String())
	}
}

func writeUint32(buf *bytes.Buffer, n uint32) {
	var b [4]byte
	binary.BigEndian.PutUint32(b[:], n)
	buf.Write(b[:])
}

func writeUint64(buf *bytes.Buffer, n uint64) {
	var b [8]byte
	binary.BigEndian.PutUint64(b[:], n)
	buf.Write(b[:])
}

func writeLenString(buf *bytes.Buffer, s string) {
	writeUint32(buf, uint32(len(s)))
	buf.WriteString(s)
}
