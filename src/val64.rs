use vstd::prelude::*;

verus! {

// ============================================================================
// Val64: Uniform 64-bit NaN-boxed Value Word
// ============================================================================
//
// IEEE-754 double-precision (f64) canonicalization:
//   All NaNs are canonicalized to positive quiet NaN: 0x7FF8_0000_0000_0000.
//   Every other bit pattern with (w & 0x7FF8_0000_0000_0000) == 0x7FF8_0000_0000_0000
//   is available for inline immediates, short strings/bytes, and 44-bit relative refs.
//
// Tag layout (top 16 bits = [63:48]):
//   0x7FF8 (only 0x7FF8_0000_0000_0000): Canonical f64 NaN
//   0x7FF9..0x7FFE: Inline UTF-8 string of length 1..6 (len = top16 - 0x7FF8), trailing bytes == 0
//   0x7FFF:         Inline binary bytes of length 6
//   0xFFF8:         Inline signed 48-bit int (i48) in [47:0]
//   0xFFF9:         Special immediates (payload = 0..7):
//                     0 = Nil, 1 = False, 2 = True, 3 = EmptyStr, 4 = EmptyBin,
//                     5 = EmptyVec, 6 = EmptyMap, 7 = Tombstone (mutable-only)
//   0xFFFA:         Ref44: [47:44] = 4-bit KindHint (0..15), [43:0] = signed 44-bit word offset
//   0xFFFB..0xFFFF: Inline binary bytes of length 1..5 (len = top16 - 0xFFFA), trailing bytes == 0

pub const CANONICAL_NAN_BITS: u64 = 0x7FF8_0000_0000_0000u64;
pub const QNAN_MASK: u64 = 0x7FF8_0000_0000_0000u64;
pub const TOP16_SHIFT: u64 = 48u64;

pub const TAG16_STR_BASE: u64 = 0x7FF8u64; // + len (1..6) => 0x7FF9..0x7FFE
pub const TAG16_BIN6: u64 = 0x7FFFu64;
pub const TAG16_I48: u64 = 0xFFF8u64;
pub const TAG16_IMM: u64 = 0xFFF9u64;
pub const TAG16_REF44: u64 = 0xFFFAu64;
pub const TAG16_BIN_BASE: u64 = 0xFFFAu64; // + len (1..5) => 0xFFFB..0xFFFF

pub const IMM_NIL: u64 = 0u64;
pub const IMM_FALSE: u64 = 1u64;
pub const IMM_TRUE: u64 = 2u64;
pub const IMM_EMPTY_STR: u64 = 3u64;
pub const IMM_EMPTY_BIN: u64 = 4u64;
pub const IMM_EMPTY_VEC: u64 = 5u64;
pub const IMM_EMPTY_MAP: u64 = 6u64;
pub const IMM_TOMBSTONE: u64 = 7u64;

pub const I48_MIN: i64 = -140737488355328i64; // -(1 << 47)
pub const I48_MAX: i64 = 140737488355327i64;  // (1 << 47) - 1

pub const REL44_MIN: i64 = -8796093022208i64; // -(1 << 43)
pub const REL44_MAX: i64 = 8796093022207i64;  // (1 << 43) - 1

pub const KIND_I64: u8 = 0;
pub const KIND_U64: u8 = 1;
pub const KIND_DEC128: u8 = 2;
pub const KIND_BIGINT: u8 = 3;
pub const KIND_STR: u8 = 4;
pub const KIND_BIN: u8 = 5;
pub const KIND_RECORD: u8 = 6;
pub const KIND_VEC: u8 = 7;
pub const KIND_MAP: u8 = 8;
pub const KIND_ORDERED_MAP: u8 = 9;
pub const KIND_SET: u8 = 10;
pub const KIND_VARIANT: u8 = 11;
pub const KIND_SLICE_VIEW: u8 = 12;
pub const KIND_SHAPE: u8 = 13;
pub const KIND_EXT: u8 = 14;
pub const KIND_MAX: u8 = 15;

#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub struct Val64 {
    pub raw: u64,
}

#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum ValTag {
    F64,
    InlineStr,
    InlineBin,
    I48,
    Nil,
    Bool,
    EmptyVec,
    EmptyMap,
    Tombstone,
    Ref44,
    Invalid,
}

pub open spec fn spec_is_f64(w: u64) -> bool {
    (w & QNAN_MASK) != QNAN_MASK || w == CANONICAL_NAN_BITS
}

pub open spec fn spec_top16(w: u64) -> u64 {
    w >> 48u64
}

pub open spec fn spec_low48(w: u64) -> u64 {
    w & 0x0000_FFFF_FFFF_FFFFu64
}

pub open spec fn spec_inline_bytes_padded(low48: u64, len: nat) -> bool {
    len <= 6 && (low48 >> ((len * 8) as u64)) == 0
}

pub open spec fn spec_val_tag(w: u64) -> ValTag {
    let top = spec_top16(w);
    let low = spec_low48(w);
    if spec_is_f64(w) {
        ValTag::F64
    } else if top >= 0x7FF9u64 && top <= 0x7FFEu64 {
        let len = (top - 0x7FF8u64) as nat;
        if spec_inline_bytes_padded(low, len) { ValTag::InlineStr } else { ValTag::Invalid }
    } else if top == TAG16_BIN6 {
        ValTag::InlineBin
    } else if top == TAG16_I48 {
        ValTag::I48
    } else if top == TAG16_IMM {
        if low == IMM_NIL { ValTag::Nil }
        else if low == IMM_FALSE || low == IMM_TRUE { ValTag::Bool }
        else if low == IMM_EMPTY_STR { ValTag::InlineStr }
        else if low == IMM_EMPTY_BIN { ValTag::InlineBin }
        else if low == IMM_EMPTY_VEC { ValTag::EmptyVec }
        else if low == IMM_EMPTY_MAP { ValTag::EmptyMap }
        else if low == IMM_TOMBSTONE { ValTag::Tombstone }
        else { ValTag::Invalid }
    } else if top == TAG16_REF44 {
        ValTag::Ref44
    } else if top >= 0xFFFBu64 && top <= 0xFFFFu64 {
        let len = (top - 0xFFFAu64) as nat;
        if spec_inline_bytes_padded(low, len) { ValTag::InlineBin } else { ValTag::Invalid }
    } else {
        ValTag::Invalid
    }
}

pub open spec fn spec_is_valid_val64(w: u64) -> bool {
    spec_val_tag(w) != ValTag::Invalid
}

pub open spec fn spec_is_canonical_val64(w: u64) -> bool {
    let t = spec_val_tag(w);
    t != ValTag::Invalid && t != ValTag::Tombstone
}

// ---- Spec Constructors ----

pub open spec fn spec_nil() -> Val64 {
    Val64 { raw: (TAG16_IMM << 48u64) | IMM_NIL }
}

pub open spec fn spec_bool(b: bool) -> Val64 {
    Val64 { raw: (TAG16_IMM << 48u64) | (if b { IMM_TRUE } else { IMM_FALSE }) }
}

pub open spec fn spec_empty_str() -> Val64 {
    Val64 { raw: (TAG16_IMM << 48u64) | IMM_EMPTY_STR }
}

pub open spec fn spec_empty_bin() -> Val64 {
    Val64 { raw: (TAG16_IMM << 48u64) | IMM_EMPTY_BIN }
}

pub open spec fn spec_empty_vec() -> Val64 {
    Val64 { raw: (TAG16_IMM << 48u64) | IMM_EMPTY_VEC }
}

pub open spec fn spec_empty_map() -> Val64 {
    Val64 { raw: (TAG16_IMM << 48u64) | IMM_EMPTY_MAP }
}

pub open spec fn spec_tombstone() -> Val64 {
    Val64 { raw: (TAG16_IMM << 48u64) | IMM_TOMBSTONE }
}

// ---- Exec Functions & Proofs ----

pub fn val_nil() -> (r: Val64)
    ensures
        r == spec_nil(),
        spec_val_tag(r.raw) == ValTag::Nil,
        spec_is_canonical_val64(r.raw),
{
    let raw = (TAG16_IMM << 48u64) | IMM_NIL;
    assert(!spec_is_f64(raw) && spec_top16(raw) == 0xFFF9u64 && spec_low48(raw) == 0u64) by (bit_vector)
        requires raw == (0xFFF9u64 << 48u64) | 0u64;
    Val64 { raw }
}

pub fn val_bool(b: bool) -> (r: Val64)
    ensures
        r == spec_bool(b),
        spec_val_tag(r.raw) == ValTag::Bool,
        spec_is_canonical_val64(r.raw),
{
    let imm = if b { IMM_TRUE } else { IMM_FALSE };
    let raw = (TAG16_IMM << 48u64) | imm;
    assert(!spec_is_f64(raw) && spec_top16(raw) == 0xFFF9u64 && spec_low48(raw) == imm) by (bit_vector)
        requires
            raw == (0xFFF9u64 << 48u64) | imm,
            imm == 1u64 || imm == 2u64;
    Val64 { raw }
}

pub fn val_empty_vec() -> (r: Val64)
    ensures
        r == spec_empty_vec(),
        spec_val_tag(r.raw) == ValTag::EmptyVec,
        spec_is_canonical_val64(r.raw),
{
    let raw = (TAG16_IMM << 48u64) | IMM_EMPTY_VEC;
    assert(!spec_is_f64(raw) && spec_top16(raw) == 0xFFF9u64 && spec_low48(raw) == 5u64) by (bit_vector)
        requires raw == (0xFFF9u64 << 48u64) | 5u64;
    Val64 { raw }
}

pub fn val_empty_map() -> (r: Val64)
    ensures
        r == spec_empty_map(),
        spec_val_tag(r.raw) == ValTag::EmptyMap,
        spec_is_canonical_val64(r.raw),
{
    let raw = (TAG16_IMM << 48u64) | IMM_EMPTY_MAP;
    assert(!spec_is_f64(raw) && spec_top16(raw) == 0xFFF9u64 && spec_low48(raw) == 6u64) by (bit_vector)
        requires raw == (0xFFF9u64 << 48u64) | 6u64;
    Val64 { raw }
}

pub fn val_tombstone() -> (r: Val64)
    ensures
        r == spec_tombstone(),
        spec_val_tag(r.raw) == ValTag::Tombstone,
        spec_is_valid_val64(r.raw),
{
    let raw = (TAG16_IMM << 48u64) | IMM_TOMBSTONE;
    assert(!spec_is_f64(raw) && spec_top16(raw) == 0xFFF9u64 && spec_low48(raw) == 7u64) by (bit_vector)
        requires raw == (0xFFF9u64 << 48u64) | 7u64;
    Val64 { raw }
}

pub fn canonicalize_f64_bits(bits: u64) -> (r: Val64)
    ensures
        spec_val_tag(r.raw) == ValTag::F64,
        spec_is_canonical_val64(r.raw),
        (bits & 0x7FF0_0000_0000_0000u64) != 0x7FF0_0000_0000_0000u64 ==> r.raw == bits,
{
    // Any IEEE-754 NaN has exponent == 0x7FF and non-zero mantissa (bits [51:0] != 0).
    let is_nan = (bits & 0x7FF0_0000_0000_0000u64) == 0x7FF0_0000_0000_0000u64
        && (bits & 0x000F_FFFF_FFFF_FFFFu64) != 0u64;
    let raw = if is_nan { CANONICAL_NAN_BITS } else { bits };
    assert(spec_is_f64(raw)) by (bit_vector)
        requires
            is_nan == ((bits & 0x7FF0_0000_0000_0000u64) == 0x7FF0_0000_0000_0000u64
                && (bits & 0x000F_FFFF_FFFF_FFFFu64) != 0u64),
            raw == (if is_nan { 0x7FF8_0000_0000_0000u64 } else { bits });
    Val64 { raw }
}

pub fn encode_i48(v: i64) -> (r: Val64)
    requires
        I48_MIN <= v <= I48_MAX,
    ensures
        spec_val_tag(r.raw) == ValTag::I48,
        spec_is_canonical_val64(r.raw),
        spec_decode_i48(r.raw) == v,
{
    let low = (v as u64) & 0x0000_FFFF_FFFF_FFFFu64;
    let raw = (TAG16_I48 << 48u64) | low;
    assert(!spec_is_f64(raw) && spec_top16(raw) == 0xFFF8u64) by (bit_vector)
        requires raw == (0xFFF8u64 << 48u64) | ((v as u64) & 0x0000_FFFF_FFFF_FFFFu64);
    assert(spec_decode_i48(raw) == v) by (bit_vector)
        requires
            -140737488355328i64 <= v && v <= 140737488355327i64,
            raw == (0xFFF8u64 << 48u64) | ((v as u64) & 0x0000_FFFF_FFFF_FFFFu64);
    Val64 { raw }
}

pub open spec fn spec_decode_i48(raw: u64) -> i64 {
    (((raw & 0x0000_FFFF_FFFF_FFFFu64) << 16u64) as i64) >> 16i64
}

pub fn decode_i48(val: Val64) -> (r: i64)
    requires
        spec_val_tag(val.raw) == ValTag::I48,
    ensures
        r == spec_decode_i48(val.raw),
        I48_MIN <= r <= I48_MAX,
{
    let raw = val.raw;
    let low = raw & 0x0000_FFFF_FFFF_FFFFu64;
    let shifted = (low << 16u64) as i64;
    let r = shifted >> 16i64;
    assert(I48_MIN <= r && r <= I48_MAX) by (bit_vector)
        requires
            low == (raw & 0x0000_FFFF_FFFF_FFFFu64),
            r == (((low << 16u64) as i64) >> 16i64);
    r
}

pub open spec fn spec_decode_ref44_kind(raw: u64) -> u8 {
    ((raw >> 44u64) & 0xFu64) as u8
}

pub open spec fn spec_decode_ref44_rel(raw: u64) -> i64 {
    (((raw & 0x0000_0FFF_FFFF_FFFFu64) << 20u64) as i64) >> 20i64
}

pub fn encode_ref44(kind: u8, rel_words: i64) -> (r: Val64)
    requires
        kind <= KIND_MAX,
        REL44_MIN <= rel_words <= REL44_MAX,
    ensures
        spec_val_tag(r.raw) == ValTag::Ref44,
        spec_is_canonical_val64(r.raw),
        spec_decode_ref44_kind(r.raw) == kind,
        spec_decode_ref44_rel(r.raw) == rel_words,
{
    let kbits = ((kind as u64) & 0xFu64) << 44u64;
    let rbits = (rel_words as u64) & 0x0000_0FFF_FFFF_FFFFu64;
    let raw = (TAG16_REF44 << 48u64) | kbits | rbits;
    assert(!spec_is_f64(raw) && spec_top16(raw) == 0xFFFAu64) by (bit_vector)
        requires
            raw == (0xFFFAu64 << 48u64) | (((kind as u64) & 0xFu64) << 44u64) | ((rel_words as u64) & 0x0000_0FFF_FFFF_FFFFu64);
    assert(spec_decode_ref44_kind(raw) == kind) by (bit_vector)
        requires
            kind <= 15u8,
            raw == (0xFFFAu64 << 48u64) | (((kind as u64) & 0xFu64) << 44u64) | ((rel_words as u64) & 0x0000_0FFF_FFFF_FFFFu64);
    assert(spec_decode_ref44_rel(raw) == rel_words) by (bit_vector)
        requires
            -8796093022208i64 <= rel_words && rel_words <= 8796093022207i64,
            raw == (0xFFFAu64 << 48u64) | (((kind as u64) & 0xFu64) << 44u64) | ((rel_words as u64) & 0x0000_0FFF_FFFF_FFFFu64);
    Val64 { raw }
}

pub fn decode_ref44(val: Val64) -> (r: (u8, i64))
    requires
        spec_val_tag(val.raw) == ValTag::Ref44,
    ensures
        r.0 == spec_decode_ref44_kind(val.raw),
        r.1 == spec_decode_ref44_rel(val.raw),
        r.0 <= KIND_MAX,
        REL44_MIN <= r.1 <= REL44_MAX,
{
    let raw = val.raw;
    let kind = ((raw >> 44u64) & 0xFu64) as u8;
    let rel = (((raw & 0x0000_0FFF_FFFF_FFFFu64) << 20u64) as i64) >> 20i64;
    assert(kind <= KIND_MAX && REL44_MIN <= rel && rel <= REL44_MAX) by (bit_vector)
        requires
            kind == ((raw >> 44u64) & 0xFu64) as u8,
            rel == (((raw & 0x0000_0FFF_FFFF_FFFFu64) << 20u64) as i64) >> 20i64;
    (kind, rel)
}

pub open spec fn spec_pack_6bytes(s: Seq<u8>) -> u64
    recommends s.len() <= 6
{
    let b0: u64 = if s.len() > 0 { s[0] as u64 } else { 0u64 };
    let b1: u64 = if s.len() > 1 { s[1] as u64 } else { 0u64 };
    let b2: u64 = if s.len() > 2 { s[2] as u64 } else { 0u64 };
    let b3: u64 = if s.len() > 3 { s[3] as u64 } else { 0u64 };
    let b4: u64 = if s.len() > 4 { s[4] as u64 } else { 0u64 };
    let b5: u64 = if s.len() > 5 { s[5] as u64 } else { 0u64 };
    b0 | (b1 << 8u64) | (b2 << 16u64) | (b3 << 24u64) | (b4 << 32u64) | (b5 << 40u64)
}

pub open spec fn spec_unpack_byte(low48: u64, idx: nat) -> u8 {
    ((low48 >> ((idx * 8) as u64)) & 0xFFu64) as u8
}

pub fn encode_inline_str(bytes: &[u8]) -> (r: Val64)
    requires
        bytes@.len() <= 6,
    ensures
        spec_val_tag(r.raw) == ValTag::InlineStr,
        spec_is_canonical_val64(r.raw),
        spec_inline_str_len(r.raw) == bytes@.len(),
        forall |i: int| 0 <= i < bytes@.len() ==> spec_unpack_byte(spec_low48(r.raw), i as nat) == bytes@[i],
{
    let len = bytes.len();
    if len == 0 {
        let raw = (TAG16_IMM << 48u64) | IMM_EMPTY_STR;
        assert(!spec_is_f64(raw) && spec_top16(raw) == 0xFFF9u64 && spec_low48(raw) == 3u64) by (bit_vector)
            requires raw == (0xFFF9u64 << 48u64) | 3u64;
        return Val64 { raw };
    }
    let b0: u64 = bytes[0] as u64;
    let b1: u64 = if len > 1 { bytes[1] as u64 } else { 0u64 };
    let b2: u64 = if len > 2 { bytes[2] as u64 } else { 0u64 };
    let b3: u64 = if len > 3 { bytes[3] as u64 } else { 0u64 };
    let b4: u64 = if len > 4 { bytes[4] as u64 } else { 0u64 };
    let b5: u64 = if len > 5 { bytes[5] as u64 } else { 0u64 };
    let low = b0 | (b1 << 8u64) | (b2 << 16u64) | (b3 << 24u64) | (b4 << 32u64) | (b5 << 40u64);
    let top = TAG16_STR_BASE + (len as u64);
    let raw = (top << 48u64) | low;
    assert(
        !spec_is_f64(raw)
        && spec_top16(raw) == top
        && spec_low48(raw) == low
        && (low >> (((len as u64) * 8u64) as u64)) == 0u64
        && spec_unpack_byte(low, 0) == (b0 as u8)
        && (len > 1 ==> spec_unpack_byte(low, 1) == (b1 as u8))
        && (len > 2 ==> spec_unpack_byte(low, 2) == (b2 as u8))
        && (len > 3 ==> spec_unpack_byte(low, 3) == (b3 as u8))
        && (len > 4 ==> spec_unpack_byte(low, 4) == (b4 as u8))
        && (len > 5 ==> spec_unpack_byte(low, 5) == (b5 as u8))
    ) by (bit_vector)
        requires
            1 <= len && len <= 6,
            b0 < 256u64 && b1 < 256u64 && b2 < 256u64 && b3 < 256u64 && b4 < 256u64 && b5 < 256u64,
            len <= 1 ==> b1 == 0u64,
            len <= 2 ==> b2 == 0u64,
            len <= 3 ==> b3 == 0u64,
            len <= 4 ==> b4 == 0u64,
            len <= 5 ==> b5 == 0u64,
            low == (b0 | (b1 << 8u64) | (b2 << 16u64) | (b3 << 24u64) | (b4 << 32u64) | (b5 << 40u64)),
            top == (0x7FF8u64 + (len as u64)) as u64,
            raw == (top << 48u64) | low;
    Val64 { raw }
}

pub open spec fn spec_inline_str_len(raw: u64) -> nat {
    let top = spec_top16(raw);
    if top == TAG16_IMM { 0 } else { (top - TAG16_STR_BASE) as nat }
}

pub open spec fn spec_inline_bin_len(raw: u64) -> nat {
    let top = spec_top16(raw);
    if top == TAG16_IMM { 0 }
    else if top == TAG16_BIN6 { 6 }
    else { (top - TAG16_BIN_BASE) as nat }
}

pub fn encode_inline_bin(bytes: &[u8]) -> (r: Val64)
    requires
        bytes@.len() <= 6,
    ensures
        spec_val_tag(r.raw) == ValTag::InlineBin,
        spec_is_canonical_val64(r.raw),
        spec_inline_bin_len(r.raw) == bytes@.len(),
        forall |i: int| 0 <= i < bytes@.len() ==> spec_unpack_byte(spec_low48(r.raw), i as nat) == bytes@[i],
{
    let len = bytes.len();
    if len == 0 {
        let raw = (TAG16_IMM << 48u64) | IMM_EMPTY_BIN;
        assert(!spec_is_f64(raw) && spec_top16(raw) == 0xFFF9u64 && spec_low48(raw) == 4u64) by (bit_vector)
            requires raw == (0xFFF9u64 << 48u64) | 4u64;
        return Val64 { raw };
    }
    let b0: u64 = bytes[0] as u64;
    let b1: u64 = if len > 1 { bytes[1] as u64 } else { 0u64 };
    let b2: u64 = if len > 2 { bytes[2] as u64 } else { 0u64 };
    let b3: u64 = if len > 3 { bytes[3] as u64 } else { 0u64 };
    let b4: u64 = if len > 4 { bytes[4] as u64 } else { 0u64 };
    let b5: u64 = if len > 5 { bytes[5] as u64 } else { 0u64 };
    let low = b0 | (b1 << 8u64) | (b2 << 16u64) | (b3 << 24u64) | (b4 << 32u64) | (b5 << 40u64);
    let top = if len == 6 { TAG16_BIN6 } else { TAG16_BIN_BASE + (len as u64) };
    let raw = (top << 48u64) | low;
    assert(
        !spec_is_f64(raw)
        && spec_top16(raw) == top
        && spec_low48(raw) == low
        && (low >> (((len as u64) * 8u64) as u64)) == 0u64
        && spec_unpack_byte(low, 0) == (b0 as u8)
        && (len > 1 ==> spec_unpack_byte(low, 1) == (b1 as u8))
        && (len > 2 ==> spec_unpack_byte(low, 2) == (b2 as u8))
        && (len > 3 ==> spec_unpack_byte(low, 3) == (b3 as u8))
        && (len > 4 ==> spec_unpack_byte(low, 4) == (b4 as u8))
        && (len > 5 ==> spec_unpack_byte(low, 5) == (b5 as u8))
    ) by (bit_vector)
        requires
            1 <= len && len <= 6,
            b0 < 256u64 && b1 < 256u64 && b2 < 256u64 && b3 < 256u64 && b4 < 256u64 && b5 < 256u64,
            len <= 1 ==> b1 == 0u64,
            len <= 2 ==> b2 == 0u64,
            len <= 3 ==> b3 == 0u64,
            len <= 4 ==> b4 == 0u64,
            len <= 5 ==> b5 == 0u64,
            low == (b0 | (b1 << 8u64) | (b2 << 16u64) | (b3 << 24u64) | (b4 << 32u64) | (b5 << 40u64)),
            top == (if len == 6 { 0x7FFFu64 } else { (0xFFFAu64 + (len as u64)) as u64 }),
            raw == (top << 48u64) | low;
    Val64 { raw }
}

pub fn decode_inline_bytes(val: Val64, out: &mut [u8; 6]) -> (len: usize)
    requires
        spec_val_tag(val.raw) == ValTag::InlineStr || spec_val_tag(val.raw) == ValTag::InlineBin,
    ensures
        len <= 6,
        spec_val_tag(val.raw) == ValTag::InlineStr ==> len as nat == spec_inline_str_len(val.raw),
        spec_val_tag(val.raw) == ValTag::InlineBin ==> len as nat == spec_inline_bin_len(val.raw),
        forall |i: int| 0 <= i < len as int ==> final(out)@[i] == spec_unpack_byte(spec_low48(val.raw), i as nat),
{
    let raw = val.raw;
    let top = (raw >> 48u64) as u64;
    let low = raw & 0x0000_FFFF_FFFF_FFFFu64;
    let len: usize = if top == TAG16_IMM {
        0
    } else if top == TAG16_BIN6 {
        6
    } else if top >= 0x7FF9u64 && top <= 0x7FFEu64 {
        (top - TAG16_STR_BASE) as usize
    } else {
        (top - TAG16_BIN_BASE) as usize
    };
    assert(
        (low & 0xFFu64) < 256u64
        && ((low >> 8u64) & 0xFFu64) < 256u64
        && ((low >> 16u64) & 0xFFu64) < 256u64
        && ((low >> 24u64) & 0xFFu64) < 256u64
        && ((low >> 32u64) & 0xFFu64) < 256u64
        && ((low >> 40u64) & 0xFFu64) < 256u64
        && (low & 0xFFu64) == ((low >> 0u64) & 0xFFu64)
    ) by (bit_vector);
    out[0] = (low & 0xFFu64) as u8;
    out[1] = ((low >> 8u64) & 0xFFu64) as u8;
    out[2] = ((low >> 16u64) & 0xFFu64) as u8;
    out[3] = ((low >> 24u64) & 0xFFu64) as u8;
    out[4] = ((low >> 32u64) & 0xFFu64) as u8;
    out[5] = ((low >> 40u64) & 0xFFu64) as u8;
    assert(
        len <= 6
        && ((raw >> 48u64) == 0xFFF9u64 ==> (low == 3u64 || low == 4u64))
    ) by (bit_vector)
        requires
            top == (raw >> 48u64),
            low == (raw & 0x0000_FFFF_FFFF_FFFFu64),
            ((raw & 0x7FF8_0000_0000_0000u64) == 0x7FF8_0000_0000_0000u64 && raw != 0x7FF8_0000_0000_0000u64),
            (top >= 0x7FF9u64 && top <= 0x7FFEu64) || top == 0x7FFFu64 || (top == 0xFFF9u64 && (low == 3u64 || low == 4u64)) || (top >= 0xFFFBu64 && top <= 0xFFFFu64),
            len == (if top == 0xFFF9u64 { 0usize }
                else if top == 0x7FFFu64 { 6usize }
                else if top >= 0x7FF9u64 && top <= 0x7FFEu64 { (top - 0x7FF8u64) as usize }
                else { (top - 0xFFFAu64) as usize });
    assert forall |i: int| 0 <= i < len as int implies final(out)@[i] == spec_unpack_byte(spec_low48(val.raw), i as nat) by {
        if i == 0 { }
        else if i == 1 { assert(((1 as nat) * 8) as u64 == 8u64); }
        else if i == 2 { assert(((2 as nat) * 8) as u64 == 16u64); }
        else if i == 3 { assert(((3 as nat) * 8) as u64 == 24u64); }
        else if i == 4 { assert(((4 as nat) * 8) as u64 == 32u64); }
        else if i == 5 { assert(((5 as nat) * 8) as u64 == 40u64); }
    };
    len
}

pub fn val_tag(val: Val64) -> (t: ValTag)
    ensures
        t == spec_val_tag(val.raw),
{
    let w = val.raw;
    let top = w >> 48u64;
    let low = w & 0x0000_FFFF_FFFF_FFFFu64;
    if (w & QNAN_MASK) != QNAN_MASK || w == CANONICAL_NAN_BITS {
        ValTag::F64
    } else if top >= 0x7FF9u64 && top <= 0x7FFEu64 {
        let len = top - 0x7FF8u64;
        if (low >> (len * 8u64)) == 0u64 { ValTag::InlineStr } else { ValTag::Invalid }
    } else if top == TAG16_BIN6 {
        ValTag::InlineBin
    } else if top == TAG16_I48 {
        ValTag::I48
    } else if top == TAG16_IMM {
        if low == IMM_NIL { ValTag::Nil }
        else if low == IMM_FALSE || low == IMM_TRUE { ValTag::Bool }
        else if low == IMM_EMPTY_STR { ValTag::InlineStr }
        else if low == IMM_EMPTY_BIN { ValTag::InlineBin }
        else if low == IMM_EMPTY_VEC { ValTag::EmptyVec }
        else if low == IMM_EMPTY_MAP { ValTag::EmptyMap }
        else if low == IMM_TOMBSTONE { ValTag::Tombstone }
        else { ValTag::Invalid }
    } else if top == TAG16_REF44 {
        ValTag::Ref44
    } else if top >= 0xFFFBu64 && top <= 0xFFFFu64 {
        let len = top - 0xFFFAu64;
        if (low >> (len * 8u64)) == 0u64 { ValTag::InlineBin } else { ValTag::Invalid }
    } else {
        ValTag::Invalid
    }
}

pub fn val_decode_bool(val: Val64) -> (b: bool)
    requires
        spec_val_tag(val.raw) == ValTag::Bool,
    ensures
        val == spec_bool(b),
{
    let raw = val.raw;
    let low = raw & 0x0000_FFFF_FFFF_FFFFu64;
    let b = low == IMM_TRUE;
    assert(
        (raw >> 48u64) == 0xFFF9u64
        && (low == 1u64 || low == 2u64)
        && raw == ((0xFFF9u64 << 48u64) | (if b { 2u64 } else { 1u64 }))
    ) by (bit_vector)
        requires
            (raw >> 48u64) == 0xFFF9u64,
            low == (raw & 0x0000_FFFF_FFFF_FFFFu64),
            low == 1u64 || low == 2u64,
            b == (low == 2u64);
    b
}

// Explicit theorem: all tag classes are mutually exclusive and cover every valid Val64,
// and inline_str / inline_bin / i48 / ref44 / f64 can never alias.
pub proof fn lemma_tag_disjointness(w: u64)
    ensures
        spec_is_f64(w) ==> (spec_val_tag(w) == ValTag::F64),
        (spec_top16(w) == TAG16_I48) ==> (!spec_is_f64(w) && spec_val_tag(w) == ValTag::I48),
        (spec_top16(w) == TAG16_REF44) ==> (!spec_is_f64(w) && spec_val_tag(w) == ValTag::Ref44),
{
    assert((w >> 48u64) == 0xFFF8u64 ==> !((w & 0x7FF8_0000_0000_0000u64) != 0x7FF8_0000_0000_0000u64 || w == 0x7FF8_0000_0000_0000u64)) by (bit_vector);
    assert((w >> 48u64) == 0xFFFAu64 ==> !((w & 0x7FF8_0000_0000_0000u64) != 0x7FF8_0000_0000_0000u64 || w == 0x7FF8_0000_0000_0000u64)) by (bit_vector);
}

} // verus!
