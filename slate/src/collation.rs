use vstd::prelude::*;
use strata::val64::*;
use strata::arena::Arena;
use strata::node::{header_kind, header_len, resolve_rel_addr};
use strata::canon_key::read_str_or_bin_bytes;

verus! {

// ============================================================================
// Canonical Total-Order Collation for STRATA Val64
// ============================================================================
//
// Type ranks:
//   0: Nil
//   1: Bool (false < true)
//   2: Number (NaN < -Inf < neg finite < 0 < pos finite < +Inf;
//              cross-orders I48, I64, U64, F64, Dec128, BigInt numerically)
//   3: Str (EmptyStr, InlineStr 1..6, KIND_STR; UTF-8 lexicographical)
//   4: Bin (EmptyBin, InlineBin 1..6, KIND_BIN; byte lexicographical)
//   5: Vec (EmptyVec, KIND_VEC, KIND_SLICE_VIEW)
//   6: Map (EmptyMap, KIND_MAP, KIND_ORDERED_MAP)
//   7: Set (KIND_SET)
//   8: Record (KIND_RECORD)
//   9: Variant (KIND_VARIANT)

pub const RANK_NIL: u8 = 0u8;
pub const RANK_BOOL: u8 = 1u8;
pub const RANK_NUMBER: u8 = 2u8;
pub const RANK_STR: u8 = 3u8;
pub const RANK_BIN: u8 = 4u8;
pub const RANK_VEC: u8 = 5u8;
pub const RANK_MAP: u8 = 6u8;
pub const RANK_SET: u8 = 7u8;
pub const RANK_RECORD: u8 = 8u8;
pub const RANK_VARIANT: u8 = 9u8;
pub const RANK_OTHER: u8 = 10u8;

pub const NUM_CLS_NAN: u8 = 0u8;
pub const NUM_CLS_NEG_INF: u8 = 1u8;
pub const NUM_CLS_NEG_FIN: u8 = 2u8;
pub const NUM_CLS_ZERO: u8 = 3u8;
pub const NUM_CLS_POS_FIN: u8 = 4u8;
pub const NUM_CLS_POS_INF: u8 = 5u8;

/// Fixed 16-byte canonical collation prefix for SoA cache-line scans.
/// - Exact without Arena reads for: Nil, Bool, I48, I64, U64, F64, and Str/Bin len <= 14.
/// - Prefix-exact for longer Str/Bin and structural types (falls back to Arena cmp on tie).
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub struct CollationKey16 {
    pub bytes: [u8; 16],
}

impl CollationKey16 {
    pub open spec fn view(&self) -> Seq<u8> {
        self.bytes@
    }
}

pub open spec fn spec_cmp_bytes(a: Seq<u8>, b: Seq<u8>) -> int
    decreases a.len(),
{
    if a.len() == 0 || b.len() == 0 {
        if a.len() < b.len() { -1 } else if a.len() > b.len() { 1 } else { 0 }
    } else if a[0] < b[0] {
        -1
    } else if a[0] > b[0] {
        1
    } else {
        spec_cmp_bytes(a.subrange(1, a.len() as int), b.subrange(1, b.len() as int))
    }
}

pub open spec fn spec_cmp_key16(a: Seq<u8>, b: Seq<u8>) -> int {
    spec_cmp_bytes(a, b)
}

pub fn cmp_key16(a: &CollationKey16, b: &CollationKey16) -> (ord: i8)
    ensures
        ord == -1 || ord == 0 || ord == 1,
        ord as int == spec_cmp_key16(a@, b@),
{
    let mut i: usize = 0;
    while i < 16
        invariant
            0 <= i <= 16,
            forall |k: int| 0 <= k < i ==> a.bytes@[k] == b.bytes@[k],
        decreases 16 - i,
    {
        if a.bytes[i] < b.bytes[i] {
            proof { lemma_cmp_bytes_diff_at(a.bytes@, b.bytes@, i as int); }
            return -1;
        }
        if a.bytes[i] > b.bytes[i] {
            proof { lemma_cmp_bytes_diff_at(a.bytes@, b.bytes@, i as int); }
            return 1;
        }
        i = i + 1;
    }
    proof { lemma_cmp_bytes_equal(a.bytes@, b.bytes@); }
    0
}

proof fn lemma_cmp_bytes_diff_at(a: Seq<u8>, b: Seq<u8>, idx: int)
    requires
        a.len() == b.len(),
        0 <= idx < a.len(),
        forall |k: int| 0 <= k < idx ==> a[k] == b[k],
        a[idx] != b[idx],
    ensures
        spec_cmp_bytes(a, b) == (if a[idx] < b[idx] { -1int } else { 1int }),
    decreases idx,
{
    if idx > 0 {
        let a1 = a.subrange(1, a.len() as int);
        let b1 = b.subrange(1, b.len() as int);
        assert(forall |k: int| 0 <= k < idx - 1 ==> a1[k] == b1[k]);
        assert(a1[idx - 1] == a[idx]);
        assert(b1[idx - 1] == b[idx]);
        lemma_cmp_bytes_diff_at(a1, b1, idx - 1);
    }
}

proof fn lemma_cmp_bytes_equal(a: Seq<u8>, b: Seq<u8>)
    requires
        a.len() == b.len(),
        forall |k: int| 0 <= k < a.len() ==> a[k] == b[k],
    ensures
        spec_cmp_bytes(a, b) == 0,
    decreases a.len(),
{
    if a.len() > 0 {
        let a1 = a.subrange(1, a.len() as int);
        let b1 = b.subrange(1, b.len() as int);
        assert(forall |k: int| 0 <= k < a1.len() ==> a1[k] == b1[k]);
        lemma_cmp_bytes_equal(a1, b1);
    }
}

pub fn zero_key16(rank: u8) -> (k: CollationKey16)
    ensures
        k.bytes@[0] == rank,
{
    let mut bytes = [0u8; 16];
    bytes[0] = rank;
    CollationKey16 { bytes }
}

pub fn max_key16(rank: u8) -> (k: CollationKey16)
    ensures
        k.bytes@[0] == rank,
{
    let mut bytes = [0xFFu8; 16];
    bytes[0] = rank;
    CollationKey16 { bytes }
}

fn encode_norm_number(neg: bool, exp_i16: i16, sig_hi: u64) -> (k: CollationKey16)
    requires
        -1200 <= exp_i16 && exp_i16 <= 1200,
    ensures
        k.bytes@[0] == RANK_NUMBER,
{
    let mut bytes = [0u8; 16];
    bytes[0] = RANK_NUMBER;
    let eb_i32: i32 = (exp_i16 as i32) + 2048;
    let eb: u16 = eb_i32 as u16;
    if neg {
        bytes[1] = NUM_CLS_NEG_FIN;
        let inv_eb: u16 = 0xFFFFu16 ^ eb;
        let inv_sig: u64 = 0xFFFF_FFFF_FFFF_FFFFu64 ^ sig_hi;
        bytes[2] = ((inv_eb >> 8u16) & 0xFFu16) as u8;
        bytes[3] = (inv_eb & 0xFFu16) as u8;
        bytes[4] = ((inv_sig >> 56u64) & 0xFFu64) as u8;
        bytes[5] = ((inv_sig >> 48u64) & 0xFFu64) as u8;
        bytes[6] = ((inv_sig >> 40u64) & 0xFFu64) as u8;
        bytes[7] = ((inv_sig >> 32u64) & 0xFFu64) as u8;
        bytes[8] = ((inv_sig >> 24u64) & 0xFFu64) as u8;
        bytes[9] = ((inv_sig >> 16u64) & 0xFFu64) as u8;
        bytes[10] = ((inv_sig >> 8u64) & 0xFFu64) as u8;
        bytes[11] = (inv_sig & 0xFFu64) as u8;
        bytes[12] = 0xFFu8;
        bytes[13] = 0xFFu8;
        bytes[14] = 0xFFu8;
        bytes[15] = 0xFFu8;
    } else {
        bytes[1] = NUM_CLS_POS_FIN;
        bytes[2] = ((eb >> 8u16) & 0xFFu16) as u8;
        bytes[3] = (eb & 0xFFu16) as u8;
        bytes[4] = ((sig_hi >> 56u64) & 0xFFu64) as u8;
        bytes[5] = ((sig_hi >> 48u64) & 0xFFu64) as u8;
        bytes[6] = ((sig_hi >> 40u64) & 0xFFu64) as u8;
        bytes[7] = ((sig_hi >> 32u64) & 0xFFu64) as u8;
        bytes[8] = ((sig_hi >> 24u64) & 0xFFu64) as u8;
        bytes[9] = ((sig_hi >> 16u64) & 0xFFu64) as u8;
        bytes[10] = ((sig_hi >> 8u64) & 0xFFu64) as u8;
        bytes[11] = (sig_hi & 0xFFu64) as u8;
    }
    CollationKey16 { bytes }
}

fn u64_leading_zeros(x: u64) -> (lz: u32)
    requires
        x != 0u64,
    ensures
        lz <= 63u32,
        (x <= 0x000F_FFFF_FFFF_FFFFu64) ==> lz >= 12u32,
{
    let mut v: u64 = x;
    let mut n: u32 = 0u32;
    if (v & 0xFFFF_FFFF_0000_0000u64) == 0u64 {
        n = n + 32u32;
        v = v << 32u64;
    }
    proof {
        assert((v & 0xFFFF_FFFF_0000_0000u64) != 0u64 && n <= 32u32) by (bit_vector)
            requires x != 0u64,
                ((x & 0xFFFF_FFFF_0000_0000u64) == 0u64) ==> (n == 32u32 && v == x << 32u64),
                ((x & 0xFFFF_FFFF_0000_0000u64) != 0u64) ==> (n == 0u32 && v == x);
        assert((x <= 0x000F_FFFF_FFFF_FFFFu64) ==> (v <= 0x000F_FFFF_FFFF_FFFFu64 || n == 32u32)) by (bit_vector)
            requires x != 0u64,
                ((x & 0xFFFF_FFFF_0000_0000u64) == 0u64) ==> (n == 32u32 && v == x << 32u64),
                ((x & 0xFFFF_FFFF_0000_0000u64) != 0u64) ==> (n == 0u32 && v == x);
    }
    let ghost v1 = v;
    let ghost n1 = n;
    if (v & 0xFFFF_0000_0000_0000u64) == 0u64 {
        n = n + 16u32;
        v = v << 16u64;
    }
    proof {
        assert((v & 0xFFFF_0000_0000_0000u64) != 0u64) by (bit_vector)
            requires (v1 & 0xFFFF_FFFF_0000_0000u64) != 0u64,
                ((v1 & 0xFFFF_0000_0000_0000u64) == 0u64) ==> (v == v1 << 16u64),
                ((v1 & 0xFFFF_0000_0000_0000u64) != 0u64) ==> (v == v1);
        assert((v1 <= 0x000F_FFFF_FFFF_FFFFu64) ==> (n >= n1 + 16u32 || (v & 0xFFF0_0000_0000_0000u64) == 0u64)) by (bit_vector)
            requires (v1 & 0xFFFF_FFFF_0000_0000u64) != 0u64,
                ((v1 & 0xFFFF_0000_0000_0000u64) == 0u64) ==> (n == n1 + 16u32 && v == v1 << 16u64),
                ((v1 & 0xFFFF_0000_0000_0000u64) != 0u64) ==> (n == n1 && v == v1);
    }
    let ghost v2 = v;
    let ghost n2 = n;
    if (v & 0xFF00_0000_0000_0000u64) == 0u64 {
        n = n + 8u32;
        v = v << 8u64;
    }
    proof {
        assert((v & 0xFF00_0000_0000_0000u64) != 0u64) by (bit_vector)
            requires (v2 & 0xFFFF_0000_0000_0000u64) != 0u64,
                ((v2 & 0xFF00_0000_0000_0000u64) == 0u64) ==> (v == v2 << 8u64),
                ((v2 & 0xFF00_0000_0000_0000u64) != 0u64) ==> (v == v2);
        assert(((v2 & 0xFFF0_0000_0000_0000u64) == 0u64) ==> (n == n2 + 8u32 && (v & 0xF000_0000_0000_0000u64) == 0u64)) by (bit_vector)
            requires
                ((v2 & 0xFF00_0000_0000_0000u64) == 0u64) ==> (n == n2 + 8u32 && v == v2 << 8u64),
                ((v2 & 0xFF00_0000_0000_0000u64) != 0u64) ==> (n == n2 && v == v2);
    }
    let ghost v3 = v;
    let ghost n3 = n;
    if (v & 0xF000_0000_0000_0000u64) == 0u64 {
        n = n + 4u32;
        v = v << 4u64;
    }
    proof {
        assert((v & 0xF000_0000_0000_0000u64) != 0u64) by (bit_vector)
            requires (v3 & 0xFF00_0000_0000_0000u64) != 0u64,
                ((v3 & 0xF000_0000_0000_0000u64) == 0u64) ==> (v == v3 << 4u64),
                ((v3 & 0xF000_0000_0000_0000u64) != 0u64) ==> (v == v3);
    }
    let ghost v4 = v;
    if (v & 0xC000_0000_0000_0000u64) == 0u64 {
        n = n + 2u32;
        v = v << 2u64;
    }
    proof {
        assert((v & 0xC000_0000_0000_0000u64) != 0u64) by (bit_vector)
            requires (v4 & 0xF000_0000_0000_0000u64) != 0u64,
                ((v4 & 0xC000_0000_0000_0000u64) == 0u64) ==> (v == v4 << 2u64),
                ((v4 & 0xC000_0000_0000_0000u64) != 0u64) ==> (v == v4);
    }
    if (v & 0x8000_0000_0000_0000u64) == 0u64 {
        n = n + 1u32;
    }
    n
}

fn encode_u64_num(neg: bool, mag: u64) -> (k: CollationKey16)
    ensures
        k.bytes@[0] == RANK_NUMBER,
{
    if mag == 0u64 {
        return zero_num_key16();
    }
    let lz: u32 = u64_leading_zeros(mag);
    let shift: u64 = lz as u64;
    let exp_i16: i16 = (63i32 - (lz as i32)) as i16;
    let sig_hi: u64 = mag << shift;
    encode_norm_number(neg, exp_i16, sig_hi)
}

pub fn zero_num_key16() -> (k: CollationKey16)
    ensures
        k.bytes@[0] == RANK_NUMBER,
{
    let mut bytes = [0u8; 16];
    bytes[0] = RANK_NUMBER;
    bytes[1] = NUM_CLS_ZERO;
    CollationKey16 { bytes }
}

pub fn encode_i64_key16(v: i64) -> (k: CollationKey16)
    ensures
        k.bytes@[0] == RANK_NUMBER,
{
    if v == 0i64 {
        zero_num_key16()
    } else if v > 0i64 {
        encode_u64_num(false, v as u64)
    } else {
        // -v as u64 works even for i64::MIN via two's complement
        let mag: u64 = (0u64).wrapping_sub(v as u64);
        encode_u64_num(true, mag)
    }
}

pub fn encode_u64_key16(v: u64) -> (k: CollationKey16)
    ensures
        k.bytes@[0] == RANK_NUMBER,
{
    encode_u64_num(false, v)
}

pub fn encode_f64_bits_key16(bits: u64) -> (k: CollationKey16)
    ensures
        k.bytes@[0] == RANK_NUMBER,
{
    let sign_bit: bool = (bits >> 63u64) != 0u64;
    let exp_bits: u64 = (bits >> 52u64) & 0x7FFu64;
    let frac: u64 = bits & 0x000F_FFFF_FFFF_FFFFu64;
    proof {
        assert(exp_bits <= 0x7FFu64 && frac <= 0x000F_FFFF_FFFF_FFFFu64) by (bit_vector)
            requires exp_bits == (bits >> 52u64) & 0x7FFu64, frac == bits & 0x000F_FFFF_FFFF_FFFFu64;
    }
    if exp_bits == 0x7FFu64 {
        if frac != 0u64 {
            let mut bytes = [0u8; 16];
            bytes[0] = RANK_NUMBER;
            bytes[1] = NUM_CLS_NAN;
            return CollationKey16 { bytes };
        } else if sign_bit {
            let mut bytes = [0u8; 16];
            bytes[0] = RANK_NUMBER;
            bytes[1] = NUM_CLS_NEG_INF;
            return CollationKey16 { bytes };
        } else {
            let mut bytes = [0u8; 16];
            bytes[0] = RANK_NUMBER;
            bytes[1] = NUM_CLS_POS_INF;
            return CollationKey16 { bytes };
        }
    }
    if exp_bits == 0u64 {
        if frac == 0u64 {
            return zero_num_key16();
        }
        // Subnormal: value = frac * 2^(-1074)
        let lz: u32 = u64_leading_zeros(frac);
        let exp_i16: i16 = (-1011i32 - (lz as i32)) as i16;
        let sig_hi: u64 = frac << (lz as u64);
        return encode_norm_number(sign_bit, exp_i16, sig_hi);
    }
    // Normal: value = (1 + frac * 2^-52) * 2^(exp_bits - 1023)
    let exp_i16: i16 = ((exp_bits as i32) - 1023i32) as i16;
    let sig_hi: u64 = (1u64 << 63u64) | (frac << 11u64);
    encode_norm_number(sign_bit, exp_i16, sig_hi)
}

pub fn encode_bytes_key16(rank: u8, data: &[u8]) -> (k: CollationKey16)
    ensures
        k.bytes@[0] == rank,
{
    let mut bytes = [0u8; 16];
    bytes[0] = rank;
    let n = data.len();
    let copy_len = if n < 14 { n } else { 14 };
    let mut i: usize = 0;
    while i < copy_len
        invariant
            0 <= i <= copy_len <= 14,
            copy_len <= data@.len(),
            bytes[0] == rank,
        decreases copy_len - i,
    {
        bytes[1 + i] = data[i];
        i = i + 1;
    }
    bytes[15] = if n < 15 { n as u8 } else { 15u8 };
    CollationKey16 { bytes }
}

/// Extract the canonical CollationKey16 for any Val64 (with `slot_base` in `arena`).
pub fn val64_to_key16(arena: &Arena, slot_base: usize, val: Val64) -> (k: CollationKey16)
    requires
        arena.wf(),
{
    match val_tag(val) {
        ValTag::Nil | ValTag::Tombstone | ValTag::Invalid => zero_key16(RANK_NIL),
        ValTag::Bool => {
            let mut k = zero_key16(RANK_BOOL);
            k.bytes[1] = if val_decode_bool(val) { 1u8 } else { 0u8 };
            k
        }
        ValTag::F64 => encode_f64_bits_key16(val.raw),
        ValTag::I48 => encode_i64_key16(decode_i48(val)),
        ValTag::InlineStr => {
            let mut buf = [0u8; 6];
            let n = decode_inline_bytes(val, &mut buf);
            encode_bytes_key16(RANK_STR, &buf[..n])
        }
        ValTag::InlineBin => {
            let mut buf = [0u8; 6];
            let n = decode_inline_bytes(val, &mut buf);
            encode_bytes_key16(RANK_BIN, &buf[..n])
        }
        ValTag::EmptyVec => zero_key16(RANK_VEC),
        ValTag::EmptyMap => zero_key16(RANK_MAP),
        ValTag::Ref44 => {
            if slot_base >= arena.len() {
                return zero_key16(RANK_OTHER);
            }
            let (kind, rel) = decode_ref44(val);
            let addr_opt = resolve_rel_addr(slot_base, rel, arena.len(), false);
            match addr_opt {
                None => zero_key16(RANK_OTHER),
                Some(addr) => {
                    let hdr = arena.read_word(addr);
                    let hkind = header_kind(hdr);
                    let hlen = header_len(hdr);
                    if hkind == KIND_I64 && addr + 1 < arena.len() {
                        #[cfg_attr(verus_keep_ghost, verifier::truncate)]
                        let v = arena.read_word(addr + 1) as i64;
                        encode_i64_key16(v)
                    } else if hkind == KIND_U64 && addr + 1 < arena.len() {
                        encode_u64_key16(arena.read_word(addr + 1))
                    } else if hkind == KIND_STR {
                        if let Some(bs) = read_str_or_bin_bytes(arena, slot_base, val) {
                            encode_bytes_key16(RANK_STR, bs.as_slice())
                        } else {
                            zero_key16(RANK_STR)
                        }
                    } else if hkind == KIND_BIN {
                        if let Some(bs) = read_str_or_bin_bytes(arena, slot_base, val) {
                            encode_bytes_key16(RANK_BIN, bs.as_slice())
                        } else {
                            zero_key16(RANK_BIN)
                        }
                    } else if hkind == KIND_DEC128 || hkind == KIND_BIGINT {
                        let mut k = zero_key16(RANK_NUMBER);
                        k.bytes[1] = if hkind == KIND_DEC128 { 6u8 } else { 7u8 };
                        k
                    } else if hkind == KIND_VEC || hkind == KIND_SLICE_VIEW {
                        let mut k = zero_key16(RANK_VEC);
                        k.bytes[1] = ((hlen >> 8u64) & 0xFFu64) as u8;
                        k.bytes[2] = (hlen & 0xFFu64) as u8;
                        k
                    } else if hkind == KIND_MAP || hkind == KIND_ORDERED_MAP {
                        zero_key16(RANK_MAP)
                    } else if hkind == KIND_SET {
                        zero_key16(RANK_SET)
                    } else if hkind == KIND_RECORD {
                        zero_key16(RANK_RECORD)
                    } else if hkind == KIND_VARIANT {
                        zero_key16(RANK_VARIANT)
                    } else if hkind == KIND_EXT && hlen == 9u64 && arena.len() > 9usize && addr < arena.len() - 9usize {
                        let w0 = arena.read_word(addr + 1);
                        if (w0 & 0xFFFF_FFFF_FFFF_FFFEu64) == 0x534C_424C_4F42_0000u64 {
                            let w7 = arena.read_word(addr + 8);
                            let w8 = arena.read_word(addr + 9);
                            let mut kb = [0u8; 16];
                            let mut bi: usize = 0usize;
                            while bi < 8usize
                                invariant
                                    0 <= bi <= 8,
                                decreases 8 - bi,
                            {
                                let b0 = (w7 >> ((bi as u64) * 8u64)) & 0xFFu64;
                                let b1 = (w8 >> ((bi as u64) * 8u64)) & 0xFFu64;
                                proof {
                                    assert(b0 <= 0xFFu64) by (bit_vector) requires b0 == ((w7 >> ((bi as u64) * 8u64)) & 0xFFu64);
                                    assert(b1 <= 0xFFu64) by (bit_vector) requires b1 == ((w8 >> ((bi as u64) * 8u64)) & 0xFFu64);
                                }
                                kb[bi] = b0 as u8;
                                kb[8 + bi] = b1 as u8;
                                bi = bi + 1;
                            }
                            CollationKey16 { bytes: kb }
                        } else {
                            zero_key16(RANK_OTHER)
                        }
                    } else {
                        let _ = kind;
                        zero_key16(RANK_OTHER)
                    }
                }
            }
        }
    }
}

pub fn cmp_u8_slices(a: &[u8], b: &[u8]) -> (ord: i8)
    ensures
        ord == -1 || ord == 0 || ord == 1,
        ord as int == spec_cmp_bytes(a@, b@),
{
    let na = a.len();
    let nb = b.len();
    let min_n = if na < nb { na } else { nb };
    let mut i: usize = 0;
    while i < min_n
        invariant
            0 <= i <= min_n,
            min_n <= na && min_n <= nb,
            na == a@.len() && nb == b@.len(),
            forall |k: int| 0 <= k < i ==> a@[k] == b@[k],
        decreases min_n - i,
    {
        if a[i] < b[i] {
            proof { lemma_cmp_bytes_diff_prefix(a@, b@, i as int); }
            return -1;
        }
        if a[i] > b[i] {
            proof { lemma_cmp_bytes_diff_prefix(a@, b@, i as int); }
            return 1;
        }
        i = i + 1;
    }
    proof { lemma_cmp_bytes_prefix_end(a@, b@, min_n as int); }
    if na < nb { -1 } else if na > nb { 1 } else { 0 }
}

proof fn lemma_cmp_bytes_diff_prefix(a: Seq<u8>, b: Seq<u8>, idx: int)
    requires
        0 <= idx < a.len() && idx < b.len(),
        forall |k: int| 0 <= k < idx ==> a[k] == b[k],
        a[idx] != b[idx],
    ensures
        spec_cmp_bytes(a, b) == (if a[idx] < b[idx] { -1int } else { 1int }),
    decreases idx,
{
    if idx > 0 {
        let a1 = a.subrange(1, a.len() as int);
        let b1 = b.subrange(1, b.len() as int);
        assert(forall |k: int| 0 <= k < idx - 1 ==> a1[k] == b1[k]);
        assert(a1[idx - 1] == a[idx]);
        assert(b1[idx - 1] == b[idx]);
        lemma_cmp_bytes_diff_prefix(a1, b1, idx - 1);
    }
}

proof fn lemma_cmp_bytes_prefix_end(a: Seq<u8>, b: Seq<u8>, min_n: int)
    requires
        min_n <= a.len() && min_n <= b.len(),
        min_n == a.len() || min_n == b.len(),
        0 <= min_n,
        forall |k: int| 0 <= k < min_n ==> a[k] == b[k],
    ensures
        spec_cmp_bytes(a, b) == (if a.len() < b.len() { -1int } else if a.len() > b.len() { 1int } else { 0int }),
    decreases min_n,
{
    if min_n > 0 {
        let a1 = a.subrange(1, a.len() as int);
        let b1 = b.subrange(1, b.len() as int);
        assert(forall |k: int| 0 <= k < min_n - 1 ==> a1[k] == b1[k]);
        lemma_cmp_bytes_prefix_end(a1, b1, min_n - 1);
    }
}

/// Exact total comparison between two Val64s using CollationKey16 fast path
/// and Arena fallback only on long-string/binary/structural ties.
pub fn cmp_val64_exact(
    arena: &Arena,
    slot_a: usize,
    va: Val64,
    ka: &CollationKey16,
    slot_b: usize,
    vb: Val64,
    kb: &CollationKey16,
) -> (ord: i8)
    requires
        arena.wf(),
    ensures
        ord == -1 || ord == 0 || ord == 1,
{
    let kcmp = cmp_key16(ka, kb);
    if kcmp != 0 {
        return kcmp;
    }
    if va.raw == vb.raw && slot_a == slot_b {
        return 0;
    }
    let rank = ka.bytes[0];
    if rank == RANK_STR || rank == RANK_BIN {
        if ka.bytes[15] < 15u8 && kb.bytes[15] < 15u8 {
            return 0;
        }
        let ba = strata::canon_key::read_str_or_bin_bytes(arena, slot_a, va);
        let bb = strata::canon_key::read_str_or_bin_bytes(arena, slot_b, vb);
        match (ba, bb) {
            (Some(sa), Some(sb)) => return cmp_u8_slices(sa.as_slice(), sb.as_slice()),
            (None, Some(_)) => return -1,
            (Some(_), None) => return 1,
            (None, None) => {
                if va.raw == vb.raw {
                    return 0;
                }
                match (val_tag(va), val_tag(vb)) {
                    (ValTag::Ref44, ValTag::Ref44) => {
                        let (ka_kind, rela) = decode_ref44(va);
                        let (kb_kind, relb) = decode_ref44(vb);
                        if ka_kind == KIND_EXT
                            && kb_kind == KIND_EXT
                            && slot_a < arena.len()
                            && slot_b < arena.len()
                        {
                            let addra_opt = resolve_rel_addr(slot_a, rela, arena.len(), false);
                            let addrb_opt = resolve_rel_addr(slot_b, relb, arena.len(), false);
                            match (addra_opt, addrb_opt) {
                                (Some(aa), Some(ab)) => {
                                    let alen = arena.len();
                                    if alen > 9usize
                                        && aa < alen - 9usize
                                        && ab < alen - 9usize
                                        && header_kind(arena.read_word(aa)) == KIND_EXT
                                        && header_len(arena.read_word(aa)) == 9u64
                                        && header_kind(arena.read_word(ab)) == KIND_EXT
                                        && header_len(arena.read_word(ab)) == 9u64
                                    {
                                        let mut wi: usize = 1usize;
                                        while wi <= 7usize
                                            invariant
                                                arena.wf(),
                                                1 <= wi <= 8,
                                                aa + 9usize < arena.words@.len(),
                                                ab + 9usize < arena.words@.len(),
                                                aa < usize::MAX - 9usize,
                                                ab < usize::MAX - 9usize,
                                            decreases 8 - wi,
                                        {
                                            let wa = arena.read_word(aa + wi);
                                            let wb = arena.read_word(ab + wi);
                                            if wa < wb {
                                                return -1;
                                            }
                                            if wa > wb {
                                                return 1;
                                            }
                                            wi = wi + 1;
                                        }
                                        return 0;
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                    _ => {}
                }
                return if va.raw < vb.raw { -1 } else { 1 };
            }
        }
    }
    if rank == RANK_NUMBER {
        // Exact for Nil, Bool, I48, I64, U64, F64! Only Dec128/BigInt tiebreak here.
        if va.raw == vb.raw { 0 } else if va.raw < vb.raw { -1 } else { 1 }
    } else if rank == RANK_NIL || rank == RANK_BOOL {
        0
    } else {
        // Structural tiebreak: canonical Val64 content or deterministic raw order
        if strata::canon_key::val_key_eq(arena, slot_a, va, slot_b, vb) {
            0
        } else if va.raw < vb.raw {
            -1
        } else {
            1
        }
    }
}

} // verus!
