use vstd::prelude::*;

verus! {

// ============================================================================
// Verus-Verified Columnar Compression Codecs (M4.1)
// ============================================================================

pub const CODEC_RAW_U64: u8 = 0u8;
pub const CODEC_FOR_BITPACK: u8 = 1u8;
pub const CODEC_DELTA_DOD: u8 = 2u8;
pub const CODEC_GORILLA_XOR: u8 = 3u8;
pub const CODEC_DICT_RLE: u8 = 4u8;

pub open spec fn spec_zigzag_decode(u: u64) -> i64 {
    ((u >> 1u64) as i64) ^ (if (u & 1u64) == 0u64 { 0i64 } else { -1i64 })
}

#[inline]
pub fn zigzag_encode(x: i64) -> (u: u64)
    ensures
        spec_zigzag_decode(u) == x,
{
    let u = ((x << 1i64) ^ (x >> 63i64)) as u64;
    proof {
        assert(
            ((((((x << 1i64) ^ (x >> 63i64)) as u64) >> 1u64) as i64)
                ^ (if ((((x << 1i64) ^ (x >> 63i64)) as u64) & 1u64) == 0u64 { 0i64 } else { -1i64 })) == x
        ) by (bit_vector);
    }
    u
}

#[inline]
pub fn zigzag_decode(u: u64) -> (x: i64)
    ensures
        x == spec_zigzag_decode(u),
{
    ((u >> 1u64) as i64) ^ (if (u & 1u64) == 0u64 { 0i64 } else { -1i64 })
}

pub fn put_varint_u64(dst: &mut Vec<u8>, mut v: u64)
    ensures
        final(dst)@.len() >= old(dst)@.len() + 1,
        final(dst)@.len() <= old(dst)@.len() + 10,
{
    let mut steps: usize = 0;
    while steps < 10
        invariant
            0 <= steps <= 10,
            dst@.len() == old(dst)@.len() + steps,
        decreases 10 - steps,
    {
        if v < 0x80u64 {
            dst.push(v as u8);
            return;
        }
        let byte = ((v & 0x7fu64) | 0x80u64) as u8;
        dst.push(byte);
        v = v >> 7u64;
        steps = steps + 1;
    }
}

pub fn get_varint_u64(src: &[u8], off: usize) -> (res: Option<(u64, usize)>)
    requires
        off <= src@.len(),
    ensures
        match res {
            Some((_, next_off)) => off < next_off && next_off <= src@.len(),
            None => true,
        },
{
    let mut v: u64 = 0u64;
    let mut shift: u64 = 0u64;
    let mut i: usize = 0;
    let avail = src.len() - off;
    while i < 10 && i < avail
        invariant
            0 <= i <= 10,
            shift == (i as u64) * 7u64,
            avail == src@.len() - off,
            i <= avail,
        decreases 10 - i,
    {
        let b = src[off + i];
        let low = (b & 0x7fu8) as u64;
        if shift < 64u64 {
            v = v | (low << shift);
        }
        if (b & 0x80u8) == 0u8 {
            return Some((v, off + i + 1));
        }
        shift = shift + 7u64;
        i = i + 1;
    }
    None
}

pub fn bits_required_u64(v: u64) -> (bw: u8)
    ensures
        bw <= 64u8,
{
    if v == 0u64 {
        return 0u8;
    }
    let mut x = v;
    let mut b: u8 = 0u8;
    while x > 0u64 && b < 64u8
        invariant
            b <= 64u8,
        decreases 64u8 - b,
    {
        x = x >> 1u64;
        b = b + 1u8;
    }
    b
}

pub struct BitWriter {
    pub words: Vec<u64>,
    pub cur: u64,
    pub bit_pos: u8,
}

impl BitWriter {
    pub closed spec fn wf(&self) -> bool {
        self.bit_pos < 64u8
    }

    pub fn new() -> (w: Self)
        ensures w.wf(),
    {
        BitWriter {
            words: Vec::new(),
            cur: 0u64,
            bit_pos: 0u8,
        }
    }

    pub fn write_bits(&mut self, val: u64, width: u8)
        requires
            old(self).wf(),
            width <= 64u8,
        ensures
            final(self).wf(),
    {
        if width == 0u8 {
            return;
        }
        let masked = if width == 64u8 {
            val
        } else {
            let p = 1u64 << (width as u64);
            proof {
                assert((1u64 << (width as u64)) >= 1u64) by (bit_vector)
                    requires width < 64u8;
            }
            let mask = p - 1u64;
            val & mask
        };
        let bp = self.bit_pos as u64;
        self.cur = self.cur | (masked << bp);
        let rem = 64u8 - self.bit_pos;
        if width < rem {
            self.bit_pos = self.bit_pos + width;
        } else if width == rem {
            self.words.push(self.cur);
            self.cur = 0u64;
            self.bit_pos = 0u8;
        } else {
            self.words.push(self.cur);
            let spill = masked >> (rem as u64);
            self.cur = spill;
            self.bit_pos = width - rem;
        }
    }

    pub fn finish(mut self) -> (words: Vec<u64>)
        requires self.wf(),
    {
        if self.bit_pos > 0u8 {
            self.words.push(self.cur);
        }
        self.words
    }
}

pub struct BitReader<'a> {
    pub words: &'a [u64],
    pub word_idx: usize,
    pub bit_pos: u8,
}

impl<'a> BitReader<'a> {
    pub closed spec fn wf(&self) -> bool {
        self.bit_pos < 64u8 && self.word_idx <= self.words@.len()
    }

    pub fn new(words: &'a [u64]) -> (r: Self)
        ensures r.wf(),
    {
        BitReader {
            words,
            word_idx: 0usize,
            bit_pos: 0u8,
        }
    }

    pub fn read_bits(&mut self, width: u8) -> (res: Option<u64>)
        requires
            old(self).wf(),
            width <= 64u8,
        ensures
            final(self).wf(),
    {
        if width == 0u8 {
            return Some(0u64);
        }
        if self.word_idx >= self.words.len() {
            return None;
        }
        let bp = self.bit_pos as u64;
        let lo = self.words[self.word_idx] >> bp;
        let rem = 64u8 - self.bit_pos;
        if width < rem {
            self.bit_pos = self.bit_pos + width;
            let p = 1u64 << (width as u64);
            proof {
                assert((1u64 << (width as u64)) >= 1u64) by (bit_vector)
                    requires width < 64u8;
            }
            let mask = p - 1u64;
            return Some(lo & mask);
        }
        if width == rem {
            self.word_idx = self.word_idx + 1;
            self.bit_pos = 0u8;
            if width == 64u8 {
                return Some(lo);
            } else {
                let p = 1u64 << (width as u64);
                proof {
                    assert((1u64 << (width as u64)) >= 1u64) by (bit_vector)
                        requires width < 64u8;
                }
                let mask = p - 1u64;
                return Some(lo & mask);
            }
        }
        if self.word_idx + 1 >= self.words.len() {
            return None;
        }
        let hi_width = width - rem;
        let hi_raw = self.words[self.word_idx + 1];
        let p_hi = 1u64 << (hi_width as u64);
        proof {
            assert((1u64 << (hi_width as u64)) >= 1u64) by (bit_vector)
                requires hi_width < 64u8;
        }
        let hi_mask = p_hi - 1u64;
        let hi = (hi_raw & hi_mask) << (rem as u64);
        self.word_idx = self.word_idx + 1;
        self.bit_pos = hi_width;
        Some(lo | hi)
    }
}

fn push_u32_le(dst: &mut Vec<u8>, v: u32) {
    dst.push((v & 0xffu32) as u8);
    dst.push(((v >> 8u32) & 0xffu32) as u8);
    dst.push(((v >> 16u32) & 0xffu32) as u8);
    dst.push(((v >> 24u32) & 0xffu32) as u8);
}

fn push_u64_le(dst: &mut Vec<u8>, v: u64) {
    let mut i: usize = 0;
    while i < 8
        invariant 0 <= i <= 8,
        decreases 8 - i,
    {
        dst.push(((v >> ((i * 8) as u64)) & 0xffu64) as u8);
        i = i + 1;
    }
}

fn read_u32_le(src: &[u8], off: usize) -> (res: Option<u32>)
    ensures
        res.is_some() ==> off + 4 <= src@.len(),
{
    if src.len() < 4 || off > src.len() - 4 {
        return None;
    }
    let b0 = src[off] as u32;
    let b1 = (src[off + 1] as u32) << 8u32;
    let b2 = (src[off + 2] as u32) << 16u32;
    let b3 = (src[off + 3] as u32) << 24u32;
    Some(b0 | b1 | b2 | b3)
}

fn read_u64_le(src: &[u8], off: usize) -> (res: Option<u64>)
    ensures
        res.is_some() ==> off + 8 <= src@.len(),
{
    let slen = src.len();
    if slen < 8 || off > slen - 8 {
        return None;
    }
    let b0 = src[off] as u64;
    let b1 = (src[off + 1] as u64) << 8u64;
    let b2 = (src[off + 2] as u64) << 16u64;
    let b3 = (src[off + 3] as u64) << 24u64;
    let b4 = (src[off + 4] as u64) << 32u64;
    let b5 = (src[off + 5] as u64) << 40u64;
    let b6 = (src[off + 6] as u64) << 48u64;
    let b7 = (src[off + 7] as u64) << 56u64;
    Some(b0 | b1 | b2 | b3 | b4 | b5 | b6 | b7)
}

pub fn encode_raw_u64(vals: &[u64]) -> Vec<u8>
    requires vals@.len() <= 1048576usize,
{
    let mut out: Vec<u8> = Vec::with_capacity(5 + vals.len() * 8);
    out.push(CODEC_RAW_U64);
    push_u32_le(&mut out, vals.len() as u32);
    let mut i: usize = 0;
    while i < vals.len()
        invariant 0 <= i <= vals@.len(),
        decreases vals@.len() - i,
    {
        push_u64_le(&mut out, vals[i]);
        i = i + 1;
    }
    out
}

pub fn decode_raw_u64(src: &[u8]) -> (res: Option<Vec<u64>>)
{
    if src.len() < 5 || src[0] != CODEC_RAW_U64 {
        return None;
    }
    let count = match read_u32_le(src, 1) {
        Some(c) => c as usize,
        None => return None,
    };
    if count > 1048576usize || 5 + count * 8 != src.len() {
        return None;
    }
    let mut out: Vec<u64> = Vec::with_capacity(count);
    let mut i: usize = 0;
    while i < count
        invariant
            0 <= i <= count,
            count <= 1048576usize,
            5 + count * 8 == src@.len(),
        decreases count - i,
    {
        let v = match read_u64_le(src, 5 + i * 8) {
            Some(x) => x,
            None => return None,
        };
        out.push(v);
        i = i + 1;
    }
    Some(out)
}

pub fn encode_for_u64(vals: &[u64]) -> Vec<u8>
    requires vals@.len() <= 1048576usize,
{
    let n = vals.len();
    let mut out: Vec<u8> = Vec::new();
    out.push(CODEC_FOR_BITPACK);
    push_u32_le(&mut out, n as u32);
    if n == 0 {
        return out;
    }
    let mut min_v = vals[0];
    let mut max_v = vals[0];
    let mut i: usize = 1;
    while i < n
        invariant
            1 <= i <= n,
            n == vals@.len(),
            min_v <= max_v,
        decreases n - i,
    {
        let x = vals[i];
        if x < min_v {
            min_v = x;
        }
        if x > max_v {
            max_v = x;
        }
        i = i + 1;
    }
    let span = max_v - min_v;
    let bw = bits_required_u64(span);
    push_u64_le(&mut out, min_v);
    out.push(bw);
    let mut bw_writer = BitWriter::new();
    let mut j: usize = 0;
    while j < n
        invariant
            0 <= j <= n,
            n == vals@.len(),
            bw <= 64u8,
            bw_writer.wf(),
        decreases n - j,
    {
        let delta = vals[j].wrapping_sub(min_v);
        bw_writer.write_bits(delta, bw);
        j = j + 1;
    }
    let words = bw_writer.finish();
    let mut w: usize = 0;
    while w < words.len()
        invariant 0 <= w <= words@.len(),
        decreases words@.len() - w,
    {
        push_u64_le(&mut out, words[w]);
        w = w + 1;
    }
    out
}

pub fn decode_for_u64(src: &[u8]) -> Option<Vec<u64>> {
    if src.len() < 5 || src[0] != CODEC_FOR_BITPACK {
        return None;
    }
    let count = match read_u32_le(src, 1) {
        Some(c) => c as usize,
        None => return None,
    };
    if count > 1048576usize {
        return None;
    }
    if count == 0 {
        if src.len() == 5 {
            return Some(Vec::new());
        } else {
            return None;
        }
    }
    if src.len() < 14 {
        return None;
    }
    let min_v = match read_u64_le(src, 5) {
        Some(x) => x,
        None => return None,
    };
    let bw = src[13];
    if bw > 64u8 {
        return None;
    }
    let rem_bytes = src.len() - 14;
    if rem_bytes % 8 != 0 {
        return None;
    }
    let word_cnt = rem_bytes / 8;
    if word_cnt > 2097152usize {
        return None;
    }
    let mut words: Vec<u64> = Vec::with_capacity(word_cnt);
    let mut w: usize = 0;
    while w < word_cnt
        invariant
            0 <= w <= word_cnt,
            word_cnt <= 2097152usize,
            14 + word_cnt * 8 == src@.len(),
        decreases word_cnt - w,
    {
        let wd = match read_u64_le(src, 14 + w * 8) {
            Some(x) => x,
            None => return None,
        };
        words.push(wd);
        w = w + 1;
    }
    let mut reader = BitReader::new(words.as_slice());
    let mut out: Vec<u64> = Vec::with_capacity(count);
    let mut i: usize = 0;
    while i < count
        invariant
            0 <= i <= count,
            bw <= 64u8,
            reader.wf(),
        decreases count - i,
    {
        let delta = match reader.read_bits(bw) {
            Some(x) => x,
            None => return None,
        };
        out.push(min_v.wrapping_add(delta));
        i = i + 1;
    }
    Some(out)
}

pub fn encode_dod_u64(vals: &[u64]) -> Vec<u8>
    requires vals@.len() <= 1048576usize,
{
    let n = vals.len();
    let mut out: Vec<u8> = Vec::new();
    out.push(CODEC_DELTA_DOD);
    push_u32_le(&mut out, n as u32);
    if n == 0 {
        return out;
    }
    push_u64_le(&mut out, vals[0]);
    if n == 1 {
        return out;
    }
    let mut prev = vals[0];
    let d0 = vals[1].wrapping_sub(prev) as i64;
    put_varint_u64(&mut out, zigzag_encode(d0));
    prev = vals[1];
    let mut prev_d = d0;
    let mut i: usize = 2;
    while i < n
        invariant
            2 <= i <= n,
            n == vals@.len(),
        decreases n - i,
    {
        let cur = vals[i];
        let d = cur.wrapping_sub(prev) as i64;
        let dod = d.wrapping_sub(prev_d);
        put_varint_u64(&mut out, zigzag_encode(dod));
        prev = cur;
        prev_d = d;
        i = i + 1;
    }
    out
}

pub fn decode_dod_u64(src: &[u8]) -> Option<Vec<u64>> {
    if src.len() < 5 || src[0] != CODEC_DELTA_DOD {
        return None;
    }
    let count = match read_u32_le(src, 1) {
        Some(c) => c as usize,
        None => return None,
    };
    if count > 1048576usize {
        return None;
    }
    if count == 0 {
        if src.len() == 5 {
            return Some(Vec::new());
        } else {
            return None;
        }
    }
    let v0 = match read_u64_le(src, 5) {
        Some(x) => x,
        None => return None,
    };
    let mut out: Vec<u64> = Vec::with_capacity(count);
    out.push(v0);
    if count == 1 {
        if src.len() == 13 {
            return Some(out);
        } else {
            return None;
        }
    }
    let (zz0, mut off) = match get_varint_u64(src, 13) {
        Some(p) => p,
        None => return None,
    };
    let mut prev_d = zigzag_decode(zz0);
    let mut prev = v0.wrapping_add(prev_d as u64);
    out.push(prev);
    let mut i: usize = 2;
    while i < count
        invariant
            2 <= i <= count,
            off <= src@.len(),
        decreases count - i,
    {
        let (zz, next_off) = match get_varint_u64(src, off) {
            Some(p) => p,
            None => return None,
        };
        off = next_off;
        let dod = zigzag_decode(zz);
        let d = prev_d.wrapping_add(dod);
        let cur = prev.wrapping_add(d as u64);
        out.push(cur);
        prev = cur;
        prev_d = d;
        i = i + 1;
    }
    if off != src.len() {
        return None;
    }
    Some(out)
}

fn trailing_zeros_u64(x: u64) -> (tz: u8)
    requires x != 0u64,
    ensures tz < 64u8,
{
    let mut v = x;
    let mut tz: u8 = 0u8;
    while (v & 1u64) == 0u64 && tz < 63u8
        invariant tz <= 63u8,
        decreases 63u8 - tz,
    {
        v = v >> 1u64;
        tz = tz + 1u8;
    }
    tz
}

fn leading_zeros_u64(x: u64) -> (lz: u8)
    requires x != 0u64,
    ensures lz < 64u8,
{
    let mut v = x;
    let mut lz: u8 = 0u8;
    while (v >> 63u64) == 0u64 && lz < 63u8
        invariant lz <= 63u8,
        decreases 63u8 - lz,
    {
        v = v << 1u64;
        lz = lz + 1u8;
    }
    lz
}

pub fn encode_gorilla_u64(vals: &[u64]) -> Vec<u8>
    requires vals@.len() <= 1048576usize,
{
    let n = vals.len();
    let mut out: Vec<u8> = Vec::new();
    out.push(CODEC_GORILLA_XOR);
    push_u32_le(&mut out, n as u32);
    if n == 0 {
        return out;
    }
    push_u64_le(&mut out, vals[0]);
    let mut prev = vals[0];
    let mut bw = BitWriter::new();
    let mut i: usize = 1;
    while i < n
        invariant
            1 <= i <= n,
            n == vals@.len(),
            bw.wf(),
        decreases n - i,
    {
        let cur = vals[i];
        let xor = cur ^ prev;
        if xor == 0u64 {
            bw.write_bits(0u64, 1u8);
        } else {
            let lz = leading_zeros_u64(xor);
            let tz = trailing_zeros_u64(xor);
            if lz + tz >= 16u8 && lz + tz < 64u8 {
                let sig = 64u8 - lz - tz;
                // tag '10' (bits 0..2 => value 1u64: bit0=1, bit1=0 => 0b01)
                bw.write_bits(1u64, 2u8);
                bw.write_bits(tz as u64, 6u8);
                bw.write_bits((sig - 1u8) as u64, 6u8);
                bw.write_bits(xor >> (tz as u64), sig);
            } else {
                // tag '11' (value 3u64) + raw 64-bit xor
                bw.write_bits(3u64, 2u8);
                bw.write_bits(xor, 64u8);
            }
        }
        prev = cur;
        i = i + 1;
    }
    let words = bw.finish();
    let mut w: usize = 0;
    while w < words.len()
        invariant 0 <= w <= words@.len(),
        decreases words@.len() - w,
    {
        push_u64_le(&mut out, words[w]);
        w = w + 1;
    }
    out
}

pub fn decode_gorilla_u64(src: &[u8]) -> Option<Vec<u64>> {
    if src.len() < 5 || src[0] != CODEC_GORILLA_XOR {
        return None;
    }
    let count = match read_u32_le(src, 1) {
        Some(c) => c as usize,
        None => return None,
    };
    if count > 1048576usize {
        return None;
    }
    if count == 0 {
        if src.len() == 5 {
            return Some(Vec::new());
        } else {
            return None;
        }
    }
    if src.len() < 13 {
        return None;
    }
    let v0 = match read_u64_le(src, 5) {
        Some(x) => x,
        None => return None,
    };
    let rem_bytes = src.len() - 13;
    if rem_bytes % 8 != 0 {
        return None;
    }
    let word_cnt = rem_bytes / 8;
    if word_cnt > 2097152usize {
        return None;
    }
    let mut words: Vec<u64> = Vec::with_capacity(word_cnt);
    let mut w: usize = 0;
    while w < word_cnt
        invariant
            0 <= w <= word_cnt,
            word_cnt <= 2097152usize,
            13 + word_cnt * 8 == src@.len(),
        decreases word_cnt - w,
    {
        let wd = match read_u64_le(src, 13 + w * 8) {
            Some(x) => x,
            None => return None,
        };
        words.push(wd);
        w = w + 1;
    }
    let mut out: Vec<u64> = Vec::with_capacity(count);
    out.push(v0);
    let mut prev = v0;
    let mut br = BitReader::new(words.as_slice());
    let mut i: usize = 1;
    while i < count
        invariant
            1 <= i <= count,
            br.wf(),
        decreases count - i,
    {
        let b0 = match br.read_bits(1u8) {
            Some(b) => b,
            None => return None,
        };
        let cur = if b0 == 0u64 {
            prev
        } else {
            let b1 = match br.read_bits(1u8) {
                Some(b) => b,
                None => return None,
            };
            if b1 == 0u64 {
                let tz = match br.read_bits(6u8) {
                    Some(x) => x as u8,
                    None => return None,
                };
                let sig_m1 = match br.read_bits(6u8) {
                    Some(x) => x as u8,
                    None => return None,
                };
                if tz >= 64u8 || sig_m1 >= 64u8 {
                    return None;
                }
                let sig = sig_m1 + 1u8;
                let payload = match br.read_bits(sig) {
                    Some(x) => x,
                    None => return None,
                };
                prev ^ (payload << (tz as u64))
            } else {
                let xor = match br.read_bits(64u8) {
                    Some(x) => x,
                    None => return None,
                };
                prev ^ xor
            }
        };
        out.push(cur);
        prev = cur;
        i = i + 1;
    }
    Some(out)
}

pub fn encode_dict_rle_u64(vals: &[u64]) -> Option<Vec<u8>>
    requires vals@.len() <= 1048576usize,
{
    let n = vals.len();
    let mut dict: Vec<u64> = Vec::new();
    let mut runs_idx: Vec<u32> = Vec::new();
    let mut runs_len: Vec<u32> = Vec::new();

    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == vals@.len(),
            runs_idx@.len() == runs_len@.len(),
            forall|k: int| 0 <= k < runs_idx@.len() ==> (runs_idx@[k] as int) < dict@.len(),
        decreases n - i,
    {
        let val = vals[i];
        let mut rlen: usize = 1;
        let rem_n = n - i;
        while rlen < rem_n && vals[i + rlen] == val && rlen < (u32::MAX as usize)
            invariant
                1 <= rlen <= rem_n,
                rem_n == n - i,
                n == vals@.len(),
            decreases rem_n - rlen,
        {
            rlen = rlen + 1;
        }
        let mut found: Option<u32> = None;
        let mut d: usize = 0;
        while d < dict.len()
            invariant
                0 <= d <= dict@.len(),
                found.is_some() ==> (found.unwrap() as int) < dict@.len(),
            decreases dict@.len() - d,
        {
            if dict[d] == val {
                found = Some(d as u32);
                break;
            }
            d = d + 1;
        }
        let idx = match found {
            Some(id) => id,
            None => {
                if dict.len() >= 4096usize {
                    return None;
                }
                let id = dict.len() as u32;
                dict.push(val);
                id
            }
        };
        runs_idx.push(idx);
        runs_len.push(rlen as u32);
        i = i + rlen;
    }

    let mut out: Vec<u8> = Vec::new();
    out.push(CODEC_DICT_RLE);
    push_u32_le(&mut out, n as u32);
    push_u32_le(&mut out, dict.len() as u32);
    let mut d: usize = 0;
    while d < dict.len()
        invariant 0 <= d <= dict@.len(),
        decreases dict@.len() - d,
    {
        push_u64_le(&mut out, dict[d]);
        d = d + 1;
    }
    push_u32_le(&mut out, runs_idx.len() as u32);
    let mut r: usize = 0;
    while r < runs_idx.len()
        invariant
            0 <= r <= runs_idx@.len(),
            runs_idx@.len() == runs_len@.len(),
        decreases runs_idx@.len() - r,
    {
        put_varint_u64(&mut out, runs_idx[r] as u64);
        put_varint_u64(&mut out, runs_len[r] as u64);
        r = r + 1;
    }
    Some(out)
}

pub fn decode_dict_rle_u64(src: &[u8]) -> Option<Vec<u64>> {
    if src.len() < 9 || src[0] != CODEC_DICT_RLE {
        return None;
    }
    let total_count = match read_u32_le(src, 1) {
        Some(c) => c as usize,
        None => return None,
    };
    if total_count > 1048576usize {
        return None;
    }
    let dict_len = match read_u32_le(src, 5) {
        Some(c) => c as usize,
        None => return None,
    };
    if dict_len > 4096usize || src.len() < 9 + dict_len * 8 + 4 {
        return None;
    }
    let mut dict: Vec<u64> = Vec::with_capacity(dict_len);
    let mut d: usize = 0;
    while d < dict_len
        invariant
            0 <= d <= dict_len,
            dict@.len() == d,
            dict_len <= 4096usize,
            9 + dict_len * 8 + 4 <= src@.len(),
        decreases dict_len - d,
    {
        let dv = match read_u64_le(src, 9 + d * 8) {
            Some(x) => x,
            None => return None,
        };
        dict.push(dv);
        d = d + 1;
    }
    let mut off = 9 + dict_len * 8;
    let run_cnt = match read_u32_le(src, off) {
        Some(c) => c as usize,
        None => return None,
    };
    if run_cnt > total_count {
        return None;
    }
    off = off + 4;
    let mut out: Vec<u64> = Vec::with_capacity(total_count);
    let mut r: usize = 0;
    while r < run_cnt
        invariant
            0 <= r <= run_cnt,
            off <= src@.len(),
            dict@.len() == dict_len,
            total_count <= 1048576usize,
            out@.len() <= total_count,
        decreases run_cnt - r,
    {
        let (idx_u64, o1) = match get_varint_u64(src, off) {
            Some(p) => p,
            None => return None,
        };
        let (len_u64, o2) = match get_varint_u64(src, o1) {
            Some(p) => p,
            None => return None,
        };
        off = o2;
        if idx_u64 >= (dict_len as u64) || len_u64 == 0u64 || len_u64 > (total_count as u64) {
            return None;
        }
        let val = dict[idx_u64 as usize];
        let rlen = len_u64 as usize;
        if rlen > total_count - out.len() {
            return None;
        }
        let mut k: usize = 0;
        while k < rlen
            invariant
                0 <= k <= rlen,
                out@.len() + (rlen - k) <= total_count,
            decreases rlen - k,
        {
            out.push(val);
            k = k + 1;
        }
        r = r + 1;
    }
    if off != src.len() || out.len() != total_count {
        return None;
    }
    Some(out)
}

pub fn decode_column_u64(src: &[u8]) -> Option<Vec<u64>> {
    if src.is_empty() {
        return None;
    }
    match src[0] {
        CODEC_RAW_U64 => decode_raw_u64(src),
        CODEC_FOR_BITPACK => decode_for_u64(src),
        CODEC_DELTA_DOD => decode_dod_u64(src),
        CODEC_GORILLA_XOR => decode_gorilla_u64(src),
        CODEC_DICT_RLE => decode_dict_rle_u64(src),
        _ => None,
    }
}

pub fn encode_best_u64(vals: &[u64]) -> Vec<u8>
    requires vals@.len() <= 1048576usize,
{
    let mut best = encode_raw_u64(vals);
    let cand_for = encode_for_u64(vals);
    if cand_for.len() < best.len() {
        best = cand_for;
    }
    let cand_dod = encode_dod_u64(vals);
    if cand_dod.len() < best.len() {
        best = cand_dod;
    }
    let cand_gor = encode_gorilla_u64(vals);
    if cand_gor.len() < best.len() {
        best = cand_gor;
    }
    if let Some(cand_dict) = encode_dict_rle_u64(vals) {
        if cand_dict.len() < best.len() {
            best = cand_dict;
        }
    }
    best
}

} // verus!
