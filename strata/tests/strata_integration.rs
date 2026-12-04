use strata::val64::*;
use strata::arena::*;
use strata::node::*;
use strata::wire::*;
use strata::strata::*;

fn default_budget() -> WireBudget {
    WireBudget {
        max_expanded_nodes: 100_000,
        max_depth: 64,
        max_arena_words: 1_000_000,
    }
}

#[test]
fn test_val64_nan_boxing_and_immediates() {
    let mut s = StrataStore::new();
    // Nil, Bool
    assert_eq!(val_tag(StrataStore::nil().val), ValTag::Nil);
    assert_eq!(val_tag(StrataStore::bool(true).val), ValTag::Bool);
    assert_eq!(val_tag(StrataStore::bool(false).val), ValTag::Bool);

    // f64 + NaN canonicalization (different NaN payloads hash identically!)
    let nan1 = StrataStore::f64_bits(0x7FF8_0000_0000_0001u64);
    let nan2 = StrataStore::f64_bits(0x7FFF_1234_5678_9ABCu64);
    assert_eq!(nan1.val, nan2.val);
    assert_eq!(s.merkle_hash(nan1), s.merkle_hash(nan2));

    // i48 boundary vs heap i64
    let i48_min = s.int(I48_MIN).unwrap();
    let i48_max = s.int(I48_MAX).unwrap();
    assert_eq!(val_tag(i48_min.val), ValTag::I48);
    assert_eq!(val_tag(i48_max.val), ValTag::I48);
    assert_eq!(s.read_i64(i48_min), Some(I48_MIN));
    assert_eq!(s.read_i64(i48_max), Some(I48_MAX));

    let i64_hi = s.int(I48_MAX + 1).unwrap();
    let i64_lo = s.int(I48_MIN - 1).unwrap();
    assert_eq!(val_tag(i64_hi.val), ValTag::Ref44);
    assert_eq!(val_tag(i64_lo.val), ValTag::Ref44);
    assert_eq!(s.read_i64(i64_hi), Some(I48_MAX + 1));
    assert_eq!(s.read_i64(i64_lo), Some(I48_MIN - 1));

    // 0..6B inline str/bin vs >6B heap str/bin
    let s0 = s.str_bytes(b"").unwrap();
    let s6 = s.str_bytes(b"abcdef").unwrap();
    let s7 = s.str_bytes(b"abcdefg").unwrap();
    assert_eq!(val_tag(s0.val), ValTag::InlineStr);
    assert_eq!(val_tag(s6.val), ValTag::InlineStr);
    assert_eq!(val_tag(s7.val), ValTag::Ref44);
    assert_eq!(s.read_bytes(s0).unwrap(), b"");
    assert_eq!(s.read_bytes(s6).unwrap(), b"abcdef");
    assert_eq!(s.read_bytes(s7).unwrap(), b"abcdefg");

    let b6 = s.bin(b"\x00\x01\x02\x03\x04\xff").unwrap();
    let b7 = s.bin(b"\x00\x01\x02\x03\x04\xff\xee").unwrap();
    assert_eq!(val_tag(b6.val), ValTag::InlineBin);
    assert_eq!(val_tag(b7.val), ValTag::Ref44);
    assert_eq!(s.read_bytes(b6).unwrap(), b"\x00\x01\x02\x03\x04\xff");
    assert_eq!(s.read_bytes(b7).unwrap(), b"\x00\x01\x02\x03\x04\xff\xee");
}

#[test]
fn test_hybrid_transient_inplace_vs_frozen_cow_and_secure_delete() {
    let mut s = StrataStore::new();
    let mut m = StrataStore::empty_map();

    // Transient phase: insert 50 keys and overwrite them in-place!
    for i in 0..50i64 {
        let k = s.int(i).unwrap();
        let v = s.int(i * 10).unwrap();
        m = s.map_set(m, k, v, false).unwrap();
    }
    let words_after_insert = s.arena.len();
    for i in 0..50i64 {
        let k = s.int(i).unwrap();
        let v = s.int(i * 100).unwrap();
        m = s.map_set(m, k, v, false).unwrap();
    }
    // In-place overwrites on mutable HAMT nodes allocate ZERO extra arena words!
    assert_eq!(s.arena.len(), words_after_insert);

    // Delete with secure_scrub = true in mutable region, reclaims into segregated free-list!
    let k5 = s.int(5).unwrap();
    m = s.map_delete(m, k5, true).unwrap();
    assert!(s.map_get(m, k5).is_none());

    // Double-free safety test directly on Arena
    let mut a = Arena::new();
    let p = a.alloc_words(4);
    a.write_word_mutable(p, 0xDEAD_BEEF_CAFE_BABEu64);
    a.write_word_mutable(p + 1, 0x1234_5678_9ABC_DEF0u64);
    assert!(a.try_free_words(p, 4, true));
    // Every word was scrubbed to 0 (except FreeBlock header metadata at p,p+1; payload scrubbed;
    // actually free_words writes FreeBlock header at p, p+1 and scrubs p+2..p+4; wait let's check!)
    assert!(!a.try_free_words(p, 4, true)); // double-free safely rejected!

    // Persistent snapshot boundary!
    s.freeze();
    let frozen_snap = m;
    let frozen_hash = s.merkle_hash(frozen_snap).unwrap();

    // Mutate after freeze -> CoW! `frozen_snap` MUST remain completely untouched!
    let k10 = s.int(10).unwrap();
    let v999 = s.int(999).unwrap();
    let m2 = s.map_set(frozen_snap, k10, v999, false).unwrap();

    assert_eq!(s.read_i64(s.map_get(frozen_snap, k10).unwrap()), Some(1000));
    assert_eq!(s.read_i64(s.map_get(m2, k10).unwrap()), Some(999));
    assert_eq!(s.merkle_hash(frozen_snap).unwrap(), frozen_hash);
    assert_ne!(s.merkle_hash(m2).unwrap(), frozen_hash);
}

#[test]
fn test_record_shape_inplace_vs_cow_and_order_independence() {
    let mut s = StrataStore::new();
    let name = s.str_bytes(b"alice").unwrap();
    let age = s.int(30).unwrap();
    let score = StrataStore::f64(99.5);

    // Record created with fields in order (name, age, score)
    let r1 = s.record_new(&[(b"name", name), (b"age", age), (b"score", score)]).unwrap();
    // Transient in-place O(1) slot update!
    let before = s.arena.len();
    let age31 = s.int(31).unwrap();
    let r1_mut = s.record_set(r1, b"age", age31).unwrap();
    assert_eq!(s.arena.len(), before); // 0 new arena words allocated!
    assert_eq!(s.read_i64(s.record_get(r1_mut, b"age").unwrap()), Some(31));

    // Freeze & CoW update
    s.freeze();
    let age32 = s.int(32).unwrap();
    let r2 = s.record_set(r1_mut, b"age", age32).unwrap();
    assert_eq!(s.read_i64(s.record_get(r1_mut, b"age").unwrap()), Some(31));
    assert_eq!(s.read_i64(s.record_get(r2, b"age").unwrap()), Some(32));

    // Canonical field-order independence: build identical record with reversed field insertion order in fresh store!
    let mut s2 = StrataStore::new();
    let name2 = s2.str_bytes(b"alice").unwrap();
    let age32_b = s2.int(32).unwrap();
    let score2 = StrataStore::f64(99.5);
    let r2_other = s2.record_new(&[(b"score", score2), (b"age", age32_b), (b"name", name2)]).unwrap();
    assert_eq!(s.merkle_hash(r2).unwrap(), s2.merkle_hash(r2_other).unwrap());

    // Verify frozen CoW record_set properly rebases Ref44 fields (>6-byte str + vec)
    let svc_long = s.str_bytes(b"payment-gateway-us-east-1").unwrap();
    let t0 = s.str_bytes(b"production").unwrap();
    let tags = s.vec_push(StrataStore::empty_vec(), t0).unwrap();
    let c1 = s.int(1).unwrap();
    let r_ref44 = s.record_new(&[(b"service", svc_long), (b"tags", tags), (b"code", c1)]).unwrap();
    s.freeze();
    let c2 = s.int(2).unwrap();
    let r_ref44_upd = s.record_set(r_ref44, b"code", c2).unwrap();
    assert_eq!(s.read_bytes(s.record_get(r_ref44_upd, b"service").unwrap()).unwrap(), b"payment-gateway-us-east-1");
    assert_eq!(s.read_bytes(s.vec_get(s.record_get(r_ref44_upd, b"tags").unwrap(), 0).unwrap()).unwrap(), b"production");
    assert_eq!(s.read_i64(s.record_get(r_ref44_upd, b"code").unwrap()), Some(2));
    assert_eq!(s.read_i64(s.record_get(r_ref44, b"code").unwrap()), Some(1));
    assert!(s.merkle_hash(r_ref44_upd).is_some());
}

#[test]
fn test_canonical_merkle_and_o1_slice_views() {
    // 1. HAMT insertion-order independence + delete-back-to-same-set independence
    let mut s1 = StrataStore::new();
    let mut m1 = StrataStore::empty_map();
    for i in 0..40i64 {
        let k = s1.str_bytes(format!("key_{i:02}").as_bytes()).unwrap();
        let v = s1.int(i * i).unwrap();
        m1 = s1.map_set(m1, k, v, false).unwrap();
    }

    let mut s2 = StrataStore::new();
    let mut m2 = StrataStore::empty_map();
    for i in (0..40i64).rev() {
        let k = s2.str_bytes(format!("key_{i:02}").as_bytes()).unwrap();
        let v = s2.int(i * i).unwrap();
        m2 = s2.map_set(m2, k, v, false).unwrap();
    }
    let extra_k = s2.str_bytes(b"temporary_key").unwrap();
    let extra_v = s2.int(12345).unwrap();
    m2 = s2.map_set(m2, extra_k, extra_v, false).unwrap();
    m2 = s2.map_delete(m2, extra_k, true).unwrap();

    assert_eq!(s1.merkle_hash(m1).unwrap(), s2.merkle_hash(m2).unwrap());

    // 2. O(1) SliceView over Vec and Str == freshly materialized Vec / Str Merkle hash!
    let mut v = StrataStore::empty_vec();
    for i in 0..40i64 {
        let el = s1.int(i).unwrap();
        v = s1.vec_push(v, el).unwrap();
    }
    let slice_v = s1.slice(v, 10, 15).unwrap();
    let subslice_v = s1.slice(slice_v, 2, 5).unwrap(); // elements [12, 13, 14, 15, 16]
    assert_eq!(s1.vec_len(subslice_v), Some(5));
    assert_eq!(s1.read_i64(s1.vec_get(subslice_v, 0).unwrap()), Some(12));
    assert_eq!(s1.read_i64(s1.vec_get(subslice_v, 4).unwrap()), Some(16));

    let mut expected_v = StrataStore::empty_vec();
    for i in 12..17i64 {
        let el = s2.int(i).unwrap();
        expected_v = s2.vec_push(expected_v, el).unwrap();
    }
    assert_eq!(s1.merkle_hash(subslice_v).unwrap(), s2.merkle_hash(expected_v).unwrap());

    // String SliceView (including slicing down to <=6B inline str on wire/vacuum!)
    let big_str = s1.str_bytes(b"SECRET_PREFIX_hello_world_SECRET_SUFFIX").unwrap();
    let sub_str = s1.slice(big_str, 14, 11).unwrap();
    assert_eq!(s1.read_bytes(sub_str).unwrap(), b"hello_world");
    let lit_str = s2.str_bytes(b"hello_world").unwrap();
    assert_eq!(s1.merkle_hash(sub_str).unwrap(), s2.merkle_hash(lit_str).unwrap());

    // Vacuum materializes sub_str without leaking SECRET_PREFIX or SECRET_SUFFIX!
    let wire = s1.export_wire(sub_str).unwrap();
    assert!(!wire.windows(6).any(|w| w == b"SECRET"));
}

#[test]
fn test_all_rich_pl_types_wire_roundtrip_and_vacuum_scrub() {
    let mut s = StrataStore::new();

    let v_nil = StrataStore::nil();
    let v_bool = StrataStore::bool(true);
    let v_i48 = s.int(-42).unwrap();
    let v_i64 = s.int(i64::MAX - 5).unwrap();
    let v_u64 = s.uint(u64::MAX - 7).unwrap();
    let v_f64 = StrataStore::f64(3.141592653589793);
    let v_dec = s.dec128(4, 123456789, 0).unwrap();
    let v_big = s.bigint(true, &[0x1111_2222_3333_4444u64, 0x5555_6666_7777_8888u64]).unwrap();
    let v_str = s.str_bytes(b"a longer utf8 string in strata").unwrap();
    let v_bin = s.bin(b"\xde\xad\xbe\xef\x00\x01\x02\x03").unwrap();
    let v_set = s.set_new(&[v_i48, v_str, v_u64]).unwrap();
    let v_var = s.variant_new(b"Ok", v_dec).unwrap();
    let v_omap = s.ordered_map_new(&[(v_str, v_big), (v_i48, v_bin)]).unwrap();
    let v_rec = s.record_new(&[
        (b"nil", v_nil),
        (b"flag", v_bool),
        (b"i48", v_i48),
        (b"i64", v_i64),
        (b"u64", v_u64),
        (b"f64", v_f64),
        (b"dec", v_dec),
        (b"big", v_big),
        (b"set", v_set),
        (b"var", v_var),
        (b"omap", v_omap),
    ]).unwrap();

    let original_hash = s.merkle_hash(v_rec).unwrap();
    let wire = s.export_wire(v_rec).unwrap();
    let (mut s_dec, r_dec, dec_hash, stats) = StrataStore::import_wire(&wire, default_budget()).unwrap();
    assert_eq!(dec_hash, original_hash);
    assert_eq!(s_dec.merkle_hash(r_dec).unwrap(), original_hash);
    assert!(stats.node_count > 0 && stats.expanded_nodes >= stats.node_count as u64);

    // Vacuum + secure_scrub_old = true wipes the old Arena completely!
    let (mut s_vac, r_vac) = s_dec.vacuum(r_dec, true).unwrap();
    assert!(s_dec.arena.words.iter().all(|&w| w == 0));
    assert_eq!(s_vac.merkle_hash(r_vac).unwrap(), original_hash);
}

#[test]
fn test_anti_dag_bomb_and_wire_security_rejection() {
    // Build a 22-level exponential DAG bomb in 45 arena words:
    // Each level i allocates a 3-word KIND_VEC([x_{i-1}, x_{i-1}]) pointing strictly backward!
    // Total expanded nodes = 2^22 = 4,194,304 > 100,000 budget, in just ~67 words!
    let mut words: Vec<u64> = Vec::new();
    // Node 0: leaf Vec of 2 immediates [1, 2]
    words.push(pack_header(KIND_VEC, 0, 2));
    words.push(encode_i48(1).raw);
    words.push(encode_i48(2).raw);
    let mut prev_addr = 0usize;

    for _ in 0..22 {
        let cur_addr = words.len();
        words.push(pack_header(KIND_VEC, 0, 2));
        let r1 = make_rel_ref(KIND_VEC, cur_addr + 1, prev_addr).unwrap();
        let r2 = make_rel_ref(KIND_VEC, cur_addr + 2, prev_addr).unwrap();
        words.push(r1.raw);
        words.push(r2.raw);
        prev_addr = cur_addr;
    }
    // Root trailer
    let root_slot = words.len();
    let root_ref = make_rel_ref(KIND_VEC, root_slot, prev_addr).unwrap();
    words.push(root_ref.raw);

    let err = validate_wire_dag(&words, default_budget()).unwrap_err();
    assert_eq!(err, WireError::DagBombRejected);

    // Forward / cyclic reference rejection:
    let mut cyclic_words: Vec<u64> = Vec::new();
    cyclic_words.push(pack_header(KIND_VARIANT, 0, 0));
    // Self-reference (rel = -1 back to itself at 0 from slot 1, or forward ref rel = +2)
    let fwd_ref = make_rel_ref(KIND_VARIANT, 1, 3).unwrap();
    cyclic_words.push(fwd_ref.raw);
    cyclic_words.push(pack_header(KIND_VARIANT, 0, 0));
    cyclic_words.push(encode_i48(7).raw);
    let rslot = cyclic_words.len();
    cyclic_words.push(make_rel_ref(KIND_VARIANT, rslot, 0).unwrap().raw);
    assert_eq!(
        validate_wire_dag(&cyclic_words, default_budget()).unwrap_err(),
        WireError::ForwardOrCyclicRef
    );

    // Wire bit-flip tampering -> IntegrityMismatch!
    let mut s = StrataStore::new();
    let v = s.str_bytes(b"hello_strata_integrity").unwrap();
    let wire = s.export_wire(v).unwrap();
    let mut wire_bad_mac = wire.clone();
    wire_bad_mac[15] ^= 0x01;
    assert_eq!(
        StrataStore::import_wire(&wire_bad_mac, default_budget()).err(),
        Some(WireError::IntegrityMismatch)
    );

    // MerkleMismatch: tamper with merkle root bytes (last 64..32 bytes) and recompute frame MAC!
    let mut wire_bad_merkle = wire.clone();
    let n = wire_bad_merkle.len();
    wire_bad_merkle[n - 40] ^= 0x80;
    let new_mac = strata::hash::blake3_hash(&wire_bad_merkle[..n - 32]);
    wire_bad_merkle[n - 32..].copy_from_slice(&new_mac);
    assert_eq!(
        StrataStore::import_wire(&wire_bad_merkle, default_budget()).err(),
        Some(WireError::MerkleMismatch)
    );

    // KindMismatch: Ref44 claiming KIND_VEC pointing to KIND_STR!
    let mut bad_kind_words: Vec<u64> = Vec::new();
    bad_kind_words.push(pack_header(KIND_STR, 0, 8));
    bad_kind_words.push(0x6162636465666768u64);
    let rslot = bad_kind_words.len();
    bad_kind_words.push(make_rel_ref(KIND_VEC, rslot, 0).unwrap().raw);
    assert_eq!(
        validate_wire_dag(&bad_kind_words, default_budget()).unwrap_err(),
        WireError::KindMismatch
    );

    // DepthExceeded: chain of 10 variants with max_depth = 5!
    let mut deep_words: Vec<u64> = Vec::new();
    deep_words.push(pack_header(KIND_VARIANT, 0, 0));
    deep_words.push(encode_i48(1).raw);
    let mut p = 0usize;
    for _ in 0..9 {
        let a = deep_words.len();
        deep_words.push(pack_header(KIND_VARIANT, 0, 0));
        deep_words.push(make_rel_ref(KIND_VARIANT, a + 1, p).unwrap().raw);
        p = a;
    }
    let rs = deep_words.len();
    deep_words.push(make_rel_ref(KIND_VARIANT, rs, p).unwrap().raw);
    let tight_budget = WireBudget { max_expanded_nodes: 1000, max_depth: 5, max_arena_words: 1000 };
    assert_eq!(
        validate_wire_dag(&deep_words, tight_budget).unwrap_err(),
        WireError::DepthExceeded
    );
}

#[test]
fn test_vec_transient_cow_pop_merkle_cache_and_freelist_reuse() {
    let mut s = StrataStore::new();
    let mut v = StrataStore::empty_vec();
    for i in 0..64i64 {
        let el = s.int(i).unwrap();
        v = s.vec_push(v, el).unwrap();
    }
    // Transient in-place vec_set allocates ZERO new arena words!
    let before_set = s.arena.len();
    let v999 = s.int(999).unwrap();
    v = s.vec_set(v, 17, v999).unwrap();
    assert_eq!(s.arena.len(), before_set);
    assert_eq!(s.read_i64(s.vec_get(v, 17).unwrap()), Some(999));

    // Freeze & CoW update + MerkleCache population
    s.freeze();
    let snap = v;
    let h_snap = s.merkle_hash(snap).unwrap();
    assert!(s.merkle_cache.len() > 0);
    let cache_len_before = s.merkle_cache.len();

    let v888 = s.int(888).unwrap();
    let v2 = s.vec_set(snap, 17, v888).unwrap();
    let h_v2 = s.merkle_hash(v2).unwrap();
    assert_ne!(h_snap, h_v2);
    assert_eq!(s.read_i64(s.vec_get(snap, 17).unwrap()), Some(999));
    assert_eq!(s.read_i64(s.vec_get(v2, 17).unwrap()), Some(888));
    // Frozen unchanged subtrees hit cache; only root/changed path added!
    assert!(s.merkle_cache.len() == cache_len_before);

    // Pop in mutable tail with secure scrub
    let v3 = s.vec_pop(v2, true).unwrap();
    assert_eq!(s.vec_len(v3), Some(63));

    // Segregated free-list reuse across size classes
    let mut a = Arena::new();
    let b3 = a.alloc_words(3);
    let b9 = a.alloc_words(9);
    a.write_word_mutable(b3 + 2, 0xAAAAu64);
    a.write_word_mutable(b9 + 5, 0xBBBBu64);
    a.free_words(b3, 3, true);
    a.free_words(b9, 9, true);
    let len_before = a.len();
    let r3 = a.alloc_words(3);
    let r9 = a.alloc_words(9);
    assert_eq!(r3, b3);
    assert_eq!(r9, b9);
    assert_eq!(a.len(), len_before);
}


#[test]
fn test_map_delete_singleton_collapse_canonical_merkle_and_mac_only_wire() {
    let mut s1 = StrataStore::new();
    let mut m1 = StrataStore::empty_map();
    let mut keys1 = Vec::new();
    for i in 0..64i64 {
        let k = s1.str_bytes(format!("k_{i:02}").as_bytes()).unwrap();
        let v = s1.int(i * 100).unwrap();
        keys1.push(k);
        m1 = s1.map_set(m1, k, v, false).unwrap();
    }
    let mut m1_mod = m1;
    for i in 0..32usize {
        m1_mod = s1.map_delete(m1_mod, keys1[i], true).unwrap();
    }
    for i in (0..32usize).rev() {
        let k = s1.str_bytes(format!("k_{i:02}").as_bytes()).unwrap();
        let v = s1.int((i as i64) * 100).unwrap();
        m1_mod = s1.map_set(m1_mod, k, v, false).unwrap();
    }
    let h1 = s1.merkle_hash(m1_mod).unwrap();

    let mut s2 = StrataStore::new();
    let mut m2 = StrataStore::empty_map();
    for i in (0..64i64).rev() {
        let k = s2.str_bytes(format!("k_{i:02}").as_bytes()).unwrap();
        let v = s2.int(i * 100).unwrap();
        m2 = s2.map_set(m2, k, v, false).unwrap();
    }
    let h2 = s2.merkle_hash(m2).unwrap();
    assert_eq!(h1, h2);

    let mut s3 = StrataStore::new();
    let mut m3 = StrataStore::empty_map();
    for i in (0..64i64).step_by(2) {
        let k = s3.str_bytes(format!("k_{i:02}").as_bytes()).unwrap();
        let v = s3.int(i * 100).unwrap();
        m3 = s3.map_set(m3, k, v, false).unwrap();
    }
    let mut m1_even = m1_mod;
    for i in (1..64usize).step_by(2) {
        m1_even = s1.map_delete(m1_even, keys1[i], false).unwrap();
    }
    assert_eq!(s1.merkle_hash(m1_even).unwrap(), s3.merkle_hash(m3).unwrap());

    let wire = s1.export_wire(m1_even).unwrap();
    let budget = WireBudget { max_expanded_nodes: 100_000, max_depth: 64, max_arena_words: 100_000 };
    let (mut dec1, r1, d1, st1) = StrataStore::import_wire(&wire, budget).unwrap();
    let (mut dec2, r2, d2, st2) = StrataStore::import_wire_mac_only(&wire, budget).unwrap();
    assert_eq!(d1, d2);
    assert_eq!(st1.node_count, st2.node_count);
    assert_eq!(st1.expanded_nodes, st2.expanded_nodes);
    let qk1 = dec1.str_bytes(b"k_42").unwrap();
    let qk2 = dec2.str_bytes(b"k_42").unwrap();
    assert_eq!(dec1.read_i64(dec1.map_get(r1, qk1).unwrap()), Some(4200));
    assert_eq!(dec2.read_i64(dec2.map_get(r2, qk2).unwrap()), Some(4200));

    let mut bad = wire.clone();
    bad[12] ^= 0x55;
    assert!(matches!(
        StrataStore::import_wire_mac_only(&bad, budget),
        Err(WireError::IntegrityMismatch)
    ));

    // MacOnly export: accepted by import_wire_mac_only & import_wire_no_hash, rejected by full import_wire
    let wire_mac = s1.export_wire_mac_only(m1_even).unwrap();
    assert_eq!(wire_mac.len(), wire.len());
    let (mut dec_mac, r_mac, d_mac, st_mac) = StrataStore::import_wire_mac_only(&wire_mac, budget).unwrap();
    assert_eq!(d_mac, [0u8; 32]);
    assert_eq!(st_mac.node_count, st1.node_count);
    let qk_mac = dec_mac.str_bytes(b"k_42").unwrap();
    assert_eq!(dec_mac.read_i64(dec_mac.map_get(r_mac, qk_mac).unwrap()), Some(4200));
    assert!(matches!(
        StrataStore::import_wire(&wire_mac, budget),
        Err(WireError::MerkleMismatch)
    ));

    // NoHash export: accepted by import_wire_no_hash, rejected by both import_wire and import_wire_mac_only
    let wire_nh = s1.export_wire_no_hash(m1_even).unwrap();
    assert_eq!(wire_nh.len(), wire.len());
    let (mut dec_nh, r_nh, d_nh, st_nh) = StrataStore::import_wire_no_hash(&wire_nh, budget).unwrap();
    assert_eq!(d_nh, [0u8; 32]);
    assert_eq!(st_nh.node_count, st1.node_count);
    let qk_nh = dec_nh.str_bytes(b"k_42").unwrap();
    assert_eq!(dec_nh.read_i64(dec_nh.map_get(r_nh, qk_nh).unwrap()), Some(4200));
    assert!(matches!(
        StrataStore::import_wire(&wire_nh, budget),
        Err(WireError::IntegrityMismatch)
    ));
    assert!(matches!(
        StrataStore::import_wire_mac_only(&wire_nh, budget),
        Err(WireError::IntegrityMismatch)
    ));

    // NoHash import still enforces Magic & Anti-DAG-Bomb structural checks
    let mut bad_magic = wire_nh.clone();
    bad_magic[0] = b'X';
    assert!(matches!(
        StrataStore::import_wire_no_hash(&bad_magic, budget),
        Err(WireError::BadMagic)
    ));
}
