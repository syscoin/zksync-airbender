#![cfg(feature = "prover")]
use cs::gkr_compiler::GKRCircuitArtifact;
use field::baby_bear::{base::BabyBearField, ext6::BabyBearExt6};
use prover::definitions::SecurityLevel;
use prover::gkr::prover_config::{
    example_configs::ethproofs_compression_config_for_2_23,
    pow_bits::{lookup_identity_degree, native_ext6::*},
    BaseSoundness, ProverConfig, ProximityRegime,
};
use std::{fs, path::Path};
use transcript::Blake2sTranscript;

const UNIFIED: &str = "unrolled_circuits/unified_reduced_machine";

fn fixture(name: &str) -> (GKRCircuitArtifact<BabyBearField>, ProverConfig) {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../circuit_defs")
        .join(name)
        .join("generated");
    let read = |f: &str| fs::read(dir.join(f)).unwrap();
    // Reuse the committed layout and GKR geometry. No PCS schedule is
    // exercised by this test. Select the 152-bit level explicitly below.
    (
        serde_json::from_slice(&read("layout.json")).unwrap(),
        serde_json::from_slice(&read("prover_config_sec_100_ethproofs_soundcalc.json")).unwrap(),
    )
}

#[test]
fn standard_layouts() {
    for (name, work) in [
        (UNIFIED, 2),
        ("unrolled_circuits/inits_and_teardowns", 0),
        ("unrolled_circuits/load_store_word_only", 1),
        ("unrolled_circuits/load_store_subword_only", 2),
        ("unrolled_circuits/add_sub_lui_auipc_mop", 1),
        ("unrolled_circuits/shift_binary", 2),
        ("unrolled_circuits/jump_branch_slt", 2),
        ("unrolled_circuits/mul_div_unsigned", 1),
        ("blake2_with_compression", 1),
        ("blake2_g_function", 1),
        ("bigint_with_control", 1),
        ("keccak_special5", 2),
        ("keccak_column_parity", 1),
        ("keccak_theta_rho", 1),
        ("keccak_chi5", 0),
    ] {
        let (c, mut cfg) = fixture(name);
        assert_eq!(cfg.security_level, SecurityLevel::Sec100);
        cfg.security_level = SecurityLevel::Sec152;
        let bits = lookup_pow_bits(&cfg, &c);
        assert_eq!(bits, work, "{name}");
        let d = lookup_identity_degree(&c) as u128;
        assert!(d * 729 <= 1u128 << (192 + bits - TARGET_BITS));
        println!("{name}: lookup degree {d}, work {bits}");
    }
}

#[test]
fn compression_lookup_and_memory() {
    let (c, _) = fixture(UNIFIED);
    let mut cfg = ethproofs_compression_config_for_2_23();
    assert_eq!(
        cfg.lookup_challenges_pow_bits::<_, _, Blake2sTranscript>(&c),
        14
    );
    cfg.security_level = SecurityLevel::Sec152;
    let bits = lookup_pow_bits(&cfg, &c);
    let d = lookup_identity_degree(&c) as u128;
    assert_eq!((d, bits), (2_302_283_530, 5));
    assert_eq!(
        bits,
        cfg.lookup_challenges_pow_bits::<_, _, Blake2sTranscript<false, BabyBearExt6>>(&c)
    );
    assert!((d * 729).pow(2) * 98 <= 1u128 << (2 * (192 + bits - TARGET_BITS)));
    let m = &c.memory_layout;
    let per = c.trace_len * (m.ram_access_sets.len() + 1 + m.teardown_sets.len());
    assert_eq!(
        (MAX_COMPRESSION_INSTANCES, per, MEMORY_POW_BITS),
        (3, 50_331_648, 19)
    );
    for (k, needed) in [(1, 1), (2, 5), (3, 9)] {
        let degree = k as u128 * per as u128 + 33;
        let charge = (4 * degree * 729).pow(2) * 98u128.pow(k);
        let cap = 1u128 << (2 * (192 + needed - TARGET_BITS));
        assert!(cap / 4 < charge && charge <= cap);
        assert!(needed <= MEMORY_POW_BITS as u32);
    }
}

#[test]
fn rejects_wrong_level_regime_or_shape() {
    let (mut c, mut cfg) = fixture(UNIFIED);
    let rejected =
        |cfg: &ProverConfig, c: &_| std::panic::catch_unwind(|| lookup_pow_bits(cfg, c)).is_err();
    assert!(rejected(&cfg, &c));
    cfg = ethproofs_compression_config_for_2_23();
    cfg.security_level = SecurityLevel::Sec152;
    cfg.base_soundness = BaseSoundness::Ethproofs(ProximityRegime::JohnsonBound { m: 4 });
    assert!(rejected(&cfg, &c));
    cfg.base_soundness = BaseSoundness::Ethproofs(ProximityRegime::JohnsonBound { m: 3 });
    c.memory_layout
        .teardown_sets
        .push(c.memory_layout.teardown_sets[0]);
    assert!(rejected(&cfg, &c));
}
