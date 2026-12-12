#![cfg(feature = "prover")]

use field::baby_bear::{
    base::BabyBearField as F, ext2::BabyBearExt2 as E2, ext4::BabyBearExt4 as E4,
    ext6::BabyBearExt6 as E6,
};
use field::{BaseField, Field};
use prover::definitions::GKRExternalChallenges;
use transcript::{Blake2sTranscript, Seed, Transcript};
use worker::Worker;

type T6 = Blake2sTranscript<false, E6>;
type T4 = Blake2sTranscript<false>;
type Memory = GKRExternalChallenges<F, E6>;
const SEED: Seed = Seed([0, 1, 2, 3, 4, 5, 6, 7]);

#[test]
fn ext6_memory_matches_hashlib_and_default_ext4() {
    // Independent hashlib.blake2s vector. D0 = H(LE32(seed) || LE64(113)),
    // D(i+1) = H(Di). Skip only D0's PoW word, then reduce LE words modulo p.
    let expected: [u32; 42] = [
        1954189278, 740510400, 466479509, 1328951953, 3689593, 954415533, 1295660316, 1572254850,
        251960861, 1645076310, 596322309, 2004485047, 79875573, 1157599689, 1004276739, 1864270929,
        1562802496, 1363113297, 60522790, 251129902, 63609524, 1239466280, 751104246, 1245286426,
        1190162243, 1422225396, 2004618003, 22771607, 1883026202, 256967258, 1848393834,
        1788662844, 1240995047, 1081401965, 663945944, 62053896, 1136801191, 1601803642, 530472556,
        1119201575, 1568762628, 1539503268,
    ];
    let mass = T6::CHALLENGE_POINT_MASS;
    assert_eq!(
        (mass.random_bits, mass.max_preimages, mass.max_pow_bits),
        (192, 729, 32)
    );
    let worker = Worker::new_with_num_threads(1);
    let mut draws = [E6::ZERO; Memory::TOTAL_CHALLENGES];
    let (last, nonce) = T6::draw_random_field_elements_with_pow(&SEED, 8, &mut draws, &worker);
    assert_eq!(nonce, 113);
    assert_eq!(
        last.0,
        [
            1119201575, 1568762628, 1539503268, 899300201, 4074209093, 4014592104, 2995523490,
            2023094216
        ]
    );
    let memory = Memory::draw_from_blake_transcript_seed(SEED, 8, nonce);
    assert_eq!(Memory::from_slice(&draws), memory);
    assert_eq!(memory.flatten_into_fixed_size_buffer::<42>(), expected);
    for x in draws {
        let mut product = x;
        product.mul_assign(&x.inverse().unwrap());
        assert_eq!(product, E6::ONE);
    }

    let mut legacy = [E4::ZERO; Memory::TOTAL_CHALLENGES];
    let (_, legacy_nonce) = T4::draw_random_field_elements_with_pow(&SEED, 8, &mut legacy, &worker);
    assert_eq!(legacy_nonce, nonce);
    let old = GKRExternalChallenges::<F, E4>::from_slice(&legacy);
    assert_eq!(
        old.flatten_into_fixed_size_buffer::<28>().as_slice(),
        &expected[..28]
    );
    let mut changed = SEED;
    changed.0[0] ^= 1;
    for (seed, bad) in [(SEED, nonce ^ 1), (changed, nonce)] {
        assert!(
            std::panic::catch_unwind(|| Memory::draw_from_blake_transcript_seed(seed, 8, bad))
                .is_err()
        );
    }
}

#[test]
fn ext6_no_pow_keeps_first_word() {
    let mut seed = SEED;
    let mut draws = [E6::ZERO; Memory::TOTAL_CHALLENGES];
    T6::draw_random_field_elements(&mut seed, &mut draws);
    let memory = Memory::draw_from_blake_transcript_seed(SEED, 0, 0);
    assert_eq!(Memory::from_slice(&draws), memory);
    assert_eq!(&memory.flatten_into_fixed_size_buffer::<42>()[..8], &SEED.0);
}

#[test]
fn ext6_tower_is_irreducible() {
    let p = F::ORDER;
    let nr = <F as BaseField<2>>::NON_RESIDUE;
    assert_eq!(nr, F::new(11));
    assert_eq!(nr.pow((p - 1) / 2), F::MINUS_ONE);
    // A cube in Fp2 would have cube norm in Fp. N(1 + sqrt(11)) = -10.
    let c = <E2 as BaseField<3>>::NON_RESIDUE;
    assert_eq!(c, E2::new(F::ONE, F::ONE));
    assert_eq!(c.pow(p + 1), E2::new(F::new(p - 10), F::ZERO));
    assert_ne!(F::new(p - 10).pow((p - 1) / 3), F::ONE);
    let v = E6::new(E2::ZERO, E2::ONE, E2::ZERO);
    assert_eq!(v.pow(3), E6::new(c, E2::ZERO, E2::ZERO));
    assert!(E6::ZERO.inverse().is_none());
}

#[test]
fn batching_charges_sampler_bias() {
    use prover::gkr::prover_config::pow_bits::{
        batched_proximity_check_pow_bits, challenge_field_size_log2,
    };
    assert_eq!(challenge_field_size_log2::<F, E6>(), 185);
    // 182 - log2(2^23 * 8 * 128) leaves 149. Johnson list losses
    // are budgeted separately by SoundCalc, never by this UDR formula.
    assert_eq!(
        batched_proximity_check_pow_bits::<F, E6>(152, 23, 3, 128),
        3
    );
    assert_eq!(
        batched_proximity_check_pow_bits::<F, E6>(140, 23, 3, 128),
        0
    );
    assert_eq!(
        batched_proximity_check_pow_bits::<F, E4>(100, 22, 4, 106),
        10
    );
}
