#![cfg(all(feature = "verifiers", feature = "host_utils"))]

use full_statement_verifier::host_utils::native_verify_unified_in_mode;
use full_statement_verifier::imports::ethproofs_soundcalc::unified_reduced_machine;
use full_statement_verifier::native_count::Count;
use proof_fixtures::native_erc20;
use prover::definitions::{SoundnessMode, DEFAULT_CAP_SIZE};
use verifier_common::blake2s_u32::BLAKE2S_DIGEST_SIZE_U32_WORDS;
use verifier_common::errors::DebugErrorCreator;
use verifier_common::field::baby_bear::{base::BabyBearField, ext6::BabyBearExt6};

const MODE: SoundnessMode = SoundnessMode::EthproofsSoundnessCalc;
const CAP: usize = DEFAULT_CAP_SIZE * BLAKE2S_DIGEST_SIZE_U32_WORDS;

// Use the verifier to delimit the exact machine proof in the flat native stream.
fn machine_proof(words: &[u32]) -> std::ops::Range<usize> {
    let mut input = words[CAP + 32 * 3 + 3..].iter().copied();
    let challenges =
        verifier_common::read_external_challenges::<BabyBearField, BabyBearExt6, _>(&mut input);
    assert_eq!([input.next(), input.next()], [Some(1), Some(1)]);
    let start = words.len() - input.len();
    unified_reduced_machine::verify::<_, DebugErrorCreator>(&challenges, &mut input).unwrap();
    start..words.len() - input.len()
}

fn rejects(words: Vec<u32>) {
    assert!(native_verify_unified_in_mode(words, false, MODE).is_err());
}

#[test]
fn unified_recursion_layer_accepts_valid_proof() {
    let (_, raw) = native_verify_unified_in_mode(native_erc20(), false, MODE).unwrap();
    assert_eq!(Count::decode(raw), ([0, 2, 0, 3], 54));
}

#[test]
fn packed_sidecar_preserves_native_outputs_and_recursion_counts() {
    use full_statement_verifier::native_sidecar::{encode, verify};

    let words = native_erc20();
    let wire = encode(&words).unwrap();
    assert_eq!(wire.len(), 1_272_278);
    assert!(wire.len() < words.len() * 4);
    assert_eq!(
        verify(&wire).unwrap(),
        native_verify_unified_in_mode(words, false, MODE).unwrap()
    );
    assert!(verify(&wire[..wire.len() - 1]).is_none());
    assert!(verify(&[wire.as_slice(), &[0]].concat()).is_none());
}

#[test]
fn unified_recursion_layer_rejects_corrupted_stream() {
    let mut words = native_erc20();
    let i = CAP + (words.len() - CAP) / 2;
    words[i] ^= 0x5555_5555;
    rejects(words);
}

#[test]
fn rejects_corrupted_setup_cap() {
    let mut words = native_erc20();
    words[CAP / 2] ^= 0x5555_5555;
    rejects(words);
}

#[test]
fn rejects_tampered_final_register_state() {
    let mut words = native_erc20();
    words[CAP + 3] ^= 0x5555_5555;
    rejects(words);
}

#[test]
fn rejects_num_it_circuits_zero() {
    let mut words = native_erc20();
    let start = machine_proof(&words).start;
    words[start - 1] = 0;
    rejects(words);
}

#[test]
fn rejects_num_it_circuits_exceeds_num_circuits() {
    let mut words = native_erc20();
    let start = machine_proof(&words).start;
    words[start - 1] = 2;
    rejects(words);
}

#[test]
fn rejects_duplicated_multi_instance() {
    let mut words = native_erc20();
    let proof = machine_proof(&words);
    words[proof.start - 2..proof.start].fill(2);
    words.splice(proof.end..proof.end, words[proof].to_vec());
    rejects(words);
}
