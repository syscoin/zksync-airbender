//! Check the native Ext6 statement with both inner proofs verified by the input producer.
#[path = "common/miri_stream.rs"]
mod miri_stream;

use full_statement_verifier::verifier_common::{
    self,
    blake2s_u32::BLAKE2S_DIGEST_SIZE_U32_WORDS,
    field::baby_bear::{base::BabyBearField, ext6::BabyBearExt6},
    prover::definitions::{GKRExternalChallenges, DEFAULT_CAP_SIZE},
    BlakeMode,
};
use miri_stream::{decode, miri_mock::verify_mocked, ERC20};

const INPUT: &[u8] = include_bytes!(concat!(
    env!(
        "AIRBENDER_MIRI_FSV_INPUT_DIR",
        "prepare native140_erc20.bin with the miri_input example"
    ),
    "/native140_erc20.bin"
));

#[test]
fn native140_erc20() {
    assert_eq!(verifier_common::BLAKE_MODE, BlakeMode::Software);
    let (expected, nds) = decode(INPUT);
    assert_eq!(expected, ERC20);
    assert_eq!(verify_mocked(nds), expected);
}

#[test]
#[should_panic(expected = "statement verifier left NDS words")]
fn rejects_trailing_statement_word() {
    verify_mocked(decode(INPUT).1.chain([0]));
}

#[test]
#[should_panic(expected = "partial input word")]
fn rejects_partial_statement_word() {
    let _ = decode(&INPUT[..INPUT.len() - 1]);
}

// Setup cap, registers and timestamps, PC and timestamp, then the Ext6 challenges.
const NUM_MACHINES: usize = DEFAULT_CAP_SIZE * BLAKE2S_DIGEST_SIZE_U32_WORDS
    + 3 * 32
    + 3
    + 6 * GKRExternalChallenges::<BabyBearField, BabyBearExt6>::TOTAL_CHALLENGES;

#[test]
#[should_panic(expected = "num_it_circuits >= 1")]
fn rejects_missing_initialization() {
    let mut nds: Vec<_> = decode(INPUT).1.collect();
    nds[NUM_MACHINES + 1] = 0;
    verify_mocked(nds.into_iter());
}

#[test]
#[should_panic(expected = "noncanonical mock field element")]
fn rejects_noncanonical_mock_field() {
    let mut nds: Vec<_> = decode(INPUT).1.collect();
    nds[NUM_MACHINES + 2] = BabyBearField::ORDER;
    verify_mocked(nds.into_iter());
}

#[test]
#[should_panic(expected = "mock challenge mismatch")]
fn rejects_mismatched_mock_challenge() {
    let mut nds: Vec<_> = decode(INPUT).1.collect();
    // Alter only the last coefficient of the recorded Ext6 challenge.
    let last = &mut nds[NUM_MACHINES + 2 + 5];
    *last = (*last + 1) % BabyBearField::ORDER;
    verify_mocked(nds.into_iter());
}
