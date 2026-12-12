//! Only the native experiment is linked in this scratch workspace.

pub mod ethproofs_soundcalc;

pub type UnrolledCircuitOutput = ethproofs_soundcalc::add_sub_lui_auipc_mop::ConcreteVerifierOutput;
pub type InitsAndTeardownsCircuitOutput =
    ethproofs_soundcalc::inits_and_teardowns::ConcreteVerifierOutput;
pub type DelegationCircuitOutput =
    ethproofs_soundcalc::blake2_with_extended_control::ConcreteVerifierOutput;
pub type UnifiedCircuitOutput =
    ethproofs_soundcalc::unified_reduced_machine::ConcreteVerifierOutput;

#[path = "unified_reduced_machine_sec_100_compression_ethproofs_soundcalc.rs"]
pub mod native140_compression;

/// The unified verifier output at setup cap `CAP`: the standard verifier's
/// shape (`UnifiedCircuitOutput` at [`prover::definitions::DEFAULT_CAP_SIZE`])
/// and the compression verifier's at its generated `CAP_SIZE`.
pub type UnifiedCircuitOutputWithCap<const CAP: usize> = verifier_common::VerifierOutput<
    verifier_common::field::baby_bear::ext6::BabyBearExt6,
    { ethproofs_soundcalc::unified_reduced_machine::INIT_AND_TEARDOWN_SETS },
    CAP,
    { ethproofs_soundcalc::unified_reduced_machine::NUM_MEMORY_COMMITS },
    { ethproofs_soundcalc::unified_reduced_machine::NUM_SETUP_COMMITS },
>;
const _: () = assert!(
    native140_compression::INIT_AND_TEARDOWN_SETS
        == ethproofs_soundcalc::unified_reduced_machine::INIT_AND_TEARDOWN_SETS
);
const _: () = assert!(
    native140_compression::NUM_MEMORY_COMMITS
        == ethproofs_soundcalc::unified_reduced_machine::NUM_MEMORY_COMMITS
);
const _: () = assert!(
    native140_compression::NUM_SETUP_COMMITS
        == ethproofs_soundcalc::unified_reduced_machine::NUM_SETUP_COMMITS
);
