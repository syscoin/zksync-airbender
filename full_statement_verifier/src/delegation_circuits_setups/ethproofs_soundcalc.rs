use verifier_common::prover::definitions::MerkleTreeCap;
use verifier_common::DelegationCircuitSetupData;

include!("../../../circuit_defs/setups/generated/delegation_parameters_ethproofs_soundcalc.rs");

pub const BASE_DELEGATION_CIRCUITS_SETUP_PARAMS: [DelegationCircuitSetupData<16>;
    crate::definitions::BASE_DELEGATION_TYPES.len()] = {
    let [blake, bigint, keccak, theta, parity, chi] = DELEGATION_CIRCUITS_SETUP_PARAMS;
    [
        blake,
        bigint,
        keccak,
        theta,
        parity,
        chi,
        include!("../../../circuit_defs/setups/generated/sha256_group4_native140.rs"),
    ]
};
