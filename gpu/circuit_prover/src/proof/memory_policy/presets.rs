use super::{PartialTreePolicy, ProofMemoryPolicy};
use crate::upstream::ProofProfile;
use gpu_trace::witness::circuit_type::{CircuitType, UnrolledCircuitType};

use crate::baby_bear::presets::{compression, generated};
use crate::proth120::presets as l1_wrap;

/// Arena bytes kept free for the next request's inputs while a proof runs:
/// the largest full-capacity input bundle of any supported circuit, rounded up.
// The 2^24 unified input needs 2,004 main blocks, plus a separate small pool.
pub const INPUTS_RESERVE_BYTES: usize = 2004 << 20;

pub(crate) const PRESET_ARENA_BYTES: &[usize] = &[22548578304, 32212254720];

pub fn select_arena_bytes(available: usize) -> usize {
    PRESET_ARENA_BYTES
        .iter()
        .rev()
        .copied()
        .find(|&bytes| bytes <= available)
        .unwrap_or_else(|| panic!("no memory preset fits in {available} available arena bytes"))
}

/// `ProofProfile::CompressionFinal` and `UnrolledCircuitType::Unified22` imply each
/// other. Only the distinct 2^23 geometry may use step compression.
pub(crate) fn is_compression(circuit: CircuitType, profile: ProofProfile) -> bool {
    const UNIFIED22: CircuitType = CircuitType::Unrolled(UnrolledCircuitType::Unified22);
    const UNIFIED23: CircuitType = CircuitType::Unrolled(UnrolledCircuitType::Unified23);
    assert!(
        profile != ProofProfile::CompressionFinal || circuit == UNIFIED22,
        "ProofProfile::CompressionFinal requires CircuitType::Unrolled(UnrolledCircuitType::Unified22), got {circuit:?}"
    );
    assert!(
        circuit != UNIFIED22 || profile == ProofProfile::CompressionFinal,
        "CircuitType::Unrolled(UnrolledCircuitType::Unified22) requires ProofProfile::CompressionFinal, got {profile:?}"
    );
    assert!(
        (profile == ProofProfile::Compression) == (circuit == UNIFIED23),
        "compression requires Unified23, got {circuit:?} and {profile:?}"
    );
    profile.is_compression()
}

pub fn policy(
    circuit: CircuitType,
    profile: ProofProfile,
    arena_bytes: usize,
) -> ProofMemoryPolicy {
    if is_compression(circuit, profile) {
        return compression::POLICY;
    }
    match circuit {
        CircuitType::L1Wrap22 if arena_bytes < PRESET_ARENA_BYTES[1] => {
            l1_wrap::L1_WRAP_REUSE_PREFIX_POLICY
        }
        CircuitType::L1Wrap21 | CircuitType::L1Wrap22 => l1_wrap::L1_WRAP_POLICY,
        _ => native_standard_policy(circuit, arena_bytes),
    }
}

// The generated budgets were measured with 16-byte extension values. At
// 24 bytes the following plans exceed the 30 GiB arena with a follower.
fn native_standard_policy(circuit: CircuitType, arena_bytes: usize) -> ProofMemoryPolicy {
    use gpu_trace::witness::circuit_type::{
        CircuitType::{Delegation, Unrolled},
        DelegationCircuitType::*,
        UnrolledCircuitType::{Memory, NonMemory},
        UnrolledMemoryCircuitType::LoadStoreSubwordOnly,
        UnrolledNonMemoryCircuitType::{AddSubLuiAuipcMop, JumpBranchSlt, ShiftBinary},
    };
    let mut policy = generated::policy(circuit, select_arena_bytes(arena_bytes));
    match circuit {
        // BigInt also needs to release witness cosets during GKR.
        Delegation(BigIntWithControl) => return generated::policy(circuit, PRESET_ARENA_BYTES[0]),
        // The 2^24 proof cannot retain witness cosets during GKR with a full follower.
        Unrolled(UnrolledCircuitType::Unified) => {
            policy.gkr = super::GkrMemoryPolicy::Recompute {
                value_layers: 2,
                cache_layers: 1,
            };
            policy.setup = super::OpeningStrategy::PerCoset;
            policy.memory = super::OpeningStrategy::PerCoset;
            policy.witness.commitment = super::WitnessCommitmentStrategy::PerCoset;
            policy.witness.post_commitment = super::WitnessPostCommitStorage::RawEvaluations;
            policy.witness.opening =
                super::WitnessOpeningStrategy::Recompute(super::OpeningStrategy::PerCoset);
        }
        Delegation(Blake2WithCompression) => {
            return ProofMemoryPolicy {
                gkr: super::GkrMemoryPolicy::Recompute {
                    value_layers: 1,
                    cache_layers: 2,
                },
                ..compression::POLICY
            };
        }
        Delegation(KeccakSpecial5 | KeccakThetaRho)
        | Unrolled(Memory(LoadStoreSubwordOnly))
        | Unrolled(NonMemory(AddSubLuiAuipcMop | JumpBranchSlt | ShiftBinary)) => {
            policy.gkr = super::GkrMemoryPolicy::Recompute {
                value_layers: 1,
                cache_layers: 2,
            };
        }
        _ => {}
    }
    policy
}

pub fn partial_trees(circuit: CircuitType, profile: ProofProfile) -> PartialTreePolicy {
    if is_compression(circuit, profile) {
        return compression::PARTIAL_TREES;
    }
    match circuit {
        CircuitType::L1Wrap21 | CircuitType::L1Wrap22 => l1_wrap::PARTIAL_TREES,
        _ => PartialTreePolicy::DEFAULT,
    }
}

/// Whether the commitment exports its memory partial trees for the proof to
/// open, and the proof requires them.
pub fn persists_memory_partial_trees(circuit: CircuitType, profile: ProofProfile) -> bool {
    is_compression(circuit, profile)
}

#[cfg(test)]
mod cpu_tests {
    use super::*;
    use crate::proof::memory_policy::WitnessPostCommitStorage;
    use gpu_trace::witness::circuit_type::{
        DelegationCircuitType, UnrolledMemoryCircuitType, UnrolledNonMemoryCircuitType,
    };

    #[test]
    fn generated_policies_cover_every_preset_arena() {
        use CircuitType::{Delegation, Unrolled};
        use DelegationCircuitType::*;
        use UnrolledCircuitType::{InitsAndTeardowns, Memory, NonMemory, Unified};
        use UnrolledMemoryCircuitType::*;
        use UnrolledNonMemoryCircuitType::*;

        let circuits = [
            Delegation(BigIntWithControl),
            Delegation(Blake2WithCompression),
            Delegation(Blake2GFunction),
            Delegation(KeccakSpecial5),
            Delegation(KeccakColumnParity),
            Delegation(KeccakThetaRho),
            Delegation(KeccakChi5),
            #[cfg(feature = "sha256-group4")]
            Delegation(Sha256Group4),
            Unrolled(InitsAndTeardowns),
            Unrolled(Memory(LoadStoreSubwordOnly)),
            Unrolled(Memory(LoadStoreWordOnly)),
            Unrolled(NonMemory(AddSubLuiAuipcMop)),
            Unrolled(NonMemory(JumpBranchSlt)),
            Unrolled(NonMemory(MulDivUnsigned)),
            Unrolled(NonMemory(ShiftBinary)),
            Unrolled(Unified),
        ];
        for &arena_bytes in PRESET_ARENA_BYTES {
            for circuit in circuits {
                assert!(
                    generated::policy(circuit, arena_bytes).witness.is_valid(),
                    "invalid generated policy for {circuit:?} at {arena_bytes} bytes"
                );
            }
        }
    }

    #[test]
    fn cpu_l1_wrap_prefix_reuse_preset() {
        use WitnessPostCommitStorage::{RawAndMonomials, RawWithReusedPrefixScratch};

        let [tight, roomy] = PRESET_ARENA_BYTES else {
            panic!("L1 wrap memory schedule test requires both arena presets");
        };
        for (circuit, arena, expected) in [
            (CircuitType::L1Wrap21, *tight, RawAndMonomials),
            (CircuitType::L1Wrap21, *roomy, RawAndMonomials),
            (CircuitType::L1Wrap22, *tight, RawWithReusedPrefixScratch),
            (CircuitType::L1Wrap22, *roomy, RawAndMonomials),
        ] {
            let selected = policy(circuit, ProofProfile::L1Wrap, arena);
            assert!(selected.witness.is_valid());
            assert_eq!(selected.witness.post_commitment, expected);
        }
    }
    #[test]
    #[should_panic(expected = "ProofProfile::CompressionFinal requires")]
    fn cpu_compression_final_requires_unified22() {
        is_compression(
            CircuitType::Unrolled(UnrolledCircuitType::Unified),
            ProofProfile::CompressionFinal,
        );
    }

    #[test]
    #[should_panic(expected = "requires ProofProfile::CompressionFinal")]
    fn cpu_unified22_requires_compression_final() {
        is_compression(
            CircuitType::Unrolled(UnrolledCircuitType::Unified22),
            ProofProfile::Standard,
        );
    }

    #[test]
    #[should_panic(expected = "compression requires Unified23")]
    fn cpu_compression_requires_unified() {
        is_compression(
            CircuitType::Unrolled(UnrolledCircuitType::InitsAndTeardowns),
            ProofProfile::Compression,
        );
    }

    #[test]
    fn preset_budget_boundaries() {
        assert_eq!(PRESET_ARENA_BYTES, &[21 << 30, 30 << 30]);
        assert!(std::panic::catch_unwind(|| select_arena_bytes((21 << 30) - 1)).is_err());
        for (available, expected) in [
            (21 << 30, 21 << 30),
            ((30 << 30) - 1, 21 << 30),
            (30 << 30, 30 << 30),
            (usize::MAX, 30 << 30),
        ] {
            assert_eq!(select_arena_bytes(available), expected);
        }
    }
}
