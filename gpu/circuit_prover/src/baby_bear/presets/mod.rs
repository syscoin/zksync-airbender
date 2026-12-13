pub mod compression;
pub(crate) mod generated;

use crate::proof::memory_policy::presets::is_compression;
use crate::upstream::ProofProfile;
use gpu_gkr::baby_bear::stage1::merged_commitment::MergedCommitStrategy;
use gpu_trace::witness::circuit_type::CircuitType;

pub fn merged_commit_strategy(circuit: CircuitType, profile: ProofProfile) -> MergedCommitStrategy {
    if is_compression(circuit, profile) {
        MergedCommitStrategy::Monomials
    } else {
        MergedCommitStrategy::AllCosets
    }
}

// First measurements use per-coset recomputation until the sweep has SHA data.
#[cfg(feature = "sha256-group4")]
const SHA256_GROUP4: crate::proof::memory_policy::ProofMemoryPolicy =
    crate::proof::memory_policy::ProofMemoryPolicy {
        gkr: crate::proof::memory_policy::GkrMemoryPolicy::Recompute {
            value_layers: 1,
            cache_layers: 2,
        },
        ..compression::POLICY
    };
