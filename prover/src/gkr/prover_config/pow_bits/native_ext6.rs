//! Local checks for the native 152-bit per-term experiment. The estimates
//! assume independent ideal transcript words and nonzero discrepancies.
use super::{ceil_log2, BaseSoundness, ProximityRegime};
use crate::gkr::prover_config::ProverConfig;
use cs::gkr_compiler::GKRCircuitArtifact;
use field::baby_bear::{base::BabyBearField, ext6::BabyBearExt6};
use transcript::{Blake2sTranscript, ChallengePointMass, Transcript};

pub const TARGET_BITS: u32 = 152;
pub const MEMORY_POW_BITS: usize = 19;
pub const MAX_COMPRESSION_INSTANCES: u32 = 3;
type T = Blake2sTranscript<false, BabyBearExt6>;
const MASS: ChallengePointMass =
    <T as Transcript<BabyBearField, BabyBearExt6>>::CHALLENGE_POINT_MASS;
const BOUNDARY: u128 = cs::definitions::NUM_REGISTERS as u128 + 1;
const COMP_KEYS: u128 = 6 << 23;

// L² = (3 + 1/2)² * 2³ = 98 at the compression base. Squaring preserves
// the exact list charge and avoids rounding once per instance.
const fn required_work(degree: u128, lists: u32) -> u32 {
    // At most 53 bits before squaring and 20 more for the list factor.
    assert!(degree <= 1 << 43 && lists <= 3);
    let weighted = degree * MASS.max_preimages as u128;
    let loss = ceil_log2(weighted * weighted * 98u128.pow(lists)).div_ceil(2);
    (TARGET_BITS + loss).saturating_sub(MASS.random_bits)
}

const _: () = {
    assert!(MASS.random_bits == 192 && MASS.max_preimages == 729);
    assert!(MEMORY_POW_BITS <= MASS.max_pow_bits as usize);
    // Factor four preserves the shared permutation argument's two-bit margin.
    // Allow a separate full 32-bit address space of initialization words.
    let standard = (1 << 40) + (1 << 30) + BOUNDARY;
    let k = MAX_COMPRESSION_INSTANCES;
    let compression = k as u128 * COMP_KEYS + BOUNDARY;
    assert!(required_work(4 * standard, 0) <= MEMORY_POW_BITS as u32);
    assert!(required_work(4 * compression, k) <= MEMORY_POW_BITS as u32);
};

// Charge three roots per cubic round, one possible vanishing equality
// factor per round, one extra coordinate per dimension reduction, and at
// most two batching slots per gate. This is a local degree budget only.
fn layer_degree(config: &ProverConfig, c: &GKRCircuitArtifact<BabyBearField>) -> u128 {
    let n = config.trace_len_log2 as u128;
    let out = config.sumcheck_explicit_output_size_log_2 as u128;
    assert!(out <= n);
    let reductions = n - out;
    let rounds = n * c.layers.len() as u128 + (out..n).sum::<u128>();
    let outputs: u128 = c.global_output_map.values().map(|v| v.len() as u128).sum();
    let gates: u128 = c
        .layers
        .iter()
        .map(|l| l.gates.len() as u128 + l.gates_with_external_connections.len() as u128)
        .sum();
    4 * rounds + out + reductions * (outputs + 1) + 2 * gates + config.pack_log2() as u128
}

/// Preflight a trusted compiled layout before proving or generating its verifier.
/// WHIR schedule certification and the total statement instance cap are separate.
pub fn lookup_pow_bits(config: &ProverConfig, c: &GKRCircuitArtifact<BabyBearField>) -> u32 {
    assert_eq!(config.security_level.security_bits(), TARGET_BITS as usize);
    assert!(c.trace_len.is_power_of_two());
    assert_eq!(config.trace_len_log2, c.trace_len.ilog2() as usize);
    let lists = match (config.base_soundness, config.base_lde_factor_log2()) {
        (BaseSoundness::Ethproofs(ProximityRegime::UniqueDecoding), 1..=3) => 0,
        (BaseSoundness::Ethproofs(ProximityRegime::JohnsonBound { m: 3 }), 3) => {
            assert_eq!(config.trace_len_log2, 23);
            let memory = &c.memory_layout;
            let keys = memory.ram_access_sets.len() + 1 + memory.teardown_sets.len();
            assert!(keys as u128 * c.trace_len as u128 <= COMP_KEYS);
            1
        }
        _ => panic!("unsupported native base regime"),
    };
    assert_eq!(
        required_work(layer_degree(config, c), lists),
        0,
        "GKR layer budget"
    );
    config.lookup_challenges_pow_bits::<_, BabyBearExt6, T>(c)
}
