#![cfg_attr(not(feature = "prover"), no_std)]
#![cfg_attr(feature = "prover", allow(incomplete_features))]
#![cfg_attr(feature = "prover", feature(allocator_api))]
#![cfg_attr(feature = "prover", feature(checked_type_aliases))] // NECESSARY TO AVOID UGLY LIFETIME BOUND ISSUE
#![cfg_attr(
    all(feature = "prover", target_arch = "aarch64"),
    feature(const_type_name)
)] // const-fn type dispatch for vectorized kernels

pub mod definitions;
pub mod utils;

pub use common_constants;
pub use cs;
pub use field;
pub use transcript;

#[cfg(feature = "prover")]
pub use fft;
#[cfg(feature = "prover")]
pub use worker;
#[cfg(feature = "prover")]
pub mod allocation_pool;
#[cfg(feature = "prover")]
pub mod cap_holder;
#[cfg(feature = "prover")]
pub mod gkr;

/// Qualification-only wrap for final verifier guests exceeding the 2^21 row circuit.
pub const V33_WRAP22_BENCH: bool = match option_env!("AB_V33_WRAP22_BENCH") {
    Some(value) => value.len() == 1 && value.as_bytes()[0] == b'1',
    None => false,
};

/// Build-time opt-in for the isolated V33 compact measurement profile.
/// Non-benchmark builds retain the existing proof protocol.
pub const V33_COMPACT64_BENCH: bool = match option_env!("AB_V33_COMPACT64_BENCH") {
    Some(value) => value.len() == 1 && value.as_bytes()[0] == b'1',
    None => false,
};
/// Retuned outer work factors are meaningful only for the four-way Compact64 benchmark.
pub const V33_POW32_21_BENCH: bool = match option_env!("AB_V33_POW32_21_BENCH") {
    None => false,
    Some(value) if matches!(value.as_bytes(), b"0") => false,
    Some(value) if matches!(value.as_bytes(), b"1") => true,
    _ => panic!("AB_V33_POW32_21_BENCH must be 0 or 1"),
};
const _: () = assert!(
    !V33_POW32_21_BENCH || (V33_WRAP22_BENCH && V33_COMPACT64_BENCH),
    "32/21 requires the Compact64 wrap22 benchmark"
);

#[cfg(feature = "prover")]
pub mod merkle_trees;
// #[cfg(feature = "prover")]
// pub mod nd_source_std;
#[cfg(feature = "prover")]
pub mod query_utils;
#[cfg(feature = "prover")]
pub mod tracers;

#[cfg(all(any(test, feature = "test"), feature = "prover"))]
pub mod tests;
