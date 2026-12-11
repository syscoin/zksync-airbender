//! GPU blake2s hashing primitives: leaf/node hashing, Merkle-tree construction,
//! oracle/path gathering (`gather`), and the Fiat-Shamir transcript
//! (`transcript`: commit/squeeze/PoW).
//!
//! Built on `gpu_core` (allocator + primitives + base CUDA headers).
//! Owns its own device-linked CUDA archive (`native/`: `hash.cu`, `gather.cu`)
//! and exports `hash.cuh`'s include dir via `links = "gpu_hash_native"` so the
//! blake2s-dependent GKR/WHIR protocol kernels in `gpu_gkr`/`gpu_whir`
//! (`gpu/gkr/native/ops/baby_bear/gkr_ops.cu`, `gpu/whir/native/baby_bear/leaves.cu`) can `#include "hash.cuh"`.

mod upstream;

pub mod blake2s;
pub mod keccak256;
pub mod pow;

#[cfg(test)]
gpu_core::force_serial_libtest!();

#[cfg(test)]
#[test]
fn cpu_inner_blake2s_rounds_match_cuda() {
    let rounds = if upstream::USE_REDUCED_BLAKE2_ROUNDS {
        7
    } else {
        10
    };
    let header = include_str!("../native/hash.cuh");
    assert!(header
        .lines()
        .any(|line| line.trim() == format!("constexpr unsigned ROUNDS = {rounds};")));
}
