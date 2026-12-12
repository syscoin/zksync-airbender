pub mod multiproof;

use crate::lazy_vec::LazyVec;
use crate::structs::{
    assemble_query_index, BitSource, Blake2sTranscript, CommitBuf, TranscriptState,
};
use crate::USE_REDUCED_BLAKE2_ROUNDS;
use blake2s_u32::{DelegatedBlake2sState, BLAKE2S_DIGEST_SIZE_U32_WORDS};
use non_determinism_source::U32WordNonDeterminismSource;

/// A round reuses the same generator across all openings. Row i contains
/// every power for one hexadecimal digit at offset 4*i in a u32 query.
pub struct QueryPowers<F: field::Field>([[F; 16]; 8]);

impl<F: field::Field> QueryPowers<F> {
    pub fn new(mut generator: F) -> Self {
        let mut rows = [[F::ONE; 16]; 8];
        for row in &mut rows {
            let mut power = generator;
            for slot in &mut row[1..] {
                *slot = power;
                power.mul_assign(&generator);
            }
            generator = power;
        }
        Self(rows)
    }

    #[inline(always)]
    pub fn pow(&self, mut index: u32) -> F {
        let mut product = F::ONE;
        for row in &self.0 {
            product.mul_assign(&row[(index & 15) as usize]);
            index >>= 4;
        }
        product
    }
}

#[derive(Clone, Copy)]
pub struct WhirPowEntry<E: Copy> {
    pub current_scalar: E,
    pub prefactor: E,
    pub coefficient: E,
}

/// A [`WhirPowEntry`] whose point is in the base field.
#[derive(Clone, Copy)]
pub struct WhirBasePowEntry<F: Copy, E: Copy> {
    pub current_scalar: F,
    pub prefactor: E,
    pub coefficient: E,
}

/// Each queried base point s contributes (1-a) + (2a-1)s, then s is
/// squared. Expand several such factors once per round so each point
/// needs one extension product and otherwise only base-field scaling.
pub fn fold_base_openings<F: field::Field, E: field::Field + field::FieldExtension<F>>(
    entries: &mut [WhirBasePowEntry<F, E>],
    challenges: &[E],
) {
    if entries.is_empty() {
        return;
    }
    const BATCH: usize = 2;
    #[expect(
        clippy::chunks_exact_to_as_chunks,
        reason = "as_chunks changes the pinned RV32 verifier text and recursion digest"
    )]
    let chunks = challenges.chunks_exact(BATCH);
    let tail = chunks.remainder();
    for batch in chunks {
        let mut coeffs = [E::ONE; 1 << BATCH];
        let mut len = 1;
        for alpha in batch {
            let mut c = E::ONE;
            c.sub_assign(alpha);
            let mut d = *alpha;
            d.sub_assign(&c);
            for i in 0..len {
                let mut high = coeffs[i];
                high.mul_assign(&d);
                coeffs[i + len] = high;
                coeffs[i].mul_assign(&c);
            }
            len *= 2;
        }
        for entry in &mut *entries {
            let mut eq = coeffs[len - 1];
            for coeff in coeffs[..len - 1].iter().rev() {
                let mut t = *coeff;
                t.add_assign_product_with_base(&eq, &entry.current_scalar);
                eq = t;
            }
            entry.prefactor.mul_assign(&eq);
            for _ in batch {
                entry.current_scalar.square();
            }
        }
    }
    for alpha in tail {
        let mut c = E::ONE;
        c.sub_assign(alpha);
        let mut d = *alpha;
        d.sub_assign(&c);
        for entry in &mut *entries {
            let mut eq = c;
            eq.add_assign_product_with_base(&d, &entry.current_scalar);
            entry.prefactor.mul_assign(&eq);
            entry.current_scalar.square();
        }
    }
}

pub struct WhirAccumulator<F: Copy, E: Copy, const MAX_POW: usize, const MAX_OOD: usize> {
    pub z_initial_idx: usize,
    pub z_initial_prefactor: E,
    /// Out-of-domain points require extension-field arithmetic.
    pub pow_entries: LazyVec<WhirPowEntry<E>, MAX_OOD>,
    /// In-domain points stay in the base field under every subsequent square.
    pub base_pow_entries: LazyVec<WhirBasePowEntry<F, E>, MAX_POW>,
}

impl<F: Copy, E: Copy, const MAX_POW: usize, const MAX_OOD: usize>
    WhirAccumulator<F, E, MAX_POW, MAX_OOD>
{
    #[inline(always)]
    pub const fn new(z_initial_prefactor: E) -> Self {
        Self {
            z_initial_idx: 0,
            z_initial_prefactor,
            pow_entries: LazyVec::new(),
            base_pow_entries: LazyVec::new(),
        }
    }
}

/// Read a Merkle cap from NDS, commit via aligned buffer, and return it.
///
/// `BUF` must be `(DIGEST_SIZE + CAP_WORDS)` rounded up to block size.
#[inline(always)]
pub fn read_commit_return_merkle_cap<
    I: U32WordNonDeterminismSource,
    const CAP_WORDS: usize,
    const BUF: usize,
>(
    ts: &mut TranscriptState,
    nd_source: &mut I,
) -> [u32; CAP_WORDS] {
    let mut buf = CommitBuf::<BUF>::new();
    let mut i = 0;
    while i < CAP_WORDS {
        buf.data_write(i, nd_source.read_word());
        i += 1;
    }
    let cap: [u32; CAP_WORDS] = unsafe { buf.read_one() };
    ts.commit(&mut buf, CAP_WORDS);
    cap
}

#[inline(always)]
pub fn read_and_verify_pow<I: U32WordNonDeterminismSource>(
    ts: &mut TranscriptState,
    pow_bits: u32,
    nd_source: &mut I,
) {
    let lo = nd_source.read_word();
    let hi = nd_source.read_word();
    let nonce = (lo as u64) | ((hi as u64) << 32);
    Blake2sTranscript::verify_pow_using_hasher(&mut ts.hasher, &mut ts.seed, nonce, pow_bits);
}

#[inline(always)]
pub fn draw_query_indices<const MAX_QUERIES: usize, const MAX_DRAW_WORDS: usize>(
    ts: &mut TranscriptState,
    num_queries: usize,
    query_index_bits: usize,
    draw_words: usize,
) -> LazyVec<usize, MAX_QUERIES> {
    let mut source_words = LazyVec::<u32, MAX_DRAW_WORDS>::new();
    ts.draw_raw_into_uninit(&mut source_words.spare_capacity_mut()[..draw_words]);
    // SAFETY: the draw wrote the first `draw_words` words
    unsafe {
        source_words.set_len(draw_words);
    }

    // Skip first word (matches prover's draw_query_bits convention)
    let bit_words = &source_words.as_slice()[1..];
    let mut bit_source = BitSource::new(bit_words);

    let mut indices = LazyVec::<usize, MAX_QUERIES>::new();
    let mut q = 0;
    while q < num_queries {
        indices.push(assemble_query_index(query_index_bits, &mut bit_source));
        q += 1;
    }
    indices
}

#[inline(always)]
pub fn verify_merkle_path<I: U32WordNonDeterminismSource>(
    hasher: &mut DelegatedBlake2sState,
    mut leaf_index: usize,
    depth: usize,
    cap: &[u32],
    nd_source: &mut I,
) -> bool {
    let mut level = 0;
    while level < depth {
        let is_right = leaf_index & 1 == 1;
        {
            let proof_buf = hasher.get_merkle_path_proof_buffer(is_right);
            let mut i = 0;
            while i < BLAKE2S_DIGEST_SIZE_U32_WORDS {
                proof_buf[i] = nd_source.read_word();
                i += 1;
            }
            hasher.compress_node::<USE_REDUCED_BLAKE2_ROUNDS>(is_right);
        }
        leaf_index >>= 1;
        level += 1;
    }

    // A zero-column oracle has no Merkle tree — nothing to verify.
    if cap.is_empty() {
        return true;
    }

    let output_hash = hasher.read_state_for_output_ref();
    debug_assert!(cap.len() >= (leaf_index + 1) * BLAKE2S_DIGEST_SIZE_U32_WORDS);
    let cap_start = leaf_index * BLAKE2S_DIGEST_SIZE_U32_WORDS;
    unsafe {
        *output_hash.get_unchecked(0) == *cap.get_unchecked(cap_start)
            && *output_hash.get_unchecked(1) == *cap.get_unchecked(cap_start + 1)
            && *output_hash.get_unchecked(2) == *cap.get_unchecked(cap_start + 2)
            && *output_hash.get_unchecked(3) == *cap.get_unchecked(cap_start + 3)
            && *output_hash.get_unchecked(4) == *cap.get_unchecked(cap_start + 4)
            && *output_hash.get_unchecked(5) == *cap.get_unchecked(cap_start + 5)
            && *output_hash.get_unchecked(6) == *cap.get_unchecked(cap_start + 6)
            && *output_hash.get_unchecked(7) == *cap.get_unchecked(cap_start + 7)
    }
}

/// Hashes the `num_words` leaf words at the start of `buf`. `buf` covers the blocks that get
/// hashed, the last one zero-padded: a larger backing buffer only has to be initialized up to
/// there.
#[inline(always)]
pub fn hash_leaf_data_into_state(
    hasher: &mut DelegatedBlake2sState,
    buf: &blake2s_u32::AlignedSlice64<u32>,
    num_words: usize,
) {
    use blake2s_u32::BLAKE2S_BLOCK_SIZE_U32_WORDS;

    debug_assert_eq!(buf.len() % BLAKE2S_BLOCK_SIZE_U32_WORDS, 0);
    const BLOCK_LOG2: usize = BLAKE2S_BLOCK_SIZE_U32_WORDS.trailing_zeros() as usize;
    let num_full_blocks = num_words >> BLOCK_LOG2;
    let last_block_words = num_words & (BLAKE2S_BLOCK_SIZE_U32_WORDS - 1);
    let num_blocks = num_full_blocks + if last_block_words > 0 { 1 } else { 0 };
    debug_assert!(num_blocks.max(1) * BLAKE2S_BLOCK_SIZE_U32_WORDS <= buf.len());
    hasher.reset();

    unsafe {
        if num_blocks == 0 {
            // Empty leaf: hash a single zero-filled finalization block.
            let empty = &*(buf.as_ptr()
                as *const blake2s_u32::AlignedArray64<u32, BLAKE2S_BLOCK_SIZE_U32_WORDS>);
            hasher.run_round_function_with_input::<USE_REDUCED_BLAKE2_ROUNDS>(empty, 0, true);
        } else {
            for i in 0..num_blocks - 1 {
                let block_ptr = buf.as_ptr().add(i * BLAKE2S_BLOCK_SIZE_U32_WORDS);
                let block = &*(block_ptr
                    as *const blake2s_u32::AlignedArray64<u32, BLAKE2S_BLOCK_SIZE_U32_WORDS>);
                hasher.run_round_function_with_input::<USE_REDUCED_BLAKE2_ROUNDS>(
                    block,
                    BLAKE2S_BLOCK_SIZE_U32_WORDS,
                    false,
                );
            }
            let last_ptr = buf
                .as_ptr()
                .add((num_blocks - 1) * BLAKE2S_BLOCK_SIZE_U32_WORDS);
            let last_block = &*(last_ptr
                as *const blake2s_u32::AlignedArray64<u32, BLAKE2S_BLOCK_SIZE_U32_WORDS>);
            let last_active = if last_block_words > 0 {
                last_block_words
            } else {
                BLAKE2S_BLOCK_SIZE_U32_WORDS
            };
            hasher.run_round_function_with_input::<USE_REDUCED_BLAKE2_ROUNDS>(
                last_block,
                last_active,
                true,
            );
        }
    }
}

#[cfg(test)]
mod full_round_tests {
    use super::*;
    use blake2s_u32::{AlignedArray64, Blake2sState};

    #[test]
    fn blake2s10_leaves_and_both_path_directions() {
        // Independent vectors: OpenSSL/hashlib BLAKE2s-256 over little-endian
        // words 0..16 and 16..32, then BLAKE2s(left_digest || right_digest).
        let leaves: [[u32; 16]; 2] =
            core::array::from_fn(|side| core::array::from_fn(|i| (side * 16 + i) as u32));
        let mut hasher = DelegatedBlake2sState::new();
        let digests: [[u32; 8]; 2] = core::array::from_fn(|side| {
            let mut input = AlignedArray64::<u32, 16>::from_value(0);
            input[..].copy_from_slice(&leaves[side]);
            hash_leaf_data_into_state(&mut hasher, input.as_aligned_slice(), 16);
            hasher.read_state_for_output()
        });
        assert_eq!(
            digests[0],
            [
                0xc6449764, 0xa856e2f9, 0x1dd57ef7, 0x1f310eb0, 0xbd83507a, 0xa9b498d6, 0x387809a5,
                0x264a7830
            ]
        );
        assert_eq!(
            digests[1],
            [
                0xe39f1b5e, 0x989bfd6e, 0x19d6ad01, 0x00259e8c, 0xc86ad5a4, 0x224966b4, 0x76231c85,
                0x79d15dcd
            ]
        );
        let full_cap = [
            0xbd36f6f8, 0x4842d217, 0xabde4c90, 0xd8cf4eff, 0xfc257ae7, 0x3ea05a6c, 0x2bd75325,
            0x7f18aca5,
        ];
        let mut block = [0; 16];
        block[..8].copy_from_slice(&digests[0]);
        block[8..].copy_from_slice(&digests[1]);
        let mut reduced_cap = [0; 8];
        Blake2sState::new().absorb_final_block::<true>(&block, 16, &mut reduced_cap);
        assert_ne!(full_cap, reduced_cap);
        for side in 0..2 {
            for (cap, expected) in [(&full_cap, true), (&reduced_cap, false)] {
                hasher.reset_with_chaining_value(&digests[side]);
                let mut sibling_words = digests[1 - side].into_iter();
                assert_eq!(
                    verify_merkle_path(&mut hasher, side, 1, cap, &mut sibling_words),
                    expected
                );
                assert!(sibling_words.next().is_none());
            }
        }
    }
}
