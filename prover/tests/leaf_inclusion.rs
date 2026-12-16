use blake2s_u32::AlignedArray64;
use prover::definitions::{
    Blake2sForEverythingVerifierWithAlternativeCompression, LeafInclusionVerifier, MerkleTreeCap,
};

#[test]
fn blake2s_merkle_path_sides() {
    let leaf = AlignedArray64::<u32, 1>::from_value(1);
    let leaf = leaf.as_aligned_slice();
    let mut verifier = Blake2sForEverythingVerifierWithAlternativeCompression::new();
    // BLAKE2s of BLAKE2s(1u32 LE) and [0x42; 32], in both orders.
    let roots = [
        [
            0x245956e5, 0x9c9814f7, 0x450b8d4d, 0x0aba1a69, 0x7aae2d3e, 0xa44f1439, 0x526767cf,
            0x1119372a,
        ],
        [
            0xffdafc88, 0x77e5d604, 0x0d8279b8, 0xf89c53a3, 0x5cbbc6ea, 0x2bf7d54d, 0xd6e01732,
            0xd7773b26,
        ],
    ];
    for (index, root) in roots.into_iter().enumerate() {
        let cap = [MerkleTreeCap { cap: [root] }];
        let mut path = [0x42424242; 8].into_iter();
        // SAFETY: The leaf is nonempty and both depth-one paths use cap index zero.
        assert!(unsafe {
            verifier.verify_leaf_inclusion(0, index as u32, 1, leaf, &cap, &mut path)
        });
    }
}
