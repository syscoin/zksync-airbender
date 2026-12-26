extern crate std;

use self::std::{sync::OnceLock, vec, vec::Vec};
use verifier_common::blake2s_u32::Blake2sState;

const WIDTH: usize = 1 << 16;
type Digest = [u32; 8];

struct Table {
    anchor: &'static [u8; WIDTH * 32],
    upper: Vec<Digest>,
}

impl Table {
    fn new(anchor: &'static [u8; WIDTH * 32]) -> Self {
        // Heap indexing puts the 16 cap digests at 16..32 and the anchor at WIDTH.
        let mut table = Self {
            anchor,
            upper: vec![[0; 8]; WIDTH],
        };
        for i in (16..WIDTH).rev() {
            let mut pair = [0; 16];
            pair[..8].copy_from_slice(&table.node(2 * i));
            pair[8..].copy_from_slice(&table.node(2 * i + 1));
            Blake2sState::compress_two_to_one::<false>(&pair, &mut table.upper[i]);
        }
        table
    }

    fn node(&self, i: usize) -> Digest {
        if i < WIDTH {
            return self.upper[i];
        }
        let words = self.anchor.as_chunks::<4>().0;
        core::array::from_fn(|j| u32::from_le_bytes(words[(i - WIDTH) * 8 + j]))
    }

    fn cap(&self) -> &[u32] {
        self.upper[16..32].as_flattened()
    }
}

fn tables() -> &'static [Table; 2] {
    static TABLES: OnceLock<[Table; 2]> = OnceLock::new();
    TABLES.get_or_init(|| {
        [
            Table::new(include_bytes!("unified.anchor")),
            Table::new(include_bytes!("blake.anchor")),
        ]
    })
}

pub(super) fn sibling(cap: &[u32], depth: usize, level: usize, sibling: usize) -> Option<Digest> {
    if depth != 21 || !(9..=20).contains(&level) || cap.len() != 128 {
        return None;
    }
    let width = 1 << (25 - level);
    if sibling >= width {
        return None;
    }
    let table = tables().iter().find(|t| t.cap() == cap)?;
    Some(table.node(width + sibling))
}

#[test]
fn pinned_setup_caps() {
    // Generate each anchor with native140 config_for and commit_for_config on the
    // EthproofsSoundnessCalc unified recursion setup (compression mode) or the
    // Blake2sWithCompression delegation setup (1991). Write node_hashes_enumerated_from_leafs[8]
    // in index order, eight little-endian u32s per digest. Check BLAKE2s of the 512-byte caps.
    let expected = [
        // Unified cap SHA-256 be98260a8c21b302f68ce82c32819dd4e1f166dab0e88c9ffe819c091f482291
        [
            0x98c495a3, 0x8f02a779, 0x2bba0a75, 0x5fc55408, 0x0e01dfb7, 0x0ef60262, 0x9cc5de38,
            0x2fcf699f,
        ],
        // BLAKE2s cap SHA-256 7296967c5d6319e256bb0c04127e95288e87b849b4c850a64f4bc4d734901c38
        [
            0x3d2f7a1f, 0xb1feff48, 0xdf7069b5, 0x7dba6c95, 0xfbac5f8a, 0x5b5f6f4a, 0x8e0571b9,
            0xe095c0dc,
        ],
    ];
    for (table, digest) in tables().iter().zip(expected) {
        let cap = table.cap();
        let blocks = cap.as_chunks::<16>().0;
        let mut state = Blake2sState::new();
        for block in &blocks[..7] {
            state.absorb::<false>(block);
        }
        let mut actual = [0; 8];
        state.absorb_final_block::<false>(&blocks[7], 16, &mut actual);
        assert_eq!(actual, digest);
        assert_eq!(
            sibling(cap, 21, 9, WIDTH - 1),
            Some(table.node(2 * WIDTH - 1))
        );
        assert_eq!(sibling(cap, 21, 20, 32), None);
        assert_eq!(sibling(cap, 21, 8, 0), None);
        assert_eq!(sibling(cap, 20, 9, 0), None);
        let mut changed = cap.to_vec();
        changed[127] ^= 1;
        assert_eq!(sibling(&changed, 21, 9, 0), None);
    }
}

#[test]
fn cached_sibling_roundtrip() {
    use super::{Stream, U32WordNonDeterminismSource};

    for table in tables() {
        let cap = table.cap();
        let digest = table.node(WIDTH + 1);
        let mut encoder = Stream::<true>::new(&digest);
        assert_eq!(encoder.cached_sibling(cap, 21, 9, 1), Some(digest));
        assert!(encoder.valid && encoder.input.len() == 0 && encoder.retained.is_empty());
        let mut decoder = Stream::<false>::new(&encoder.retained);
        assert_eq!(decoder.cached_sibling(cap, 21, 9, 1), Some(digest));
        assert_eq!(decoder.expanded, digest.len());

        let mut wrong = digest;
        wrong[0] ^= 1;
        let mut encoder = Stream::<true>::new(&wrong);
        let _ = encoder.cached_sibling(cap, 21, 9, 1);
        assert!(!encoder.valid);
    }
}
