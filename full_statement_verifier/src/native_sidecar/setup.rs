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
        // Unified cap SHA-256 a66191f56a9ccdfe487cbf737f00f2687fcdde79bb72cf6a58523a7849dbc02f
        [
            0xc33652e5, 0x1ba4ab6c, 0xcfa5dad5, 0x6ca612e6, 0x62c9ed6e, 0x516be1b5, 0x3eecdfb8,
            0x24feade7,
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
