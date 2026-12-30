//! Reconstruct the base WHIR query draw without reading the proof or logs.
//! Compare the production iterator with byte extraction on a replay of
//! the entire draw, including the one unused trailing word.
use super::*;
use crate::gkr::prover::transcript_utils::{draw_fresh_random_field_els, draw_query_bits};
use crate::query_utils::assemble_query_index;

const N: usize = 328;

fn positions(raw: &[u32; 248]) -> Vec<u32> {
    let bytes: Vec<u8> = raw[1..247].iter().flat_map(|w| w.to_le_bytes()).collect();
    bytes
        .as_chunks::<3>()
        .0
        .iter()
        .map(|&[a, b, c]| u32::from_le_bytes([a, b, c, 0]))
        .collect()
}

pub(super) fn ordered(indices: &[u32]) -> Vec<u32> {
    let mut rows: Vec<_> = indices
        .iter()
        .enumerate()
        .map(|(j, &i)| {
            assert!(i < 1 << 24);
            [((i & 1) << 23) | (i >> 1), i, j as u32]
        })
        .collect();
    rows.sort_unstable_by_key(|r| (r[0], r[2]));
    rows.into_flattened()
}

pub(super) fn extend(mut seed: Seed, proof: &mut Vec<u32>, worker: &Worker) -> Vec<u32> {
    assert_eq!(proof.len(), 9452);
    let mut check = seed;
    let (nonce, mut bits) = draw_query_bits::<F, E, Tr>(&mut seed, N * 24, 21, worker);
    proof.extend_from_slice(&[nonce as u32, (nonce >> 32) as u32]);
    let indices: Vec<u32> = (0..N)
        .map(|_| assemble_query_index(24, &mut bits) as u32)
        .collect();
    Tr::verify_pow(&mut check, nonce, 21);
    let mut raw = [0u32; 248];
    Tr::draw_randomness(&mut check, &mut raw);
    assert_eq!(raw[240..], seed.0);
    assert_eq!(check.0, seed.0);
    assert_eq!(indices, positions(&raw));
    assert_eq!(assemble_query_index(32, &mut bits) as u32, raw[247]);
    assert_eq!(bits.next(), None);
    save("query-raw.le32", &raw);
    save("query-indices.le32", &indices);
    save("query-order.le32", &ordered(&indices));
    let delta = draw_fresh_random_field_els::<F, E, Tr>(&mut seed, 1);
    export("query-delta.le32", &delta);
    save("query-fresh.le32", &seed.0);
    save("query.le32", proof);
    println!(
        "PASS generated query nonce {nonce}, 328 indices, all 248 raw words and fresh challenge"
    );
    indices
}

#[test]
fn controls() {
    use crate::query_utils::BitSource;
    let mut raw =
        std::array::from_fn(|i| u32::from_le_bytes(std::array::from_fn(|j| (4 * i + j) as u8)));
    let idx = positions(&raw);
    let mut bits = BitSource::new(raw[1..].to_vec());
    assert_eq!(idx.len(), N);
    for &i in &idx {
        assert_eq!(assemble_query_index(24, &mut bits), i as usize);
    }
    assert_eq!(&idx[..4], &[0x060504, 0x090807, 0x0c0b0a, 0x0f0e0d]);
    raw[0] ^= 1;
    raw[247] ^= u32::MAX;
    assert_eq!(positions(&raw), idx);
    raw[246] ^= 1 << 31;
    assert_eq!(positions(&raw)[N - 1] ^ idx[N - 1], 1 << 23);
    assert_eq!(
        ordered(&[1, 2, 1, 0]),
        [0, 0, 3, 1, 2, 1, 1 << 23, 1, 0, 1 << 23, 1, 2]
    );
}
