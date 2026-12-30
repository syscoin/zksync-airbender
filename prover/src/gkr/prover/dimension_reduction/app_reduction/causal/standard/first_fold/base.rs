//! Regenerate the base oracle from the registered physical columns.
//! Prune by membership in the set of requested subtrees, independently
//! of the streaming stack used in the verifier.
use super::*;
use crate::gkr::prover::{
    backend::WorkStealingBackend, stages::commitment_utils::commit_trace_part,
};
use crate::gkr::whir::coset_commit::CosetByCosetBaseCommitment;
use crate::gkr::whir::ColumnMajorBaseOracleForLDE;
use crate::merkle_trees::blake2s_for_everything_tree::Blake2sU32MerkleTreeWithCap;
use fft::Twiddles;
use field::PrimeField;
use std::{alloc::Global, collections::BTreeSet};

type Tree = Blake2sU32MerkleTreeWithCap<Global, false>;
const DEPTH: usize = 20;

fn schedule(indices: &[usize], depth: usize) -> Vec<Vec<usize>> {
    assert!(indices.is_sorted());
    let occupied: Vec<BTreeSet<usize>> = (0..depth)
        .map(|l| indices.iter().map(|i| i >> l).collect())
        .collect();
    indices
        .iter()
        .enumerate()
        .map(|(j, &i)| {
            let mut levels = Vec::new();
            if indices.get(j + 1) == Some(&i) {
                return levels;
            }
            for (l, nodes) in occupied.iter().enumerate() {
                let node = i >> l;
                if !nodes.contains(&(node ^ 1)) {
                    levels.push(l);
                } else if node & 1 == 0 {
                    break;
                }
            }
            levels
        })
        .collect()
}

fn pack(xs: &[F]) -> Vec<u32> {
    assert_eq!(xs.len(), 64);
    (0..32)
        .flat_map(|j| [xs[j], xs[32 + j]])
        .map(|x| x.as_u32_raw_repr_reduced())
        .collect()
}

pub(super) fn extend(
    cols: &[Vec<Block<'_>>],
    indices: &[u32],
    proof: &mut Vec<u32>,
    worker: &Worker,
) {
    assert_eq!(cols.len(), 32);
    assert_eq!(indices.len(), 328);
    assert_eq!(proof.len(), 9454);
    let tw = Twiddles::<F, Global>::new(1 << 24, worker);
    let positions: Vec<_> = indices.iter().map(|&i| i as usize).collect();
    let (memory_cap, memory_queries, oracle) = {
        let expanded: Vec<Vec<F>> = cols
            .iter()
            .map(|c| {
                assert_eq!(c.len() * CHUNK, 1 << 24);
                c.iter()
                    .flat_map(|b| (0..CHUNK).map(move |j| b.get(j)))
                    .collect()
            })
            .collect();
        let refs: Vec<_> = expanded.iter().map(Vec::as_slice).collect();
        // Standard unpacked CPU jobs retain both cosets. Read this oracle
        // first and release it before constructing the lower-memory reference.
        let (cap, queried) = {
            let active = commit_trace_part::<F, E, Tree, _>(
                &WorkStealingBackend,
                &refs,
                &tw,
                2,
                1,
                16,
                24,
                &*crate::allocation_pool::default_proxy_pool_for(),
                worker,
            );
            assert!(matches!(active, ColumnMajorBaseOracleForLDE::InMemory(_)));
            let mut cap = Vec::new();
            active.get_cap().add_into_buffer(&mut cap);
            assert_eq!(proof[8..136], cap);
            let queried = active.query_many(&positions, &tw, worker);
            (cap, queried)
        };
        (
            cap,
            queried,
            CosetByCosetBaseCommitment::<F, Tree>::commit(&refs, &tw, 2, 1, 16, 24, worker),
        )
    };
    let mut cap = Vec::new();
    oracle.get_cap().add_into_buffer(&mut cap);
    assert_eq!(cap.len(), 128);
    assert_eq!(proof[8..136], cap);
    println!("PASS regenerated memory cap from all 32 physical columns");
    assert_eq!(cap, memory_cap);
    let queries = oracle.query_many(&positions, &tw, worker);
    assert_eq!(queries.len(), 328);
    for (&i, q) in positions.iter().zip(&queries) {
        assert_eq!(q.index, (i % 2) * (1 << 23) + i / 2);
        assert_eq!(q.path.len(), DEPTH);
    }
    assert_eq!(memory_queries.len(), queries.len());
    let mut raw_values = Vec::new();
    let mut touched = [false; 2];
    for ((&i, (rows, q)), other) in positions.iter().zip(&memory_queries).zip(&queries) {
        touched[i % 2] = true;
        assert_eq!(q.index, other.index);
        assert_eq!(q.path, other.path);
        assert_eq!(rows.len(), 2);
        for row in rows {
            assert_eq!(row.len(), 32);
        }
        assert_eq!(q.leaf_values_concatenated, other.leaf_values_concatenated);
        assert!(rows.iter().flatten().eq(q.leaf_values_concatenated.iter()));
        raw_values.extend(
            q.leaf_values_concatenated
                .iter()
                .copied()
                .map(PrimeField::as_u32_raw_repr_reduced),
        );
    }
    save("base-offsets.le32", &raw_values);
    println!("PASS in-memory and recompute caps, 328 addresses, leaves and full paths in draw order, cosets {touched:?}");
    let mut queries: Vec<_> = memory_queries.into_iter().map(|(_, q)| q).collect();
    queries.sort_by_key(|q| q.index);
    let sorted: Vec<_> = queries.iter().map(|q| q.index).collect();
    let plan = schedule(&sorted, DEPTH);
    let mut full = Vec::new();
    let mut counts = Vec::new();
    for (q, levels) in queries.iter().zip(&plan) {
        let data = pack(&q.leaf_values_concatenated);
        full.extend_from_slice(&data);
        proof.extend_from_slice(&data);
        for node in &q.path {
            full.extend_from_slice(node);
        }
        counts.push(levels.len() as u32);
        for &l in levels {
            proof.extend_from_slice(&q.path[l]);
        }
    }
    save("base-paths.le32", &full);
    save("base-counts.le32", &counts);
    save("base.le32", proof);
    println!(
        "PASS 328 complete base openings, {} transmitted siblings, proof boundary {}",
        counts.iter().sum::<u32>(),
        proof.len()
    );
}

#[test]
fn controls() {
    let xs: Vec<_> = (0..64).map(raw).collect();
    let ys = pack(&xs);
    assert_eq!(&ys[..4], &[0, 32, 1, 33]);
    assert_eq!(&ys[62..], &[31, 63]);
    assert_eq!(
        schedule(&[0, 0, 1, 3, 4, 9], 3),
        [vec![], vec![], vec![], vec![0], vec![0, 1], vec![0, 1, 2]]
    );
    assert_eq!(schedule(&[0, 0, 0], 2), [vec![], vec![], vec![0, 1]]);
    assert_eq!(schedule(&[7, 8], 3), [vec![0, 1, 2], vec![0, 1, 2]]);
}
