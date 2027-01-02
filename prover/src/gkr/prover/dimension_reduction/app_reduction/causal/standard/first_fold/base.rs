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

fn expand(cols: &[Vec<Block<'_>>]) -> Vec<Vec<F>> {
    cols.iter()
        .map(|c| {
            assert_eq!(c.len() * CHUNK, 1 << 24);
            c.iter()
                .flat_map(|b| (0..CHUNK).map(move |j| b.get(j)))
                .collect()
        })
        .collect()
}

// Drop the temporary oracle before the product tables are built. The later
// opening pass reconstructs both cosets and checks the cap again.
pub(in super::super::super) fn initial_cap(cols: &[Vec<Block<'_>>], worker: &Worker) -> Vec<u32> {
    let tw = Twiddles::<F, Global>::new(1 << 24, worker);
    let expanded = expand(cols);
    let refs: Vec<_> = expanded.iter().map(Vec::as_slice).collect();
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
    let mut cap = Vec::new();
    active.get_cap().add_into_buffer(&mut cap);
    cap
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
        let expanded = expand(cols);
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
            // Two original draws in each coset, before verifier sorting.
            // The first and last may coincide in a different workload.
            let root = fft::domain_generator_for_size::<F>(1 << 25);
            assert_eq!(root, F::new(440564289).pow(4));
            let mut checked = 0;
            for coset in [0, 1] {
                let mut drawn = positions
                    .iter()
                    .zip(&queried)
                    .filter(|(&i, _)| i % 2 == coset);
                if let Some(first) = drawn.next() {
                    for (&i, (rows, _)) in std::iter::once(first).chain(drawn.next_back()) {
                        let x = root.pow(i as u32);
                        for (j, column) in refs.iter().enumerate() {
                            let expected = interpolate_pair(column, x);
                            assert_eq!(expected, [rows[0][j], rows[1][j]], "index {i} column {j}");
                            checked += 2;
                        }
                        println!("PASS direct interpolation at draw {i}, both offsets and all 32 columns");
                    }
                }
            }
            println!("PASS direct interpolation of {checked} opened field values");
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

// Bind the high variables first, leaving the lowest variable free.
// The two rows in a leaf then differ only by the sign of that coordinate.
// This check has no coefficient conversion, twiddle table or FFT index map.
fn interpolate_pair(input: &[F], x: F) -> [F; 2] {
    assert!(input.len().is_power_of_two() && input.len() >= 2);
    let mut values = input.to_vec();
    let mix = |lo: F, mut hi: F, t: F| {
        hi.sub_assign(&lo);
        hi.mul_assign(&t);
        hi.add_assign(&lo);
        hi
    };
    for bit in (1..input.len().trailing_zeros()).rev() {
        let half = 1usize << bit;
        let point = x.pow(1 << bit);
        let (lower, upper) = values[..2 * half].split_at_mut(half);
        for (a, &b) in lower.iter_mut().zip(upper.iter()) {
            *a = mix(*a, b, point);
        }
    }
    let mut opposite = F::ZERO;
    opposite.sub_assign(&x);
    [
        mix(values[0], values[1], x),
        mix(values[0], values[1], opposite),
    ]
}

#[test]
fn transform_order() {
    use crate::gkr::whir::hypercube_to_monomial::{
        multivariate_hypercube_evals_into_coeffs, multivariate_hypercube_evals_into_coeffs_radix4,
    };
    for bits in [5u32, 6, 10, 11] {
        let n = 1usize << bits;
        let input: Vec<F> = (0..n)
            .map(|i| {
                let lo = i & 1;
                let hi = i >> (bits - 1);
                F::new((1 + 3 * lo + 5 * ((i >> 1) & 1) + 7 * hi * lo) as u32)
            })
            .collect();
        let mut mono = input.clone();
        multivariate_hypercube_evals_into_coeffs_radix4(&mut mono, bits);
        let mut scalar = input.clone();
        multivariate_hypercube_evals_into_coeffs(&mut scalar, bits);
        let mut expected = vec![F::ZERO; n];
        for (i, v) in [(0, 1), (1, 3), (2, 5), (n / 2 + 1, 7)] {
            expected[i] = F::new(v);
        }
        assert_eq!(scalar, expected);
        assert_eq!(mono, expected);
        let tw = fft::precompute_all_twiddles_for_fft_serial::<F, Global, false>(n);
        let g = fft::domain_generator_for_size::<F>((n * 2) as u64);
        for a in [0u32, 1] {
            let evals = fft::lde_coset_natural_seq_fused::<F, F>(&mono, g.pow(a), &tw);
            for i in 0..n / 2 {
                let [p, q] = interpolate_pair(&input, g.pow(2 * i as u32 + a));
                assert_eq!([evals[i], evals[i + n / 2]], [p, q]);
            }
            assert_ne!(evals[1], evals[n / 2]);
        }
    }
    println!("PASS scalar and radix-4 conversion, both offsets and every FFT output at four sizes");
}
