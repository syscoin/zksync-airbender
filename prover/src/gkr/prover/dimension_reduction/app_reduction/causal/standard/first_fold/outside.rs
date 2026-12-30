//! Generate the intermediate oracle and evaluate it at the point drawn
//! from that commitment. Both the evaluations and coefficients are
//! reconstructed from the supplied physical columns.
use super::*;
use crate::gkr::prover::stages::commitment_utils::compute_column_major_lde_from_monomial_form;
use crate::gkr::prover::transcript_utils::add_whir_commitment_to_transcript;
use crate::gkr::whir::{
    commit_single_ext_poly_for_test, evaluate_monomial_form, fold_monomial_form,
    hypercube_to_monomial::{
        multivariate_coeffs_into_hypercube_evals, multivariate_hypercube_evals_into_coeffs_radix4,
    },
    whir_proof::WhirCommitment,
};
use crate::merkle_trees::{
    blake2s_for_everything_tree::Blake2sU32MerkleTreeWithCap, PathQueryable,
};
use fft::Twiddles;
use std::alloc::Global;

type Tree = Blake2sU32MerkleTreeWithCap<Global, false>;

fn coefficients(rows: &[E], alpha: E, worker: &Worker) -> Vec<E> {
    let mut monomial = rows.to_vec();
    let size = monomial.len().ilog2();
    assert!(size > 0);
    multivariate_hypercube_evals_into_coeffs_radix4(&mut monomial, size);
    let mut temp = Vec::with_capacity(rows.len() / 2);
    fold_monomial_form(&mut monomial, &mut temp, &alpha, worker);
    // Compare every low-bit evaluation using the inverse transform,
    // independently of the subsequent OOD point.
    temp.extend_from_slice(&monomial);
    multivariate_coeffs_into_hypercube_evals(&mut temp, size - 1);
    assert_eq!(temp.len() * 2, rows.len());
    for (&v, ab) in temp.iter().zip(rows.as_chunks::<2>().0) {
        assert_eq!(v, line(ab[0], ab[1], alpha));
    }
    monomial
}

fn eval(rows: &[E], alpha: E, mut point: E) -> E {
    let mut folded = Vec::with_capacity(rows.len() / 2);
    folded.extend(
        rows.as_chunks::<2>()
            .0
            .iter()
            .map(|p| line(p[0], p[1], alpha)),
    );
    while folded.len() > 1 {
        for j in 0..folded.len() / 2 {
            folded[j] = line(folded[2 * j], folded[2 * j + 1], point);
        }
        folded.truncate(folded.len() / 2);
        point = times(point, point);
    }
    folded[0]
}

pub(super) fn extend(
    rows: &[E],
    alpha: E,
    mut seed: Seed,
    proof: &mut Vec<u32>,
    worker: &Worker,
) -> (Seed, Vec<E>, E) {
    assert_eq!(rows.len(), 1 << 24);
    assert_eq!(proof.len(), 9316);
    let poly = coefficients(rows, alpha, worker);
    assert_eq!(poly.len(), 1 << 23);
    println!("PASS all 8388608 low-bit folds against monomial inverse");
    let twiddles = Twiddles::<F, Global>::new(poly.len(), worker);
    let cosets = compute_column_major_lde_from_monomial_form(&poly, &twiddles, 4, Some(worker));
    let oracle = commit_single_ext_poly_for_test::<F, E, Tree>(cosets, 32, 16, worker);
    let cap = oracle.tree.get_cap();
    assert_eq!(cap.cap.len(), 16);
    cap.add_into_buffer(proof);
    assert_eq!(proof.len(), 9444);
    let commitment = WhirCommitment::<F, Tree> {
        cap,
        _marker: std::marker::PhantomData,
    };
    add_whir_commitment_to_transcript::<F, E, Tr, Tree>(&mut seed, &commitment);
    save("cap-seed.le32", &seed.0);
    let (nonce, draw) = draw_random_field_els_with_pow::<F, E, Tr>(&mut seed, 1, 11, worker);
    proof.extend_from_slice(&[nonce as u32, (nonce >> 32) as u32]);
    save("outside-digest.le32", &seed.0);
    let point = draw[0];
    let value = evaluate_monomial_form(&poly, &point, worker);
    assert_eq!(value, eval(rows, alpha, point));
    export("outside-point.le32", &[point]);
    flatten_field_els_into::<F, E>(&[value], proof);
    commit_field_els::<F, E, Tr>(&mut seed, &[value]);
    save("outside-seed.le32", &seed.0);
    assert_eq!(proof.len(), 9452);
    save("outside.le32", proof);
    println!("PASS generated 16 digests, OOD nonce {nonce}, coefficient and evaluation agreement at word 9452");
    (seed, poly, point)
}

#[test]
fn controls() {
    let w = Worker::new_with_num_threads(1);
    let x = |n| scale(E::ONE, F::new(n));
    let a = x(7);
    let t = [x(2), x(3), x(4), x(9), x(5), x(1), x(6), x(8)];
    let p = coefficients(&t, a, &w);
    assert_eq!(p[0], x(9));
    for y in [E::ZERO, E::ONE, x(23)] {
        assert_eq!(total(&p, y), eval(&t, a, y));
    }
}
