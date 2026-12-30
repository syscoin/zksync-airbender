//! Derive the first WHIR message directly from the original columns.
//! The full equality table is used only to cross-check against the CPU kernel.
pub(super) mod base;
mod outside;
mod query;
use super::*;

fn quad(a: E, b: E, z: E) -> [E; 3] {
    let u = minus(E::ONE, z);
    let v = minus(z, u);
    let d = minus(b, a);
    [times(a, u), plus(times(d, u), times(a, v)), times(d, v)]
}

fn eval([a, b, c]: [E; 3], r: E) -> E {
    plus(a, times(r, plus(b, times(r, c))))
}

fn mixed(cols: &[Vec<Block<'_>>], gamma: E) -> Vec<E> {
    assert_eq!(cols.len(), 32);
    let mut rows = vec![E::ZERO; ROWS];
    let mut power = E::ONE;
    for col in cols {
        assert_eq!(col.len() * CHUNK, ROWS);
        for (part, block) in rows.as_chunks_mut::<CHUNK>().0.iter_mut().zip(col) {
            if matches!(block, Block::Fill(z) if *z==F::ZERO) {
                continue;
            }
            for (i, x) in part.iter_mut().enumerate() {
                x.add_assign(&scale(power, block.get(i)));
            }
        }
        power = times(power, gamma);
    }
    rows
}

fn endpoints(rows: &[E], w: &[E]) -> [E; 2] {
    assert_eq!(rows.len(), 2 * w.len());
    let mut out = [E::ZERO; 2];
    for (pair, &weight) in rows.as_chunks::<2>().0.iter().zip(w) {
        for (acc, &x) in out.iter_mut().zip(pair) {
            acc.add_assign(&times(x, weight));
        }
    }
    out
}

fn export(name: &str, values: &[E]) {
    let mut words = Vec::new();
    flatten_field_els_into::<F, E>(values, &mut words);
    save(name, &words);
}

pub(super) fn extend(
    mut a: Layer,
    proof: &mut Vec<u32>,
    cols: &[Vec<Block<'_>>],
    packet: &[E; 34],
    gamma: E,
    worker: &Worker,
    end: Through,
) {
    assert_eq!(proof.len(), 9296);
    let rows = mixed(cols, gamma);
    let z = a.point[0];
    let w = weights(&a.point[1..]);
    let [left, right] = endpoints(&rows, &w);
    let claim = total(&packet[..32], gamma);
    assert_eq!(line(left, right, z), claim);
    let coeff = quad(left, right, z);
    let (f0, f1, fh) =
        crate::gkr::whir::special_three_point_eval::<F, E>(&rows, &weights(&a.point), worker);
    let half = plus(E::ONE, E::ONE).inverse().unwrap();
    assert_eq!(plus(f0, f1), claim);
    assert_eq!(
        [f0, f1, fh],
        [E::ZERO, E::ONE, half].map(|x| eval(coeff, x))
    );
    export("fold-point.le32", &a.point);
    export("fold-input.le32", &[left, right, claim, f0, f1, fh]);
    flatten_field_els_into::<F, E>(&coeff, proof);
    commit_field_els::<F, E, Tr>(&mut a.seed, &coeff);
    save("fold-seed.le32", &a.seed.0);
    let (nonce, draw) = draw_random_field_els_with_pow::<F, E, Tr>(&mut a.seed, 1, 7, worker);
    proof.extend_from_slice(&[nonce as u32, (nonce >> 32) as u32]);
    let alpha = draw[0];
    let next = eval(coeff, alpha);
    let mut folded = E::ZERO;
    for (p, r) in rows.as_chunks::<2>().0.iter().zip(w) {
        folded.add_assign(&times(line(p[0], p[1], alpha), r));
    }
    assert_eq!(next, times(folded, eq_weight(&z, &alpha)));
    export("fold-output.le32", &[alpha, next, folded]);
    save("fold-digest.le32", &a.seed.0);
    assert_eq!(proof.len(), 9316);
    save("folded.le32", proof);
    println!("PASS mixed 32 physical columns, checked CPU values at 0, 1, half and folded claim, 9316 words, fold nonce {nonce}");
    if matches!(
        end,
        Through::Outside | Through::Queries | Through::Openings | Through::Pairs
    ) {
        let (seed, poly, outside) = outside::extend(&rows, alpha, a.seed, proof, worker);
        if matches!(end, Through::Queries | Through::Openings | Through::Pairs) {
            let indices = query::extend(seed, proof, worker);
            if matches!(end, Through::Pairs) {
                export_eval_pairs(
                    &rows,
                    &poly,
                    alpha,
                    &a.point,
                    outside,
                    &query::ordered(&indices),
                );
            }
            drop(poly);
            if matches!(end, Through::Openings | Through::Pairs) {
                base::extend(cols, &indices, proof, worker);
            }
        }
    }
}

fn export_eval_pairs(rows: &[E], poly: &[E], alpha: E, point: &[E], outside: E, order: &[u32]) {
    assert_eq!(rows.len(), 1 << 24);
    assert_eq!(poly.len(), 1 << 23);
    assert_eq!(point.len(), 24);
    assert_eq!(order.len(), 328 * 3);
    let mut t: Vec<E> = rows
        .as_chunks::<2>()
        .0
        .iter()
        .map(|ab| line(ab[0], ab[1], alpha))
        .collect();
    for &z in point[2..].iter().rev() {
        let half = t.len() / 2;
        let (lo, hi) = t.split_at_mut(half);
        for (a, &b) in lo.iter_mut().zip(hi.iter()) {
            *a = line(*a, b, z);
        }
        t.truncate(half);
    }
    assert_eq!(t.len(), 2);
    let mut out = Vec::with_capacity(660);
    out.extend_from_slice(&t);
    drop(t);
    // The next round consumes a stack of openings. Keep repeated draws
    // at their original positions and read the sorted sequence backwards.
    for q in order.as_chunks::<3>().0.iter().rev() {
        let i = q[1];
        assert!(i < 1 << 24 && q[2] < 328);
        assert_eq!(q[0], ((i & 1) << 23) | (i >> 1));
        let x = F::new(440564289).pow(16 * i);
        let (mut a, mut d) = (E::ZERO, E::ZERO);
        for c in poly.as_chunks::<2>().0.iter().rev() {
            a = plus(c[0], scale(a, x));
            d = plus(c[1], scale(d, x));
        }
        out.extend_from_slice(&[a, plus(a, d)]);
    }
    // Split into even and odd coefficients before sampling the last pair.
    let x = times(outside, outside);
    let (mut a, mut d) = (E::ZERO, E::ZERO);
    for c in poly.as_chunks::<2>().0.iter().rev() {
        a = plus(c[0], times(a, x));
        d = plus(c[1], times(d, x));
    }
    out.extend_from_slice(&[a, plus(a, d)]);
    assert_eq!(out.len(), 660);
    export("eval-pairs.le32", &out);
}

#[test]
fn controls() {
    let x = |n| scale(E::ONE, F::new(n));
    let [a, b] = endpoints(&[x(1), x(2), x(3), x(6)], &weights(&[x(3)]));
    assert_eq!([a, b], [x(7), x(14)]);
    assert_ne!(
        [a, b],
        endpoints(&[x(1), x(3), x(2), x(6)], &weights(&[x(3)]))
    );
    for z in [E::ZERO, E::ONE, x(4)] {
        let c = quad(a, b, z);
        for r in [E::ZERO, E::ONE, x(7)] {
            assert_eq!(eval(c, r), times(line(a, b, r), eq_weight(&z, &r)));
        }
        assert_eq!(plus(eval(c, E::ZERO), eval(c, E::ONE)), line(a, b, z));
    }
}
