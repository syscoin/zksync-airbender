//! Construct the standard layers without importing a proof. Fold the
//! original child values, preserving each occurrence in compiler order.
mod first_fold;
use super::*;
pub(super) use first_fold::base::initial_cap;

type Windows = [E; 16];
type Middle = [E; 8];
const ROWS: usize = 1 << 24;

fn scale(mut x: E, k: F) -> E {
    x.mul_assign_by_base(&k);
    x
}

fn combine_pairs(xs: &[E], base: E) -> E {
    assert_eq!(xs.len() % 2, 0);
    xs.as_chunks::<2>()
        .0
        .iter()
        .rev()
        .fold(E::ZERO, |acc, v| plus(times(v[0], v[1]), times(base, acc)))
}

fn total(xs: &[E], base: E) -> E {
    xs.iter()
        .rev()
        .fold(E::ZERO, |acc, x| plus(*x, times(base, acc)))
}

// Endpoints on the two sides of the current low bit, and the product of
// slopes. All three use exactly the same remaining suffix weights.
fn triple<const N: usize>(rows: &[[E; N]], ps: &[E], base: E) -> [E; 3] {
    let w = weights(ps);
    assert_eq!(rows.len(), 2 * w.len());
    let mut out = [E::ZERO; 3];
    for (pair, r) in rows.as_chunks::<2>().0.iter().zip(w) {
        let delta: [E; N] = std::array::from_fn(|i| minus(pair[1][i], pair[0][i]));
        for (a, v) in out.iter_mut().zip([&pair[0], &pair[1], &delta]) {
            a.add_assign(&times(combine_pairs(v, base), r));
        }
    }
    out
}

fn reduce<const N: usize>(
    mut rows: Vec<[E; N]>,
    a: &mut Layer,
    proof: &mut Vec<u32>,
    claims: &[E],
) -> Result<[E; N], Stop> {
    assert_eq!(2 * claims.len(), N);
    assert_eq!(rows.len(), 1 << a.point.len());
    let mut claim = total(claims, a.base);
    let mut weight = E::ONE;
    let mut next = Vec::with_capacity(a.point.len());
    for (j, &tau) in a.point.iter().enumerate() {
        let h = triple(&rows, &a.point[j + 1..], a.base);
        let coeff = message(claim, weight, tau, h)?;
        let [r] = emit(&mut a.seed, proof, &coeff);
        next.push(r);
        claim = horner4(&coeff, &r);
        weight = eq_weight(&tau, &r);
        for i in 0..rows.len() / 2 {
            rows[i] = std::array::from_fn(|j| line(rows[2 * i][j], rows[2 * i + 1][j], r));
        }
        rows.truncate(rows.len() / 2);
    }
    assert_eq!(rows.len(), 1);
    assert_eq!(claim, times(weight, combine_pairs(&rows[0], a.base)));
    a.point = next;
    Ok(rows[0])
}

// Adjacent pairs within each quartet are the two initialization factors,
// then the two teardown factors, for that pair of address windows.
fn windows(cols: &[Vec<Block<'_>>], tops: &[u32], e: &[E; 7]) -> Vec<Windows> {
    let ch = GKRExternalChallenges::from_slice(e);
    let mut rows = Vec::with_capacity(ROWS);
    for r in 0..ROWS {
        let lo = [F::new((4 * r as u32) % 65536)];
        let hi = [F::new((r / 16384) as u32)];
        let mut row = [E::ZERO; 16];
        for (k, &top) in tops.iter().enumerate() {
            let j = 4 * (k / 2) + k % 2;
            let local: [F; 4] = std::array::from_fn(|i| cols[4 * k + i][r / CHUNK].get(r % CHUNK));
            let sources = local.each_ref().map(std::slice::from_ref);
            row[j] = evaluate_init(0, top, 10, &lo, &hi, &ch);
            row[j + 2] = evaluate_teardown(0, top, 10, [2, 3], [0, 1], &sources, &lo, &hi, &ch);
        }
        rows.push(row);
    }
    rows
}

const ROUTE: [usize; 8] = [1, 3, 5, 7, 0, 2, 4, 6];
fn middle(xs: &Windows) -> Middle {
    ROUTE.map(|i| times(xs[2 * i], xs[2 * i + 1]))
}
fn upper(xs: &Middle) -> Quad {
    std::array::from_fn(|i| times(xs[2 * i], xs[2 * i + 1]))
}

fn scatter(xs: Middle) -> Middle {
    let mut out = [E::ZERO; 8];
    for (i, x) in ROUTE.into_iter().zip(xs) {
        out[i] = x;
    }
    assert_eq!(ROUTE.map(|j| out[j]), xs);
    out
}

fn physical(col: &[Block<'_>], w: &[E]) -> E {
    assert_eq!(w.len(), col.len() * CHUNK);
    let mut acc = E::ZERO;
    for (c, ws) in col.iter().zip(w.as_chunks::<CHUNK>().0.iter()) {
        if matches!(c,Block::Fill(z) if *z==F::ZERO) {
            continue;
        }
        for (j, r) in ws.iter().enumerate() {
            acc.add_assign(&scale(*r, c.get(j)));
        }
    }
    acc
}

fn linear(point: &[E], offset: usize) -> E {
    point.iter().enumerate().fold(E::ZERO, |a, (i, r)| {
        plus(a, scale(*r, F::new(1u32 << (i + offset))))
    })
}

fn expanded(xs: &[E; 34], tops: &[u32], e: &[E; 7]) -> Windows {
    let mut out = [E::ZERO; 16];
    for (k, &t) in tops.iter().enumerate() {
        let j = 4 * (k / 2) + k % 2;
        let hi = plus(xs[33], scale(E::ONE, F::new(t * 1024)));
        let init = plus(
            plus(e[6], E::ONE),
            plus(times(e[0], xs[32]), times(e[1], hi)),
        );
        out[j] = init;
        out[j + 2] = [2, 3, 0, 1]
            .into_iter()
            .enumerate()
            .fold(init, |a, (i, c)| plus(a, times(e[2 + i], xs[4 * k + c])));
    }
    out
}

pub(super) fn extend(
    mut a: Layer,
    proof: &mut Vec<u32>,
    cols: &[Vec<Block<'_>>],
    tops: &[u32],
    e: &[E; 7],
    worker: &Worker,
    end: Through,
) {
    assert_eq!(a.point.len(), 24);
    let bottom = windows(cols, tops, e);
    let mids: Vec<_> = bottom.iter().map(middle).collect();
    let first = mids.iter().map(upper).collect();
    let initial = a.claims;
    let four = reduce(first, &mut a, proof, &initial).unwrap();
    [a.base] = emit(&mut a.seed, proof, &four);
    assert_eq!(proof.len(), 7890);
    println!("PASS standard 2 to 4 at word 7890");
    let eight = scatter(reduce(mids, &mut a, proof, &four).unwrap());
    [a.base] = emit(&mut a.seed, proof, &eight);
    assert_eq!(proof.len(), 8514);
    println!("PASS standard 4 to 8 at word 8514");
    let factors = reduce(bottom, &mut a, proof, &eight).unwrap();
    let w = weights(&a.point);
    let mut packet = [E::ZERO; 34];
    for (target, col) in packet[..32].iter_mut().zip(cols) {
        *target = physical(col, &w);
    }
    drop(w);
    packet[32] = linear(&a.point[..14], 2);
    packet[33] = linear(&a.point[14..], 0);
    assert_eq!(expanded(&packet, tops, e), factors);
    let [_base] = emit(&mut a.seed, proof, &packet);
    assert_eq!(proof.len(), 9294);
    save("gkr.le32", proof);
    save("batch-input.le32", &a.seed.0);
    let (nonce, draw) = draw_random_field_els_with_pow::<F, E, Tr>(&mut a.seed, 1, 11, worker);
    proof.extend_from_slice(&[nonce as u32, (nonce >> 32) as u32]);
    save("batched.le32", proof);
    save("batch-digest.le32", &a.seed.0);
    let mut words = Vec::new();
    flatten_field_els_into::<F, E>(&draw, &mut words);
    save("gamma.le32", &words);
    println!("PASS standard 8 to 34 at word 9294, batch nonce {nonce}");
    if matches!(
        end,
        Through::Fold | Through::Outside | Through::Queries | Through::Openings | Through::Pairs
    ) {
        first_fold::extend(a, proof, cols, &packet, draw[0], worker, end);
    }
}

#[test]
fn controls() {
    let z = E::ZERO;
    let o = E::ONE;
    let v: Middle = std::array::from_fn(|i| scale(o, F::new(i as u32)));
    let xs = scatter(v);
    assert_eq!(xs, [v[4], v[0], v[5], v[1], v[6], v[2], v[7], v[3]]);
    assert_ne!(xs, v);
    assert_eq!(linear(&[o, z, o], 2), scale(o, F::new(20)));
    let rows = [[o, z, o, o], [o, o, z, z], [z, z, o, z], [o, o, o, o]];
    assert_eq!(triple(&rows, &[o], v[3]), moments(&rows, &[o], v[3]));
    assert_eq!(total(&[v[1], v[2], v[3]], v[2]), scale(o, F::new(17)));
    let mut p = [z; 34];
    p[31] = o;
    let before = expanded(&p, &[0; 8], &[o; 7]);
    p.swap(31, 32);
    assert_ne!(expanded(&p, &[0; 8], &[o; 7]), before);
}
