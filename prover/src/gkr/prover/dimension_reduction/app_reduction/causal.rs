//! Rebuild the first twenty product sumchecks from the registered standalone
//! columns without supplying the component proof or its transcript records.
mod standard;
use super::*;
use crate::gkr::prover::dimension_reduction::lsb_backward::{
    cubic_round_message, eq_weight, horner4,
};
use crate::gkr::prover::transcript_utils::{
    commit_field_els, draw_random_field_els, draw_random_field_els_with_pow, flatten_field_els_into,
};
use crate::gkr::sumcheck::output_univariate_monomial_form_max_quadratic;
use transcript::{Blake2sTranscript, Seed};

type Tr = Blake2sTranscript<false, E>;
type Quad = [E; 4];

fn plus(mut a: E, b: E) -> E {
    a.add_assign(&b);
    a
}
fn minus(mut a: E, b: E) -> E {
    a.sub_assign(&b);
    a
}
fn times(a: E, b: E) -> E {
    multiply(a, &b)
}
fn line(a: E, b: E, x: E) -> E {
    plus(a, times(x, minus(b, a)))
}
fn combine(row: Quad, base: E) -> E {
    plus(times(row[0], row[1]), times(base, times(row[2], row[3])))
}

fn weights(ps: &[E]) -> Vec<E> {
    let mut w = Vec::with_capacity(1 << ps.len());
    w.push(E::ONE);
    for &p in ps {
        for j in 0..w.len() {
            let r = times(w[j], p);
            w[j] = minus(w[j], r);
            w.push(r);
        }
    }
    w
}

// Independent Boolean endpoint sums and leading term. The production
// builder reconstructs the value at one from the normalized claim.
fn moments(table: &[Quad], suffix: &[E], base: E) -> [E; 3] {
    let w = weights(suffix);
    assert_eq!(table.len(), 2 * w.len());
    let mut out = [E::ZERO; 3];
    for (row, scale) in table.as_chunks::<2>().0.iter().zip(w) {
        let delta = std::array::from_fn(|j| minus(row[1][j], row[0][j]));
        for (a, r) in out.iter_mut().zip([row[0], row[1], delta]) {
            a.add_assign(&times(combine(r, base), scale));
        }
    }
    out
}

#[derive(Debug, PartialEq)]
enum Stop {
    Weight,
    Coordinate,
}

fn message(claim: E, weight: E, tau: E, h: [E; 3]) -> Result<Quad, Stop> {
    let normalized = times(claim, weight.inverse().ok_or(Stop::Weight)?);
    if tau == E::ZERO {
        return Err(Stop::Coordinate);
    }
    let [h0, h1, top] = h;
    assert_eq!(normalized, line(h0, h1, tau));
    let out = output_univariate_monomial_form_max_quadratic::<F, E>(tau, normalized, h0, top);
    assert_eq!(out, cubic_round_message(&h0, &h1, &top, &tau));
    Ok(out)
}

fn emit<const N: usize>(seed: &mut Seed, proof: &mut Vec<u32>, xs: &[E]) -> [E; N] {
    flatten_field_els_into::<F, E>(xs, proof);
    commit_field_els::<F, E, Tr>(seed, xs);
    draw_random_field_els::<F, E, Tr>(seed, N)
        .try_into()
        .unwrap()
}

struct Layer {
    seed: Seed,
    point: Vec<E>,
    base: E,
    claims: [E; 2],
}

fn execute(a: &mut Layer, proof: &mut Vec<u32>, mut rows: Vec<Quad>) -> Result<(), Stop> {
    assert_eq!(rows.len(), 1 << a.point.len());
    let mut claim = plus(a.claims[0], times(a.base, a.claims[1]));
    let mut weight = E::ONE;
    let mut next = Vec::with_capacity(a.point.len() + 1);
    for (i, &p) in a.point.iter().enumerate() {
        let h = moments(&rows, &a.point[i + 1..], a.base);
        let coeff = message(claim, weight, p, h)?;
        let [r] = emit(&mut a.seed, proof, &coeff);
        claim = horner4(&coeff, &r);
        weight = eq_weight(&p, &r);
        for j in 0..rows.len() / 2 {
            rows[j] = std::array::from_fn(|k| line(rows[2 * j][k], rows[2 * j + 1][k], r));
        }
        rows.truncate(rows.len() / 2);
        next.push(r);
    }
    assert_eq!(rows.len(), 1);
    let last = rows[0];
    assert_eq!(claim, times(combine(last, a.base), weight));
    let [split, base] = emit(&mut a.seed, proof, &last);
    next.insert(0, split);
    a.point = next;
    a.base = base;
    a.claims = [line(last[0], last[1], split), line(last[2], last[3], split)];
    Ok(())
}

fn index(layer: usize, offset: usize) -> GKRAddress {
    GKRAddress::InnerLayer { layer, offset }
}

fn build(columns: [Vec<E>; 2], worker: &Worker) -> GKRStorage<F, E> {
    let mut storage = GKRStorage::default();
    let pool = GenericAllocationPool::proxy();
    for (s, rows) in columns.into_iter().enumerate() {
        assert_eq!(rows.len(), 1 << 24);
        storage.insert_extension_at_layer(
            1,
            index(1, s),
            ExtensionFieldPoly::new(rows.into_boxed_slice()),
        );
        for k in 1..=20 {
            let n = 1 << (25 - k);
            forward_pairwise_specialized(
                &mut storage,
                index(k, s),
                index(k + 1, s),
                k + 1,
                n,
                &pool,
                worker,
            );
            let a = storage.get_ext_poly(index(k, s));
            let b = storage.get_ext_poly(index(k + 1, s));
            assert_eq!((a.len(), b.len()), (n, n / 2));
            assert!(a
                .as_chunks::<2>()
                .0
                .iter()
                .zip(b)
                .all(|(ab, &c)| times(ab[0], ab[1]) == c));
        }
    }
    storage
}

fn save(name: &str, words: &[u32]) {
    let bytes: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
    fs::File::create_new(path("FF09_CAUSAL_DIR").join(name))
        .unwrap()
        .write_all(&bytes)
        .unwrap();
}

#[test]
fn controls() {
    let z = E::ZERO;
    let o = E::ONE;
    assert_eq!(message(z, z, z, [z; 3]), Err(Stop::Weight));
    assert_eq!(message(z, o, z, [z; 3]), Err(Stop::Coordinate));
    assert_eq!(message(o, o, o, [z, o, z]).unwrap(), [z, z, o, z]);
    let p = plus(o, o);
    let a = plus(p, o);
    let b = plus(a, o);
    let v = weights(&[z, o]);
    assert_eq!(v, [z, z, o, z]);
    assert_eq!(combine([o, p, a, b], p), plus(p, times(p, times(a, b))));
    let table = [[z, o, o, o], [o, o, z, o], [p, o, z, o], [a, o, o, o]];
    assert_eq!(moments(&table, &[o], p), [p, plus(a, p), z]);
}

#[test]
#[ignore = "requires registered columns and a dedicated CPU host"]
fn produce() {
    rebuild(Through::Products)
}

#[test]
#[ignore = "requires registered columns and a dedicated CPU host"]
fn through_batch() {
    rebuild(Through::Batch)
}

#[test]
#[ignore = "requires registered columns and a dedicated CPU host"]
fn through_first_fold() {
    rebuild(Through::Fold)
}

#[test]
#[ignore = "requires registered columns and a dedicated CPU host"]
fn through_first_outside() {
    rebuild(Through::Outside)
}

#[test]
#[ignore = "requires registered columns and a dedicated CPU host"]
fn through_first_queries() {
    rebuild(Through::Queries)
}

#[test]
#[ignore = "requires registered columns and a dedicated CPU host"]
fn through_base_openings() {
    rebuild(Through::Openings)
}

enum Through {
    Products,
    Batch,
    Fold,
    Outside,
    Queries,
    Openings,
    Pairs,
}

fn rebuild(end: Through) {
    let dir = path("FF09_CAUSAL_DIR");
    assert!(dir.is_absolute());
    fs::create_dir(&dir).unwrap();
    let app = path("FF09_APP_OUTPUT");
    let src = path("FF09_COLUMN_OUTPUT");
    assert!(app.join("complete").is_file() && src.join("complete").is_file());
    let caps = read(path("FF09_ALL_CAPS"));
    assert_eq!(caps.len(), 3085);
    let owner = read(app.join("owner.le32"));
    assert_eq!(caps[1496..], owner);
    let hdr = &caps[6 * 136..7 * 136];
    let top = &owner[111..119];
    let external = read(app.join("challenges.le32"));
    assert_eq!(external.len(), 42);
    let words = read(src.join("255.le32"));
    assert_eq!(
        &words[..13],
        &[
            0x31433946,
            0x50607080,
            0x10203040,
            255,
            0,
            1 << 24,
            32,
            0,
            8,
            2,
            0,
            u32::MAX,
            0
        ]
    );
    assert_eq!(words[3..11], hdr[..8]);
    assert!(words[13..141] == hdr[8..] && words[141..149] == *top);
    let cols = columns(&words[149..], 1 << 24, 32);
    let worker = Worker::new_with_num_threads(2);
    run_from_columns(end, &cols, top, &external, &hdr[8..], worker);
}

// The recorded column header includes the very cap being tested. Only the
// encoded body, top and external words may be supplied to this entry point.
#[test]
#[ignore = "requires stripped standalone columns and a dedicated CPU host"]
fn from_column_body() {
    let dir = path("FF09_CAUSAL_DIR");
    assert!(dir.is_absolute());
    fs::create_dir(&dir).unwrap();
    let src = path("FF09_INITIAL_INPUT");
    let top = read(src.join("top.le32"));
    let external = read(src.join("external.le32"));
    assert_eq!(top.len(), 8);
    assert_eq!(external.len(), 42);
    let words = read(src.join("body.le32"));
    let cols = columns(&words, 1 << 24, 32);
    let worker = Worker::new_with_num_threads(2);
    let cap = standard::initial_cap(&cols, &worker);
    assert_eq!(cap.len(), 128);
    save("initial-cap.le32", &cap);
    run_from_columns(Through::Pairs, &cols, &top, &external, &cap, worker);
}

fn run_from_columns(
    end: Through,
    cols: &[Vec<Block<'_>>],
    top: &[u32],
    external: &[u32],
    cap: &[u32],
    worker: Worker,
) {
    let e = std::array::from_fn(|j| {
        E::from_array_of_base(std::array::from_fn(|k| raw(external[6 * j + k])))
    });
    let circuit = load_circuit(6, 1 << 24);
    let checked = batched::replay(&circuit, cols, top, &e, dense(cols, top, &e), &worker);
    let storage = build(checked, &worker);
    println!("PASS both standalone columns and 33554400 adjacent products");
    let side = |d: usize, s: usize| storage.get_ext_poly(index(25 - d, s));
    let mut checkpoint = Vec::new();
    for s in 0..2 {
        flatten_field_els_into::<F, E>(side(12, s), &mut checkpoint);
    }
    save("checkpoint.le32", &checkpoint);
    let mut seed = Tr::commit_initial(&[top, external, cap].concat());
    let (nonce, _) = draw_random_field_els_with_pow::<F, E, Tr>(&mut seed, 2, 0, &worker);
    assert_eq!(nonce, 0);
    let mut proof = [top, cap, &[nonce as u32, (nonce >> 32) as u32]].concat();
    let initial = [side(4, 0), side(4, 1)].concat();
    let [p, q, r, s, base] = emit(&mut seed, &mut proof, &initial);
    let point = vec![p, q, r, s];
    let w = weights(&point);
    let claims = std::array::from_fn(|i| {
        side(4, i)
            .iter()
            .zip(&w)
            .fold(E::ZERO, |acc, (&v, &k)| plus(acc, times(v, k)))
    });
    let mut a = Layer {
        seed,
        point,
        claims,
        base,
    };
    assert_eq!(proof.len(), 330);
    for d in 4..=23 {
        let [left, right] = [side(d + 1, 0), side(d + 1, 1)];
        assert_eq!((left.len(), right.len()), (2 << d, 2 << d));
        let rows = left
            .as_chunks::<2>()
            .0
            .iter()
            .zip(right.as_chunks::<2>().0.iter())
            .map(|(x, y)| [x[0], x[1], y[0], y[1]])
            .collect();
        execute(&mut a, &mut proof, rows).unwrap();
        assert_eq!(a.point.len(), d + 1);
        println!(
            "PASS generated dimension {d}, word boundary {}",
            proof.len()
        );
    }
    assert_eq!(proof.len(), 7290);
    save("prefix.le32", &proof);
    save("seed.le32", &a.seed.0);
    if !matches!(end, Through::Products) {
        drop(storage);
        standard::extend(a, &mut proof, cols, top, &e, &worker, end);
    }
    save("complete", &[]);
}
