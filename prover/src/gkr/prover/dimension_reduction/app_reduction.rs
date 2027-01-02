//! Test-only replay of the Ext6 pairwise reduction. The inputs below
//! are reconstructed rows, not polynomials taken from a proof.
mod batched;
mod causal;
use super::forward::forward_pairwise_specialized;
use crate::allocation_pool::GenericAllocationPool;
use crate::gkr::prover::{
    forward_loop::{
        inits_and_teardowns::{evaluate_init, evaluate_teardown},
        utils::evaluate_memory_query,
    },
    GKRExternalChallenges,
};
use crate::gkr::sumcheck::access_and_fold::{ExtensionFieldPoly, GKRStorage};
use cs::definitions::GKRAddress;
use cs::gkr_compiler::{
    GKRCacheRelation, GKRCircuitArtifact, OutputType, SpecialMemoryContributionRelation,
};
use field::baby_bear::{base::BabyBearField as F, ext6::BabyBearExt6 as E};
use field::{Field, FieldExtension};
use std::{env, fs, io::Write, path::PathBuf};
use worker::Worker;

const P: u32 = 2013265921;
const CHUNK: usize = 4096;
const JOBS: [(u32, usize, usize); 11] = [
    (1, 24, 4),
    (2, 24, 4),
    (3, 24, 4),
    (4, 23, 4),
    (16, 24, 4),
    (17, 24, 4),
    (255, 24, 0),
    (1991, 20, 44),
    (1996, 22, 17),
    (1997, 22, 15),
    (1998, 22, 13),
];

const CIRCUITS: [&str; 11] = [
    "unrolled_circuits/add_sub_lui_auipc_mop",
    "unrolled_circuits/jump_branch_slt",
    "unrolled_circuits/shift_binary",
    "unrolled_circuits/mul_div_unsigned",
    "unrolled_circuits/load_store_word_only",
    "unrolled_circuits/load_store_subword_only",
    "unrolled_circuits/inits_and_teardowns",
    "blake2_with_compression",
    "keccak_theta_rho",
    "keccak_column_parity",
    "keccak_chi5",
];

fn load_circuit(i: usize, trace_len: usize) -> GKRCircuitArtifact<F> {
    let file = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../circuit_defs")
        .join(CIRCUITS[i])
        .join("generated/layout.json");
    let circuit: GKRCircuitArtifact<F> = serde_json::from_slice(&fs::read(file).unwrap()).unwrap();
    assert_eq!(circuit.trace_len, trace_len);
    let layer = circuit.layers.len();
    let first = [2, 2, 4, 6, 2, 2, 0, 2, 0, 0, 0][i];
    assert_eq!(
        circuit.global_output_map[&OutputType::PermutationProduct],
        [
            GKRAddress::InnerLayer {
                layer,
                offset: first
            },
            GKRAddress::InnerLayer {
                layer,
                offset: first + 1
            },
        ]
    );
    circuit
}

fn relations(
    circuit: &GKRCircuitArtifact<F>,
    lanes: usize,
) -> Vec<&SpecialMemoryContributionRelation> {
    let mut queries = Vec::new();
    let width = circuit.memory_layout.total_width;
    for (address, relation) in &circuit.layers[0].cached_relations {
        if let GKRCacheRelation::MemoryTuple(query) = relation {
            // The CPU reader relies on the compiled dependency bounds.
            for input in relation.dependencies() {
                assert!(matches!(input,GKRAddress::BaseLayerMemory(col) if col<width));
            }
            assert_eq!(
                *address,
                GKRAddress::Cached {
                    layer: 0,
                    offset: queries.len()
                }
            );
            queries.push(query);
        }
    }
    assert_eq!(queries.len(), 2 * lanes);
    queries
}

fn cache_slot(lane: usize, side: usize, lanes: usize) -> usize {
    let first = lane / 2 * 2;
    2 * first + lane % 2 + side * (lanes - first).min(2)
}

#[test]
fn compiled_slots() {
    for (i, (_, log, lanes)) in JOBS.into_iter().enumerate() {
        let c = load_circuit(i, 1 << log);
        let queries = relations(&c, lanes);
        let mut slots: Vec<_> = (0..2 * lanes)
            .map(|k| cache_slot(k / 2, k % 2, lanes))
            .collect();
        slots.sort_unstable();
        assert_eq!(slots, (0..queries.len()).collect::<Vec<_>>());
    }
}

fn path(key: &str) -> PathBuf {
    PathBuf::from(env::var_os(key).expect(key))
}

fn read(p: PathBuf) -> Vec<u32> {
    let bytes = fs::read(p).unwrap();
    let (chunks, rest) = bytes.as_chunks::<4>();
    assert!(rest.is_empty());
    chunks.iter().map(|v| u32::from_le_bytes(*v)).collect()
}

fn raw(v: u32) -> F {
    assert!(v < P);
    F::from_raw_u32(v)
}

struct Col {
    base: F,
    terms: Vec<(F, usize)>,
}

impl Col {
    fn read(it: &mut impl Iterator<Item = u32>) -> Self {
        let base = raw(it.next().unwrap());
        let n = it.next().unwrap();
        assert!(n <= 2);
        let terms = (0..n)
            .map(|_| (raw(it.next().unwrap()), it.next().unwrap() as usize))
            .collect();
        Self { base, terms }
    }

    fn eval(&self, v: &[F]) -> F {
        self.terms.iter().fold(self.base, |mut s, &(mut a, k)| {
            a.mul_assign(&v[k]);
            s.add_assign(&a);
            s
        })
    }
}

struct Form {
    space: Col,
    parts: Vec<(usize, Col)>,
}

impl Form {
    fn read(line: &str, tag: u32, pos: usize) -> Self {
        let mut it = line
            .split_whitespace()
            .map(|word| word.parse::<u32>().unwrap());
        assert_eq!(it.next(), Some(tag));
        assert_eq!(it.next(), Some((pos / 2) as u32));
        assert_eq!(it.next(), Some((pos % 2) as u32));
        let space = Col::read(&mut it);
        let mut parts = vec![];
        let mut lower = 0;
        while let Some(k) = it.next() {
            assert!(k >= lower && k < 6);
            lower = k + 1;
            parts.push((k as usize, Col::read(&mut it)));
        }
        Self { space, parts }
    }

    fn factor(&self, v: &[F], e: &[E; 7]) -> E {
        let mut acc = e[6];
        acc.add_assign_base(&self.space.eval(v));
        for (k, c) in &self.parts {
            let mut term = e[*k];
            term.mul_assign_by_base(&c.eval(v));
            acc.add_assign(&term);
        }
        acc
    }
}

enum Block<'a> {
    Fill(F),
    Words(&'a [u32]),
}

impl Block<'_> {
    fn get(&self, j: usize) -> F {
        match self {
            Self::Fill(x) => *x,
            Self::Words(xs) => raw(xs[j]),
        }
    }
}

fn columns(mut words: &[u32], height: usize, width: usize) -> Vec<Vec<Block<'_>>> {
    let mut cols = Vec::with_capacity(width);
    for i in 0..width {
        assert_eq!(words[0], i as u32);
        words = &words[1..];
        let mut col = Vec::with_capacity(height / CHUNK);
        for _ in 0..height / CHUNK {
            let val = words[0];
            words = &words[1..];
            if val == u32::MAX {
                let (part, rest) = words.split_at(CHUNK);
                assert!(part.iter().all(|&v| v < P) && part.iter().any(|&v| v != part[0]));
                col.push(Block::Words(part));
                words = rest;
            } else {
                col.push(Block::Fill(raw(val)));
            }
        }
        cols.push(col);
    }
    assert!(words.is_empty());
    cols
}

fn ordinary(
    cols: &[Vec<Block<'_>>],
    selector: usize,
    used: usize,
    forms: &[Form],
    e: &[E; 7],
    queries: &[&SpecialMemoryContributionRelation],
) -> [Vec<E>; 2] {
    let n = cols[0].len() * CHUNK;
    assert!(used <= n);
    let mut out = [vec![E::ONE; n], vec![E::ONE; n]];
    let mut v = vec![F::ZERO; cols.len()];
    let ch = GKRExternalChallenges::from_slice(e);
    for r in 0..n {
        let (b, j) = (r / CHUNK, r % CHUNK);
        let mask = cols[selector][b].get(j);
        if r >= used {
            assert_eq!(mask, F::ZERO);
            continue;
        }
        assert_eq!(mask, F::ONE);
        for (x, col) in v.iter_mut().zip(cols) {
            *x = col[b].get(j);
        }
        let refs: Vec<_> = v.iter().map(std::slice::from_ref).collect();
        for (k, f) in forms.iter().enumerate() {
            let pos = cache_slot(k / 2, k % 2, forms.len() / 2);
            let actual = evaluate_memory_query(queries[pos], 0, &refs, &ch);
            assert!(
                actual == f.factor(&v, e),
                "ordinary cache disagreement at lane {}",
                k / 2
            );
            out[k % 2][r].mul_assign(&actual);
        }
    }
    out
}

fn dense(cols: &[Vec<Block<'_>>], tops: &[u32], e: &[E; 7]) -> [Vec<E>; 2] {
    assert_eq!((cols.len(), tops.len()), (32, 8));
    let n = 1 << 24;
    let ch = GKRExternalChallenges::from_slice(e);
    let mut out = [vec![E::ONE; n], vec![E::ONE; n]];
    for (k, &top) in tops.iter().enumerate() {
        assert!(top < 32 && !tops[..k].contains(&top));
        for r in 0..n {
            let addr = (top << 26) + 4 * r as u32;
            let mut initial = e[6];
            initial.add_assign_base(&F::ONE);
            for (mut c, limb) in [(e[0], addr & 65535), (e[1], addr >> 16)] {
                c.mul_assign_by_base(&F::new(limb));
                initial.add_assign(&c);
            }
            let mut last = initial;
            for (q, off) in [2, 3, 0, 1].into_iter().enumerate() {
                let x = cols[4 * k + off][r / CHUNK].get(r % CHUNK);
                if x != F::ZERO {
                    let mut term = e[2 + q];
                    term.mul_assign_by_base(&x);
                    last.add_assign(&term);
                }
            }
            let lo = [F::new((4 * r as u32) % 65536)];
            let hi = [F::new((r / 16384) as u32)];
            let local: [F; 4] = std::array::from_fn(|j| cols[4 * k + j][r / CHUNK].get(r % CHUNK));
            let sources = local.each_ref().map(std::slice::from_ref);
            let write = evaluate_init(0, top, 10, &lo, &hi, &ch);
            let read = evaluate_teardown(0, top, 10, [2, 3], [0, 1], &sources, &lo, &hi, &ch);
            assert!(
                read == last && write == initial,
                "standalone factor disagreement"
            );
            out[0][r].mul_assign(&read);
            out[1][r].mul_assign(&write);
        }
    }
    out
}

fn multiply(mut a: E, b: &E) -> E {
    a.mul_assign(b);
    a
}

fn reduce(rows: Vec<E>, worker: &Worker) -> [E; 16] {
    let height = rows.len();
    assert!(height.is_power_of_two() && height >= 32);
    // This independent reference uses consecutive intervals and a left
    // fold, so a transposed or shifted reduction cannot hide in a total.
    let span = height / 16;
    let expected: [E; 16] =
        std::array::from_fn(|j| rows[j * span..(j + 1) * span].iter().fold(E::ONE, multiply));
    let mut storage = GKRStorage::<F, E>::default();
    let addr = |layer| GKRAddress::InnerLayer { layer, offset: 0 };
    storage.insert_extension_at_layer(1, addr(1), ExtensionFieldPoly::new(rows.into_boxed_slice()));
    let pool = GenericAllocationPool::proxy();
    let mut layer = 1;
    let mut n = height;
    let mut checked = 0;
    while n > 16 {
        let i = addr(layer);
        let o = addr(layer + 1);
        assert_eq!(storage.get_ext_poly(i).len(), n);
        forward_pairwise_specialized(&mut storage, i, o, layer + 1, n, &pool, worker);
        let a = storage.get_ext_poly(i);
        let b = storage.get_ext_poly(o);
        assert_eq!(b.len(), n / 2);
        for (idx, pair) in a.as_chunks::<2>().0.iter().enumerate() {
            assert!(
                b[idx] == multiply(pair[0], &pair[1]),
                "incorrect adjacent product"
            );
            checked += 1;
        }
        n /= 2;
        layer += 1;
    }
    assert_eq!(checked, height - 16);
    let actual = storage.get_ext_poly(addr(layer));
    assert!(actual == expected, "incorrect ordered products");
    actual.try_into().unwrap()
}

#[test]
fn ordered_intervals() {
    let worker = Worker::new_with_num_threads(2);
    for n in [32, 1024, 16384] {
        let rows = (0..n)
            .map(|j| E::from_array_of_base(std::array::from_fn(|k| F::new((6 * j + k + 1) as u32))))
            .collect();
        let got = reduce(rows, &worker);
        assert_ne!(got[0], got[1]);
    }
}

#[test]
#[ignore = "requires the private column capture and checked layout"]
fn app_memory() {
    replay_capture(false)
}

#[test]
#[ignore = "requires the private column capture and full-height storage"]
fn app_columns() {
    replay_capture(true)
}

fn replay_capture(batched: bool) {
    let worker = Worker::new_with_num_threads(2);
    let src = fs::read_to_string(path("FF09_LAYOUT")).unwrap();
    let mut lines = src.lines();
    let dir = path("FF09_COLUMN_OUTPUT");
    let caps = read(path("FF09_ALL_CAPS"));
    assert_eq!(caps.len(), 3085);
    let owner = &caps[1496..];
    let data = path("FF09_APP_OUTPUT");
    assert!(dir.join("complete").is_file() && data.join("complete").is_file());
    assert_eq!(owner, read(data.join("owner.le32")));
    let challenges = read(data.join("challenges.le32"));
    assert_eq!(challenges.len(), 42);
    let e = std::array::from_fn(|k| {
        E::from_array_of_base(std::array::from_fn(|c| raw(challenges[6 * k + c])))
    });
    let mut buf = Vec::new();
    let mut count = 0;
    for (i, (tag, log, width)) in JOBS.into_iter().enumerate() {
        let words = read(dir.join(format!("{tag}.le32")));
        let h = &caps[136 * i..136 * (i + 1)];
        assert_eq!(&words[..3], &[0x31433946, 0x50607080, 0x10203040]);
        assert_eq!(&words[3..11], &h[..8]);
        assert_eq!(&words[13..141], &h[8..]);
        let height = 1usize << log;
        assert_eq!((h[0], h[2]), (tag, height as u32));
        let size = h[3] as usize;
        assert!((1..=225).contains(&size));
        let circuit = load_circuit(i, height);
        assert_eq!(size, circuit.memory_layout.total_width);
        let queries = relations(&circuit, width);
        let (tops, body) = if tag == 255 {
            (&owner[111..119], &words[149..])
        } else {
            (&[][..], &words[141..])
        };
        let cols = columns(body, height, size);
        let sides = if tag == 255 {
            assert_eq!(&words[11..13], &[u32::MAX, 0]);
            assert_eq!(&words[141..149], &owner[111..119]);
            dense(&cols, tops, &e)
        } else {
            let forms: Vec<_> = (0..2 * width)
                .map(|j| Form::read(lines.next().unwrap(), tag, j))
                .collect();
            ordinary(
                &cols,
                words[11] as usize,
                words[12] as usize,
                &forms,
                &e,
                &queries,
            )
        };
        let sides = if batched {
            let result = batched::replay(&circuit, &cols, tops, &e, sides, &worker);
            println!("PASS projected CPU columns family {tag}, {height} rows on each side");
            result
        } else {
            sides
        };
        for rows in sides {
            for result in reduce(rows, &worker) {
                for x in <E as FieldExtension<F>>::into_coeffs(result) {
                    buf.extend_from_slice(&x.raw_u32_value().to_le_bytes());
                }
            }
            count += height - 16;
        }
        println!(
            "PASS CPU factors and ordered reduction family {tag}, height {height}, both sides"
        );
    }
    assert!(lines.next().is_none());
    assert_eq!(buf.len(), 11 * 2 * 16 * 24);
    fs::File::create_new(path("FF09_PRODUCTS"))
        .unwrap()
        .write_all(&buf)
        .unwrap();
    println!("PASS {count} individual adjacent products and 352 interval checks");
}
