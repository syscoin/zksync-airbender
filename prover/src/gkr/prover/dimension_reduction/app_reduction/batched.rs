//! Full-height replay of the memory subgraph. No lookup, sumcheck or
//! commitment code runs here. All inputs are from the private CPU job.
use super::*;
use crate::gkr::prover::forward_loop::evaluate_layer;
use crate::gkr::sumcheck::access_and_fold::BaseFieldPoly;
use crate::gkr::virtual_polys::init_and_teardown_base::materialize_virtual_inits_and_teardowns_base_address_setup_poly;
use crate::gkr::witness_gen::family_circuits::GKRFullWitnessTrace;
use cs::definitions::VirtualSetupPoly;
use cs::gkr_compiler::{
    GKRLayerDescription, GKRRelation as R, InitsOrTeardownsTimestampAndValue as Window,
};
use std::{alloc::Global, collections::BTreeSet};

fn setup() -> [GKRAddress; 2] {
    [
        VirtualSetupPoly::InitsAndTeardownsLow,
        VirtualSetupPoly::InitsAndTeardownsHigh,
    ]
    .map(GKRAddress::VirtualSetup)
}

// The set marks live destinations only. The original gate contains the
// ordered operands and any repeated inputs, even if their values coincide.
fn project(c: &GKRCircuitArtifact<F>) -> Vec<GKRLayerDescription<F>> {
    let mut layers = c.layers.clone();
    let mut live: BTreeSet<_> = c.global_output_map[&OutputType::PermutationProduct]
        .iter()
        .copied()
        .collect();
    assert_eq!(live.len(), 2);
    let mut windows = [[false; 8]; 2];
    for (i, layer) in layers.iter_mut().enumerate().rev() {
        assert_eq!(layer.layer, i);
        let mut remaining = live.clone();
        let mut next = BTreeSet::new();
        for gates in [&mut layer.gates, &mut layer.gates_with_external_connections] {
            gates.retain(|gate| {
                let r = &gate.enforced_relation;
                let out = match r {
                    R::CopyInBaseField { output, .. }
                    | R::CopyInExtensionField { output, .. }
                    | R::InitialGrandProductFromCaches { output, .. }
                    | R::TrivialProduct { output, .. }
                    | R::MaskIntoIdentityProduct { output, .. }
                    | R::InitsOrTeardownsInitialPair { output, .. } => *output,
                    _ => return false,
                };
                if !live.contains(&out) {
                    return false;
                }
                assert!(remaining.remove(&out), "duplicate memory destination");
                assert_eq!(gate.output_layer, i + 1);
                assert!(matches!(out,GKRAddress::InnerLayer{layer,..} if layer==i+1));
                if let R::InitsOrTeardownsInitialPair {
                    timestamp_and_value,
                    setup: s,
                    set_idxes,
                    ..
                } = r
                {
                    assert_eq!((i, c.memory_layout.total_width), (0, 32));
                    assert_eq!(*s, setup());
                    let side = match timestamp_and_value {
                        Window::Init => 1,
                        Window::Teardown {
                            lhs_timestamp,
                            lhs_value,
                            rhs_timestamp,
                            rhs_value,
                        } => {
                            for (idx, ts, v) in [
                                (set_idxes[0], lhs_timestamp, lhs_value),
                                (set_idxes[1], rhs_timestamp, rhs_value),
                            ] {
                                assert!(idx < 8);
                                let k = 4 * idx;
                                assert_eq!((*ts, *v), ([k + 2, k + 3], [k, k + 1]));
                            }
                            0
                        }
                    };
                    for &set in set_idxes {
                        assert!(!std::mem::replace(&mut windows[side][set], true));
                    }
                }
                r.dump_inputs(&mut next);
                true
            });
        }
        assert!(remaining.is_empty(), "missing memory destination");
        layer.cached_relations.retain(|dst, rel| {
            if !next.remove(dst) {
                return false;
            }
            assert_eq!(i, 0);
            assert!(matches!(rel, GKRCacheRelation::MemoryTuple(_)));
            true
        });
        live = next;
    }
    if windows != [[false; 8]; 2] {
        assert_eq!(windows, [[true; 8]; 2]);
        assert_eq!(live, BTreeSet::from(setup()));
    } else {
        assert!(live
            .iter()
            .all(|a| matches!(a,GKRAddress::BaseLayerMemory(k) if *k<c.memory_layout.total_width)));
    }
    let memory = c.layers[0]
        .cached_relations
        .iter()
        .filter(|(_, r)| matches!(r, GKRCacheRelation::MemoryTuple(_)))
        .count();
    assert_eq!(layers[0].cached_relations.len(), memory);
    layers
}

// Exact source descriptors in emission order, including repeated operands.
// This check is independent of the set used for reachability.
fn ordered_subset(c: &GKRCircuitArtifact<F>, layers: &[GKRLayerDescription<F>]) -> bool {
    c.layers.len() == layers.len()
        && c.layers.iter().zip(layers).all(|(orig, selected)| {
            orig.layer == selected.layer
                && selected
                    .cached_relations
                    .iter()
                    .all(|(a, r)| orig.cached_relations.get(a) == Some(r))
                && [
                    (&orig.gates, &selected.gates),
                    (
                        &orig.gates_with_external_connections,
                        &selected.gates_with_external_connections,
                    ),
                ]
                .into_iter()
                .all(|(all, kept)| {
                    let mut rest = all.iter();
                    kept.iter().all(|g| rest.any(|candidate| g == candidate))
                })
        })
}

pub(super) fn replay(
    c: &GKRCircuitArtifact<F>,
    cols: &[Vec<Block<'_>>],
    tops: &[u32],
    e: &[E; 7],
    mut expected: [Vec<E>; 2],
    worker: &Worker,
) -> [Vec<E>; 2] {
    let layers = project(c);
    assert!(ordered_subset(c, &layers));
    let n = c.trace_len;
    let ch = GKRExternalChallenges::from_slice(e);
    assert_eq!(cols.len(), c.memory_layout.total_width);
    let mut trace = GKRFullWitnessTrace::new(n, 0, 0, 0, 0, 0, 0, Global, Global);
    for col in cols {
        assert_eq!(col.len() * CHUNK, n);
        let mut values = Vec::with_capacity(n);
        for b in col {
            match b {
                Block::Fill(x) => values.resize(values.len() + CHUNK, *x),
                Block::Words(w) => values.extend(w.iter().copied().map(raw)),
            }
        }
        assert_eq!(values.len(), n);
        trace.column_major_memory_trace.push(values);
    }
    let mut storage = GKRStorage::<F, E>::default();
    if !tops.is_empty() {
        assert_eq!((tops.len(), n), (8, 1 << 24));
        let (lo, hi) = materialize_virtual_inits_and_teardowns_base_address_setup_poly::<
            F,
            Global,
            2,
        >(n.trailing_zeros(), worker);
        for (r, (&a, &b)) in lo.iter().zip(hi.iter()).enumerate() {
            assert!(
                a == F::new(((4 * r) & 65535) as u32) && b == F::new((r >> 14) as u32),
                "virtual address mismatch at row {r}"
            );
        }
        println!("PASS both virtual columns over {n} rows");
        for (addr, poly) in setup().into_iter().zip([lo, hi]) {
            assert_eq!(poly.len(), n);
            storage.insert_base_field_at_layer(0, addr, BaseFieldPoly::new(poly));
        }
    }
    let pool = GenericAllocationPool::proxy();
    for (i, layer) in layers.iter().enumerate() {
        // No retained gate may consume lookup state. The projection
        // deliberately leaves all tables and witness scratch space empty.
        evaluate_layer(
            i,
            layer,
            &mut storage,
            c,
            &ch,
            &mut trace,
            tops,
            n,
            &[],
            E::ZERO,
            E::ZERO,
            E::ZERO,
            &pool,
            worker,
        );
    }
    let addresses = &c.global_output_map[&OutputType::PermutationProduct];
    assert_eq!(addresses.len(), 2);
    for (side, values) in expected.iter_mut().enumerate() {
        let actual = storage.get_ext_poly(addresses[side]);
        assert_eq!((actual.len(), values.len()), (n, n));
        for (r, (a, b)) in actual.iter().zip(values.iter()).enumerate() {
            assert!(a == b, "forward mismatch side {side} row {r}");
        }
        // Feed the physical column to the reducer, reusing the reference allocation.
        values.copy_from_slice(actual);
    }
    expected
}

#[test]
fn memory_slice() {
    let mut n = 0;
    for (i, (_, log, lanes)) in JOBS.into_iter().enumerate() {
        let circuit = load_circuit(i, 1 << log);
        let layers = project(&circuit);
        // A change to the projected operands must be visible even if it
        // preserves the set of dependencies and all product values.
        let mut swapped = layers.clone();
        let pair = swapped
            .iter_mut()
            .flat_map(|layer| {
                layer
                    .gates
                    .iter_mut()
                    .chain(&mut layer.gates_with_external_connections)
            })
            .find_map(|gate| match &mut gate.enforced_relation {
                R::TrivialProduct { input, .. }
                | R::InitialGrandProductFromCaches { input, .. }
                    if input[0] != input[1] =>
                {
                    Some(input)
                }
                _ => None,
            })
            .unwrap();
        pair.swap(0, 1);
        assert!(ordered_subset(&circuit, &layers));
        assert!(!ordered_subset(&circuit, &swapped));
        assert_eq!(layers[0].cached_relations.len(), 2 * lanes);
        assert_eq!(
            layers
                .iter()
                .map(|l| l.cached_relations.len())
                .sum::<usize>(),
            relations(&circuit, lanes).len()
        );
        n += layers.len();
    }
    assert_eq!(n, 51);
}

#[test]
#[should_panic(expected = "missing memory destination")]
fn missing_output() {
    let mut c = load_circuit(0, 1 << 24);
    c.layers
        .last_mut()
        .unwrap()
        .gates_with_external_connections
        .clear();
    project(&c);
}

#[test]
#[should_panic(expected = "duplicate memory destination")]
fn repeated_output() {
    let mut c = load_circuit(0, 1 << 24);
    let g = &mut c.layers.last_mut().unwrap().gates_with_external_connections;
    g.extend_from_within(..);
    project(&c);
}
