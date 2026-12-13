use cs::definitions::GKRAddress;
use cs::gkr_compiler::GKRCircuitArtifact;
use prover::field::{baby_bear::base::BabyBearField as F, Field};
use prover::gkr::prover::setup::GKRSetup;
use prover::gkr::witness_gen::family_circuits::GKRFullWitnessTrace;
use std::alloc::Global;

pub fn rows(
    circuit: &GKRCircuitArtifact<F>,
    trace: &GKRFullWitnessTrace<F, Global, Global>,
    setup: &GKRSetup<F>,
    last: usize,
) {
    // Exercise an active row, the transition into padding and the last row.
    for row in (0..=last).chain([circuit.trace_len - 1]) {
        assert!(prover::tests::gkr::check_satisfied_row(circuit, trace, row));
        for lookup in &circuit.generic_lookups {
            let idx = trace.generic_lookup_mapping[lookup.lookup_set_index][row] as usize;
            assert!(idx < circuit.total_tables_size);
            for (column, relation) in lookup.columns.iter().enumerate() {
                let mut value = relation.constant;
                for &(mut coeff, addr) in &relation.linear_terms {
                    let input = match addr {
                        GKRAddress::BaseLayerMemory(i) => trace.column_major_memory_trace[i][row],
                        GKRAddress::BaseLayerWitness(i) => trace.column_major_witness_trace[i][row],
                        _ => panic!("unexpected lookup source {addr:?}"),
                    };
                    coeff.mul_assign(&input);
                    value.add_assign(&coeff);
                }
                assert_eq!(value, setup.hypercube_evals[column][idx]);
            }
        }
    }
}
