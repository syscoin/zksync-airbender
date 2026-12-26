#![feature(allocator_api)]

use circuit_common::DelegationCircuit;
use common_constants::{TimestampData, ROM_BYTE_SIZE};
mod check;
use cs::oracle::{Oracle, Placeholder};
use prover::field::baby_bear::base::BabyBearField as F;
use prover::gkr::prover::setup::GKRSetup;
use prover::gkr::prover_config::{native140, BasePacking};
use prover::gkr::witness_gen::delegation_circuits::evaluate_gkr_witness_for_delegation_circuit;
use prover::worker::Worker;
use riscv_transpiler::witness::delegation::sha256_group4::Sha256Group4DelegationWitness;
use sha256_group4::{
    witness_eval_fn, Sha256Group4DelegationCircuit as G4, Sha256Group4DelegationOracle as OracleG4,
};
use std::alloc::Global;

fn abc() -> Sha256Group4DelegationWitness {
    // First four rounds of SHA-256("abc"), before feed-forward.
    let mut row = Sha256Group4DelegationWitness::empty();
    row.write_timestamp = 257;
    row.reg_accesses[0].read_value = ROM_BYTE_SIZE as u32;
    row.reg_accesses[1].read_value = ROM_BYTE_SIZE as u32 + 64;
    for (slot, value) in row.indirect_writes.iter_mut().zip([
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19, 0x61626380,
    ]) {
        slot.read_value = value;
    }
    row.indirect_writes[23].read_value = 24;
    for (i, slot) in row.indirect_writes.iter_mut().enumerate() {
        slot.timestamp = TimestampData::from_scalar(4 * (1 + i as u64));
        slot.write_value = match i {
            0..8 => [
                0xd550f666, 0xc8c347a7, 0x5a6ad9ad, 0x5d6aebcd, 0x24e00850, 0xf92939eb, 0x78ce7989,
                0xfa2a4622,
            ][i],
            19..24 => [24, 0x61626380, 0xf0000, 0x7da86405, 0x600003c6][i - 19],
            _ => 0,
        };
    }
    row
}

#[test]
fn state_and_schedule_have_distinct_oracle_ranges() {
    let rows = [abc()];
    let oracle = OracleG4 {
        cycle_data: &rows,
        marker: Default::default(),
    };
    let read = |p| Oracle::<F>::get_u32_witness_from_placeholder(&oracle, p, 0);
    let time = |p| Oracle::<F>::get_timestamp_witness_from_placeholder(&oracle, p, 0);
    for (register_index, range) in [(10, 0..8), (11, 8..24)] {
        for (word_index, i) in range.enumerate() {
            let slot = rows[0].indirect_writes[i];
            let old = Placeholder::DelegationIndirectReadValue {
                register_index,
                word_index,
            };
            let new = Placeholder::DelegationIndirectWriteValue {
                register_index,
                word_index,
            };
            let ts = Placeholder::DelegationIndirectReadTimestamp {
                register_index,
                word_index,
            };
            assert_eq!(
                (read(old), read(new), time(ts)),
                (
                    slot.read_value,
                    slot.write_value,
                    slot.timestamp.as_scalar()
                )
            );
        }
    }
}

#[test]
#[ignore = "full 2^20-row witness requires about 5 GiB, run in release mode"]
fn generated_witness_matches_cached_layout_and_tables() {
    let circuit = <G4 as DelegationCircuit<F>>::get_circuit(true);
    let config = native140::config_for(&circuit, BasePacking::NONE, false);
    assert_eq!(config.trace_len_log2, 20);
    let tables = <G4 as DelegationCircuit<F>>::get_table_driver();
    let worker = Worker::new_with_num_threads(4);
    let setup = GKRSetup::construct(&tables, &[], circuit.trace_len, &circuit, &worker);
    let mut rows = [abc(); 4];
    for (i, row) in rows.iter_mut().enumerate() {
        row.write_timestamp += 16 * i as u64;
        for reg in &mut row.reg_accesses[..2] {
            reg.read_value += 128 * i as u32;
            reg.write_value = reg.read_value;
        }
    }
    let oracle = OracleG4 {
        cycle_data: &rows,
        marker: Default::default(),
    };
    let trace = evaluate_gkr_witness_for_delegation_circuit(
        &circuit,
        witness_eval_fn,
        rows.len(),
        &oracle,
        &tables,
        &worker,
        Global,
        Global,
    );
    check::rows(&circuit, &trace, &setup, rows.len());
}
