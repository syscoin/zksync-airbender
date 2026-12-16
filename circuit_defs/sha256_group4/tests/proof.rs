//! Component proof only. The permutation accumulators are outputs of this verifier.
//! Balancing them against CPU and RAM requires the full machine proof.
#![feature(allocator_api)]
mod check;
#[path = "../../../riscv_transpiler/examples/sha256_group4_rows/encode.rs"]
mod encode;
#[allow(unexpected_cfgs)]
#[path = "../../../verifier/src/generated/sha256_group4/native140/mod.rs"]
mod verifier;

use circuit_common::DelegationCircuit;
use common_constants::{TimestampData, DELEGATION_INVOCATION_OFFSET, ROM_BYTE_SIZE};
use cs::gkr_compiler::GKRCircuitArtifact;
use prover::definitions::{FinalRegisterValue, GKRExternalChallenges, USE_REDUCED_BLAKE2_ROUNDS};
use prover::fft::Twiddles;
use prover::field::baby_bear::{base::BabyBearField as F, ext6::BabyBearExt6 as E};
use prover::gkr::prover::{
    prove_configured_with_gkr_with_storage, setup::GKRSetup, OperationMode, WhirOracleStorage,
    WorkStealingBackend,
};
use prover::gkr::prover_config::{native140, BasePacking, ProverConfig};
use prover::gkr::whir::coset_commit::CosetByCosetBaseCommitment;
use prover::gkr::witness_gen::delegation_circuits::evaluate_gkr_witness_for_delegation_circuit;
use prover::gkr::witness_gen::family_circuits::GKRFullWitnessTrace;
use prover::merkle_trees::{DefaultTreeConstructor as Tree, MerkleTreeCapVarLength};
use prover::transcript::Blake2sTranscript;
use prover::worker::Worker;
use riscv_transpiler::vm::delegations::sha256_group4::apply;
use riscv_transpiler::witness::delegation::sha256_group4::{
    Sha256Group4AbiDescription as Abi, Sha256Group4DelegationWitness as Row,
};
use sha256_group4::{
    witness_eval_fn, Sha256Group4DelegationCircuit as G4, Sha256Group4DelegationOracle,
};
use std::{alloc::Global, time::Instant};
use verifier_common::{
    errors::DebugErrorCreator, gkr::flatten::flatten_gkr_proof_for_nds, MEMORY_DELEGATION_POW_BITS,
};

type Transcript = Blake2sTranscript<USE_REDUCED_BLAKE2_ROUNDS, E>;

fn abc_trace() -> [Row; 16] {
    const IV: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    let mut words = [0; 24];
    words[..8].copy_from_slice(&IV);
    words[8] = 0x61626380;
    words[23] = 24;
    let rows = std::array::from_fn(|group| {
        let mut row = Row::empty();
        let ts = 256 + 16 * group as u64;
        row.write_timestamp = ts + DELEGATION_INVOCATION_OFFSET;
        let ptr = ROM_BYTE_SIZE as u32;
        for (reg, value) in row
            .reg_accesses
            .iter_mut()
            .zip([ptr, ptr + 64, group as u32])
        {
            reg.read_value = value;
            reg.write_value = value;
            reg.timestamp = TimestampData::from_scalar(ts - 1);
        }
        let old = words;
        apply(&mut words, group as u32);
        for (i, slot) in row.indirect_writes.iter_mut().enumerate() {
            slot.read_value = old[i];
            slot.write_value = words[i];
            slot.timestamp = TimestampData::from_scalar(if group == 0 { 0 } else { ts - 16 + 3 });
        }
        row
    });
    assert_eq!(
        std::array::from_fn(|i| IV[i].wrapping_add(words[i])),
        [
            0xba7816bf, 0x8f01cfea, 0x414140de, 0x5dae2223, 0xb00361a3, 0x96177a9c, 0xb410ff61,
            0xf20015ad,
        ]
    );
    rows
}

fn rows() -> Vec<Row> {
    let Some(path) = std::env::var_os("SHA256_GROUP4_ROWS") else {
        return abc_trace().to_vec();
    };
    let bytes = std::fs::read(path).unwrap();
    let rows = decode_rows(&bytes).expect("expected complete rows for one nonempty SHA component");
    println!("Guest G4 calls: {}", rows.len());
    rows
}

// Guest replay format: little-endian invocation time followed by 3 register
// and 24 RAM records, each (read: u32, write: u32, previous timestamp: u64).
fn decode_rows(bytes: &[u8]) -> Option<Vec<Row>> {
    const WIDTH: usize = 8 + (3 + 24) * 16;
    let (records, tail) = bytes.as_chunks::<WIDTH>();
    if !tail.is_empty() || records.is_empty() || records.len() >= (1 << 20) {
        return None;
    }
    let rows = records
        .iter()
        .map(|record| {
            let mut row = Row::empty();
            row.write_timestamp = u64::from_le_bytes(record[..8].try_into().unwrap());
            for (v, raw) in row
                .reg_accesses
                .iter_mut()
                .chain(&mut row.indirect_writes)
                .zip(record[8..].as_chunks::<16>().0)
            {
                v.read_value = u32::from_le_bytes(raw[..4].try_into().unwrap());
                v.write_value = u32::from_le_bytes(raw[4..8].try_into().unwrap());
                v.timestamp =
                    TimestampData::from_scalar(u64::from_le_bytes(raw[8..].try_into().unwrap()));
            }
            row
        })
        .collect();
    Some(rows)
}

#[test]
fn guest_rows_round_trip_and_reject_incomplete_records() {
    let rows = abc_trace();
    let mut bytes = Vec::new();
    encode::write_rows(&mut bytes, &rows).unwrap();
    // SYSCOIN: Lean reads the same regression vector as the component prover.
    assert_eq!(bytes.as_slice(), include_bytes!("abc.rows"));
    assert_eq!(decode_rows(&bytes).unwrap(), rows);
    assert!(decode_rows(&[]).is_none());
    assert!(decode_rows(&bytes[..bytes.len() - 1]).is_none());
}

#[test]
fn full_compression_matches_digest() {
    abc_trace();
    assert_eq!(verifier::constants::TRACE_LEN_LOG2, 20);
    assert_eq!(verifier::common::EXT_DEGREE, 6);
}

struct Input {
    circuit: GKRCircuitArtifact<F>,
    config: ProverConfig,
    twiddles: Twiddles<F, Global>,
    setup: GKRSetup<F>,
    memory: MerkleTreeCapVarLength,
    challenges: GKRExternalChallenges<F, E>,
    witness: GKRFullWitnessTrace<F, Global, Global>,
}

fn input(rows: &[Row], worker: &Worker) -> Input {
    let circuit = <G4 as DelegationCircuit<F>>::get_circuit(true);
    let config = native140::config_for(&circuit, BasePacking::NONE, false);
    let twiddles = Twiddles::new(circuit.trace_len, worker);
    let tables = <G4 as DelegationCircuit<F>>::get_table_driver();
    let setup = GKRSetup::construct(&tables, &[], circuit.trace_len, &circuit, worker);
    let memory = trace_and_split::commit_memory_tree_for_delegation_circuit::<
        F,
        E,
        Tree,
        Global,
        Global,
        Abi,
        3,
        0,
        24,
        0,
        _,
    >(
        &WorkStealingBackend,
        &circuit,
        rows,
        &twiddles,
        &config,
        worker,
    );
    // Keep the host's permutation transcript and work target, with only this
    // delegation cap populated. There is no RISC-V statement in this test.
    let seed = trace_and_split::fs_transform_unrolled_for_permutation_argument::<
        USE_REDUCED_BLAKE2_ROUNDS,
    >(
        &[FinalRegisterValue {
            value: 0,
            last_access_timestamp: 0,
        }; 32],
        0,
        0,
        &[],
        &[],
        &[(
            <G4 as DelegationCircuit<F>>::DELEGATION_TYPE_ID as u32,
            vec![memory.clone()],
        )],
    );
    let nonce = Transcript::search_pow(&seed, MEMORY_DELEGATION_POW_BITS as u32, worker).1;
    let challenges = GKRExternalChallenges::<F, E>::draw_from_blake_transcript_seed(
        seed,
        MEMORY_DELEGATION_POW_BITS,
        nonce,
    );
    let oracle = Sha256Group4DelegationOracle {
        cycle_data: rows,
        marker: Default::default(),
    };
    let witness = evaluate_gkr_witness_for_delegation_circuit(
        &circuit,
        witness_eval_fn,
        rows.len(),
        &oracle,
        &tables,
        worker,
        Global,
        Global,
    );
    Input {
        circuit,
        config,
        twiddles,
        setup,
        memory,
        challenges,
        witness,
    }
}

#[test]
#[ignore = "full witness and memory re-commitment require several GiB"]
fn component_precommit() {
    let worker = Worker::new_with_num_threads(4);
    let rows = rows();
    let Input {
        circuit,
        config,
        twiddles,
        setup,
        memory,
        witness,
        ..
    } = input(&rows, &worker);
    check::rows(&circuit, &witness, &setup, rows.len());
    let columns = witness
        .column_major_memory_trace
        .iter()
        .map(Vec::as_slice)
        .collect::<Vec<_>>();
    let cap = CosetByCosetBaseCommitment::<F, Tree>::commit(
        &columns,
        &twiddles,
        config.lde_factor(),
        config.base_oracles_values_per_leaf().ilog2() as usize,
        config.cap_size,
        config.trace_len_log2,
        &worker,
    )
    .get_cap();
    assert_eq!(cap.cap, memory.cap);
}

#[test]
#[ignore = "requires a large-memory CPU host in release mode"]
fn component_proof() {
    let worker = Worker::new();
    let Input {
        circuit,
        config,
        twiddles,
        setup,
        memory,
        challenges,
        witness,
    } = input(&rows(), &worker);
    let setup_commitment = setup.commit_for_config::<Tree>(&twiddles, &config, &worker);
    let start = Instant::now();
    let proof = prove_configured_with_gkr_with_storage::<F, E, Tree, Transcript>(
        &circuit,
        &challenges,
        witness,
        &setup,
        &setup_commitment,
        &twiddles,
        &config,
        OperationMode::MultipleChunks,
        WhirOracleStorage::fully_recompute(),
        vec![],
        circuit.trace_len,
        &worker,
    );
    let elapsed = start.elapsed();
    let stream = flatten_gkr_proof_for_nds(&proof, &circuit, verifier_common::BLAKE_MODE);
    println!("G4 proof {:?}, {} bytes", elapsed, stream.len() * 4);
    let mut source = stream.into_iter();
    let start = Instant::now();
    let output = verifier::verify::<_, DebugErrorCreator>(&challenges, &mut source).unwrap();
    assert!(source.next().is_none());
    assert_eq!(
        output.setup_caps.as_flattened(),
        setup_commitment.get_cap().cap
    );
    assert_eq!(output.memory_caps.as_flattened(), memory.cap);
    println!("G4 verification {:?}", start.elapsed());
}
