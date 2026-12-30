//! Full-size CPU memory commitment on public delegation traces. Run
//! separately with the delivery-test feature and enough host memory.
#![feature(allocator_api)]

use execution_prover_model::allocator::CpuTraceAllocator;
use field::baby_bear::base::BabyBearField;
use riscv_transpiler::ir::simple_instruction_set::{DelegationType, Instruction, InstructionName};
use riscv_transpiler::replayer::ReplayerVM;
use riscv_transpiler::vm::{
    DelegationsAndFamiliesCounters, FlatResponsesSource, RamWithRomRegion, SimpleTape, State,
};
use riscv_transpiler::witness::delegation::blake2_round_function::Blake2sRoundFunctionDelegationWitness;
use riscv_transpiler::witness::{
    DelegationWitness, MemoryOpcodeTracingDataWithTimestamp,
    NonMemoryOpcodeTracingDataWithTimestamp, WitnessTracer,
};

type Round = Blake2sRoundFunctionDelegationWitness;
struct Rounds(Vec<Round, CpuTraceAllocator>);

impl WitnessTracer for Rounds {
    fn needs_tracing_data_for_circuit_family<const FAMILY: u8>(&self) -> bool {
        false
    }
    fn needs_tracing_data_for_delegation_type<const D: u16>(&self) -> bool {
        D == DelegationType::Blake as u16
    }
    fn write_non_memory_family_data<const F: u8>(
        &mut self,
        _: NonMemoryOpcodeTracingDataWithTimestamp,
    ) {
        panic!("machine trace not requested");
    }
    fn write_memory_family_data<const F: u8>(&mut self, _: MemoryOpcodeTracingDataWithTimestamp) {
        panic!("machine trace not requested");
    }
    fn write_delegation<
        const D: u16,
        const R: usize,
        const I: usize,
        const W: usize,
        const O: usize,
    >(
        &mut self,
        x: DelegationWitness<R, I, W, O>,
    ) {
        assert_eq!(D, DelegationType::Blake as u16);
        let mut out = Round::empty();
        out.write_timestamp = x.write_timestamp;
        out.reg_accesses.copy_from_slice(&x.reg_accesses);
        out.indirect_reads.copy_from_slice(&x.indirect_reads);
        out.indirect_writes.copy_from_slice(&x.indirect_writes);
        out.variables_offsets.copy_from_slice(&x.variables_offsets);
        self.0.push(out);
    }
}

// Replay a full-round delegation on separate, aligned public state and
// message buffers. Every row consumed below is written by the RV32 replayer.
fn active_rows() -> (
    ChunkedTraceHolder<Round, CpuTraceAllocator>,
    State<DelegationsAndFamiliesCounters>,
) {
    use common_constants::blake2s_with_control::{BLAKE2S_MAX_ROUNDS, BLAKE2S_NUM_CONTROL_BITS};
    use common_constants::rom::{ROM_BYTE_SIZE, ROM_SECOND_WORD_BITS};
    let mut state = State::initial_with_counters(DelegationsAndFamiliesCounters::default());
    state.pc = 0;
    state.registers[10].value = ROM_BYTE_SIZE as u32;
    state.registers[11].value = ROM_BYTE_SIZE as u32 + 128;
    state.registers[12].value = 1 << (16 + BLAKE2S_NUM_CONTROL_BITS);
    let mut ram =
        RamWithRomRegion::<ROM_SECOND_WORD_BITS>::from_rom_content(&[], 2 * ROM_BYTE_SIZE);
    let op = Instruction::new(
        InstructionName::ZicsrDelegation,
        0,
        0,
        0,
        DelegationType::Blake as u32,
    );
    let tape = SimpleTape::new(&[op; BLAKE2S_MAX_ROUNDS]);
    let mut out = Rounds(Vec::with_capacity_in(
        BLAKE2S_MAX_ROUNDS,
        CpuTraceAllocator::new(1 << 16),
    ));
    let mut source = FlatResponsesSource::new_with_reads(Vec::new());
    ReplayerVM::replay_basic_unrolled::<_, _, BabyBearField>(
        &mut state,
        &mut ram,
        &tape,
        &mut source,
        BLAKE2S_MAX_ROUNDS,
        &mut out,
    );
    assert_eq!(out.0.len(), BLAKE2S_MAX_ROUNDS);
    assert_eq!(state.pc, 4 * BLAKE2S_MAX_ROUNDS as u32);
    assert!(out
        .0
        .windows(2)
        .all(|a| a[1].write_timestamp == a[0].write_timestamp + common_constants::TIMESTAMP_STEP));
    (
        ChunkedTraceHolder {
            chunks: vec![Arc::new(out.0)],
        },
        state,
    )
}

use cpu_execution_prover::{CpuBackend, CpuBackendConfiguration};
use execution_prover::backend::ExecutionBackend;
use execution_prover::config::{BackendConfiguration, SoundnessMode};
use execution_prover::delivery::test_submission;
use execution_prover::messages::{MemoryCommitmentRequest, WorkRequest};
use execution_prover::setup::build_delegation_setup_with_cache_mode;
use execution_prover::ProofProfile;
use execution_prover_model::circuit_type::{CircuitType, DelegationCircuitType};
use execution_prover_model::trace::{
    ChunkedTraceHolder, DelegationTracingDataHost, TracingDataHost,
};
use std::fs::File;
use std::io::{BufWriter, Write};
use std::sync::{Arc, Mutex};
use worker::Worker;

#[test]
#[ignore = "materializes the 2^20-row delegation circuit and commits all 225 memory columns"]
fn full_delegation_delivery() {
    let mut initial = State::initial_with_counters(DelegationsAndFamiliesCounters::default());
    initial.pc = 0;
    run(ChunkedTraceHolder { chunks: Vec::new() }, 0, &initial);
}

#[test]
#[ignore = "commits a full delegation domain with ten active rounds"]
fn replayed_delegation_delivery() {
    let (rows, state) = active_rows();
    run(rows, 10, &state);
}

fn run(
    trace: ChunkedTraceHolder<Round, CpuTraceAllocator>,
    active: u32,
    state: &State<DelegationsAndFamiliesCounters>,
) {
    let mode = SoundnessMode::EthproofsSoundnessCalc;
    let worker = Arc::new(Worker::new_with_num_threads(2));
    let configuration = CpuBackendConfiguration::execution_defaults(mode);
    let backend = CpuBackend::initialize(&configuration, worker.clone());
    let kind = DelegationCircuitType::Blake2WithCompression;
    let circuit_type = CircuitType::Delegation(kind);
    let profile = ProofProfile::Standard;
    let precomputations = backend.prepare(
        circuit_type,
        build_delegation_setup_with_cache_mode(kind, false, &worker),
        mode,
        &[profile],
    );
    let dir = std::env::var_os("FF09_TEST_DELIVERY_DIR").map(std::path::PathBuf::from);
    let dir = dir.map(|d| {
        let path = d.join(if active == 0 { "empty" } else { "active" });
        std::fs::create_dir(&path).unwrap();
        path
    });
    let file =
        Arc::new(Mutex::new(dir.as_ref().map(|d| {
            BufWriter::new(File::create_new(d.join("packets.le32")).unwrap())
        })));
    let sink = file.clone();
    let (row, snapshot) = test_submission(
        configuration,
        backend,
        worker,
        state,
        WorkRequest::MemoryCommitment(MemoryCommitmentRequest {
            batch_id: 0x1122334455667788,
            circuit_type,
            sequence_id: 0,
            precomputations,
            inits_and_teardowns: None,
            tracing_data: Some(TracingDataHost::Delegation(
                DelegationTracingDataHost::Blake2WithCompression(trace),
            )),
            profile,
            partial_tree_allocator: None,
        }),
        move |layout, part| {
            let mut state = sink.lock().unwrap();
            if let Some(out) = state.as_mut() {
                layout.write_record(&part, out).unwrap();
            } else {
                layout.write_record(&part, &mut std::io::sink()).unwrap();
            }
            true
        },
    );
    assert_eq!(
        row[..16],
        [
            u32::from_le_bytes(*b"F09D"),
            0,
            0,
            0,
            0,
            0x55667788,
            0x11223344,
            0,
            1991,
            active,
            1 << 20,
            225,
            43,
            0,
            8,
            16
        ]
    );
    if let Some(d) = dir {
        file.lock().unwrap().as_mut().unwrap().flush().unwrap();
        let mut owner = File::create_new(d.join("owner.le32")).unwrap();
        for w in snapshot {
            owner.write_all(&w.to_le_bytes()).unwrap();
        }
        let mut out = File::create_new(d.join("delivery.le32")).unwrap();
        for w in row {
            out.write_all(&w.to_le_bytes()).unwrap();
        }
    }
}
