use super::{PendingChunk, PtrRange};
use crate::messages::{PendingTracingData, TracingData, WorkerResult};
use crossbeam_channel::{Receiver, Sender};
use execution_prover_model::allocator::HostTraceAllocator;
use execution_prover_model::circuit_type::CircuitType;
use execution_prover_model::trace::ChunkedTraceHolder;
use execution_prover_model::trace::{
    DelegationTracingDataHostSource, TracingDataHost, UnrolledTracingDataHost,
};
use itertools::Itertools;
use riscv_transpiler::witness::delegation::bigint::BigintDelegationWitness;
use riscv_transpiler::witness::delegation::blake2_g_function::Blake2sGFunctionDelegationWitness;
use riscv_transpiler::witness::delegation::blake2_round_function::Blake2sRoundFunctionDelegationWitness;
use riscv_transpiler::witness::delegation::keccak_f1600::{
    KeccakChi5DelegationWitness, KeccakColumnParityDelegationWitness,
    KeccakThetaRhoDelegationWitness,
};
#[cfg(feature = "sha256-group4")]
use riscv_transpiler::witness::delegation::sha256_group4::Sha256Group4DelegationWitness;
use riscv_transpiler::witness::{
    MemoryOpcodeTracingDataWithTimestamp, NonMemoryOpcodeTracingDataWithTimestamp,
    UnifiedOpcodeTracingDataWithTimestamp,
};
use std::cmp::min;
use std::collections::{BTreeSet, VecDeque};
use std::mem::take;

pub(crate) trait TracingDataProducerType: Copy + Send + Sync + 'static {
    fn produce_tracing_data<A: HostTraceAllocator>(
        circuit_type: CircuitType,
        holder: ChunkedTraceHolder<Self, A>,
    ) -> TracingDataHost<A>;
}

// `DelegationTracingDataHostSource` is foreign (defined in `execution_prover_model`),
// so a blanket `impl<T: DelegationTracingDataHostSource>` is not coherent here —
// the compiler cannot prove the unrolled types below don't also implement it.
// Enumerate delegation witness shapes; column parity shares its shape with legacy special5.
macro_rules! impl_delegation_tracing_data_producer {
    ($($ty:ty),+ $(,)?) => {$(
        impl TracingDataProducerType for $ty {
            fn produce_tracing_data<A: HostTraceAllocator>(
                circuit_type: CircuitType,
                holder: ChunkedTraceHolder<Self, A>,
            ) -> TracingDataHost<A> {
                let CircuitType::Delegation(circuit_type) = circuit_type else {
                    panic!("expected delegation circuit, got {circuit_type:?}");
                };
                TracingDataHost::Delegation(<Self as DelegationTracingDataHostSource>::get(
                    circuit_type,
                    holder,
                ))
            }
        }
    )+};
}
#[cfg(feature = "sha256-group4")]
impl_delegation_tracing_data_producer!(Sha256Group4DelegationWitness);
impl_delegation_tracing_data_producer!(
    BigintDelegationWitness,
    Blake2sGFunctionDelegationWitness,
    Blake2sRoundFunctionDelegationWitness,
    KeccakChi5DelegationWitness,
    KeccakColumnParityDelegationWitness,
    KeccakThetaRhoDelegationWitness,
);

impl TracingDataProducerType for MemoryOpcodeTracingDataWithTimestamp {
    fn produce_tracing_data<A: HostTraceAllocator>(
        _circuit_type: CircuitType,
        holder: ChunkedTraceHolder<Self, A>,
    ) -> TracingDataHost<A> {
        TracingDataHost::Unrolled(UnrolledTracingDataHost::Memory(holder))
    }
}

impl TracingDataProducerType for NonMemoryOpcodeTracingDataWithTimestamp {
    fn produce_tracing_data<A: HostTraceAllocator>(
        _circuit_type: CircuitType,
        holder: ChunkedTraceHolder<Self, A>,
    ) -> TracingDataHost<A> {
        TracingDataHost::Unrolled(UnrolledTracingDataHost::NonMemory(holder))
    }
}

impl TracingDataProducerType for UnifiedOpcodeTracingDataWithTimestamp {
    fn produce_tracing_data<A: HostTraceAllocator>(
        _circuit_type: CircuitType,
        holder: ChunkedTraceHolder<Self, A>,
    ) -> TracingDataHost<A> {
        TracingDataHost::Unrolled(UnrolledTracingDataHost::Unified(holder))
    }
}

/// Per-circuit trace-row count used to slice cycle counters into circuit-sized
/// partitions. The full `2^N` rows are usable (no reserved padding row).
fn cycles_per_circuit_for(circuit_type: CircuitType) -> usize {
    circuit_type.get_domain_size()
}

pub(crate) struct TracingDataProducer<T: TracingDataProducerType, A: HostTraceAllocator> {
    circuit_type: CircuitType,
    cycles_per_circuit: usize,
    free_allocators: Receiver<A>,
    results: Sender<WorkerResult<A>>,
    current_circuit_index: usize,
    chunks: VecDeque<PendingChunk<T, A>>,
    participating_snapshot_indexes: BTreeSet<usize>,
}

impl<T: TracingDataProducerType, A: HostTraceAllocator> TracingDataProducer<T, A> {
    pub fn new(
        circuit_type: CircuitType,
        free_allocators: Receiver<A>,
        results: Sender<WorkerResult<A>>,
    ) -> Self {
        Self {
            circuit_type,
            cycles_per_circuit: cycles_per_circuit_for(circuit_type),
            free_allocators,
            results,
            current_circuit_index: 0,
            chunks: VecDeque::new(),
            participating_snapshot_indexes: BTreeSet::new(),
        }
    }

    pub fn process_snapshot(
        &mut self,
        snapshot_index: usize,
        mut start: usize,
        end: usize,
        trace_ranges: &mut VecDeque<PtrRange<T, A>>,
    ) {
        while start != end {
            let cycles_per_circuit = self.cycles_per_circuit;
            let next_circuit_boundary = (start + 1).next_multiple_of(cycles_per_circuit);
            let next_circuit_index = next_circuit_boundary / cycles_per_circuit;
            assert_eq!(next_circuit_index, self.current_circuit_index + 1);
            if self
                .chunks
                .back()
                .is_none_or(|chunk| chunk.remaining() == 0)
            {
                let allocator = self
                    .free_allocators
                    .recv()
                    .expect("tracing allocator channel closed while growing a trace chunk");
                let capacity = allocator.capacity() / size_of::<T>();
                let chunk = PendingChunk::new(capacity, allocator);
                self.chunks.push_back(chunk)
            };
            let chunk = self.chunks.back_mut().unwrap();
            let end = min(end, next_circuit_boundary);
            let diff = min(chunk.remaining(), end - start);
            trace_ranges.push_back(chunk.reserve(diff));
            self.participating_snapshot_indexes.insert(snapshot_index);
            start += diff;
            if start.is_multiple_of(cycles_per_circuit) {
                assert_eq!(start / cycles_per_circuit, next_circuit_index);
                self.produce_and_send_result();
                self.current_circuit_index = next_circuit_index;
            }
        }
    }

    fn produce_and_send_result(&mut self) {
        let chunks = self.chunks.drain(..).collect_vec();
        let circuit_type = self.circuit_type;
        let tracing_data = PendingTracingData::new(move |disposition| {
            let chunks = chunks
                .into_iter()
                .map(|chunk| chunk.into_rows(disposition))
                .collect();
            T::produce_tracing_data(circuit_type, ChunkedTraceHolder { chunks })
        });
        let participating_snapshot_indexes = take(&mut self.participating_snapshot_indexes);
        let data = TracingData {
            circuit_type: self.circuit_type,
            sequence_id: self.current_circuit_index,
            tracing_data,
            participating_snapshot_indexes,
        };
        let result = WorkerResult::TracingData(data);
        self.results
            .send(result)
            .expect("tracing results channel closed while sending tracing data");
    }

    pub fn finalize(mut self) {
        if !self.chunks.is_empty() {
            self.produce_and_send_result()
        }
    }
}
