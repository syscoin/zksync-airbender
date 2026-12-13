use execution_prover_model::allocator::HostTraceAllocator;
use riscv_transpiler::witness::delegation::bigint::BigintDelegationWitness;
use riscv_transpiler::witness::delegation::blake2_g_function::Blake2sGFunctionDelegationWitness;
use riscv_transpiler::witness::delegation::blake2_round_function::Blake2sRoundFunctionDelegationWitness;
use riscv_transpiler::witness::delegation::keccak_f1600::{
    KeccakChi5DelegationWitness, KeccakColumnParityDelegationWitness,
    KeccakThetaRhoDelegationWitness,
};
use riscv_transpiler::witness::delegation::keccak_special5::KeccakSpecial5DelegationWitness;
#[cfg(feature = "sha256-group4")]
use riscv_transpiler::witness::delegation::sha256_group4::Sha256Group4DelegationWitness;
use riscv_transpiler::witness::{
    MemoryOpcodeTracingDataWithTimestamp, NonMemoryOpcodeTracingDataWithTimestamp,
    UnifiedOpcodeTracingDataWithTimestamp,
};
use std::collections::VecDeque;
use std::sync::Arc;

struct TraceStorage<T, A: HostTraceAllocator> {
    rows: Vec<T, A>,
    completed: std::sync::atomic::AtomicUsize,
}

pub(crate) struct PendingChunk<T, A: HostTraceAllocator> {
    storage: Arc<TraceStorage<T, A>>,
    base: *mut T,
    reserved: usize,
}

// SAFETY: the vector never reallocates and each reservation has exactly one writer.
unsafe impl<T: Send + Sync, A: HostTraceAllocator> Send for PendingChunk<T, A> {}

impl<T: Copy, A: HostTraceAllocator> PendingChunk<T, A> {
    pub fn new(capacity: usize, allocator: A) -> Self {
        let mut rows = Vec::with_capacity_in(capacity, allocator);
        let base = rows.as_mut_ptr();
        Self {
            storage: Arc::new(TraceStorage {
                rows,
                completed: 0.into(),
            }),
            base,
            reserved: 0,
        }
    }

    pub fn remaining(&self) -> usize {
        self.storage.rows.capacity() - self.reserved
    }

    pub fn reserve(&mut self, count: usize) -> PtrRange<T, A> {
        assert!(count > 0 && count <= self.remaining());
        // SAFETY: this checked range is inside the allocation and disjoint from prior reservations.
        let start = unsafe { self.base.add(self.reserved) };
        self.reserved += count;
        // SAFETY: the exclusive end is at most one past the allocation.
        let end = unsafe { self.base.add(self.reserved) };
        PtrRange {
            start,
            end,
            storage: Some(Arc::clone(&self.storage)),
            count,
        }
    }

    pub fn into_rows(self, disposition: crate::messages::TraceDisposition) -> Arc<Vec<T, A>> {
        let TraceStorage {
            mut rows,
            completed,
        } = Arc::try_unwrap(self.storage)
            .unwrap_or_else(|_| panic!("replay still owns trace storage"));
        if let crate::messages::TraceDisposition::Publish = disposition {
            assert_eq!(
                completed.into_inner(),
                self.reserved,
                "incomplete trace replay"
            );
            // SAFETY: every exclusive range was consumed, each row was written, and no writer remains.
            unsafe {
                rows.set_len(self.reserved);
            }
        }
        Arc::new(rows)
    }
}

pub(crate) struct PtrRange<T, A: HostTraceAllocator> {
    pub(super) start: *mut T,
    pub(super) end: *mut T,
    storage: Option<Arc<TraceStorage<T, A>>>,
    count: usize,
}

impl<T, A: HostTraceAllocator> Default for PtrRange<T, A> {
    fn default() -> Self {
        Self {
            start: std::ptr::null_mut(),
            end: std::ptr::null_mut(),
            storage: None,
            count: 0,
        }
    }
}

impl<T, A: HostTraceAllocator> Drop for PtrRange<T, A> {
    fn drop(&mut self) {
        if self.start == self.end {
            if let Some(storage) = &self.storage {
                // Arc release/acquire orders the writes before publication. The shared count
                // is updated once per completed range, outside the per-row hot path.
                storage
                    .completed
                    .fetch_add(self.count, std::sync::atomic::Ordering::Relaxed);
            }
        }
    }
}

// SAFETY: this handle owns its exclusive range and the Arc keeps the allocation alive.
unsafe impl<T: Send + Sync, A: HostTraceAllocator> Send for PtrRange<T, A> {}

pub(crate) trait DataTraceRanges {}

#[derive(Default)]
pub(crate) struct SplitDataTraceRanges<A: HostTraceAllocator> {
    pub blake_calls: VecDeque<PtrRange<Blake2sRoundFunctionDelegationWitness, A>>,
    pub bigint_calls: VecDeque<PtrRange<BigintDelegationWitness, A>>,
    pub keccak_calls: VecDeque<PtrRange<KeccakSpecial5DelegationWitness, A>>,
    pub keccak_column_parity_calls: VecDeque<PtrRange<KeccakColumnParityDelegationWitness, A>>,
    pub keccak_theta_rho_calls: VecDeque<PtrRange<KeccakThetaRhoDelegationWitness, A>>,
    pub keccak_chi5_calls: VecDeque<PtrRange<KeccakChi5DelegationWitness, A>>,
    #[cfg(feature = "sha256-group4")]
    pub sha256_group4_calls: VecDeque<PtrRange<Sha256Group4DelegationWitness, A>>,
    pub blake_g_function_calls: VecDeque<PtrRange<Blake2sGFunctionDelegationWitness, A>>,
    pub add_sub_family: VecDeque<PtrRange<NonMemoryOpcodeTracingDataWithTimestamp, A>>,
    pub binary_shift_csr_family: VecDeque<PtrRange<NonMemoryOpcodeTracingDataWithTimestamp, A>>,
    pub slt_branch_family: VecDeque<PtrRange<NonMemoryOpcodeTracingDataWithTimestamp, A>>,
    pub mul_div_family: VecDeque<PtrRange<NonMemoryOpcodeTracingDataWithTimestamp, A>>,
    pub word_size_mem_family: VecDeque<PtrRange<MemoryOpcodeTracingDataWithTimestamp, A>>,
    pub subword_size_mem_family: VecDeque<PtrRange<MemoryOpcodeTracingDataWithTimestamp, A>>,
}

impl<A: HostTraceAllocator> DataTraceRanges for SplitDataTraceRanges<A> {}

#[derive(Default)]
pub(crate) struct UnifiedDataTraceRanges<A: HostTraceAllocator> {
    pub blake_calls: VecDeque<PtrRange<Blake2sRoundFunctionDelegationWitness, A>>,
    pub bigint_calls: VecDeque<PtrRange<BigintDelegationWitness, A>>,
    pub keccak_calls: VecDeque<PtrRange<KeccakSpecial5DelegationWitness, A>>,
    pub keccak_column_parity_calls: VecDeque<PtrRange<KeccakColumnParityDelegationWitness, A>>,
    pub keccak_theta_rho_calls: VecDeque<PtrRange<KeccakThetaRhoDelegationWitness, A>>,
    pub keccak_chi5_calls: VecDeque<PtrRange<KeccakChi5DelegationWitness, A>>,
    #[cfg(feature = "sha256-group4")]
    pub sha256_group4_calls: VecDeque<PtrRange<Sha256Group4DelegationWitness, A>>,
    pub blake_g_function_calls: VecDeque<PtrRange<Blake2sGFunctionDelegationWitness, A>>,
    pub cycles: VecDeque<PtrRange<UnifiedOpcodeTracingDataWithTimestamp, A>>,
}

impl<A: HostTraceAllocator> DataTraceRanges for UnifiedDataTraceRanges<A> {}
