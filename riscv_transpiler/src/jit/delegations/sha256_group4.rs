use super::*;
use crate::vm::delegations::sha256_group4::{addresses, apply};

pub(crate) fn sha256_group4_implementation(
    trace: &mut TraceChunk,
    memory: &mut MemoryHolder,
    machine: &mut MachineState,
) -> u64 {
    assert!((trace.len as usize) < TRACE_CHUNK_LEN);
    let regs = [10, 11, 12].map(|r| machine.get_register(r));
    let slots = addresses(ROM_BYTE_SIZE, memory.ram_size(), regs).map(|addr| addr as usize / 4);
    let (mem, timestamps) = memory.memory_and_timestamps_mut();
    let mut words = slots.map(|i| mem[i]);
    apply(&mut words, regs[2]);

    let ts = machine.timestamp;
    debug_assert_eq!(ts % TIMESTAMP_STEP, 3);
    machine.register_timestamps[0] = ts - 1;
    machine.register_timestamps[10..13].fill(ts);
    // Like Keccak-f1600 this slot is beyond the ten counters cached in XMM registers.
    machine.counters.bump_sha256_group4(1);
    for (i, value) in slots.into_iter().zip(words) {
        trace.add_element(mem[i], timestamps[i]);
        timestamps[i] = ts;
        mem[i] = value;
    }
    (trace.len as usize >= TRACE_CHUNK_LEN) as u64
}
