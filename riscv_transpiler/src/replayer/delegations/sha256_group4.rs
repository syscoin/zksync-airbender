use super::*;
use crate::vm::delegations::sha256_group4::{addresses, apply};
use crate::witness::delegation::sha256_group4::Sha256Group4DelegationWitness;
use common_constants::{DELEGATION_INVOCATION_OFFSET, SHA256_GROUP4_CSR_REGISTER};

const CSR: u16 = SHA256_GROUP4_CSR_REGISTER as u16;

#[inline(never)]
pub(crate) fn call<C: Counters, R: RAM>(
    state: &mut State<C>,
    ram: &mut R,
    tracer: &mut impl WitnessTracer,
) {
    let regs = [10, 11, 12].map(|r| read_register_with_ts::<C, 3>(state, r));
    let addrs = addresses(
        R::ROM_BYTE_SIZE,
        ram.ram_byte_limit(),
        regs.map(|(value, _)| value),
    );
    let x0 = state.registers[0].timestamp;
    state.registers[0].timestamp = state.timestamp | 2;
    let pc = state.pc;
    default_increase_pc(state);
    if tracer.needs_tracing_data_for_circuit_family::<ADD_SUB_LUI_AUIPC_MOP_CIRCUIT_FAMILY_IDX>() {
        tracer.write_non_memory_family_data::<ADD_SUB_LUI_AUIPC_MOP_CIRCUIT_FAMILY_IDX>(
            NonMemoryOpcodeTracingDataWithTimestamp {
                opcode_data: NonMemoryOpcodeTracingData {
                    initial_pc: pc,
                    rs1_value: 0,
                    rs2_value: 0,
                    rd_old_value: 0,
                    rd_value: 0,
                    new_pc: state.pc,
                    delegation_type: CSR,
                },
                rs1_read_timestamp: TimestampData::from_scalar(x0),
                rs2_read_timestamp: TimestampData::EMPTY,
                rd_read_timestamp: TimestampData::from_scalar(state.timestamp),
                cycle_timestamp: TimestampData::from_scalar(state.timestamp),
            },
        );
    }
    // Consume individual reads because a 24-word call can cross a log buffer boundary.
    let inputs = addrs.map(|addr| ram.read_word(addr, state.timestamp | 3));
    if tracer.needs_tracing_data_for_delegation_type::<CSR>() {
        let mut witness = Sha256Group4DelegationWitness::empty();
        witness.write_timestamp = state.timestamp | DELEGATION_INVOCATION_OFFSET;
        witness.reg_accesses = regs.map(|(value, ts)| RegisterOrIndirectReadWriteData {
            read_value: value,
            write_value: value,
            timestamp: TimestampData::from_scalar(ts),
        });
        let mut words = inputs.map(|(_, value)| value);
        apply(&mut words, regs[2].0);
        for ((slot, (ts, old)), new) in witness.indirect_writes.iter_mut().zip(inputs).zip(words) {
            *slot = RegisterOrIndirectReadWriteData {
                read_value: old,
                write_value: new,
                timestamp: TimestampData::from_scalar(ts),
            };
        }
        tracer.write_delegation::<CSR, _, _, _, _>(witness);
    }
}
