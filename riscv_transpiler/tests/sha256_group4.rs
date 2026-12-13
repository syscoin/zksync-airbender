use riscv_transpiler::ir::{
    simple_instruction_set::{preprocess_bytecode, InstructionName},
    FullUnsignedMachineDecoderConfig as Decoder, ReducedMachineDecoderConfig,
};

const OP: u32 = 0x7d20_1073;

#[test]
fn only_canonical_group4_in_the_lab_guest() {
    let ops = [OP, OP | (1 << 7), OP | (1 << 15), OP ^ 0x3000];
    let guest = preprocess_bytecode::<Decoder, true>(&ops);
    let expected = if cfg!(feature = "sha256-group4") {
        InstructionName::ZicsrDelegation
    } else {
        InstructionName::Illegal
    };
    assert_eq!(guest[0].name, expected);
    assert!(guest[1..]
        .iter()
        .all(|i| i.name == InstructionName::Illegal));
    assert_eq!(
        preprocess_bytecode::<ReducedMachineDecoderConfig, true>(&[OP])[0].name,
        InstructionName::Illegal
    );
}

#[cfg(feature = "sha256-group4")]
mod enabled {
    use super::*;
    use common_constants::{
        ADD_SUB_LUI_AUIPC_MOP_CIRCUIT_FAMILY_IDX as FAMILY, INITIAL_TIMESTAMP,
        SHA256_GROUP4_CSR_REGISTER as CSR, TIMESTAMP_STEP,
    };
    use field::baby_bear::base::BabyBearField as F;
    use riscv_transpiler::{
        replayer::{ReplayerRam, ReplayerVM},
        vm::{
            DelegationsAndFamiliesCounters as Counts, RamPeek, RamWithRomRegion, SimpleSnapshotter,
            SimpleTape, State, RAM, VM,
        },
        witness::{
            delegation::sha256_group4::Sha256Group4DelegationWitness as Row,
            NonMemDestinationHolder, NonMemoryOpcodeTracingDataWithTimestamp,
            Sha256Group4DelegationDestinationHolder,
        },
    };

    const STATE: u32 = 1 << 16;
    const SCHEDULE: u32 = STATE + 64;
    const IV: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];

    #[test]
    fn abc_round_trip_with_split_replay_log() {
        let code: Vec<_> = (0..16).flat_map(|g| [(g << 20) | 0x613, OP]).collect(); // addi x12, x0, group
        let tape = SimpleTape::new(&preprocess_bytecode::<Decoder, true>(&code));
        let mut ram = RamWithRomRegion::<0>::from_rom_content(&code, 1 << 17);
        let mut start = State::initial_with_counters(Counts::default());
        start.registers[10].value = STATE;
        start.registers[11].value = SCHEDULE;
        let mut block = [0u32; 16];
        block[0] = 0x61626380;
        block[15] = 24;
        for (base, values) in [(STATE, IV.as_slice()), (SCHEDULE, block.as_slice())] {
            for (i, &v) in values.iter().enumerate() {
                ram.write_word(base + 4 * i as u32, v, 1);
            }
        }
        let mut end = start;
        let mut log = SimpleSnapshotter::<Counts, 0>::new_with_cycle_limit(code.len(), start);
        VM::<Counts>::run_basic_unrolled::<_, _, _, F>(
            &mut end,
            &mut ram,
            &mut log,
            &tape,
            code.len(),
            &mut (),
        );
        assert_eq!(end.counters.sha256_group4_calls, 16);
        assert_eq!(end.counters.add_sub_family, 32);
        assert_eq!(log.reads_buffer.len(), 16 * 24);
        let digest: [u32; 8] =
            std::array::from_fn(|i| IV[i].wrapping_add(ram.peek_word(STATE + 4 * i as u32)));
        assert_eq!(
            digest,
            [
                0xba7816bf, 0x8f01cfea, 0x414140de, 0x5dae2223, 0xb00361a3, 0x96177a9c, 0xb410ff61,
                0xf20015ad
            ]
        );
        let w: [u32; 16] = std::array::from_fn(|i| ram.peek_word(SCHEDULE + 4 * i as u32));
        assert_eq!(
            w,
            [
                0xb80a5a34, 0x1ce797d5, 0x310fc1d7, 0xa31968ce, 0x7d8ce042, 0xd5892c87, 0x0ef2e48b,
                0x86476aaa, 0xfb3bcd9a, 0xe1abf701, 0x9cf194d1, 0x47ad031d, 0xaa812721, 0x04360d9c,
                0xdb5ae899, 0xbe66bc93
            ]
        );
        let mut rows = [Row::empty(); 16];
        let mut cycles = [NonMemoryOpcodeTracingDataWithTimestamp::default(); 32];
        let mut row_buffers = [rows.as_mut_slice()];
        let mut cycle_buffers = [cycles.as_mut_slice()];
        let mut delegation = Sha256Group4DelegationDestinationHolder {
            buffers: &mut row_buffers,
        };
        let mut family = NonMemDestinationHolder::<FAMILY> {
            buffers: &mut cycle_buffers,
        };
        for is_sha in [true, false] {
            let mut replay = start;
            let mut segments = log.reads_buffer.chunks(13).collect::<Vec<_>>();
            let mut input = ReplayerRam::<0> {
                ram_log: &mut segments,
            };
            if is_sha {
                ReplayerVM::replay_basic_unrolled::<_, _, F>(
                    &mut replay,
                    &mut input,
                    &tape,
                    &mut (),
                    code.len(),
                    &mut delegation,
                );
            } else {
                ReplayerVM::replay_basic_unrolled::<_, _, F>(
                    &mut replay,
                    &mut input,
                    &tape,
                    &mut (),
                    code.len(),
                    &mut family,
                );
            }
            assert!(input.ram_log.is_empty());
            assert_eq!(replay.registers, end.registers);
            assert_eq!((replay.pc, replay.timestamp), (end.pc, end.timestamp));
        }
        assert!(delegation.buffers.is_empty() && family.buffers.is_empty());
        let mut previous = [0; 24];
        previous[..8].copy_from_slice(&IV);
        previous[8..].copy_from_slice(&block);
        for (g, row) in rows.iter().enumerate() {
            let ts = INITIAL_TIMESTAMP + (2 * g + 1) as u64 * TIMESTAMP_STEP;
            let cycle = cycles[2 * g + 1];
            assert_eq!(cycle.opcode_data.delegation_type, CSR as u16);
            assert_eq!(cycle.cycle_timestamp.as_scalar(), ts);
            assert_eq!(row.write_timestamp, ts + 1);
            assert_eq!(
                row.reg_accesses.map(|x| x.read_value),
                [STATE, SCHEDULE, g as u32]
            );
            assert_eq!(
                row.reg_accesses.map(|x| x.write_value),
                [STATE, SCHEDULE, g as u32]
            );
            assert_eq!(row.indirect_writes.map(|x| x.read_value), previous);
            assert!(row
                .indirect_writes
                .iter()
                .all(|x| x.timestamp.as_scalar() == if g == 0 { 3 } else { ts - 5 }));
            previous = row.indirect_writes.map(|x| x.write_value);
        }
        assert_eq!(previous[8..], w);
        for i in 0..8 {
            assert_eq!(previous[i], ram.peek_word(STATE + 4 * i as u32));
        }
    }

    #[test]
    fn invalid_group_and_invalid_memory_are_rejected() {
        let tape = SimpleTape::new(&preprocess_bytecode::<Decoder, true>(&[OP]));
        for regs in [
            [STATE, SCHEDULE, 16],
            [STATE + 4, SCHEDULE, 0],
            [STATE, SCHEDULE + 32, 0],
            [0, SCHEDULE, 0],
            [STATE, 0, 0],
            [STATE, STATE, 0],
            [STATE + 32, STATE, 0],
            [1 << 17, SCHEDULE, 0],
            [STATE, 0xffff_ffc0, 0],
        ] {
            let mut ram = RamWithRomRegion::<0>::from_rom_content(&[OP], 1 << 17);
            let mut state = State::initial_with_counters(Counts::default());
            for (r, v) in state.registers[10..13].iter_mut().zip(regs) {
                r.value = v;
            }
            assert!(
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    VM::<Counts>::run_step::<_, _, _, F>(
                        &mut state,
                        &mut ram,
                        &mut (),
                        &tape,
                        &mut (),
                    );
                }))
                .is_err(),
                "{regs:?}"
            );
            assert_eq!(state.counters.sha256_group4_calls, 0);
        }
    }
}
