//! Replay a guest with complete SHA-256 compressions for the ignored component tests.
//!
//! Supply the directory containing app.bin and app.text, the raw little-endian
//! u32 witness words, the independently expected 32 public bytes and a new
//! output path. Pass the result to the proof tests as SHA256_GROUP4_ROWS.
mod encode;

use common_constants::{
    DELEGATION_EXECUTION_OFFSET, INITIAL_TIMESTAMP, ROM_SECOND_WORD_BITS as B, TIMESTAMP_STEP,
};
use field::baby_bear::base::BabyBearField as F;
use riscv_transpiler::{
    abstractions::non_determinism::QuasiUARTSource,
    ir::{
        simple_instruction_set::preprocess_bytecode_for_setup_and_execution,
        FullUnsignedMachineDecoderConfig,
    },
    replayer::{ReplayerRam, ReplayerVM},
    vm::{
        DelegationsAndFamiliesCounters as Counts, RamWithRomRegion, SimpleSnapshotter, SimpleTape,
        State, VM,
    },
    witness::{
        delegation::sha256_group4::Sha256Group4DelegationWitness as Row,
        Sha256Group4DelegationDestinationHolder,
    },
};
use std::{
    env, fs,
    io::BufWriter,
    path::{Path, PathBuf},
};

fn words(path: &Path) -> std::io::Result<Vec<u32>> {
    let bytes = fs::read(path)?;
    let (words, tail) = bytes.as_chunks::<4>();
    assert!(tail.is_empty(), "unaligned input: {}", path.display());
    Ok(words.iter().copied().map(u32::from_le_bytes).collect())
}

fn check_compressions(rows: &[Row]) {
    let (blocks, tail) = rows.as_chunks::<16>();
    assert!(!blocks.is_empty() && tail.is_empty());
    for block in blocks {
        for (group, row) in block.iter().enumerate() {
            assert_eq!(row.reg_accesses[2].read_value, group as u32);
            assert!(row
                .reg_accesses
                .iter()
                .all(|r| r.read_value == r.write_value));
        }
        for [prev, next] in block.array_windows() {
            for (old, new) in prev.indirect_writes.iter().zip(&next.indirect_writes) {
                assert_eq!(new.read_value, old.write_value);
                assert_eq!(
                    new.timestamp.as_scalar(),
                    prev.write_timestamp + DELEGATION_EXECUTION_OFFSET
                );
            }
        }
    }
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = env::args_os().skip(1).map(PathBuf::from).collect();
    let [guest, input, expected, output] = args.as_slice() else {
        return Err(
            "usage: sha256_group4_rows GUEST_DIR WORDS_LE32 PUBLIC_INPUT_BIN OUTPUT".into(),
        );
    };
    let expected = fs::read(expected)?;
    assert_eq!(expected.len(), 32, "expected a 32-byte public input");
    let image = words(&guest.join("app.bin"))?;
    let text = words(&guest.join("app.text"))?;
    assert!(!text.is_empty() && image.starts_with(&text));
    let (_, exec) =
        preprocess_bytecode_for_setup_and_execution::<FullUnsignedMachineDecoderConfig>(&text);
    let tape = SimpleTape::new(&exec);
    let mut source = QuasiUARTSource::new_with_reads(words(input)?);
    let mut ram = RamWithRomRegion::<B>::from_rom_content(&image, 1 << 30);
    let start = State::initial_with_counters(Counts::default());
    let mut end = start;
    let mut log = SimpleSnapshotter::<Counts, B>::new_with_cycle_limit(1 << 20, start);
    let finished = VM::<Counts>::run_basic_unrolled::<_, _, _, F>(
        &mut end,
        &mut ram,
        &mut log,
        &tape,
        1 << 30,
        &mut source,
    );
    assert!(
        finished && source.oracle.is_empty(),
        "incomplete guest execution"
    );
    let statement: Vec<_> = end.registers[10..18]
        .iter()
        .flat_map(|reg| reg.value.to_le_bytes())
        .collect();
    assert_eq!(statement, expected, "unexpected public input");

    // Snapshot boundaries can split a compression and some snapshots have no SHA calls.
    let n = end.counters.sha256_group4_calls;
    assert!(
        (1..1 << 20).contains(&n),
        "expected a single nonempty component"
    );
    let mut rows = vec![Row::empty(); n];
    let mut offset = 0;
    let mut state = start;
    for snap in &log.snapshots {
        let limit = snap.state.counters.sha256_group4_calls;
        let mut buffers = [&mut rows[offset..limit]];
        let mut tracer = Sha256Group4DelegationDestinationHolder {
            buffers: if limit == offset {
                &mut []
            } else {
                &mut buffers
            },
        };
        let mut reads = &log.reads_buffer[snap.reads_start..snap.reads_end];
        let mut input = ReplayerRam::<B> {
            ram_log: if reads.is_empty() {
                &mut []
            } else {
                std::slice::from_mut(&mut reads)
            },
        };
        ReplayerVM::replay_by_timestamp_bound::<_, _, F>(
            &mut state,
            &mut input,
            &tape,
            &mut (),
            snap.state.timestamp,
            &mut tracer,
        );
        assert!(input.ram_log.is_empty() && tracer.buffers.is_empty());
        assert_eq!(state.registers, snap.state.registers);
        assert_eq!(
            (state.pc, state.timestamp),
            (snap.state.pc, snap.state.timestamp)
        );
        offset = limit;
    }
    assert_eq!(offset, n);
    check_compressions(&rows);
    encode::write_rows(BufWriter::new(fs::File::create_new(output)?), &rows)?;
    println!(
        "{} cycles, {n} SHA-256 group4 rows, {} blocks",
        (end.timestamp - INITIAL_TIMESTAMP) / TIMESTAMP_STEP,
        n / 16
    );
    Ok(())
}
