//! Reproduce the public full-machine sample's final register prefix privately.
//! This is an independent VM run. Only a same-execution observation of the
//! program proof can establish that the proof carried this prefix.
use prover::common_constants::ROM_SECOND_WORD_BITS;
use riscv_transpiler::abstractions::non_determinism::QuasiUARTSource;
use riscv_transpiler::ir::{
    simple_instruction_set::preprocess_bytecode, FullUnsignedMachineDecoderConfig,
};
use riscv_transpiler::vm::{DelegationsCounters, RamWithRomRegion, SimpleTape, State, VM};
use std::fs::{self, File};
use std::io::{self, Write};
use verifier_common::cs::utils::split_timestamp;

fn words(path: &str) -> io::Result<Vec<u32>> {
    let b = fs::read(path)?;
    let (ws, rest) = b.as_chunks::<4>();
    if !rest.is_empty() {
        return Err(io::Error::other("unaligned sample"));
    }
    Ok(ws.iter().copied().map(u32::from_le_bytes).collect())
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args = std::env::args().skip(1).collect::<Vec<_>>();
    let [bin, text, tape, limit, out] = &args[..] else {
        return Err("expected app.bin app.text words.le32 cycle-limit output.le32".into());
    };
    let code = preprocess_bytecode::<FullUnsignedMachineDecoderConfig, true>(&words(text)?);
    let program = SimpleTape::new(&code);
    let mut ram = RamWithRomRegion::<ROM_SECOND_WORD_BITS>::from_rom_content(&words(bin)?, 1 << 30);
    let mut state = State::initial_with_counters(DelegationsCounters::default());
    let mut input = QuasiUARTSource::new_with_reads(words(tape)?);
    let done = VM::<DelegationsCounters>::run_basic_unrolled::<
        _,
        _,
        _,
        prover::field::baby_bear::base::BabyBearField,
    >(
        &mut state,
        &mut ram,
        &mut (),
        &program,
        limit.parse()?,
        &mut input,
    );
    if !done || !input.oracle.is_empty() {
        return Err("unfinished sample or unread input".into());
    }
    let mut output = File::create_new(out)?;
    for (value, timestamp) in state
        .registers
        .map(|r| (r.value, r.timestamp))
        .into_iter()
        .chain([(state.pc, state.timestamp)])
    {
        let (lo, hi) = split_timestamp(timestamp);
        for word in [value, lo, hi] {
            output.write_all(&word.to_le_bytes())?;
        }
    }
    output.sync_all()?;
    println!(
        "32 registers and PC {}, final timestamp {}",
        state.pc, state.timestamp
    );
    Ok(())
}
