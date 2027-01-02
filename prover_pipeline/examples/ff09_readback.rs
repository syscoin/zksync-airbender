//! Export evidence for the independent Lean reader. A computed carrier
//! must still be compared with the bytes supplied by the settlement layer.
use full_statement_verifier::{host_utils::native_verify_unified_in_mode, native_sidecar};
use prover::definitions::SoundnessMode;
use sha3::{Digest, Keccak256};
use std::{fs, path::PathBuf};

fn export(input: PathBuf, dir: PathBuf) -> Result<(), String> {
    let raw = fs::read(input).map_err(|e| e.to_string())?;
    if raw.is_empty() || raw.len() > 2 << 20 || raw.len() % 4 != 0 {
        return Err("expected full LE32 words within the NC4 limit".into());
    }
    let words: Vec<_> = raw
        .as_chunks::<4>()
        .0
        .iter()
        .map(|w| u32::from_le_bytes(*w))
        .collect();
    let wire = native_sidecar::encode(&words).ok_or("NC4 encoder rejected the full input")?;
    let (output, counts) = native_sidecar::verify(&wire).ok_or("NC4 replay failed")?;
    let direct =
        native_verify_unified_in_mode(words, false, SoundnessMode::EthproofsSoundnessCalc)?;
    if direct != (output, counts) {
        return Err("unified result differs from NC4 replay".into());
    }
    let registers: Vec<_> = output.into_iter().flat_map(u32::to_le_bytes).collect();
    let mut carrier = vec![2];
    carrier.extend_from_slice(&Keccak256::digest(
        [&registers[32..], &registers[..32]].concat(),
    ));
    let counters: Vec<_> = counts.into_iter().flat_map(u32::to_le_bytes).collect();
    fs::create_dir(&dir).map_err(|e| e.to_string())?;
    for (name, contents) in [
        ("wire.nc4", &wire),
        ("registers.bin", &registers),
        ("counts.bin", &counters),
        ("computed-carrier.bin", &carrier),
    ] {
        fs::write(dir.join(name), contents).map_err(|e| e.to_string())?;
    }
    println!(
        "Direct and NC4 verification agree on 16 registers and 4 counter words ({} bytes NC4)",
        wire.len()
    );
    Ok(())
}

fn main() -> Result<(), String> {
    let paths: Vec<_> = std::env::args_os().skip(1).map(PathBuf::from).collect();
    let [input, dir]: [PathBuf; 2] = paths
        .try_into()
        .map_err(|_| "expected LE32 and a new output directory")?;
    std::thread::Builder::new()
        .stack_size(128 * 1024 * 1024)
        .spawn(move || export(input, dir))
        .map_err(|e| e.to_string())?
        .join()
        .map_err(|_| "native verification aborted")?
}
