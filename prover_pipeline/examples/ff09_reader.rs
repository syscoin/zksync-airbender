//! Native verifier observations for public LE32 inputs only. Preserve the
//! complete draw order, including draws outside the work schedule.
use full_statement_verifier::{host_utils::native_verify_unified_in_mode, native_sidecar};
use prover::definitions::SoundnessMode;
use prover::transcript::pow::audit::{capture_transcript, Read};
use std::fs;
use std::io::Write;
use std::path::PathBuf;

fn encode(reads: &[Read]) -> Result<Vec<u8>, String> {
    let mut out = Vec::new();
    let mut put = |words: &[u32]| {
        out.extend(words.iter().copied().flat_map(u32::to_le_bytes));
    };
    let narrow = |i| u32::try_from(i).map_err(|_| "reader index exceeds 32 bits");
    for read in reads {
        match *read {
            Read::Verify {
                seed,
                nonce,
                bits,
                digest,
            } => {
                put(&[0]);
                put(&seed);
                put(&[nonce as u32, (nonce >> 32) as u32, bits]);
                put(&digest);
            }
            Read::Raw {
                block,
                count,
                words,
            } => {
                put(&[1, narrow(block)?, narrow(count)?]);
                put(&words);
            }
            Read::Next { offset, words } => {
                put(&[2, narrow(offset)?]);
                put(&words);
            }
        }
    }
    Ok(out)
}

fn export(input: PathBuf, output: PathBuf, steps: Option<PathBuf>) -> Result<(), String> {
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
    // Storage ceiling only. A truncated log cannot be published.
    let (sidecar, a, ac) = capture_transcript(1 << 20, 1 << 23, || native_sidecar::verify(&wire))
        .map_err(|e| format!("NC4 recorder failed: {e:?}"))?;
    let (direct, b, bc) = capture_transcript(1 << 20, 1 << 23, || {
        native_verify_unified_in_mode(words, false, SoundnessMode::EthproofsSoundnessCalc)
    })
    .map_err(|e| format!("direct recorder failed: {e:?}"))?;
    if direct? != sidecar.ok_or("NC4 replay failed")?
        || a != b
        || ac != bc
        || b.is_empty()
        || bc.words().is_empty()
    {
        return Err("native and NC4 verifier results or observations differ, or no reads".into());
    }
    let data = encode(&b)?;
    let checks = b
        .iter()
        .filter(|r| matches!(r, Read::Verify { .. }))
        .count();
    if let Some(path) = steps {
        let payload: Vec<_> = bc
            .words()
            .iter()
            .copied()
            .flat_map(u32::to_le_bytes)
            .collect();
        fs::File::create_new(path)
            .and_then(|mut f| f.write_all(&payload))
            .map_err(|e| e.to_string())?;
        println!(
            "Native and NC4 agreed on {} transcript step words",
            bc.words().len()
        );
    }
    fs::File::create_new(output)
        .and_then(|mut f| f.write_all(&data))
        .map_err(|e| e.to_string())?;
    println!("Native and NC4 agreed on outputs and {} observations, including {checks} work verifications", b.len());
    Ok(())
}

fn main() -> Result<(), String> {
    let files: Vec<_> = std::env::args_os().skip(1).map(PathBuf::from).collect();
    let (input, output, steps) = match files.as_slice() {
        [i, o] => (i.clone(), o.clone(), None),
        [i, o, s] if s != o => (i.clone(), o.clone(), Some(s.clone())),
        _ => {
            return Err(
                "expected public LE32, new reader filename and optional new steps filename".into(),
            )
        }
    };
    std::thread::Builder::new()
        .stack_size(128 * 1024 * 1024)
        .spawn(move || export(input, output, steps))
        .map_err(|e| e.to_string())?
        .join()
        .map_err(|_| "native verification aborted")?
}
