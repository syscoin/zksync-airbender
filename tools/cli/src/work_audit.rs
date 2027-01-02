//! One externally assigned work scope on a durable filesystem. A marker is
//! permanent, even if this process exits before it can publish any results.
use prover::transcript::pow::{
    audit::{Inventory, Quota},
    chain::Family,
};
use prover_pipeline::{ProgramProver, ProgramProverConfig, ProgramSource, ProverBackend};
use serde::Serialize;
use serde_json::{json, Value};
use std::error::Error;
use std::fs::{self, File};
use std::io::{BufWriter, Write};
use std::path::Path;

const QUOTA: Quota = Quota {
    lookups: 54,
    components: 54,
    programs: 5,
};
// A storage limit only. Truncation fails checked capture.
const MAX_EVENTS: usize = 65_536;

pub(super) fn prove(
    dir: &Path,
    source: ProgramSource,
    config: ProgramProverConfig,
    batch_id: u64,
    input_words: Vec<u32>,
) -> Result<(), Box<dyn Error>> {
    config.validate()?;
    if config.backend != ProverBackend::Cpu {
        return Err("the FF09 audit requires --backend cpu".into());
    }
    once(dir, || {
        let mut prover = ProgramProver::new(source, config)?;
        let (artifact, inventory, history) =
            prover.prove_words_with_history(batch_id, input_words, MAX_EVENTS, QUOTA)?;
        let report = json!({
            "schema": "ff09-cpu-work-v1",
            "batch_id": artifact.batch_id,
            "program_bin_keccak": hex::encode(artifact.program_bin_keccak),
            "program_text_keccak": hex::encode(artifact.program_text_keccak),
            "inventory": report(&inventory)?,
            "history_le": history,
        });
        Ok((artifact, report))
    })?;
    println!(
        "Audited proof written to {}",
        dir.join("ff09-attempt/complete").display()
    );
    Ok(())
}

fn once<T: Serialize>(
    dir: &Path,
    run: impl FnOnce() -> Result<(T, Value), String>,
) -> Result<(), Box<dyn Error>> {
    let parent = File::open(dir)?;
    let marker = dir.join("ff09-attempt");
    // One atomic decision independent of batch ID, guest and witness. Never
    // reopen, remove or rename this marker, even on sync or proving failure.
    fs::create_dir(&marker)?;
    parent.sync_all()?;
    let pending = marker.join("pending");
    fs::create_dir(&pending)?;
    let (proof, work) = run()?;
    write_json(&pending.join("work.json"), &work)?;
    write_json(&pending.join("proof.json"), &proof)?;
    File::open(&pending)?.sync_all()?;
    fs::rename(&pending, marker.join("complete"))?;
    File::open(&marker)?.sync_all()?;
    Ok(())
}

fn write_json(path: &Path, value: &impl Serialize) -> std::io::Result<()> {
    let mut out = BufWriter::new(File::create_new(path)?);
    serde_json::to_writer(&mut out, value)?;
    out.flush()?;
    out.get_ref().sync_all()
}

fn report(inv: &Inventory) -> Result<Value, String> {
    let mut finalized = [0u64; 33];
    let searches: Vec<_> = inv
        .searches
        .iter()
        .map(|s| {
            finalized[s.bits as usize] += 1;
            let slot = s.slot.map(|(family, index)| {
                let (name, id) = match family {
                    Family::Machine(id) => ("machine", Some(id)),
                    Family::Standalone => ("standalone", None),
                    Family::Delegation(id) => ("delegation", Some(id)),
                };
                json!({"family": name, "id": id, "index": index})
            });
            json!({"program": s.program, "role": s.role, "slot": slot, "bits": s.bits,
            "prefixes": s.prefixes, "passed": s.passed, "winning_worker": s.winner})
        })
        .collect();
    let mut widths = Vec::new();
    for (bits, c) in inv.counts.iter().enumerate() {
        let n = finalized[bits];
        let discarded = c
            .passing_candidates
            .checked_sub(n)
            .ok_or("missing worker success")?;
        let rechecks = c
            .verifications
            .checked_sub(n)
            .ok_or("missing finalization")?;
        widths.push(json!({"bits": bits, "candidates": c.candidates,
            "passing_candidates": c.passing_candidates, "discarded_successes": discarded,
            "verifications": c.verifications, "finalizations": n, "rechecks": rechecks}));
    }
    let memory: Vec<_> = inv
        .attempts
        .memory
        .iter()
        .map(|m| json!({"components": m.components, "workers": m.workers}))
        .collect();
    Ok(
        json!({"lookups": inv.attempts.lookups, "whir": inv.attempts.whir,
        "memory": memory, "widths": widths, "searches": searches}),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Cli;
    use clap::Parser;
    use prover::transcript::pow::audit::{Attempts, Counts, Launch, MemoryAttempt};
    use std::process::Command;
    use std::thread;

    #[test]
    fn audit_is_one_fresh_proof_with_fixed_output_paths() {
        let parse = |cmd, extra: &[&str]| {
            Cli::try_parse_from(
                ["cli", cmd, "--bin", "app.bin", "--ff09-audit-dir", "scope"]
                    .into_iter()
                    .chain(extra.iter().copied()),
            )
        };
        assert!(parse("prove", &[]).is_ok());
        assert!(parse("prove", &["--output-file", "x"]).is_err());
        assert!(parse("prove", &["--output-dir", "x"]).is_err());
        assert!(parse("prove-batch", &["--stream"]).is_err());
        assert!(parse("continue-proof", &[]).is_err());
    }

    #[test]
    fn concurrent_claims_publish_one_pair_and_spend_the_directory() {
        let root = tempfile::tempdir().unwrap();
        let dir = root.path();
        let barrier = std::sync::Barrier::new(8);
        let successes = thread::scope(|scope| {
            let contenders: Vec<_> = (0..8)
                .map(|id| {
                    let barrier = &barrier;
                    scope.spawn(move || {
                        barrier.wait();
                        once(dir, || Ok((id, json!({"batch_id": id})))).is_ok()
                    })
                })
                .collect();
            contenders
                .into_iter()
                .map(|h| h.join().unwrap())
                .filter(|ok| *ok)
                .count()
        });
        assert_eq!(successes, 1);
        let read = |name| -> Value {
            serde_json::from_reader(
                File::open(dir.join("ff09-attempt/complete").join(name)).unwrap(),
            )
            .unwrap()
        };
        assert_eq!(read("proof.json"), read("work.json")["batch_id"]);
        assert!(once::<()>(dir, || panic!("second entry")).is_err());
    }

    #[test]
    fn abrupt_exit_consumes_scope_before_return() {
        const TEST_DIR: &str = "FF09_CRASH_TEST_DIR";
        if let Some(dir) = std::env::var_os(TEST_DIR) {
            once::<()>(Path::new(&dir), || std::process::exit(43)).unwrap();
            unreachable!()
        }
        let root = tempfile::tempdir().unwrap();
        let status = Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "work_audit::tests::abrupt_exit_consumes_scope_before_return",
            ])
            .env(TEST_DIR, root.path())
            .status()
            .unwrap();
        assert_eq!(status.code(), Some(43));
        let dir = root.path();
        assert!(!dir.join("ff09-attempt/complete").exists());
        assert!(once::<()>(dir, || panic!("restart entered")).is_err());
    }

    #[test]
    fn failed_capture_or_failed_publication_cannot_be_retried() {
        for collide in [false, true] {
            let root = tempfile::tempdir().unwrap();
            let dir = root.path();
            let result = once(dir, || {
                if !collide {
                    return Err("capture failed".into());
                }
                File::create_new(dir.join("ff09-attempt/pending/proof.json")).unwrap();
                Ok(((), json!({})))
            });
            assert!(result.is_err());
            assert!(!dir.join("ff09-attempt/complete").exists());
            assert!(once::<()>(dir, || panic!("retry entered")).is_err());
        }
    }

    #[test]
    fn count_losing_matches_and_verifier_rechecks_separately() {
        let mut inv = Inventory {
            counts: [Counts::default(); 33],
            attempts: Attempts {
                memory: vec![MemoryAttempt {
                    components: 3,
                    workers: 3,
                }],
                ..Attempts::default()
            },
            searches: vec![Launch {
                program: 0,
                role: "memory",
                bits: 19,
                slot: None,
                prefixes: vec![9, 5, 0],
                passed: vec![true, true, false],
                winner: 1,
            }],
        };
        inv.counts[19] = Counts {
            candidates: 14,
            passing_candidates: 2,
            verifications: 3,
        };
        let output = report(&inv).unwrap();
        assert_eq!(output["widths"].as_array().unwrap().len(), 33);
        assert_eq!(output["widths"][19]["discarded_successes"], 1);
        assert_eq!(output["widths"][19]["rechecks"], 2);
        assert_eq!(output["searches"][0]["winning_worker"], 1);
        assert_eq!(output["searches"][0]["prefixes"], json!([9, 5, 0]));
        inv.counts[19].verifications = 0;
        assert!(report(&inv).is_err());
    }
}
