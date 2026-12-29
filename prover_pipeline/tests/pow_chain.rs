#![cfg(feature = "pow_audit")]

use full_statement_verifier::host_utils::native_verify_unified_in_mode;
use full_statement_verifier::native_count::Count;
use proof_fixtures::native_erc20;
use prover::definitions::SoundnessMode;
use prover::transcript::pow::audit::{capture, snapshot, AttemptError, Event, Quota};
use prover::transcript::pow::chain::{self, Family, Stage};
use prover::transcript::pow::{lookup_scope, whir_scope};
use prover::transcript::{Blake2sTranscript, Seed};
use prover::worker::Worker;
use prover_pipeline::work_schedule::check_widths;

type Full = Blake2sTranscript<false>;
const QUOTA: Quota = Quota {
    programs: 5,
    components: 54,
    lookups: 54,
};

fn counts(raw: [u32; 4]) -> (usize, usize) {
    let (state, components) = Count::decode(raw);
    (Count::programs(state) as usize, components as usize)
}

fn verify(words: &[u32]) -> (usize, usize) {
    let (_, raw) =
        native_verify_unified_in_mode(words.to_vec(), false, SoundnessMode::EthproofsSoundnessCalc)
            .unwrap();
    counts(raw)
}

// The archive carries a total of 52 for the prefix. This split, its slots
// and all its inputs are synthetic. It exercises the accounting interface.
fn synthetic_prefix(worker: &Worker) {
    let mut total = 0;
    for (i, (stage, n)) in [
        (Stage::App, 24),
        (Stage::Unrolled, 16),
        (Stage::Bridge, 8),
        (Stage::Loop(0), 4),
    ]
    .into_iter()
    .enumerate()
    {
        let family = Family::Machine(1);
        chain::begin(stage);
        chain::committed(|| vec![(family, n)]);
        let seed = Seed([100 + i as u32; 8]);
        let (_, memory) = Full::search_pow_for_memory(&seed, 19, worker, || Some(n));
        let mut lookups = Vec::new();
        for j in 0..n {
            let _job = chain::job_scope(|| (family, j));
            let _lookup = lookup_scope();
            let key = Seed([(total + j) as u32; 8]);
            lookups.push(((family, j), Full::search_pow(&key, 0, worker).1));
        }
        chain::finish(|| chain::Proof {
            memory,
            lookups,
            inherited: (i > 0).then_some((i, total)),
        });
        total += n;
    }
}

// Keep the process-wide capture in its own integration-test binary.
#[test]
fn replay_every_terminal_work_check() {
    let w = native_erc20();
    let (final_counts, log) = capture(68, || verify(&w)).unwrap();
    assert_eq!(final_counts, (5, 54));
    assert_eq!(
        log.checked_chain(QUOTA),
        Err(AttemptError::UnmatchedVerification)
    );
    let calls: Vec<_> = log
        .events
        .into_iter()
        .map(|e| match e {
            Event::Verification { seed, nonce, bits } => (seed, nonce, bits),
            _ => panic!("unexpected search during verification"),
        })
        .collect();
    assert_eq!(calls.len(), 68);

    // Reconstruct the two lookup seeds and shared memory seed from the
    // wire independently. The intervening WHIR inputs come from the verifier.
    let (header, tops) = (&w[227..269], &w[271..273]);
    let unified = Full::commit_initial(&[tops, header, &w[273..657]].concat());
    let blake = Full::commit_initial(&[header, &w[186146..186530]].concat());
    let memory = Full::commit_initial(
        &[
            &w[128..227],
            &[0; 13],
            &[128],
            tops,
            &[0; 13],
            &w[401..529],
            &[0x7c7],
            &[0; 15],
            &w[186274..186402],
        ]
        .concat(),
    );
    assert_eq!(calls[0], (unified, 15, 5));
    assert_eq!(calls[34], (blake, 0, 3));
    assert_eq!(calls[67], (memory, 327954, 19));
    let inherited = counts(std::array::from_fn(|i| w[128 + 3 * (26 + i)]));
    assert_eq!(inherited, (4, 52));

    let worker = Worker::new_with_num_threads(1);
    terminal_packets(&worker, &calls);
    let probes = || (0..=32).map(|i| snapshot(i).candidates).sum::<u64>();
    let run = || {
        synthetic_prefix(&worker);
        let before = probes();
        let machine = Family::Machine(128);
        let delegation = Family::Delegation(0x7c7);
        chain::begin(Stage::Loop(1));
        chain::committed(|| vec![(machine, 1), (delegation, 1)]);
        let (_, nonce) = Full::search_pow_for_memory(&memory, 19, &worker, || Some(2));
        assert_eq!(nonce, calls[67].1);
        let mut lookups = Vec::new();
        for (family, draws) in [(machine, &calls[..34]), (delegation, &calls[34..67])] {
            let _job = chain::job_scope(|| (family, 0));
            for (i, &(seed, winner, bits)) in draws.iter().enumerate() {
                let _role = if i == 0 { lookup_scope() } else { whir_scope() };
                let (_, found) = Full::search_pow(&seed, bits, &worker);
                assert_eq!(found, winner);
            }
            lookups.push(((family, 0), draws[0].1));
        }
        chain::finish(|| chain::Proof {
            memory: nonce,
            lookups,
            inherited: Some(inherited),
        });
        assert_eq!(probes() - before, 8_389_037);
        let ((programs, components), reads, steps) =
            prover::transcript::pow::audit::capture_transcript(350, 53_698, || verify(&w)).unwrap();
        chain::verified(programs, components);
        assert_eq!(reads.len(), 350);
        assert_eq!(steps.words().len(), 53_698);
        (reads, steps)
    };
    let (reference, replay) = capture(316, run).unwrap();
    let inventory = replay.checked_inventory(QUOTA).unwrap();
    // This version retains millions of probe and completion records at once.
    // Keep the normal test small enough for low-memory builders.
    if std::env::var_os("FF09_TEST_FULL_TRACE").is_some() {
        use prover::transcript::pow::audit::{capture_probes, Observation, Read};
        let ((mut reads, steps), trace) = capture_probes(316, 1 << 24, run).unwrap();
        assert!(reads == reference.0 && steps == reference.1);
        let measured = trace.log().checked_inventory(QUOTA).unwrap();
        assert_eq!(measured.searches, inventory.searches);
        assert_eq!(measured.counts, inventory.counts);
        let issued = trace
            .observations()
            .iter()
            .filter(|p| matches!(p, Observation::Probe { .. }))
            .count();
        assert_eq!(
            issued as u64,
            measured.counts.iter().map(|c| c.candidates).sum::<u64>()
        );
        trace.check_verifier_work(&reads).unwrap();
        let suffix = trace.verifier_suffix(&reads).unwrap();
        assert_eq!(suffix.len(), 1433);
        assert_eq!(&suffix[..5], &[316, 0, 248, 1, 316]);
        if let Some(path) = std::env::var_os("FF09_TEST_PUBLIC_EXPORT") {
            use prover::transcript::pow::audit::encode_reader;
            use std::io::Write;
            let path = std::path::PathBuf::from(path);
            std::fs::create_dir(&path).unwrap();
            // The public fixture's two full worker streams use over 400 MiB.
            if std::env::var_os("FF09_TEST_WORKER_EXPORT").is_some() {
                let file = |name| {
                    std::io::BufWriter::new(std::fs::File::create_new(path.join(name)).unwrap())
                };
                let mut events = file("events.bin");
                let mut observations = file("observations.bin");
                trace.write_records(&mut events, &mut observations).unwrap();
                events.flush().unwrap();
                observations.flush().unwrap();
            }
            let wire = encode_reader(&reads).unwrap();
            let rows = trace.start_rows().unwrap();
            assert_eq!(rows.len(), 124);
            let starts: Vec<_> = rows
                .into_iter()
                .flatten()
                .flat_map(u32::to_le_bytes)
                .collect();
            let data: Vec<_> = suffix.into_iter().flat_map(u32::to_le_bytes).collect();
            for (name, bytes) in [
                ("reader.bin", wire),
                (
                    "steps.bin",
                    steps
                        .words()
                        .iter()
                        .copied()
                        .flat_map(u32::to_le_bytes)
                        .collect(),
                ),
                ("suffix.bin", data),
                ("starts.bin", starts),
            ] {
                std::fs::File::create_new(path.join(name))
                    .unwrap()
                    .write_all(&bytes)
                    .unwrap();
            }
        }
        let checks: Vec<_> = reads
            .iter()
            .enumerate()
            .filter_map(|(i, r)| matches!(r, Read::Verify { .. }).then_some(i))
            .collect();
        assert_eq!(checks.len(), 68);
        reads.swap(checks[0], checks[34]);
        assert!(trace.check_verifier_work(&reads).is_err());
        assert!(trace.verifier_suffix(&reads).is_err());
        reads.swap(checks[0], checks[34]);
        let Read::Verify { digest, .. } = &mut reads[checks[67]] else {
            unreachable!()
        };
        digest[7] ^= 1;
        assert!(trace.check_verifier_work(&reads).is_err());
        assert!(trace.verifier_suffix(&reads).is_err());
        println!(
            "Joined {issued} probes, {} events and {} verifier observations with synthetic prefix",
            trace.log().events.len(),
            reads.len()
        );
    }
    let attempts = inventory.attempts;
    assert_eq!(
        (attempts.memory.len(), attempts.lookups, attempts.whir),
        (5, 54, 65)
    );
    assert_eq!(replay.events.len(), 316);
    assert_eq!(inventory.searches.len(), 124);
    assert_eq!(
        inventory
            .counts
            .iter()
            .map(|c| c.verifications)
            .sum::<u64>(),
        192
    );
    let terminal = &inventory.searches[56..];
    assert_eq!(terminal.len(), calls.len());
    assert!(terminal.iter().all(|s| s.program == 4));
    assert_eq!(terminal[0].role, "memory");
    assert_eq!(terminal[1].slot, Some((Family::Machine(128), 0)));
    assert_eq!(terminal[35].slot, Some((Family::Delegation(0x7c7), 0)));
    assert_eq!(
        terminal.iter().flat_map(|s| &s.prefixes).sum::<u64>(),
        8_389_037
    );
    check_widths(terminal).unwrap();
    // The synthetic prefix supplied no WHIR calls and used placeholder
    // lookup widths. It cannot pass the production schedule check.
    assert!(check_widths(&inventory.searches).is_err());
    assert!(check_widths(&terminal[..67]).is_err());
    let mut searches = inventory.searches;
    let terminal = &mut searches[56..];
    terminal.swap(2, 36);
    check_widths(terminal).unwrap_err(); // delegation before its lookup
    terminal.swap(2, 36);
    terminal.swap(2, 3);
    check_widths(terminal).unwrap_err(); // same totals, wrong order
    terminal.swap(2, 3);
    terminal[35..].rotate_right(1);
    check_widths(terminal).unwrap_err();
    terminal[35..].rotate_left(1);
    terminal[1..36].rotate_right(1);
    check_widths(terminal).unwrap(); // both lookups before either WHIR suffix
}

// Bound peak storage by dropping each terminal search before starting the
// next. These disjoint captures are a test of probe extraction only. The
// joined capture above remains responsible for the actual chain inventory.
fn terminal_packets(worker: &Worker, calls: &[(Seed, u64, u32)]) {
    use prover::transcript::pow::audit::{capture_probes, Observation};
    let mut total = 0u64;
    for (i, &(seed, winner, bits)) in calls.iter().enumerate() {
        let expected = usize::try_from(winner + 1).unwrap();
        let ((advanced, nonce), evidence) = capture_probes(2, expected, || match i {
            67 => Full::search_pow_for_memory(&seed, bits, worker, || Some(2)),
            _ => {
                let _role = if i == 0 || i == 34 {
                    lookup_scope()
                } else {
                    whir_scope()
                };
                Full::search_pow(&seed, bits, worker)
            }
        })
        .unwrap();
        assert_eq!(nonce, winner);
        let mut input = [0; 10];
        input[..8].copy_from_slice(&seed.0);
        let mut checked = 0;
        for obs in evidence.observations() {
            match obs {
                Observation::Probe {
                    start: 0,
                    packet: [0, lo, hi, word, passed],
                } => {
                    input[8] = *lo;
                    input[9] = *hi;
                    // Replay the ten-word preimage via the normal transcript,
                    // independently of the optimized work predicate.
                    let digest = Full::commit_initial(&input);
                    assert_eq!(digest.0[0], *word);
                    assert_eq!(*passed, u32::from(checked == winner));
                    checked += 1;
                }
                Observation::Digest { event: 0, words } => assert_eq!(*words, advanced.0),
                Observation::Start(0)
                | Observation::Poll { start: 0, .. }
                | Observation::Publish { start: 0, .. }
                | Observation::Complete(_)
                | Observation::Event(0 | 1) => {}
                _ => panic!("Unexpected packet in single-worker replay"),
            }
        }
        assert_eq!(checked, winner + 1);
        total += checked;
    }
    assert_eq!(total, 8_389_037);
}
