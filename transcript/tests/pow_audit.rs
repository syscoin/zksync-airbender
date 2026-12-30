#![cfg(feature = "pow_audit")]

use field::baby_bear::{base::BabyBearField, ext6::BabyBearExt6};
use field::{Field, FieldExtension, PrimeField};
use transcript::pow::audit::{
    capture, capture_checked, last_search, snapshot, AttemptError, Attempts, CaptureError, Counts,
    Event, MemoryAttempt, Quota, Search,
};
use transcript::pow::{lookup_scope, whir_scope};
use transcript::{Blake2sTranscript, Seed, Transcript, TranscriptState};
use worker::Worker;

type Full = Blake2sTranscript<false, BabyBearExt6>;

// Keep all observations in one test in its own integration-test process.
#[test]
fn counts_full_round_calls() {
    let seed = Seed([0, 1, 2, 3, 4, 5, 6, 7]);
    let (_, log) = capture(32, || {
        assert!(matches!(
            capture(0, || unreachable!()),
            Err(CaptureError::Busy)
        ));
        exercise_calls(seed);
    })
    .unwrap();
    for bits in 0..=32 {
        assert_eq!(log.counts[bits], snapshot(bits as u32));
    }
    let mut workers = 0;
    let mut rechecks = 0;
    let mut rejected = 0;
    for event in log.events {
        match event {
            Event::Search {
                seed: input,
                report,
            } => {
                assert!(input == seed);
                if report.bits == 2 {
                    assert_eq!(report.prefixes, [13]);
                    assert_eq!(report.passing_nonces, [Some(12)]);
                    workers += 1;
                }
            }
            Event::Verification {
                seed: input,
                nonce,
                bits,
            } => {
                assert!(input == seed);
                if (bits, nonce) == (5, 22) {
                    rechecks += 1;
                }
                if (bits, nonce) == (32, 0) {
                    rejected += 1;
                }
            }
        }
    }
    assert_eq!((workers, rechecks), (4, 3));
    assert_eq!(rejected, usize::from(cfg!(panic = "unwind")));

    let worker = Worker::new_with_num_threads(1);
    let other = Seed([42; 8]);
    let search = || Full::search_pow(&other, 0, &worker);
    assert!(matches!(capture(1, search), Err(CaptureError::Truncated)));
    #[cfg(panic = "unwind")]
    assert!(std::panic::catch_unwind(|| capture(1, || panic!("abort capture"))).is_err());
    let (_, next) = capture(2, search).unwrap();
    assert_eq!(next.counts[0].candidates, 1);
    assert_eq!(next.counts[0].verifications, 1);
    assert!(matches!(next.events.as_slice(), [
        Event::Verification { seed: a, nonce: 0, bits: 0 },
        Event::Search { seed: b, .. },
    ] if *a == other && *b == other));
    assert_eq!(next.checked_attempts(), Err(AttemptError::InvalidRole));
    checked_inventory(seed, &worker);
    check_output_gate(seed, &worker);
    terminal_archive(&worker);
    observe_packets(seed, &worker);
    native_reader(seed);
    detailed_reader(seed);
    verifier_occurrences(seed, &worker);
    observe_advances(seed, &worker);
}

// Replay only the final program's lookup and memory draws. The archive
// offsets are shared with cs_formal_verification/syscoin/archive_work.py.
fn terminal_archive(worker: &Worker) {
    let w: Vec<_> = include_bytes!("../../fixtures/native/erc20_320.le32")
        .chunks_exact(4)
        .map(|x| u32::from_le_bytes(x.try_into().unwrap()))
        .collect();
    assert_eq!(w.len(), 351_541);
    assert_eq!((&w[269..271], w[186145]), (&[1, 1][..], 1));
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
    let quota = Quota {
        lookups: 2,
        components: 2,
        programs: 1,
    };
    let before = [19, 5, 3].map(snapshot);
    let (nonces, attempts) = capture_checked(7, quota, || {
        let (advanced, nonce) = Full::search_pow_for_memory(&memory, 19, worker, || Some(2));
        let mut host = memory;
        let mut hasher = blake2s_u32::DelegatedBlake2sState::new();
        Full::verify_pow_using_hasher(&mut hasher, &mut host, nonce, 19);
        assert_eq!(host, advanced);
        let mut state = TranscriptState::<false>::from_hasher_and_seed(hasher, host);
        let words = state.iterator().skip(1).take(42).map(|x| x % 2_013_265_921);
        assert!(words.eq(header.iter().copied()));
        let _scope = lookup_scope();
        let draw = |seed, bits| {
            Full::draw_random_field_elements_with_pow(
                seed,
                bits,
                &mut [BabyBearExt6::ZERO; 2],
                worker,
            )
            .1
        };
        (nonce, draw(&unified, 5), draw(&blake, 3))
    })
    .unwrap();
    assert_eq!(nonces, (327_954, 15, 0));
    let recorded = |i: usize| u64::from(w[i]) | (u64::from(w[i + 1]) << 32);
    assert_eq!(
        nonces,
        (recorded(w.len() - 66), recorded(657), recorded(186530))
    );
    assert_eq!((attempts.lookups, attempts.whir), (2, 0));
    assert_eq!(
        attempts.memory,
        [MemoryAttempt {
            components: 2,
            workers: 1
        }]
    );
    for (prior, (bits, probes, checks)) in
        before
            .into_iter()
            .zip([(19, 327955, 2), (5, 16, 1), (3, 1, 1)])
    {
        let after = snapshot(bits);
        assert_eq!(after.candidates - prior.candidates, probes);
        assert_eq!(after.passing_candidates - prior.passing_candidates, 1);
        assert_eq!(after.verifications - prior.verifications, checks);
    }
}

fn check_output_gate(seed: Seed, worker: &Worker) {
    let quota = Quota {
        lookups: 54,
        components: 54,
        programs: 5,
    };
    let repeat = |n| {
        capture_checked(112, quota, || {
            let _scope = lookup_scope();
            for _ in 0..n {
                Full::search_pow(&seed, 0, worker);
            }
            n
        })
    };
    let (value, mut attempts) = repeat(54).unwrap();
    assert_eq!((value, attempts.lookups), (54, 54));
    assert_eq!(repeat(55), Err(AttemptError::OverBudget));
    assert_eq!(
        capture_checked(0, quota, || Full::search_pow(&seed, 0, worker).1),
        Err(AttemptError::Capture(CaptureError::Truncated))
    );

    // Synthetic boundary data. Repeated launches consume separate places.
    let memory = |components| MemoryAttempt {
        components,
        workers: Worker::MAX_WORKER_SIZE,
    };
    attempts.memory = [48, 1, 1, 2, 2].map(memory).into();
    assert!(quota.fits(&attempts));
    attempts.memory[0] = memory(49);
    assert!(!quota.fits(&attempts));
    attempts.memory[0] = memory(47);
    attempts.memory.push(memory(1));
    assert!(!quota.fits(&attempts));
    assert!(!quota.fits(&Attempts {
        memory: vec![memory(1), memory(usize::MAX)],
        ..Attempts::default()
    }));
}

fn checked_inventory(seed: Seed, worker: &Worker) {
    use AttemptError::*;

    // The component count is lazy, including when the audit feature is built.
    Full::search_pow_for_memory(&seed, 0, worker, || unreachable!());
    let other = Seed([42; 8]);
    let (_, log) = capture(40, || {
        std::thread::scope(|scope| {
            for _ in 0..4 {
                scope.spawn(|| {
                    let _lookup = lookup_scope();
                    for _ in 0..2 {
                        let (_, nonce) = Full::search_pow(&seed, 5, worker);
                        let mut replay = seed;
                        Full::verify_pow(&mut replay, nonce, 5);
                    }
                });
            }
        });
        let _lookup = lookup_scope();
        {
            let _whir = whir_scope();
            Full::search_pow(&other, 0, worker);
        }
        Full::search_pow(&seed, 5, worker);
        #[cfg(panic = "unwind")]
        assert!(std::panic::catch_unwind(|| {
            // Rejected but issued: the first candidate failed.
            let mut replay = seed;
            Full::verify_pow(&mut replay, 0, 5);
        })
        .is_err());
    })
    .unwrap();
    let attempts = log.checked_attempts().unwrap();
    assert_eq!((attempts.lookups, attempts.whir), (9, 1));
    assert!(attempts.memory.is_empty());

    let parallel = Worker::new_with_num_threads(2);
    let memory = |count| {
        capture(2, || {
            Full::search_pow_for_memory(&seed, 19, &parallel, || count)
        })
        .unwrap()
        .1
        .checked_attempts()
    };
    assert_eq!(
        memory(Some(7)).unwrap().memory,
        [MemoryAttempt {
            components: 7,
            workers: 2
        }]
    );
    assert_eq!(memory(None), Err(InvalidRole));
    assert_eq!(memory(Some(usize::MAX)), Err(Overflow));
    let (_, log) = capture(2, || {
        Full::search_pow_for_memory(&seed, 5, worker, || Some(1))
    })
    .unwrap();
    assert_eq!(log.checked_attempts(), Err(InvalidRole));

    // A successful verification at another width is a separate check.
    let (_, log) = capture(3, || {
        let _lookup = lookup_scope();
        let (_, nonce) = Full::search_pow(&seed, 5, worker);
        let mut replay = seed;
        Full::verify_pow(&mut replay, nonce, 0);
    })
    .unwrap();
    assert_eq!(log.checked_attempts(), Err(UnmatchedVerification));

    let lookup = || {
        let _guard = lookup_scope();
        Full::search_pow(&seed, 0, worker);
    };
    for (input, nonce, before) in [(seed, 1, false), (other, 0, false), (seed, 0, true)] {
        let (_, log) = capture(3, || {
            if !before {
                lookup();
            }
            let mut replay = input;
            Full::verify_pow(&mut replay, nonce, 0);
            if before {
                lookup();
            }
        })
        .unwrap();
        assert_eq!(log.checked_attempts(), Err(UnmatchedVerification));
    }
    for whir in [true, false] {
        let (_, log) = capture(4, || {
            lookup();
            let _work = if whir { whir_scope() } else { lookup_scope() };
            Full::search_pow(&seed, if whir { 0 } else { 5 }, worker);
        })
        .unwrap();
        assert_eq!(log.checked_attempts(), Err(ConflictingKey));
    }
    let mut oversized = Worker::new_with_num_threads(1);
    oversized.num_cores = Worker::MAX_WORKER_SIZE + 1;
    let (_, log) = capture(2, || {
        let _guard = lookup_scope();
        Full::search_pow(&seed, 0, &oversized)
    })
    .unwrap();
    assert_eq!(log.checked_attempts(), Err(InvalidWorkers));
    #[cfg(panic = "unwind")]
    {
        let (_, log) = capture(2, || {
            assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                Full::search_pow_for_memory(&seed, 19, worker, || panic!("aborted before search"))
            }))
            .is_err());
            lookup();
        })
        .unwrap();
        assert_eq!(log.checked_attempts(), Err(Incomplete));
        let (_, log) = capture(3, || {
            lookup();
            assert!(std::panic::catch_unwind(|| {
                let mut replay = seed;
                Full::verify_pow(&mut replay, 0, 32);
            })
            .is_err());
        })
        .unwrap();
        assert_eq!(log.checked_attempts(), Err(UnmatchedVerification));
    }
}

fn exercise_calls(seed: Seed) {
    let worker = Worker::new_with_num_threads(1);
    assert_eq!(last_search(), None);
    for bits in 0..=32 {
        assert_eq!(Full::pow_threshold(bits).leading_zeros(), bits);
        assert_eq!(snapshot(bits), Counts::default());
    }

    // BLAKE2s-256 over the eight seed words and LE u64 nonce. One worker
    // makes the 19-bit parallel search's issued sequence deterministic.
    for (bits, expected) in [(0, 0), (5, 22), (9, 113), (19, 587_200)] {
        let before = snapshot(bits);
        let (advanced, nonce) = Full::search_pow(&seed, bits, &worker);
        assert_eq!(nonce, expected);
        let search = last_search().unwrap();
        assert_eq!(search.bits, bits);
        assert_eq!(search.winner, expected);
        assert_eq!(search.prefixes, [expected + 1]);
        assert_eq!(search.passing_nonces, [Some(expected)]);
        assert_eq!(
            snapshot(bits).candidates - before.candidates,
            search.prefixes.iter().sum::<u64>()
        );
        assert_eq!(snapshot(bits).verifications, 1);

        if bits == 19 {
            // The CPU prover rechecks the winner when deriving the seven
            // memory challenges. Exercise that path before verifier replay.
            let mut host = seed;
            let mut hasher = blake2s_u32::DelegatedBlake2sState::new();
            Full::verify_pow_using_hasher(&mut hasher, &mut host, nonce, bits);
            assert_eq!(host, advanced);
            let mut state = TranscriptState::<false>::from_hasher_and_seed(hasher, host);
            let raw: Vec<_> = state.iterator().skip(1).take(42).collect();
            // Independent hashlib.blake2s chain, excluding the work word.
            assert_eq!(raw, MEMORY_VECTOR);
            assert_eq!(snapshot(bits).verifications, 2);
        }
        let mut replay = seed;
        Full::verify_pow(&mut replay, nonce, bits);
        assert_eq!(replay, advanced);
        assert_eq!(snapshot(bits).candidates, expected + 1);
        assert_eq!(snapshot(bits).passing_candidates, 1);
        assert_eq!(snapshot(bits).verifications, if bits == 19 { 3 } else { 2 });
        assert_eq!(last_search(), Some(search));
    }

    // Repeat the 5-bit key through the multi-chunk lookup draw itself.
    // Physical visits accumulate even when the logical keys are identical.
    let mut points = [BabyBearExt6::ZERO; 2];
    let (_, nonce) = Full::draw_random_field_elements_with_pow(&seed, 5, &mut points, &worker);
    assert_eq!(nonce, 22);
    let coeffs = points
        .into_iter()
        .flat_map(<BabyBearExt6 as FieldExtension<BabyBearField>>::into_coeffs)
        .map(|c| c.as_u32_raw_repr_reduced())
        .collect::<Vec<_>>();
    assert_eq!(coeffs, LOOKUP_VECTOR);
    assert_eq!(snapshot(5).candidates, 46);
    assert_eq!(snapshot(5).passing_candidates, 2);
    assert_eq!(snapshot(5).verifications, 3);

    let prior = last_search();
    let _ = Blake2sTranscript::<true>::search_pow(&seed, 3, &worker);
    assert_eq!(snapshot(3), Counts::default());

    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| {
                assert_eq!(last_search(), None);
                assert_eq!(Full::search_pow(&seed, 2, &worker).1, 12);
                assert_eq!(
                    last_search(),
                    Some(Search {
                        bits: 2,
                        prefixes: vec![13],
                        passing_nonces: vec![Some(12)],
                        winner: 12,
                    })
                );
            });
        }
    });
    assert_eq!(last_search(), prior);
    assert_eq!(snapshot(2).candidates, 4 * 13);
    assert_eq!(snapshot(2).passing_candidates, 4);
    assert_eq!(snapshot(2).verifications, 4);

    // At 17 bits each worker stops on its own first match or between
    // 65,536-candidate chunks. The other worker can also finish a match.
    let before = snapshot(17);
    let (_, winner) = Full::search_pow(&seed, 17, &Worker::new_with_num_threads(2));
    let search = last_search().unwrap();
    assert_eq!(search.bits, 17);
    assert_eq!(search.winner, winner);
    assert_eq!(search.prefixes.len(), 2);
    assert_eq!(
        snapshot(17).candidates - before.candidates,
        search.prefixes.iter().sum::<u64>()
    );
    let winning_worker = match winner {
        587_200 => 0,
        332_182 => 1,
        _ => panic!("unexpected parallel winner"),
    };
    let limits = [325_057, 135_575];
    assert_eq!(search.prefixes[winning_worker], limits[winning_worker]);
    let other = search.prefixes[1 - winning_worker];
    let limit = limits[1 - winning_worker];
    assert!(other == limit || (other < limit && other.is_multiple_of(65_536)));
    let expected = [
        (search.prefixes[0] == limits[0]).then_some(587_200),
        (search.prefixes[1] == limits[1]).then_some(332_182),
    ];
    assert_eq!(search.passing_nonces, expected);
    assert_eq!(
        snapshot(17).passing_candidates - before.passing_candidates,
        expected.iter().flatten().count() as u64
    );
    #[cfg(feature = "deterministic_pow")]
    {
        assert_eq!(winner, 332_182);
        assert!(search.prefixes[0] >= 3 * 65_536);
    }
    assert_eq!(snapshot(17).verifications, 1);

    // Queue worker 0 on the sole pool thread while worker 1 runs inline.
    // With deterministic_pow, worker 0 then replaces worker 1's match.
    // First matches and prefix lengths use the same hashlib vector as above.
    let queued = Worker {
        pool: Worker::new_with_num_threads(1).pool,
        num_cores: 2,
    };
    let before = snapshot(19);
    let (winner, search) = queued.pool.install(|| {
        let (_, winner) = Full::search_pow(&seed, 19, &queued);
        (winner, last_search().unwrap())
    });
    let after = snapshot(19);
    assert_eq!(search.winner, winner);
    #[cfg(feature = "deterministic_pow")]
    {
        assert_eq!(winner, 587_200);
        assert_eq!(search.prefixes, [325_057, 291_296]);
        assert_eq!(search.passing_nonces, [Some(587_200), Some(618_975)]);
        assert_eq!(after.passing_candidates - before.passing_candidates, 2);
    }
    #[cfg(not(feature = "deterministic_pow"))]
    {
        assert_eq!(winner, 618_975);
        assert_eq!(search.prefixes, [0, 291_296]);
        assert_eq!(search.passing_nonces, [None, Some(618_975)]);
        assert_eq!(after.passing_candidates - before.passing_candidates, 1);
    }
    assert_eq!(
        after.candidates - before.candidates,
        search.prefixes.iter().sum::<u64>()
    );
    assert_eq!(after.verifications - before.verifications, 1);

    #[cfg(panic = "unwind")]
    {
        let rejected = std::panic::catch_unwind(|| {
            let mut replay = seed;
            Full::verify_pow(&mut replay, 0, 32);
        });
        assert!(rejected.is_err());
        assert_eq!(snapshot(32).passing_candidates, 0);
        assert_eq!(snapshot(32).verifications, 1);
    }
}

const LOOKUP_VECTOR: [u32; 12] = [
    0x0c9929a3, 0x3488fb09, 0x7198c87d, 0x61cf9942, 0x5a8ec7cf, 0x71328bf9, 0x17062008, 0x5aaff3b9,
    0x66d5a295, 0x008119fc, 0x01646076, 0x033aee62,
];

const MEMORY_VECTOR: [u32; 42] = [
    0xbc499412, 0xf22c5624, 0xad015499, 0xceaf9c60, 0x6f873779, 0x7c813d84, 0x5dac0b79, 0x86e0a065,
    0x48ec7dc1, 0x05635f4b, 0x1739c412, 0x6eb6bf80, 0x2bd7d5f2, 0x8009c8c5, 0x824c3e90, 0x01664a3b,
    0x7dc0aadc, 0x856ebc8e, 0xe9d28e68, 0x6894e209, 0xc09ed50a, 0x6cac6f01, 0x5c6e2934, 0x0b152780,
    0x8d9fe2af, 0xee3d671c, 0x74e6e064, 0x3a5b798e, 0x852edd47, 0x5b09da4e, 0x2e564843, 0x73613254,
    0xa0b939be, 0x00de8c2c, 0x3502ec56, 0x66352961, 0xe17d7545, 0x1828a187, 0xb180902c, 0xc54cc7aa,
    0x10f24df4, 0xfeb9c948,
];

fn observe_packets(seed: Seed, worker: &Worker) {
    use transcript::pow::audit::{capture_probes, Observation::*};
    let search = || {
        let _scope = lookup_scope();
        Full::search_pow(&seed, 9, worker)
    };
    assert!(matches!(
        capture_probes(2, 113, search),
        Err(AttemptError::Capture(CaptureError::Truncated))
    ));
    // Two identical launches must remain separate. A rejected check of a
    // previously issued candidate still contributes its pre-assertion digest.
    let before: [Counts; 33] = std::array::from_fn(|i| snapshot(i as u32));
    let ((advanced, nonce), trace) = capture_probes(5, 228, || {
        let first = search();
        #[cfg(panic = "unwind")]
        assert!(std::panic::catch_unwind(|| Full::verify_pow(&mut { seed }, 0, 9)).is_err());
        assert_eq!(first, search());
        first
    })
    .unwrap();
    // Post-capture replay must leave the search and verifier counters alone.
    for (bits, prior) in before.into_iter().enumerate() {
        let after = snapshot(bits as u32);
        assert_eq!(
            trace.log().counts[bits],
            Counts {
                candidates: after.candidates - prior.candidates,
                passing_candidates: after.passing_candidates - prior.passing_candidates,
                verifications: after.verifications - prior.verifications,
            }
        );
    }
    assert_eq!(nonce, 113);
    let starts = trace.start_rows().unwrap();
    assert_eq!(starts.len(), 2);
    for (i, row) in starts.iter().enumerate() {
        assert_eq!(row[0], i as u32);
        assert_eq!(row[1..9], seed.0);
        let event = i as u32 * (2 + u32::from(cfg!(panic = "unwind")));
        assert_eq!(row[9..], [9, worker.num_cores as u32, event, event + 1]);
    }
    let mut events = Vec::new();
    let mut observations = Vec::new();
    trace.write_records(&mut events, &mut observations).unwrap();
    let mut full = [0; 47];
    assert_eq!(
        trace
            .write_records(&mut full.as_mut_slice(), &mut std::io::sink())
            .unwrap_err()
            .kind(),
        std::io::ErrorKind::WriteZero
    );
    assert!(trace
        .write_records(&mut std::io::sink(), &mut full.as_mut_slice())
        .is_err());

    let mut stream = observations
        .as_chunks::<4>()
        .0
        .iter()
        .map(|x| u32::from_le_bytes(*x));
    let mut probes = Vec::new();
    for (index, obs) in trace.observations().iter().enumerate() {
        let mut take = || stream.next().unwrap();
        match *obs {
            Start(id) => assert_eq!([take(), take()], [0, id as u32]),
            Poll {
                start,
                worker,
                base,
                observed,
            }
            | Publish {
                start,
                worker,
                nonce: base,
                previous: observed,
            } => {
                let tag = if matches!(obs, Poll { .. }) { 1 } else { 2 };
                assert_eq!([take(), take(), take()], [tag, start as u32, worker as u32]);
                assert_eq!((take() as u64) | ((take() as u64) << 32), base);
                assert_eq!((take() as u64) | ((take() as u64) << 32), observed);
            }
            Probe { start, packet } => {
                assert_eq!([take(), take()], [3, start as u32]);
                assert_eq!(std::array::from_fn(|_| take()), packet);
                probes.push(index);
            }
            Complete(ticket) => {
                assert_eq!([take(), take(), take()], [4, ticket as u32, 0]);
                let pos = probes.iter().position(|t| *t == ticket).unwrap();
                probes.swap_remove(pos);
            }
            Event(id) => assert_eq!([take(), take()], [5, id as u32]),
            Digest { event, words } => {
                assert_eq!([take(), take()], [6, event as u32]);
                assert_eq!(std::array::from_fn(|_| take()), words);
            }
        }
    }
    assert!(probes.is_empty() && stream.next().is_none());
    assert_eq!(observations.len() % 4, 0);
    let mut stream = events
        .as_chunks::<4>()
        .0
        .iter()
        .map(|x| u32::from_le_bytes(*x));
    for event in &trace.log().events {
        let mut take = || stream.next().unwrap();
        let tag = take();
        assert_eq!(std::array::from_fn(|_| take()), seed.0);
        match event {
            transcript::pow::audit::Event::Verification { nonce, bits, .. } => {
                assert_eq!(tag, 0);
                assert_eq!((take() as u64) | ((take() as u64) << 32), *nonce);
                assert_eq!(take(), *bits);
            }
            transcript::pow::audit::Event::Search { report, .. } => {
                assert_eq!([tag, take()], [1, report.bits]);
                assert_eq!((take() as u64) | ((take() as u64) << 32), report.winner);
                assert_eq!(take() as usize, report.prefixes.len());
                for (i, &n) in report.prefixes.iter().enumerate() {
                    assert_eq!((take() as u64) | ((take() as u64) << 32), n);
                    let pass = report.passing_nonces[i];
                    assert_eq!(take(), u32::from(pass.is_some()));
                    assert_eq!(
                        (take() as u64) | ((take() as u64) << 32),
                        pass.unwrap_or_default()
                    );
                }
            }
        }
    }
    assert!(stream.next().is_none());
    assert_eq!(events.len() % 4, 0);
    if let Some(dir) = std::env::var_os("FF09_TEST_PACKET_EXPORT") {
        let dir = std::path::PathBuf::from(dir);
        std::fs::create_dir(&dir).unwrap();
        let ids: Vec<u8> = starts
            .iter()
            .flatten()
            .flat_map(|w| w.to_le_bytes())
            .collect();
        std::fs::write(dir.join("starts.bin"), ids).unwrap();
        std::fs::write(dir.join("events.bin"), events).unwrap();
        std::fs::write(dir.join("observations.bin"), observations).unwrap();
    }
    let mut seen = [0, 0];
    let mut checks = 0;
    for (index, obs) in trace.observations().iter().enumerate() {
        assert_eq!(
            trace.verification(index).is_some(),
            matches!(obs, Digest { .. })
        );
        match *obs {
            Probe {
                start,
                packet: [lane, lo, hi, word, flag],
            } => {
                let (shared, report) = trace.search(start).unwrap();
                assert_eq!(shared, &seed);
                assert_eq!(report.prefixes, [114]);
                assert_eq!((lane, lo, hi), (0, seen[start], 0));
                assert_eq!(flag, u32::from(lo == 113));
                if flag == 1 {
                    assert_eq!(word, advanced.0[0]);
                }
                seen[start] += 1;
            }
            Digest { event, words } => {
                let transcript::pow::audit::Event::Verification { nonce, .. } =
                    trace.log().events[event]
                else {
                    panic!("Digest must refer to a verification");
                };
                let data = trace.verification(index).unwrap();
                assert_eq!(data[..8], seed.0);
                assert_eq!(data[8..11], [nonce as u32, (nonce >> 32) as u32, 9]);
                assert_eq!(data[11..], words);
                if nonce == 0 {
                    assert!(words[0] > u32::MAX >> 9);
                } else {
                    assert_eq!(words, advanced.0);
                }
                checks += 1;
            }
            _ => {}
        }
    }
    assert_eq!(seen, [114, 114]);
    assert_eq!(checks, 2 + usize::from(cfg!(panic = "unwind")));
}

fn native_reader(seed: Seed) {
    use transcript::pow::audit::{capture_reader, Read};
    let draw = move || {
        let mut s = TranscriptState::<false>::new(seed);
        let mut raw = [0; 16];
        s.draw_raw(&mut raw);
        raw
    };
    let (raw, data) = capture_reader(2, || {
        assert!(matches!(
            capture_reader(1, || unreachable!()),
            Err(CaptureError::Busy)
        ));
        std::thread::spawn(draw).join().unwrap()
    })
    .unwrap();
    assert!(matches!(data.as_slice(), [
        Read::Raw {block:0,count:2,words:a},Read::Raw {block:1,count:2,words:b}
    ] if *a == raw[..8] && *b == raw[8..]));
    assert!(matches!(
        capture_reader(1, draw),
        Err(CaptureError::Truncated)
    ));
    assert!(matches!(
        capture_reader(4, || {
            draw();
            std::thread::spawn(draw).join().unwrap()
        }),
        Err(CaptureError::Busy)
    ));
    assert!(std::panic::catch_unwind(|| capture_reader(1, || panic!("aborted"))).is_err());
    let (got, reads) = capture_reader(9, || {
        TranscriptState::<true>::new(seed).draw_raw(&mut [0; 8]);
        TranscriptState::<false>::new(seed)
            .iterator()
            .take(9)
            .collect::<Vec<_>>()
    })
    .unwrap();
    assert_eq!(got, raw[..9]);
    assert_eq!(reads.len(), 9);
    for (i, r) in reads.iter().enumerate() {
        assert!(matches!(r,Read::Next {offset,words} if *offset==i%8 && words[*offset]==raw[i]));
    }
    let (result, reads) = capture_reader(1, || {
        std::panic::catch_unwind(|| {
            Full::verify_pow(&mut { seed }, 0, 32);
        })
    })
    .unwrap();
    assert!(result.is_err());
    assert!(
        matches!(reads.as_slice(), [Read::Verify {seed:input,nonce:0,bits:32,digest}]
        if *input==seed.0 && digest[0]>0)
    );
}

// Isolate the suffix comparison. These synthetic boundary markers do
// not represent a complete chain and cannot pass the inventory check.
fn verifier_occurrences(seed: Seed, worker: &Worker) {
    use transcript::pow::audit::{capture_probes, capture_reader, Read};
    use transcript::pow::chain::{self, Proof};
    let (mut reads, trace) = capture_probes(7, 115, || {
        let other = Seed([42; 8]);
        let (a, b) = {
            let _scope = lookup_scope();
            (
                Full::search_pow(&seed, 9, worker).1,
                Full::search_pow(&other, 0, worker).1,
            )
        };
        chain::finish(|| Proof {
            memory: 0,
            lookups: vec![],
            inherited: None,
        });
        let (_, reads) = capture_reader(4, || {
            std::thread::spawn(move || {
                Full::verify_pow(&mut { seed }, a, 9);
                TranscriptState::<false>::new(seed).draw_raw(&mut [0; 8]);
                Full::verify_pow(&mut { other }, b, 0);
                Full::verify_pow(&mut { seed }, a, 9);
            })
            .join()
            .unwrap();
        })
        .unwrap();
        chain::verified(1, 2);
        reads
    })
    .unwrap();
    assert_eq!(reads.len(), 4);
    trace.check_verifier_work(&reads).unwrap();
    assert!(trace.check_verifier_work(&reads[1..]).is_err());
    assert!(trace.check_verifier_work(&reads[..3]).is_err());
    reads.swap(0, 2);
    assert!(trace.check_verifier_work(&reads).is_err());
    reads.swap(0, 2);
    let Read::Verify { digest, .. } = &mut reads[3] else {
        panic!()
    };
    digest[7] ^= 1;
    assert!(trace.check_verifier_work(&reads).is_err());
    reads.push(Read::Verify {
        seed: seed.0,
        nonce: 113,
        bits: 9,
        digest: [0; 8],
    });
    assert!(trace.check_verifier_work(&reads).is_err());
}

// Interleave the two output streams so anchors cannot be derived just
// from the number of commitment records. Padding is never a message word.
fn detailed_reader(seed: Seed) {
    use transcript::pow::audit::{capture_transcript, CaptureError};
    use transcript::CommitBuf;
    let exercise = || {
        let mut t = TranscriptState::<false>::new(seed);
        let mut buf = CommitBuf::<32, false>::new();
        for i in 0..17 {
            buf.data_write(i, i as u32 + 1);
        }
        t.draw_raw(&mut [0; 8]);
        t.commit(&mut buf, 17);
        let digest = *t.draw_digest();
        t.advance();
        let after = t.seed.0;
        t.draw_raw(&mut [0; 8]);
        let _ = t.draw_digest();
        (digest, after)
    };
    let ((digest, after), reads, log) = capture_transcript(2, 69, exercise).unwrap();
    assert_eq!(reads.len(), 2);
    let mut expected = vec![0, 1, 17];
    expected.extend(seed.0);
    expected.extend(1..=17);
    expected.extend([1, 1, 0]);
    expected.extend(digest);
    expected.extend([2, 1, 8]);
    expected.extend(digest);
    expected.extend(after);
    expected.extend([1, 2, 0]);
    expected.extend(after);
    assert_eq!(log.words(), expected);
    assert!(matches!(
        capture_transcript(2, 68, exercise),
        Err(CaptureError::Truncated)
    ));
    assert!(matches!(
        capture_transcript(1, 69, exercise),
        Err(CaptureError::Truncated)
    ));
    assert!(matches!(
        capture_transcript(2, 69, || {
            let _ = TranscriptState::<false>::new(seed).draw_digest();
            std::thread::spawn(move || {
                let _ = TranscriptState::<false>::new(seed).draw_digest();
            })
            .join()
            .unwrap();
        }),
        Err(CaptureError::Busy)
    ));
    let (_, reads, log) = capture_transcript(0, 0, || {
        let _ = TranscriptState::<true>::new(seed).draw_digest();
    })
    .unwrap();
    assert!(reads.is_empty() && log.words().is_empty());
}

fn observe_advances(seed: Seed, worker: &Worker) {
    use transcript::pow::audit::capture_advances;
    let draw = || {
        let mut value = seed;
        Full::draw_randomness(&mut value, &mut [0; 16]);
        value
    };
    assert!(matches!(
        capture_advances(2, 1, 0, draw),
        Err(AttemptError::Capture(CaptureError::Truncated))
    ));
    assert!(matches!(
        capture_advances(2, 1, 1, || std::thread::scope(|s| s
            .spawn(draw)
            .join()
            .unwrap())),
        Err(AttemptError::Capture(CaptureError::Truncated))
    ));
    let (winner, probes, rows) = capture_advances(2, 1, 3, || {
        assert!(matches!(
            capture_advances(2, 1, 1, draw),
            Err(AttemptError::Capture(CaptureError::Busy))
        ));
        Full::draw_randomness(&mut { seed }, &mut [0; 8]);
        Blake2sTranscript::<true>::draw_randomness(&mut { seed }, &mut [0; 16]);
        draw();
        let _scope = lookup_scope();
        let (winner, _) = Full::search_pow(&seed, 0, worker);
        Full::draw_randomness(&mut { winner }, &mut [0; 24]);
        winner
    })
    .unwrap();
    let cursor = probes.observations().len();
    assert_ne!(cursor, 0);
    assert_eq!(rows.len(), 3);
    let second = Full::commit_initial(&winner.0);
    for ((tick, key), row) in [(0, seed), (cursor, winner), (cursor, second)]
        .into_iter()
        .zip(rows)
    {
        assert_eq!(row[0] as usize, tick);
        assert_eq!(row[1..9], key.0);
        assert_eq!(row[9..], Full::commit_initial(&key.0).0);
    }
}
