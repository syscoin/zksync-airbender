use super::*;
use worker::Worker;

const BLAKE2S_NO_RESULT: u64 = u64::MAX;
const BLAKE2S_ROUNDS_PER_INVOCAITON: usize = 1 << 16u32;

/// Process-wide counts of full-round CPU BLAKE2s PoW calls. A width can be
/// shared by several protocols. Counts include repeats and do not establish
/// key freshness, test identity or a bound on other executions.
#[cfg(feature = "pow_audit")]
pub mod audit {
    use super::Seed;
    use std::cell::RefCell;
    use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
    use std::sync::Mutex;

    static CANDIDATES: [AtomicU64; 33] = [const { AtomicU64::new(0) }; 33];
    static PASSING_CANDIDATES: [AtomicU64; 33] = [const { AtomicU64::new(0) }; 33];
    static VERIFICATIONS: [AtomicU64; 33] = [const { AtomicU64::new(0) }; 33];

    #[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
    pub struct Counts {
        /// Every predicate evaluation, including failed and losing candidates.
        pub candidates: u64,
        /// Subset passing the predicate, including discarded worker matches.
        pub passing_candidates: u64,
        /// Includes search finalization, verifier replays and rejected checks.
        pub verifications: u64,
    }

    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct Search {
        pub bits: u32,
        /// NativeWorkSchedule prefix lengths in worker order. Serial search
        /// has one entry. An unstarted worker contributes zero.
        pub prefixes: Vec<u64>,
        /// First match per worker, in prefix order. A worker stops on its
        /// first match even if another worker gets the final result.
        pub passing_nonces: Vec<Option<u64>>,
        /// If exhausted, u64::MAX is a separate finalization request.
        pub winner: u64,
    }

    /// Only explicit captures retain inputs. Seed-bearing types
    /// deliberately omit Debug. Verification precedes its search report.
    pub enum Event {
        Search { seed: Seed, report: Search },
        Verification { seed: Seed, nonce: u64, bits: u32 },
    }

    pub struct Capture {
        pub events: Vec<Event>,
        /// Counter deltas indexed by work width, checked against the events.
        pub counts: [Counts; 33],
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum CaptureError {
        Busy,
        Truncated,
        CountMismatch,
    }

    struct Pending {
        events: Vec<Event>,
        limit: usize,
        truncated: bool,
    }

    static ACTIVE: Mutex<Option<Pending>> = Mutex::new(None);

    fn push(event: impl FnOnce() -> Event) {
        if let Some(log) = ACTIVE.lock().unwrap().as_mut() {
            if log.events.len() == log.limit {
                log.truncated = true;
            } else {
                log.events.push(event());
            }
        }
    }

    struct Reset;

    impl Drop for Reset {
        fn drop(&mut self) {
            ACTIVE.lock().unwrap().take();
        }
    }

    /// Run in an isolated process. Start with no outstanding work and join
    /// all caller threads before returning. All full-round callers share this
    /// log. Each verification and completed search consumes one event.
    /// Recording order can differ from candidate issue order. A nested capture
    /// returns Busy without running its closure. Errors discard the log.
    pub fn capture<T>(
        max_events: usize,
        run: impl FnOnce() -> T,
    ) -> Result<(T, Capture), CaptureError> {
        let snapshots = || std::array::from_fn(|i| snapshot(i as u32));
        let mut slot = ACTIVE.lock().unwrap();
        if slot.is_some() {
            return Err(CaptureError::Busy);
        }
        let before = snapshots();
        *slot = Some(Pending {
            events: Vec::new(),
            limit: max_events,
            truncated: false,
        });
        drop(slot);
        let _reset = Reset;
        let value = run();
        let mut slot = ACTIVE.lock().unwrap();
        let log = slot.as_mut().unwrap();
        if log.truncated {
            return Err(CaptureError::Truncated);
        }
        let events = std::mem::take(&mut log.events);
        let counts = reconcile(&events, before, snapshots())?;
        Ok((value, Capture { events, counts }))
    }

    fn reconcile(
        events: &[Event],
        before: [Counts; 33],
        after: [Counts; 33],
    ) -> Result<[Counts; 33], CaptureError> {
        use CaptureError::CountMismatch;
        let mut counts = [Counts::default(); 33];
        for event in events {
            match event {
                Event::Search { report, .. } => {
                    if report.prefixes.len() != report.passing_nonces.len() {
                        return Err(CountMismatch);
                    }
                    let c = &mut counts[report.bits as usize];
                    for n in &report.prefixes {
                        c.candidates = c.candidates.checked_add(*n).ok_or(CountMismatch)?;
                    }
                    c.passing_candidates += report.passing_nonces.iter().flatten().count() as u64;
                }
                Event::Verification { bits, .. } => counts[*bits as usize].verifications += 1,
            }
        }
        for ((start, end), c) in before.iter().zip(after).zip(counts) {
            if end.candidates.checked_sub(start.candidates) != Some(c.candidates)
                || end.passing_candidates.checked_sub(start.passing_candidates)
                    != Some(c.passing_candidates)
                || end.verifications.checked_sub(start.verifications) != Some(c.verifications)
            {
                return Err(CountMismatch);
            }
        }
        Ok(counts)
    }

    thread_local! {
        static LAST_SEARCH: RefCell<Option<Search>> = const { RefCell::new(None) };
    }

    /// Read on the calling thread after search_pow returns. Only the latest
    /// completed full-round search is retained. Verification calls, aborted
    /// searches and work on other caller threads do not replace this record.
    pub fn last_search() -> Option<Search> {
        LAST_SEARCH.with_borrow(Clone::clone)
    }

    pub(super) fn record(
        seed: &Seed,
        bits: u32,
        prefixes: Vec<u64>,
        passing_nonces: Vec<Option<u64>>,
        winner: u64,
    ) {
        let report = Search {
            bits,
            prefixes,
            passing_nonces,
            winner,
        };
        push(|| Event::Search {
            seed: *seed,
            report: report.clone(),
        });
        LAST_SEARCH.set(Some(report));
    }

    /// Read cumulative counts for a work width in 0..=32. Take snapshots in
    /// an isolated process after joining all workers. Counters are read separately.
    pub fn snapshot(pow_bits: u32) -> Counts {
        Counts {
            candidates: CANDIDATES[pow_bits as usize].load(Relaxed),
            passing_candidates: PASSING_CANDIDATES[pow_bits as usize].load(Relaxed),
            verifications: VERIFICATIONS[pow_bits as usize].load(Relaxed),
        }
    }

    fn increment(counter: &AtomicU64) {
        counter
            .try_update(Relaxed, Relaxed, |n| n.checked_add(1))
            .expect("PoW audit counter overflow");
    }

    pub(super) fn candidate(pow_bits: u32) {
        increment(&CANDIDATES[pow_bits as usize]);
    }

    pub(super) fn passing_candidate(pow_bits: u32) {
        increment(&PASSING_CANDIDATES[pow_bits as usize]);
    }

    pub(crate) fn verification<const REDUCED_ROUNDS: bool>(pow_bits: u32, seed: &Seed, nonce: u64) {
        if !REDUCED_ROUNDS {
            increment(&VERIFICATIONS[pow_bits as usize]);
            push(|| Event::Verification {
                seed: *seed,
                nonce,
                bits: pow_bits,
            });
        }
    }

    #[test]
    fn rejects_unreported_work() {
        let before = [Counts::default(); 33];
        for (candidates, passing_candidates, verifications) in [(1, 0, 0), (0, 1, 0), (0, 0, 1)] {
            let mut after = before;
            after[19] = Counts {
                candidates,
                passing_candidates,
                verifications,
            };
            assert_eq!(
                reconcile(&[], before, after),
                Err(CaptureError::CountMismatch)
            );
        }
    }

    #[test]
    #[should_panic(expected = "PoW audit counter overflow")]
    fn rejects_overflow() {
        increment(&AtomicU64::new(u64::MAX));
    }
}

impl<const REDUCED_ROUNDS: bool, E> Blake2sTranscript<REDUCED_ROUNDS, E> {
    pub fn search_pow(seed: &Seed, pow_bits: u32, worker: &Worker) -> (Seed, u64) {
        assert!(pow_bits <= 32);

        let (initial_state, base_input) = Self::prepare_pow_search(seed);

        if pow_bits <= BLAKE2S_ROUNDS_PER_INVOCAITON.trailing_zeros() {
            return Self::search_pow_serial_from_prepared(
                seed,
                pow_bits,
                initial_state,
                base_input,
            );
        }

        Self::search_pow_parallel_from_prepared(seed, pow_bits, worker, initial_state, base_input)
    }

    fn prepare_pow_search(
        seed: &Seed,
    ) -> (
        [u32; BLAKE2S_BLOCK_SIZE_U32_WORDS],
        [u32; BLAKE2S_BLOCK_SIZE_U32_WORDS],
    ) {
        let initial_state = [
            CONFIGURED_IV[0],
            CONFIGURED_IV[1],
            CONFIGURED_IV[2],
            CONFIGURED_IV[3],
            CONFIGURED_IV[4],
            CONFIGURED_IV[5],
            CONFIGURED_IV[6],
            CONFIGURED_IV[7],
            IV[0],
            IV[1],
            IV[2],
            IV[3],
            IV[4] ^ (((BLAKE2S_DIGEST_SIZE_U32_WORDS + 2) * core::mem::size_of::<u32>()) as u32),
            IV[5],
            IV[6] ^ 0xffffffff,
            IV[7],
        ];

        let mut base_input = [0u32; BLAKE2S_BLOCK_SIZE_U32_WORDS];
        base_input[..BLAKE2S_DIGEST_SIZE_U32_WORDS].copy_from_slice(&seed.0);

        (initial_state, base_input)
    }

    fn search_pow_serial_from_prepared(
        seed: &Seed,
        pow_bits: u32,
        initial_state: [u32; BLAKE2S_BLOCK_SIZE_U32_WORDS],
        base_input: [u32; BLAKE2S_BLOCK_SIZE_U32_WORDS],
    ) -> (Seed, u64) {
        let threshold = Self::pow_threshold(pow_bits);
        let mut input = base_input;
        for challenge in 0u64..(BLAKE2S_NO_RESULT - 1) {
            if Self::pow_challenge_matches(&mut input, &initial_state, challenge, threshold) {
                let answer = Self::finalize_pow_result(seed, challenge, pow_bits);
                #[cfg(feature = "pow_audit")]
                if !REDUCED_ROUNDS {
                    audit::record(
                        seed,
                        pow_bits,
                        vec![challenge + 1],
                        vec![Some(challenge)],
                        challenge,
                    );
                }
                return answer;
            }
        }

        unreachable!("PoW search exhausted the nonce space without a result");
    }

    fn search_pow_parallel_from_prepared(
        seed: &Seed,
        pow_bits: u32,
        worker: &Worker,
        initial_state: [u32; BLAKE2S_BLOCK_SIZE_U32_WORDS],
        base_input: [u32; BLAKE2S_BLOCK_SIZE_U32_WORDS],
    ) -> (Seed, u64) {
        use std::sync::atomic::AtomicU64;
        use std::sync::atomic::Ordering;

        let result = std::sync::Arc::new(AtomicU64::new(BLAKE2S_NO_RESULT));
        let threshold = Self::pow_threshold(pow_bits);
        let pow_rounds_per_invocation = BLAKE2S_ROUNDS_PER_INVOCAITON as u64;
        let num_workers = worker.num_cores as u64;
        #[cfg(feature = "pow_audit")]
        let mut prefixes = vec![0u64; worker.num_cores];
        #[cfg(feature = "pow_audit")]
        let mut passing_nonces = vec![None; worker.num_cores];

        worker.scope(usize::MAX, |scope, _| {
            #[cfg(feature = "pow_audit")]
            let mut records = prefixes.iter_mut().zip(&mut passing_nonces);
            for worker_idx in 0..num_workers {
                let mut input = base_input;
                let result = std::sync::Arc::clone(&result);
                #[cfg(feature = "pow_audit")]
                let (issued, passing_nonce) = records.next().expect("one record per worker");
                Worker::smart_spawn(scope, worker_idx == num_workers - 1, move |_| {
                    for round_idx in
                        0..((BLAKE2S_NO_RESULT - 1) / num_workers / pow_rounds_per_invocation)
                    {
                        let base =
                            (worker_idx + round_idx * num_workers) * pow_rounds_per_invocation;

                        #[cfg(feature = "deterministic_pow")]
                        if result.load(Ordering::Relaxed) <= base {
                            break;
                        }
                        #[cfg(not(feature = "deterministic_pow"))]
                        if result.load(Ordering::Relaxed) != BLAKE2S_NO_RESULT {
                            break;
                        }

                        let rounds_this_invocation =
                            pow_rounds_per_invocation.min((BLAKE2S_NO_RESULT - 1) - base);
                        for j in 0..rounds_this_invocation {
                            let challenge_u64 = base + j;
                            #[cfg(feature = "pow_audit")]
                            if !REDUCED_ROUNDS {
                                *issued = issued.checked_add(1).expect("PoW audit prefix overflow");
                            }
                            if Self::pow_challenge_matches(
                                &mut input,
                                &initial_state,
                                challenge_u64,
                                threshold,
                            ) {
                                #[cfg(feature = "pow_audit")]
                                if !REDUCED_ROUNDS {
                                    *passing_nonce = Some(challenge_u64);
                                }
                                #[cfg(feature = "deterministic_pow")]
                                result.fetch_min(challenge_u64, Ordering::Relaxed);
                                #[cfg(not(feature = "deterministic_pow"))]
                                let _ = result.compare_exchange(
                                    BLAKE2S_NO_RESULT,
                                    challenge_u64,
                                    Ordering::Relaxed,
                                    Ordering::Relaxed,
                                );
                                return;
                            }
                        }
                    }
                })
            }
        });

        let challenge_u64 = result.load(Ordering::Relaxed);
        let answer = Self::finalize_pow_result(seed, challenge_u64, pow_bits);
        #[cfg(feature = "pow_audit")]
        if !REDUCED_ROUNDS {
            audit::record(seed, pow_bits, prefixes, passing_nonces, challenge_u64);
        }
        answer
    }

    #[inline(always)]
    fn pow_challenge_matches(
        input: &mut [u32; BLAKE2S_BLOCK_SIZE_U32_WORDS],
        initial_state: &[u32; BLAKE2S_BLOCK_SIZE_U32_WORDS],
        challenge_u64: u64,
        threshold: u32,
    ) -> bool {
        #[cfg(feature = "pow_audit")]
        if !REDUCED_ROUNDS {
            // Inverse of pow_threshold for all widths, including threshold zero.
            audit::candidate(threshold.leading_zeros());
        }
        input[BLAKE2S_DIGEST_SIZE_U32_WORDS] = challenge_u64 as u32;
        input[BLAKE2S_DIGEST_SIZE_U32_WORDS + 1] = (challenge_u64 >> 32) as u32;
        let mut state = *initial_state;
        if REDUCED_ROUNDS {
            round_function_reduced_rounds(&mut state, input);
        } else {
            round_function_full_rounds(&mut state, input);
        }

        let word_to_test = CONFIGURED_IV[0] ^ state[0] ^ state[8];
        let passed = word_to_test <= threshold;
        #[cfg(feature = "pow_audit")]
        if !REDUCED_ROUNDS && passed {
            audit::passing_candidate(threshold.leading_zeros());
        }
        passed
    }

    fn finalize_pow_result(seed: &Seed, challenge_u64: u64, pow_bits: u32) -> (Seed, u64) {
        let mut new_seed = *seed;
        Self::verify_pow(&mut new_seed, challenge_u64, pow_bits);
        (new_seed, challenge_u64)
    }
}

#[cfg(test)]
#[test]
fn full_round_pow_matches_blake2s_vector() {
    // Independent hashlib BLAKE2s-256 over seed words 0..8 and the LE u64 nonce.
    let seed = Seed([0, 1, 2, 3, 4, 5, 6, 7]);
    let (advanced, nonce) =
        Blake2sTranscript::<false>::search_pow(&seed, 9, &Worker::new_with_num_threads(1));
    assert_eq!(nonce, 113);
    assert_eq!(
        advanced.0,
        [
            0x004bc698, 0x747a8fde, 0xa4234ac1, 0x93cde996, 0xc7363292, 0x78384c7a, 0x38e339ad,
            0xc53a351d,
        ]
    );
}

#[cfg(all(test, feature = "deterministic_pow"))]
mod tests {
    use super::*;

    type T = Blake2sTranscript;

    fn test_seeds() -> [Seed; 3] {
        [
            Seed([0, 1, 2, 3, 4, 5, 6, 7]),
            Seed([42, 42, 42, 42, 42, 42, 42, 42]),
            Seed([
                0x01234567, 0x89abcdef, 0xfedcba98, 0x76543210, 0x0f0f0f0f, 0xf0f0f0f0, 0x13579bdf,
                0x2468ace0,
            ]),
        ]
    }

    #[test]
    fn deterministic_parallel_matches_serial_baseline() {
        for seed in test_seeds() {
            for pow_bits in [17, 18, 20] {
                let (initial_state, base_input) = T::prepare_pow_search(&seed);
                let expected =
                    T::search_pow_serial_from_prepared(&seed, pow_bits, initial_state, base_input);
                for threads in [1, 2, 4] {
                    let worker = Worker::new_with_num_threads(threads);
                    let actual = T::search_pow(&seed, pow_bits, &worker);
                    assert_eq!(
                        actual, expected,
                        "seed={seed:?}, pow_bits={pow_bits}, threads={threads}"
                    );
                }
            }
        }
    }

    #[test]
    fn deterministic_parallel_result_is_invariant_across_worker_counts() {
        let seed = Seed([0xdeadbeef; 8]);
        let pow_bits = 19;
        let (initial_state, base_input) = T::prepare_pow_search(&seed);
        let expected =
            T::search_pow_serial_from_prepared(&seed, pow_bits, initial_state, base_input);

        for threads in [1, 2, 4, 8] {
            let worker = Worker::new_with_num_threads(threads);
            let actual = T::search_pow(&seed, pow_bits, &worker);
            assert_eq!(actual, expected, "threads={threads}");
        }
    }
}
