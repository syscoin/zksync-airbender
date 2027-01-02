use super::*;
use worker::Worker;

#[path = "pow_chain.rs"]
pub mod chain;

const BLAKE2S_NO_RESULT: u64 = u64::MAX;
const BLAKE2S_ROUNDS_PER_INVOCAITON: usize = 1 << 16u32;

#[cfg(feature = "pow_audit")]
#[derive(Clone, Copy, PartialEq, Eq)]
enum Role {
    Untagged,
    Lookup,
    Whir,
    Memory(Option<usize>),
}

#[cfg(feature = "pow_audit")]
thread_local! {
    static ROLE: std::cell::Cell<Role> = const { std::cell::Cell::new(Role::Untagged) };
}

/// Tags synchronous searches on this caller thread until dropped.
#[must_use]
pub struct WorkScope {
    #[cfg(feature = "pow_audit")]
    previous: Role,
    thread_bound: core::marker::PhantomData<*const ()>,
}

impl Drop for WorkScope {
    fn drop(&mut self) {
        #[cfg(feature = "pow_audit")]
        ROLE.set(self.previous);
    }
}

pub fn lookup_scope() -> WorkScope {
    WorkScope {
        #[cfg(feature = "pow_audit")]
        previous: ROLE.replace(Role::Lookup),
        thread_bound: core::marker::PhantomData,
    }
}

pub fn whir_scope() -> WorkScope {
    WorkScope {
        #[cfg(feature = "pow_audit")]
        previous: ROLE.replace(Role::Whir),
        thread_bound: core::marker::PhantomData,
    }
}

/// Process-wide counts of full-round CPU BLAKE2s PoW calls. A width can be
/// shared by several protocols. Counts include repeats and do not establish
/// key freshness, test identity or a bound on other executions.
#[cfg(feature = "pow_audit")]
pub mod audit {
    pub(crate) mod advances;
    pub use advances::capture_advances;
    pub mod owners;
    pub(super) mod packets;
    pub(crate) mod reader;
    pub(crate) use packets::digest;
    pub use packets::{capture_probes, Observation, ProbeCapture};
    pub use reader::{capture_reader, capture_transcript, encode_reader, Read, TranscriptLog};

    use super::{chain, Role, Seed, Worker, BLAKE2S_ROUNDS_PER_INVOCAITON};
    use std::cell::RefCell;
    use std::collections::BTreeMap;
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
        owners: Option<owners::Book>,
        pub events: Vec<Event>,
        /// Counter deltas indexed by work width, checked against the events.
        pub counts: [Counts; 33],
        starts: Vec<Start>,
        markers: Vec<(usize, usize, chain::Marker)>,
        jobs: usize,
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum CaptureError {
        Busy,
        Truncated,
        CountMismatch,
    }

    struct Pending {
        draws: Option<advances::Draws>,
        owners: Option<owners::Book>,
        recorder: Option<packets::Recorder>,
        events: Vec<Event>,
        starts: Vec<Start>,
        markers: Vec<(usize, usize, chain::Marker)>,
        jobs: usize,
        limit: usize,
        truncated: bool,
    }

    static ACTIVE: Mutex<Option<Pending>> = Mutex::new(None);

    struct Start {
        caller: std::thread::ThreadId,
        job: Option<chain::Slot>,
        seed: Seed,
        bits: u32,
        workers: usize,
        role: Role,
        verification: Option<usize>,
        report: Option<usize>,
    }

    // Reserve the start before invoking caller code, outside the lock.
    // A caught panic leaves an unmatched start in the inventory.
    pub(super) fn start(
        seed: &Seed,
        bits: u32,
        worker: &Worker,
        source: owners::Source<'_>,
        role: impl FnOnce() -> Role,
    ) {
        let index = {
            let mut slot = ACTIVE.lock().unwrap();
            let Some(log) = slot.as_mut() else { return };
            let index = log.starts.len();
            if index == log.limit {
                log.truncated = true;
                return;
            }
            if let Some(book) = &mut log.owners {
                book.start(index, source);
            }
            if let Some(rec) = log.recorder.as_mut() {
                rec.observations.push(Observation::Start(index));
            }
            log.starts.push(Start {
                caller: std::thread::current().id(),
                job: chain::JOB.get(),
                seed: *seed,
                bits,
                workers: worker.num_cores,
                role: Role::Untagged,
                verification: None,
                report: None,
            });
            index
        };
        let role = role();
        ACTIVE.lock().unwrap().as_mut().unwrap().starts[index].role = role;
    }

    // Count job entry before witness preparation. Distinct lookups must
    // also consume distinct slots, so an abandoned job cannot be replaced
    // by executing its successor twice.
    pub(super) fn start_job() {
        if let Some(log) = ACTIVE.lock().unwrap().as_mut() {
            if log.jobs == log.limit {
                log.truncated = true;
            } else {
                log.jobs += 1;
            }
        }
    }

    pub(super) fn mark(make: impl FnOnce() -> chain::Marker) {
        if ACTIVE.lock().unwrap().is_none() {
            return;
        }
        // Decode caller data outside the lock, including on unwind.
        let marker = make();
        if let Some(log) = ACTIVE.lock().unwrap().as_mut() {
            if log.markers.len() == log.limit {
                log.truncated = true;
            } else {
                log.markers
                    .push((log.starts.len(), log.events.len(), marker));
            }
        }
    }

    fn push(event: impl FnOnce() -> Event) -> Option<usize> {
        if let Some(log) = ACTIVE.lock().unwrap().as_mut() {
            if log.events.len() == log.limit {
                log.truncated = true;
            } else {
                let event = event();
                // Finalization and the report run on the caller, even when
                // candidate evaluation was parallel. Callers may interleave.
                let caller = std::thread::current().id();
                if let Some(s) = log
                    .starts
                    .iter_mut()
                    .rev()
                    .find(|s| s.caller == caller && s.report.is_none())
                {
                    match event {
                        Event::Verification { .. } => s.verification = Some(log.events.len()),
                        Event::Search { .. } => s.report = Some(log.events.len()),
                    }
                }
                let id = log.events.len();
                log.events.push(event);
                if let Some(rec) = log.recorder.as_mut() {
                    rec.observations.push(Observation::Event(id));
                    return Some(id);
                }
            }
        }
        None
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
    /// The same limit separately bounds starts, CPU jobs and chain markers.
    /// Recording order can differ from candidate issue order. A nested capture
    /// returns Busy without running its closure. Errors discard the log.
    pub fn capture<T>(
        max_events: usize,
        run: impl FnOnce() -> T,
    ) -> Result<(T, Capture), CaptureError> {
        capture_inner(max_events, None, run).map(|(value, log, _)| (value, log))
    }

    fn capture_inner<T>(
        max_events: usize,
        max_probes: Option<usize>,
        run: impl FnOnce() -> T,
    ) -> Result<(T, Capture, Vec<Observation>), CaptureError> {
        let snapshots = || std::array::from_fn(|i| snapshot(i as u32));
        let mut slot = ACTIVE.lock().unwrap();
        if slot.is_some() {
            return Err(CaptureError::Busy);
        }
        let before = snapshots();
        *slot = Some(Pending {
            draws: None,
            owners: None,
            recorder: max_probes.map(|left| packets::Recorder {
                observations: Vec::new(),
                left,
            }),
            events: Vec::new(),
            starts: Vec::new(),
            markers: Vec::new(),
            jobs: 0,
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
        let starts = std::mem::take(&mut log.starts);
        let counts = reconcile(&events, before, snapshots())?;
        Ok((
            value,
            Capture {
                owners: log.owners.take(),
                events,
                counts,
                starts,
                markers: std::mem::take(&mut log.markers),
                jobs: log.jobs,
            },
            log.recorder
                .take()
                .map(|r| r.observations)
                .unwrap_or_default(),
        ))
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

    #[derive(Debug, PartialEq, Eq)]
    pub struct MemoryAttempt {
        pub components: usize,
        pub workers: usize,
    }

    #[derive(Debug, Default, PartialEq, Eq)]
    pub struct Attempts {
        pub lookups: usize,
        pub whir: usize,
        /// Start order, including independent retries and losing workers.
        pub memory: Vec<MemoryAttempt>,
    }

    /// One checked CPU chain, in launch order. Counts include rechecks.
    #[derive(Debug, PartialEq, Eq)]
    pub struct Inventory {
        pub attempts: Attempts,
        pub counts: [Counts; 33],
        pub searches: Vec<Launch>,
    }

    /// Program and winning worker indices are zero-based. Prefixes and
    /// pass flags are in worker order, including discarded matches.
    #[derive(Debug, PartialEq, Eq)]
    pub struct Launch {
        pub program: usize,
        pub role: &'static str,
        pub slot: Option<chain::Slot>,
        pub bits: u32,
        pub prefixes: Vec<u64>,
        pub passed: Vec<bool>,
        pub winner: usize,
    }

    #[derive(Debug, PartialEq, Eq)]
    pub enum AttemptError {
        Capture(CaptureError),
        OverBudget,
        Incomplete,
        InvalidRole,
        InvalidWorkers,
        Overflow,
        ConflictingKey,
        UnmatchedVerification,
        InvalidChain,
    }

    /// Limits for the lookup and memory projection of a single capture.
    /// WHIR starts remain in Attempts and need their own soundness bound.
    #[derive(Clone, Copy)]
    pub struct Quota {
        pub lookups: usize,
        pub components: usize,
        pub programs: usize,
    }

    impl Quota {
        pub fn fits(self, attempts: &Attempts) -> bool {
            if attempts.lookups > self.lookups || attempts.memory.len() > self.programs {
                return false;
            }
            attempts
                .memory
                .iter()
                .try_fold(self.components, |left, m| left.checked_sub(m.components))
                .is_some()
        }
    }

    /// Return the result only after checking the whole isolated run. Keep
    /// retries inside the closure and defer publication until this returns Ok.
    /// This cannot undo side effects or account for other processes.
    pub fn capture_checked<T>(
        max_events: usize,
        quota: Quota,
        run: impl FnOnce() -> T,
    ) -> Result<(T, Attempts), AttemptError> {
        let (value, log) = capture(max_events, run).map_err(AttemptError::Capture)?;
        let attempts = log.checked_attempts()?;
        if !quota.fits(&attempts) {
            return Err(AttemptError::OverBudget);
        }
        Ok((value, attempts))
    }

    impl Search {
        /// Invert the round-robin chunk schedule to a worker and local index.
        fn position(&self, nonce: u64) -> (usize, u64) {
            let workers = self.prefixes.len() as u64;
            let size = BLAKE2S_ROUNDS_PER_INVOCAITON as u64;
            let chunk = nonce / size;
            (
                (chunk % workers) as usize,
                (chunk / workers) * size + nonce % size,
            )
        }

        fn issued(&self, nonce: u64) -> bool {
            if self.prefixes.is_empty() {
                return false;
            }
            let (worker, index) = self.position(nonce);
            index < self.prefixes[worker]
        }
    }

    impl Capture {
        /// Check one fresh, joined Standard chain through the native verifier.
        /// No omitted, overlapping, resumed or abandoned program can be
        /// represented by a successful subrange of this capture.
        pub fn checked_chain(&self, quota: Quota) -> Result<Attempts, AttemptError> {
            use chain::Marker::*;
            use AttemptError::InvalidChain;
            let attempts = self.checked_attempts()?;
            if !quota.fits(&attempts) {
                return Err(AttemptError::OverBudget);
            }
            let Some(((end, events, Verified(programs, components)), stages)) =
                self.markers.split_last()
            else {
                return Err(InvalidChain);
            };
            if *end != self.starts.len()
                || *events != self.events.len()
                || self.jobs != attempts.lookups
                || *programs < 4
                || *programs != attempts.memory.len()
                || *components != attempts.lookups
                || stages.len() != programs.checked_mul(3).ok_or(InvalidChain)?
            {
                return Err(InvalidChain);
            }

            let (mut cursor, mut total) = (0, 0);
            for (i, stage) in stages.as_chunks::<3>().0.iter().enumerate() {
                let [(first, _, Begin(tag)), (caps, before, Committed(bins)), (next, after, Finish(proof))] =
                    stage
                else {
                    return Err(InvalidChain);
                };
                if *tag != chain::Stage::at(i)
                    || *first != cursor
                    || first != caps
                    || proof.inherited != (i != 0).then_some((i, total))
                {
                    return Err(InvalidChain);
                }
                let mut slots = std::collections::BTreeSet::new();
                for &(family, count) in bins {
                    if count > proof.lookups.len() || !(0..count).all(|j| slots.insert((family, j)))
                    {
                        return Err(InvalidChain);
                    }
                }
                if slots.len() != attempts.memory[i].components {
                    return Err(InvalidChain);
                }
                let mut expected = BTreeMap::new();
                for &(slot, nonce) in &proof.lookups {
                    if !slots.remove(&slot) {
                        return Err(InvalidChain);
                    }
                    expected.insert(slot, Some(nonce));
                }
                let mut memory = Some(proof.memory);
                for start in &self.starts[cursor..*next] {
                    let index = start.report.ok_or(InvalidChain)?;
                    if index >= *after || start.verification.ok_or(InvalidChain)? < *before {
                        return Err(InvalidChain);
                    }
                    let Event::Search { report, .. } = &self.events[index] else {
                        return Err(InvalidChain);
                    };
                    match (start.role, start.job) {
                        (Role::Memory(_), None) if memory.take() == Some(report.winner) => {}
                        (Role::Lookup, Some(slot))
                            if memory.is_none()
                                && expected.get_mut(&slot).and_then(Option::take)
                                    == Some(report.winner) => {}
                        (Role::Whir, Some(slot)) if expected.get(&slot) == Some(&None) => {}
                        _ => return Err(InvalidChain),
                    }
                }
                if memory.is_some() || !slots.is_empty() || expected.values().any(Option::is_some) {
                    return Err(InvalidChain);
                }
                total += proof.lookups.len();
                cursor = *next;
            }
            if cursor != *end || total != *components {
                return Err(InvalidChain);
            }
            Ok(attempts)
        }

        /// Project the checked capture without retaining seeds or raw nonces.
        pub fn checked_inventory(&self, quota: Quota) -> Result<Inventory, AttemptError> {
            let attempts = self.checked_chain(quota)?;
            let mut searches = Vec::with_capacity(self.starts.len());
            // checked_chain validated each Begin/Committed/Finish triple
            // and the single trailing Verified marker.
            for (program, stage) in self.markers.as_chunks::<3>().0.iter().enumerate() {
                for start in &self.starts[stage[0].0..stage[2].0] {
                    let index = start.report.ok_or(AttemptError::Incomplete)?;
                    let Event::Search { report, .. } = &self.events[index] else {
                        return Err(AttemptError::Incomplete);
                    };
                    searches.push(Launch {
                        program,
                        role: match start.role {
                            Role::Memory(_) => "memory",
                            Role::Lookup => "lookup",
                            Role::Whir => "whir",
                            Role::Untagged => return Err(AttemptError::InvalidRole),
                        },
                        slot: start.job,
                        bits: report.bits,
                        prefixes: report.prefixes.clone(),
                        passed: report.passing_nonces.iter().map(Option::is_some).collect(),
                        winner: report.position(report.winner).0,
                    });
                }
            }
            Ok(Inventory {
                attempts,
                counts: self.counts,
                searches,
            })
        }

        /// A stricter inventory for tagged CPU executions. Each winner check
        /// belongs to its own search. All other verifications must be covered
        /// by an earlier completed search, even when the check was rejected.
        pub fn checked_attempts(&self) -> Result<Attempts, AttemptError> {
            use AttemptError::*;
            let mut attempts = Attempts::default();
            let mut roles = BTreeMap::new();
            // Each launch has its own finalizer and report, even for repeated keys.
            let mut claimed = vec![false; self.events.len()];
            let mut weighted_components = 0usize;
            for s in &self.starts {
                let end = s.report.ok_or(Incomplete)?;
                let check = s.verification.ok_or(Incomplete)?;
                let Some(Event::Search { seed, report }) = self.events.get(end) else {
                    return Err(Incomplete);
                };
                if seed != &s.seed
                    || report.bits != s.bits
                    || check >= end
                    || claimed[check]
                    || claimed[end]
                    || !matches!(self.events[check], Event::Verification { seed, bits, nonce }
                        if seed == s.seed && bits == s.bits && nonce == report.winner)
                {
                    return Err(Incomplete);
                }
                claimed[check] = true;
                claimed[end] = true;
                let serial = s.bits <= BLAKE2S_ROUNDS_PER_INVOCAITON.trailing_zeros();
                let workers = if serial { 1 } else { s.workers };
                if !(1..=Worker::MAX_WORKER_SIZE).contains(&s.workers)
                    || report.prefixes.len() != workers
                    || report.passing_nonces.len() != workers
                {
                    return Err(InvalidWorkers);
                }
                if !report.passing_nonces.contains(&Some(report.winner)) {
                    return Err(Incomplete);
                }
                for (i, pass) in report.passing_nonces.iter().enumerate() {
                    if let Some(n) = pass {
                        let (worker, k) = report.position(*n);
                        if worker != i || k.checked_add(1) != Some(report.prefixes[i]) {
                            return Err(Incomplete);
                        }
                    }
                }
                match s.role {
                    Role::Lookup if serial => attempts.lookups += 1,
                    Role::Whir => attempts.whir += 1,
                    Role::Memory(Some(components)) if s.bits == 19 && components > 0 => {
                        weighted_components = weighted_components
                            .checked_add(components.checked_mul(workers).ok_or(Overflow)?)
                            .ok_or(Overflow)?;
                        attempts.memory.push(MemoryAttempt {
                            components,
                            workers,
                        });
                    }
                    _ => return Err(InvalidRole),
                }
                let tag = (s.bits, s.role);
                if roles.insert(s.seed.0, tag).is_some_and(|old| old != tag) {
                    return Err(ConflictingKey);
                }
            }
            let mut issued: BTreeMap<_, Vec<&Search>> = BTreeMap::new();
            let mut reports = 0;
            for (i, event) in self.events.iter().enumerate() {
                match event {
                    Event::Search { seed, report } => {
                        issued
                            .entry((seed.0, report.bits))
                            .or_default()
                            .push(report);
                        reports += 1;
                    }
                    Event::Verification { seed, bits, nonce } => {
                        if !claimed[i]
                            && !issued
                                .get(&(seed.0, *bits))
                                .is_some_and(|logs| logs.iter().any(|r| r.issued(*nonce)))
                        {
                            return Err(UnmatchedVerification);
                        }
                    }
                }
            }
            if reports != self.starts.len() {
                return Err(Incomplete);
            }
            reconcile(&self.events, [Counts::default(); 33], self.counts)
                .map_err(|_| Incomplete)?;
            Ok(attempts)
        }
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
        let _ = push(|| Event::Search {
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

    pub(crate) fn verification<const REDUCED_ROUNDS: bool>(
        pow_bits: u32,
        seed: &Seed,
        nonce: u64,
    ) -> Option<usize> {
        if !REDUCED_ROUNDS {
            increment(&VERIFICATIONS[pow_bits as usize]);
            return push(|| Event::Verification {
                seed: *seed,
                nonce,
                bits: pow_bits,
            });
        }
        None
    }

    #[test]
    fn chain_requires_one_job_per_slot_and_exact_prefixes() {
        use chain::{Family, Marker, Proof, Stage};
        // Exercise only the capture checker with synthetic, pre-paired entries.
        // The real searches run separately in the isolated pow_audit test.
        let mut log = Capture {
            owners: None,
            starts: Vec::new(),
            events: Vec::new(),
            markers: Vec::new(),
            jobs: 0,
            counts: [Counts::default(); 33],
        };
        let mark = |log: &mut Capture, m| {
            log.markers.push((log.starts.len(), log.events.len(), m));
        };
        let issue = |log: &mut Capture, role, job, bits: u32, winner| {
            let seed = Seed([log.starts.len() as u32; 8]);
            let n = log.events.len();
            log.starts.push(Start {
                caller: std::thread::current().id(),
                job,
                seed,
                bits,
                workers: 1,
                role,
                verification: Some(n),
                report: Some(n + 1),
            });
            log.events.push(Event::Verification {
                seed,
                bits,
                nonce: winner,
            });
            log.events.push(Event::Search {
                seed,
                report: Search {
                    bits,
                    winner,
                    prefixes: vec![winner + 1],
                    passing_nonces: vec![Some(winner)],
                },
            });
            let c = &mut log.counts[bits as usize];
            c.candidates += winner + 1;
            c.passing_candidates += 1;
            c.verifications += 1;
        };
        let mut total = 0;
        for (i, count) in [24, 16, 8, 4, 2].into_iter().enumerate() {
            let family = Family::Machine(128);
            mark(&mut log, Marker::Begin(Stage::at(i)));
            mark(&mut log, Marker::Committed(vec![(family, count)]));
            issue(&mut log, Role::Memory(Some(count)), None, 19, 1);
            let mut lookups = Vec::new();
            for j in (0..count).rev() {
                let slot = (family, j);
                log.jobs += 1;
                issue(&mut log, Role::Lookup, Some(slot), 5, 2);
                issue(&mut log, Role::Whir, Some(slot), 3, 0);
                lookups.push((slot, 2));
            }
            lookups.reverse();
            mark(
                &mut log,
                Marker::Finish(Proof {
                    memory: 1,
                    lookups,
                    inherited: (i != 0).then_some((i, total)),
                }),
            );
            total += count;
        }
        mark(&mut log, Marker::Verified(5, 54));
        let quota = Quota {
            programs: 5,
            components: 54,
            lookups: 54,
        };
        let ok = log.checked_chain(quota).unwrap();
        assert_eq!((ok.lookups, ok.whir, ok.memory.len()), (54, 54, 5));
        let inventory = log.checked_inventory(quota).unwrap();
        assert_eq!(inventory.attempts, ok);
        assert_eq!(inventory.counts, log.counts);
        assert_eq!(inventory.searches.len(), 113);
        let lookup = &inventory.searches[1];
        assert_eq!((lookup.program, lookup.role, lookup.bits), (0, "lookup", 5));
        assert_eq!(lookup.slot, Some((Family::Machine(128), 23)));
        let whir = inventory.searches.last().unwrap();
        assert_eq!((whir.program, whir.role), (4, "whir"));
        assert_eq!(whir.slot, Some((Family::Machine(128), 0)));
        let reject =
            |log: &Capture| assert_eq!(log.checked_chain(quota), Err(AttemptError::InvalidChain));
        log.jobs += 1;
        reject(&log);
        log.jobs -= 1;
        // Duplicate a slot without changing any aggregate counter.
        let saved = log.starts[1].job;
        log.starts[1].job = log.starts[3].job;
        reject(&log);
        log.starts[1].job = saved;
        log.starts[2].job = log.starts[3].job;
        reject(&log);
        log.starts[2].job = saved;
        for (index, mut wrong) in [
            (12, Marker::Begin(Stage::Loop(0))),
            (13, Marker::Committed(vec![(Family::Standalone, 2)])),
            (15, Marker::Verified(5, 53)),
        ] {
            std::mem::swap(&mut log.markers[index].2, &mut wrong);
            reject(&log);
            std::mem::swap(&mut log.markers[index].2, &mut wrong);
        }
        let wrong_proof = |memory, nonce, prior| {
            Marker::Finish(Proof {
                memory,
                lookups: vec![
                    ((Family::Machine(128), 0), nonce),
                    ((Family::Machine(128), 1), 2),
                ],
                inherited: Some((4, prior)),
            })
        };
        for mut wrong in [
            wrong_proof(0, 2, 52),
            wrong_proof(1, 0, 52),
            wrong_proof(1, 2, 51),
        ] {
            std::mem::swap(&mut log.markers[14].2, &mut wrong);
            reject(&log);
            std::mem::swap(&mut log.markers[14].2, &mut wrong);
        }
        assert_eq!(log.checked_chain(quota).unwrap(), ok);
        // A second worker passed and a third never started.
        log.starts[0].workers = 3;
        let Event::Search { report, .. } = &mut log.events[1] else {
            unreachable!()
        };
        report.prefixes.extend([1, 0]);
        report
            .passing_nonces
            .extend([Some(BLAKE2S_ROUNDS_PER_INVOCAITON as u64), None]);
        log.counts[19].candidates += 1;
        log.counts[19].passing_candidates += 1;
        let inventory = log.checked_inventory(quota).unwrap();
        let memory = &inventory.searches[0];
        assert_eq!(
            (memory.role, memory.slot, memory.winner),
            ("memory", None, 0)
        );
        assert_eq!(memory.prefixes, [2, 1, 0]);
        assert_eq!(memory.passed, [true, true, false]);
        log.markers.pop();
        reject(&log);
        assert_eq!(
            log.checked_inventory(quota),
            Err(AttemptError::InvalidChain)
        );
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
    #[inline(always)]
    pub fn search_pow(seed: &Seed, pow_bits: u32, worker: &Worker) -> (Seed, u64) {
        #[cfg(feature = "pow_audit")]
        if !REDUCED_ROUNDS {
            audit::start(seed, pow_bits, worker, audit::owners::Source::Other, || {
                ROLE.get()
            });
        }
        Self::run_pow(seed, pow_bits, worker)
    }

    /// Attach the checked component count only during a full-round capture.
    #[inline(always)]
    pub fn search_pow_for_memory(
        seed: &Seed,
        pow_bits: u32,
        worker: &Worker,
        _components: impl FnOnce() -> Option<usize>,
    ) -> (Seed, u64) {
        #[cfg(feature = "pow_audit")]
        {
            Self::search_pow_for_registered_memory(seed, pow_bits, worker, _components, None)
        }
        #[cfg(not(feature = "pow_audit"))]
        Self::run_pow(seed, pow_bits, worker)
    }

    /// An unowned memory launch still runs and is charged to the ordinary
    /// capture. It cannot satisfy the optional producer-identity check.
    #[cfg(feature = "pow_audit")]
    #[inline(always)]
    pub fn search_pow_for_registered_memory(
        seed: &Seed,
        pow_bits: u32,
        worker: &Worker,
        components: impl FnOnce() -> Option<usize>,
        owner: Option<&audit::owners::Owner>,
    ) -> (Seed, u64) {
        if !REDUCED_ROUNDS {
            audit::start(
                seed,
                pow_bits,
                worker,
                audit::owners::Source::Memory(owner),
                || Role::Memory(components()),
            );
        }
        Self::run_pow(seed, pow_bits, worker)
    }

    fn run_pow(seed: &Seed, pow_bits: u32, worker: &Worker) -> (Seed, u64) {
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
        #[cfg(feature = "pow_audit")]
        let launch = audit::packets::current();
        for challenge in 0u64..(BLAKE2S_NO_RESULT - 1) {
            if Self::pow_challenge_matches(
                &mut input,
                &initial_state,
                challenge,
                threshold,
                #[cfg(feature = "pow_audit")]
                (launch, 0),
            ) {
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
        #[cfg(feature = "pow_audit")]
        let launch = audit::packets::current();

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

                        let poll = || result.load(Ordering::Relaxed);
                        #[cfg(feature = "pow_audit")]
                        let observed =
                            audit::packets::atomic(launch, worker_idx, base, false, poll);
                        #[cfg(not(feature = "pow_audit"))]
                        let observed = poll();
                        #[cfg(feature = "deterministic_pow")]
                        if observed <= base {
                            break;
                        }
                        #[cfg(not(feature = "deterministic_pow"))]
                        if observed != BLAKE2S_NO_RESULT {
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
                                #[cfg(feature = "pow_audit")]
                                (launch, worker_idx),
                            ) {
                                #[cfg(feature = "pow_audit")]
                                if !REDUCED_ROUNDS {
                                    *passing_nonce = Some(challenge_u64);
                                }
                                #[cfg(feature = "deterministic_pow")]
                                let publish = || result.fetch_min(challenge_u64, Ordering::Relaxed);
                                #[cfg(not(feature = "deterministic_pow"))]
                                let publish = || match result.compare_exchange(
                                    BLAKE2S_NO_RESULT,
                                    challenge_u64,
                                    Ordering::Relaxed,
                                    Ordering::Relaxed,
                                ) {
                                    Ok(old) | Err(old) => old,
                                };
                                #[cfg(feature = "pow_audit")]
                                audit::packets::atomic(
                                    launch,
                                    worker_idx,
                                    challenge_u64,
                                    true,
                                    publish,
                                );
                                #[cfg(not(feature = "pow_audit"))]
                                publish();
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
        #[cfg(feature = "pow_audit")] origin: (Option<usize>, u64),
    ) -> bool {
        #[cfg(feature = "pow_audit")]
        if !REDUCED_ROUNDS {
            // Inverse of pow_threshold for all widths, including threshold zero.
            audit::candidate(threshold.leading_zeros());
        }
        input[BLAKE2S_DIGEST_SIZE_U32_WORDS] = challenge_u64 as u32;
        input[BLAKE2S_DIGEST_SIZE_U32_WORDS + 1] = (challenge_u64 >> 32) as u32;
        #[cfg(feature = "pow_audit")]
        let ticket = if REDUCED_ROUNDS {
            None
        } else {
            audit::packets::issue(origin.0, origin.1, input)
        };
        let mut state = *initial_state;
        if REDUCED_ROUNDS {
            round_function_reduced_rounds(&mut state, input);
        } else {
            round_function_full_rounds(&mut state, input);
        }

        let word_to_test = CONFIGURED_IV[0] ^ state[0] ^ state[8];
        let passed = word_to_test <= threshold;
        #[cfg(feature = "pow_audit")]
        if let Some(id) = ticket {
            audit::packets::complete(id, word_to_test, passed);
        }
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
