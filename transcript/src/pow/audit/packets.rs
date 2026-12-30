//! Optional per-call evidence for the full-round CPU audit. Separate issue
//! and completion positions preserve worker interleavings. The packet data
//! on an issue is available only once its matching completion is recorded.
use super::{AttemptError, Capture, Event, Search, Seed, ACTIVE};

/// Search indices refer to starts, not seeds. Identical launches are distinct.
/// Each packet is five little-endian u32s in the Lean probe decoder's order.
pub enum Observation {
    Start(usize),
    Poll {
        start: usize,
        worker: u64,
        base: u64,
        observed: u64,
    },
    Publish {
        start: usize,
        worker: u64,
        nonce: u64,
        previous: u64,
    },
    Probe {
        start: usize,
        packet: [u32; 5],
    },
    /// Index of the corresponding Probe in observations, before the
    /// worker can update a winner or continue its local prefix.
    Complete(usize),
    Event(usize),
    /// State before the PoW assertion, including an accurately reported failure.
    Digest {
        event: usize,
        words: [u32; 8],
    },
}

/// The log and observations are inseparable. They may contain private inputs.
pub struct ProbeCapture {
    log: Capture,
    observations: Vec<Observation>,
}

impl ProbeCapture {
    pub fn log(&self) -> &Capture {
        &self.log
    }

    pub fn observations(&self) -> &[Observation] {
        &self.observations
    }

    /// A 19-word verification record includes the full digest before
    /// assertion, even when the caller caught a verification failure.
    /// Use the observation index to preserve repeated calls.
    pub fn verification(&self, observation: usize) -> Option<[u32; 19]> {
        let Observation::Digest { event, words } = self.observations.get(observation)? else {
            return None;
        };
        let Event::Verification { seed, nonce, bits } = self.log.events.get(*event)? else {
            return None;
        };
        let mut out = [0; 19];
        out[..8].copy_from_slice(&seed.0);
        out[8] = *nonce as u32;
        out[9] = (*nonce >> 32) as u32;
        out[10] = *bits;
        out[11..].copy_from_slice(words);
        Some(out)
    }

    /// Compare verifier work in occurrence order, including repeats.
    /// Use alongside checked_inventory for the program and stage checks.
    /// Raw and iterator draw words are checked by the separate Lean reader.
    pub fn check_verifier_work(&self, reads: &[super::Read]) -> Result<(), AttemptError> {
        use super::chain::Marker::{Finish, Verified};
        use super::Read;
        use AttemptError::InvalidChain;
        let [.., (_, first, Finish(_)), (_, end, Verified(_, _))] = self.log.markers.as_slice()
        else {
            return Err(InvalidChain);
        };
        if first >= end || *end != self.log.events.len() {
            return Err(InvalidChain);
        }
        let mut checks = reads
            .iter()
            .rev()
            .filter(|r| matches!(r, Read::Verify { .. }));
        let mut tail = self.observations.iter().rev();
        for index in (*first..*end).rev() {
            let (
                Some(Read::Verify {
                    seed,
                    nonce,
                    bits,
                    digest,
                }),
                Some(Observation::Digest { event, words }),
                Some(Observation::Event(id)),
                Event::Verification {
                    seed: k,
                    nonce: n,
                    bits: b,
                },
            ) = (
                checks.next(),
                tail.next(),
                tail.next(),
                &self.log.events[index],
            )
            else {
                return Err(InvalidChain);
            };
            if *event != index
                || *id != index
                || words != digest
                || &k.0 != seed
                || n != nonce
                || b != bits
            {
                return Err(InvalidChain);
            }
        }
        if checks.next().is_some() {
            return Err(InvalidChain);
        }
        Ok(())
    }

    /// Serialize the two terminal markers, event suffix and unfiltered
    /// observations in physical order. Rejection never skips an observation.
    /// This scope is specific to the two-slot native reader.
    pub fn verifier_suffix(&self, reads: &[super::Read]) -> Result<Vec<u32>, AttemptError> {
        use super::chain::Marker::{Finish, Verified};
        use AttemptError::InvalidChain;
        self.check_verifier_work(reads)?;
        let [.., (_, first, Finish(_)), (_, end, Verified(_, _))] = self.log.markers.as_slice()
        else {
            return Err(InvalidChain);
        };
        if end.checked_sub(*first) != Some(68) {
            return Err(InvalidChain);
        }
        let narrow = |v| u32::try_from(v).map_err(|_| InvalidChain);
        let mut out = Vec::with_capacity(1433);
        out.extend([
            narrow(self.log.events.len())?,
            0,
            narrow(*first)?,
            1,
            narrow(*end)?,
        ]);
        for event in &self.log.events[*first..] {
            let Event::Verification { seed, nonce, bits } = event else {
                return Err(InvalidChain);
            };
            out.extend(seed.0);
            out.extend([*nonce as u32, (*nonce >> 32) as u32, *bits]);
        }
        let offset = self
            .observations
            .len()
            .checked_sub(136)
            .ok_or(InvalidChain)?;
        for pair in self.observations[offset..].as_chunks::<2>().0 {
            let [Observation::Event(id), Observation::Digest { event, words }] = pair else {
                return Err(InvalidChain);
            };
            out.extend([narrow(*id)?, narrow(*event)?]);
            out.extend_from_slice(words);
        }
        Ok(out)
    }

    /// Start order is independent of event order. Only completed searches
    /// have both event indices. Missing metadata invalidates the whole table.
    pub fn start_rows(&self) -> Result<Vec<[u32; 13]>, AttemptError> {
        use AttemptError::InvalidChain;
        let narrow = |v| u32::try_from(v).map_err(|_| InvalidChain);
        self.log
            .starts
            .iter()
            .enumerate()
            .map(|(i, s)| {
                let mut row = [0; 13];
                row[0] = narrow(i)?;
                row[1..9].copy_from_slice(&s.seed.0);
                row[9] = s.bits;
                row[10] = narrow(s.workers)?;
                row[11] = narrow(s.verification.ok_or(InvalidChain)?)?;
                row[12] = narrow(s.report.ok_or(InvalidChain)?)?;
                Ok(row)
            })
            .collect()
    }

    /// Stream the entire private capture to two fresh writers in LE32 order.
    /// The observation offset is a record number, including non-probe records.
    /// A completion refers to this offset in the unsplit log. Discard both
    /// streams on any error, including a later flush or persistence failure.
    pub fn write_records(
        &self,
        events: &mut impl std::io::Write,
        observations: &mut impl std::io::Write,
    ) -> std::io::Result<()> {
        use std::io::{ErrorKind::InvalidData, Result, Write};

        fn narrow(v: impl TryInto<u32>) -> Result<u32> {
            v.try_into().map_err(|_| InvalidData.into())
        }
        fn put(out: &mut impl Write, words: &[u32]) -> Result<()> {
            for &word in words {
                out.write_all(&word.to_le_bytes())?;
            }
            Ok(())
        }
        for event in &self.log.events {
            match event {
                Event::Verification { seed, nonce, bits } => {
                    put(events, &[0])?;
                    put(events, &seed.0)?;
                    events.write_all(&nonce.to_le_bytes())?;
                    put(events, &[*bits])?;
                }
                Event::Search { seed, report } => {
                    if report.prefixes.len() != report.passing_nonces.len() {
                        return Err(InvalidData.into());
                    }
                    put(events, &[1])?;
                    put(events, &seed.0)?;
                    put(events, &[report.bits])?;
                    events.write_all(&report.winner.to_le_bytes())?;
                    put(events, &[narrow(report.prefixes.len())?])?;
                    for (count, pass) in report.prefixes.iter().zip(&report.passing_nonces) {
                        events.write_all(&count.to_le_bytes())?;
                        put(events, &[u32::from(pass.is_some())])?;
                        events.write_all(&pass.unwrap_or_default().to_le_bytes())?;
                    }
                }
            }
        }
        for obs in &self.observations {
            match *obs {
                Observation::Start(start) => put(observations, &[0, narrow(start)?])?,
                Observation::Poll {
                    start,
                    worker,
                    base,
                    observed,
                } => {
                    put(observations, &[1, narrow(start)?, narrow(worker)?])?;
                    observations.write_all(&base.to_le_bytes())?;
                    observations.write_all(&observed.to_le_bytes())?;
                }
                Observation::Publish {
                    start,
                    worker,
                    nonce,
                    previous,
                } => {
                    put(observations, &[2, narrow(start)?, narrow(worker)?])?;
                    observations.write_all(&nonce.to_le_bytes())?;
                    observations.write_all(&previous.to_le_bytes())?;
                }
                Observation::Probe { start, packet } => {
                    put(observations, &[3, narrow(start)?])?;
                    put(observations, &packet)?;
                }
                Observation::Complete(ticket) => {
                    put(observations, &[4])?;
                    observations.write_all(
                        &u64::try_from(ticket)
                            .map_err(|_| InvalidData)?
                            .to_le_bytes(),
                    )?;
                }
                Observation::Event(event) => put(observations, &[5, narrow(event)?])?,
                Observation::Digest { event, words } => {
                    put(observations, &[6, narrow(event)?])?;
                    put(observations, &words)?;
                }
            }
        }
        Ok(())
    }

    pub fn search(&self, start: usize) -> Option<(&Seed, &Search)> {
        match self.log.events.get(self.log.starts.get(start)?.report?)? {
            Event::Search { seed, report } => Some((seed, report)),
            _ => None,
        }
    }
}

pub(super) struct Recorder {
    pub(super) observations: Vec<Observation>,
    pub(super) left: usize,
}

pub(in crate::pow) fn current() -> Option<usize> {
    let slot = ACTIVE.lock().unwrap();
    let log = slot.as_ref()?;
    log.recorder.as_ref()?;
    let caller = std::thread::current().id();
    log.starts
        .iter()
        .rposition(|s| s.caller == caller && s.report.is_none())
}

// Order only the observed atomics, not the intervening hashing. Logging
// after an unlocked update could reverse two workers' publications.
pub(in crate::pow) fn atomic(
    launch: Option<usize>,
    worker: u64,
    nonce: u64,
    publish: bool,
    op: impl FnOnce() -> u64,
) -> u64 {
    let Some(start) = launch else { return op() };
    let mut slot = ACTIVE.lock().unwrap();
    let old = op();
    if let Some(rec) = slot
        .as_mut()
        .filter(|l| !l.truncated)
        .and_then(|l| l.recorder.as_mut())
    {
        rec.observations.push(if publish {
            Observation::Publish {
                start,
                worker,
                nonce,
                previous: old,
            }
        } else {
            Observation::Poll {
                start,
                worker,
                base: nonce,
                observed: old,
            }
        });
    }
    old
}

pub(in crate::pow) fn issue(index: Option<usize>, worker: u64, input: &[u32; 16]) -> Option<usize> {
    let start = index?;
    let mut slot = ACTIVE.lock().unwrap();
    let log = slot.as_mut()?;
    let rec = log.recorder.as_mut()?;
    let Ok(worker) = u32::try_from(worker) else {
        log.truncated = true;
        return None;
    };
    if rec.left == 0 || log.starts.get(start).is_none_or(|s| s.seed.0 != input[..8]) {
        log.truncated = true;
        return None;
    }
    rec.left -= 1;
    let id = rec.observations.len();
    // A missing completion must never look like an ordinary failed probe.
    rec.observations.push(Observation::Probe {
        start,
        packet: [worker, input[8], input[9], 0, u32::MAX],
    });
    Some(id)
}

pub(in crate::pow) fn complete(id: usize, word: u32, passed: bool) {
    let mut slot = ACTIVE.lock().unwrap();
    let Some(log) = slot.as_mut() else { return };
    let Some(rec) = log.recorder.as_mut() else {
        return;
    };
    let Some(Observation::Probe { packet, .. }) = rec.observations.get_mut(id) else {
        log.truncated = true;
        return;
    };
    packet[3] = word;
    packet[4] = u32::from(passed);
    rec.observations.push(Observation::Complete(id));
}

pub(crate) fn digest(event: usize, words: [u32; 8]) {
    if let Some(rec) = ACTIVE
        .lock()
        .unwrap()
        .as_mut()
        .and_then(|l| l.recorder.as_mut())
    {
        rec.observations.push(Observation::Digest { event, words });
    }
}

/// Keep all candidate words up to a separate process-wide limit. A missing
/// or partial trace never escapes as successful evidence. The normal capture
/// retains only worker prefixes and search and verification events.
pub fn capture_probes<T>(
    max_events: usize,
    max_probes: usize,
    run: impl FnOnce() -> T,
) -> Result<(T, ProbeCapture), AttemptError> {
    let (value, log, observations) =
        super::capture_inner(max_events, Some(max_probes), run).map_err(AttemptError::Capture)?;
    log.checked_attempts()?;
    let capture = ProbeCapture { log, observations };
    capture.check()?;
    capture.check_values()?;
    Ok((value, capture))
}

// No instrumented verifier or worker calls here. This is a read-only
// replay after capture teardown, including failed assertions and all
// workers that finished a probe without publishing the selected nonce.
fn work_digest(seed: &Seed, lo: u32, hi: u32) -> [u32; 8] {
    let mut input = [0; 10];
    input[..8].copy_from_slice(&seed.0);
    input[8] = lo;
    input[9] = hi;
    crate::Blake2sTranscript::<false>::commit_initial(&input).0
}

impl ProbeCapture {
    fn check_values(&self) -> Result<(), AttemptError> {
        use AttemptError::Incomplete;
        for obs in &self.observations {
            match *obs {
                Observation::Probe {
                    start,
                    packet: [_, lo, hi, raw, flag],
                } => {
                    let launch = self.log.starts.get(start).ok_or(Incomplete)?;
                    let word = work_digest(&launch.seed, lo, hi)[0];
                    let threshold = u32::MAX.checked_shr(launch.bits).unwrap_or(0);
                    if launch.bits > 32 || raw != word || flag != u32::from(word <= threshold) {
                        return Err(Incomplete);
                    }
                }
                Observation::Digest { event, words } => {
                    let Some(Event::Verification { seed, nonce, bits }) =
                        self.log.events.get(event)
                    else {
                        return Err(Incomplete);
                    };
                    // A rejected verifier call still records its entire digest.
                    if *bits > 32
                        || words != work_digest(seed, *nonce as u32, (*nonce >> 32) as u32)
                    {
                        return Err(Incomplete);
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }
}

const BLOCK: u64 = 1 << 16;

// A worker can have a live block, an unpublished success or a terminal
// observation. The launch's shared value changes only at publication.
#[derive(Default)]
struct Lane {
    until: u64,
    success: Option<u64>,
    done: bool,
}

struct Controls {
    lanes: Vec<Lane>,
    result: u64,
    cap: u64,
}

impl Controls {
    fn new(report: &Search) -> Self {
        let n = report.prefixes.len();
        let parallel = report.bits > BLOCK.trailing_zeros();
        let cap = (u64::MAX - 1) / n as u64 / BLOCK * BLOCK;
        Self {
            lanes: if parallel {
                (0..n).map(|_| Lane::default()).collect()
            } else {
                vec![]
            },
            result: u64::MAX,
            cap,
        }
    }

    fn poll(&mut self, worker: u64, count: u64, base: u64, observed: u64) -> Option<()> {
        let n = self.lanes.len() as u64;
        let l = self.lanes.get_mut(usize::try_from(worker).ok()?)?;
        if observed != self.result
            || l.done
            || l.success.is_some()
            || count != l.until
            || count >= self.cap
            || (count / BLOCK * n + worker) * BLOCK != base
        {
            return None;
        }
        l.done = if cfg!(feature = "deterministic_pow") {
            observed <= base
        } else {
            observed != u64::MAX
        };
        if !l.done {
            l.until += BLOCK;
        }
        Some(())
    }

    fn publish(&mut self, worker: u64, nonce: u64, previous: u64) -> Option<()> {
        let l = self.lanes.get_mut(usize::try_from(worker).ok()?)?;
        if l.done || l.success.take() != Some(nonce) || previous != self.result {
            return None;
        }
        if cfg!(feature = "deterministic_pow") || previous == u64::MAX {
            self.result = previous.min(nonce);
        }
        l.done = true;
        Some(())
    }

    fn finished(&self, report: &Search) -> bool {
        self.lanes.is_empty()
            || (self.result == report.winner
                && self
                    .lanes
                    .iter()
                    .zip(&report.prefixes)
                    .all(|(l, n)| l.success.is_none() && (l.done || *n == self.cap)))
    }
}

impl ProbeCapture {
    // In addition to aggregate counts, require exactly the worker-local
    // schedule of the corresponding launch, up to its own first success.
    fn check(&self) -> Result<(), AttemptError> {
        use AttemptError::Incomplete;
        let mut probes: Vec<Vec<u64>> = Vec::new();
        let mut controls = Vec::new();
        let mut digests = vec![None; self.log.events.len()];
        let mut reports = vec![None; self.log.events.len()];
        let mut winners = vec![None; self.log.starts.len()];
        for (i, launch) in self.log.starts.iter().enumerate() {
            let report = reports
                .get_mut(launch.report.ok_or(Incomplete)?)
                .ok_or(Incomplete)?;
            if report.replace(i).is_some() {
                return Err(Incomplete);
            }
        }
        let mut events = 0;
        let mut pending = std::collections::BTreeMap::new();
        for (pos, item) in self.observations.iter().enumerate() {
            match *item {
                Observation::Start(index) => {
                    if index != probes.len() {
                        return Err(Incomplete);
                    }
                    let (_, report) = self.search(index).ok_or(Incomplete)?;
                    probes.push(vec![0; report.prefixes.len()]);
                    controls.push(Controls::new(report));
                }
                Observation::Poll {
                    start,
                    worker,
                    base,
                    observed,
                } => {
                    let lane = usize::try_from(worker).map_err(|_| Incomplete)?;
                    let count = *probes
                        .get(start)
                        .and_then(|ls| ls.get(lane))
                        .ok_or(Incomplete)?;
                    if events > self.log.starts[start].verification.ok_or(Incomplete)?
                        || pending.contains_key(&(start, worker as u32))
                    {
                        return Err(Incomplete);
                    }
                    controls[start]
                        .poll(worker, count, base, observed)
                        .ok_or(Incomplete)?;
                }
                Observation::Publish {
                    start,
                    worker,
                    nonce,
                    previous,
                } => {
                    let gate = controls.get_mut(start).ok_or(Incomplete)?;
                    if events > self.log.starts[start].verification.ok_or(Incomplete)? {
                        return Err(Incomplete);
                    }
                    gate.publish(worker, nonce, previous).ok_or(Incomplete)?;
                }
                Observation::Probe {
                    start,
                    packet: [worker, lo, hi, word, pass],
                } => {
                    let lanes = probes.get_mut(start).ok_or(Incomplete)?;
                    let (_, report) = self.search(start).ok_or(Incomplete)?;
                    let nonce = u64::from(lo) | (u64::from(hi) << 32);
                    let lane = worker as usize;
                    let local = lanes.get_mut(lane).ok_or(Incomplete)?;
                    if let Some(l) = controls[start].lanes.get(lane) {
                        if l.done || l.success.is_some() || *local >= l.until {
                            return Err(Incomplete);
                        }
                    }
                    let threshold = u32::MAX.checked_shr(report.bits).unwrap_or(0);
                    if pending.insert((start, worker), pos).is_some()
                        || events > self.log.starts[start].verification.ok_or(Incomplete)?
                        || report.position(nonce) != (lane, *local)
                        || pass != u32::from(word <= threshold)
                        || pass != u32::from(report.passing_nonces[lane] == Some(nonce))
                    {
                        return Err(Incomplete);
                    }
                    if nonce == report.winner && winners[start].replace(word).is_some() {
                        return Err(Incomplete);
                    }
                    *local = local.checked_add(1).ok_or(AttemptError::Overflow)?;
                }
                Observation::Complete(id) => {
                    let Some(Observation::Probe { start, packet, .. }) = self.observations.get(id)
                    else {
                        return Err(Incomplete);
                    };
                    if pending.remove(&(*start, packet[0])) != Some(id)
                        || events > self.log.starts[*start].verification.ok_or(Incomplete)?
                    {
                        return Err(Incomplete);
                    }
                    if packet[4] == 1 {
                        if let Some(l) = controls[*start].lanes.get_mut(packet[0] as usize) {
                            l.success = Some(u64::from(packet[1]) | (u64::from(packet[2]) << 32));
                        }
                    }
                }
                Observation::Event(index) => {
                    if index != events || index >= self.log.events.len() {
                        return Err(Incomplete);
                    }
                    if let Some(start) = reports[index] {
                        let v = self.log.starts[start].verification.ok_or(Incomplete)?;
                        // Match the actual finalizer before publishing this search.
                        let first = winners[start].ok_or(Incomplete)?;
                        if digests.get(v) != Some(&Some(first)) {
                            return Err(Incomplete);
                        }
                    }
                    events += 1;
                }
                Observation::Digest { event, words } => {
                    if event >= events || digests[event].is_some() {
                        return Err(Incomplete);
                    }
                    let Event::Verification { .. } = self.log.events[event] else {
                        return Err(Incomplete);
                    };
                    digests[event] = Some(words[0]);
                }
            }
        }
        if !pending.is_empty()
            || events != self.log.events.len()
            || probes.len() != self.log.starts.len()
            || self
                .log
                .events
                .iter()
                .zip(&digests)
                .any(|(e, seen)| matches!(e, Event::Verification { .. }) != seen.is_some())
        {
            return Err(Incomplete);
        }
        for (i, lanes) in probes.iter().enumerate() {
            let (_, report) = self.search(i).ok_or(Incomplete)?;
            if lanes != &report.prefixes || !controls[i].finished(report) {
                return Err(Incomplete);
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pow::audit::{Counts, Start as LaunchStart};
    use crate::pow::Role;

    #[test]
    fn digest_uses_both_nonce_limbs() {
        let seed = Seed([0, 1, 2, 3, 4, 5, 6, 7]);
        // Python hashlib.blake2s over struct.pack("<8IQ", *range(8), nonce).
        for (nonce, expected) in [
            (
                0xffff_ffff_u64,
                [
                    2959807207, 462837673, 32493310, 415772666, 2862804851, 2194428009, 132126406,
                    3173483733,
                ],
            ),
            (
                0x1_0000_0000,
                [
                    978958291, 3321593211, 624448376, 878703731, 3012959868, 2711746401, 820682926,
                    759100642,
                ],
            ),
            (
                0x1_0000_0001,
                [
                    917723956, 3693215282, 2616150804, 2548853592, 1887843554, 1157056354,
                    1476381475, 874518968,
                ],
            ),
        ] {
            let lo = nonce as u32;
            let hi = (nonce >> 32) as u32;
            assert_eq!(work_digest(&seed, lo, hi), expected);
            assert_ne!(work_digest(&seed, lo, hi ^ 1), expected);
        }
    }

    #[test]
    fn replay_keeps_every_occurrence_and_rejected_digest() {
        use super::Event as Entry;
        use Observation::*;
        // Two callers use the same key. They complete and report in reverse
        // order. A separate failed check refers to the first discarded nonce.
        let seed = Seed([0, 1, 2, 3, 4, 5, 6, 7]);
        let launch = |v| LaunchStart {
            caller: std::thread::current().id(),
            job: None,
            seed,
            bits: 9,
            workers: 1,
            role: Role::Lookup,
            verification: Some(v),
            report: Some(v + 1),
        };
        let mut counts = [Counts::default(); 33];
        counts[9] = Counts {
            candidates: 228,
            passing_candidates: 2,
            verifications: 3,
        };
        let mut events = vec![];
        let mut observations = vec![Start(0), Start(1)];
        for n in 0..=113 {
            let raw = work_digest(&seed, n, 0)[0];
            let ticket = observations.len();
            for start in 0..2 {
                observations.push(Probe {
                    start,
                    packet: [0, n, 0, raw, u32::from(n == 113)],
                });
            }
            observations.extend([Complete(ticket + 1), Complete(ticket)]);
        }
        for _ in 0..2 {
            let v = events.len();
            events.push(Entry::Verification {
                seed,
                nonce: 113,
                bits: 9,
            });
            events.push(Entry::Search {
                seed,
                report: Search {
                    bits: 9,
                    prefixes: vec![114],
                    passing_nonces: vec![Some(113)],
                    winner: 113,
                },
            });
            observations.extend([
                Event(v),
                Digest {
                    event: v,
                    words: work_digest(&seed, 113, 0),
                },
                Event(v + 1),
            ]);
        }
        events.push(Entry::Verification {
            seed,
            nonce: 0,
            bits: 9,
        });
        observations.extend([
            Event(4),
            Digest {
                event: 4,
                words: work_digest(&seed, 0, 0),
            },
        ]);
        let mut trace = ProbeCapture {
            log: Capture {
                owners: None,
                starts: vec![launch(2), launch(0)],
                counts,
                events,
                markers: vec![],
                jobs: 0,
            },
            observations,
        };
        trace.log.checked_attempts().unwrap();
        trace.check().unwrap();
        trace.check_values().unwrap();
        // The altered discarded word still fails the predicate. Structural
        // checks and the other occurrence of the same key cannot detect it.
        let flip = |item: &mut Observation| {
            let Probe { packet, .. } = item else { panic!() };
            packet[3] ^= 1;
        };
        flip(&mut trace.observations[3]);
        trace.check().unwrap();
        assert_eq!(trace.check_values(), Err(AttemptError::Incomplete));
        flip(&mut trace.observations[3]);
        let last = trace.observations.len() - 1;
        for (index, from) in [(last - 3, 1), (last, 0)] {
            for limb in from..8 {
                let change = |item: &mut Observation| {
                    let Digest { words, .. } = item else { panic!() };
                    words[limb] ^= 1;
                };
                change(&mut trace.observations[index]);
                trace.check().unwrap();
                assert_eq!(trace.check_values(), Err(AttemptError::Incomplete));
                change(&mut trace.observations[index]);
            }
        }
        trace.check_values().unwrap();
        trace.log.starts[0].verification = Some(0);
        assert_eq!(trace.log.checked_attempts(), Err(AttemptError::Incomplete));
        trace.log.starts[0].verification = Some(2);
        trace.log.starts[1].report = Some(3);
        assert_eq!(trace.log.checked_attempts(), Err(AttemptError::Incomplete));
    }

    #[test]
    fn separate_workers_must_complete_before_finalization() {
        use Observation::*;
        let seed = Seed([0; 8]);
        let report = Search {
            bits: 19,
            prefixes: vec![1, 1],
            passing_nonces: vec![Some(0), Some(65536)],
            winner: 0,
        };
        let mut counts = [Counts::default(); 33];
        counts[19] = Counts {
            candidates: 2,
            passing_candidates: 2,
            verifications: 1,
        };
        let mut trace = ProbeCapture {
            log: Capture {
                owners: None,
                starts: vec![LaunchStart {
                    caller: std::thread::current().id(),
                    job: None,
                    seed,
                    bits: 19,
                    workers: 2,
                    role: Role::Memory(Some(1)),
                    verification: Some(0),
                    report: Some(1),
                }],
                counts,
                events: vec![
                    super::Event::Verification {
                        seed,
                        nonce: 0,
                        bits: 19,
                    },
                    super::Event::Search { seed, report },
                ],
                markers: vec![],
                jobs: 0,
            },
            // Synthetic scheduling control. Digest values are test inputs.
            observations: vec![
                Start(0),
                Poll {
                    start: 0,
                    worker: 0,
                    base: 0,
                    observed: u64::MAX,
                },
                Poll {
                    start: 0,
                    worker: 1,
                    base: BLOCK,
                    observed: u64::MAX,
                },
                Probe {
                    start: 0,
                    packet: [0, 0, 0, 123, 1],
                },
                Probe {
                    start: 0,
                    packet: [1, 65536, 0, 456, 1],
                },
                Complete(3),
                Complete(4),
                Publish {
                    start: 0,
                    worker: 0,
                    nonce: 0,
                    previous: u64::MAX,
                },
                Publish {
                    start: 0,
                    worker: 1,
                    nonce: BLOCK,
                    previous: 0,
                },
                Event(0),
                Digest {
                    event: 0,
                    words: [123; 8],
                },
                Event(1),
            ],
        };
        trace.log.checked_attempts().unwrap();
        trace.check().unwrap();
        for (i, j) in [(1, 3), (5, 7), (6, 9), (7, 8), (10, 11)] {
            trace.observations.swap(i, j);
            assert_eq!(trace.check(), Err(AttemptError::Incomplete));
            trace.observations.swap(i, j);
        }
        trace.observations[10] = Digest {
            event: 0,
            words: [122; 8],
        };
        assert_eq!(trace.check(), Err(AttemptError::Incomplete));
        trace.observations[10] = Digest {
            event: 0,
            words: [123; 8],
        };
        trace.observations[6] = Complete(3);
        assert_eq!(trace.check(), Err(AttemptError::Incomplete));
        trace.observations[6] = Complete(4);
        trace.observations[4] = Probe {
            start: 0,
            packet: [1, 65536, 0, 456, 0],
        };
        assert_eq!(trace.check(), Err(AttemptError::Incomplete));
    }
}
