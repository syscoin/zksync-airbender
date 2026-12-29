//! Optional per-call evidence for the full-round CPU audit. Separate issue
//! and completion positions preserve worker interleavings. The packet data
//! on an issue is available only once its matching completion is recorded.
use super::{AttemptError, Capture, Event, Search, Seed, ACTIVE};

/// Search indices refer to starts, not seeds. Identical launches are distinct.
/// Each packet is five little-endian u32s in the Lean probe decoder's order.
pub enum Observation {
    Start(usize),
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
    Ok((value, capture))
}

impl ProbeCapture {
    // In addition to aggregate counts, require exactly the worker-local
    // schedule of the corresponding launch, up to its own first success.
    fn check(&self) -> Result<(), AttemptError> {
        use AttemptError::Incomplete;
        let mut probes: Vec<Vec<u64>> = Vec::new();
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
            if lanes != &report.prefixes {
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
                Probe {
                    start: 0,
                    packet: [0, 0, 0, 123, 1],
                },
                Probe {
                    start: 0,
                    packet: [1, 65536, 0, 456, 1],
                },
                Complete(1),
                Complete(2),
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
        trace.observations.swap(6, 7);
        assert_eq!(trace.check(), Err(AttemptError::Incomplete));
        trace.observations.swap(6, 7);
        trace.observations[6] = Digest {
            event: 0,
            words: [122; 8],
        };
        assert_eq!(trace.check(), Err(AttemptError::Incomplete));
        trace.observations[6] = Digest {
            event: 0,
            words: [123; 8],
        };
        trace.observations.swap(4, 5);
        assert_eq!(trace.check(), Err(AttemptError::Incomplete));
        trace.observations.swap(4, 5);
        trace.observations[4] = Complete(1);
        assert_eq!(trace.check(), Err(AttemptError::Incomplete));
        trace.observations[4] = Complete(2);
        trace.observations[2] = Probe {
            start: 0,
            packet: [1, 65536, 0, 456, 0],
        };
        assert_eq!(trace.check(), Err(AttemptError::Incomplete));
    }
}
