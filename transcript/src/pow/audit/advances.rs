//! Chronology of full-round draw advances in a standalone caller. Store
//! worker offsets separately so that completion tickets keep their meaning.
use super::{capture_probes, AttemptError, ProbeCapture, Seed, ACTIVE};

pub(super) struct Draws {
    owner: std::thread::ThreadId,
    limit: usize,
    pending: Option<(u32, Seed)>,
    rows: Vec<[u32; 17]>,
}

pub(crate) fn begin<const REDUCED: bool>(seed: Seed) {
    if REDUCED {
        return;
    }
    let mut slot = ACTIVE.lock().unwrap();
    let Some(log) = slot.as_mut() else { return };
    let (Some(draws), Some(rec)) = (&mut log.draws, &log.recorder) else {
        return;
    };
    let Ok(tick) = u32::try_from(rec.observations.len()) else {
        log.truncated = true;
        return;
    };
    if draws.owner != std::thread::current().id()
        || draws.rows.len() >= draws.limit
        || draws.pending.is_some()
    {
        log.truncated = true;
        return;
    }
    draws.pending = Some((tick, seed));
}

pub(crate) fn end<const REDUCED: bool>(seed: Seed) {
    if REDUCED {
        return;
    }
    let mut slot = ACTIVE.lock().unwrap();
    let Some(log) = slot.as_mut() else { return };
    let (Some(draws), Some(rec)) = (&mut log.draws, &log.recorder) else {
        return;
    };
    let Some((tick, key)) = draws.pending.take() else {
        log.truncated = true;
        return;
    };
    // A worker event between entry and return prevents treating the
    // advance as one ordinary call at a single position.
    if draws.owner != std::thread::current().id() || tick as usize != rec.observations.len() {
        log.truncated = true;
        return;
    }
    let mut row = [0; 17];
    row[0] = tick;
    row[1..9].copy_from_slice(&key.0);
    row[9..].copy_from_slice(&seed.0);
    draws.rows.push(row);
}

/// Run on one caller in an isolated process and join the workers before
/// returning. Each row contains the number of preceding worker records,
/// the eight input words and the eight output words. Repeated offsets
/// preserve call order. Seed copies and seeded commitments are excluded.
pub fn capture_advances<T>(
    max_events: usize,
    max_probes: usize,
    max_advances: usize,
    run: impl FnOnce() -> T,
) -> Result<(T, ProbeCapture, Vec<[u32; 17]>), AttemptError> {
    let ((result, rows), probes) = capture_probes(max_events, max_probes, || {
        ACTIVE.lock().unwrap().as_mut().unwrap().draws = Some(Draws {
            owner: std::thread::current().id(),
            limit: max_advances,
            pending: None,
            rows: Vec::new(),
        });
        let result = run();
        let mut slot = ACTIVE.lock().unwrap();
        let log = slot.as_mut().unwrap();
        let draws = log.draws.take().unwrap();
        log.truncated |= draws.pending.is_some();
        (result, draws.rows)
    })?;
    Ok((result, probes, rows))
}
