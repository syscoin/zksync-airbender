//! Private streaming evidence for the separate CPU memory commitments.
//! Consume each slice before returning. Discard the entire run on any error,
//! including proving failures and missing commitments in the caller inventory.
use prover::field::PrimeField;
use std::cell::RefCell;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed};
use std::sync::{Arc, Mutex};

pub const CHUNK_ROWS: usize = 4096;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Family {
    Unified,
    Blake2WithCompression,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Job {
    pub batch: u64,
    pub sequence: usize,
    pub family: Family,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Layout {
    pub job: Job,
    /// Separate occurrences even if batch, family and sequence recur.
    pub occurrence: usize,
    pub active_rows: usize,
    pub rows: usize,
    pub columns: usize,
}

pub enum Part<'a> {
    /// Column-major within this chunk, with raw Montgomery words in LE32.
    Cells { start: usize, data: &'a [u8] },
    /// The flat cap returned from committing these columns.
    Cap(&'a [[u32; 8]]),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Busy,
    Incomplete,
    Empty,
}

type Handler = dyn for<'a> Fn(Layout, Part<'a>) -> bool + Send + Sync;

struct Capture {
    handler: Box<Handler>,
    issued: AtomicUsize,
    completed: AtomicUsize,
    failed: AtomicBool,
}

static ACTIVE: Mutex<Option<Arc<Capture>>> = Mutex::new(None);

enum Dispatch {
    Pending(Job, Arc<Capture>),
    Issued(Arc<Capture>),
}

thread_local! {
    static JOB: RefCell<Option<Dispatch>> = const { RefCell::new(None) };
}

struct Reset(bool);
impl Drop for Reset {
    fn drop(&mut self) {
        if self.0 {
            ACTIVE.lock().unwrap().take();
        }
    }
}

/// A distinct process-wide scope for private witness data. Invoke with no
/// outstanding jobs and join all participating workers before returning.
/// Handlers can run concurrently. Returning false fails the whole scope.
/// No trace is written to disk or included in an ordinary proof artifact.
pub fn capture<T>(
    handler: impl for<'a> Fn(Layout, Part<'a>) -> bool + Send + Sync + 'static,
    run: impl FnOnce() -> T,
) -> Result<(T, usize), Error> {
    let mut slot = ACTIVE.lock().unwrap();
    if slot.is_some() {
        return Err(Error::Busy);
    }
    *slot = Some(Arc::new(Capture {
        handler: Box::new(handler),
        issued: AtomicUsize::new(0),
        completed: AtomicUsize::new(0),
        failed: AtomicBool::new(false),
    }));
    drop(slot);
    let mut reset = Reset(true);
    let result = run();
    let log = ACTIVE.lock().unwrap().take().unwrap();
    // Release the guard without removing a subsequent caller's capture.
    reset.0 = false;
    let state = Arc::try_unwrap(log).map_err(|_| Error::Incomplete)?;
    let count = state.issued.into_inner();
    if state.failed.into_inner() || state.completed.into_inner() != count {
        return Err(Error::Incomplete);
    }
    if count == 0 {
        return Err(Error::Empty);
    }
    Ok((result, count))
}

/// Pass the original dispatch identity to the synchronous commitment
/// routine without deriving a slot from worker completion order.
#[must_use]
pub struct Scope {
    previous: Option<Dispatch>,
    thread_bound: std::marker::PhantomData<*const ()>,
}

impl Drop for Scope {
    fn drop(&mut self) {
        if let Some(Dispatch::Pending(_, state)) = JOB.replace(self.previous.take()) {
            state.failed.store(true, Relaxed);
        }
    }
}

pub fn bind(job: Option<Job>) -> Scope {
    // Bind the capture at dispatch so late jobs cannot attach to a new run.
    let dispatch = job.and_then(|j| {
        let state = ACTIVE.lock().unwrap().as_ref()?.clone();
        Some(Dispatch::Pending(j, state))
    });
    Scope {
        previous: JOB.replace(dispatch),
        thread_bound: std::marker::PhantomData,
    }
}

pub(crate) struct Pending {
    state: Arc<Capture>,
    layout: Layout,
}

impl Pending {
    pub(crate) fn finish(self, cap: &[[u32; 8]]) {
        if !cap.is_empty() && (self.state.handler)(self.layout, Part::Cap(cap)) {
            self.state.completed.fetch_add(1, Relaxed);
        } else {
            self.state.failed.store(true, Relaxed);
        }
    }
}

pub(crate) fn columns<F: PrimeField>(
    family: Family,
    active_rows: usize,
    rows: usize,
    columns: &[&[F]],
) -> Option<Pending> {
    let (job, state) = JOB.with_borrow_mut(|slot| match slot.as_ref()? {
        Dispatch::Issued(state) => {
            state.failed.store(true, Relaxed);
            None
        }
        Dispatch::Pending(job, state) => {
            let pair = (*job, state.clone());
            *slot = Some(Dispatch::Issued(state.clone()));
            Some(pair)
        }
    })?;
    let occurrence = state.issued.fetch_add(1, Relaxed);
    if job.family != family
        || rows == 0
        || active_rows > rows
        || !rows.is_multiple_of(CHUNK_ROWS)
        || columns.is_empty()
        || columns.iter().any(|c| c.len() != rows)
    {
        state.failed.store(true, Relaxed);
        return None;
    }
    let layout = Layout {
        job,
        occurrence,
        active_rows,
        rows,
        columns: columns.len(),
    };
    let mut data = Vec::with_capacity(CHUNK_ROWS * columns.len() * 4);
    for start in (0..rows).step_by(CHUNK_ROWS) {
        if state.failed.load(Relaxed) {
            return None;
        }
        data.clear();
        for col in columns {
            for word in &col[start..start + CHUNK_ROWS] {
                data.extend_from_slice(&word.as_u32_raw_repr().to_le_bytes());
            }
        }
        if !(state.handler)(layout, Part::Cells { start, data: &data }) {
            state.failed.store(true, Relaxed);
            return None;
        }
    }
    Some(Pending { state, layout })
}

#[cfg(test)]
mod tests {
    use super::*;
    use prover::field::baby_bear::base::BabyBearField as F;

    const UNIFIED: Job = Job {
        batch: 19,
        sequence: 0,
        family: Family::Unified,
    };
    const BLAKE: Job = Job {
        batch: 19,
        sequence: 1,
        family: Family::Blake2WithCompression,
    };

    fn sample(column: usize, row: usize) -> u32 {
        ((column + 1) * 65537 + 17 * row) as u32
    }

    // Full column counts with two chunks each. The missing final active row
    // distinguishes witness length from the physical row count.
    fn send(job: Job, width: usize) {
        let _job = bind(Some(job));
        let n = 2 * CHUNK_ROWS;
        let fields: Vec<Vec<_>> = (0..width)
            .map(|j| {
                (0..n)
                    .map(|i| F::from_u32_unchecked(sample(j, i)))
                    .collect()
            })
            .collect();
        let slices: Vec<_> = fields.iter().map(Vec::as_slice).collect();
        if let Some(p) = columns(job.family, n - 1, n, &slices) {
            p.finish(&[[job.sequence as u32; 8]; 16]);
        }
    }

    #[test]
    fn chunks_and_completion_are_one_capture() {
        let seen = Arc::new(Mutex::new(Vec::new()));
        let events = seen.clone();
        let (_, count) = capture(
            move |l, p| {
                assert_eq!(l.active_rows + 1, l.rows);
                let width = if l.job == UNIFIED { 38 } else { 225 };
                assert_eq!(l.columns, width);
                match p {
                    Part::Cells { start, data } => {
                        assert_eq!(data.len(), 4 * CHUNK_ROWS * width);
                        for (i, w) in data.as_chunks::<4>().0.iter().enumerate() {
                            let value = u64::from(sample(i / CHUNK_ROWS, start + i % CHUNK_ROWS));
                            let raw = (value << 32) % 2_013_265_921;
                            assert_eq!(u64::from(u32::from_le_bytes(*w)), raw);
                        }
                        events.lock().unwrap().push((l.occurrence, start));
                    }
                    Part::Cap(cap) => {
                        assert_eq!(cap, &[[l.job.sequence as u32; 8]; 16]);
                        events.lock().unwrap().push((l.occurrence, l.rows));
                    }
                }
                true
            },
            || {
                assert_eq!(capture(|_, _| true, || ()), Err(Error::Busy));
                std::thread::spawn(|| send(UNIFIED, 38)).join().unwrap();
                send(BLAKE, 225);
                send(UNIFIED, 38);
            },
        )
        .unwrap();
        assert_eq!(count, 3);
        let expected: Vec<_> = (0..3)
            .flat_map(|i| [0, CHUNK_ROWS, 2 * CHUNK_ROWS].map(|n| (i, n)))
            .collect();
        assert_eq!(*seen.lock().unwrap(), expected);
        assert_eq!(capture(|_, _| true, || ()), Err(Error::Empty));
        assert_eq!(
            capture(
                |_, p| !matches!(
                    p,
                    Part::Cells {
                        start: CHUNK_ROWS,
                        ..
                    }
                ),
                || send(UNIFIED, 2)
            ),
            Err(Error::Incomplete)
        );
        assert_eq!(
            capture(|_, p| !matches!(p, Part::Cap(_)), || send(UNIFIED, 2)),
            Err(Error::Incomplete)
        );
        let column = vec![F::from_u32_unchecked(0); CHUNK_ROWS];
        let start = || {
            let _scope = bind(Some(UNIFIED));
            columns(UNIFIED.family, 5, CHUNK_ROWS, &[&column])
        };
        assert_eq!(
            capture(|_, _| true, || drop(start())),
            Err(Error::Incomplete)
        );
        assert!(matches!(
            capture(|_, _| true, start),
            Err(Error::Incomplete)
        ));
        assert_eq!(
            capture(
                |_, _| true,
                || {
                    let _scope = bind(Some(BLAKE));
                    assert!(columns(UNIFIED.family, 0, CHUNK_ROWS, &[&column]).is_none());
                }
            ),
            Err(Error::Incomplete)
        );
        assert_eq!(
            capture(
                |_, _| true,
                || {
                    let _scope = bind(Some(UNIFIED));
                    assert!(
                        columns(UNIFIED.family, CHUNK_ROWS + 1, CHUNK_ROWS, &[&column]).is_none()
                    );
                }
            ),
            Err(Error::Incomplete)
        );
        assert_eq!(
            capture(
                |_, _| true,
                || {
                    send(UNIFIED, 1);
                    let _missing = bind(Some(BLAKE));
                }
            ),
            Err(Error::Incomplete)
        );
        assert_eq!(
            capture(
                |_, _| true,
                || {
                    let _duplicate = bind(Some(UNIFIED));
                    columns(UNIFIED.family, 5, CHUNK_ROWS, &[&column])
                        .unwrap()
                        .finish(&[[0; 8]]);
                    assert!(columns(UNIFIED.family, 5, CHUNK_ROWS, &[&column]).is_none());
                }
            ),
            Err(Error::Incomplete)
        );
        let _early = bind(Some(UNIFIED));
        assert_eq!(
            capture(
                |_, _| true,
                || {
                    assert!(columns(UNIFIED.family, 5, CHUNK_ROWS, &[&column]).is_none());
                }
            ),
            Err(Error::Empty)
        );
        assert!(std::panic::catch_unwind(|| capture(|_, _| true, || panic!("stop"))).is_err());
        assert_eq!(capture(|_, _| true, || send(UNIFIED, 1)), Ok(((), 1)));
    }
}
