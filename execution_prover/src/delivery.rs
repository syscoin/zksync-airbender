//! Private link between the two exported memory families and the original
//! CPU request, callback, result channel and insertion. Capture only in
//! an isolated process. The order of callbacks need not be issue order.
use crate::messages::{WorkRequest, WorkResult};
use crate::upstream::MerkleTreeCapVarLength;
use crate::{join_per_coset_caps, ProofProfile};
use execution_prover_model::circuit_type::{
    CircuitType, DelegationCircuitType, UnrolledCircuitType,
};
use fft::GoodAllocator;
use prover::transcript::pow::audit::{owners::Origin, Capture, Quota};
use std::cell::RefCell;
use std::sync::{Arc, Mutex};
use trace_and_split::memory_export::{self, Error, Family, Job, Layout, Part, CHUNK_ROWS};

/// Dimensions borrowed at CPU commitment time, independently of the
/// layout header supplied by the streaming callbacks.
#[derive(Clone, Copy)]
pub struct Geometry {
    pub rows: usize,
    pub circuit_rows: usize,
    pub width: usize,
    pub ram: usize,
    pub sets: usize,
    pub lde: usize,
    pub cap_size: usize,
    pub separate: bool,
}

/// F09D header followed by 128 words in natural coset order. A row is
/// local to one capture. Do not include it in public artifacts.
pub type Row = [u32; 144];

struct Entry {
    owner: usize,
    job: Job,
    executing: bool,
    issued: bool,
    geometry: Option<Geometry>,
    layout: Option<Layout>,
    next: usize,
    flat: Option<Vec<[u32; 8]>>,
    result: Option<Vec<u32>>,
    sent: bool,
    inserted: Option<usize>,
}

impl Entry {
    fn record(&mut self, layout: Layout, part: &Part<'_>) -> Option<()> {
        let g = self.geometry?;
        if self.job != layout.job
            || self.flat.is_some()
            || layout.rows != g.rows
            || layout.columns != g.width
            || layout.active_rows > g.rows
            || *self.layout.get_or_insert(layout) != layout
        {
            return None;
        }
        match part {
            Part::Cells { start, data } => {
                if *start != self.next
                    || *start >= g.rows
                    || data.len() != g.width.checked_mul(4 * CHUNK_ROWS)?
                {
                    return None;
                }
                self.next = start.checked_add(CHUNK_ROWS)?;
            }
            Part::Cap(cap) => {
                if self.next != g.rows || cap.len() != g.cap_size {
                    return None;
                }
                self.flat = Some(cap.to_vec());
            }
        }
        Some(())
    }

    fn natural(&self, caps: &[MerkleTreeCapVarLength]) -> Option<Vec<u32>> {
        let g = self.geometry?;
        if caps.len() != g.lde
            || caps.iter().any(|c| c.cap.len() != 16 / g.lde)
            || join_per_coset_caps(caps).cap != *self.flat.as_ref()?
        {
            return None;
        }
        Some(
            caps.iter()
                .flat_map(|c| c.cap.iter().flatten().copied())
                .collect(),
        )
    }

    fn row(self, issue: usize) -> Option<Row> {
        let g = self.geometry?;
        let l = self.layout?;
        if !self.issued || !self.sent || !self.executing {
            return None;
        }
        let narrow = |n| u32::try_from(n).ok();
        let mut row = [0; 144];
        row[..16].copy_from_slice(&[
            u32::from_le_bytes(*b"F09D"),
            narrow(self.owner)?,
            narrow(issue)?,
            narrow(self.inserted?)?,
            narrow(l.occurrence)?,
            l.job.batch as u32,
            (l.job.batch >> 32) as u32,
            narrow(l.job.sequence)?,
            match l.job.family {
                Family::Unified => 128,
                Family::Blake2WithCompression => 1991,
            },
            narrow(l.active_rows)?,
            narrow(g.rows)?,
            narrow(g.width)?,
            narrow(g.ram)?,
            narrow(g.sets)?,
            narrow(g.lde)?,
            narrow(g.cap_size)?,
        ]);
        row[16..].copy_from_slice(&self.result?);
        Some(row)
    }
}

struct Journal {
    quota: Quota,
    origins: Vec<Origin>,
    pending: Option<(usize, u64, u64)>,
    completed: usize,
    entries: Vec<Entry>,
    inserted: usize,
    failed: bool,
}

#[derive(Clone)]
struct Log(Arc<Mutex<Journal>>);

impl Log {
    // Propagate the first missing transition to the whole projection.
    // No channel, pool operation or user callback runs under this lock.
    fn update<T>(&self, f: impl FnOnce(&mut Journal) -> Option<T>) -> Option<T> {
        let mut j = self.0.lock().unwrap();
        if j.failed {
            return None;
        }
        let r = f(&mut j);
        j.failed = r.is_none();
        r
    }
}

thread_local! {
    // Registration runs on the dispatch thread. The backend transports
    // the owner explicitly and populates CURRENT on the executing worker.
    static REGISTER: RefCell<Option<Log>> = const { RefCell::new(None) };
    static CURRENT: RefCell<Option<Slot>> = const { RefCell::new(None) };
}

struct Reset;
impl Drop for Reset {
    fn drop(&mut self) {
        REGISTER.take();
    }
}

pub struct Deliveries {
    origins: Vec<Origin>,
    rows: Vec<Row>,
}

impl Deliveries {
    /// Compare capture identity as well as the contiguous ordinals. A
    /// repeated batch with identical snapshots cannot use an old receipt.
    pub fn checked(self, capture: &Capture) -> Option<Vec<Row>> {
        let records = capture.registrations().ok()?;
        (self.origins.len() == records.upper()
            && self
                .origins
                .iter()
                .enumerate()
                .all(|(i, origin)| records.contains(origin, i)))
        .then_some(self.rows)
    }
}

pub fn capture<T>(
    quota: Quota,
    handler: impl for<'a> Fn(Layout, Part<'a>) -> bool + Send + Sync + 'static,
    run: impl FnOnce() -> T,
) -> Result<(T, Deliveries), Error> {
    if REGISTER.with_borrow(Option::is_some) {
        return Err(Error::Busy);
    }
    let log = Log(Arc::new(Mutex::new(Journal {
        quota,
        origins: Vec::new(),
        pending: None,
        completed: 0,
        entries: Vec::new(),
        inserted: 0,
        failed: false,
    })));
    REGISTER.set(Some(log.clone()));
    let reset = Reset;
    let sink = log.clone();
    let (result, count) = memory_export::capture(
        move |layout, part| observe(&sink, layout, &part) && handler(layout, part),
        run,
    )?;
    drop(reset);
    let deliveries = close(log, count).ok_or(Error::Incomplete)?;
    Ok((result, deliveries))
}

fn close(log: Log, count: usize) -> Option<Deliveries> {
    let j = Arc::try_unwrap(log.0).ok()?.into_inner().ok()?;
    if j.failed
        || j.pending.is_some()
        || j.completed != j.origins.len()
        || count == 0
        || count != j.entries.len()
        || count != j.inserted
    {
        return None;
    }
    let mut seen = vec![false; count];
    let mut rows = Vec::with_capacity(count);
    for (i, entry) in j.entries.into_iter().enumerate() {
        let slot = seen.get_mut(entry.layout?.occurrence)?;
        if std::mem::replace(slot, true) {
            return None;
        }
        rows.push(entry.row(i)?);
    }
    Some(Deliveries {
        origins: j.origins,
        rows,
    })
}

/// Moves with the original request receiver and result sender. It never
/// retains a clone of either channel endpoint.
#[derive(Clone)]
pub struct Batch {
    log: Log,
    owner: usize,
    batch: u64,
}

/// The pipeline opens one binding after matching the registered input.
/// The producing call must claim it before submitting its fresh channels.
pub fn dispatch(index: usize, batch: u64, binary: u64) {
    if let Some(log) = REGISTER.with_borrow(Clone::clone) {
        log.update(|j| {
            if j.completed != index
                || j.pending.is_some()
                || j.origins.len() != index
                || index >= j.quota.programs
            {
                return None;
            }
            j.pending = Some((index, batch, binary));
            Some(())
        });
    }
}

pub fn finish_dispatch(index: usize) {
    if let Some(log) = REGISTER.with_borrow(Clone::clone) {
        log.update(|j| {
            if j.pending.is_some()
                || j.completed != index
                || index.checked_add(1)? != j.origins.len()
            {
                return None;
            }
            j.completed += 1;
            Some(())
        });
    }
}

pub(crate) fn attach(origin: Origin, batch: u64, binary: usize) -> Option<Batch> {
    let log = REGISTER.with_borrow(Clone::clone)?;
    let owner = log.update(|j| {
        let i = j.origins.len();
        if j.pending.take()? != (i, batch, u64::try_from(binary).ok()?) {
            return None;
        }
        j.origins.push(origin);
        Some(i)
    })?;
    Some(Batch { log, owner, batch })
}

fn job(batch: u64, circuit: CircuitType, sequence: usize) -> Option<Job> {
    let family = match circuit {
        CircuitType::Unrolled(UnrolledCircuitType::Unified) => Family::Unified,
        CircuitType::Delegation(DelegationCircuitType::Blake2WithCompression) => {
            Family::Blake2WithCompression
        }
        _ => return None,
    };
    Some(Job {
        batch,
        sequence,
        family,
    })
}

fn requested<A: GoodAllocator, P>(request: &WorkRequest<A, P>) -> Option<(Job, ProofProfile)> {
    let WorkRequest::MemoryCommitment(r) = request else {
        return None;
    };
    Some((job(r.batch_id, r.circuit_type, r.sequence_id)?, r.profile))
}

impl Batch {
    pub(crate) fn invalidate(&self) {
        self.log.0.lock().unwrap().failed = true;
    }

    pub(crate) fn issue<A: GoodAllocator, P>(
        &self,
        request: &WorkRequest<A, P>,
    ) -> Option<Confirmation> {
        let (job, profile) = requested(request)?;
        let index = self.log.update(|j| {
            let index = j.entries.len();
            if index >= j.quota.components
                || self.batch != job.batch
                || profile != ProofProfile::Standard
                || j.entries
                    .iter()
                    .any(|e| e.owner == self.owner && e.job == job)
            {
                return None;
            }
            j.entries.push(Entry {
                owner: self.owner,
                job,
                executing: false,
                issued: false,
                geometry: None,
                layout: None,
                next: 0,
                flat: None,
                result: None,
                sent: false,
                inserted: None,
            });
            Some(index)
        })?;
        Some(Confirmation {
            slot: Slot {
                log: self.log.clone(),
                index,
            },
            returning: false,
        })
    }

    /// Called inside the worker pool on the actual dequeued request.
    pub fn enter<A: GoodAllocator, P>(&self, request: &WorkRequest<A, P>) -> Option<Executing> {
        let (job, profile) = requested(request)?;
        let index = self.log.update(|j| {
            let pos = j
                .entries
                .iter()
                .position(|e| e.owner == self.owner && e.job == job)?;
            let e = &mut j.entries[pos];
            if e.executing || profile != ProofProfile::Standard {
                return None;
            }
            e.executing = true;
            Some(pos)
        })?;
        let slot = Slot {
            log: self.log.clone(),
            index,
        };
        let previous = CURRENT.replace(Some(slot.clone()));
        Some(Executing {
            slot,
            previous,
            _bound: std::marker::PhantomData,
        })
    }

    pub(crate) fn inserted(
        &self,
        batch: u64,
        circuit: CircuitType,
        seq: usize,
        caps: &[MerkleTreeCapVarLength],
    ) {
        let Some(job) = job(batch, circuit, seq) else {
            return;
        };
        self.log.update(|j| {
            let e = j
                .entries
                .iter_mut()
                .find(|e| e.owner == self.owner && e.job == job)?;
            if e.inserted.is_some() || *e.result.as_ref()? != e.natural(caps)? {
                return None;
            }
            e.inserted = Some(j.inserted);
            j.inserted += 1;
            Some(())
        });
    }
}

#[derive(Clone)]
struct Slot {
    log: Log,
    index: usize,
}

impl Slot {
    fn apply(&self, f: impl FnOnce(&mut Entry) -> Option<()>) -> bool {
        self.log
            .update(|j| f(j.entries.get_mut(self.index)?))
            .is_some()
    }
}

/// Independent of the receiver. A receiver may already have inserted
/// the result when send() returns successfully.
#[must_use]
pub struct Confirmation {
    slot: Slot,
    returning: bool,
}
impl Confirmation {
    pub fn confirm(self) {
        self.slot.apply(|e| {
            let flag = if self.returning {
                &mut e.sent
            } else {
                &mut e.issued
            };
            (!std::mem::replace(flag, true)).then_some(())
        });
    }
}

#[must_use]
pub struct Executing {
    slot: Slot,
    previous: Option<Slot>,
    _bound: std::marker::PhantomData<*const ()>,
}

impl Drop for Executing {
    fn drop(&mut self) {
        CURRENT.set(self.previous.take());
    }
}

impl Executing {
    pub fn returned<A: GoodAllocator>(self, result: &WorkResult<A>) -> Option<Confirmation> {
        self.slot
            .apply(|e| {
                let WorkResult::MemoryCommitment(r) = result else {
                    return None;
                };
                if r.batch_id != e.job.batch
                    || job(r.batch_id, r.circuit_type, r.sequence_id)? != e.job
                    || e.result.is_some()
                {
                    return None;
                }
                e.result = Some(e.natural(&r.merkle_tree_caps)?);
                Some(())
            })
            .then(|| Confirmation {
                slot: self.slot.clone(),
                returning: true,
            })
    }
}

pub fn compiled(g: Geometry) {
    if let Some(s) = CURRENT.with_borrow(Clone::clone) {
        s.apply(|e| {
            if e.geometry.is_some()
                || !g.separate
                || g.rows == 0
                || g.circuit_rows != g.rows
                || g.cap_size != 16
                || !g.rows.is_multiple_of(CHUNK_ROWS)
            {
                return None;
            }
            let expected = match e.job.family {
                Family::Unified => (38, 3, 2, 4),
                Family::Blake2WithCompression => (225, 43, 0, 8),
            };
            if (g.width, g.ram, g.sets, g.lde) != expected {
                return None;
            }
            e.geometry = Some(g);
            Some(())
        });
    }
}

fn observe(log: &Log, layout: Layout, part: &Part<'_>) -> bool {
    CURRENT.with_borrow(|current| {
        current.as_ref().is_some_and(|slot| {
            Arc::ptr_eq(&log.0, &slot.log.0) && slot.apply(|e| e.record(layout, part))
        })
    })
}

// Only the CPU integration test needs to submit a standalone commitment
// without assembling a program proof. This creates no program artifact.
#[cfg(feature = "delivery-test")]
#[doc(hidden)]
pub fn test_submission<B: crate::backend::ExecutionBackend>(
    backend: &B,
    request: WorkRequest<B::Allocator, B::Precomputations>,
    handler: impl for<'a> Fn(Layout, Part<'a>) -> bool + Send + Sync + 'static,
) -> Row {
    use crate::messages::{WorkBatch, WorkerResult};
    use prover::transcript::pow::audit::{self, owners};
    let quota = Quota {
        programs: 1,
        components: 1,
        lookups: 0,
    };
    let batch_id = request.batch_id();
    let (capture, receipts) = capture(quota, handler, || {
        let ((), log) = audit::capture(2, || {
            owners::enable(1).unwrap();
            dispatch(0, batch_id, 0);
            let ticket = owners::reserve().unwrap();
            let owner = attach(ticket.origin(), batch_id, 0).unwrap();
            let (tx, receiver) = crossbeam_channel::unbounded();
            let (sender, rx) = crossbeam_channel::unbounded();
            backend.submit_recorded(
                WorkBatch {
                    batch_id,
                    receiver,
                    sender,
                },
                owner.clone(),
            );
            let sent = owner.issue(&request).unwrap();
            tx.send(request).unwrap();
            sent.confirm();
            drop(tx);
            let WorkerResult::BackendWorkResult(WorkResult::MemoryCommitment(r)) =
                rx.recv().unwrap()
            else {
                panic!("expected CPU memory commitment");
            };
            assert!(rx.recv().is_err());
            let mut slots = std::collections::BTreeMap::new();
            assert!(slots.insert(r.sequence_id, r.merkle_tree_caps).is_none());
            owner.inserted(
                r.batch_id,
                r.circuit_type,
                r.sequence_id,
                &slots[&r.sequence_id],
            );
            // This test has no program endpoints and never invokes a search.
            ticket.seal(vec![0]).unwrap();
            finish_dispatch(0);
        })
        .unwrap();
        log
    })
    .unwrap();
    let [row]: [Row; 1] = receipts.checked(&capture).unwrap().try_into().unwrap();
    row
}

#[cfg(test)]
pub(crate) static ISOLATED: Mutex<()> = Mutex::new(());
#[cfg(test)]
mod tests;
