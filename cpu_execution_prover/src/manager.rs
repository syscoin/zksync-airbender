//! One thread that serves whichever active batch has a ready request.

use crate::jobs::CpuJobs;
use crate::precomputations::CpuCircuitPrecomputations;
use crossbeam_channel::{unbounded, Receiver, Select, Sender};
use execution_prover::messages::{WorkBatch, WorkerResult};
use execution_prover::spawn_abort_on_panic;
use execution_prover_model::allocator::CpuTraceAllocator;
use std::collections::HashMap;
use std::sync::Arc;
use std::thread::JoinHandle;
use worker::Worker;

type Batch = WorkBatch<CpuTraceAllocator, CpuCircuitPrecomputations>;

// The original endpoints move together with their owner. Drop the audit
// reference before disconnecting the result sender at batch retirement.
struct Submission {
    #[cfg(feature = "pow_audit")]
    owner: Option<execution_prover::delivery::Batch>,
    batch: Batch,
}

pub(crate) struct CpuManager {
    batches: Option<Sender<Submission>>,
    thread: Option<JoinHandle<()>>,
}

impl CpuManager {
    pub(crate) fn new(worker: Arc<Worker>) -> Self {
        let (sender, receiver) = unbounded();
        let thread = spawn_abort_on_panic("cpu-exec-manager".to_owned(), move || {
            serve(worker, receiver)
        });
        Self {
            batches: Some(sender),
            thread: Some(thread),
        }
    }

    pub(crate) fn send_batch(&self, batch: Batch) {
        self.enqueue(Submission {
            #[cfg(feature = "pow_audit")]
            owner: None,
            batch,
        });
    }

    #[cfg(feature = "pow_audit")]
    pub(crate) fn send_recorded(&self, batch: Batch, owner: execution_prover::delivery::Batch) {
        self.enqueue(Submission {
            owner: Some(owner),
            batch,
        });
    }

    fn enqueue(&self, batch: Submission) {
        self.batches
            .as_ref()
            .expect("CPU manager batch sender must exist before shutdown")
            .send(batch)
            .expect("CPU manager batch channel closed before all work was submitted");
    }
}

impl Drop for CpuManager {
    fn drop(&mut self) {
        drop(self.batches.take().unwrap());
        self.thread.take().unwrap().join().unwrap();
    }
}

fn serve(worker: Arc<Worker>, batches: Receiver<Submission>) {
    let mut jobs = CpuJobs::default();
    let mut batches = Some(batches);
    let mut active: HashMap<u64, Submission> = HashMap::new();
    while batches.is_some() || !active.is_empty() {
        let mut select = Select::new();
        let batches_index = batches.as_ref().map(|receiver| select.recv(receiver));
        let request_indexes: HashMap<usize, u64> = active
            .iter()
            .map(|(&batch_id, submission)| (select.recv(&submission.batch.receiver), batch_id))
            .collect();
        let op = select.select();
        let index = op.index();
        if batches_index == Some(index) {
            match op.recv(batches.as_ref().unwrap()) {
                Ok(submission) => {
                    let batch_id = submission.batch.batch_id;
                    let previous = active.insert(batch_id, submission);
                    assert!(previous.is_none(), "batch {batch_id} is already active");
                }
                Err(_) => batches = None,
            }
            continue;
        }
        let batch_id = request_indexes[&index];
        let submission = &active[&batch_id];
        match op.recv(&submission.batch.receiver) {
            Ok(request) => {
                #[cfg(feature = "pow_audit")]
                let (result, sent) = worker.pool.install(|| {
                    let executing = submission.owner.as_ref().and_then(|o| o.enter(&request));
                    let result = jobs.execute(request, &worker);
                    let sent = executing.and_then(|guard| guard.returned(&result));
                    (result, sent)
                });
                #[cfg(not(feature = "pow_audit"))]
                let result = worker.pool.install(|| jobs.execute(request, &worker));
                submission
                    .batch
                    .sender
                    .send(WorkerResult::BackendWorkResult(result))
                    .expect("CPU manager result channel closed before the batch retired");
                #[cfg(feature = "pow_audit")]
                if let Some(sent) = sent {
                    sent.confirm();
                }
            }
            Err(_) => {
                active.remove(&batch_id);
            }
        }
    }
}
