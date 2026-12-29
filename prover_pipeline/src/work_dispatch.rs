//! Opt-in private snapshots at the actual prover backend boundary.
//! Keep bytes off the public artifact and the default CLI audit path.
use crate::{ExecutionKind, MachineType, ProofProfile, ProveRequest};
use std::cell::RefCell;

pub struct Evidence {
    pub config: crate::ProgramProverConfig,
    pub artifact: crate::ProofArtifact,
    pub trace: crate::work_history::Trace,
    pub steps: prover::transcript::pow::audit::TranscriptLog,
    pub calls: Vec<Call>,
}

pub struct Input {
    pub batch: u64,
    pub kind: ExecutionKind,
    pub machine: MachineType,
    pub bin: Vec<u32>,
    pub text: Vec<u32>,
    pub nd: Vec<u32>,
}

pub struct Call {
    pub input: Input,
    pub machines: usize,
    pub delegations: usize,
}

impl Call {
    /// The private header accompanies the three separate LE32 buffers in
    /// bin, text and nondeterminism order. Lengths count words, not bytes.
    pub fn header(&self) -> Option<[u32; 8]> {
        let i = &self.input;
        let tag = match (i.kind, i.machine) {
            (ExecutionKind::Unrolled, MachineType::FullUnsigned) => 0,
            (ExecutionKind::Unrolled, MachineType::Reduced) => 1,
            (ExecutionKind::Unified, MachineType::Reduced) => 2,
            _ => return None,
        };
        Some([
            i.batch as u32,
            (i.batch >> 32) as u32,
            tag,
            self.machines.try_into().ok()?,
            self.delegations.try_into().ok()?,
            i.bin.len().try_into().ok()?,
            i.text.len().try_into().ok()?,
            i.nd.len().try_into().ok()?,
        ])
    }
}

struct Session {
    batch: u64,
    max_calls: usize,
    remaining: usize,
    pending: Option<Input>,
    calls: Vec<Call>,
    failed: bool,
}

thread_local! {
    static CURRENT: RefCell<Option<Session>> = const { RefCell::new(None) };
}

impl Session {
    fn begin(&mut self, req: &ProveRequest<'_>) -> Option<()> {
        let allowed = match self.calls.len() {
            0 => (ExecutionKind::Unrolled, MachineType::FullUnsigned),
            1 => (ExecutionKind::Unrolled, MachineType::Reduced),
            _ => (ExecutionKind::Unified, MachineType::Reduced),
        };
        if self.pending.is_some()
            || self.calls.len() >= self.max_calls
            || req.batch_id != self.batch
            || req.profile != ProofProfile::Standard
            || (req.kind, req.machine) != allowed
        {
            return None;
        }
        for len in [req.bin.len(), req.text.len(), req.nd_words.len()] {
            self.remaining = self.remaining.checked_sub(len)?;
        }
        self.pending = Some(Input {
            batch: req.batch_id,
            kind: req.kind,
            machine: req.machine,
            bin: req.bin.to_vec(),
            text: req.text.to_vec(),
            nd: req.nd_words.clone(),
        });
        Some(())
    }

    fn finish(&mut self, machines: usize, delegations: usize) -> Option<()> {
        let input = self.pending.take()?;
        self.calls.push(Call {
            input,
            machines,
            delegations,
        });
        Some(())
    }

    fn checked(self, frames: usize) -> Result<Vec<Call>, String> {
        if self.failed || self.pending.is_some() || frames < 4 || frames != self.calls.len() {
            return Err("incomplete or mismatched CPU dispatches".into());
        }
        for (i, call) in self.calls.iter().enumerate().skip(3) {
            if (call.machines == 1 && call.delegations == 1) != (i + 1 == frames) {
                return Err("CPU dispatches differ from the convergence point".into());
            }
        }
        Ok(self.calls)
    }
}

fn record(f: impl FnOnce(&mut Session) -> Option<()>) {
    CURRENT.with_borrow_mut(|cell| {
        if let Some(s) = cell {
            if !s.failed && f(s).is_none() {
                s.failed = true;
            }
        }
    });
}

pub(super) fn begin(request: &ProveRequest<'_>) {
    record(|s| s.begin(request));
}

pub(super) fn finish(count: impl FnOnce() -> (usize, usize)) {
    record(|s| {
        let (machines, delegations) = count();
        s.finish(machines, delegations)
    });
}

struct Reset;
impl Drop for Reset {
    fn drop(&mut self) {
        CURRENT.take();
    }
}

pub(super) fn capture<T>(
    batch: u64,
    max_calls: usize,
    words: usize,
    f: impl FnOnce() -> Result<(T, usize), String>,
) -> Result<(T, Vec<Call>), String> {
    if CURRENT.with_borrow(Option::is_some) {
        return Err("nested CPU dispatch capture".into());
    }
    CURRENT.set(Some(Session {
        batch,
        max_calls,
        remaining: words,
        pending: None,
        calls: Vec::new(),
        failed: false,
    }));
    let _reset = Reset;
    let (value, frames) = f()?;
    let calls = CURRENT
        .take()
        .ok_or("missing CPU dispatches")?
        .checked(frames)?;
    Ok((value, calls))
}

#[cfg(test)]
mod tests {
    use super::*;
    const BATCH: u64 = 0x1020304050607080;
    const FUEL: usize = 5 * 6;
    fn send(i: usize, batch_id: u64, machine: MachineType, shape: (usize, usize)) {
        let req = ProveRequest {
            batch_id,
            kind: if i < 2 {
                ExecutionKind::Unrolled
            } else {
                ExecutionKind::Unified
            },
            machine,
            bin: &[0x11112222, 0x33334444],
            text: &[0x55556666],
            nd_words: vec![i as u32, 9, 8],
            profile: ProofProfile::Standard,
        };
        begin(&req);
        drop(req);
        finish(|| shape);
    }
    fn run() -> Result<((), usize), String> {
        for i in 0..5 {
            send(
                i,
                BATCH,
                if i == 0 {
                    MachineType::FullUnsigned
                } else {
                    MachineType::Reduced
                },
                if i == 4 { (1, 1) } else { (2, 1) },
            );
        }
        Ok(((), 5))
    }
    #[test]
    fn ordered_private_calls() {
        let (_, calls) = capture(BATCH, 5, FUEL, || {
            assert!(capture(BATCH, 5, FUEL, run).is_err());
            run()
        })
        .unwrap();
        assert_eq!(calls.len(), 5);
        for (i, c) in calls.iter().enumerate() {
            assert_eq!(c.input.batch, BATCH);
            assert_eq!(c.input.bin, [0x11112222, 0x33334444]);
            assert_eq!(c.input.text, [0x55556666]);
            assert_eq!(c.input.nd, [i as u32, 9, 8]);
            assert_eq!(c.machines, if i == 4 { 1 } else { 2 });
            assert_eq!(c.delegations, 1);
            let head = c.header().unwrap();
            assert_eq!(
                &head[..3],
                &[BATCH as u32, (BATCH >> 32) as u32, i.min(2) as u32]
            );
            assert_eq!(&head[3..], &[c.machines as u32, 1, 2, 1, 3]);
        }
        finish(|| panic!("inactive dispatch observation"));
    }
    #[test]
    fn incomplete_calls_do_not_escape() {
        assert!(capture(BATCH, 5, FUEL - 1, run).is_err());
        assert!(capture(BATCH, 4, FUEL, run).is_err());
        assert!(capture(BATCH + 1, 5, FUEL, run).is_err());
        assert!(capture(BATCH, 5, FUEL, || {
            run()?;
            Ok(((), 4))
        })
        .is_err());
        assert!(capture(BATCH, 5, FUEL, || {
            finish(|| (1, 1));
            run()
        })
        .is_err());
        assert!(capture(BATCH, 5, FUEL, || {
            send(0, BATCH, MachineType::Reduced, (1, 1));
            run()
        })
        .is_err());
        assert!(capture(BATCH, 6, FUEL + 6, || {
            run()?;
            send(5, BATCH, MachineType::Reduced, (1, 1));
            Ok(((), 6))
        })
        .is_err());
        assert!(capture(BATCH, 5, FUEL, || {
            for i in 0..4 {
                send(
                    i,
                    BATCH,
                    if i == 0 {
                        MachineType::FullUnsigned
                    } else {
                        MachineType::Reduced
                    },
                    (2, 1),
                );
            }
            Ok(((), 4))
        })
        .is_err());
        assert!(capture(BATCH, 5, FUEL, run).is_ok());
    }
}
