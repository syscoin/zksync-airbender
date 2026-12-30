//! Opt-in private snapshots at the actual prover backend boundary.
//! Keep bytes off the public artifact and the default CLI audit path.
use crate::{ExecutionKind, MachineType, ProofProfile, ProveRequest};
use std::cell::RefCell;
use std::sync::Arc;

use riscv_transpiler::vm::FlatResponsesSource;

use prover::common_constants::{INITIAL_TIMESTAMP, TIMESTAMP_STEP, TOTAL_TIMESTAMP_BITS};
use verifier_common::cs::utils::split_timestamp;

/// Same ordering as both FSV flatteners, independent of the next input.
/// The final triple records the PC and clock, not an extra register.
#[derive(PartialEq, Eq)]
pub struct Exit {
    pub caps: Vec<u32>,
    pub registers: [u32; 99],
}

impl Exit {
    fn from_rows(rows: [(u32, u64); 33], caps: Vec<u32>) -> Option<Self> {
        let end = rows[32].1;
        if !(INITIAL_TIMESTAMP..1 << TOTAL_TIMESTAMP_BITS).contains(&end)
            || !(end - INITIAL_TIMESTAMP).is_multiple_of(TIMESTAMP_STEP)
            || rows[..32].iter().any(|(_, ts)| *ts >= end)
        {
            return None;
        }
        let mut registers = [0; 99];
        for (chunk, (value, ts)) in registers.as_chunks_mut::<3>().0.iter_mut().zip(rows) {
            let (lo, hi) = split_timestamp(ts);
            chunk.copy_from_slice(&[value, lo, hi]);
        }
        Some(Self { caps, registers })
    }

    fn measured(
        proof: &crate::ProgramProof,
        setups: &crate::Setups,
        budget: usize,
    ) -> Option<Self> {
        if proof.register_final_values.len() != 32 {
            return None;
        }
        let len = setups
            .values()
            .try_fold(0usize, |n, p| n.checked_add(p.flattened_setup_caps().len()))?;
        if len == 0 || len.checked_add(99)? > budget {
            return None;
        }
        let caps = setups
            .values()
            .flat_map(|p| p.flattened_setup_caps().iter().copied())
            .collect();
        let rows = std::array::from_fn(|i| {
            if i == 32 {
                (proof.final_pc, proof.final_timestamp)
            } else {
                let r = &proof.register_final_values[i];
                (r.value, r.last_access_timestamp)
            }
        });
        Self::from_rows(rows, caps)
    }

    fn followed_by(&self, input: &[u32]) -> bool {
        input
            .strip_prefix(self.caps.as_slice())
            .is_some_and(|s| s.starts_with(&self.registers))
    }

    fn cycles(&self) -> u64 {
        let ts = u64::from(self.registers[97])
            | (u64::from(self.registers[98])
                << prover::common_constants::TIMESTAMP_COLUMNS_NUM_BITS);
        (ts - INITIAL_TIMESTAMP) / TIMESTAMP_STEP
    }
}

pub(super) fn check_artifact(
    calls: &[Call],
    artifact: &crate::ProofArtifact,
) -> Result<(), String> {
    let first = calls.first().ok_or("no initial CPU dispatch")?;
    let last = calls.last().ok_or("no terminal CPU dispatch")?;
    let max = last
        .exit
        .caps
        .len()
        .checked_add(99)
        .ok_or("terminal cap size")?;
    let terminal = Exit::measured(&artifact.proof, &artifact.setups, max)
        .ok_or("missing terminal CPU exit")?;
    if terminal != last.exit
        || first.exit.cycles() != artifact.program_cycles
        || last.exit.cycles() != artifact.cycles
    {
        return Err("CPU proof exit or recorded cycles disagree".into());
    }
    Ok(())
}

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
    pub binary: u64,
    pub exit: Exit,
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

pub(super) struct Registration {
    pub kind: ExecutionKind,
    pub machine: MachineType,
    pub bin: Arc<[u32]>,
    pub text: Arc<[u32]>,
}

// A completed call requires the comparison at the consumption site.
// Do not infer it from a matching exit or a later use of the same key.
enum Pending {
    Requested(Input),
    Compared(Input, u64),
}

struct Session {
    batch: u64,
    max_calls: usize,
    remaining: usize,
    pending: Option<Pending>,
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
        self.pending = Some(Pending::Requested(Input {
            batch: req.batch_id,
            kind: req.kind,
            machine: req.machine,
            bin: req.bin.to_vec(),
            text: req.text.to_vec(),
            nd: req.nd_words.clone(),
        }));
        Some(())
    }

    fn finish(&mut self, machines: usize, delegations: usize, exit: Exit) -> Option<()> {
        let Pending::Compared(input, binary) = self.pending.take()? else {
            return None;
        };
        self.remaining = self
            .remaining
            .checked_sub(exit.caps.len())?
            .checked_sub(99)?;
        execution_prover::delivery::finish_dispatch(self.calls.len());
        self.calls.push(Call {
            binary,
            exit,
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
        for pair in self.calls.windows(2) {
            if !pair[0].exit.followed_by(&pair[1].input.nd) {
                return Err("next CPU request differs from prior setup or exit".into());
            }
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

pub(super) fn consume(
    batch: u64,
    binary: u64,
    image: &Registration,
    profile: ProofProfile,
    source: &FlatResponsesSource,
) {
    record(|s| {
        let Pending::Requested(input) = s.pending.take()? else {
            return None;
        };
        if batch != input.batch
            || profile != ProofProfile::Standard
            || image.kind != input.kind
            || image.machine != input.machine
            || image.bin.as_ref() != input.bin.as_slice()
            || image.text.as_ref() != input.text.as_slice()
            || source.oracle != input.nd
        {
            return None;
        }
        execution_prover::delivery::dispatch(s.calls.len(), batch, binary);
        s.pending = Some(Pending::Compared(input, binary));
        Some(())
    });
}

pub(super) fn finish(
    proof: &crate::ProgramProof,
    setups: &crate::Setups,
    count: impl FnOnce() -> (usize, usize),
) {
    record(|s| {
        let (machines, delegations) = count();
        s.finish(
            machines,
            delegations,
            Exit::measured(proof, setups, s.remaining)?,
        )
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

// Compare the producer snapshot to the independently registered CPU call
// and the assembled output. The raw endpoint timestamps use two u32 limbs
// until this range check. The verifier's register prefix uses split_timestamp.
fn matches_owner(call: &Call, words: &[u32]) -> bool {
    let Some(header) = words.get(..9) else {
        return false;
    };
    let wide = |lo: u32, hi: u32| u64::from(lo) | (u64::from(hi) << 32);
    let kind = match call.input.kind {
        ExecutionKind::Unrolled => 0,
        ExecutionKind::Unified => 1,
        _ => return false,
    };
    if header[0] != u32::from_le_bytes(*b"F09C")
        || wide(header[1], header[2]) != call.input.batch
        || wide(header[3], header[4]) != call.binary
        || header[5..8] != [kind, 1, 0]
    {
        return false;
    }
    let Some(rows) = words.get(9..108) else {
        return false;
    };
    rows.as_chunks::<3>()
        .0
        .iter()
        .zip(call.exit.registers.as_chunks::<3>().0)
        .all(|(raw, out)| {
            let time = wide(raw[1], raw[2]);
            if time >= 1 << TOTAL_TIMESTAMP_BITS {
                return false;
            }
            let (lo, hi) = split_timestamp(time);
            *out == [raw[0], lo, hi]
        })
}

pub(super) fn check_owners(
    calls: &[Call],
    trace: &crate::work_history::Trace,
) -> Result<(), String> {
    let records = trace
        .probes
        .log()
        .registrations()
        .map_err(|_| "missing CPU commitment registrations")?;
    let launches = &trace.inventory.searches;
    if records.upper() != calls.len() || records.starts().len() != launches.len() {
        return Err("wrong CPU registration count".into());
    }
    // The combined CPU path commits once per dispatch in program order.
    // Generic captures can contain unused owners or repeated borrows.
    let mut snapshots = records.snapshots();
    let mut next = 0;
    for (launch, reference) in launches.iter().zip(records.starts()) {
        if launch.role != "memory" {
            if reference.is_some() {
                return Err("unexpected CPU owner".into());
            }
            continue;
        }
        let (id, words) = snapshots.next().ok_or("missing CPU commitment")?;
        let call = calls.get(next).ok_or("extra CPU memory start")?;
        if launch.program != next
            || *reference != Some(next)
            || id != next
            || !matches_owner(call, words)
        {
            return Err("CPU commitment and dispatch differ".into());
        }
        next += 1;
    }
    if next != calls.len() || snapshots.next().is_some() {
        return Err("unconsumed CPU registration".into());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    const BATCH: u64 = 0x1020304050607080;
    const FUEL: usize = 5 * (3 + 101) + 3 + 4 * 102;
    fn sample_exit(i: usize) -> Exit {
        let mut rows = [(0, 0); 33];
        rows[10] = (i as u32, 2_708_402);
        rows[32] = (1_165_380, 2_708_528);
        Exit::from_rows(rows, vec![i as u32, 8]).unwrap()
    }

    #[test]
    fn producer_endpoints_and_handle() {
        let call = Call {
            binary: 1u64 << 40,
            input: Input {
                batch: BATCH,
                kind: ExecutionKind::Unified,
                machine: MachineType::Reduced,
                bin: vec![],
                text: vec![],
                nd: vec![],
            },
            exit: sample_exit(1),
            machines: 1,
            delegations: 1,
        };
        let mut ws = vec![0u32; 108];
        ws[..9].copy_from_slice(&[
            u32::from_le_bytes(*b"F09C"),
            BATCH as u32,
            (BATCH >> 32) as u32,
            0,
            256,
            1,
            1,
            0,
            0,
        ]);
        ws[39..42].copy_from_slice(&[1, 2_708_402, 0]);
        ws[105..].copy_from_slice(&[1_165_380, 2_708_528, 0]);
        assert!(matches_owner(&call, &ws));
        // Leading-trivial count belongs to cap geometry. It is checked at
        // the borrow boundary and is not an exit or handle field.
        for i in (0..8).chain(9..108) {
            ws[i] ^= 1;
            assert!(!matches_owner(&call, &ws), "word {i}");
            ws[i] ^= 1;
        }
        for i in 0..108 {
            assert!(!matches_owner(&call, &ws[..i]));
        }
        ws[107] = 64;
        assert!(!matches_owner(&call, &ws));
    }

    fn child(i: usize) -> Vec<u32> {
        let exit = sample_exit(i);
        let mut input = exit.caps;
        input.extend(exit.registers);
        input.push(112);
        input
    }

    #[test]
    fn exact_setup_and_timestamp_prefix() {
        let exit = sample_exit(0);
        let mut input = child(0);
        assert_eq!(exit.cycles(), 677131);
        for i in 0..101 {
            input[i] ^= 1;
            assert!(!exit.followed_by(&input));
            input[i] ^= 1;
            assert!(!exit.followed_by(&input[..i]));
        }
        assert!(exit.followed_by(&input));
        let mut rows = [(0, 0); 33];
        rows[32].1 = 1 << TOTAL_TIMESTAMP_BITS;
        assert!(Exit::from_rows(rows, vec![1]).is_none());
        rows[32].1 = INITIAL_TIMESTAMP + 1;
        assert!(Exit::from_rows(rows, vec![1]).is_none());
        rows[32].1 = INITIAL_TIMESTAMP;
        rows[7].1 = INITIAL_TIMESTAMP;
        assert!(Exit::from_rows(rows, vec![1]).is_none());
    }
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
            nd_words: if i == 0 { vec![0, 9, 8] } else { child(i - 1) },
            profile: ProofProfile::Standard,
        };
        begin(&req);
        consume(
            batch_id,
            7,
            &Registration {
                kind: req.kind,
                machine,
                bin: req.bin.into(),
                text: req.text.into(),
            },
            req.profile,
            &FlatResponsesSource::new_with_reads(req.nd_words),
        );
        record(|s| s.finish(shape.0, shape.1, sample_exit(i)));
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
    fn check_consumption_before_return() {
        // Assert failure at the exact observation that disagrees. An
        // unfinished five-call run would also fail the outer capture.
        for case in 0..=16 {
            let result = capture(BATCH, 1, FUEL, || {
                let req = ProveRequest {
                    batch_id: BATCH,
                    kind: ExecutionKind::Unrolled,
                    machine: MachineType::FullUnsigned,
                    bin: &[0x11112222, 0x33334444],
                    text: &[0x55556666],
                    nd_words: vec![0, 9, 8],
                    profile: ProofProfile::Standard,
                };
                let mut image = Registration {
                    kind: req.kind,
                    machine: req.machine,
                    bin: req.bin.into(),
                    text: req.text.into(),
                };
                let mut src = FlatResponsesSource::new_with_reads(req.nd_words.clone());
                begin(&req);
                let failed = || CURRENT.with_borrow(|s| s.as_ref().unwrap().failed);
                let mut batch = req.batch_id;
                let mut profile = req.profile;
                assert!(!failed());
                match case {
                    0 => record(|s| s.finish(1, 1, sample_exit(0))),
                    1 => batch ^= 1 << 40,
                    2 => image.machine = MachineType::Reduced,
                    3 => image.kind = ExecutionKind::Unified,
                    4 => Arc::make_mut(&mut image.bin)[1] ^= 1,
                    5 => Arc::make_mut(&mut image.text)[0] ^= 1,
                    6 => src.oracle[1] ^= 1,
                    7 => src.oracle.push(0),
                    8 => profile = ProofProfile::L1Wrap,
                    9 => {
                        consume(batch, 7, &image, profile, &src);
                        assert!(!failed());
                    }
                    10 => batch ^= 1,
                    11 => image.bin = [0x11112222, 0x33334444, 0].into(),
                    12 => image.text = [0x55556666, 0].into(),
                    13 => src.oracle.swap(1, 2),
                    14 => src.oracle.truncate(2),
                    15 => {
                        consume(batch, 7, &image, profile, &src);
                        record(|s| s.finish(1, 1, sample_exit(0)));
                        assert!(!failed());
                        record(|s| s.finish(1, 1, sample_exit(0)));
                    }
                    16 => begin(&req),
                    _ => unreachable!(),
                }
                if case != 0 && case < 15 {
                    consume(batch, 7, &image, profile, &src);
                }
                assert!(failed(), "consumer mismatch {case}");
                // Once failed, neither a correct consume nor a finish
                // may convert the request into successful evidence.
                record(|_| panic!("observed work after failed dispatch"));
                Err::<((), usize), _>("stop before backend".to_owned())
            });
            assert!(result.is_err());
            assert!(CURRENT.with_borrow(Option::is_none));
        }
        assert!(capture(BATCH, 5, FUEL, run).is_ok());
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
            assert_eq!(
                c.input.nd,
                if i == 0 { vec![0, 9, 8] } else { child(i - 1) }
            );
            assert_eq!(c.machines, if i == 4 { 1 } else { 2 });
            assert_eq!(c.delegations, 1);
            let head = c.header().unwrap();
            assert_eq!(
                &head[..3],
                &[BATCH as u32, (BATCH >> 32) as u32, i.min(2) as u32]
            );
            assert_eq!(
                &head[3..],
                &[c.machines as u32, 1, 2, 1, if i == 0 { 3 } else { 102 }]
            );
        }
        record(|_| panic!("inactive dispatch observation"));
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
            record(|s| s.finish(1, 1, sample_exit(0)));
            run()
        })
        .is_err());
        assert!(capture(BATCH, 5, FUEL, || {
            send(0, BATCH, MachineType::Reduced, (1, 1));
            run()
        })
        .is_err());
        assert!(capture(BATCH, 6, FUEL + 206, || {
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
