//! Capture the actual borrowed memory commitment. Sequence ids must be
//! dense before assembly drops them. The independent column exporter
//! still owns the witness tape and its physical occurrence numbers.
use super::*;
use crate::config::SoundnessMode;
use ::prover::transcript::pow::audit::owners::{self, Owner, Reservation};

pub(super) struct Binding {
    batch: u64,
    token: Owner,
}

pub(super) struct Producer {
    ticket: Reservation,
    batch: u64,
    kind: ExecutionKind,
    mode: SoundnessMode,
}

impl Producer {
    pub(super) fn begin(batch: u64, kind: ExecutionKind, mode: SoundnessMode) -> Option<Self> {
        Some(Self {
            ticket: owners::reserve()?,
            batch,
            kind,
            mode,
        })
    }

    pub(super) fn deliveries(&self, binary: usize) -> Option<crate::delivery::Batch> {
        crate::delivery::attach(self.ticket.origin(), self.batch, binary)
    }

    pub(super) fn finish(self, result: &mut CommitMemoryResult, dense: bool) {
        let words = dense
            .then(|| snapshot(result, self.batch, self.kind, self.mode))
            .flatten();
        // An unrepresentable completed result must invalidate the book,
        // even if no memory search consumes that result.
        result.binding = self
            .ticket
            .seal(words.unwrap_or_default())
            .map(|token| Binding {
                batch: self.batch,
                token,
            });
    }
}

pub(super) fn dense<T>(map: &BTreeMap<usize, T>) -> bool {
    map.keys().copied().eq(0..map.len())
}

impl CommitMemoryResult {
    pub(super) fn checked_owner(
        &self,
        batch: Option<u64>,
        binary: usize,
        kind: ExecutionKind,
        mode: SoundnessMode,
    ) -> Option<&Owner> {
        let b = self.binding.as_ref()?;
        if batch.is_some_and(|id| id != b.batch) || self.binary_handle.0 != binary {
            return None;
        }
        let words = snapshot(self, b.batch, kind, mode)?;
        b.token.matches(&words).then_some(&b.token)
    }
}

fn wide(out: &mut Vec<u32>, x: u64) {
    out.extend([x as u32, (x >> 32) as u32]);
}

fn caps(out: &mut Vec<u32>, sequences: &[Vec<MerkleTreeCapVarLength>]) -> Option<()> {
    out.push(sequences.len().try_into().ok()?);
    for cosets in sequences {
        out.push(cosets.len().try_into().ok()?);
        for coset in cosets {
            out.push(coset.cap.len().try_into().ok()?);
            out.extend(coset.cap.iter().flatten().copied());
        }
    }
    Some(())
}

// Lengths describe the original tree of vectors, including empty families.
// Keep full timestamps in this private record until the range check.
fn snapshot(
    r: &CommitMemoryResult,
    batch: u64,
    kind: ExecutionKind,
    mode: SoundnessMode,
) -> Option<Vec<u32>> {
    let mut out = vec![u32::from_le_bytes(*b"F09C")];
    wide(&mut out, batch);
    wide(&mut out, u64::try_from(r.binary_handle.0).ok()?);
    out.push(match kind {
        ExecutionKind::Unrolled => 0,
        ExecutionKind::Unified => 1,
        ExecutionKind::Unified23 => 2,
        ExecutionKind::Unified22 => 3,
        ExecutionKind::L1Wrap => 4,
    });
    out.push(match mode {
        SoundnessMode::PessimisticConjecture => 0,
        SoundnessMode::EthproofsSoundnessCalc => 1,
    });
    out.push(match r.profile {
        ProofProfile::Standard => 0,
        ProofProfile::Compression => 1,
        ProofProfile::CompressionFinal => 2,
        ProofProfile::L1Wrap => 3,
    });
    out.push(r.num_trivial_unified_circuits.try_into().ok()?);
    for x in &r.final_register_values {
        out.push(x.value);
        wide(&mut out, x.last_access_timestamp);
    }
    out.push(r.final_pc);
    wide(&mut out, r.final_timestamp);
    out.push(r.inits_and_teardowns_top_bits.len().try_into().ok()?);
    for (&sequence, words) in &r.inits_and_teardowns_top_bits {
        out.push(sequence.try_into().ok()?);
        out.push(words.len().try_into().ok()?);
        out.extend_from_slice(words);
    }
    caps(&mut out, &r.inits_and_teardowns_memory_caps)?;
    out.push(r.circuit_families_memory_caps.len().try_into().ok()?);
    for (&family, values) in &r.circuit_families_memory_caps {
        out.push(u32::from(family));
        caps(&mut out, values)?;
    }
    out.push(r.delegation_circuits_memory_caps.len().try_into().ok()?);
    for (&family, values) in &r.delegation_circuits_memory_caps {
        out.push(family);
        caps(&mut out, values)?;
    }
    Some(out)
}
