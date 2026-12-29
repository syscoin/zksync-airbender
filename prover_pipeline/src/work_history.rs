//! Private, same-thread pipeline evidence for the FF09 history reader.
//! The proof worker can use many threads. The four dispatch sites and the
//! comparison with the trusted chain run on the caller thread.
use crate::{layers_end_params, ChainLayer, ProofArtifact};
use prover::transcript::pow::audit::Inventory;
use std::cell::RefCell;

type End = [u32; 8];

/// LE byte strings consumed by HistoryRead.Pipeline and framesOK. The
/// final state is untagged. Each recursive frame carries its original tag.
#[derive(serde::Serialize)]
pub struct History {
    pub trusted_layers: Vec<u8>,
    pub artifact_layers: Vec<u8>,
    pub slots: Vec<u8>,
    pub state: Vec<u8>,
    pub meter: Vec<u8>,
    pub frames: Vec<Vec<u8>>,
}

/// Separate storage limits for an isolated record of a chain and final
/// native verification. No limit can substitute for another.
pub struct Limits {
    pub events: usize,
    pub probes: usize,
    pub reads: usize,
    pub step_words: usize,
}

/// Private same-run data. No serialization or Debug to keep the raw
/// per-candidate words, transcript seeds and verifier draws out of logs.
pub struct Trace {
    pub history: History,
    pub inventory: Inventory,
    pub probes: prover::transcript::pow::audit::ProbeCapture,
    pub reader: Vec<prover::transcript::pow::audit::Read>,
}

struct Snapshot {
    batch: u64,
    trusted: Vec<End>,
    artifact: Vec<End>,
    slots: Vec<End>,
    state: [u32; 4],
    meter: [u32; 4],
}

#[derive(Default)]
struct Journal {
    // An outer Option denotes a dispatched proof awaiting its computed
    // end parameters. The inner one distinguishes App from recursion.
    prior: Option<Option<[u32; 4]>>,
    frames: Vec<(u64, End, Option<[u32; 4]>)>,
    snapshot: Option<Snapshot>,
    invalid: bool,
}

thread_local! {
    static ACTIVE: RefCell<Option<Journal>> = const { RefCell::new(None) };
}

fn record(f: impl FnOnce(&mut Journal)) {
    ACTIVE.with_borrow_mut(|slot| {
        if let Some(journal) = slot {
            f(journal);
        }
    });
}

pub(super) fn dispatched(prior: impl FnOnce() -> Option<[u32; 4]>) {
    record(|j| {
        if j.snapshot.is_some() || j.prior.replace(prior()).is_some() {
            j.invalid = true;
        }
    });
}

pub(super) fn finish(id: u64, end: End) {
    record(|j| {
        if let Some(prev) = j.prior.take() {
            j.frames.push((id, end, prev));
        } else {
            j.invalid = true;
        }
    });
}

pub(super) fn verified(
    artifact: &ProofArtifact,
    expected: &[ChainLayer],
    state: [u32; 4],
    meter: [u32; 4],
) {
    record(|j| {
        if j.prior.is_some() || j.snapshot.is_some() {
            j.invalid = true;
        }
        // The caller already compared this decoded state to chain.record().1.
        // Observing that state must not issue a second transcript hash.
        j.snapshot = Some(Snapshot {
            batch: artifact.batch_id,
            trusted: layers_end_params(expected),
            artifact: artifact.chain_end_params.clone(),
            slots: artifact.chain.end_params().to_vec(),
            state,
            meter,
        });
    });
}

fn words(v: &[u32]) -> Vec<u8> {
    v.iter().copied().flat_map(u32::to_le_bytes).collect()
}

impl Journal {
    fn checked(self, id: u64, count: usize) -> Result<History, String> {
        let Snapshot {
            batch,
            trusted,
            artifact,
            slots,
            state,
            meter,
        } = self.snapshot.ok_or("missing verified history")?;
        if self.invalid
            || self.prior.is_some()
            || id != batch
            || self.frames.len() != count
            || count < 4
            || trusted.len() != 4
            || artifact != trusted
            || slots.len() != 8
        {
            return Err("incomplete or mismatched FF09 pipeline history".into());
        }
        let mut frames = Vec::with_capacity(count);
        for (i, (request, end, prev)) in self.frames.into_iter().enumerate() {
            if request != batch || prev.is_some() != (i > 0) || end != trusted[i.min(3)] {
                return Err("FF09 dispatch differs from verified program history".into());
            }
            let mut row = request.to_le_bytes().to_vec();
            row.extend(words(&end));
            if let Some(registers) = prev {
                row.extend(words(&registers));
            }
            frames.push(row);
        }
        Ok(History {
            trusted_layers: words(trusted.as_flattened()),
            artifact_layers: words(artifact.as_flattened()),
            slots: words(slots.as_flattened()),
            state: words(&state),
            meter: words(&meter),
            frames,
        })
    }
}

struct Reset;
impl Drop for Reset {
    fn drop(&mut self) {
        ACTIVE.take();
    }
}

pub(super) fn capture<T>(
    id: u64,
    f: impl FnOnce() -> Result<(T, Inventory), String>,
) -> Result<(T, Inventory, History), String> {
    if ACTIVE.with_borrow(Option::is_some) {
        return Err("nested FF09 history".into());
    }
    ACTIVE.set(Some(Journal::default()));
    let _reset = Reset;
    let (result, inventory) = f()?;
    let history = ACTIVE
        .take()
        .ok_or("missing FF09 history")?
        .checked(id, inventory.attempts.memory.len())?;
    Ok((result, inventory, history))
}

#[cfg(test)]
mod tests {
    use super::*;

    const ID: u64 = 0xfeed_f00d_9876_5432;

    // Use the actual NC1 transition and count encoders. Only the layer
    // multiplicity, component totals and batch ID are test inputs.
    fn journal() -> Journal {
        use crate::{record_chain_layer, FsvRecursionChain, SetupMachine};
        use full_statement_verifier::native_count::Count;
        let manifest: serde_json::Value = serde_json::from_str(include_str!(
            "../../cs_formal_verification/syscoin/v33-programs.json"
        ))
        .unwrap();
        // The two Unified machine entries have different programs.
        // Resolve roles by full identity in the same order as trusted_programs.py.
        let targets = [
            "27da76c7ffb210b4b59c268d8f31efaf4dc3070cab3f7d491adc0457b5a8a535",
            "5a10a331f452b7d0cf07ebd4a40a5fb3054c8c976e1ed74841abdf51013fdf1b",
            "c4364c4d53a176d1ce7cc86fe6ac8ec7566d501595a98dcf6cc80c058b0b6355",
            "fd50e70bc9bd3436e2ec1105bb90ae567bd24ea4712eb4f23e6f106a2904cd1e",
        ];
        let mut entries = std::collections::BTreeMap::new();
        for program in manifest["programs"].as_array().unwrap() {
            let digest: [u8; 32] = serde_json::from_value(program["program_hash"].clone()).unwrap();
            let end: End = serde_json::from_value(program["end_params"].clone()).unwrap();
            assert!(entries.insert(digest, end).is_none());
        }
        let layers: Vec<End> = targets
            .iter()
            .map(|s| {
                let digest: [u8; 32] =
                    std::array::from_fn(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap());
                entries.remove(&digest).unwrap()
            })
            .collect();
        assert!(entries.is_empty());
        let mut chain = FsvRecursionChain::begin(&layers[0]);
        let mut j = Journal::default();
        j.frames.push((ID, layers[0], None));
        for i in 1..5 {
            let mut meter = Count::default();
            meter.add(i as u32);
            let prior = meter.finish(chain.record().1);
            let end = layers[i.min(3)];
            let machine = if i == 1 {
                SetupMachine::UnrolledReduced
            } else {
                SetupMachine::Unified
            };
            record_chain_layer(&mut chain, machine, &end).unwrap();
            j.frames.push((ID, end, Some(prior)));
        }
        let mut meter = Count::default();
        meter.add(5);
        j.snapshot = Some(Snapshot {
            batch: ID,
            meter: meter.finish(chain.record().1),
            trusted: layers.clone(),
            artifact: layers,
            slots: chain.end_params().to_vec(),
            state: chain.record().1,
        });
        j
    }

    #[test]
    fn preserves_repeated_launch_and_original_tag() {
        let h = journal().checked(ID, 5).unwrap();
        // This public fixture exercises the LE observation format only.
        println!(
            "{}",
            serde_json::json!({
                "schema":"ff09-history-shape-v1", "batch_id":ID, "history_le": &h,
                "inventory":{"memory":vec![serde_json::json!({"components":1});5]}
            })
        );
        assert_eq!(h.trusted_layers.len(), 128);
        assert_eq!(h.trusted_layers, h.artifact_layers);
        assert_eq!(h.slots.len(), 256);
        assert_eq!(&h.slots[64..96], &[0; 32]);
        assert_eq!(h.state, words(&[0, 2, 0, 3]));
        assert_eq!(
            h.frames.iter().map(Vec::len).collect::<Vec<_>>(),
            [40, 56, 56, 56, 56]
        );
        assert_eq!(&h.frames[0][..8], &ID.to_le_bytes());
        assert_eq!(h.frames[3][..40], h.frames[4][..40]);
        assert_ne!(h.frames[3][40..], h.frames[4][40..]);
        assert_eq!(&h.frames[4][52..], &0xe6010043u32.to_le_bytes());
    }

    #[test]
    fn rejects_partial_or_mixed_history() {
        assert!(journal().checked(ID, 4).is_err());
        assert!(journal().checked(ID + 1, 5).is_err());
        let changes: [fn(&mut Journal); 7] = [
            |j| j.frames[1].0 += 1,
            |j| j.frames[2].2 = None,
            |j| j.frames[4].1[0] += 1,
            |j| j.snapshot.as_mut().unwrap().trusted[1][7] += 1,
            |j| j.invalid = true,
            |j| j.prior = Some(None),
            |j| j.snapshot = None,
        ];
        for change in changes {
            let mut j = journal();
            change(&mut j);
            assert!(j.checked(ID, 5).is_err());
        }
    }

    #[test]
    fn partial_dispatch_and_nested_capture_do_not_leak() {
        let aborted = std::panic::catch_unwind(|| {
            capture::<()>(ID, || {
                dispatched(|| None);
                assert!(capture::<()>(ID, || unreachable!()).is_err());
                panic!("abandoned dispatch")
            })
        });
        assert!(aborted.is_err());
        assert!(ACTIVE.with_borrow(Option::is_none));
        assert!(capture::<()>(ID, || {
            finish(ID, [0; 8]);
            assert!(ACTIVE.with_borrow(|x| x.as_ref().unwrap().invalid));
            Err("no publication".into())
        })
        .is_err());
        assert!(ACTIVE.with_borrow(Option::is_none));
    }
}
