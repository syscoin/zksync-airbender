use super::*;
use ::prover::transcript::pow::audit::{self, owners};
use worker::Worker;

const BATCH: u64 = 0x1122334455667788;
const MODE: SoundnessMode = SoundnessMode::EthproofsSoundnessCalc;
const KIND: ExecutionKind = ExecutionKind::Unified;

fn tree(n: u32, label: u32) -> Vec<MerkleTreeCapVarLength> {
    (0..n)
        .map(|i| MerkleTreeCapVarLength {
            cap: (0..16 / n)
                .map(|j| std::array::from_fn(|lane| label + i * 1024 + j * 8 + lane as u32))
                .collect(),
        })
        .collect()
}

fn result() -> CommitMemoryResult {
    CommitMemoryResult {
        profile: ProofProfile::Standard,
        final_register_values: std::array::from_fn(|i| FinalRegisterValue {
            value: i as u32,
            last_access_timestamp: if i == 0 { 0 } else { (1 << 32) + i as u64 * 4 },
        }),
        final_pc: 1165380,
        final_timestamp: (1 << 32) + 2708528,
        circuit_families_memory_caps: BTreeMap::from([(128, vec![tree(4, 0)])]),
        inits_and_teardowns_memory_caps: vec![],
        delegation_circuits_memory_caps: BTreeMap::from([(1991, vec![tree(8, 4096)])]),
        num_trivial_unified_circuits: 0,
        inits_and_teardowns_top_bits: BTreeMap::from([(0, vec![1, 2])]),
        binary_handle: BinaryHandle(7),
        binding: None,
    }
}

fn changed(r: &mut CommitMemoryResult, change: impl FnOnce(&mut CommitMemoryResult)) {
    let mut x = result();
    x.binding = r.binding.take();
    change(&mut x);
    assert!(x.checked_owner(Some(BATCH), 7, KIND, MODE).is_none());
    r.binding = x.binding.take();
}

// Use the real full-round memory seed transformation on public synthetic
// inputs, independently of the slot checks and of the proof fixtures.
#[test]
fn compare_at_borrow_and_before_start() {
    let _single = crate::delivery::ISOLATED.lock().unwrap();
    assert!(ownership::dense(&BTreeMap::from([(0, ()), (1, ())])));
    assert!(!ownership::dense(&BTreeMap::from([(0, ()), (2, ())])));
    let mut r = result();
    let ((seed, nonce), log) = audit::capture(8, || {
        owners::enable(4096).unwrap();
        ownership::Producer::begin(BATCH, KIND, MODE)
            .unwrap()
            .finish(&mut r, true);
        assert!(r.checked_owner(None, 7, KIND, MODE).is_some());
        assert!(r.checked_owner(Some(BATCH ^ 1), 7, KIND, MODE).is_none());
        assert!(r
            .checked_owner(Some(BATCH ^ (1 << 40)), 7, KIND, MODE)
            .is_none());
        assert!(r.checked_owner(None, 8, KIND, MODE).is_none());
        assert!(r
            .checked_owner(None, 7, ExecutionKind::Unified23, MODE)
            .is_none());
        assert!(r
            .checked_owner(None, 7, KIND, SoundnessMode::PessimisticConjecture)
            .is_none());
        changed(&mut r, |x| x.profile = ProofProfile::Compression);
        changed(&mut r, |x| x.final_register_values[1].value ^= 1);
        changed(&mut r, |x| {
            x.final_register_values[31].last_access_timestamp ^= 1 << 34
        });
        changed(&mut r, |x| x.final_pc ^= 1);
        changed(&mut r, |x| x.final_timestamp ^= 1 << 36);
        changed(&mut r, |x| x.num_trivial_unified_circuits = 1);
        changed(&mut r, |x| {
            x.inits_and_teardowns_top_bits
                .get_mut(&0)
                .unwrap()
                .reverse()
        });
        changed(&mut r, |x| {
            x.inits_and_teardowns_top_bits.insert(1, vec![]);
        });
        changed(&mut r, |x| x.inits_and_teardowns_memory_caps.push(vec![]));
        changed(&mut r, |x| {
            x.circuit_families_memory_caps.insert(127, vec![]);
        });
        changed(&mut r, |x| {
            x.circuit_families_memory_caps.get_mut(&128).unwrap()[0].swap(1, 2)
        });
        changed(&mut r, |x| {
            x.delegation_circuits_memory_caps.get_mut(&1991).unwrap()[0][7].cap[1][7] ^= 1
        });
        changed(&mut r, |x| {
            let v = x.delegation_circuits_memory_caps.remove(&1991).unwrap();
            x.delegation_circuits_memory_caps.insert(1990, v);
        });
        changed(&mut r, |x| {
            let [a, b, ..] =
                x.circuit_families_memory_caps.get_mut(&128).unwrap()[0].as_mut_slice()
            else {
                unreachable!()
            };
            a.cap.push(b.cap.remove(0));
        });
        let seed = fs_transform_unified(
            &r.final_register_values,
            r.final_pc,
            r.final_timestamp,
            2,
            &r.inits_and_teardowns_top_bits,
            r.num_trivial_unified_circuits,
            &r.circuit_families_memory_caps[&128],
            &[(1991, r.delegation_circuits_memory_caps[&1991].clone())],
        );
        let owner = r.checked_owner(Some(BATCH), 7, KIND, MODE).unwrap();
        let (_, nonce) = Blake2sTranscript::search_pow_for_registered_memory(
            &seed,
            MEMORY_DELEGATION_POW_BITS as u32,
            &Worker::new_with_num_threads(1),
            || Some(2),
            Some(owner),
        );
        (seed, nonce)
    })
    .unwrap();
    assert_eq!(log.checked_attempts().unwrap().memory[0].components, 2);
    let records = log.registrations().unwrap();
    assert_eq!(records.starts(), [Some(0)]);
    assert_eq!(records.upper(), 1);
    let (id, words) = records.snapshots().next().unwrap();
    assert_eq!(id, 0);
    assert_eq!(words[0], u32::from_le_bytes(*b"F09C"));
    if let Some(path) = std::env::var_os("FF09_TEST_COMMITMENT_FILE") {
        use std::io::Write;
        let mut f = std::fs::File::create_new(path).unwrap();
        for w in words
            .iter()
            .copied()
            .chain(seed.0)
            .chain([nonce as u32, (nonce >> 32) as u32])
        {
            f.write_all(&w.to_le_bytes()).unwrap();
        }
    }
    let (_, gap) = audit::capture(2, || {
        owners::enable(4096).unwrap();
        ownership::Producer::begin(BATCH, KIND, MODE)
            .unwrap()
            .finish(&mut result(), false);
    })
    .unwrap();
    assert!(matches!(gap.registrations(), Err(owners::Error::Invalid)));
}
