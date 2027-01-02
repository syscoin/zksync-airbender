//! One isolated CPU application. Rebuild memory columns through the proof
//! witness builder before any work search. Save the dimensions, caps and owner privately.
use super::{BabyBearJobs, CpuCircuitPrecomputations};
use crate::upstream::{
    CommitmentMode, DefaultTreeConstructor, GenericAllocationPool, MerkleTreeCapVarLength, BF, EF,
};
use crate::{CpuBackendConfiguration, CpuExecutionProver};
use execution_prover::backend::CircuitPrecomputation;
use execution_prover::config::{BackendConfiguration, SoundnessMode};
use execution_prover::{CommitMemoryResult, ExecutionKind, MachineType, ProofProfile};
use execution_prover_model::circuit_type::CircuitType;
use prover::gkr::prover::stages::commitment_utils::commit_trace_part_for_config;
use riscv_transpiler::abstractions::non_determinism::QuasiUARTSource;
use std::collections::BTreeMap;
use std::fs::File;
use std::io::Write;
use std::path::PathBuf;
use std::sync::Mutex;
use trace_and_split::cell_replay::{Guard, Job};
use worker::Worker;

pub(super) const BATCH: u64 = 0x1020304050607080;
const ORDER: [u32; 11] = [1, 2, 3, 4, 16, 17, 255, 1991, 1996, 1997, 1998];

struct Entry {
    shape: [u32; 8],
    flat: Vec<[u32; 8]>,
    tops: Vec<u32>,
    checked: u64,
}

// Memory jobs run on the CPU worker pool. Only the isolated unit test
// installs a collector, and repeated family or sequence slots are errors.
static BOOK: Mutex<Option<BTreeMap<u32, Entry>>> = Mutex::new(None);

fn descriptor(setup: &CpuCircuitPrecomputations, kind: CircuitType, sequence: usize) -> Job {
    let tag = match kind {
        CircuitType::Unrolled(c) => u32::from(c.get_family_idx()),
        CircuitType::Delegation(c) => c as u32,
        _ => panic!("unexpected wrapper"),
    };
    Job {
        batch: BATCH,
        family: tag,
        sequence,
        rows: setup.trace_len,
        width: setup.compiled_circuit().memory_layout.total_width,
    }
}

pub(super) fn start(
    batch: u64,
    kind: CircuitType,
    sequence: usize,
    setup: &CpuCircuitPrecomputations,
) -> Option<Guard> {
    (batch == BATCH && BOOK.lock().unwrap().is_some())
        .then(|| Guard::begin(descriptor(setup, kind, sequence)))
}

fn equal(flat: &[[u32; 8]], natural: &[MerkleTreeCapVarLength], lde: usize) -> bool {
    if !matches!(lde, 2 | 8) || natural.len() != lde || flat.len() != 16 {
        return false;
    }
    let n = flat.len() / lde;
    natural.iter().enumerate().all(|(i, group)| {
        let j = if lde == 2 {
            i
        } else {
            [0, 4, 2, 6, 1, 5, 3, 7][i]
        };
        group.cap == flat[j * n..(j + 1) * n]
    })
}

pub(super) fn check(
    setup: &CpuCircuitPrecomputations,
    (kind, guard): (CircuitType, Guard),
    sequence: usize,
    profile: ProofProfile,
    witness: (
        crate::upstream::GKRFullWitnessTrace<BF, std::alloc::Global, std::alloc::Global>,
        Vec<u32>,
    ),
    caps: &[MerkleTreeCapVarLength],
    worker: &Worker,
) {
    let job = descriptor(setup, kind, sequence);
    let tag = job.family;
    assert!(ORDER.contains(&tag));
    assert_eq!(sequence, 0);
    assert_eq!(profile, ProofProfile::Standard);
    let (columns, tops) = {
        let (w, tops) = witness;
        (w.column_major_memory_trace, tops)
    };
    let config = setup.config(profile);
    let layout = &setup.compiled_circuit().memory_layout;
    let rows = setup.trace_len;
    assert_eq!(rows, setup.compiled_circuit().trace_len);
    assert_eq!(rows, 1 << config.trace_len_log2);
    assert_eq!(columns.len(), layout.total_width);
    assert_eq!(config.cap_size, 16);
    assert_eq!(
        config.commitment_mode,
        CommitmentMode::SeparateMemoryAndWitness
    );
    let mut replay = BabyBearJobs::default();
    let twiddles = replay.twiddles(1usize << config.whir_message_size_log2(), worker);
    let inputs: Vec<_> = columns.iter().map(|c| &c[..]).collect();
    let original =
        (tag == 1991).then(|| super::recommit::compare_file(&path("FF09_APP_OUTPUT"), &inputs));
    let used = guard.used();
    let checked = guard.compare(job, &inputs);
    let mem = commit_trace_part_for_config::<BF, EF, DefaultTreeConstructor, _>(
        &replay.backend,
        &inputs,
        &twiddles,
        config,
        &GenericAllocationPool::proxy(),
        worker,
    );
    let flat = mem.get_cap().cap;
    if let Some(expected) = original {
        assert!(flat.as_flattened() == expected);
    }
    let lde = config.lde_factor();
    assert!(equal(&flat, caps, lde));
    let mut changed = flat.clone();
    for i in 0..128 {
        changed[i / 8][i % 8] ^= 1;
        assert!(!equal(&changed, caps, lde));
        changed[i / 8][i % 8] ^= 1;
    }
    let shape = [
        tag as usize,
        sequence,
        rows,
        columns.len(),
        layout.ram_access_sets.len(),
        layout.teardown_sets.len(),
        lde,
        config.pack_log2(),
    ]
    .map(|n| u32::try_from(n).unwrap());
    eprintln!(
        "PASS proof witness {shape:?}, {} cells, 128 cap words and edits",
        rows * columns.len()
    );
    let mask = match (&layout.machine_state, &layout.delegation_state) {
        (Some(m), None) => Some(m.execute),
        (None, Some(d)) => Some(d.execute),
        (None, None) if tag == 255 => None,
        _ => panic!("unexpected application layout"),
    };
    super::app_columns::save(shape, mask, used, &inputs, &flat, &tops);
    let entry = Entry {
        shape,
        flat,
        tops,
        checked,
    };
    let mut locked = BOOK.lock().unwrap();
    assert!(locked.as_mut().unwrap().insert(tag, entry).is_none());
}

fn path(name: &str) -> PathBuf {
    std::env::var_os(name).expect(name).into()
}

fn add_cap(out: &mut Vec<u32>, family: &[Vec<MerkleTreeCapVarLength>], entry: &Entry) {
    let [groups] = family else {
        panic!("expected one sequence")
    };
    assert!(equal(&entry.flat, groups, entry.shape[6] as usize));
    out.extend([1, groups.len() as u32]);
    for group in groups {
        out.push(group.cap.len() as u32);
        out.extend_from_slice(group.cap.as_flattened());
    }
}

// Re-encode the entire owner from the fresh CPU result, including the
// previously registered input's exact register clocks and standalone window.
fn owner(result: &CommitMemoryResult, entries: &BTreeMap<u32, Entry>) -> Vec<u32> {
    assert_eq!(result.profile, ProofProfile::Standard);
    assert_eq!(result.num_trivial_unified_circuits, 0);
    let mut words = vec![
        0x43393046,
        BATCH as u32,
        (BATCH >> 32) as u32,
        0,
        0,
        0,
        1,
        0,
        0,
    ];
    for r in &result.final_register_values {
        words.extend([
            r.value,
            r.last_access_timestamp as u32,
            (r.last_access_timestamp >> 32) as u32,
        ]);
    }
    words.extend([
        result.final_pc,
        result.final_timestamp as u32,
        (result.final_timestamp >> 32) as u32,
    ]);
    assert_eq!(result.inits_and_teardowns_top_bits.len(), 1);
    let tops = &result.inits_and_teardowns_top_bits[&0];
    assert!(tops.len() == 8 && tops == &entries[&255].tops);
    words.extend([1, 0, 8]);
    words.extend(tops);
    add_cap(
        &mut words,
        &result.inits_and_teardowns_memory_caps,
        &entries[&255],
    );
    assert_eq!(result.circuit_families_memory_caps.len(), 6);
    words.push(6);
    for (&id, family) in &result.circuit_families_memory_caps {
        words.push(u32::from(id));
        add_cap(&mut words, family, &entries[&u32::from(id)]);
    }
    assert_eq!(result.delegation_circuits_memory_caps.len(), 4);
    words.push(4);
    for (&id, family) in &result.delegation_circuits_memory_caps {
        words.push(id);
        add_cap(&mut words, family, &entries[&id]);
    }
    words
}

#[test]
#[ignore = "isolated CPU host and completed registered 5757 capture required"]
fn all_commitments() {
    let app = path("FF09_APP_GUEST");
    let dir = path("FF09_APP_OUTPUT");
    let output = path("FF09_ALL_CAPS");
    assert!(dir.join("complete").is_file() && !output.exists());
    let (binary, text) =
        riscv_transpiler::elf::load_legacy_binaries(&app.join("app.bin"), &app.join("app.text"));
    let bytes = std::fs::read(path("FF09_APP_WORDS")).unwrap();
    assert_eq!(bytes.len(), 3886 * 4);
    let input = bytes
        .as_chunks::<4>()
        .0
        .iter()
        .copied()
        .map(u32::from_le_bytes)
        .collect();
    let mut config =
        CpuBackendConfiguration::execution_defaults(SoundnessMode::EthproofsSoundnessCalc);
    config.max_thread_pool_threads = Some(2);
    let mut prover = CpuExecutionProver::with_configuration(config);
    let profile = ProofProfile::Standard;
    let handle = prover.add_binary_variants(
        binary,
        text,
        &[(
            ExecutionKind::Unrolled,
            MachineType::FullUnsigned,
            &[profile],
        )],
        None,
    )[0];
    assert_eq!(handle.audit_index(), 0);
    prover.finalize_setup();
    super::app_columns::start();
    assert!(BOOK.lock().unwrap().replace(BTreeMap::new()).is_none());
    let result = prover.commit_memory(
        BATCH,
        &handle,
        QuasiUARTSource::new_with_reads(input),
        profile,
    );
    let entries = BOOK.lock().unwrap().take().unwrap();
    assert_eq!(entries.len(), ORDER.len());
    let cells = entries.values().map(|e| e.checked).sum::<u64>();
    assert_eq!(cells, 4_233_101_312);
    eprintln!("PASS {cells} raw words compared across 11 memory jobs, including padding and 11 tail controls");
    let words = owner(&result, &entries);
    assert_eq!(words.len(), 1589);
    let saved = std::fs::read(dir.join("owner.le32")).unwrap();
    assert_eq!(saved.len(), 4 * words.len());
    assert!(saved
        .as_chunks::<4>()
        .0
        .iter()
        .copied()
        .map(u32::from_le_bytes)
        .eq(words.iter().copied()));
    eprintln!("PASS all 1589 words match the recorded owner before the work search");
    let mut out = File::create_new(output).unwrap();
    for id in ORDER {
        let entry = &entries[&id];
        for word in entry.shape.iter().chain(entry.flat.as_flattened()) {
            out.write_all(&word.to_le_bytes()).unwrap();
        }
    }
    for word in words {
        out.write_all(&word.to_le_bytes()).unwrap();
    }
    out.sync_all().unwrap();
    super::app_columns::finish();
}
