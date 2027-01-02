//! Offline check of the retained 5757 delegation columns. The recorded cap
//! is read only after the original commitment routine returns.
use super::{BabyBearJobs, CpuCircuitPrecomputations};
use crate::upstream::{CommitmentMode, DefaultTreeConstructor, GenericAllocationPool, BF, EF};
use execution_prover::backend::CircuitPrecomputation;
use execution_prover::config::SoundnessMode;
use execution_prover::setup::build_delegation_setup_with_cache_mode;
use execution_prover::ProofProfile;
use execution_prover_model::circuit_type::{CircuitType, DelegationCircuitType};
use prover::gkr::prover::stages::commitment_utils::commit_trace_part_for_config;
use std::fs::File;
use std::io::{Read, Seek, Write};
use std::path::{Path, PathBuf};
use worker::Worker;

const ROWS: usize = 1 << 20;
const WIDTH: usize = 225;
const ACTIVE: usize = 4090;
const HEIGHT: usize = 4096;
const WORDS: usize = HEIGHT * WIDTH;
const LO: u32 = 0x50607080;
const HI: u32 = 0x10203040;
const HEADER: [u32; 8] = [LO, HI, 0, 1991, 0, ACTIVE as u32, ROWS as u32, WIDTH as u32];

fn read<const N: usize>(input: &mut impl Read) -> [u32; N] {
    let mut bytes = [[0u8; 4]; N];
    input.read_exact(bytes.as_flattened_mut()).unwrap();
    bytes.map(u32::from_le_bytes)
}

fn record<const N: usize>(path: &Path) -> [u32; N] {
    let mut f = File::open(path).unwrap();
    assert_eq!(f.metadata().unwrap().len(), 4 * N as u64);
    read(&mut f)
}

fn chunk(file: &mut File, data: &mut [u8], start: usize) {
    assert_eq!(read::<8>(file), HEADER);
    assert_eq!(read::<2>(file), [0, start as u32]);
    file.read_exact(data).unwrap();
}

pub(super) fn compare_file(dir: &Path, columns: &[&[BF]]) -> [u32; 128] {
    assert_eq!(columns.len(), WIDTH);
    assert!(columns.iter().all(|c| c.len() == ROWS));
    let mut file = File::open(dir.join("packets.le32")).unwrap();
    let mut buf = vec![0u8; 4 * WORDS];
    for k in 0..ROWS / HEIGHT {
        chunk(&mut file, &mut buf, k * HEIGHT);
        for (i, &bytes) in buf.as_chunks::<4>().0.iter().enumerate() {
            let col = i / HEIGHT;
            let row = k * HEIGHT + i % HEIGHT;
            let word = u32::from_le_bytes(bytes);
            assert!(
                word < 2_013_265_921 && columns[col][row].0 == word,
                "recorded 1991 mismatch at column {col}, row {row}"
            );
        }
    }
    assert_eq!(read::<8>(&mut file), HEADER);
    assert_eq!(read::<2>(&mut file), [1, 0]);
    let cap = read::<128>(&mut file);
    assert_eq!(file.read(&mut [0]).unwrap(), 0);
    eprintln!("PASS all 235929600 raw 1991 words against the original 256 packets");
    cap
}

fn restore(file: &mut File) -> Vec<Vec<BF>> {
    assert_eq!(file.metadata().unwrap().len(), 943_729_192);
    let mut columns: Vec<_> = (0..WIDTH).map(|_| Vec::with_capacity(ROWS)).collect();
    let mut buf = vec![0u8; 4 * WORDS];
    for start in (0..ROWS).step_by(HEIGHT) {
        chunk(file, &mut buf, start);
        for (c, bytes) in columns.iter_mut().zip(buf.as_chunks::<{ 4 * HEIGHT }>().0) {
            c.extend(bytes.as_chunks::<4>().0.iter().map(|&b| {
                let v = u32::from_le_bytes(b);
                assert!(v < 2_013_265_921);
                // The exporter wrote the Montgomery representation itself.
                BF(v)
            }));
        }
    }
    // Read back in physical order with independent coordinate arithmetic,
    // including every inactive row and both sides of every chunk boundary.
    file.rewind().unwrap();
    for k in 0..ROWS / HEIGHT {
        chunk(file, &mut buf, k * HEIGHT);
        for (i, &bytes) in buf.as_chunks::<4>().0.iter().enumerate() {
            assert_eq!(
                columns[i / HEIGHT][k * HEIGHT + i % HEIGHT].0.to_le_bytes(),
                bytes
            );
        }
    }
    columns
}

fn commit(cols: &[Vec<BF>], setup: &CpuCircuitPrecomputations, worker: &Worker) -> Vec<u32> {
    let mut jobs = BabyBearJobs::default();
    let config = setup.config(ProofProfile::Standard);
    let layout = &setup.compiled_circuit().memory_layout;
    assert_eq!(layout.total_width, WIDTH);
    assert_eq!(layout.ram_access_sets.len(), 43);
    assert!(layout.teardown_sets.is_empty());
    assert_eq!(setup.trace_len, ROWS);
    assert_eq!(config.trace_len_log2, 20);
    assert_eq!(config.lde_factor(), 8);
    assert_eq!(config.pack_log2(), 2);
    assert_eq!(config.cap_size, 16);
    assert_eq!(
        config.commitment_mode,
        CommitmentMode::SeparateMemoryAndWitness
    );
    let twiddles = jobs.twiddles(1usize << config.whir_message_size_log2(), worker);
    let inputs: Vec<_> = cols.iter().map(Vec::as_slice).collect();
    let mem = commit_trace_part_for_config::<BF, EF, DefaultTreeConstructor, _>(
        &jobs.backend,
        &inputs,
        &twiddles,
        config,
        &GenericAllocationPool::proxy(),
        worker,
    );
    mem.get_cap().cap.into_iter().flatten().collect()
}

// The callback uses tree order. The accumulator and owner retain natural
// cosets. Check all limbs without calling the production permutation code.
fn matches(flat: &[u32], receipt: &[u32; 144], owner: &[u32; 1589]) -> bool {
    if flat.len() != 128
        || receipt[..16]
            != [
                0x44393046,
                0,
                0,
                0,
                0,
                LO,
                HI,
                0,
                1991,
                ACTIVE as u32,
                ROWS as u32,
                WIDTH as u32,
                43,
                0,
                8,
                16,
            ]
        || owner[..9] != [0x43393046, LO, HI, 0, 0, 0, 1, 0, 0]
        || owner[1050..1054] != [4, 1991, 1, 8]
    {
        return false;
    }
    for (i, j) in [0, 4, 2, 6, 1, 5, 3, 7].into_iter().enumerate() {
        let tree = &flat[i * 16..][..16];
        let off = 1054 + j * 17;
        if owner[off] != 2
            || &owner[off + 1..][..16] != tree
            || &receipt[16 + j * 16..][..16] != tree
        {
            return false;
        }
    }
    true
}

#[test]
#[ignore = "requires a complete registered_app capture and an isolated CPU host"]
fn recorded_delegation() {
    let dir = PathBuf::from(std::env::var_os("FF09_APP_OUTPUT").unwrap());
    let target = PathBuf::from(std::env::var_os("FF09_RECOMPUTED_CAP").unwrap());
    assert!(dir.join("complete").is_file() && !target.exists());
    let mut file = File::open(dir.join("packets.le32")).unwrap();
    let mut columns = restore(&mut file);
    let worker = Worker::new_with_num_threads(2);
    let kind = DelegationCircuitType::Blake2WithCompression;
    let setup = CpuCircuitPrecomputations::from_canonical(
        CircuitType::Delegation(kind),
        build_delegation_setup_with_cache_mode(kind, false, &worker),
        SoundnessMode::EthproofsSoundnessCalc,
        &[ProofProfile::Standard],
    );
    let cap = commit(&columns, &setup, &worker);
    assert_eq!(read::<8>(&mut file), HEADER);
    assert_eq!(read::<2>(&mut file), [1, 0]);
    assert_eq!(read::<128>(&mut file).as_slice(), cap);
    assert_eq!(file.read(&mut [0]).unwrap(), 0);
    let receipt = record(&dir.join("delivery.le32"));
    let owner = record(&dir.join("owner.le32"));
    assert!(matches(&cap, &receipt, &owner));
    eprintln!(
        "PASS {} raw cells and 128 cap words in callback, receipt and owner",
        ROWS * WIDTH
    );
    for i in 0..144 {
        let mut changed = receipt;
        changed[i] ^= 1;
        assert!(!matches(&cap, &changed, &owner));
    }
    for i in 1050..1190 {
        let mut changed = owner;
        changed[i] ^= 1;
        assert!(!matches(&cap, &receipt, &changed));
    }
    let mut swapped = cap.clone();
    swapped[..32].rotate_left(16);
    assert!(!matches(&swapped, &receipt, &owner));
    for (col, row) in [(0, ACTIVE - 1), (WIDTH - 1, ACTIVE)] {
        let old = columns[col][row];
        columns[col][row] = BF(u32::from(old.0 == 0));
        assert_ne!(old.0, columns[col][row].0);
        let changed = commit(&columns, &setup, &worker);
        assert_ne!(cap, changed);
        assert!(!matches(&changed, &receipt, &owner));
        columns[col][row] = old;
        eprintln!("PASS changed cell at column {col}, row {row} produced a different cap");
    }
    let mut output = File::create_new(target).unwrap();
    for word in cap {
        output.write_all(&word.to_le_bytes()).unwrap();
    }
    output.sync_all().unwrap();
}
