//! Generate a complete 255 component from the registered Unrolled columns.
//! The component uses the real memory challenge, but verification here
//! does not include the other ten jobs or the global permutation check.
use super::{BabyBearJobs, CpuCircuitPrecomputations};
use crate::jobs::whir_storage;
use crate::upstream::{
    prove_configured_with_gkr_with_storage_and_backend, Blake2sTranscript, DefaultTreeConstructor,
    GKRExternalChallenges, GKRFullWitnessTrace, OperationMode, BF, EF,
};
use ::prover::transcript::pow::{audit, chain};
use execution_prover::backend::CircuitPrecomputation;
use execution_prover::config::SoundnessMode;
use execution_prover::setup::CanonicalCircuitSetup;
use execution_prover::ProofProfile;
use execution_prover_model::circuit_type::{CircuitType, UnrolledCircuitType};
use field::{Field, FieldExtension, PrimeField};
use full_statement_verifier::imports::ethproofs_soundcalc::inits_and_teardowns::verify;
use std::{alloc::Global, fs, io::Write, path::PathBuf};
use verifier_common::errors::DebugErrorCreator;
use verifier_common::non_determinism_source::{NonDeterminismSource, U32WordNonDeterminismSource};
use worker::Worker;

const N: usize = 1 << 24;
const BLOCK: usize = 4096;
const P: u32 = 2_013_265_921;
const EVAL_START: usize = 8 + 128 + 2;
const EVAL_END: usize = EVAL_START + 192;

fn path(k: &str) -> PathBuf {
    std::env::var_os(k).expect(k).into()
}

fn words(file: PathBuf) -> Vec<u32> {
    let bytes = fs::read(file).unwrap();
    let (chunks, rest) = bytes.as_chunks::<4>();
    assert!(rest.is_empty());
    chunks.iter().copied().map(u32::from_le_bytes).collect()
}

fn save(file: PathBuf, data: &[u32]) {
    let mut f = fs::File::create_new(file).unwrap();
    f.write_all(
        data.iter()
            .flat_map(|x| x.to_le_bytes())
            .collect::<Vec<_>>()
            .as_slice(),
    )
    .unwrap();
    f.sync_all().unwrap();
}

fn raw(v: u32) -> BF {
    assert!(v < P);
    BF::from_raw_u32(v)
}

fn field(s: &[u32]) -> EF {
    assert_eq!(s.len(), 6);
    EF::from_array_of_base(std::array::from_fn(|i| raw(s[i])))
}

fn put(buf: &mut Vec<u32>, e: EF) {
    buf.extend(
        <EF as FieldExtension<BF>>::into_coeffs(e)
            .iter()
            .map(|x| x.as_u32_raw_repr_reduced()),
    );
}

struct Input {
    cap: Vec<u32>,
    tops: Vec<u32>,
    external: GKRExternalChallenges<BF, EF>,
    reference: Vec<u32>,
}

fn input() -> Input {
    let dir = path("FF09_APP_OUTPUT");
    assert!(dir.join("complete").is_file());
    let owner = words(dir.join("owner.le32"));
    let caps = words(path("FF09_ALL_CAPS"));
    let e = words(dir.join("challenges.le32"));
    let products = words(path("FF09_PRODUCTS"));
    assert_eq!(
        (owner.len(), caps.len(), e.len(), products.len()),
        (1589, 3085, 42, 11 * 192)
    );
    assert!(caps[1496..] == owner);
    let h = &caps[136 * 6..136 * 7];
    assert_eq!(&h[..8], &[255, 0, 1 << 24, 32, 0, 8, 2, 0]);
    assert_eq!(&owner[108..111], &[1, 0, 8]);
    assert_eq!(&owner[119..122], &[1, 2, 8]);
    assert_eq!(owner[186], 8);
    assert!(owner[122..186] == h[8..72] && owner[187..251] == h[72..136]);
    let tops = owner[111..119].to_vec();
    for (i, &x) in tops.iter().enumerate() {
        assert!(x < 32 && !tops[..i].contains(&x));
    }
    let challenges: Vec<_> = e.as_chunks::<6>().0.iter().map(|x| field(x)).collect();
    Input {
        cap: h[8..].to_vec(),
        tops,
        external: GKRExternalChallenges::from_slice(&challenges),
        reference: products[192 * 6..192 * 7].to_vec(),
    }
}

fn restore(v: &Input) -> GKRFullWitnessTrace<BF, Global, Global> {
    let dir = path("FF09_COLUMN_OUTPUT");
    assert!(dir.join("complete").is_file());
    let data = words(dir.join("255.le32"));
    assert_eq!(
        &data[..13],
        &[
            0x31433946,
            0x50607080,
            0x10203040,
            255,
            0,
            1 << 24,
            32,
            0,
            8,
            2,
            0,
            u32::MAX,
            0
        ]
    );
    assert!(data[13..141] == v.cap && data[141..149] == v.tops);
    let mut s = &data[149..];
    let mut trace = GKRFullWitnessTrace::new(N, 0, 0, 0, 0, 0, 0, Global, Global);
    for i in 0..32 {
        assert_eq!(s[0], i);
        s = &s[1..];
        let mut column = Vec::with_capacity(N);
        for _ in 0..N / BLOCK {
            let (&x, tail) = s.split_first().unwrap();
            s = tail;
            if x == u32::MAX {
                let (block, tail) = s.split_at(BLOCK);
                s = tail;
                assert!(block.iter().any(|&x| x != block[0]));
                column.extend(block.iter().copied().map(raw));
            } else {
                column.resize(column.len() + BLOCK, raw(x));
            }
        }
        assert_eq!(column.len(), N);
        trace.column_major_memory_trace.push(column);
    }
    assert!(s.is_empty());
    trace
}

struct Reader<'a> {
    tape: &'a [u32],
    at: usize,
    events: Vec<u32>,
}

impl U32WordNonDeterminismSource for Reader<'_> {
    fn read_word(&mut self) -> u32 {
        let word = self.tape[self.at];
        self.at += 1;
        word
    }
}

impl NonDeterminismSource<BF> for Reader<'_> {
    fn read_field_element(&mut self) -> BF {
        BF::from_raw_repr_with_reduction(self.read_word())
    }

    fn sumcheck_coefficients(&mut self, claim: EF, weight: Option<EF>) -> Option<[BF; 24]> {
        // Observe the request without supplying inferred coefficients.
        self.events
            .extend([u32::try_from(self.at).unwrap(), u32::from(weight.is_some())]);
        put(&mut self.events, claim);
        put(&mut self.events, weight.unwrap_or(EF::ZERO));
        None
    }
}

struct Replay {
    requests: Vec<u32>,
    reads: Vec<u32>,
    actions: Vec<u32>,
}

fn check(v: &Input, tape: &[u32], searches: Option<&audit::ProbeCapture>) -> Replay {
    assert!(tape[..8] == v.tops && tape[8..136] == v.cap);
    assert!(tape[EVAL_START..EVAL_END] == v.reference);
    let mut plain = tape.iter().copied();
    let (result, reads, actions) = audit::capture_transcript(1 << 16, 1 << 22, || {
        verify::<_, DebugErrorCreator>(&v.external, &mut plain)
    })
    .unwrap();
    let original = result.unwrap();
    assert_eq!(plain.len(), 0);
    let mut reader = Reader {
        tape,
        at: 0,
        events: Vec::new(),
    };
    let (observed, other_reads, other_actions) =
        audit::capture_transcript(1 << 16, 1 << 22, || {
            verify::<_, DebugErrorCreator>(&v.external, &mut reader)
        })
        .unwrap();
    let observed = observed.unwrap();
    assert!(other_reads == reads && other_actions == actions);
    // Match by occurrence. Identical inputs must not collapse distinct searches.
    let mut work = 0;
    for read in &reads {
        if let audit::Read::Verify {
            seed, nonce, bits, ..
        } = read
        {
            if let Some(log) = searches {
                let (source, report) = log.search(work).unwrap();
                assert!(source.0 == *seed && report.winner == *nonce && report.bits == *bits);
            }
            work += 1;
        }
    }
    assert_eq!(work, 36);
    if let Some(log) = searches {
        assert_eq!(log.start_rows().unwrap().len(), work);
        println!(
            "PASS all 36 work verifications match their search seed, winner and width in order"
        );
    }
    assert_eq!(reader.at, tape.len());
    for out in [original, observed] {
        assert!(out.memory_caps_flattened() == v.cap);
        assert!(out.inits_and_teardowns_top_bits.as_slice() == v.tops);
        for (side, expected) in [
            out.grand_product_read_set_accumulator,
            out.grand_product_write_set_accumulator,
        ]
        .into_iter()
        .enumerate()
        {
            let mut value = EF::ONE;
            for x in v.reference[side * 96..(side + 1) * 96].as_chunks::<6>().0 {
                value.mul_assign(&field(x));
            }
            assert!(value == expected);
        }
    }
    let (events, rest) = reader.events.as_chunks::<14>();
    assert!(rest.is_empty());
    assert_eq!(events[0][0] as usize, EVAL_END);
    assert!(events.windows(2).all(|p| p[0][0] < p[1][0]));
    let n = events.partition_point(|e| e[1] == 1);
    assert_eq!(n, 270 + 3 * 24);
    assert_eq!(events.len() - n, 23);
    assert_eq!(events[n][0], 9296);
    assert!(events[n..].iter().all(|e| e[1] == 0));
    println!("PASS native140 component 255 verified twice, all {} words consumed, {} GKR and {} WHIR requests", tape.len(),n,events.len()-n);
    println!(
        "PASS owner, 8 windows, 128 cap words, 192 ordered evaluations and two memory products"
    );
    let bytes = audit::encode_reader(&reads).unwrap();
    let (chunks, rest) = bytes.as_chunks::<4>();
    assert!(rest.is_empty() && !chunks.is_empty() && !actions.words().is_empty());
    println!(
        "PASS {} reader observations, {} transcript words",
        reads.len(),
        actions.words().len()
    );
    Replay {
        requests: reader.events,
        reads: chunks.iter().copied().map(u32::from_le_bytes).collect(),
        actions: actions.words().to_vec(),
    }
}

#[test]
#[ignore = "requires the registered 5757 capture and a dedicated CPU host"]
fn prove_component() {
    let dir = path("FF09_STANDALONE");
    assert!(!dir.exists());
    let v = input();
    let worker = Worker::new_with_num_threads(2);
    let mut jobs = BabyBearJobs::default();
    let profile = ProofProfile::Standard;
    let setup = CpuCircuitPrecomputations::from_canonical(
        CircuitType::Unrolled(UnrolledCircuitType::InitsAndTeardowns),
        CanonicalCircuitSetup::Riscv(setups::inits_and_teardowns_circuit_setup::<Global>(
            true, &worker,
        )),
        SoundnessMode::EthproofsSoundnessCalc,
        &[profile],
    );
    jobs.initialize_setup(&setup, &worker);
    let c = setup.compiled_circuit();
    let config = setup.config(profile);
    assert_eq!(
        (
            c.trace_len,
            c.memory_layout.total_width,
            c.witness_layout.total_width
        ),
        (N, 32, 0)
    );
    assert_eq!(
        (config.cap_size, config.lde_factor(), config.pack_log2()),
        (16, 2, 0)
    );
    let twiddles = jobs.twiddles(N, &worker);
    let trace = restore(&v);
    println!("PASS restored 536870912 memory cells, standard standalone CPU profile");
    let (proof, probes, advances) = audit::capture_advances(256, 1 << 25, 1 << 16, || {
        let _job = chain::job_scope(|| (chain::Family::Standalone, 0));
        prove_configured_with_gkr_with_storage_and_backend::<
            BF,
            EF,
            DefaultTreeConstructor,
            Blake2sTranscript,
            _,
            _,
        >(
            c,
            &v.external,
            trace,
            &setup.setup,
            setup.setup_commitment(profile),
            &*twiddles,
            config,
            OperationMode::MultipleChunks,
            whir_storage(profile, config),
            v.tops.clone(),
            N,
            &jobs.backend,
            &jobs.gkr_backend,
            &worker,
        )
    })
    .unwrap();
    let tape = verifier_common::gkr::flatten::flatten_gkr_proof_for_nds(
        &proof,
        c,
        verifier_common::BLAKE_MODE,
    );
    fs::create_dir(&dir).unwrap();
    save(dir.join("proof.le32"), &tape);
    save(dir.join("advances.le32"), advances.as_flattened());
    println!(
        "PASS {} prover draw advances at worker offsets",
        advances.len()
    );
    let starts = probes.start_rows().unwrap();
    save(dir.join("starts.le32"), starts.as_flattened());
    let mut events =
        std::io::BufWriter::new(fs::File::create_new(dir.join("events.le32")).unwrap());
    let mut obs =
        std::io::BufWriter::new(fs::File::create_new(dir.join("observations.le32")).unwrap());
    probes.write_records(&mut events, &mut obs).unwrap();
    for out in [&mut events, &mut obs] {
        out.flush().unwrap();
        out.get_ref().sync_all().unwrap();
    }
    let attempts = probes.log().checked_attempts().unwrap();
    assert_eq!(
        (attempts.lookups, attempts.whir, attempts.memory.len()),
        (1, 35, 0)
    );
    let counts = &probes.log().counts;
    let candidates = counts.iter().map(|x| x.candidates).sum::<u64>();
    let passing = counts.iter().map(|x| x.passing_candidates).sum::<u64>();
    println!(
        "PASS {} searches, {} candidates, {} passes, {} work observations",
        starts.len(),
        candidates,
        passing,
        probes.observations().len()
    );
    let replay = check(&v, &tape, Some(&probes));
    save(dir.join("requests.le32"), &replay.requests);
    save(dir.join("reads.le32"), &replay.reads);
    save(dir.join("actions.le32"), &replay.actions);
    fs::File::create_new(dir.join("complete")).unwrap();
}

#[test]
#[ignore = "requires a saved component and the original application inputs"]
fn verify_component() {
    let dir = path("FF09_STANDALONE");
    assert!(dir.join("complete").is_file());
    let v = input();
    let tape = words(dir.join("proof.le32"));
    let replay = check(&v, &tape, None);
    assert!(replay.requests == words(dir.join("requests.le32")));
    assert!(replay.reads == words(dir.join("reads.le32")));
    assert!(replay.actions == words(dir.join("actions.le32")));
}
