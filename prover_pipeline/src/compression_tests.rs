use super::*;
use prover::definitions::GKRExternalChallenges;
use prover::gkr::whir::{WhirBaseLayerCommitmentAndQueries, WhirPolyCommitProof};
use setups::unrolled_circuits::unified_reduced_machine;

pub(super) fn empty_gkr_proof<
    F: prover::field::PrimeField,
    E: prover::field::FieldExtension<F> + prover::field::Field,
    T: prover::merkle_trees::ColumnMajorMerkleTreeConstructor<F>,
>() -> prover::gkr::prover::GKRProof<F, E, T> {
    let empty_commitment = || WhirBaseLayerCommitmentAndQueries {
        commitment: Default::default(),
        num_columns: 0,
        evals: vec![],
        queries: vec![],
    };
    prover::gkr::prover::GKRProof {
        external_challenges: GKRExternalChallenges::default(),
        final_explicit_evaluations: Default::default(),
        sumcheck_intermediate_values: Default::default(),
        whir_proof: WhirPolyCommitProof {
            setup_commitment: empty_commitment(),
            memory_commitment: empty_commitment(),
            witness_commitment: empty_commitment(),
            intermediate_whir_oracles: vec![],
            base_sumcheck_polys: vec![],
            base_folding_pow_nonces: vec![],
            base_queries_pow_nonce: 0,
            batching_challenge_pow_nonce: 0,
            final_monomials: vec![],
            whir_schedule: Default::default(),
        },
        grand_product_accumulator_computed: Default::default(),
        inits_and_teardowns_top_bits: vec![],
        lookup_challenges_pow_nonce: 0,
    }
}

pub(super) fn program() -> LoadedProgram {
    let keccak = keccak256(&[]);
    LoadedProgram {
        bin_keccak: keccak,
        text_keccak: keccak,
        bin_u32: vec![0x0000_0013],
        text_u32: vec![0x0000_0013],
    }
}

pub(super) fn empty_proof() -> ProgramProof {
    ProgramProof {
        riscv_proofs: BTreeMap::new(),
        compiled_riscv_circuits: BTreeMap::new(),
        inits_and_teardown_proofs: vec![],
        inits_and_teardowns_circuit: None,
        delegation_proofs: BTreeMap::new(),
        compiled_delegation_circuits: BTreeMap::new(),
        register_final_values: vec![],
        final_pc: 0,
        final_timestamp: prover::common_constants::INITIAL_TIMESTAMP,
        end_params: [0; 8],
        recursion_chain_preimage: None,
        pow_challenge: 0,
        num_it_circuits: None,
    }
}

/// Only the fields inspected by the host envelope checks are populated.
fn fake_compression_proof(instances: usize) -> ProgramProof {
    let family = CompressionProfile::Step.circuit().get_family_idx() as u32;
    let schedule = CompressionProfile::Step
        .config(SoundnessMode::EthproofsSoundnessCalc)
        .whir_schedule;
    let mut proof = empty_proof();
    proof.riscv_proofs.insert(
        family,
        (0..instances)
            .map(|_| {
                let mut instance = empty_gkr_proof();
                instance.whir_proof.whir_schedule = schedule.clone();
                instance
            })
            .collect(),
    );
    proof
        .compiled_riscv_circuits
        .insert(family, unified_reduced_machine::get_circuit_for::<23>(true));
    proof.num_it_circuits = Some(1);
    proof
}

pub(super) fn native_artifact() -> ProofArtifact {
    let mut chain = FsvRecursionChain::begin(&[1; 8]);
    chain.advance(VerifiedProof::Unrolled, &[2; 8]);
    chain.advance(VerifiedProof::UnifiedWithDelegation, &[3; 8]);
    chain.advance(VerifiedProof::UnifiedWithDelegation, &[4; 8]);
    finalize_artifact(
        &ProgramProverConfig {
            backend: ProverBackend::Cpu,
            ..Default::default()
        },
        0,
        &program(),
        RecursionState {
            stage: ProofTarget::RecursionUnified,
            l1: None,
            proof: empty_proof(),
            setups: BTreeMap::new(),
            chain_end_params: (1..=4).map(|i| [i; 8]).collect(),
            chain,
            input_is_base: false,
            timings: ProofTimingsMs::default(),
            program_cycles: 102,
        },
    )
}

pub(super) fn compression_artifact() -> ProofArtifact {
    let mut artifact = native_artifact();
    artifact.target = ProofTarget::Compression;
    artifact.proof = fake_compression_proof(1);
    for word in [5, 6, 6] {
        artifact
            .chain
            .advance(VerifiedProof::UnifiedWithoutDelegation, &[word; 8]);
        artifact.chain_end_params.push([word; 8]);
    }
    artifact
}

#[test]
fn ethproofs_compression_gkr_security_margins() {
    use full_statement_verifier::unified_circuit_statement::ETHPROOFS_COMPRESSION_MAX_INSTANCES;
    use prover::field::baby_bear::{base::BabyBearField, ext6::BabyBearExt6};
    use prover::gkr::prover_config::{pow_bits, BaseSoundness, ProximityRegime};
    use prover::transcript::{Blake2sTranscript, Transcript};

    let mode = SoundnessMode::EthproofsSoundnessCalc;
    let circuit = &unified_reduced_machine::get_circuit_for::<23>(true);
    type T = Blake2sTranscript<false, BabyBearExt6>;
    let config = CompressionProfile::Step.config(mode);
    let BaseSoundness::Ethproofs(ProximityRegime::JohnsonBound { m }) = config.base_soundness
    else {
        panic!("Ethproofs Compression uses a Johnson base");
    };
    let loss =
        ((f64::from(m) + 0.5) * 2.0_f64.powf(config.base_lde_factor_log2() as f64 / 2.0)).log2();
    let sampler = <T as Transcript<BabyBearField, BabyBearExt6>>::CHALLENGE_POINT_MASS;
    let challenge_bits = f64::from(sampler.random_bits) - f64::from(sampler.max_preimages).log2();
    assert_eq!(m, 3);

    assert_eq!(circuit.trace_len, 1 << config.trace_len_log2);
    let pow = pow_bits::native_ext6::lookup_pow_bits(&config, circuit);
    let lookup_bits = challenge_bits + f64::from(pow)
        - (pow_bits::lookup_identity_degree(circuit) as f64).log2()
        - loss;
    assert!(lookup_bits >= 152.0, "lookup: {lookup_bits:.9} bits");
    let memory_pow_bits = verifier_common::MEMORY_DELEGATION_POW_BITS;
    assert_eq!(memory_pow_bits, 19);
    let keys_per_row =
        circuit.memory_layout.ram_access_sets.len() + 1 + circuit.memory_layout.teardown_sets.len();
    let boundary_keys = prover::cs::definitions::NUM_REGISTERS + 1;
    for (k, expected_degree) in [(1, 50_331_681), (2, 100_663_329), (3, 150_994_977)] {
        let degree = k * circuit.trace_len * keys_per_row + boundary_keys;
        let bits = challenge_bits - (degree as f64).log2() - 2.0 + memory_pow_bits as f64
            - k as f64 * loss;
        assert_eq!(degree, expected_degree);
        assert!(bits >= 152.0, "memory k={k}, j={k}: {bits:.9} bits");
    }
    assert_eq!(ETHPROOFS_COMPRESSION_MAX_INSTANCES, 3);
    assert_eq!(
        compression_schedule(mode)
            .iter()
            .map(|&(_, _, count)| count)
            .collect::<Vec<_>>(),
        [3, 2, 1]
    );
}

#[test]
fn compression_artifacts_require_the_fixed_chain_tail() {
    let mut artifact = compression_artifact();
    assert_eq!(chain_unrolled_layers(&artifact).unwrap(), 1);
    artifact.target = ProofTarget::L1;
    artifact.chain_end_params.pop();
    assert_eq!(chain_unrolled_layers(&artifact).unwrap(), 0);
    artifact.chain_end_params.pop();
    assert!(chain_unrolled_layers(&artifact).is_err());
}

#[test]
fn native_artifact_rejects_compression_sized_setup_caps() {
    let family = UnrolledCircuitType::Unified.get_family_idx() as u32;
    let mut artifact = native_artifact();
    let setup = |cap_size| setups::UnrolledCircuitSetupParams {
        family_idx: family,
        capacity: UnrolledCircuitType::Unified.get_domain_size() as u32,
        setup_caps: prover::merkle_trees::MerkleTreeCapVarLength {
            cap: vec![[7; 8]; cap_size],
        },
    };
    artifact.setups.insert(family, setup(16));
    validate_artifact_envelope(&artifact).unwrap();
    artifact.setups.insert(
        family,
        setup(CompressionProfile::Step.cap_size(artifact.soundness_mode)),
    );
    let err = verify_artifact_in_mode(
        &artifact,
        &ProgramSource::elf("must-not-read.elf"),
        artifact.soundness_mode,
    )
    .unwrap_err();
    assert!(err.contains("leafs"), "{err}");
}

#[test]
fn native_artifact_requires_one_unrolled_layer() {
    for layers in [3, 5] {
        let mut artifact = native_artifact();
        artifact.chain_end_params.resize(layers, [5; 8]);
        let err = verify_artifact_in_mode(
            &artifact,
            &ProgramSource::elf("must-not-read.elf"),
            artifact.soundness_mode,
        )
        .unwrap_err();
        assert!(err.contains("one-prefix"), "{err}");
    }
}

#[test]
fn native_artifact_requires_the_trusted_chain() {
    let source = ProgramSource::legacy_binaries_from_bin(
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../examples/basic_fibonacci/app.bin"),
    );
    let program = load_program(&source).unwrap();
    let mut artifact = native_artifact();
    artifact.program_bin_keccak = program.bin_keccak;
    artifact.program_text_keccak = program.text_keccak;
    // The synthetic history is internally consistent but does not prove this program.
    validate_artifact_chain(&artifact).unwrap();
    let error = verify_artifact_in_mode(&artifact, &source, artifact.soundness_mode).unwrap_err();
    assert!(
        error.contains("do not match the trusted per-layer end-params"),
        "{error}"
    );
}

#[test]
fn compression_proof_profile_requires_the_trace_and_every_instance_schedule() {
    let mode = SoundnessMode::EthproofsSoundnessCalc;
    let profile = CompressionProfile::Step;
    let family = profile.circuit().get_family_idx() as u32;
    for &(_, scheduled, instances) in compression_schedule(mode) {
        assert_eq!(scheduled, profile);
        let mut proof = fake_compression_proof(instances);
        validate_compression_proof(&proof, profile, instances, mode).unwrap();
        proof.riscv_proofs.get_mut(&family).unwrap()[instances - 1]
            .whir_proof
            .whir_schedule
            .base_round
            .num_queries += 1;
        assert!(validate_compression_proof(&proof, profile, instances, mode)
            .unwrap_err()
            .contains("WHIR schedule"));
    }
    let proof = fake_compression_proof(2);
    assert!(validate_compression_proof(&proof, profile, 1, mode)
        .unwrap_err()
        .contains("expected 1"));
    let mut proof = fake_compression_proof(1);
    proof
        .compiled_riscv_circuits
        .insert(family, unified_reduced_machine::get_circuit(true));
    assert!(validate_compression_proof(&proof, profile, 1, mode)
        .unwrap_err()
        .contains("trace length"));
}

#[test]
fn ethproofs_compression_envelope_uses_its_last_step_profile() {
    let mut artifact = compression_artifact();
    artifact
        .validate_expected_mode(SoundnessMode::EthproofsSoundnessCalc)
        .unwrap();
    validate_artifact_envelope(&artifact).unwrap();
    validate_continuation_request(&artifact, ProofTarget::L1).unwrap();
    let family = CompressionProfile::Step.circuit().get_family_idx() as u32;
    artifact.proof.riscv_proofs.get_mut(&family).unwrap()[0]
        .whir_proof
        .whir_schedule
        .base_round
        .num_queries += 1;
    assert!(validate_artifact_envelope(&artifact)
        .unwrap_err()
        .contains("WHIR schedule"));
}
