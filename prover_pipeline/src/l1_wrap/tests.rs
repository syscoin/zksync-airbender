use super::*;
use crate::compression_tests::{compression_artifact, empty_gkr_proof, native_artifact, program};
use prover::definitions::FinalRegisterValue;

fn result() -> L1WrapResult {
    use prover::gkr::prover_config::example_configs::l1_wrap;
    let config = l1_wrap::ethproofs_packed_prover_config();
    let external_challenges_pow_bits = l1_wrap::external_challenges_pow_bits(&config);
    let mut proof = empty_gkr_proof();
    proof.whir_proof.whir_schedule = config.whir_schedule;
    L1WrapResult {
        proof,
        operation_mode: OperationMode::SingleChunk {
            external_challenges_pow_bits,
            register_final_state: [FinalRegisterValue {
                value: 0,
                last_access_timestamp: 0,
            }; 32],
            final_pc: 4,
            final_timestamp: 16,
        },
    }
}

fn wrapped_artifact() -> ProofArtifact {
    let mut checkpoint = compression_artifact();
    checkpoint.target = ProofTarget::L1;
    checkpoint.l1 = Some(L1Bundle::from_result(result()));
    checkpoint
}

fn unused_source() -> ProgramSource {
    ProgramSource::elf("must-not-read.elf")
}

#[test]
fn malformed_l1_envelopes_fail_continuation_checks() {
    validate_artifact_envelope(&wrapped_artifact()).unwrap();
    let mutations: &[(&str, fn(&mut ProofArtifact))] = &[
        ("l1 bundle", |a| a.l1 = None),
        ("production single-chunk operation", |a| {
            a.l1.as_mut().unwrap().operation_mode = OperationMode::MultipleChunks
        }),
        ("production single-chunk operation", |a| {
            if let OperationMode::SingleChunk {
                external_challenges_pow_bits,
                ..
            } = &mut a.l1.as_mut().unwrap().operation_mode
            {
                *external_challenges_pow_bits -= 1;
            }
        }),
        ("WHIR schedule", |a| {
            a.l1.as_mut()
                .unwrap()
                .proof
                .whir_proof
                .whir_schedule
                .base_round
                .num_queries += 1
        }),
        ("non-L1", |a| a.target = ProofTarget::Compression),
        ("reduced-machine family", |a| {
            a.proof = crate::compression_tests::empty_proof()
        }),
    ];
    for (expected, mutate) in mutations {
        let mut checkpoint = wrapped_artifact();
        mutate(&mut checkpoint);
        let error = validate_continuation_request(&checkpoint, ProofTarget::L1).unwrap_err();
        assert!(error.contains(expected), "{expected}: {error}");
    }
}

#[test]
fn native_verifier_rejects_wraps_before_loading_programs() {
    let mode = SoundnessMode::EthproofsSoundnessCalc;
    for artifact in [compression_artifact(), wrapped_artifact()] {
        validate_artifact_envelope(&artifact).unwrap();
        let error = verify_artifact_in_mode(&artifact, &unused_source(), mode).unwrap_err();
        assert!(error.contains("requires recursion-unified"), "{error}");
    }

    let mut artifact = native_artifact();
    artifact.l1 = Some(L1Bundle::from_result(result()));
    let config = ProgramProverConfig {
        backend: ProverBackend::Cpu,
        worker_threads: Some(1),
        ..Default::default()
    };
    let mut session = ProgramProver {
        source: unused_source(),
        program: program(),
        exit_pc: 0,
        backend: BackendImpl::Cpu(PipelineBackend::new(&config)),
        fsv: FsvPrograms::load(ProofTarget::Base, mode, FsvExit::Plain),
        config,
    };
    for error in [
        verify_artifact_in_mode(&artifact, &unused_source(), mode).unwrap_err(),
        session.verify(&artifact).unwrap_err(),
        validate_continuation_request(&artifact, ProofTarget::L1).unwrap_err(),
    ] {
        assert!(error.contains("non-L1"), "{error}");
    }
}
