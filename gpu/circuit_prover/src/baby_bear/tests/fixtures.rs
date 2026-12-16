use super::*;
use gpu_core::primitives::field::Ext4Field;
use prover::tests::gkr::orchestration::canonical_fixtures::CanonicalCircuit;

pub(super) struct CommittedProof<E: Field + FieldExtension<BF>> {
    pub proof: GKRProof<BF, E, DefaultTreeConstructor>,
    pub bytes: Vec<u8>,
}

pub(super) fn validate_committed_proof<E: Field + FieldExtension<BF>>(
    circuit: CanonicalCircuit,
    config: &ProverConfig,
    proof: &GKRProof<BF, E, DefaultTreeConstructor>,
) {
    assert_eq!(
        proof.whir_proof.whir_schedule, config.whir_schedule,
        "committed proof/config schedule mismatch"
    );
    let compiled = circuit.compiled_circuit(&test_artifact_path(""));
    let geometry = BaseCommitmentGeometry::from_config(config, BaseColumns::of(&compiled));
    assert_eq!(
        proof.whir_proof.memory_commitment.num_columns,
        geometry.oracle(BaseOracleRole::Memory).physical_columns(),
        "committed proof/circuit memory width mismatch"
    );
    assert_eq!(
        proof.whir_proof.witness_commitment.num_columns,
        geometry.oracle(BaseOracleRole::Witness).physical_columns(),
        "committed proof/circuit witness width mismatch"
    );
    assert_eq!(1 << config.trace_len_log2, compiled.trace_len);
}

pub(super) fn load_committed_proof<
    E: Field + FieldExtension<BF> + serde::Serialize + serde::de::DeserializeOwned,
>(
    circuit: CanonicalCircuit,
    mode: circuit_common::SoundnessMode,
) -> CommittedProof<E> {
    let root = test_artifact_path("");
    let bytes = std::fs::read(circuit.proof_path(&root, mode)).unwrap();
    let proof = proof_fixtures::decode(&bytes);
    validate_committed_proof(circuit, &circuit.prover_config(&root, mode), &proof);
    CommittedProof { proof, bytes }
}

#[test]
fn cpu_loads_complete_committed_proof_set() {
    use prover::tests::gkr::orchestration::canonical_fixtures::canonical_circuits;
    for &mode in circuit_common::SoundnessMode::ALL {
        for circuit in canonical_circuits(mode) {
            let loaded = load_committed_proof::<Ext4Field>(circuit, mode);
            assert_eq!(
                proof_fixtures::encode(&loaded.proof, Vec::new()),
                loaded.bytes
            );
        }
    }
}

#[test]
#[should_panic(expected = "committed proof/config schedule mismatch")]
fn cpu_committed_proof_rejects_other_soundness_config() {
    let circuit = CanonicalCircuit::AddSubLuiAuipcMop;
    let loaded = load_committed_proof::<Ext4Field>(circuit, circuit_common::SoundnessMode::DEFAULT);
    validate_committed_proof(
        circuit,
        &circuit.prover_config(
            &test_artifact_path(""),
            circuit_common::SoundnessMode::EthproofsSoundnessCalc,
        ),
        &loaded.proof,
    );
}

#[test]
#[should_panic(expected = "committed proof/circuit memory width mismatch")]
fn cpu_committed_proof_rejects_other_circuit() {
    let loaded = load_committed_proof::<Ext4Field>(
        CanonicalCircuit::AddSubLuiAuipcMop,
        circuit_common::SoundnessMode::DEFAULT,
    );
    let other = CanonicalCircuit::ShiftBinop;
    validate_committed_proof(
        other,
        &other.prover_config(
            &test_artifact_path(""),
            circuit_common::SoundnessMode::DEFAULT,
        ),
        &loaded.proof,
    );
}

#[test]
#[should_panic(expected = "missing field `c2`")]
fn cpu_ext6_rejects_quartic_fixture() {
    load_committed_proof::<E4>(
        CanonicalCircuit::AddSubLuiAuipcMop,
        circuit_common::SoundnessMode::DEFAULT,
    );
}

#[test]
fn cpu_ext6_compiled_geometry() {
    use gpu_gkr::baby_bear::proof_layout::{build_proof_layout_inputs_for_geometry, ProofLayout};
    use prover::tests::gkr::orchestration::canonical_fixtures::CANONICAL_CIRCUITS;
    use std::collections::BTreeSet;

    let mode = circuit_common::SoundnessMode::EthproofsSoundnessCalc;
    let mut seen = BTreeSet::new();
    let mut check = |typ: CircuitType, compiled: Arc<GKRCircuitArtifact<BF>>, profile| {
        assert_eq!(typ.get_domain_size(), compiled.trace_len);
        let config = execution_prover::config::prover_config_in_mode(typ, &compiled, profile, mode);
        assert_eq!(config.security_level, SecurityLevel::Sec152);
        let geometry = BaseCommitmentGeometry::from_config(&config, BaseColumns::of(&compiled));
        let programs = GkrPrograms::compile(typ, compiled).unwrap();
        let schedule = &config.whir_schedule;
        let dims = build_proof_layout_inputs_for_geometry(
            &programs,
            schedule,
            config.sumcheck_explicit_output_size_log_2 as u32,
            geometry,
        );
        let layout = ProofLayout::new(&dims);
        assert_eq!(layout.total_bytes % 96, 0);
        let storage = vec![0u8; layout.total_bytes + 31];
        let align = storage.as_ptr().align_offset(32);
        let slab = &storage[align..][..layout.total_bytes];
        for (round, params) in schedule.internal_rounds.iter().enumerate() {
            assert_eq!(
                layout
                    .whir_intermediate_query_leaves_host(slab, round)
                    .len(),
                params.num_queries << params.folding_log2
            );
        }
        seen.insert((
            config.whir_message_size_log2(),
            config.is_virtual_packing(),
            config.merged_memory_and_witness(),
        ));
    };
    for circuit in CANONICAL_CIRCUITS
        .into_iter()
        .chain([CanonicalCircuit::Compression])
    {
        let typ = canonical_circuit_type(circuit);
        // The committed unified fixture has 2^23 rows for compression. Standard
        // execution uses the 2^24 layout from the same circuit definition.
        let compiled = Arc::new(match circuit {
            CanonicalCircuit::UnifiedReducedMachine => {
                unified_reduced_machine::get_circuit_for::<24>(true)
            }
            _ => circuit.compiled_circuit(&test_artifact_path("")),
        });
        let profile = if circuit == CanonicalCircuit::Compression {
            ProofProfile::Compression
        } else {
            ProofProfile::Standard
        };
        check(typ, compiled, profile);
    }
    // The split Blake G circuit has a generated layout but no upstream proof fixture.
    check(
        CircuitType::Delegation(DelegationCircuitType::Blake2GFunction),
        Arc::new(
            serde_json::from_slice(
                &std::fs::read(test_artifact_path(
                    "circuit_defs/blake2_g_function/generated/layout.json",
                ))
                .unwrap(),
            )
            .unwrap(),
        ),
        ProofProfile::Standard,
    );
    // The 2^20-row Blake circuit packs four rows into a 2^22 message.
    assert_eq!(
        seen,
        BTreeSet::from([
            (22, true, false),
            (23, false, false),
            (24, false, false),
            (23, false, true)
        ])
    );
}
