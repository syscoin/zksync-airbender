use super::*;
use setups::unrolled_circuits::{
    unified_reduced_machine_proth120_2_21, unified_reduced_machine_proth120_2_22,
};
use std::fs;

fn source() -> ProgramSource {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    ProgramSource::legacy_binaries_from_bin(root.join("examples/basic_fibonacci/app.bin"))
}

#[test]
fn ethproofs_l1_wrap_gkr_security_margins() {
    use ::prover::cs::{definitions::NUM_REGISTERS, gkr_compiler::GKRCircuitArtifact};
    use ::prover::field::Proth120;
    use ::prover::gkr::prover_config::{
        example_configs::l1_wrap, pow_bits, BaseSoundness, ProximityRegime,
    };
    use ::prover::transcript::{Keccak256Transcript, Transcript};

    let circuit: GKRCircuitArtifact<Proth120> = serde_json::from_str(include_str!(
        "../../circuit_defs/unrolled_circuits/unified_reduced_machine_proth120_2_22/generated/layout.json"
    ))
    .expect("embedded 2^22 Proth120 unified layout");
    let config = l1_wrap::ethproofs_packed_prover_config();
    assert_eq!(circuit.trace_len, 1 << config.trace_len_log2);
    let BaseSoundness::Ethproofs(ProximityRegime::JohnsonBound { m }) = config.base_soundness
    else {
        panic!("Ethproofs L1 wrap uses a Johnson base");
    };
    assert_eq!(m, 3);
    let loss =
        ((f64::from(m) + 0.5) * 2.0_f64.powf(config.base_lde_factor_log2() as f64 / 2.0)).log2();
    let sampler = Keccak256Transcript::CHALLENGE_POINT_MASS;
    let challenge_bits = f64::from(sampler.random_bits) - f64::from(sampler.max_preimages).log2();
    let lookup_pow = config.lookup_challenges_pow_bits::<_, _, Keccak256Transcript>(&circuit);
    assert_eq!(lookup_pow, 14);
    let shared_pow = l1_wrap::EXTERNAL_CHALLENGES_POW_BITS.max(lookup_pow);
    assert_eq!(shared_pow, 20);

    let lookup_degree = pow_bits::lookup_identity_degree(&circuit);
    let lookup_bits = challenge_bits + f64::from(shared_pow) - (lookup_degree as f64).log2() - loss;
    assert!(lookup_bits >= 100.0, "lookup: {lookup_bits:.9} bits");

    let keys_per_row =
        circuit.memory_layout.ram_access_sets.len() + 1 + circuit.memory_layout.teardown_sets.len();
    let memory_degree = circuit.trace_len * keys_per_row + NUM_REGISTERS + 1;
    let memory_bits =
        challenge_bits + f64::from(shared_pow) - (memory_degree as f64).log2() - 2.0 - loss;
    assert!(
        memory_bits >= 100.0,
        "single-instance memory: {memory_bits:.9} bits"
    );
}

/// Setup-tree level pinned by the wrap verifier.
const SETUP_FRONTIER_LEVEL: usize = 9;

/// Recommits the L1 wrap setup (setup only, no proof), checks its cap against the committed
/// reference wrap proof, and writes the `2^SETUP_FRONTIER_LEVEL` setup-tree nodes at that
/// level, in physical order, for the verifier_evm setup frontier.
#[test]
#[ignore = "recommits both L1 wrap setups and writes their EVM setup frontiers"]
fn export_l1_wrap_setup_frontier() {
    for &mode in SoundnessMode::ALL {
        export_setup_frontier(mode);
    }
}

fn export_setup_frontier(mode: SoundnessMode) {
    use ::prover::field::Proth120;
    use ::prover::gkr::whir::coset_commit::CosetByCosetBaseCommitment;
    use ::prover::merkle_trees::keccak256_for_everything_tree::Keccak256MerkleTreeWithCap;
    use ::prover::worker::Worker;

    let artifact: ProofArtifact =
        proof_fixtures::read_file(proof_fixtures::chain_artifact(mode.file_suffix(), "l1"));
    let bundle = artifact.l1.expect("L1 artifact contains the wrap bundle");
    bundle.validate(mode).expect("committed L1 wrap bundle");
    let setup_commitment = &bundle.proof.whir_proof.setup_commitment;

    let rom = ::prover::common_constants::rom::L1_WRAP_ROM;
    let (mut binary, mut text) =
        load_fsv(&FsvDescriptor::compression(mode, FsvProfile::L1Wrap)).into_words();
    setups::pad_bytecode_for_proving_with_rom(&mut binary, rom);
    setups::pad_bytecode_for_proving_with_rom(&mut text, rom);
    let worker = Worker::new();
    let config =
        ::prover::gkr::prover_config::example_configs::l1_wrap::packed_prover_config_in_mode(mode);
    let setup = match config.trace_len_log2 {
        21 => {
            unified_reduced_machine_proth120_2_21::l1_wrap::l1_wrap_setup(&binary, &text, &worker)
        }
        22 => {
            unified_reduced_machine_proth120_2_22::l1_wrap::l1_wrap_setup(&binary, &text, &worker)
        }
        log2 => panic!("unsupported wrap trace length 2^{log2}"),
    };
    let pack_log2 = config.pack_log2();
    let twiddles = ::prover::fft::Twiddles::new(1 << (config.trace_len_log2 + pack_log2), &worker);
    let inputs: Vec<&[Proth120]> = setup
        .setup
        .hypercube_evals
        .iter()
        .map(|column| &column[..])
        .collect();
    let (commitment, frontier) =
        CosetByCosetBaseCommitment::<Proth120, Keccak256MerkleTreeWithCap>::commit_packed_with_level_nodes(
            &inputs,
            &twiddles,
            config.lde_factor(),
            config.base_oracles_values_per_leaf().trailing_zeros() as usize,
            config.cap_size,
            config.trace_len_log2,
            pack_log2,
            SETUP_FRONTIER_LEVEL,
            &worker,
        );
    let cap = setup_commitment.commitment.cap.cap.clone();
    assert_eq!(
        commitment.get_cap().cap,
        cap,
        "recommitted setup differs from the reference proof's setup cap"
    );
    let digests: Vec<String> = frontier
        .iter()
        .map(|d| d.iter().map(|w| format!("{w:08x}")).collect())
        .collect();
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../verifier_evm/debug_data")
        .join(mode.file_suffix())
        .join("setup_frontier.json");
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(
        &path,
        format!(
            "{}\n",
            serde_json::to_string_pretty(&serde_json::json!({
                "level": SETUP_FRONTIER_LEVEL,
                "cap_size": config.cap_size,
                "digests": digests,
            }))
            .unwrap()
        ),
    )
    .expect("writes the setup frontier");
    println!("wrote {} ({} digests)", path.display(), frontier.len());
}

#[test]
#[should_panic(expected = "Ethproofs Compression instance count must be in 1..=3")]
fn ethproofs_compression_rejects_four_instances() {
    use full_statement_verifier::unified_circuit_statement::verify_unified_circuit_recursion_layer_sec_152_compression_native140;
    use prover::field::{
        baby_bear::base::BabyBearField, baby_bear::ext6::BabyBearExt6, FieldExtension,
    };

    let cap = CompressionProfile::Step.cap_size(SoundnessMode::EthproofsSoundnessCalc);
    let challenge_words = <BabyBearExt6 as FieldExtension<BabyBearField>>::DEGREE
        * prover::definitions::GKRExternalChallenges::<BabyBearField, BabyBearExt6>::TOTAL_CHALLENGES;
    // The instance limit applies before the proof body.
    let mut stream = vec![0u32; cap * 8 + 3 * 32 + 3 + challenge_words];
    stream.push(4);
    let _ = verify_unified_circuit_recursion_layer_sec_152_compression_native140::<
        _,
        verifier_common::errors::DebugErrorCreator,
        { verifier_common::USE_REDUCED_BLAKE2_ROUNDS },
    >(&mut stream.into_iter());
}

#[test]
fn native_path_is_exactly_one_unrolled_pass() {
    let mode = SoundnessMode::EthproofsSoundnessCalc;
    let mut machines = Vec::new();
    let chain = native_chain(mode, &mut |program| {
        if let ChainProgram::Fsv(id, profile, blake, exit, machine) = program {
            assert_eq!(profile, FsvProfile::Standard);
            assert_eq!(blake, BlakeMode::Compression);
            assert_eq!(exit, FsvExit::Plain);
            machines.push((id, machine));
        }
        Ok([machines.len() as u32 + 1; 8])
    })
    .unwrap();
    assert_eq!(
        machines,
        [
            (FsvProgram::UnrolledBaseLayer, SetupMachine::UnrolledReduced),
            (FsvProgram::UnrolledRecursionLayer, SetupMachine::Unified),
            (FsvProgram::UnifiedRecursionLayer, SetupMachine::Unified),
        ]
    );
    assert_eq!(chain.record().1, [0, 1, 0, 3]);
}

#[test]
fn only_registered_native_setups_are_required() {
    let mode = SoundnessMode::EthproofsSoundnessCalc;
    let target = ProofTarget::RecursionUnified;
    let mut trusted =
        compute_trusted_params(&source(), mode, target, ProverBackend::Cpu, FsvExit::Plain)
            .unwrap();
    assert_eq!(trusted.programs.len(), 4);
    let (identity, state) = trusted.native_identity(target).unwrap();
    assert_eq!(state, [0, 1, 0, 3]);
    assert_eq!(
        identity,
        native_chain_hash(&source(), mode, target, FsvExit::Plain).unwrap()
    );
    for i in 0..4 {
        let record = trusted.programs.remove(i);
        assert!(trusted
            .native_identity(target)
            .unwrap_err()
            .contains("no record"));
        trusted.programs.insert(i, record);
    }
    for other in [ProofTarget::Compression, ProofTarget::L1] {
        assert!(trusted.native_identity(other).is_err());
        for exit in [FsvExit::Plain, FsvExit::ZkMasking] {
            assert!(native_chain_hash(&source(), mode, other, exit).is_err());
        }
    }
}

#[test]
fn native_erc20_statement_and_counts() {
    use full_statement_verifier::native_count::Count;
    let bytes =
        fs::read(Path::new(env!("CARGO_MANIFEST_DIR")).join("../fixtures/native/erc20_3840.le32"))
            .unwrap();
    assert_eq!(bytes.len(), 1_403_572);
    let (words, tail) = bytes.as_chunks::<4>();
    assert!(tail.is_empty());
    let mut words: Vec<_> = words.iter().copied().map(u32::from_le_bytes).collect();
    let verify = |stream| {
        native_verify_unified_in_mode(stream, false, SoundnessMode::EthproofsSoundnessCalc)
    };
    let (output, raw) = verify(words.clone()).unwrap();
    assert_eq!(
        &output[..8],
        &[
            1333992052, 3645913128, 797161842, 1622187212, 3841231146, 3004290895, 1056154965,
            2881378707
        ]
    );
    assert_eq!(
        &output[8..],
        &[
            3886192289, 266163962, 4287547793, 989073610, 216254472, 703603512, 1161000579,
            3443420274
        ]
    );
    let (state, components) = Count::decode(raw);
    assert_eq!(state, [0, 5, 0, 3]);
    assert_eq!((components, Count::programs(state)), (735, 8));
    words.push(0);
    assert!(verify(words).unwrap_err().contains("trailing"));
}
