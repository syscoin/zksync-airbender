use field::Proth120;
use prover::definitions::{SoundnessMode, INNER_BLAKE2S_ROUNDS};
use prover::fft::Twiddles;
use prover::gkr::prover_config::{example_configs::l1_wrap, naive_same_size_schedule, pow_bits};
use prover::gkr::whir::coset_commit::CosetByCosetBaseCommitment;
use prover::merkle_trees::keccak256_for_everything_tree::Keccak256MerkleTreeWithCap;
use prover::merkle_trees::keccak256_hash_leafs::KECCAK256_MERKLE_DIGEST_BYTES;
use riscv_transpiler::elf::{read_elf_from_path_with_rom, ElfReadMode};
use setups::unrolled_circuits::{
    unified_reduced_machine_proth120_2_21, unified_reduced_machine_proth120_2_22,
};
use std::{env, fs, path::PathBuf};
use verifier_common::fsv_binaries::FsvProfile;
use verifier_evm::encoding::FormatParams;
use worker::Worker;

fn main() {
    let args: Vec<_> = env::args_os().skip(1).map(PathBuf::from).collect();
    let [elf, output] = args.as_slice() else {
        panic!("expected a regenerated L1 wrap ELF and an output directory");
    };
    assert_eq!(INNER_BLAKE2S_ROUNDS, 10);
    let image = read_elf_from_path_with_rom(elf, ElfReadMode::Legacy, FsvProfile::L1Wrap.rom())
        .expect("read L1 wrap ELF");
    let binary = image.flattened_binary.as_ref().expect("wrap binary");
    let final_pc = trace_and_split::setups::program_setups::find_binary_exit_point(binary);
    let worker = Worker::new();
    let make_setup = if prover::V33_WRAP22_BENCH {
        unified_reduced_machine_proth120_2_22::l1_wrap::l1_wrap_setup
    } else {
        unified_reduced_machine_proth120_2_21::l1_wrap::l1_wrap_setup
    };
    let setup = make_setup(binary, &image.padded_text_words(), &worker);
    let mut config = l1_wrap::packed_prover_config_in_mode(SoundnessMode::PessimisticConjecture);
    config.same_size_sumcheck_schedule = naive_same_size_schedule();
    let params = FormatParams {
        setup_frontier_level: 9,
    };
    let twiddles = Twiddles::new(1 << config.whir_message_size_log2(), &worker);
    let rows: Vec<_> = setup
        .setup
        .hypercube_evals
        .iter()
        .map(|col| &col[..])
        .collect();
    let (oracle, frontier) =
        CosetByCosetBaseCommitment::<Proth120, Keccak256MerkleTreeWithCap>::commit_packed_with_level_nodes(
            &rows, &twiddles, config.lde_factor(), config.base_round().fold_log2,
            config.cap_size, config.trace_len_log2, config.pack_log2(),
            params.setup_frontier_level, &worker,
        );
    let contracts = verifier_evm::generate_wrap_verifier(
        &setup.circuit,
        &config,
        &params,
        &[0, 1],
        &oracle.get_cap().cap,
        &frontier,
    );
    fs::write(output.join("GkrWhirVerifier.sol"), contracts.verifier_sol).unwrap();
    let setup_contract = contracts.setup_contract;
    let columns = pow_bits::committed_base_oracle_columns(&setup.circuit, config.pack_log2(), true);
    let batching_pow = config.base_round().batching_pow_bits::<Proth120, Proth120>(
        config.security_level.security_bits(),
        config.whir_message_size_log2(),
        columns,
    );
    let lookup_pow = config
        .lookup_challenges_pow_bits::<_, _, prover::transcript::Keccak256Transcript>(
            &setup.circuit,
        );
    let manifest = serde_json::json!({
        "inner_blake2s_rounds": INNER_BLAKE2S_ROUNDS,
        "trace_len_log2": config.trace_len_log2,
        "pack_log2": config.pack_log2(),
        "batching_pow_bits": batching_pow,
        "external_pow_bits": lookup_pow.max(l1_wrap::external_challenges_pow_bits(&config)),
        "outer_openings": config.whir_schedule.queries_per_round().iter().sum::<usize>(),
        "merkle_digest_bytes": KECCAK256_MERKLE_DIGEST_BYTES,
        "final_pc": final_pc,
        "setup": {
            "initcode": format!("0x{}", hex::encode(&setup_contract.initcode)),
            "runtime_hash": format!("0x{}", hex::encode(setup_contract.runtime_hash))
        }
    });
    fs::write(
        output.join("setup.json"),
        serde_json::to_vec(&manifest).unwrap(),
    )
    .unwrap();
}
