use cs::gkr_circuits::delegation::sha256_group4::{add_sha256_group4_tables, define_sha256_group4};
use cs::gkr_compiler::{compile_delegation_circuit_into_gkr, dump_ssa_witness_eval_form};
use field::baby_bear::base::BabyBearField;
use std::path::PathBuf;

fn main() {
    let circuit = compile_delegation_circuit_into_gkr::<BabyBearField>(
        &add_sha256_group4_tables,
        &define_sha256_group4,
        20,
    );
    let graph = dump_ssa_witness_eval_form::<BabyBearField>(
        &add_sha256_group4_tables,
        &define_sha256_group4,
    );
    let tokens = witness_eval_generator::derive_from_ssa::derive_from_gkr_ssa(
        &graph,
        &circuit,
        false,
        "BabyBearField",
    );
    let out = PathBuf::from(std::env::var_os("OUT_DIR").unwrap());
    std::fs::write(out.join("witness.rs"), tokens.to_string()).unwrap();
    let cuda = gpu_witness_eval_generator::Generator::generate(&graph, &circuit, false);
    std::fs::write(out.join("witness_generation_fn.cuh"), cuda).unwrap();
    serde_json::to_writer(
        std::fs::File::create(out.join("layout.json")).unwrap(),
        &circuit,
    )
    .unwrap();
    #[cfg(feature = "component-proof-test")]
    emit_verifier(&circuit, &out);
    println!("cargo:artifacts={}", out.display());
}

// Follow verifier_generator/tests/generate_verifiers.rs for this unregistered circuit.
// Emit just its three per-circuit modules. All native140 verifiers share common.
#[cfg(feature = "component-proof-test")]
fn emit_verifier(
    circuit: &cs::gkr_compiler::GKRCircuitArtifact<BabyBearField>,
    out: &std::path::Path,
) {
    use field::baby_bear::ext6::BabyBearExt6;
    use field::FieldExtension;
    use prover::gkr::prover_config::{native140, BasePacking};
    use verifier_generator::{gkr, whir, DefaultBabyBearField};

    type Gen = DefaultBabyBearField<BabyBearExt6, false>;
    let config = native140::config_for(circuit, BasePacking::NONE, false);
    let files = gkr::generate_gkr_inlined::<Gen>(circuit, &config);
    let whir = &config.whir_schedule;
    let log = files.whir_message_size_log2;
    let folds = whir.fold_steps();
    assert!(folds.iter().all(|&x| x <= 6), "common_native140 fold limit");
    let hash_words = files
        .oracles
        .values()
        .map(|o| o.num_columns * whir.base_values_per_leaf())
        .chain(
            folds[1..]
                .iter()
                .map(|&f| <BabyBearExt6 as FieldExtension<BabyBearField>>::DEGREE << f),
        )
        .max()
        .unwrap()
        .next_multiple_of(16);
    let rounds = [
        whir::generate_whir_initial_round::<Gen>(whir, &files.oracles, log),
        whir::generate_whir_internal_rounds::<Gen>(whir, log),
        whir::generate_whir_final_round::<Gen>(whir, log),
        whir::generate_whir_verify::<Gen>(hash_words),
    ]
    .into_iter()
    .collect::<_>();
    for (name, tokens) in [
        ("constants", files.constants),
        ("gkr", files.gkr),
        ("whir", rounds),
    ] {
        std::fs::write(out.join(format!("{name}.rs")), tokens.to_string()).unwrap();
    }
}
