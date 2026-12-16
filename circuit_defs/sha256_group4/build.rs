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
    println!("cargo:artifacts={}", out.display());
}
