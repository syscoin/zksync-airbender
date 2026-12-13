#[cfg(feature = "sha256-group4")]
fn sha256_group4_schedule() {
    use cs::gkr_compiler::GKRCircuitArtifact;
    use field::baby_bear::base::BabyBearField;
    use gpu_gkr_compiler::{search_forward, ForwardSearchRequest, SearchConfig};
    use std::path::PathBuf;

    // Build a deterministic lab schedule from the exact synthesized layout.
    // No search runs in the prover or in ordinary builds.
    let layout =
        PathBuf::from(std::env::var_os("DEP_SHA256_GROUP4_ARTIFACTS").unwrap()).join("layout.json");
    println!("cargo:rerun-if-changed={}", layout.display());
    println!("cargo:rustc-env=SHA256_GROUP4_LAYOUT={}", layout.display());
    let circuit: GKRCircuitArtifact<BabyBearField> =
        serde_json::from_slice(&std::fs::read(layout).unwrap()).unwrap();
    let dag = gkr_eval_ir::lower_dag(&circuit).unwrap();
    let schedule = search_forward(ForwardSearchRequest {
        circuit: "sha256_group4",
        dag: &dag,
        cache_buckets: 4,
        config: SearchConfig {
            population: 3,
            evaluations: 3,
            ..SearchConfig::production()
        },
        seed: 5757,
        incumbent: None,
    })
    .unwrap();
    let out = PathBuf::from(std::env::var_os("OUT_DIR").unwrap());
    std::fs::write(
        out.join("sha256_group4.json"),
        serde_json::to_vec(&schedule).unwrap(),
    )
    .unwrap();
}

fn main() {
    #[cfg(feature = "sha256-group4")]
    sha256_group4_schedule();
    // export_include(true): whir's kernels (now in gpu_whir) include
    // this crate's `gkr/support/{eq_inline,kernel_helpers}.cuh` (which pull in
    // shared `descriptors.cuh`) via DEP_GPU_GKR_NATIVE_INCLUDE. The gkr archive itself
    // owns all 10 `__constant__` symbols; nothing device-side crosses the archive
    // boundary (whir reads only the pointer-based inline helpers + compile-time
    // constants, never a `__constant__` symbol).
    let archive =
        gpu_native_build::CudaArchive::new("gpu_gkr_native", "GPU_GKR").export_include(true);
    #[cfg(feature = "sha256-group4")]
    let archive = archive.define("AB_SHA256_GROUP4", "ON");
    archive.build();
}
