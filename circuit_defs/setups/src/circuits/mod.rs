use super::*;

mod bigint_ops_with_control_circuit;
mod blake2_g_function_circuit;
mod blake2_with_compression_circuit;
mod keccak_chi5_circuit;
mod keccak_column_parity_circuit;
mod keccak_special5_circuit;
mod keccak_theta_rho_circuit;

pub use self::bigint_ops_with_control_circuit::get_bigint_with_control_circuit_setup;
pub use self::blake2_g_function_circuit::get_blake2_g_function_circuit_setup;
pub use self::blake2_with_compression_circuit::get_blake2_with_compression_circuit_setup;
pub use self::keccak_chi5_circuit::get_keccak_chi5_circuit_setup;
pub use self::keccak_column_parity_circuit::get_keccak_column_parity_circuit_setup;
pub use self::keccak_special5_circuit::get_keccak_special5_circuit_setup;
pub use self::keccak_theta_rho_circuit::get_keccak_theta_rho_circuit_setup;

#[cfg(feature = "witness_eval_fn")]
pub use ::bigint_with_control::witness_eval_fn as bigint_witness_eval_fn;
#[cfg(feature = "witness_eval_fn")]
pub use ::blake2_g_function::witness_eval_fn as blake2_g_function_witness_eval_fn;
#[cfg(feature = "witness_eval_fn")]
pub use ::blake2_with_compression::witness_eval_fn as blake2_with_compression_witness_eval_fn;
#[cfg(feature = "witness_eval_fn")]
pub use ::keccak_chi5::witness_eval_fn as keccak_chi5_witness_eval_fn;
#[cfg(feature = "witness_eval_fn")]
pub use ::keccak_column_parity::witness_eval_fn as keccak_column_parity_witness_eval_fn;
#[cfg(feature = "witness_eval_fn")]
pub use ::keccak_special5::witness_eval_fn as keccak_special5_witness_eval_fn;
#[cfg(feature = "witness_eval_fn")]
pub use ::keccak_theta_rho::witness_eval_fn as keccak_theta_rho_witness_eval_fn;
#[cfg(feature = "witness_eval_fn")]
pub use ::sha256_group4::witness_eval_fn as sha256_group4_witness_eval_fn;
use prover::definitions::SecurityLevel;

pub struct DelegationCircuitSetup {
    pub delegation_type: u16,
    pub trace_len: usize,
    /// The circuit definition's geometry (trace length, base packing): with
    /// [`Self::compiled_circuit`] it yields the config of any soundness mode
    /// ([`Self::prover_config_in_mode`]).
    pub geometry: circuit_common::CircuitGeometry,
    pub compiled_circuit: GKRCircuitArtifact<BabyBearField>,
    pub table_driver: TableDriver<BabyBearField>,
    pub setup: GKRSetup<BabyBearField>,
    // pub witness_eval_fn: Option<
    //     fn(&'_ mut ColumnMajorWitnessProxy<'_, M, BabyBearField>)
    // >,
}

impl DelegationCircuitSetup {
    /// The circuit's config under `mode` at `level`, from its geometry and
    /// compiled circuit.
    pub fn prover_config_in_mode(
        &self,
        level: SecurityLevel,
        mode: circuit_common::SoundnessMode,
    ) -> prover::gkr::prover_config::ProverConfig {
        self.geometry
            .prover_config(&self.compiled_circuit, level, mode)
    }
}

pub fn make_setup_for_delegation_circuit<C: circuit_common::DelegationCircuit<BabyBearField>>(
    use_caches: bool,
    worker: &Worker,
) -> DelegationCircuitSetup {
    let circuit = C::get_circuit(use_caches);
    let table_driver = C::get_table_driver();
    let setup = GKRSetup::construct(
        &table_driver,
        &[],
        1 << C::trace_len_log2(),
        &circuit,
        worker,
    );

    DelegationCircuitSetup {
        delegation_type: C::DELEGATION_TYPE_ID,
        trace_len: 1 << C::trace_len_log2(),
        geometry: C::geometry(),
        compiled_circuit: circuit,
        table_driver,
        setup,
    }
}

pub fn produce_verifier_setup_for_all_delegations(
    use_caches: bool,
    security_level: SecurityLevel,
    mode: circuit_common::SoundnessMode,
) -> Vec<verifier_common::DelegationCircuitSetupData<{ prover::definitions::DEFAULT_CAP_SIZE }>> {
    let worker = Worker::new();
    let mut result = vec![];
    {
        let setup = make_setup_for_delegation_circuit::<Blake2sWithCompressionDelegationCircuit>(
            use_caches, &worker,
        );
        let setup_data = produce_verifier_setup_for_circuit(&setup, security_level, mode, &worker);
        result.push(setup_data);
    }
    {
        let setup =
            make_setup_for_delegation_circuit::<BigIntDelegationCircuit>(use_caches, &worker);
        let setup_data = produce_verifier_setup_for_circuit(&setup, security_level, mode, &worker);
        result.push(setup_data);
    }
    {
        let setup = make_setup_for_delegation_circuit::<KeccakSpecial5DelegationCircuit>(
            use_caches, &worker,
        );
        let setup_data = produce_verifier_setup_for_circuit(&setup, security_level, mode, &worker);
        result.push(setup_data);
    }
    {
        let setup = make_setup_for_delegation_circuit::<
            ::keccak_theta_rho::KeccakThetaRhoDelegationCircuit,
        >(use_caches, &worker);
        let setup_data = produce_verifier_setup_for_circuit(&setup, security_level, mode, &worker);
        result.push(setup_data);
    }
    {
        let setup = make_setup_for_delegation_circuit::<
            ::keccak_column_parity::KeccakColumnParityDelegationCircuit,
        >(use_caches, &worker);
        let setup_data = produce_verifier_setup_for_circuit(&setup, security_level, mode, &worker);
        result.push(setup_data);
    }
    {
        let setup = make_setup_for_delegation_circuit::<::keccak_chi5::KeccakChi5DelegationCircuit>(
            use_caches, &worker,
        );
        let setup_data = produce_verifier_setup_for_circuit(&setup, security_level, mode, &worker);
        result.push(setup_data);
    }
    result
}

fn produce_verifier_setup_for_circuit(
    circuit: &DelegationCircuitSetup,
    security_level: SecurityLevel,
    mode: circuit_common::SoundnessMode,
    worker: &Worker,
) -> verifier_common::DelegationCircuitSetupData<{ prover::definitions::DEFAULT_CAP_SIZE }> {
    // SYSCOIN: Commit the setup with the same geometry as the native verifier.
    let cfg = match security_level {
        SecurityLevel::Sec100 => circuit.prover_config_in_mode(security_level, mode),
        SecurityLevel::Sec152 => {
            assert_eq!(mode, circuit_common::SoundnessMode::EthproofsSoundnessCalc);
            prover::gkr::prover_config::native140::config_for(
                &circuit.compiled_circuit,
                circuit.geometry.base_packing,
                false,
            )
        }
    };
    verifier_setup_with_config(circuit, &cfg, worker)
}

fn verifier_setup_with_config(
    circuit: &DelegationCircuitSetup,
    prover_config: &ProverConfig,
    worker: &Worker,
) -> verifier_common::DelegationCircuitSetupData<{ prover::definitions::DEFAULT_CAP_SIZE }> {
    let twiddles: Twiddles<BabyBearField, Global> =
        Twiddles::new(circuit.trace_len << prover_config.pack_log2(), worker);
    let setup_commitment =
        circuit
            .setup
            .commit_for_config::<DefaultTreeConstructor>(&twiddles, prover_config, worker);

    let cap = setup_commitment.get_cap();
    let mut num_permutation_terms_per_cycle = 1; // delegation itself
    num_permutation_terms_per_cycle += circuit.compiled_circuit.memory_layout.ram_access_sets.len();

    verifier_common::DelegationCircuitSetupData {
        delegation_type: circuit.delegation_type as u32,
        num_permutation_terms_per_circuit: (num_permutation_terms_per_cycle * circuit.trace_len)
            as u32,
        setup_cap: MerkleTreeCap {
            cap: cap.cap.try_into().unwrap(),
        },
    }
}

// SYSCOIN: Each mode has one output path. A Sec100 export to the native
// path replaces the recursive verifier's BLAKE commitment.
fn setup_level(mode: circuit_common::SoundnessMode) -> SecurityLevel {
    match mode {
        circuit_common::SoundnessMode::PessimisticConjecture => SecurityLevel::Sec100,
        circuit_common::SoundnessMode::EthproofsSoundnessCalc => SecurityLevel::Sec152,
    }
}

/// Serialize the delegation circuits' setup parameters (setup caps committed
/// with the config of `mode`) to `generated/delegation_parameters_<mode>.rs`,
/// included by `full_statement_verifier::delegation_circuits_setups::<mode>`.
pub fn dump_delegation_setups_for_verifier(
    use_caches: bool,
    security_level: SecurityLevel,
    mode: circuit_common::SoundnessMode,
) {
    use quote::quote;
    use quote::TokenStreamExt;

    assert_eq!(security_level, setup_level(mode));
    let all_params = produce_verifier_setup_for_all_delegations(use_caches, security_level, mode);
    let mut streams = Vec::with_capacity(all_params.len());
    let num_circuits = all_params.len();

    for el in all_params.into_iter() {
        let t = quote! {
            #el
        };
        streams.push(t);
    }

    let mut full_stream = proc_macro2::TokenStream::new();
    full_stream.append_separated(
        streams.into_iter().map(|el| {
            quote! { #el }
        }),
        quote! {,},
    );

    let cap_size = prover::definitions::DEFAULT_CAP_SIZE;
    let description = quote! {
        pub const DELEGATION_CIRCUITS_SETUP_PARAMS: [::verifier_common::DelegationCircuitSetupData<#cap_size>; #num_circuits] = [#full_stream];
    };

    write_and_fmt(
        &format!("generated/delegation_parameters_{}.rs", mode.file_suffix()),
        &description,
    );
}

fn write_and_fmt(path: &str, content: &proc_macro2::TokenStream) {
    use std::io::Write;
    let mut dst = std::fs::File::create(path).unwrap();
    dst.write_all(content.to_string().as_bytes()).unwrap();
    drop(dst);
    assert!(std::process::Command::new("rustfmt")
        .arg(path)
        .status()
        .expect("run rustfmt on delegation parameters")
        .success());
}

#[cfg(test)]
mod test {
    use super::*;

    #[test]
    #[ignore = "writes committed delegation parameters"]
    fn generate_delegation_circuits_artifacts_sha256_group4() {
        // The native base stream appends SHA without changing either six-slot table.
        let worker = Worker::new();
        let sha = make_setup_for_delegation_circuit::<Sha256Group4DelegationCircuit>(true, &worker);
        let cfg = prover::gkr::prover_config::native140::config_for(
            &sha.compiled_circuit,
            sha.geometry.base_packing,
            false,
        );
        let data = verifier_setup_with_config(&sha, &cfg, &worker);
        std::fs::write(
            "generated/sha256_group4_native140.rs",
            quote::quote!(#data).to_string(),
        )
        .unwrap();
    }

    #[test]
    #[ignore = "writes committed delegation parameters"]
    fn generate_delegation_circuits_artifacts() {
        for &mode in circuit_common::SoundnessMode::ALL {
            dump_delegation_setups_for_verifier(true, setup_level(mode), mode);
        }
    }
}
