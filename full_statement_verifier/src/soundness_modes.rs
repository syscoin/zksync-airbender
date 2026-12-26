//! Dedicated native experiment statements, using the Ethproofs base packing and delegation caps.
use crate::statement_common::read_setup_cap;
use crate::verifier_imports::*;
use verifier_common::prover::definitions::DEFAULT_CAP_SIZE;

macro_rules! soundness_mode_statements {
    ($mode:ident) => {
        #[cfg(feature = "verifiers")]
        pub fn verify_unrolled_base_layer<
            I: NonDeterminismSource<BabyBearField>,
            E: ErrorCreator,
            const REDUCED_ROUNDS: bool,
        >(
            nd_source: &mut I,
        ) -> Result<([u32; 16], [u32; RECURSION_CHAIN_REGISTER_WORDS]), E::Error> {
            use crate::unrolled_circuit_params::NUM_BASE_LAYER_CIRCUITS;
            unsafe {
                let circuits_setups: [MerkleTreeCap<DEFAULT_CAP_SIZE>; NUM_BASE_LAYER_CIRCUITS] =
                    core::array::from_fn(|_| read_setup_cap::<I, DEFAULT_CAP_SIZE>(nd_source));
                let circuits_setups_refs = circuits_setups.each_ref();
                crate::unrolled_proof_statement::verify_full_statement_for_unrolled_circuits::<
                    I,
                    E,
                    true,
                    REDUCED_ROUNDS,
                    _,
                >(
                    &circuits_setups_refs,
                    &crate::unrolled_circuit_params::$mode::unrolled_circuit_verifiers_for_base_layer::<I, E>(),
                    crate::unrolled_circuit_params::$mode::inits_and_teardowns_verifier::<I, E>(),
                    &crate::delegation_circuits_setups::$mode::BASE_DELEGATION_CIRCUITS_SETUP_PARAMS,
                    &crate::delegation_params::$mode::base_delegation_circuit_verifiers::<I, E>(),
                    nd_source,
                )
            }
        }

        #[cfg(feature = "verifiers")]
        pub fn verify_unrolled_recursion_layer<
            I: NonDeterminismSource<BabyBearField>,
            E: ErrorCreator,
            const REDUCED_ROUNDS: bool,
        >(
            nd_source: &mut I,
        ) -> Result<([u32; 16], [u32; RECURSION_CHAIN_REGISTER_WORDS]), E::Error> {
            use crate::unrolled_circuit_params::NUM_RECURSION_LAYER_CIRCUITS;
            unsafe {
                let circuits_setups: [MerkleTreeCap<DEFAULT_CAP_SIZE>; NUM_RECURSION_LAYER_CIRCUITS] =
                    core::array::from_fn(|_| read_setup_cap::<I, DEFAULT_CAP_SIZE>(nd_source));
                let circuits_setups_refs = circuits_setups.each_ref();
                crate::unrolled_proof_statement::verify_full_statement_for_unrolled_circuits::<
                    I,
                    E,
                    false,
                    REDUCED_ROUNDS,
                    _,
                >(
                    &circuits_setups_refs,
                    &crate::unrolled_circuit_params::$mode::unrolled_circuit_verifiers_for_recursion_layer::<I, E>(),
                    crate::unrolled_circuit_params::$mode::inits_and_teardowns_verifier::<I, E>(),
                    &crate::delegation_circuits_setups::$mode::DELEGATION_CIRCUITS_SETUP_PARAMS,
                    &crate::delegation_params::$mode::reduced_machine_delegation_circuit_verifiers::<I, E>(),
                    nd_source,
                )
            }
        }

        #[cfg(feature = "verifiers")]
        pub fn verify_base_or_recursion_unrolled_circuits<
            I: NonDeterminismSource<BabyBearField>,
            E: ErrorCreator,
            const REDUCED_ROUNDS: bool,
        >(
            nd_source: &mut I,
        ) -> Result<([u32; 16], [u32; RECURSION_CHAIN_REGISTER_WORDS]), E::Error> {
            use crate::definitions::*;
            // we just branch
            let op_type = nd_source.read_word();
            match op_type {
                OP_VERIFY_BASE_LAYER_IN_UNROLLED_CIRCUITS => {
                    verify_unrolled_base_layer::<I, E, REDUCED_ROUNDS>(nd_source)
                }
                OP_VERIFY_RECURSIVE_LAYER_IN_UNROLLED_CIRCUITS => {
                    verify_unrolled_recursion_layer::<I, E, REDUCED_ROUNDS>(nd_source)
                }
                _ => {
                    panic!("Unknown op");
                }
            }
        }

        pub fn verify_unified_circuit_base_layer<
            I: NonDeterminismSource<BabyBearField>,
            E: ErrorCreator,
            const REDUCED_ROUNDS: bool,
        >(
            nd_source: &mut I,
        ) -> Result<([u32; 16], [u32; RECURSION_CHAIN_REGISTER_WORDS]), E::Error> {
            unsafe {
                let unified_setup = read_setup_cap::<I, DEFAULT_CAP_SIZE>(nd_source);
                crate::unified_circuit_statement::verify_full_statement_for_unified_circuit::<
                    I,
                    E,
                    true,
                    REDUCED_ROUNDS,
                    _,
                    _,
                >(
                    &unified_setup,
                    crate::imports::$mode::unified_reduced_machine::verify::<I, E>,
                    &crate::delegation_circuits_setups::$mode::DELEGATION_CIRCUITS_SETUP_PARAMS,
                    &crate::delegation_params::$mode::all_delegation_circuit_verifiers::<I, E>(),
                    nd_source,
                )
            }
        }

        pub fn verify_unified_circuit_recursion_layer<
            I: NonDeterminismSource<BabyBearField>,
            E: ErrorCreator,
            const REDUCED_ROUNDS: bool,
        >(
            nd_source: &mut I,
        ) -> Result<([u32; 16], [u32; RECURSION_CHAIN_REGISTER_WORDS]), E::Error> {
            unsafe {
                let unified_setup = read_setup_cap::<I, DEFAULT_CAP_SIZE>(nd_source);
                crate::unified_circuit_statement::verify_full_statement_for_unified_circuit::<
                    I,
                    E,
                    false,
                    REDUCED_ROUNDS,
                    _,
                    _,
                >(
                    &unified_setup,
                    crate::imports::$mode::unified_reduced_machine::verify::<I, E>,
                    &crate::delegation_circuits_setups::$mode::DELEGATION_CIRCUITS_SETUP_PARAMS,
                    &crate::delegation_params::$mode::reduced_machine_delegation_circuit_verifiers::<I, E>(),
                    nd_source,
                )
            }
        }

        pub fn verify_unrolled_or_unified_circuit_recursion_layer<
            I: NonDeterminismSource<BabyBearField>,
            E: ErrorCreator,
            const REDUCED_ROUNDS: bool,
        >(
            nd_source: &mut I,
        ) -> Result<([u32; 16], [u32; RECURSION_CHAIN_REGISTER_WORDS]), E::Error> {
            use crate::definitions::*;
            // we just branch
            let op_type = nd_source.read_word();
            match op_type {
                OP_VERIFY_UNROLLED_RECURSION_LAYER_IN_UNIFIED_CIRCUIT => {
                    #[cfg(feature = "verifiers")]
                    {
                        verify_unrolled_recursion_layer::<I, E, REDUCED_ROUNDS>(nd_source)
                    }
                    #[cfg(not(feature = "verifiers"))]
                    {
                        let _ = nd_source;
                        panic!("Unrolled recursion layer verification is not available. Enable `verifiers` feature.");
                    }
                }
                OP_VERIFY_UNIFIED_RECURSION_LAYER_IN_UNIFIED_CIRCUIT => {
                    verify_unified_circuit_recursion_layer::<I, E, REDUCED_ROUNDS>(nd_source)
                }
                _ => {
                    panic!("Unknown op");
                }
            }
        }
    };
}

pub mod native140 {
    use super::*;
    soundness_mode_statements!(ethproofs_soundcalc);
}
