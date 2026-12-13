#![feature(allocator_api)]
#![cfg(feature = "host_utils")]

use full_statement_verifier::delegation_circuits_setups::ethproofs_soundcalc::BASE_DELEGATION_CIRCUITS_SETUP_PARAMS;
use prover::fft::Twiddles;
use prover::gkr::prover_config::native140;
use prover::merkle_trees::DefaultTreeConstructor;
use prover::worker::Worker;
use setups::*;
use std::alloc::Global;

#[test]
fn native_delegation_caps() {
    const { assert!(!verifier_common::USE_REDUCED_BLAKE2_ROUNDS) };
    assert_eq!(verifier_common::MEMORY_DELEGATION_POW_BITS, 19);
    let worker = Worker::new_with_num_threads(4);
    assert_eq!(
        BASE_DELEGATION_CIRCUITS_SETUP_PARAMS
            .each_ref()
            .map(|cap| cap.delegation_type),
        *full_statement_verifier::definitions::BASE_DELEGATION_TYPES,
    );
    let mut caps = BASE_DELEGATION_CIRCUITS_SETUP_PARAMS.iter();
    macro_rules! check {
        ($c:ty) => {{
            let expected = caps.next().unwrap();
            let c = make_setup_for_delegation_circuit::<$c>(true, &worker);
            let cfg = native140::config_for(&c.compiled_circuit, c.geometry.base_packing, false);
            let twiddles = Twiddles::<_, Global>::new(1 << cfg.whir_message_size_log2(), &worker);
            let commitment = c
                .setup
                .commit_for_config::<DefaultTreeConstructor>(&twiddles, &cfg, &worker);
            assert_eq!(expected.delegation_type, u32::from(c.delegation_type));
            assert_eq!(
                expected.setup_cap.cap.as_slice(),
                commitment.get_cap().cap.as_slice()
            );
            let terms = (1 + c.compiled_circuit.memory_layout.ram_access_sets.len()) * c.trace_len;
            assert_eq!(expected.num_permutation_terms_per_circuit as usize, terms);
            eprintln!(
                "verified {} cap and {} permutation terms",
                c.delegation_type, terms
            );
        }};
    }
    check!(Blake2sWithCompressionDelegationCircuit);
    check!(BigIntDelegationCircuit);
    check!(KeccakSpecial5DelegationCircuit);
    check!(KeccakThetaRhoDelegationCircuit);
    check!(KeccakColumnParityDelegationCircuit);
    check!(KeccakChi5DelegationCircuit);
    check!(Sha256Group4DelegationCircuit);
    assert!(caps.next().is_none());
}
