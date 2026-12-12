use full_statement_verifier::{
    native_count::Count,
    program_proof::ProgramProof,
    recursion_chain::{RecursionChain, VerifiedProof},
    verifier_common::prover::definitions::FinalRegisterValue,
};

// Only the final register slice and chain splice are under test. Counts come from the two measured ERC-20 batches.
#[test]
fn observed_counted_prefix_shapes() {
    check(&[40, 27, 13, 6, 4, 2], 92);
    check(&[363, 211, 99, 36, 14, 6, 4, 2], 735);
}
fn check(shape: &[u32], total: u32) {
    let mut proof = ProgramProof {
        riscv_proofs: Default::default(),
        compiled_riscv_circuits: Default::default(),
        inits_and_teardown_proofs: vec![],
        inits_and_teardowns_circuit: None,
        delegation_proofs: Default::default(),
        compiled_delegation_circuits: Default::default(),
        register_final_values: vec![
            FinalRegisterValue {
                value: 0,
                last_access_timestamp: 0
            };
            32
        ],
        final_pc: 0,
        final_timestamp: 0,
        end_params: [0; 8],
        recursion_chain_preimage: None,
        pow_challenge: 0,
        num_it_circuits: None,
    };
    let mut chain = RecursionChain::<false>::begin(&BASE);
    let mut meter = Count::default();
    meter.add(shape[0]);
    for (i, &n) in shape[1..].iter().enumerate() {
        let (digest, state) = chain.record();
        let raw = meter.finish(state);
        for (idx, word) in digest.into_iter().chain(raw).enumerate() {
            proof.register_final_values[18 + idx].value = word;
        }
        proof.set_recursion_chain(&chain);
        assert_eq!(proof.recursion_chain_preimage, Some(*chain.end_params()));
        assert_eq!(proof.recursion_chain_state(), raw);
        meter = Count::default();
        meter.add(n);
        assert_eq!(meter.inherit(proof.recursion_chain_state()), state);
        match i {
            0 => chain.advance(VerifiedProof::Unrolled, &UNROLLED),
            1 => chain.advance(VerifiedProof::UnifiedWithDelegation, &BRIDGE),
            _ => chain.advance(VerifiedProof::UnifiedWithDelegation, &FINAL),
        }
    }
    let (digest, state) = chain.record();
    let raw = meter.finish(state);
    assert_eq!(digest, ID);
    let programs = shape.len() as u32;
    assert_eq!(Count::decode(raw), ([0, programs - 3, 0, 3], total));
    assert_eq!(Count::programs(state), programs);
    println!("actual end params, simulated control handoffs, components={total} programs={programs}, x29={:#010x}",raw[3]);
}
const BASE: [u32; 8] = [
    1173684923, 4032891594, 1293743493, 2575102490, 3268766324, 245117370, 2494904625, 3570470684,
];
const UNROLLED: [u32; 8] = [
    2676392368, 3879440300, 3659469190, 1429680507, 3302765193, 4008913941, 2852046633, 1523078699,
];
const BRIDGE: [u32; 8] = [
    1163845294, 4187093062, 743623764, 2970014585, 20812498, 756950893, 421117785, 2224981934,
];
const FINAL: [u32; 8] = [
    2515514002, 871323635, 171338928, 3629228585, 1166416479, 1946219464, 2446989704, 3753288393,
];
const ID: [u32; 8] = [
    3886192289, 266163962, 4287547793, 989073610, 216254472, 703603512, 1161000579, 3443420274,
];
