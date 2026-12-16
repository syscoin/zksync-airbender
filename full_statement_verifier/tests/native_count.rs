use full_statement_verifier::{
    native_count::{Count, MAX_COMPONENTS, MAX_PROGRAMS},
    recursion_chain::{RecursionChain, VerifiedProof},
};

fn trace(name: &str, shape: &[[u32; 3]]) -> (u32, u32) {
    let mut chain = RecursionChain::<false>::begin(&[1; 8]);
    let mut encoded = [0; 4];
    let mut total = 0;
    let mut result = (0, 0);
    for (i, &[machine, standalone_it, delegations]) in shape.iter().enumerate() {
        let mut count = Count::default();
        count.add(machine);
        count.add(standalone_it);
        count.add(delegations);
        if i != 0 {
            assert_eq!(count.inherit(encoded), chain.record().1);
            // After the bridge the same verifier repeats with the same end parameters.
            let end = if i == 1 { [2; 8] } else { [3; 8] };
            chain.advance(VerifiedProof::UnifiedWithDelegation, &end);
        }
        let (digest, state) = chain.record();
        encoded = count.finish(state);
        let (decoded, components) = Count::decode(encoded);
        assert_eq!(decoded, state);
        assert_eq!(digest, chain.record().0);
        total += machine + standalone_it + delegations;
        result = (components, Count::programs(decoded));
        assert_eq!(result, (total, i as u32 + 1));
        println!(
            "{name},{},{machine},{standalone_it},{delegations},{components},{:#010x},{:?}",
            i + 1,
            encoded[3],
            decoded
        );
    }
    result
}

#[test]
fn measured_shape_includes_the_two_top_level_components() {
    let observed = [[12, 1, 8], [10, 0, 5], [3, 0, 3], [2, 0, 2], [1, 0, 1]];
    assert_eq!(trace("UFP", &observed), (48, 5));
}

#[test]
fn illustrative_shape_reaches_both_inclusive_limits() {
    let mut loads = [[6, 0, 4]; MAX_PROGRAMS as usize];
    loads[0] = [4000, 1, 12];
    loads[1] = [5, 1, 4];
    loads[9] = [1, 0, 1];
    assert_eq!(trace("example", &loads), (MAX_COMPONENTS, MAX_PROGRAMS));
}

#[test]
fn maximum_native_exit_fits_nc1() {
    let state = [0, 7, 0, 3];
    let mut count = Count::default();
    count.add(MAX_COMPONENTS);
    let encoded = count.finish(state);
    assert_eq!(encoded[3], 0xe601_fff3);
    assert_eq!(Count::decode(encoded), (state, MAX_COMPONENTS));
    assert_eq!(Count::programs(state), MAX_PROGRAMS);
}

#[test]
fn counted_erc20_batch() {
    let observed = [
        [351, 1, 11],
        [119, 0, 90],
        [38, 0, 37],
        [14, 0, 14],
        [6, 0, 5],
        [2, 0, 2],
        [1, 0, 1],
    ];
    assert_eq!(trace("Fold16", &observed), (692, 7));
}

#[test]
#[should_panic(expected = "n <= MAX_COMPONENTS - self.0")]
fn final_pair_exceeds_component_limit() {
    trace(
        "over-count",
        &[[MAX_COMPONENTS - 3, 0, 0], [1, 0, 1], [1, 0, 1]],
    );
}

#[test]
#[should_panic(expected = "repeat <= MAX_PROGRAMS - n")]
fn one_extra_program_exceeds_limit() {
    trace("over-depth", &[[1, 0, 1]; MAX_PROGRAMS as usize + 1]);
}
