#![cfg(all(feature = "host_utils", feature = "verifiers"))]

//! Census emission and acceptance gates on committed CPU fixtures.
//!
//! Archived Sec100 inputs cannot calibrate the current guest. Exercise the Ext6
//! unified stream directly and require rejection of unmatched unrolled estimates.
//! For compatible unrolled fixtures, `emit_census_tables` traces registered guests.
//! Per-proof prices come only from transient streams of canonical circuit proofs,
//! stopped at the first PoW read. The two interior spans of each three-copy region
//! must be equal; i&t uses its single proof's region-end span. These streams are
//! never valid whole-program proofs and are never persisted.
//!
//! Full runs of `base` and `unrolled` supply each guest's tail, chain spread and
//! an intercept row. Prefix rows add that guest's complete tail census. The
//! interval solver fits c0 with prices frozen. Chain totals participate in the
//! intercept fit, so these are not fully held-out accuracy measurements.
//! Singleton chain spans end at their region end, excluding a singleton only
//! when its region ends at PoW (`closes_at_epilogue`). Regions with multiple
//! proofs contribute interior first-word-to-first-word spans only.
//!
//! The original 0.1% family / 0.05% delegation and total budgets stay unchanged.
//! One-copy, RISC-V-only and delegation-only prefix streams exercise header and
//! empty-region accounting, retaining exactly one i&t proof in each stream.
//! This does not reproduce the retained held-out workloads, which include up to
//! 15 proofs per family and several i&t proofs. Optional acceptance fixtures in
//! `$COST_MODEL_FIXTURE_DIR` use `<name>_proof.bin` / `<name>_setups.bin` and a
//! `soundness_mode` file; they are never used for fitting. Names containing
//! `recursion` select the recursion guest. The recursion fixed-point and per-proof
//! span agreement tests still require that corpus and stay ignored. The empirical
//! envelope does not guarantee accuracy on unseen proofs.

mod trace;

use full_statement_verifier::host_utils::cost_model::{
    census::{
        census_table, estimate_verifier_census_for, CensusTable, CENSUS_DIMS, NUM_CENSUS_DIMS,
        NUM_FAMILY_DIMS,
    },
    estimate_verifier_cycles_for, proof_counts, EstimateError,
};
use full_statement_verifier::host_utils::{
    fsv_stream, native_verify_unified_in_mode, native_verify_unrolled_in_mode,
    unified_switch_cycles,
};
use full_statement_verifier::program_proof::ProgramProof;
use trace::calibrate::{gate_budget, load_guest, TOTAL_ROW};
use trace::fixtures::{all_fixtures, Fixture};
use verifier_common::fsv_binaries::{BlakeMode, FsvDescriptor, FsvProgram, SoundnessMode};

fn checked_trace(descriptor: &FsvDescriptor, stream: Vec<u32>) -> trace::Trace {
    let (bin, text) = load_guest(descriptor);
    let expected_reads = stream.len();
    let plain = trace::measure_verifier_cycles(&bin, &text, stream.clone());
    let t = trace::trace_verifier(&bin, &text, stream);
    assert_eq!(
        t.total_cycles, plain,
        "instrumentation changed the cycle count"
    );
    assert_eq!(t.total_census[..NUM_FAMILY_DIMS].iter().sum::<u64>(), plain);
    assert_eq!(
        t.marks.len(),
        expected_reads,
        "one ND read per stream word: read index is the stream word index"
    );
    assert!(
        t.marks.windows(2).all(|w| w[0] <= w[1]),
        "marks must be non-decreasing"
    );
    assert!(t.marks.last().copied().unwrap_or(0) <= t.total_cycles);
    t
}

#[test]
fn census_family_cycles_sum_to_total() {
    let mode = SoundnessMode::EthproofsSoundnessCalc;
    let guest = FsvDescriptor::new(
        mode,
        FsvProgram::UnifiedRecursionLayer,
        BlakeMode::Compression,
    );
    let stream = proof_fixtures::native_erc20();
    native_verify_unified_in_mode(stream.clone(), false, mode).expect("native Ext6 fixture");
    checked_trace(&guest, stream);
}

fn assert_rejected(proof: &ProgramProof, descriptor: &FsvDescriptor, error: EstimateError) {
    assert_eq!(estimate_verifier_cycles_for(proof, descriptor), Err(error));
    assert_eq!(estimate_verifier_census_for(proof, descriptor), Err(error));
}

#[test]
fn unrolled_fixtures_require_matching_guest_and_census() {
    for f in &all_fixtures() {
        let Fixture {
            name: fixture,
            program,
            descriptor,
        } = f;
        if f.is_legacy_chain() {
            assert!(matches!(
                census_table(descriptor),
                Err(EstimateError::UncalibratedGuest)
            ));
            continue;
        }
        let (setups, proof) = trace::load_calibration_proof(fixture);
        let stream = fsv_stream(&setups, &proof, descriptor);
        let plan = trace::plan::plan_unrolled_stream(&setups, &proof, *program);
        assert_eq!(
            plan.total_words,
            stream.len(),
            "{fixture}: planned length must match the stream"
        );

        for region in &plan.regions {
            let n = region.proof_first_words.len() as u32;
            assert_eq!(
                stream[region.count_word], n,
                "{fixture}: planned count word for {:?} must hold its proof count",
                region.circuit
            );
        }
        assert_eq!(
            stream[plan.inits_count_word] as usize,
            proof.inits_and_teardown_proofs.len()
        );

        let riscv: Vec<_> = plan
            .regions
            .iter()
            .filter(|r| r.section == trace::plan::Section::Riscv)
            .collect();
        assert_eq!(
            riscv.len(),
            full_statement_verifier::host_utils::cost_model::riscv_order(*program).len(),
            "{fixture}: one region per compiled RISC-V family"
        );
        assert_eq!(
            riscv.last().unwrap().end_word,
            plan.inits_count_word,
            "{fixture}: the last RISC-V region must close at the inits/teardowns count word, \
             not at the first delegation region"
        );
        let deleg: Vec<_> = plan
            .regions
            .iter()
            .filter(|r| r.section == trace::plan::Section::Delegation)
            .collect();
        assert_eq!(deleg.last().unwrap().end_word, plan.pow_word);
        assert!(deleg.last().unwrap().closes_at_epilogue);
        assert!(riscv.iter().all(|r| !r.closes_at_epilogue));

        let expected_pow_low = proof.pow_challenge as u32;
        assert_eq!(
            stream[plan.pow_word], expected_pow_low,
            "{fixture}: final sentinel must land on the first PoW word"
        );
        let mut from_api: Vec<_> = proof_counts(&proof)
            .into_iter()
            .filter(|(_, n)| *n > 0)
            .collect();
        let mut from_plan: Vec<_> = plan
            .regions
            .iter()
            .map(|r| (r.circuit, r.proof_first_words.len()))
            .filter(|(_, n)| *n > 0)
            .collect();
        from_api.sort();
        from_plan.sort();
        assert_eq!(
            from_api, from_plan,
            "{fixture}: proof_counts disagrees with the stream plan"
        );
        native_verify_unrolled_in_mode(
            full_statement_verifier::host_utils::build_unrolled_stream(
                &setups,
                &proof,
                verifier_common::BLAKE_MODE,
            ),
            *program == FsvProgram::UnrolledBaseLayer,
            descriptor.soundness_mode,
        )
        .unwrap_or_else(|error| panic!("{fixture}: {error}"));
        let trace = checked_trace(descriptor, stream);
        match census_table(descriptor) {
            Ok(table) => check_estimates(f, &proof, &trace, table),
            Err(error @ EstimateError::UncalibratedGuest) => {
                assert_rejected(&proof, descriptor, error)
            }
            Err(error) => panic!("{fixture}: {error}"),
        }
    }
}

fn check_estimates(f: &Fixture, proof: &ProgramProof, t: &trace::Trace, table: &CensusTable) {
    let (name, descriptor) = (&f.name, &f.descriptor);
    let counts = proof_counts(proof);
    if let Some(&(circuit, _)) = counts
        .iter()
        .find(|(id, n)| *n != 0 && !table.v.iter().any(|(priced, _)| priced == id))
    {
        assert_rejected(
            proof,
            descriptor,
            EstimateError::UnpricedCircuit { circuit },
        );
        return;
    }
    let proofs = counts.iter().map(|(_, n)| *n as u64).sum();
    let allowed =
        |row: usize, measured| gate_budget(row, measured, proofs, table.per_proof_spread[row]);
    let threshold = unified_switch_cycles();
    let measured = t.total_cycles;
    let estimate = estimate_verifier_cycles_for(proof, descriptor).expect("calibrated cycles");
    let error = estimate.abs_diff(measured);
    let budget = allowed(TOTAL_ROW, measured);
    let unrolled = |cycles: u64| cycles >= threshold;
    println!(
        "{descriptor:?} {name}: measured {measured} estimate {estimate} error {error} \
             ({:.4}%) budget {budget}; unrolled at {threshold}: measured {} estimate {}",
        100.0 * error as f64 / measured as f64,
        unrolled(measured),
        unrolled(estimate),
    );
    assert!(
        error <= budget,
        "{name}: estimate {estimate} vs measured {measured}: {error} > {budget}"
    );
    assert!(
        unrolled(estimate) == unrolled(measured) || measured.abs_diff(threshold) <= budget,
        "{name}: the estimate decides the switch differently from the measurement"
    );
    let estimate = estimate_verifier_census_for(proof, descriptor).expect("calibrated census");
    assert_eq!(estimate.len(), NUM_CENSUS_DIMS);
    for (d, (dim, value)) in estimate.iter().enumerate() {
        assert_eq!(*dim, CENSUS_DIMS[d]);
        let measured = t.total_census[d];
        let error = value.abs_diff(measured);
        let budget = allowed(d, measured);
        assert!(
            error <= budget,
            "{name} dim {d} ({dim:?}): estimate {value} vs measured {measured}: \
                 {error} > {budget}"
        );
    }
}

#[test]
#[ignore = "writes the committed census tables from matching Ext6 fixtures"]
fn emit_census_tables() {
    for &mode in SoundnessMode::ALL {
        if !trace::fixtures::chain_fixture(mode, FsvProgram::UnrolledBaseLayer)
            .descriptor
            .is_built()
        {
            continue;
        }
        let mut rows = String::new();
        for program in [
            FsvProgram::UnrolledBaseLayer,
            FsvProgram::UnrolledRecursionLayer,
        ] {
            let fixture = trace::fixtures::chain_fixture(mode, program);
            assert!(
                !fixture.is_legacy_chain(),
                "regenerate Ext6 chain and circuit fixtures before fitting {}",
                fixture.name
            );
            let pooled = trace::canonical::fit(&fixture);
            rows.push_str(&trace::calibrate::render_census_tables(
                &fixture.descriptor,
                &pooled,
            ));
        }
        trace::calibrate::write_census_tables(mode, &rows);
    }
}

#[test]
fn canonical_prefix_counts_match_the_census() {
    use trace::canonical::Counts;
    for &mode in SoundnessMode::ALL {
        for program in [
            FsvProgram::UnrolledBaseLayer,
            FsvProgram::UnrolledRecursionLayer,
        ] {
            let fixture = trace::fixtures::chain_fixture(mode, program);
            let table = match census_table(&fixture.descriptor) {
                Ok(table) => table,
                Err(error @ EstimateError::UncalibratedGuest) => {
                    // Descriptors may outlive their guest. Even a proof with no SHA
                    // calls must be rejected before its circuit counts are priced.
                    assert_rejected(&trace::canonical::empty_proof(), &fixture.descriptor, error);
                    continue;
                }
                Err(error) => panic!("{}: {error}", fixture.name),
            };
            let (chain, plan) = trace::calibrate::trace_fixture(&fixture);
            let tail = core::array::from_fn(|d| {
                chain.total_census[d] - chain.census_marks[plan.pow_word][d]
            });
            for counts in [Counts::One, Counts::RiscvOnly, Counts::DelegationsOnly] {
                let mut cal = trace::canonical::calibration(&fixture.descriptor, counts);
                trace::canonical::add_tail(&mut cal, &tail);
                let mut estimate = [0u64; NUM_CENSUS_DIMS + 1];
                estimate[..NUM_CENSUS_DIMS].copy_from_slice(&table.c0);
                let proofs = cal.regions.iter().map(|region| region.count as u64).sum();
                for region in cal.regions.iter().filter(|region| region.count > 0) {
                    let price = &table
                        .v
                        .iter()
                        .find(|(id, _)| *id == region.circuit)
                        .expect("calibration must cover its own canonical circuit")
                        .1;
                    for d in 0..NUM_CENSUS_DIMS {
                        estimate[d] += region.count as u64 * price[d];
                    }
                }
                estimate[TOTAL_ROW] = estimate[..NUM_FAMILY_DIMS].iter().sum();
                let mut measured = [0; NUM_CENSUS_DIMS + 1];
                measured[..NUM_CENSUS_DIMS].copy_from_slice(&cal.total);
                measured[TOTAL_ROW] = cal.total[..NUM_FAMILY_DIMS].iter().sum();
                for d in 0..=NUM_CENSUS_DIMS {
                    let budget = gate_budget(d, measured[d], proofs, table.per_proof_spread[d]);
                    assert!(
                        estimate[d].abs_diff(measured[d]) <= budget,
                        "{:?} {counts:?} dim {d}: estimate {} measured {} budget {budget}",
                        fixture.descriptor,
                        estimate[d],
                        measured[d]
                    );
                }
            }
        }
    }
}

#[test]
#[ignore = "needs calibration fixtures in $COST_MODEL_FIXTURE_DIR; see this file's module docs"]
fn per_proof_census_spans_agree_within_a_circuit() {
    let mut checked = 0;
    for f in all_fixtures().iter().filter(|f| !f.is_legacy_chain()) {
        let fixture = &f.name;
        let c = trace::calibrate::calibrate_census_fixture(f);
        for trace::calibrate::RegionCensus { circuit, spans, .. } in &c.regions {
            if spans.len() < 2 {
                continue;
            }
            checked += 1;
            for d in 0..NUM_CENSUS_DIMS {
                let lo = spans.iter().map(|s| s[d]).min().unwrap();
                let hi = spans.iter().map(|s| s[d]).max().unwrap();
                // Coarse within-circuit consistency check; accuracy uses the measured spread.
                assert!(
                    hi - lo <= (hi / 64).max(2),
                    "{fixture}/{circuit:?} census dim {d}: per-proof spans vary beyond the \
                     bound (min {lo}, max {hi})"
                );
            }
        }
    }
    assert!(
        checked > 0,
        "no repeated circuit in the acceptance fixtures"
    );
}

/// The unrolled loop stops at any allowed threshold only if verifying a recursion proof
/// costs less than the floor: each `recursion1` fixture proves the recursion verifier, so
/// verifying it bounds the loop's fixed point from above.
#[test]
#[ignore = "needs calibration fixtures in $COST_MODEL_FIXTURE_DIR; see this file's module docs"]
fn recursion_fixed_point_is_below_the_switch_floor() {
    use full_statement_verifier::host_utils::MIN_UNIFIED_SWITCH_CYCLES;
    let mut checked = 0;
    for fixture in all_fixtures()
        .iter()
        .filter(|f| f.name.starts_with("recursion1"))
    {
        let proof = trace::load_calibration_proof(&fixture.name).1;
        let estimate = match estimate_verifier_cycles_for(&proof, &fixture.descriptor) {
            Ok(cycles) => cycles,
            Err(EstimateError::UncalibratedGuest | EstimateError::UnpricedCircuit { .. }) => {
                trace::calibrate::trace_fixture(fixture).0.total_cycles
            }
            Err(error) => panic!("{}: {error}", fixture.name),
        };
        println!(
            "{:?} {}: next layer {estimate}",
            fixture.descriptor, fixture.name
        );
        assert!(
            estimate < MIN_UNIFIED_SWITCH_CYCLES,
            "{}: {estimate}",
            fixture.name
        );
        checked += 1;
    }
    assert!(checked > 0, "no recursion1 fixture");
}

#[test]
fn calibration_fixture_encoding_round_trips_every_compiled_circuit() {
    use full_statement_verifier::host_utils::fixture_codec;
    use verifier_common::cs::gkr_compiler::GKRCircuitArtifact;
    use verifier_common::field::baby_bear::base::BabyBearField;
    use verifier_common::test_circuits::ALL_CIRCUITS;

    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut checked = 0;
    for circuit in ALL_CIRCUITS.iter() {
        let path = root
            .join(circuit.production_path)
            .join("generated/layout.json");
        let artifact: GKRCircuitArtifact<BabyBearField> =
            serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
        let decoded: GKRCircuitArtifact<BabyBearField> =
            fixture_codec::decode(&fixture_codec::encode(&artifact, Vec::new()));
        assert!(
            decoded == artifact,
            "{} changed in the fixture encoding",
            path.display()
        );
        checked += 1;
    }
    assert!(checked > 0);
    println!("Round-tripped {checked} BabyBear circuit layouts");
}
