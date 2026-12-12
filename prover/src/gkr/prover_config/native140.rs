//! Ext6 experiment only. The budget is per term, not a registered security level.
use super::*;
use cs::gkr_compiler::GKRCircuitArtifact;
use field::baby_bear::base::BabyBearField;

pub const STANDARD_CAP: usize = 16;

pub fn config_for(
    circuit: &GKRCircuitArtifact<BabyBearField>,
    packing: BasePacking,
    compression: bool,
) -> ProverConfig {
    assert!(circuit.trace_len.is_power_of_two());
    let log = circuit.trace_len.ilog2() as usize;
    let mode = if compression {
        assert_eq!(packing, BasePacking::NONE);
        CommitmentMode::MergedMemoryAndWitness
    } else {
        CommitmentMode::SeparateMemoryAndWitness
    };
    let input = WhirInput::new(log, packing, &BaseColumns::of(circuit), mode);
    let schedule = schedule(input, compression);
    let regime = if compression {
        ProximityRegime::JohnsonBound { m: 3 }
    } else {
        ProximityRegime::UniqueDecoding
    };
    let mut config = example_configs::standard_config(
        log,
        SecurityLevel::Sec152,
        BaseSoundness::Ethproofs(regime),
        schedule,
    );
    config.commitment_mode = mode;
    config.validate_for_whir_message_size(input.message_size_log2);
    pow_bits::native_ext6::lookup_pow_bits(&config, circuit);
    config
}

pub fn schedule(input: WhirInput, compression: bool) -> WhirSchedule {
    // Offline WHIR batch experiment. Never select parameters from a proof.
    let round = |lde_factor_log2,
                 folding_log2,
                 num_queries,
                 queries_pow_bits,
                 folding_pow_bits,
                 ood_pow_bits| WhirInternalRound {
        lde_factor_log2,
        folding_log2,
        num_queries,
        queries_pow_bits,
        folding_pow_bits,
        ood_pow_bits,
        num_ood_samples: 1,
    };
    let (ceiling, mut internal_rounds) =
        match (input.message_size_log2, input.virtual_packing, compression) {
            (20, false, false) => (
                1024,
                vec![
                    round(7, 5, 42, 15, 14, 0),
                    round(9, 5, 32, 16, 14, 0),
                    round(11, 4, 26, 15, 14, 0),
                    round(13, 4, 22, 14, 15, 0),
                ],
            ),
            (20, true, false) => (
                1024,
                vec![
                    round(7, 6, 42, 15, 15, 0),
                    round(9, 5, 32, 16, 14, 0),
                    round(11, 4, 26, 15, 14, 0),
                    round(13, 4, 22, 14, 15, 0),
                ],
            ),
            (22, true, false) => (
                512,
                vec![
                    round(3, 6, 100, 16, 15, 9),
                    round(8, 5, 38, 15, 15, 8),
                    round(10, 5, 30, 15, 15, 6),
                    round(12, 5, 25, 15, 15, 5),
                ],
            ),
            (23, false, false) => (
                128,
                vec![
                    round(3, 5, 100, 16, 15, 9),
                    round(8, 5, 38, 15, 16, 8),
                    round(10, 5, 30, 15, 16, 7),
                    round(12, 4, 25, 15, 16, 5),
                ],
            ),
            (24, false, false) => (
                128,
                vec![
                    round(2, 5, 150, 16, 17, 11),
                    round(8, 5, 38, 15, 17, 10),
                    round(10, 5, 30, 15, 17, 8),
                    round(12, 4, 25, 15, 17, 7),
                    round(13, 3, 23, 15, 17, 5),
                ],
            ),
            (23, false, true) => (
                128,
                vec![
                    round(5, 5, 58, 15, 15, 1),
                    round(8, 5, 37, 13, 14, 0),
                    round(10, 5, 29, 14, 14, 0),
                    round(12, 4, 24, 14, 14, 0),
                ],
            ),

            _ => panic!("unsupported Ext6 experiment layout"),
        };
    assert!((1..=ceiling).contains(&input.num_committed_polys.expect("compiled column count")));
    let (lde_factor_log2, num_queries, batching_work, folding_pow_bits, queries_pow_bits) = match (
        compression,
        input.message_size_log2,
        input.physical_packing_log2,
        input.num_committed_polys,
    ) {
        (true, ..) => (3, 107, 16, 8, 16),
        (false, 24, 0, Some(106)) => {
            internal_rounds = vec![
                round(3, 4, 99, 16, 16, 10),
                round(7, 4, 43, 15, 16, 9),
                round(8, 4, 38, 15, 15, 7),
                round(9, 4, 33, 16, 14, 6),
                round(10, 4, 30, 15, 13, 4),
            ];
            (2, 201, 10, 6, 17)
        }
        (false, 24, 0, _) => (1, 328, 11, 7, 19),
        (false, 23, 0, _) => (1, 328, 9, 5, 18),
        (false, 22, 2, _) => {
            internal_rounds = vec![
                round(4, 4, 74, 15, 15, 9),
                round(6, 4, 51, 16, 13, 7),
                round(7, 4, 43, 15, 13, 6),
                round(8, 4, 38, 15, 12, 4),
                round(9, 4, 33, 16, 11, 3),
            ];
            (3, 164, 10, 0, 17)
        }
        (false, 22, 0, _) => (1, 328, 10, 0, 18),
        (false, 20, 0, _) => (1, 328, 0, 0, 16),
        _ => panic!("unsupported Ext6 experiment packing"),
    };
    WhirSchedule {
        cap_size: if compression { 8 } else { STANDARD_CAP },
        base_round: WhirBaseRoundSchedule {
            physical_packing_log2: input.physical_packing_log2,
            fold_log2: input.fold_log2(),
            lde_factor_log2,
            batching_pow_bits: Some(batching_work),
            folding_pow_bits,
            num_queries,
            queries_pow_bits,
        },
        internal_rounds,
    }
}
