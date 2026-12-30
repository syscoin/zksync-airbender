//! Compare the native verifier's two WHIR optimizations with the scalar recurrence.
//! The same entries persist across rounds. A final-value comparison alone would
//! miss an incorrect point update when a prefactor is zero.

use verifier_common::field::baby_bear::{base::BabyBearField as F, ext6::BabyBearExt6 as E};
use verifier_common::field::{Field, FieldExtension};
use verifier_common::whir::{fold_base_openings, QueryPowers, WhirBasePowEntry};

type Entry = WhirBasePowEntry<F, E>;

#[test]
fn all_generator_rows_and_high_digits() {
    for generator in F::TWO_ADICITY_GENERATORS
        .iter()
        .chain(F::TWO_ADICITY_GENERATORS_INVERSED.iter())
        .chain([F::ZERO, F::ONE].iter())
    {
        let table = QueryPowers::new(*generator);
        for row in 0..8 {
            for digit in 0..16 {
                let index = digit << (4 * row);
                assert_eq!(table.pow(index), generator.pow(index));
                let complement = !index;
                assert_eq!(table.pow(complement), generator.pow(complement));
            }
        }
        for index in [0x7654_3210, 0xfedc_ba98, 0xaaaa_aaaa, 0x5555_5555, u32::MAX] {
            assert_eq!(table.pow(index), generator.pow(index));
        }
    }
}

fn step(entries: &mut [Entry], alpha: E) {
    let mut constant = E::ONE;
    constant.sub_assign(&alpha);
    let mut slope = alpha;
    slope.double().sub_assign(&E::ONE);
    for entry in entries {
        let mut eq = constant;
        eq.add_assign_product_with_base(&slope, &entry.current_scalar);
        entry.prefactor.mul_assign(&eq);
        entry.current_scalar.square();
    }
}

fn element(n: u32) -> E {
    E::from_array_of_base(core::array::from_fn(|i| {
        F::from_nonreduced_u32((n + i as u32).wrapping_mul(0x9e37_79b9))
    }))
}

#[test]
fn paired_horner_matches_each_scalar_prefix() {
    let mut challenges = vec![E::ZERO, E::ONE, E::ONE, E::ZERO];
    challenges.extend((1..=17).map(element));
    for n in [0u32, 1, 2, 3, 17, 97] {
        let entries: Vec<_> = (0..n)
            .map(|i| Entry {
                current_scalar: match i {
                    0 => F::ZERO,
                    1 => F::ONE,
                    _ => F::from_nonreduced_u32(i.wrapping_mul(0x1020_3041)),
                },
                prefactor: if i == 2 { E::ZERO } else { element(i + 7) },
                coefficient: element(i + 91),
            })
            .collect();
        for start in [0, 1, 4] {
            let mut scalar = entries.clone();
            for end in start..=challenges.len() {
                if end != start {
                    step(&mut scalar, challenges[end - 1]);
                }
                let mut table = entries.clone();
                fold_base_openings(&mut table, &challenges[start..end]);
                for (expected, actual) in scalar.iter().zip(&table) {
                    assert_eq!(actual.current_scalar, expected.current_scalar);
                    assert_eq!(actual.prefactor, expected.prefactor);
                    assert_eq!(actual.coefficient, expected.coefficient);
                }
            }
        }
    }
}
