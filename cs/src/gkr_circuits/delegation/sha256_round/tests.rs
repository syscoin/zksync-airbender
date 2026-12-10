use super::*;
use crate::cs::circuit_impl::BasicAssembly;
use crate::gkr_circuits::ExecutorFamilyDecoderData;
use crate::gkr_compiler::{compile_delegation_circuit_into_gkr_without_caches, dump_wintess_graph};
use crate::oracle::Oracle;
use crate::tables::{IndexLookupFn, LookupWrapper};
use crate::witness_placer::cs_debug_evaluator::CSDebugWitnessEvaluator;
use common_constants::TimestampScalar;
use field::baby_bear::base::BabyBearField as F;

use common_constants::delegation_types::sha256_round::{transition, valid_addresses};
const RAM: u32 = RAM_START;

#[derive(Clone, Copy)]
struct Row {
    active: bool,
    state_ptr: u32,
    schedule_ptr: u32,
    state: [u32; 8],
    schedule: u32,
    constant: u32,
    output: [u32; 8],
}

impl Oracle<F> for Row {
    fn get_witness_from_placeholder(&self, p: Placeholder, _: usize, _: usize) -> F {
        panic!("unexpected field input {p:?}")
    }

    fn get_u32_witness_from_placeholder(&self, p: Placeholder, _: usize) -> u32 {
        match p {
            Placeholder::DelegationRegisterReadValue(10) => self.state_ptr,
            Placeholder::DelegationRegisterReadValue(11) => self.schedule_ptr,
            Placeholder::DelegationRegisterReadValue(12) => self.constant,
            Placeholder::DelegationIndirectReadValue {
                register_index: 10,
                word_index,
            } => self.state[word_index],
            Placeholder::DelegationIndirectReadValue {
                register_index: 11,
                word_index: 0,
            } => self.schedule,
            Placeholder::DelegationIndirectWriteValue {
                register_index: 10,
                word_index,
            } => self.output[word_index],
            _ => panic!("unexpected word {p:?}"),
        }
    }

    fn get_u16_witness_from_placeholder(&self, p: Placeholder, _: usize) -> u16 {
        match p {
            Placeholder::DelegationABIOffset => 0,
            Placeholder::DelegationType => CSR,
            _ => panic!("unexpected limb {p:?}"),
        }
    }

    fn get_boolean_witness_from_placeholder(&self, p: Placeholder, _: usize) -> bool {
        assert_eq!(p, Placeholder::ExecuteDelegation);
        self.active
    }

    fn get_timestamp_witness_from_placeholder(&self, p: Placeholder, _: usize) -> TimestampScalar {
        if !self.active {
            return 0;
        }
        match p {
            Placeholder::DelegationWriteTimestamp => 1 << 10,
            Placeholder::DelegationRegisterReadTimestamp(_) => 1 << 9,
            Placeholder::DelegationIndirectReadTimestamp { .. } => 1 << 8,
            _ => panic!("unexpected timestamp {p:?}"),
        }
    }

    fn get_executor_family_data(&self, _: usize) -> ExecutorFamilyDecoderData {
        unreachable!()
    }
}

#[test]
fn compiles_v33_gkr_and_resolves_its_witness_graph() {
    let compiled = compile_delegation_circuit_into_gkr_without_caches::<F>(
        &add_sha256_round_tables,
        &define_sha256_round,
        20,
    );
    assert_eq!(compiled.trace_len, 1 << 20);
    assert!(compiled.num_generic_lookups >= 28);
    assert!(!compiled.layers.is_empty());
    let _ = dump_wintess_graph::<F>(&add_sha256_round_tables, &define_sha256_round);
    assert_eq!(compiled.memory_layout.total_width, 67);
    assert_eq!(compiled.witness_layout.total_width, 308);
}

#[test]
fn checked_outputs_edges_and_padding() {
    let tables: Vec<_> = [TableType::Xor, TableType::And]
        .into_iter()
        .map(|kind| {
            let mut table = kind.generate_table::<F, 3>();
            if let LookupWrapper::Initialized(inner) = &mut table {
                inner.quick_index_lookup_fn = IndexLookupFn::None;
            }
            (kind, table)
        })
        .collect();
    let check = |row: Row| {
        let mut cs = BasicAssembly::<F, CSDebugWitnessEvaluator<F>, false>::new_with_oracle(row);
        for (kind, table) in &tables {
            cs.add_table_with_content(*kind, table.clone());
        }
        define_sha256_round(&mut cs);
        cs.is_satisfied()
    };

    let rejected = |row: Row| {
        // The debug evaluator checks as constraints are added, before the
        // final satisfaction query can return false. Do not accept any other
        // panic as evidence that the constraints reject a row.
        match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| check(row))) {
            Ok(satisfied) => assert!(!satisfied),
            Err(error) => {
                let msg = error
                    .downcast_ref::<String>()
                    .map(String::as_str)
                    .or_else(|| error.downcast_ref::<&str>().copied());
                assert!(
                    msg.is_some_and(|m| m.contains("unsatisfied at constraint")),
                    "{msg:?}"
                );
            }
        }
    };

    let mut p = RAM;
    for state in [
        [0; 8],
        [u32::MAX; 8],
        core::array::from_fn(|i| (i as u32).wrapping_mul(0x9e3779b9)),
    ] {
        let w = 0x80000000;
        let k = 0x428a2f98;
        let honest = Row {
            active: true,
            state_ptr: p,
            schedule_ptr: p + 32,
            state,
            schedule: w,
            constant: k,
            output: transition(state, w, k),
        };
        assert!(valid_addresses(honest.state_ptr, honest.schedule_ptr));
        assert!(check(honest));
        let mut wrong = honest;
        wrong.output[4] ^= 1;
        rejected(wrong);
        rejected(Row {
            schedule_ptr: p + 28,
            ..honest
        });
        rejected(Row {
            schedule_ptr: RAM - 4,
            ..honest
        });
        p += 64;
    }
    let zero = Row {
        active: false,
        state_ptr: 0,
        schedule_ptr: 0,
        state: [0; 8],
        schedule: 0,
        constant: 0,
        output: [0; 8],
    };
    assert!(check(zero));
    rejected(Row {
        output: [1; 8],
        ..zero
    });
}
