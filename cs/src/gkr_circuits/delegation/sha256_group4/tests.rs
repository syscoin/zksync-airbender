use super::*;
use crate::cs::circuit_impl::BasicAssembly;
use crate::gkr_circuits::ExecutorFamilyDecoderData;
use crate::gkr_compiler::{compile_delegation_circuit_into_gkr, dump_wintess_graph};
use crate::oracle::Oracle;
use crate::tables::{IndexLookupFn, LookupWrapper};
use crate::witness_placer::cs_debug_evaluator::CSDebugWitnessEvaluator;
use common_constants::TimestampScalar;
use field::baby_bear::base::BabyBearField as F;

fn transition([a, b, c, d, e, f, g, h]: [u32; STATE_WORDS], w: u32, k: u32) -> [u32; STATE_WORDS] {
    let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
    let t1 = h
        .wrapping_add(s1)
        .wrapping_add((e & f) ^ ((!e) & g))
        .wrapping_add(w)
        .wrapping_add(k);
    let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
    let t2 = s0.wrapping_add((a & b) ^ (a & c) ^ (b & c));
    [t1.wrapping_add(t2), a, b, c, d.wrapping_add(t1), e, f, g]
}

const RAM: u32 = RAM_START;

#[derive(Clone, Copy)]
struct Row {
    active: bool,
    state_ptr: u32,
    schedule_ptr: u32,
    state: [u32; 8],
    schedule: [u32; 16],
    output: [u32; 8],
    group: u32,
    schedule_out: [u32; 16],
}

impl Oracle<F> for Row {
    fn get_witness_from_placeholder(&self, p: Placeholder, _: usize, _: usize) -> F {
        panic!("unexpected field input {p:?}")
    }

    fn get_u32_witness_from_placeholder(&self, p: Placeholder, _: usize) -> u32 {
        match p {
            Placeholder::DelegationRegisterReadValue(10) => self.state_ptr,
            Placeholder::DelegationRegisterReadValue(11) => self.schedule_ptr,
            Placeholder::DelegationRegisterReadValue(12) => self.group,
            Placeholder::DelegationIndirectWriteValue {
                register_index: 11,
                word_index,
            } => self.schedule_out[word_index],
            Placeholder::DelegationIndirectReadValue {
                register_index: 10,
                word_index,
            } => self.state[word_index],
            Placeholder::DelegationIndirectReadValue {
                register_index: 11,
                word_index,
            } => self.schedule[word_index],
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
    let compiled = compile_delegation_circuit_into_gkr::<F>(
        &add_sha256_group4_tables,
        &define_sha256_group4,
        20,
    );
    assert_eq!(compiled.trace_len, 1 << 20);
    assert_eq!(compiled.num_generic_lookups, 416);
    assert_eq!(compiled.layers.len(), 9);
    assert_eq!(compiled.memory_layout.total_width, 159);
    assert_eq!(compiled.witness_layout.total_width, 651);
    let _ = dump_wintess_graph::<F>(&add_sha256_group4_tables, &define_sha256_group4);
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
        define_sha256_group4(&mut cs);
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

    let reference = |input: [u32; 8], msg: [u32; 16], p: u32, debug: bool| {
        let mut w = [0u32; 80];
        for i in 0..16 {
            w[i] = msg[i].swap_bytes();
        }
        for i in 16..80 {
            let x = w[i - 15];
            let y = w[i - 2];
            let s0 = x.rotate_right(7) ^ x.rotate_right(18) ^ (x >> 3);
            let s1 = y.rotate_right(17) ^ y.rotate_right(19) ^ (y >> 10);
            w[i] = s0
                .wrapping_add(s1)
                .wrapping_add(w[i - 16])
                .wrapping_add(w[i - 7]);
        }
        let mut temp = input;
        for group in 0..GROUPS {
            let state = temp;
            for i in group * N..(group + 1) * N {
                temp = transition(temp, w[i], K[i]);
            }
            let row = Row {
                active: true,
                state_ptr: p,
                schedule_ptr: RAM + 64,
                state,
                schedule: std::array::from_fn(|i| w[group * N + i]),
                output: temp,
                group: group as u32,
                schedule_out: std::array::from_fn(|i| w[(group + 1) * N + i]),
            };
            assert!(check(row));
            if debug && group == 2 {
                let mut wrong = row;
                wrong.output[4] ^= 1;
                rejected(wrong);
                let mut wrong_schedule = row;
                wrong_schedule.schedule_out[15] ^= 1;
                rejected(wrong_schedule);
                rejected(Row {
                    schedule_ptr: RAM,
                    ..row
                });
                rejected(Row {
                    schedule_ptr: RAM - 64,
                    ..row
                });
                rejected(Row {
                    group: GROUPS as u32,
                    ..row
                });
                rejected(Row {
                    group: group as u32 + 1,
                    ..row
                });
            }
        }
        std::array::from_fn(|i| input[i].wrapping_add(temp[i]))
    };
    let p = RAM;
    let iv: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    for (schedule, output) in [
        (
            [
                0x00000080, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000,
                0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000,
                0x00000000, 0x00000000,
            ],
            [
                0xe3b0c442, 0x98fc1c14, 0x9afbf4c8, 0x996fb924, 0x27ae41e4, 0x649b934c, 0xa495991b,
                0x7852b855,
            ],
        ),
        (
            [
                0x80636261, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000,
                0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000,
                0x00000000, 0x18000000,
            ],
            [
                0xba7816bf, 0x8f01cfea, 0x414140de, 0x5dae2223, 0xb00361a3, 0x96177a9c, 0xb410ff61,
                0xf20015ad,
            ],
        ),
        (
            [
                0x42ffff00, 0x42ffff00, 0x42ffff00, 0x42ffff00, 0x42ffff00, 0x42ffff00, 0x42ffff00,
                0x00000080, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000,
                0x00000000, 0xe0000000,
            ],
            [
                0x7b08dfdf, 0xc51e42c9, 0xdda3b594, 0x5123bdae, 0x8402639c, 0x33c071b4, 0x70063040,
                0x2328e83a,
            ],
        ),
        (
            [
                0x03020100, 0x07060504, 0x0b0a0908, 0x0f0e0d0c, 0x13121110, 0x17161514, 0x1b1a1918,
                0x1f1e1d1c, 0x23222120, 0x27262524, 0x2b2a2928, 0x2f2e2d2c, 0x33323130, 0x80363534,
                0x00000000, 0xb8010000,
            ],
            [
                0x463eb28e, 0x72f82e0a, 0x96c0a4cc, 0x53690c57, 0x1281131f, 0x672aa229, 0xe0d45ae5,
                0x9b598b59,
            ],
        ),
    ] {
        assert_eq!(reference(iv, schedule, p, false), output);
    }
    for i in 0..6u32 {
        let mut seed = 0x874af358u32.wrapping_mul(i);
        let mut sample = || {
            if i == 1 {
                u32::MAX
            } else {
                seed ^= seed << 13;
                seed ^= seed >> 17;
                seed ^= seed << 5;
                seed
            }
        };
        let state = std::array::from_fn(|_| sample());
        let schedule = std::array::from_fn(|_| sample());
        let _ = reference(state, schedule, p + 32 * (i % 2), i <= 1);
    }
    let zero = Row {
        active: false,
        state_ptr: 0,
        schedule_ptr: 0,
        state: [0; 8],
        schedule: [0; 16],
        output: [0; 8],
        group: 0,
        schedule_out: [0; 16],
    };
    assert!(check(zero));
    rejected(Row {
        output: [1; 8],
        ..zero
    });
}
