//! Experimental four-round SHA-256 circuit at CSR 0x7d2, ported from Syscoin V7's SHA-256 round.
//! This module does not admit the CSR into any production circuit or program.
use super::keccak_f1600_gadgets::split_bytes;
use super::*;
use crate::cs::circuit::{
    IndirectAccessOffset, IndirectAccessType, RegisterAccessRequest, RegisterAccessType,
};
use crate::definitions::{LookupInput, Variable};
use crate::oracle::Placeholder;
use crate::structured_expr::Expr;
use crate::witness_placer::{
    WitnessComputationCore, WitnessComputationalInteger, WitnessComputationalU16,
    WitnessComputationalU32, WitnessPlacer, WitnessTypeSet,
};

const STATE_REGISTER: u32 = 10;
const SCHEDULE_REGISTER: u32 = 11;
const STATE_ALIGN_LOG2: u32 = 5;
const STATE_WORDS: usize = 8;
const RAM_START: u32 = common_constants::rom::ROM_BYTE_SIZE as u32;
const RAM_BASE_HIGH: u32 = RAM_START >> 16;
const CSR: u16 = 0x7d2;
const N: usize = 4;
const GROUPS: usize = 64 / N;
const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];
type Word = [Variable; 2];

pub fn add_sha256_group4_tables<F: PrimeField, CS: Circuit<F>>(cs: &mut CS) {
    for table in [TableType::Xor, TableType::And] {
        cs.materialize_table::<3>(table);
    }
}

fn byte_word<F: PrimeField, CS: Circuit<F>>(cs: &mut CS, word: Word) -> [Expr<F>; 4] {
    let [lo, hi] = split_bytes(cs, word);
    [lo[0].clone(), lo[1].clone(), hi[0].clone(), hi[1].clone()]
}

fn bitwise<F: PrimeField, CS: Circuit<F>>(
    cs: &mut CS,
    a: &[Expr<F>; 4],
    b: &[Expr<F>; 4],
    kind: TableType,
) -> [Expr<F>; 4] {
    std::array::from_fn(|i| {
        let [out] = cs.get_variables_from_lookup_constrained::<2, 1>(
            &[a[i].clone(), b[i].clone()].map(LookupInput::from),
            kind,
        );
        Expr::var(out)
    })
}

fn word_from_bytes<F: PrimeField, CS: Circuit<F>>(cs: &mut CS, bytes: [Expr<F>; 4]) -> Word {
    std::array::from_fn(|i| {
        cs.add_variable_from_expr_allow_explicit_linear(
            bytes[2 * i].clone() + Expr::from(256u32) * bytes[2 * i + 1].clone(),
        )
    })
}

fn sigma<F: PrimeField, CS: Circuit<F>>(
    cs: &mut CS,
    bytes: &[Expr<F>; 4],
    r: [usize; 3],
    small: bool,
) -> Word {
    // Each AND both range-checks an input byte and extracts its low k bits.
    // The remaining high bits divide exactly by 2^k. Rotation wraps into
    // the neighboring byte, whereas a logical shift inserts zeroes.

    let rotated: [[Expr<F>; 4]; 3] = std::array::from_fn(|term| {
        let k = r[term] % 8;
        assert!(k != 0);
        let shift = term == 2 && small;
        let mask = std::array::from_fn(|_| Expr::from((1u32 << k) - 1));
        let low = bitwise(cs, bytes, &mask, TableType::And);
        let inv = Expr::constant(F::from_u32_unchecked(1u32 << k).inverse().unwrap());
        std::array::from_fn(|j| {
            let idx = j + r[term] / 8;
            if shift && idx >= 4 {
                return Expr::zero();
            }
            let a = idx % 4;
            let high = (bytes[a].clone() - low[a].clone()) * inv.clone();
            if shift && idx >= 3 {
                return high;
            }
            high + Expr::from(1u32 << (8 - k)) * low[(a + 1) % 4].clone()
        })
    });
    let first = bitwise(cs, &rotated[0], &rotated[1], TableType::Xor);
    let out = bitwise(cs, &first, &rotated[2], TableType::Xor);
    word_from_bytes(cs, out)
}

fn add_words<F: PrimeField, CS: Circuit<F>, const N: usize>(
    cs: &mut CS,
    inputs: [Word; N],
) -> Word {
    assert!((2..=5).contains(&N));
    let out = [
        cs.add_variable_with_range_check(16).get_variable(),
        cs.add_variable_with_range_check(16).get_variable(),
    ];
    let carry = [cs.add_variable(), cs.add_variable()];
    cs.set_values(move |w: &mut CS::WitnessPlacer| {
        let mut sum = <CS::WitnessPlacer as WitnessTypeSet<F>>::U32::constant(0);
        for i in 0..2 {
            for word in &inputs {
                sum.add_assign(&w.get_u16(word[i]).widen());
            }
            let limb = sum.get_lowest_bits(16).truncate();
            sum = sum.shr(16);
            w.assign_u16(out[i], &limb);
            w.assign_u16(carry[i], &sum.truncate());
        }
    });
    // Up to five summands need three carry bits. An explicit lookup keeps
    // the witness graph and the compiler's generic-lookup order identical.
    for v in carry {
        cs.enforce_lookup_tuple_for_fixed_table(
            &[
                LookupInput::from(v),
                LookupInput::from(Expr::from(7u32)),
                LookupInput::from(v),
            ],
            TableType::And,
            false,
        );
    }
    for i in 0..2 {
        let mut expr = Expr::sum(inputs.iter().map(|word| Expr::var(word[i])).collect());
        if i == 1 {
            expr = expr + Expr::var(carry[0]);
        }
        cs.add_constraint_expr_allow_explicit_linear(
            expr - Expr::var(out[i]) - Expr::from(65536u32) * Expr::var(carry[i]),
        );
    }
    out
}

fn register_access<F: PrimeField, CS: Circuit<F>>(
    cs: &mut CS,
    register: u32,
    alignment: u32,
    words: usize,
    write: bool,
) -> crate::cs::circuit::RegisterAndIndirectAccesses {
    cs.request_register_and_indirect_memory_accesses(
        RegisterAccessRequest {
            register_index: register,
            register_write: false,
            read_timestamp_group: None,
            indirects_alignment_log2: alignment,
            indirect_accesses: (0..words)
                .map(|i| IndirectAccessOffset {
                    variable_dependent: None,
                    offset_constant: 4 * i as u32,
                    assume_no_alignment_overflow: true,
                    is_write_access: write,
                    read_timestamp_group: None,
                })
                .collect(),
        },
        &format!("SHA-256 x{register}"),
        2,
    )
}

fn block_number<F: PrimeField, CS: Circuit<F>>(cs: &mut CS, pointer: Word) -> Expr<F> {
    let low = Boolean::split_into_bitmask::<F, CS, 16>(cs, Num::Var(pointer[0]));
    Expr::from(1024u32) * Expr::var(pointer[1])
        + Expr::sum(
            (6..16)
                .map(|i| Expr::from(1u32 << (i - 6)) * Expr::from(low[i]))
                .collect(),
        )
}

fn enforce_ram<F: PrimeField, CS: Circuit<F>>(cs: &mut CS, active: Variable, pointer: Word) {
    let diff = cs.add_variable_with_range_check(16).get_variable();
    cs.set_values(move |w: &mut CS::WitnessPlacer| {
        let flag = w.get_boolean(active);
        let limb = w.get_u16(pointer[1]);
        let floor = <CS::WitnessPlacer as WitnessTypeSet<F>>::U16::constant(RAM_BASE_HIGH as u16);
        let mut used = <CS::WitnessPlacer as WitnessTypeSet<F>>::U16::select(&flag, &limb, &floor);
        used.sub_assign(&floor);
        w.assign_u16(diff, &used);
    });
    cs.add_constraint_expr(
        Expr::var(active) * (Expr::var(pointer[1]) - Expr::from(RAM_BASE_HIGH)) - Expr::var(diff),
    );
}

/// x10 and x11 are disjoint, aligned R/W state and native schedule words.
/// x12 selects a group of N constants. The guest supplies the groups in
/// order and handles endianness and final feed-forward.
pub fn define_sha256_group4<F: PrimeField, CS: Circuit<F>>(cs: &mut CS) {
    let (active, _) = cs.allocate_delegation_state(CSR);
    let x10 = register_access(cs, STATE_REGISTER, STATE_ALIGN_LOG2, STATE_WORDS, true);
    let x11 = register_access(cs, SCHEDULE_REGISTER, 6, 16, true);
    let x12 = register_access(cs, 12, 0, 0, false);
    let RegisterAccessType::Read { read_value: group } = x12.register_access else {
        unreachable!()
    };
    cs.add_constraint_expr_allow_explicit_linear(Expr::var(group[1]));
    let selectors: [Boolean; GROUPS] = std::array::from_fn(|_| cs.add_boolean_variable());
    cs.set_values(move |w: &mut CS::WitnessPlacer| {
        let index = w.get_u16(group[0]);
        for (i, sel) in selectors.into_iter().enumerate() {
            w.assign_mask(sel.expect_variable(), &index.equal_to_constant(i as u16));
        }
    });
    cs.add_constraint_expr_allow_explicit_linear(
        Expr::sum(selectors.map(Expr::from).to_vec()) - Expr::from(1u32),
    );
    cs.add_constraint_expr_allow_explicit_linear(
        Expr::sum(
            (1..GROUPS)
                .map(|i| Expr::from(i as u32) * Expr::from(selectors[i]))
                .collect(),
        ) - Expr::var(group[0]),
    );
    let RegisterAccessType::Read {
        read_value: state_ptr,
    } = x10.register_access
    else {
        unreachable!()
    };
    let RegisterAccessType::Read {
        read_value: schedule_ptr,
    } = x11.register_access
    else {
        unreachable!()
    };
    enforce_ram(cs, active, state_ptr);
    enforce_ram(cs, active, schedule_ptr);
    // Aligned state fits entirely within a 64-byte block. These block
    // numbers are <2^26, so field equality is exactly integer equality.
    let state_block = block_number(cs, state_ptr);
    let schedule_block = block_number(cs, schedule_ptr);
    let delta = cs.add_variable_from_expr_allow_explicit_linear(schedule_block - state_block);
    let overlap = cs.is_zero(Num::Var(delta));
    cs.add_constraint_expr(Expr::var(active) * Expr::from(overlap));

    let mut writes = Vec::with_capacity(STATE_WORDS + 16);
    let mut state = Vec::with_capacity(STATE_WORDS);
    let mut words = Vec::with_capacity(16 + N);
    for (reg, accesses) in [
        (10usize, x10.indirect_accesses),
        (11usize, x11.indirect_accesses),
    ] {
        for (i, access) in accesses.into_iter().enumerate() {
            let IndirectAccessType::Write {
                read_value,
                write_value,
                ..
            } = access
            else {
                unreachable!()
            };
            cs.set_values(move |w: &mut CS::WitnessPlacer| {
                if CS::ASSUME_MEMORY_VALUES_ASSIGNED {
                    for limb in write_value {
                        w.assume_assigned(limb);
                    }
                } else {
                    let value = w.get_oracle_u32(Placeholder::DelegationIndirectWriteValue {
                        register_index: reg,
                        word_index: i,
                    });
                    w.assign_u32_from_u16_parts(write_value, &value);
                }
            });
            if reg == 10 {
                state.push(read_value);
            } else {
                words.push(read_value);
            }
            writes.push(write_value);
        }
    }

    let input: [Word; 8] = state.try_into().unwrap();
    let mut tmp = input;
    for i in 16..(16 + N) {
        let x = byte_word(cs, words[i - 15]);
        let y = byte_word(cs, words[i - 2]);
        let small0 = sigma(cs, &x, [7, 18, 3], true);
        let small1 = sigma(cs, &y, [17, 19, 10], true);
        words.push(add_words(cs, [words[i - 16], small0, words[i - 7], small1]));
    }
    for pos in 0..N {
        let [a, b, c, d, e, f, g, h] = tmp;
        let w = words[pos];
        let constant: Word = std::array::from_fn(|limb| {
            cs.add_variable_from_expr_allow_explicit_linear(Expr::sum(
                (0..GROUPS)
                    .map(|g| {
                        let limb_value = (K[g * N + pos] >> (16 * limb)) & 0xffff;
                        Expr::from(limb_value) * Expr::from(selectors[g])
                    })
                    .collect(),
            ))
        });
        let [aa, bb, cc, ee, ff, gg] = [a, b, c, e, f, g].map(|word| byte_word(cs, word));
        let sigmaa = sigma(cs, &aa, [2, 13, 22], false);
        let sigmae = sigma(cs, &ee, [6, 11, 25], false);
        // CH = (e & f) + (g - (e & g)) and MAJ = (a & b) + ((a XOR b) & c).
        // Each sum joins disjoint sets of bits, so these additions never carry.
        let ef = bitwise(cs, &ee, &ff, TableType::And);
        let eg = bitwise(cs, &ee, &gg, TableType::And);
        let ch = word_from_bytes(
            cs,
            std::array::from_fn(|i| ef[i].clone() + gg[i].clone() - eg[i].clone()),
        );
        let ab = bitwise(cs, &aa, &bb, TableType::And);
        let a_xor_b = std::array::from_fn(|i| {
            aa[i].clone() + bb[i].clone() - Expr::from(2u32) * ab[i].clone()
        });
        let part = bitwise(cs, &cc, &a_xor_b, TableType::And);
        let maj = word_from_bytes(cs, std::array::from_fn(|i| ab[i].clone() + part[i].clone()));
        let t1 = add_words(cs, [h, sigmae, ch, constant, w]);
        tmp = [
            add_words(cs, [t1, sigmaa, maj]),
            a,
            b,
            c,
            add_words(cs, [d, t1]),
            e,
            f,
            g,
        ];
    }
    let next = tmp.into_iter().chain(words.into_iter().skip(N));
    for (out, expect) in writes.into_iter().zip(next) {
        for i in 0..2 {
            cs.add_constraint_expr(Expr::var(active) * Expr::var(expect[i]) - Expr::var(out[i]));
        }
    }
}

#[cfg(test)]
mod tests;
