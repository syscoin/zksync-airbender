//! Experimental V33 GKR circuit at CSR 0x7d0, ported from Syscoin V7's SHA-256 round.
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

use common_constants::delegation_types::sha256_round::{
    CONSTANT_REGISTER, CSR, RAM_START, SCHEDULE_ALIGN_LOG2, SCHEDULE_REGISTER, STATE_ALIGN_LOG2,
    STATE_REGISTER, STATE_WORDS,
};
const RAM_BASE_HIGH: u32 = RAM_START >> 16;
type Word = [Variable; 2];
type BitWord = [Boolean; 32];

pub fn add_sha256_round_tables<F: PrimeField, CS: Circuit<F>>(cs: &mut CS) {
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

fn word_bits<F: PrimeField, CS: Circuit<F>>(cs: &mut CS, word: Word) -> BitWord {
    let low = Boolean::split_into_bitmask::<F, CS, 16>(cs, Num::Var(word[0]));
    let high = Boolean::split_into_bitmask::<F, CS, 16>(cs, Num::Var(word[1]));
    std::array::from_fn(|i| if i < 16 { low[i] } else { high[i - 16] })
}

fn sigma<F: PrimeField, CS: Circuit<F>>(cs: &mut CS, word: Word, r: [usize; 3]) -> Word {
    let x = word_bits(cs, word);
    let y: BitWord = std::array::from_fn(|i| {
        let first = Boolean::xor(&x[(i + r[0]) % 32], &x[(i + r[1]) % 32], cs);
        Boolean::xor(&first, &x[(i + r[2]) % 32], cs)
    });
    std::array::from_fn(|limb| {
        cs.add_variable_from_expr_allow_explicit_linear(Expr::sum(
            (0..16)
                .map(|i| Expr::from(1u32 << i) * Expr::from(y[limb * 16 + i]))
                .collect(),
        ))
    })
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
    let carry = [
        cs.add_variable_with_range_check(8).get_variable(),
        cs.add_variable_with_range_check(8).get_variable(),
    ];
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
    Expr::from(2048u32) * Expr::var(pointer[1])
        + Expr::sum(
            (5..16)
                .map(|i| Expr::from(1u32 << (i - 5)) * Expr::from(low[i]))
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

/// x10: 32-byte-aligned R/W state; x11: 4-byte-aligned input schedule word;
/// x12: numeric round constant. Neither RAM span may overlap the other.
pub fn define_sha256_round<F: PrimeField, CS: Circuit<F>>(cs: &mut CS) {
    let (active, _) = cs.allocate_delegation_state(CSR);
    let x10 = register_access(cs, STATE_REGISTER, STATE_ALIGN_LOG2, STATE_WORDS, true);
    let x11 = register_access(cs, SCHEDULE_REGISTER, SCHEDULE_ALIGN_LOG2, 1, false);
    let x12 = register_access(cs, CONSTANT_REGISTER, 0, 0, false);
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
    let RegisterAccessType::Read {
        read_value: constant,
    } = x12.register_access
    else {
        unreachable!()
    };
    enforce_ram(cs, active, state_ptr);
    enforce_ram(cs, active, schedule_ptr);
    // 32-byte alignment is part of the GKR RAM access layout. These block
    // numbers are <2^27, so field equality is exactly integer equality.
    let state_block = block_number(cs, state_ptr);
    let schedule_block = block_number(cs, schedule_ptr);
    let delta = cs.add_variable_from_expr_allow_explicit_linear(schedule_block - state_block);
    let overlap = cs.is_zero(Num::Var(delta));
    cs.add_constraint_expr(Expr::var(active) * Expr::from(overlap));

    let mut writes = Vec::with_capacity(STATE_WORDS);
    let mut state = Vec::with_capacity(STATE_WORDS);
    for (i, access) in x10.indirect_accesses.into_iter().enumerate() {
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
                    register_index: STATE_REGISTER as usize,
                    word_index: i,
                });
                w.assign_u32_from_u16_parts(write_value, &value);
            }
        });
        state.push(read_value);
        writes.push(write_value);
    }
    let [a, b, c, d, e, f, g, h]: [Word; STATE_WORDS] = state.try_into().unwrap();
    let IndirectAccessType::Read { read_value: w, .. } = x11.indirect_accesses[0] else {
        unreachable!()
    };

    let sigmaa = sigma(cs, a, [2, 13, 22]);
    let sigmae = sigma(cs, e, [6, 11, 25]);
    let [aa, bb, cc, ee, ff, gg] = [a, b, c, e, f, g].map(|word| byte_word(cs, word));
    let f_xor_g = bitwise(cs, &ff, &gg, TableType::Xor);
    let part = bitwise(cs, &ee, &f_xor_g, TableType::And);
    let ch = bitwise(cs, &gg, &part, TableType::Xor);
    let ch = word_from_bytes(cs, ch);
    let a_and_b = bitwise(cs, &aa, &bb, TableType::And);
    let a_xor_b = bitwise(cs, &aa, &bb, TableType::Xor);
    let part = bitwise(cs, &cc, &a_xor_b, TableType::And);
    let maj = bitwise(cs, &a_and_b, &part, TableType::Xor);
    let maj = word_from_bytes(cs, maj);
    let t1 = add_words(cs, [h, sigmae, ch, constant, w]);
    let t2 = add_words(cs, [sigmaa, maj]);
    let next = [
        add_words(cs, [t1, t2]),
        a,
        b,
        c,
        add_words(cs, [d, t1]),
        e,
        f,
        g,
    ];
    for (out, expect) in writes.into_iter().zip(next) {
        for i in 0..2 {
            cs.add_constraint_expr(Expr::var(active) * Expr::var(expect[i]) - Expr::var(out[i]));
        }
    }
}

#[cfg(test)]
mod tests;
