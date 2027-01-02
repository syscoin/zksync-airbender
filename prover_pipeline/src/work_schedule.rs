//! Ordered FF09 work checks for the Standard CPU chain. The six arrays
//! are checked against the generated verifier schedules by whir_terms.py.
//! Each starts with batching, followed by folds, optional OOD and queries
//! in round order. Lookup is separate and runs even at width zero.
use prover::common_constants::*;
use prover::transcript::pow::{audit::Launch, chain::Family};
use std::collections::BTreeMap;

const L20_2X: &[u32] = &[
    2, 8, 18, 17, 17, 17, 17, 5, 15, 16, 16, 16, 16, 2, 15, 14, 14, 14, 14, 15, 13, 13, 13, 13, 15,
];
const L22_2X: &[u32] = &[
    10, 9, 20, 17, 17, 17, 17, 17, 17, 8, 18, 17, 17, 17, 17, 17, 6, 17, 17, 17, 17, 17, 17, 5, 17,
    17, 17, 17, 17, 17, 17,
];
const L22_8X: &[u32] = &[
    10, 9, 19, 17, 17, 17, 17, 7, 17, 15, 15, 15, 15, 6, 18, 15, 15, 15, 15, 4, 17, 14, 14, 14, 14,
    3, 17, 13, 13, 13, 13, 18,
];
const L23_2X: &[u32] = &[
    9, 5, 9, 20, 17, 17, 17, 17, 17, 8, 18, 18, 18, 18, 18, 18, 7, 17, 18, 18, 18, 18, 18, 5, 17,
    18, 18, 18, 18, 17,
];
const L24_2X: &[u32] = &[
    11, 7, 11, 21, 19, 19, 19, 19, 19, 10, 18, 19, 19, 19, 19, 19, 8, 17, 19, 19, 19, 19, 19, 7,
    17, 19, 19, 19, 19, 5, 17, 19, 19, 19, 17,
];
const L24_4X: &[u32] = &[
    10, 6, 10, 19, 18, 18, 18, 18, 9, 18, 18, 18, 18, 18, 7, 17, 17, 17, 17, 17, 6, 17, 16, 16, 16,
    16, 4, 18, 15, 15, 15, 15, 17,
];

// Use the verifier's family tags. The same sequence number in a different
// family or a different execution of the same guest is a different slot.
fn schedule(family: Family, program: usize) -> Option<(&'static str, u32, &'static [u32])> {
    let row = match family {
        Family::Standalone if program < 2 => ("inits_and_teardowns", 0, L24_2X),
        Family::Machine(id) if program < 2 => match u8::try_from(id).ok()? {
            ADD_SUB_LUI_AUIPC_MOP_CIRCUIT_FAMILY_IDX => ("add_sub_lui_auipc_mop", 3, L24_2X),
            JUMP_BRANCH_SLT_CIRCUIT_FAMILY_IDX => ("jump_branch_slt", 4, L24_2X),
            SHIFT_BINARY_CIRCUIT_FAMILY_IDX => ("shift_binop", 4, L24_2X),
            MUL_DIV_CIRCUIT_FAMILY_IDX if program == 0 => ("unsigned_mul_div", 3, L23_2X),
            LOAD_STORE_WORD_ONLY_CIRCUIT_FAMILY_IDX => ("mem_word_only", 3, L24_2X),
            LOAD_STORE_SUBWORD_ONLY_CIRCUIT_FAMILY_IDX if program == 0 => {
                ("mem_subword_only", 4, L24_2X)
            }
            _ => return None,
        },
        Family::Machine(id) if id == u32::from(REDUCED_MACHINE_CIRCUIT_FAMILY_IDX) => {
            ("unified_reduced_machine", 5, L24_4X)
        }
        Family::Delegation(BLAKE2S_DELEGATION_CSR_REGISTER) => {
            ("blake2_with_extended_control", 3, L22_8X)
        }
        Family::Delegation(id) if program == 0 => match id {
            BIGINT_OPS_WITH_CONTROL_CSR_REGISTER => ("bigint_with_extended_control", 3, L22_2X),
            BLAKE2S_G_FUNCTION_DELEGATION_CSR_REGISTER => ("blake2_g_function", 3, L22_2X),
            KECCAK_SPECIAL5_CSR_REGISTER => ("keccak_special5", 4, L22_2X),
            KECCAK_THETA_RHO_CSR_REGISTER => ("keccak_theta_rho", 3, L22_2X),
            KECCAK_COLUMN_PARITY_CSR_REGISTER => ("keccak_column_parity", 3, L22_2X),
            KECCAK_CHI5_CSR_REGISTER => ("keccak_chi5", 2, L22_2X),
            SHA256_GROUP4_CSR_REGISTER => ("sha256_group4", 3, L20_2X),
            _ => return None,
        },
        _ => return None,
    };
    Some(row)
}

/// Check lookup and WHIR start widths after the capture has checked the
/// program boundaries, memory and lookup slot inventory. Jobs may interleave.
pub fn check_widths(searches: &[Launch]) -> Result<(), String> {
    let mut remaining = BTreeMap::new();
    for s in searches {
        let Some(slot) = s.slot else {
            if s.role == "memory" && s.bits == 19 {
                continue;
            }
            return Err("missing CPU proof slot".into());
        };
        let key = (s.program, slot);
        match s.role {
            "lookup" => {
                let Some((name, bits, widths)) = schedule(slot.0, s.program) else {
                    return Err(format!("unexpected FF09 circuit at {key:?}"));
                };
                if s.bits != bits || remaining.insert(key, widths).is_some() {
                    return Err(format!("invalid {name} lookup at {key:?}"));
                }
            }
            "whir" => {
                let Some(widths) = remaining.get_mut(&key) else {
                    return Err(format!("WHIR before lookup at {key:?}"));
                };
                let Some((&bits, rest)) = widths.split_first() else {
                    return Err(format!("extra WHIR search at {key:?}"));
                };
                if s.bits != bits {
                    return Err(format!(
                        "expected {bits}-bit WHIR work at {key:?}, got {}",
                        s.bits
                    ));
                }
                *widths = rest;
            }
            _ => return Err(format!("unexpected work role at {key:?}")),
        }
    }
    if let Some((key, widths)) = remaining.iter().find(|(_, widths)| !widths.is_empty()) {
        return Err(format!("missing {} WHIR searches at {key:?}", widths.len()));
    }
    Ok(())
}
