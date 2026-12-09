//! Experimental V33 SHA-256 round ABI, ported from Syscoin's V7 prototype.
//! Defining the ROM boundary and transition here does not admit the CSR.

use crate::delegation_types::{
    BIGINT_OPS_WITH_CONTROL_CSR_REGISTER, BLAKE2S_DELEGATION_CSR_REGISTER,
    BLAKE2S_G_FUNCTION_DELEGATION_CSR_REGISTER, KECCAK_CHI5_CSR_REGISTER,
    KECCAK_COLUMN_PARITY_CSR_REGISTER, KECCAK_SPECIAL5_CSR_REGISTER, KECCAK_THETA_RHO_CSR_REGISTER,
};

// V7's 0x7cb is already KeccakSpecial5 in V33. This ID is reserved for
// the experiment, not admitted by the stock prover or verifier.
pub const CSR: u16 = 0x7d0;
const _: () = {
    let csr = CSR as u32;
    assert!(csr > crate::NON_DETERMINISM_CSR);
    assert!(csr < crate::internal_features::TRANSPILER_MARKER_CSR);
    assert!(csr != BIGINT_OPS_WITH_CONTROL_CSR_REGISTER);
    assert!(csr != BLAKE2S_DELEGATION_CSR_REGISTER);
    assert!(csr != BLAKE2S_G_FUNCTION_DELEGATION_CSR_REGISTER);
    assert!(csr != KECCAK_CHI5_CSR_REGISTER);
    assert!(csr != KECCAK_COLUMN_PARITY_CSR_REGISTER);
    assert!(csr != KECCAK_SPECIAL5_CSR_REGISTER);
    assert!(csr != KECCAK_THETA_RHO_CSR_REGISTER);
};
pub const STATE_REGISTER: u32 = 10;
pub const SCHEDULE_REGISTER: u32 = 11;
pub const CONSTANT_REGISTER: u32 = 12;
pub const STATE_WORDS: usize = 8;
pub const STATE_ALIGN_LOG2: u32 = 5;
pub const SCHEDULE_ALIGN_LOG2: u32 = 2;
pub const RAM_START: u32 = crate::rom::ROM_BYTE_SIZE as u32;

/// x10 names one entire aligned 32-byte RAM block. x11 is one aligned word
/// outside that block. Alignment also guarantees the state span cannot wrap.
pub const fn valid_addresses(state: u32, schedule: u32) -> bool {
    state >= RAM_START
        && schedule >= RAM_START
        && state & ((1 << STATE_ALIGN_LOG2) - 1) == 0
        && schedule & ((1 << SCHEDULE_ALIGN_LOG2) - 1) == 0
        && (state >> STATE_ALIGN_LOG2) != (schedule >> STATE_ALIGN_LOG2)
}

/// One round, not the whole SHA-256 compression. The verified guest supplies
/// W[t] and K[t], performs schedule expansion, and applies final feed-forward.
pub const fn transition(
    [a, b, c, d, e, f, g, h]: [u32; STATE_WORDS],
    w: u32,
    k: u32,
) -> [u32; STATE_WORDS] {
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
