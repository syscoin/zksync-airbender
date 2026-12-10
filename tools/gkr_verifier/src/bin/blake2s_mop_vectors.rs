#![no_std]
#![no_main]

use verifier_common::blake2s_u32::{AlignedArray64, Blake2sState, DelegatedBlake2sState};

#[no_mangle]
extern "C" fn eh_personality() {}

#[link_section = ".init.rust"]
#[export_name = "_start_rust"]
extern "C" fn start_rust() -> ! {
    riscv_common::boot_sequence::init();
    // The BLAKE2s-256 empty-message vector also checks the full-round IV and final flag.
    let mut empty = DelegatedBlake2sState::new();
    unsafe { empty.run_round_function_with_byte_len::<false>(0, true) };
    assert_words(
        &empty.state,
        &[
            0x307a2169, 0x94809079, 0xd02111e1, 0x7c4a3542, 0x48b6551f, 0x1ea5a12c, 0xfd0d251b,
            0xf9eed01e,
        ],
    );
    check_profile::<true>();
    check_profile::<false>();
    riscv_common::zksync_os_finish_success(&[1, 0, 0, 0, 0, 0, 0, 0])
}

// The reduced verifier machine reads words. Keep LLVM from lowering the comparison
// to libc memcmp, which uses byte loads.
fn assert_words(left: &[u32; 8], right: &[u32; 8]) {
    for i in 0..8 {
        assert_eq!(core::hint::black_box(left[i]), right[i]);
    }
}

#[inline(never)]
fn check_profile<const REDUCED: bool>() {
    let input: [u32; 16] = core::array::from_fn(|i| {
        core::hint::black_box(i as u32).wrapping_mul(0x9e37_79b9) ^ 0x152a_cdf7
    });
    let mut aligned = AlignedArray64::from_value(0);
    aligned.copy_from_slice(&input);
    for size in 0usize..=64 {
        let mut reference = Blake2sState::new();
        let mut asm = DelegatedBlake2sState::new();
        reference.input_buffer = input;
        // A complete leading block tests a non-IV chaining value and nonzero byte counter.
        unsafe {
            reference.run_round_function_with_byte_len::<REDUCED>(64, false);
            asm.run_round_function_with_input_and_byte_len::<REDUCED>(&aligned, 64, false);
        }
        assert_words(&reference.state, &asm.state);
        for i in 0..16 {
            let active_bytes = size.saturating_sub(i * 4).min(4);
            let mask = (u32::MAX as u64 >> ((4 - active_bytes) * 8)) as u32;
            reference.input_buffer[i] = input[15 - i] & mask;
        }
        asm.input_buffer.copy_from_slice(&reference.input_buffer);
        // All inactive tail bytes were cleared, including in a partially used word.
        unsafe {
            reference.run_round_function_with_byte_len::<REDUCED>(size, true);
            asm.run_round_function_with_byte_len::<REDUCED>(size, true);
        }
        assert_words(&reference.state, &asm.state);
        assert_eq!(reference.t, asm.t);
    }

    let mut expected = [0; 8];
    Blake2sState::compress_two_to_one::<REDUCED>(&input, &mut expected);
    for state_on_right in [false, true] {
        let mut asm = DelegatedBlake2sState::new();
        let (state, sibling) = if state_on_right {
            (&input[8..], &input[..8])
        } else {
            (&input[..8], &input[8..])
        };
        asm.state.copy_from_slice(state);
        asm.get_merkle_path_proof_buffer(state_on_right)
            .copy_from_slice(sibling);
        asm.compress_node::<REDUCED>(state_on_right);
        assert_words(&asm.state, &expected);
    }
}
