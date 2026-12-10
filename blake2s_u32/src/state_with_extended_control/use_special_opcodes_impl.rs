use super::*;
use common_constants::mops::MOP_TRI_ADD;

macro_rules! blake2s_msg_load {
    ([$offset:literal]) => {
        concat!("lw a1, ", $offset, "(a0)\n")
    };
    ($reg:ident) => {
        ""
    };
}

macro_rules! blake2s_msg_reg {
    ([$offset:literal]) => {
        "a1"
    };
    ($reg:ident) => {
        stringify!($reg)
    };
}

#[rustfmt::skip]
macro_rules! blake2s_g {
    ($a:ident, $b:ident, $c:ident, $d:ident; $x:tt, $y:tt) => {
        concat!(
            blake2s_msg_load!($x),
            "mop.rr.{tri_add} ", stringify!($a), ", ", stringify!($b), ", ", blake2s_msg_reg!($x), "\n",
            "mop.r.16 ", stringify!($d), ", ", stringify!($a), "\n",
            "add ", stringify!($c), ", ", stringify!($c), ", ", stringify!($d), "\n",
            "mop.r.12 ", stringify!($b), ", ", stringify!($c), "\n",
            blake2s_msg_load!($y),
            "mop.rr.{tri_add} ", stringify!($a), ", ", stringify!($b), ", ", blake2s_msg_reg!($y), "\n",
            "mop.r.8 ", stringify!($d), ", ", stringify!($a), "\n",
            "add ", stringify!($c), ", ", stringify!($c), ", ", stringify!($d), "\n",
            "mop.r.7 ", stringify!($b), ", ", stringify!($c), "\n",
        )
    };
}

// v0..v15: a2..a7, s2..s11; m4..m15: t0..t6, ra, gp, tp, s0, s1; m0..m3 load from 0..12(a0) into a1
macro_rules! blake2s_reduced_rounds {
    () => {
        concat!(
            blake2s_g!(a2, a6, s4, s8; [0], [4]),
            blake2s_g!(a3, a7, s5, s9; [8], [12]),
            blake2s_g!(a4, s2, s6, s10; t0, t1),
            blake2s_g!(a5, s3, s7, s11; t2, t3),
            blake2s_g!(a2, a7, s6, s11; t4, t5),
            blake2s_g!(a3, s2, s7, s8; t6, ra),
            blake2s_g!(a4, s3, s4, s9; gp, tp),
            blake2s_g!(a5, a6, s5, s10; s0, s1),
            blake2s_g!(a2, a6, s4, s8; s0, t6),
            blake2s_g!(a3, a7, s5, s9; t0, t4),
            blake2s_g!(a4, s2, s6, s10; t5, s1),
            blake2s_g!(a5, s3, s7, s11; tp, t2),
            blake2s_g!(a2, a7, s6, s11; [4], gp),
            blake2s_g!(a3, s2, s7, s8; [0], [8]),
            blake2s_g!(a4, s3, s4, s9; ra, t3),
            blake2s_g!(a5, a6, s5, s10; t1, [12]),
            blake2s_g!(a2, a6, s4, s8; ra, t4),
            blake2s_g!(a3, a7, s5, s9; gp, [0]),
            blake2s_g!(a4, s2, s6, s10; t1, [8]),
            blake2s_g!(a5, s3, s7, s11; s1, tp),
            blake2s_g!(a2, a7, s6, s11; t6, s0),
            blake2s_g!(a3, s2, s7, s8; [12], t2),
            blake2s_g!(a4, s3, s4, s9; t3, [4]),
            blake2s_g!(a5, a6, s5, s10; t5, t0),
            blake2s_g!(a2, a6, s4, s8; t3, t5),
            blake2s_g!(a3, a7, s5, s9; [12], [4]),
            blake2s_g!(a4, s2, s6, s10; tp, gp),
            blake2s_g!(a5, s3, s7, s11; ra, s0),
            blake2s_g!(a2, a7, s6, s11; [8], t2),
            blake2s_g!(a3, s2, s7, s8; t1, t6),
            blake2s_g!(a4, s3, s4, s9; t0, [0]),
            blake2s_g!(a5, a6, s5, s10; s1, t4),
            blake2s_g!(a2, a6, s4, s8; t5, [0]),
            blake2s_g!(a3, a7, s5, s9; t1, t3),
            blake2s_g!(a4, s2, s6, s10; [8], t0),
            blake2s_g!(a5, s3, s7, s11; t6, s1),
            blake2s_g!(a2, a7, s6, s11; s0, [4]),
            blake2s_g!(a3, s2, s7, s8; ra, gp),
            blake2s_g!(a4, s3, s4, s9; t2, t4),
            blake2s_g!(a5, a6, s5, s10; [12], tp),
            blake2s_g!(a2, a6, s4, s8; [8], gp),
            blake2s_g!(a3, a7, s5, s9; t2, t6),
            blake2s_g!(a4, s2, s6, s10; [0], ra),
            blake2s_g!(a5, s3, s7, s11; t4, [12]),
            blake2s_g!(a2, a7, s6, s11; t0, tp),
            blake2s_g!(a3, s2, s7, s8; t3, t1),
            blake2s_g!(a4, s3, s4, s9; s1, s0),
            blake2s_g!(a5, a6, s5, s10; [4], t5),
            blake2s_g!(a2, a6, s4, s8; gp, t1),
            blake2s_g!(a3, a7, s5, s9; [4], s1),
            blake2s_g!(a4, s2, s6, s10; s0, tp),
            blake2s_g!(a5, s3, s7, s11; t0, t6),
            blake2s_g!(a2, a7, s6, s11; [0], t3),
            blake2s_g!(a3, s2, s7, s8; t2, [12]),
            blake2s_g!(a4, s3, s4, s9; t5, [8]),
            blake2s_g!(a5, a6, s5, s10; t4, ra),
        )
    };
}

// The full variant appends SIGMAS[7..10] to the same seven register-resident rounds.
macro_rules! blake2s_last_three_rounds {
    () => {
        concat!(
            blake2s_g!(a2, a6, s4, s8; tp, ra),
            blake2s_g!(a3, a7, s5, s9; t3, s0),
            blake2s_g!(a4, s2, s6, s10; gp, [4]),
            blake2s_g!(a5, s3, s7, s11; [12], t5),
            blake2s_g!(a2, a7, s6, s11; t1, [0]),
            blake2s_g!(a3, s2, s7, s8; s1, t0),
            blake2s_g!(a4, s3, s4, s9; t4, t2),
            blake2s_g!(a5, a6, s5, s10; [8], t6),
            blake2s_g!(a2, a6, s4, s8; t2, s1),
            blake2s_g!(a3, a7, s5, s9; s0, t5),
            blake2s_g!(a4, s2, s6, s10; ra, [12]),
            blake2s_g!(a5, s3, s7, s11; [0], t4),
            blake2s_g!(a2, a7, s6, s11; gp, [8]),
            blake2s_g!(a3, s2, s7, s8; tp, t3),
            blake2s_g!(a4, s3, s4, s9; [4], t0),
            blake2s_g!(a5, a6, s5, s10; t6, t1),
            blake2s_g!(a2, a6, s4, s8; t6, [8]),
            blake2s_g!(a3, a7, s5, s9; t4, t0),
            blake2s_g!(a4, s2, s6, s10; t3, t2),
            blake2s_g!(a5, s3, s7, s11; [4], t1),
            blake2s_g!(a2, a7, s6, s11; s1, ra),
            blake2s_g!(a3, s2, s7, s8; t5, s0),
            blake2s_g!(a4, s3, s4, s9; [12], gp),
            blake2s_g!(a5, a6, s5, s10; tp, [0]),
        )
    };
}

static BLAKE2S_IV: [u32; 8] = IV;
static BLAKE2S_NODE_EXTENDED_STATE: [u32; 16] =
    crate::state_with_extended_control_flags::COMPRESSION_MODE_EXTENDED_CONFIGURED_IV;

const _: () = assert!(core::mem::offset_of!(Blake2RoundFunctionEvaluator, state) == 0);
const _: () = assert!(core::mem::offset_of!(Blake2RoundFunctionEvaluator, input_buffer) == 64);

// Register contract of the two cores below, which is not the C ABI. Callers reach them with `call`
// from `asm!`, which must list every register a core does not restore:
// - restored: `sp`, `gp`, `tp`, `s0` and `s1`. `asm!` cannot name these, so a core saves the four
//   that hold message words, with `ra`, in a 32-byte stack frame;
// - clobbered: `ra` (by the `call`), `a0`-`a7` and `t0`-`t6` (`clobber_abi("C")`), and `s2`-`s11`
//   (`out("s2") _` to `out("s11") _`), which the C ABI would have the callee preserve.
// No floating-point register is used.

// Block core: compression of the 16-word block at `a0` into
// the 8-word chaining value at `a1`, with `t` in `a2` and the finalization mask in `a3`. Reads the
// block, the chaining value and `BLAKE2S_IV`; writes only the chaining value.
core::arch::global_asm!(
    ".macro make_blake2s_block name, full",
    r#".pushsection .text.\name,"ax",@progbits"#,
    r".globl \name",
    r".type \name,@function",
    ".p2align 2",
    r"\name:",
    ".option push",
    ".option arch, +zimop",
    "addi sp, sp, -32",
    "sw ra, 28(sp)",
    "sw gp, 24(sp)",
    "sw tp, 20(sp)",
    "sw s0, 16(sp)",
    "sw s1, 12(sp)",
    "sw a1, 8(sp)",
    "la t0, {iv}",
    "lw s4, 0(t0)",
    "lw s5, 4(t0)",
    "lw s6, 8(t0)",
    "lw s7, 12(t0)",
    "lw s8, 16(t0)",
    "lw s9, 20(t0)",
    "lw s10, 24(t0)",
    "lw s11, 28(t0)",
    "xor s8, s8, a2",
    "xor s10, s10, a3",
    "lw a2, 0(a1)",
    "lw a3, 4(a1)",
    "lw a4, 8(a1)",
    "lw a5, 12(a1)",
    "lw a6, 16(a1)",
    "lw a7, 20(a1)",
    "lw s2, 24(a1)",
    "lw s3, 28(a1)",
    "lw t0, 16(a0)",
    "lw t1, 20(a0)",
    "lw t2, 24(a0)",
    "lw t3, 28(a0)",
    "lw t4, 32(a0)",
    "lw t5, 36(a0)",
    "lw t6, 40(a0)",
    "lw ra, 44(a0)",
    "lw gp, 48(a0)",
    "lw tp, 52(a0)",
    "lw s0, 56(a0)",
    "lw s1, 60(a0)",
    blake2s_reduced_rounds!(),
    r".if \full",
    blake2s_last_three_rounds!(),
    ".endif",
    "lw ra, 28(sp)",
    "lw gp, 24(sp)",
    "lw tp, 20(sp)",
    "lw s0, 16(sp)",
    "lw s1, 12(sp)",
    "lw a0, 8(sp)",
    "addi sp, sp, 32",
    "lw t1, 0(a0)",
    "xor a2, a2, s4",
    "xor a2, a2, t1",
    "sw a2, 0(a0)",
    "lw t1, 4(a0)",
    "xor a3, a3, s5",
    "xor a3, a3, t1",
    "sw a3, 4(a0)",
    "lw t1, 8(a0)",
    "xor a4, a4, s6",
    "xor a4, a4, t1",
    "sw a4, 8(a0)",
    "lw t1, 12(a0)",
    "xor a5, a5, s7",
    "xor a5, a5, t1",
    "sw a5, 12(a0)",
    "lw t1, 16(a0)",
    "xor a6, a6, s8",
    "xor a6, a6, t1",
    "sw a6, 16(a0)",
    "lw t1, 20(a0)",
    "xor a7, a7, s9",
    "xor a7, a7, t1",
    "sw a7, 20(a0)",
    "lw t1, 24(a0)",
    "xor s2, s2, s10",
    "xor s2, s2, t1",
    "sw s2, 24(a0)",
    "lw t1, 28(a0)",
    "xor s3, s3, s11",
    "xor s3, s3, t1",
    "sw s3, 28(a0)",
    "ret",
    ".option pop",
    r".size \name, .-\name",
    ".popsection",
    ".endm",
    "make_blake2s_block blake2s_u32_reduced_rounds_block, 0",
    "make_blake2s_block blake2s_u32_full_rounds_block, 1",
    ".purgem make_blake2s_block",
    iv = sym BLAKE2S_IV,
    tri_add = const MOP_TRI_ADD,
);

// Node core: Merkle node compression of the evaluator at
// `a0`. The state is the right child if `a1` is non-zero, else the left one, and the sibling is in
// the other half of the input buffer. Reads the state, the sibling and
// `BLAKE2S_NODE_EXTENDED_STATE`; writes only the 8-word state.
core::arch::global_asm!(
    ".macro make_blake2s_node name, full",
    r#".pushsection .text.\name,"ax",@progbits"#,
    r".globl \name",
    r".type \name,@function",
    ".p2align 2",
    r"\name:",
    ".option push",
    ".option arch, +zimop",
    "addi sp, sp, -32",
    "sw ra, 28(sp)",
    "sw gp, 24(sp)",
    "sw tp, 20(sp)",
    "sw s0, 16(sp)",
    "sw s1, 12(sp)",
    "sw a0, 8(sp)",
    "la t0, {node}",
    "lw a2, 0(t0)",
    "lw a3, 4(t0)",
    "lw a4, 8(t0)",
    "lw a5, 12(t0)",
    "lw a6, 16(t0)",
    "lw a7, 20(t0)",
    "lw s2, 24(t0)",
    "lw s3, 28(t0)",
    "lw s4, 32(t0)",
    "lw s5, 36(t0)",
    "lw s6, 40(t0)",
    "lw s7, 44(t0)",
    "lw s8, 48(t0)",
    "lw s9, 52(t0)",
    "lw s10, 56(t0)",
    "lw s11, 60(t0)",
    "bnez a1, 1f",
    "lw t0, 16(a0)",
    "lw t1, 20(a0)",
    "lw t2, 24(a0)",
    "lw t3, 28(a0)",
    "lw t4, 96(a0)",
    "lw t5, 100(a0)",
    "lw t6, 104(a0)",
    "lw ra, 108(a0)",
    "lw gp, 112(a0)",
    "lw tp, 116(a0)",
    "lw s0, 120(a0)",
    "lw s1, 124(a0)",
    "j 2f",
    "1:",
    "addi a0, a0, 64",
    "lw t0, 16(a0)",
    "lw t1, 20(a0)",
    "lw t2, 24(a0)",
    "lw t3, 28(a0)",
    "lw t4, -64(a0)",
    "lw t5, -60(a0)",
    "lw t6, -56(a0)",
    "lw ra, -52(a0)",
    "lw gp, -48(a0)",
    "lw tp, -44(a0)",
    "lw s0, -40(a0)",
    "lw s1, -36(a0)",
    "2:",
    blake2s_reduced_rounds!(),
    r".if \full",
    blake2s_last_three_rounds!(),
    ".endif",
    "lw ra, 28(sp)",
    "lw gp, 24(sp)",
    "lw tp, 20(sp)",
    "lw s0, 16(sp)",
    "lw s1, 12(sp)",
    "lw a0, 8(sp)",
    "addi sp, sp, 32",
    "la t0, {node}",
    "lw t1, 0(t0)",
    "xor a2, a2, s4",
    "xor a2, a2, t1",
    "sw a2, 0(a0)",
    "lw t1, 4(t0)",
    "xor a3, a3, s5",
    "xor a3, a3, t1",
    "sw a3, 4(a0)",
    "lw t1, 8(t0)",
    "xor a4, a4, s6",
    "xor a4, a4, t1",
    "sw a4, 8(a0)",
    "lw t1, 12(t0)",
    "xor a5, a5, s7",
    "xor a5, a5, t1",
    "sw a5, 12(a0)",
    "lw t1, 16(t0)",
    "xor a6, a6, s8",
    "xor a6, a6, t1",
    "sw a6, 16(a0)",
    "lw t1, 20(t0)",
    "xor a7, a7, s9",
    "xor a7, a7, t1",
    "sw a7, 20(a0)",
    "lw t1, 24(t0)",
    "xor s2, s2, s10",
    "xor s2, s2, t1",
    "sw s2, 24(a0)",
    "lw t1, 28(t0)",
    "xor s3, s3, s11",
    "xor s3, s3, t1",
    "sw s3, 28(a0)",
    "ret",
    ".option pop",
    r".size \name, .-\name",
    ".popsection",
    ".endm",
    "make_blake2s_node blake2s_u32_reduced_rounds_node, 0",
    "make_blake2s_node blake2s_u32_full_rounds_node, 1",
    ".purgem make_blake2s_node",
    node = sym BLAKE2S_NODE_EXTENDED_STATE,
    tri_add = const MOP_TRI_ADD,
);

#[inline(always)]
unsafe fn compress_block<const REDUCED_ROUNDS: bool>(
    chaining_value: &mut [u32; BLAKE2S_DIGEST_SIZE_U32_WORDS],
    block: *const u32,
    t: u32,
    last_round: bool,
) {
    #[cfg(feature = "verifier_stats")]
    common_constants::stats::GKR_VERIFY_STATS.with_borrow_mut(|s| s.blake2s_hashes += 1);

    core::arch::asm!(
        ".if {reduced}",
        "call blake2s_u32_reduced_rounds_block",
        ".else",
        "call blake2s_u32_full_rounds_block",
        ".endif",
        reduced = const REDUCED_ROUNDS as u8,
        in("a0") block,
        in("a1") chaining_value.as_mut_ptr(),
        in("a2") t,
        in("a3") 0xffffffff * last_round as u32,
        out("s2") _,
        out("s3") _,
        out("s4") _,
        out("s5") _,
        out("s6") _,
        out("s7") _,
        out("s8") _,
        out("s9") _,
        out("s10") _,
        out("s11") _,
        clobber_abi("C"),
    );
}

impl Blake2RoundFunctionEvaluator {
    pub const SUPPORT_SPEC_SINGLE_ROUND: bool = false;

    /// Same as `run_round_function_with_input::<true>`, but the chaining value is
    /// `chaining_value` instead of `self.state`, which is left untouched. `self.t` counts as usual.
    ///
    /// # Safety
    ///
    /// Same as `run_round_function_with_input`.
    #[inline(always)]
    pub unsafe fn run_round_function_with_input_and_chaining_value(
        &mut self,
        chaining_value: &mut [u32; BLAKE2S_DIGEST_SIZE_U32_WORDS],
        input_buffer: &AlignedArray64<u32, BLAKE2S_BLOCK_SIZE_U32_WORDS>,
        input_size_words: usize,
        last_round: bool,
    ) {
        self.t += (input_size_words * core::mem::size_of::<u32>()) as u32;
        compress_block::<true>(chaining_value, input_buffer.as_ptr(), self.t, last_round);
    }

    /// # Safety
    ///
    /// Not supported by this implementation (`SUPPORT_SPEC_SINGLE_ROUND` is `false`): it panics.
    #[unroll::unroll_for_loops]
    #[inline(always)]
    pub unsafe fn spec_run_single_round_into_destination<const REDUCED_ROUNDS: bool>(
        &mut self,
        _block_len: usize,
        _dst: *mut [u32; BLAKE2S_DIGEST_SIZE_U32_WORDS],
    ) {
        unreachable!("unsupported")
    }

    /// NOTE: caller must explicitly "reset" before using if use mode is not compression
    #[allow(invalid_value)]
    #[allow(clippy::new_without_default)]
    pub fn new() -> Self {
        Self {
            state: CONFIGURED_IV,
            input_buffer: AlignedArray64::from_value(0u32),
            t: 0,
        }
    }

    #[inline(always)]
    pub fn reset(&mut self) {
        unsafe {
            crate::spec_memcopy_u32_nonoverlapping(
                CONFIGURED_IV.as_ptr().cast::<u32>(),
                self.state.as_mut_ptr().cast::<u32>(),
                8,
            );
        }

        self.t = 0;
    }

    /// caller must fill the buffer (do not forget to zero-pad),
    /// and then specify the parameters of the input block
    ///
    /// # Safety
    ///
    /// `input_buffer` must hold the block, zero-padded past `input_size_words`, and
    /// `input_size_words` must not exceed `BLAKE2S_BLOCK_SIZE_U32_WORDS`.
    #[inline(always)]
    pub unsafe fn run_round_function_with_input<const REDUCED_ROUNDS: bool>(
        &mut self,
        input_buffer: &AlignedArray64<u32, BLAKE2S_BLOCK_SIZE_U32_WORDS>,
        input_size_words: usize,
        last_round: bool,
    ) {
        self.run_round_function_with_input_and_byte_len::<REDUCED_ROUNDS>(
            input_buffer,
            input_size_words * core::mem::size_of::<u32>(),
            last_round,
        );
    }

    /// # Safety
    ///
    /// `input_buffer` must hold the block, zero-padded past `input_size_bytes`, and
    /// `input_size_bytes` must not exceed `BLAKE2S_BLOCK_SIZE_BYTES`.
    #[inline(always)]
    pub unsafe fn run_round_function_with_input_and_byte_len<const REDUCED_ROUNDS: bool>(
        &mut self,
        input_buffer: &AlignedArray64<u32, BLAKE2S_BLOCK_SIZE_U32_WORDS>,
        input_size_bytes: usize,
        last_round: bool,
    ) {
        self.t += input_size_bytes as u32;
        compress_block::<REDUCED_ROUNDS>(
            &mut self.state,
            input_buffer.as_ptr(),
            self.t,
            last_round,
        );
    }

    /// # Safety
    ///
    /// `self.input_buffer` must hold the block, zero-padded past `input_size_words`, and
    /// `input_size_words` must not exceed `BLAKE2S_BLOCK_SIZE_U32_WORDS`.
    #[inline(always)]
    pub unsafe fn run_round_function<const REDUCED_ROUNDS: bool>(
        &mut self,
        input_size_words: usize,
        last_round: bool,
    ) {
        self.run_round_function_with_byte_len::<REDUCED_ROUNDS>(
            input_size_words * core::mem::size_of::<u32>(),
            last_round,
        );
    }

    /// # Safety
    ///
    /// `self.input_buffer` must hold the block, zero-padded past `input_size_bytes`, and
    /// `input_size_bytes` must not exceed `BLAKE2S_BLOCK_SIZE_BYTES`.
    #[inline(always)]
    pub unsafe fn run_round_function_with_byte_len<const REDUCED_ROUNDS: bool>(
        &mut self,
        input_size_bytes: usize,
        last_round: bool,
    ) {
        self.t += input_size_bytes as u32;
        let block = self.input_buffer.as_ptr();
        compress_block::<REDUCED_ROUNDS>(&mut self.state, block, self.t, last_round);
    }

    #[inline(always)]
    pub fn compress_two_to_one<const REDUCED_ROUNDS: bool>(
        _message_block: &[u32; BLAKE2S_BLOCK_SIZE_U32_WORDS],
        _dst: &mut [u32; BLAKE2S_DIGEST_SIZE_U32_WORDS],
    ) {
        panic!("Must not be used in conjunction with prover, please check the features across your build chain");
    }

    /// This function will use witness scratch of self as path witness input,
    /// and self-state as the hash input and destination. Trashes the input buffer
    #[inline(always)]
    pub fn compress_node<const REDUCED_ROUNDS: bool>(&mut self, is_right: bool) {
        #[cfg(feature = "verifier_stats")]
        common_constants::stats::GKR_VERIFY_STATS.with_borrow_mut(|s| s.blake2s_hashes += 1);

        // Both cores save the reserved registers they borrow. The call also
        // clobbers the lane registers s2..s11 in addition to the C ABI set.
        unsafe {
            core::arch::asm!(
                ".if {reduced}",
                "call blake2s_u32_reduced_rounds_node",
                ".else",
                "call blake2s_u32_full_rounds_node",
                ".endif",
                reduced = const REDUCED_ROUNDS as u8,
                in("a0") self as *mut Self,
                in("a1") is_right as u32,
                out("s2") _,
                out("s3") _,
                out("s4") _,
                out("s5") _,
                out("s6") _,
                out("s7") _,
                out("s8") _,
                out("s9") _,
                out("s10") _,
                out("s11") _,
                clobber_abi("C"),
            );
        }
    }

    // if "is right" then the hash contained in the state is "right node"
    #[inline(always)]
    pub fn get_merkle_path_proof_buffer(
        &mut self,
        is_right: bool,
    ) -> &mut [u32; BLAKE2S_DIGEST_SIZE_U32_WORDS] {
        // we use proper "half" of the internal input buffer and only copy over the state to the "other one"
        unsafe {
            let (l, r) = self.input_buffer.split_at_mut_unchecked(8);
            let l: &mut [u32; BLAKE2S_DIGEST_SIZE_U32_WORDS] = l.as_mut_array().unwrap_unchecked();
            let r: &mut [u32; BLAKE2S_DIGEST_SIZE_U32_WORDS] = r.as_mut_array().unwrap_unchecked();
            if is_right {
                l
            } else {
                r
            }
        }
    }
}
