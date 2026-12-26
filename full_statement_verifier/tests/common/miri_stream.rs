// The native input producer and interpreted verifier share this byte format.
#![allow(dead_code)]

use full_statement_verifier::recursion_chain::RECURSION_CHAIN_REGISTER_WORDS;
pub mod miri_mock;

/// Output of a statement: registers 10-25, then the recursion chain state (registers 26-29).
pub type StatementOutput = ([u32; 16], [u32; RECURSION_CHAIN_REGISTER_WORDS]);
const OUTPUT_WORDS: usize = 16 + RECURSION_CHAIN_REGISTER_WORDS;

// Pin the public statement independently of the generated mock stream.
pub const ERC20: StatementOutput = (
    [
        0x4682db5b, 0x913b8960, 0xafff68f7, 0x1514219f, 0x1a0b3525, 0x575bd0c5, 0xd333d221,
        0x12360f5c, 0xc1eb09ff, 0x40969ee2, 0x3a395eaf, 0x875db87c, 0x42f8ea47, 0x36ff8861,
        0xf1e396fe, 0xe39e7ab5,
    ],
    [0, 2, 0, 0xe601_0363],
);

pub fn encode(expected: &StatementOutput, nds: &[u32]) -> Vec<u8> {
    let (registers, counters) = expected;
    let mut input = Vec::with_capacity(4 * (OUTPUT_WORDS + nds.len()));
    for word in registers.iter().chain(counters).chain(nds) {
        input.extend_from_slice(&word.to_le_bytes());
    }
    input
}

pub fn decode(input: &[u8]) -> (StatementOutput, impl Iterator<Item = u32> + '_) {
    let (bytes, remainder) = input.as_chunks::<4>();
    assert!(remainder.is_empty(), "partial input word");
    assert!(bytes.len() >= OUTPUT_WORDS, "missing output words");
    let mut words = bytes.iter().map(|b| u32::from_le_bytes(*b));
    let registers = core::array::from_fn(|_| words.next().unwrap());
    let counters = core::array::from_fn(|_| words.next().unwrap());
    ((registers, counters), words)
}
