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
        0x4f831a74, 0xd9503828, 0x2f83b972, 0x60b09ccc, 0xe4f4892a, 0xb311d74f, 0x3ef3a555,
        0xabbe5993, 0xe7a296a1, 0x0fdd56fa, 0xff8ec991, 0x3af410ca, 0x0ce3c808, 0x29f02338,
        0x45337683, 0xcd3e6c72,
    ],
    [0, 5, 0, 0xe601_2df3],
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
