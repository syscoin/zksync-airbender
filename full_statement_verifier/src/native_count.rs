//! Counted native recursion (NC1). Only verifier outputs use this encoding. The base application
//! and the x10–x25 public statement / chain digest keep their existing ABI.
use crate::recursion_chain::ChainMilestones;

const V1: u32 = 0xe601_0000;
pub const MAX_COMPONENTS: u32 = (1 << 12) - 1;
pub const MAX_PROGRAMS: u32 = 10;

#[derive(Debug, Default)]
pub struct Count(u32);

impl Count {
    // Each nonempty verification loop consumes one circuit proof per iteration.
    // A unified machine already includes its initialization/teardown rows.
    #[inline(always)]
    pub fn add(&mut self, n: u32) {
        assert!(n <= MAX_COMPONENTS - self.0);
        self.0 += n;
    }

    /// The chain counts each verifier, including repeated programs, but omits the application.
    pub fn programs(state: [u32; 4]) -> u32 {
        let milestones = ChainMilestones::from_register_value(state[3]).unwrap();
        let mut n = 1 + milestones.num_proofs();
        for &repeat in &state[..3] {
            assert!(repeat <= MAX_PROGRAMS - n);
            n += repeat;
        }
        n
    }

    /// Decode an NC1 word only. The original recursion-chain parser still checks
    /// transitions, counter consistency, and the caller checks the preimage digest.
    pub fn decode(mut state: [u32; 4]) -> ([u32; 4], u32) {
        let word = state[3];
        assert_eq!(word & 0xffff_0000, V1);
        state[3] &= 15;
        let n = (word >> 4) & 0xfff;
        assert!(n >= Self::programs(state) && n <= MAX_COMPONENTS);
        (state, n)
    }

    pub fn inherit(&mut self, state: [u32; 4]) -> [u32; 4] {
        let (parsed, previous) = Self::decode(state);
        self.add(previous);
        parsed
    }

    /// Called after checking the current program, also on the final CPU verifier.
    pub fn finish(self, mut state: [u32; 4]) -> [u32; 4] {
        assert!(self.0 >= Self::programs(state));
        state[3] |= V1 | (self.0 << 4);
        state
    }
}
