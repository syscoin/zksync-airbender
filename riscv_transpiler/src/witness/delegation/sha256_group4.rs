use super::*;
use common_constants::SHA256_GROUP4_CSR_REGISTER;

#[derive(Clone, Copy, Debug)]
pub struct Sha256Group4AbiDescription;

impl DelegationAbiDescription for Sha256Group4AbiDescription {
    const DELEGATION_TYPE: u16 = SHA256_GROUP4_CSR_REGISTER as u16;
    const BASE_REGISTER: usize = 10;
    const INDIRECT_READS_DESCRIPTION: &'static [Range<usize>; 32] = &[const { 0..0 }; 32];
    const INDIRECT_WRITES_DESCRIPTION: &'static [Range<usize>; 32] = &{
        let mut ranges = [const { 0..0 }; 32];
        ranges[10] = 0..8;
        ranges[11] = 8..24;
        ranges
    };
    const VARIABLE_OFFSETS_DESCRIPTION: &'static [u16] = &[];
}

pub type Sha256Group4DelegationWitness = DelegationWitness<3, 0, 24, 0>;
