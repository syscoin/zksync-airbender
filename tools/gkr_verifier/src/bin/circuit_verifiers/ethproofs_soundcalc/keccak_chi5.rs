#![no_std]
#![no_main]
// SYSCOIN: The standalone proof uses Ext4. Native recursion has its own Ext6 verifier.
#[allow(unused_variables)] // Generated fold0 code has unused parameters and roots.
#[path = "../../../../../../verifier/src/generated/keccak_chi5/ethproofs_soundcalc/mod.rs"]
mod generated_gkr;

include!("../../../common.rs");
