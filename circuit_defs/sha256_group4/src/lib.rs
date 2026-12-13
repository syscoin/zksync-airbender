//! Standalone four-round SHA-256 delegation. The release machine does not register it.
use cs::cs::circuit_trait::Circuit;
use cs::gkr_circuits::delegation::sha256_group4::*;
use cs::tables::{TableDriver, TableType};
use cs::witness_placer::scalar_witness_type_set::ScalarWitnessTypeSet;
use prover::field::{baby_bear::base::BabyBearField, PrimeField};
use prover::gkr::witness_gen::column_major_proxy::ColumnMajorWitnessProxy;
pub use prover::tracers::oracles::transpiler_oracles::delegation::Sha256Group4DelegationOracle;

#[cfg(feature = "component-proof-test")]
pub mod verifier;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct Sha256Group4DelegationCircuit;

impl<F: PrimeField> circuit_common::DelegationCircuit<F> for Sha256Group4DelegationCircuit {
    const DELEGATION_TYPE_ID: u16 = common_constants::SHA256_GROUP4_CSR_REGISTER as u16;
    const TRACE_LEN_LOG2: u32 = 20;

    fn circuit_fn<CS: Circuit<F>>(cs: &mut CS) {
        define_sha256_group4(cs);
    }
    fn table_addition_fn<CS: Circuit<F>>(cs: &mut CS) {
        add_sha256_group4_tables(cs);
    }
    fn table_driver_fn(driver: &mut TableDriver<F>) {
        for table in [TableType::Xor, TableType::And] {
            driver.materialize_table::<3>(table);
        }
    }
}

mod sealed {
    use super::*;
    use cs::witness_placer::*;
    use prover::gkr::witness_gen::witness_proxy::*;
    include!(concat!(env!("OUT_DIR"), "/witness.rs"));
}

pub fn witness_eval_fn(
    proxy: &mut ColumnMajorWitnessProxy<'_, Sha256Group4DelegationOracle<'_>, BabyBearField>,
) {
    sealed::evaluate_witness_fn::<ScalarWitnessTypeSet<BabyBearField, true>, _>(proxy);
}
