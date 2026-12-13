#[path = "../../../verifier/src/generated/common_native140/mod.rs"]
pub mod common;
pub mod constants {
    include!(concat!(env!("OUT_DIR"), "/constants.rs"));
}
#[allow(unused_braces, unexpected_cfgs)]
pub mod gkr {
    include!(concat!(env!("OUT_DIR"), "/gkr.rs"));
}
// TokenStream emits consecutive independent checks on one line.
#[allow(unexpected_cfgs, clippy::possible_missing_else)]
pub mod whir {
    include!(concat!(env!("OUT_DIR"), "/whir.rs"));
}

use verifier_common::errors::ErrorCreator;
use verifier_common::field::baby_bear::{base::BabyBearField, ext6::BabyBearExt6};
use verifier_common::non_determinism_source::NonDeterminismSource;
use verifier_common::GKRExternalChallenges;

pub fn verify<I: NonDeterminismSource<BabyBearField>, E: ErrorCreator>(
    external: &GKRExternalChallenges<BabyBearField, BabyBearExt6>,
    source: &mut I,
) -> Result<constants::ConcreteVerifierOutput, E::Error> {
    verifier_common::verify_impl::<
        I,
        E,
        BabyBearField,
        BabyBearExt6,
        { constants::INIT_AND_TEARDOWN_SETS },
        { constants::EXTERNAL_CHALLENGES_FLATTENED_SIZE },
        { constants::CAP_SIZE },
        { constants::NUM_MEMORY_COMMITS },
        { constants::NUM_WITNESS_COMMITS },
        { constants::NUM_SETUP_COMMITS },
        { constants::PADDING_WORDS },
        { constants::CLAIM_POINT_CAPACITY },
        { constants::GKR_ADDRS },
        gkr::VerifierImplementation,
    >(external, source)
}
