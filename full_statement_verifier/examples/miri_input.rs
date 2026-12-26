//! Verify the committed native Ext6 proof and record inner outputs for statement-only Miri.
//! Usage: miri_input OUTPUT
#[path = "../tests/common/miri_stream.rs"]
mod miri_stream;

use full_statement_verifier::host_utils::native_verify_unified_in_mode;
use full_statement_verifier::verifier_common::{
    self, prover::definitions::SoundnessMode, BlakeMode,
};
use miri_stream::{miri_mock, ERC20};

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    assert_eq!(args.len(), 1, "usage: miri_input OUTPUT");
    assert_eq!(verifier_common::BLAKE_MODE, BlakeMode::Software);
    let nds = proof_fixtures::native_erc20();
    let input = std::thread::Builder::new()
        .stack_size(1 << 27)
        .spawn(move || {
            let expected = native_verify_unified_in_mode(
                nds.clone(),
                false,
                SoundnessMode::EthproofsSoundnessCalc,
            )
            .expect("full statement verifier rejected input");
            assert_eq!(expected, ERC20);
            let (recorded_output, statement) = miri_mock::record(nds.iter().copied());
            assert_eq!(recorded_output, expected);
            assert_eq!(
                miri_mock::verify_mocked(statement.iter().copied()),
                expected
            );
            let input = miri_stream::encode(&expected, &statement);
            println!(
                "verified {} NDS words; recorded {} statement words; wrote {} bytes",
                nds.len(),
                statement.len(),
                input.len()
            );
            input
        })
        .unwrap()
        .join()
        .expect("native verification failed");
    // A rejected artifact never produces a static Miri input.
    std::fs::write(&args[0], input).unwrap();
}
