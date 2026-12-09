//! Offline, full EVM qualification of the pessimistic L1 wrap for an independently expected statement.
mod common;

use prover::definitions::SoundnessMode;
use prover_pipeline::{
    verify_artifact_with_trusted_params_in_mode, ProgramSource, ProofArtifact, ProofTarget,
};
use std::{env, fs, io::Write, path::Path, process::Command};

const MODE: SoundnessMode = SoundnessMode::PessimisticConjecture;

fn qualify(artifact_path: &Path, source: ProgramSource, expected: &[u8; 64]) -> Vec<u8> {
    let artifact: ProofArtifact = if artifact_path.extension().is_some_and(|ext| ext == "zlib") {
        proof_fixtures::read_file(artifact_path)
    } else {
        serde_json::from_reader(fs::File::open(artifact_path).expect("open proof artifact"))
            .expect("decode prover CLI JSON artifact")
    };
    assert_eq!(artifact.target, ProofTarget::L1, "expected an L1 artifact");
    let authenticated = verify_artifact_with_trusted_params_in_mode(&artifact, &source, MODE, None)
        .expect("compression sidecar and recursion chain must verify for the supplied guest");
    let mark: Vec<_> = authenticated
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect();
    assert_eq!(
        mark.as_slice(),
        expected,
        "guest output or recursion hash mismatch"
    );

    let bundle = artifact.l1.expect("L1 artifact must contain a wrap proof");
    let circuit = common::load_circuit(MODE);
    let config = common::prover_config(MODE);
    let encode = |format| {
        verifier_evm::encoding::encode_single_tx(
            &circuit,
            &bundle.proof,
            &bundle.operation_mode,
            &config,
            &format,
        )
        .bytes
    };

    // Preserve the generated project's relative fixture paths in a disposable directory.
    let scratch = tempfile::tempdir().unwrap();
    let project = scratch.path().join(common::contract_path(MODE, "merged"));
    let data = scratch.path().join(common::data_path(MODE, ""));
    fs::create_dir_all(project.join("src")).unwrap();
    fs::create_dir_all(project.join("test")).unwrap();
    fs::create_dir_all(&data).unwrap();
    for file in [
        "foundry.toml",
        "src/GkrWhirVerifier.sol",
        "test/MergedBase.sol",
    ] {
        fs::copy(
            common::contract_path(MODE, "merged").join(file),
            project.join(file),
        )
        .unwrap();
    }
    fs::copy(
        "tests/forge/StatementBoundControl.t.sol",
        project.join("test/StatementBoundControl.t.sol"),
    )
    .unwrap();
    fs::write(
        data.join(common::CALLDATA),
        hex::encode(encode(common::format_params(MODE))),
    )
    .unwrap();
    fs::write(data.join(common::VERIFIED_MARK), hex::encode(expected)).unwrap();

    let output = Command::new("forge")
        .args([
            "test",
            "--jobs",
            "1",
            "--offline",
            "--json",
            "--match-contract",
            "StatementBoundControl",
        ])
        .current_dir(project)
        .output()
        .expect("Forge must be installed");
    assert!(
        output.status.success(),
        "Forge failed:\n{}\n{}",
        String::from_utf8_lossy(&output.stderr),
        String::from_utf8_lossy(&output.stdout)
    );
    let suites: serde_json::Value =
        serde_json::from_slice(&output.stdout).expect("Forge test results");
    let results = suites["test/StatementBoundControl.t.sol:StatementBoundControl"]["test_results"]
        .as_object()
        .expect("qualification suite did not run");
    assert_eq!(results.len(), 5, "expected positive and negative controls");
    assert!(
        results.values().all(|test| test["status"] == "Success"),
        "incomplete EVM qualification"
    );
    // The pinned Osaka verifier externalizes the same pessimistic setup at a level-9 frontier.
    encode(verifier_evm::encoding::FormatParams {
        setup_frontier_level: 9,
    })
}

#[test]
#[ignore = "requires Forge 1.9.0, solc 0.8.38 and CPU setup generation"]
fn repository_pessimistic_control() {
    use sha3::{Digest, Keccak256};
    let mark = fs::read_to_string(common::data_path(MODE, common::VERIFIED_MARK)).unwrap();
    let expected = hex::decode(mark.trim()).unwrap().try_into().unwrap();
    let osaka = qualify(
        &proof_fixtures::chain_artifact(MODE.file_suffix(), "l1"),
        ProgramSource::legacy_binaries_from_bin("../examples/basic_fibonacci/app.bin"),
        &expected,
    );
    // Pin the checked-in replacement fixture in the upstream Osaka wire layout.
    // The pre-rebuild control and its original fixture are preserved at 2432ea32.
    assert_eq!(
        hex::encode(Keccak256::digest(osaka)),
        "f59b20c7fbf95bb22873e8c69e2fbebd7fe5deea9c98bf2c0f08fc5f967b1e42"
    );
}

#[test]
#[ignore = "requires the operator's independently derived expected statement and release guest"]
fn candidate_pessimistic_wrap() {
    let required = |key| env::var(key).unwrap_or_else(|_| panic!("missing {key}"));
    let expected_word = |key| -> [u8; 32] {
        let encoded = required(key);
        hex::decode(encoded.strip_prefix("0x").unwrap_or(&encoded))
            .expect("expected hex word")
            .try_into()
            .expect("expected exactly 32 bytes")
    };
    let mut mark = [0; 64];
    mark[..32].copy_from_slice(&expected_word("SYSCOIN_EXPECTED_PUBLIC_INPUT"));
    mark[32..].copy_from_slice(&expected_word("SYSCOIN_EXPECTED_RECURSION_HASH"));
    let osaka = qualify(
        Path::new(&required("SYSCOIN_L1_ARTIFACT")),
        ProgramSource::legacy_binaries(
            required("SYSCOIN_GUEST_BIN"),
            required("SYSCOIN_GUEST_TEXT"),
        ),
        &mark,
    );
    if let Some(output) = env::var_os("SYSCOIN_OSAKA_CALLDATA_HEX") {
        fs::File::create_new(output)
            .expect("create new Osaka calldata file")
            .write_all(hex::encode(osaka).as_bytes())
            .expect("write Osaka calldata");
    }
}
