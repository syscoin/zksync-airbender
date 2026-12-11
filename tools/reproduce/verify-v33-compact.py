#!/usr/bin/env python3
"""Run a pinned, profile-specific split verifier against raw calldata in Forge's local Osaka EVM."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

PROFILES = {"legacy37": (7, 37, 25), "compact37": (10, 37, 25), "compact64": (10, 64, 32)}
PROFILES.update(compact37_wrap22=PROFILES["compact37"], compact64_wrap22=PROFILES["compact64"])
PROFILES["compact64_pow32_21_wrap22"] = PROFILES["compact64"]
SPLIT_REVISION = "e4ae847b2aace4595d204a4858e2c2edaeb21c44"


def main():
    if len(sys.argv) != 5 or sys.argv[1] not in PROFILES:
        raise ValueError("usage: verify-v33-compact.py PROFILE PROOF_BIN EXPECTED_STATEMENT EXPECTED_RECURSION")
    profile, proof, statement, recursion = sys.argv[1:]
    if not all(re.fullmatch(r"(?:0x)?[0-9a-fA-F]{64}", word) for word in (statement, recursion)):
        raise ValueError("expected two independent 32-byte words")
    raw = (Path(os.environ["V33_SPLIT_VERIFIERS"]) / profile / "verifier.json").read_bytes()
    pin = os.environ[f"V33_{profile.upper()}_VERIFIER_SHA256"]
    if hashlib.sha256(raw).hexdigest() != pin:
        raise ValueError("split verifier package differs from independent SHA-256 pin")
    manifest = json.loads(raw)
    if (manifest["profile"] != profile or manifest["split_revision"] != SPLIT_REVISION
            or (manifest["inner_blake2s_rounds"], manifest["outer_openings"],
                manifest["merkle_digest_bytes"]) != PROFILES[profile]):
        raise ValueError("split verifier package has the wrong profile")
    if profile.endswith("_wrap22") and (manifest["trace_len_log2"], manifest["pack_log2"]) != (22, 2):
        raise ValueError("split verifier package has the wrong wrap geometry")
    if profile == "compact64_pow32_21_wrap22" and (manifest["batching_pow_bits"], manifest["external_pow_bits"]) != (32, 21):
        raise ValueError("split verifier package has the wrong work factors")
    if profile == "compact64_wrap22" and (
        manifest.get("batching_pow_bits", 31), manifest.get("external_pow_bits", 20)
    ) != (31, 20):
        raise ValueError("historical Compact64 work factors differ from 31/20")
    default_harness = Path(__file__).resolve().parent / "compact-split" / "OfflineSplit.t.sol"
    harness = Path(os.environ.get("V33_SPLIT_HARNESS", default_harness)).read_bytes()
    if hashlib.sha256(harness).hexdigest() != manifest["harness_sha256"]:
        raise ValueError("offline verifier harness differs from package pin")

    with tempfile.TemporaryDirectory(prefix="v33-offline-evm-") as tmp:
        root = Path(tmp)
        (root / "test").mkdir()
        (root / "inputs").mkdir()
        (root / "test" / "OfflineSplit.t.sol").write_bytes(harness)
        (root / "inputs" / "verifier.json").write_bytes(raw)
        shutil.copyfile(proof, root / "inputs" / "proof.bin")
        (root / "foundry.toml").write_text(
            '[profile.default]\nevm_version="cancun"\nhardfork="osaka"\n'
            'fs_permissions=[{access="read",path="./inputs"}]\n'
        )
        env = {k: v for k, v in os.environ.items() if not k.startswith(("FOUNDRY_", "DAPP_"))}
        env["V33_EXPECTED_STATEMENT"] = "0x" + statement.removeprefix("0x")
        env["V33_EXPECTED_RECURSION"] = "0x" + recursion.removeprefix("0x")
        result = subprocess.run(
            ["forge", "test", "--root", str(root), "--offline", "--use",
             os.environ.get("V33_HARNESS_SOLC", "0.8.28"), "--match-contract", "^OfflineSplit$",
             "--match-test", r"^test_offline_split_proof\(\)$", "--json"],
            cwd=root, env=env, stdout=subprocess.PIPE, text=True,
        )
        if not result.stdout.strip():
            raise ValueError("Forge returned no verification result")
        suites = json.loads(result.stdout)
        tests = [test for suite in suites.values() for name, test in suite["test_results"].items()
                 if name == "test_offline_split_proof()"]
        if len(tests) != 1:
            raise ValueError("Forge did not report exactly one offline verification test")
        test = tests[0]
        if result.returncode == 1 and test["status"] == "Failure" and test.get("reason") in {
            "V33 proof rejected", "V33 public words rejected"
        }:
            print(test["reason"], file=sys.stderr)
            return 1
        if result.returncode != 0 or test["status"] != "Success":
            raise ValueError(f"offline verifier execution failed: {test.get('reason')}")
        print(f"{profile} accepted statement {statement} and recursion {recursion} using verifier SHA-256 {pin}")


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, KeyError, TypeError, AttributeError) as error:
        print(f"offline verifier setup or execution failed: {error}", file=sys.stderr)
        sys.exit(2)
