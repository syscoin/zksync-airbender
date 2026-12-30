#!/usr/bin/env python3
"""Check the offline Era 03ddca08 deployment pins against the FF09 model and guest."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import runpy


ROOT = Path(__file__).resolve().parent
SCRIPT = "l1-contracts/deploy-scripts/ctm"
PROFILE = "tools/zksync-os-genesis-gen/qualification/5757-v33.2.json"
CONFIG = f"{SCRIPT}/SyscoinDeploymentConfig.sol"
DIRECT = f"{SCRIPT}/SyscoinDirect5757.sol"
PINS = {
    PROFILE: "79281bff35295dfa26212cb7c4e5eff2f7d39fde8b8ae73235737a2e6e6e5296",
    CONFIG: "88d19444e485cada925ffa35927643c0c2c1d0c13f5730fc1048b96cfa0c1c40",
    DIRECT: "857f9b9140256d2da0a54fce2444adb8c7fe26418a133791db3c27b3ca029366",
}


def require(ok, label):
    if not ok:
        raise ValueError(label)


def declared(source, pattern):
    found = re.findall(pattern + r"0x([0-9a-f]{64})\b", source)
    require(len(found) == 1, f"expected one literal for {pattern}")
    return found[0]


def check(era, guest):
    data = {}
    for path, expected in PINS.items():
        blob = (era / path).read_bytes()
        require(sha256(blob).hexdigest() == expected, f"wrong Era source {path}")
        data[path] = blob

    config = data[CONFIG].decode()
    require(f'PROFILE_PATH = "../{PROFILE}"' in config, "wrong qualification path")
    digest = declared(config, r"ZKSYS_PROFILE_SHA256 = ")
    require(digest == sha256(data[PROFILE]).hexdigest(), "wrong qualification digest")
    profile = json.loads(data[PROFILE])
    checks = runpy.run_path(str(ROOT / "check.py"))
    checks["read_guest"](guest)
    expected = {
        "protocol": "0.33.2",
        "edge_chain_id": 5757,
        "settlement_chain_id": 57,
        "execution_version": 5,
        "da_commitment_scheme": 5,
        "unrolled_prefix": 1,
        "airbender": "e39610a689442d72f86576f8684bf3753fe11019",
        "os": "fe795895f441db4df8fa77307a090a09e8cb2951",
        "sysgeth": "e0c5eb3adcc0f66334bf8226d4622fb4053586be",
        "guest_bin_sha256": checks["GUEST"]["app.bin"],
        "guest_text_sha256": checks["GUEST"]["app.text"],
        "native_proof_precompile": f"0x{0x67:040x}",
    }
    # Read the constants that the Lean runtime and verification-key theorems consume.
    for field, module, pattern in [
        ("recursion_hash", "GuestKeccak", r"def key : Hash :=\s+let v := be 32 "),
        ("verification_key_hash", "NativeFinalizedSelectors", r"def expectedVK : Buf :=\s+be 32 "),
        ("adapter_runtime_keccak256", "NativeFinalizedRead", r"def runtimeDigest : Buf :=\s+word "),
    ]:
        text = (ROOT / "proofs" / f"{module}.lean").read_text()
        expected[field] = "0x" + declared(text, pattern)

    for field, value in expected.items():
        require(profile[field] == value, f"qualification mismatch for {field}")
    print(f"PASS {len(expected)} release fields, profile SHA-256 {digest}, guest binary and text")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("era", type=Path)
    parser.add_argument("guest", type=Path)
    args = parser.parse_args()
    check(args.era, args.guest)
