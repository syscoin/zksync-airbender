#!/usr/bin/env bash
# Generate a level-9 Osaka split verifier independently of any batch proof.
set -euo pipefail
if [[ $# != 4 || ! $3 =~ ^[0-9a-f]{64}$ ]]; then
    echo 'usage: generate-v33-split-verifier.sh compact37|compact64|compact37_wrap22|compact64_wrap22|compact64_pow32_21_wrap22 L1_WRAP_ELF PINNED_ELF_SHA256 OUTPUT_ROOT' >&2
    exit 2
fi
unset AB_V33_WRAP22_BENCH AB_V33_POW32_21_BENCH
case $1 in
    compact37) export AB_V33_COMPACT64_BENCH=0 ;;
    compact64) export AB_V33_COMPACT64_BENCH=1 ;;
    compact37_wrap22) export AB_V33_COMPACT64_BENCH=0 AB_V33_WRAP22_BENCH=1 ;;
    compact64_wrap22) export AB_V33_COMPACT64_BENCH=1 AB_V33_WRAP22_BENCH=1 ;;
    compact64_pow32_21_wrap22) export AB_V33_COMPACT64_BENCH=1 AB_V33_WRAP22_BENCH=1 AB_V33_POW32_21_BENCH=1 ;;
    *) echo 'unknown outer profile' >&2; exit 2 ;;
esac
# The retained seven-round ELF has the correct descriptor and path for this
# circuit, so a valid file hash alone would let it be mislabeled as ten-round.
legacy_wrap_sha256=0ad3823312b006feccbf0f96de9a4facbc3efef6c283149901dba90574d7d1cc
if [[ $3 == "$legacy_wrap_sha256" ]]; then
    echo 'The pinned L1 wrap ELF is the retained seven-round guest. Regenerate the ten-round guest first.' >&2
    exit 2
fi
unset AB_PESSIMISTIC_L1_WHIR_SCHEDULE
root=$(cd -- "$(dirname -- "$0")/../.." && pwd)
split=e4ae847b2aace4595d204a4858e2c2edaeb21c44
revision=$(git -C "$root" rev-parse HEAD)
if [[ -n ${CARGO_TARGET_DIR:-} ]]; then
    export CARGO_TARGET_DIR="$CARGO_TARGET_DIR/$revision/$split/$1"
fi
git -C "$root" cat-file -e "$split^{commit}" || { echo "Fetch split generator $split first" >&2; exit 2; }
elf=$(realpath "$2")
mkdir -p -- "$4"
out=$(cd -- "$4" && pwd)
test ! -e "$out/$1"
stage=$(mktemp -d "$out/.generate-$1.XXXXXX")
trap 'rm -rf -- "$stage"' EXIT
mkdir -p "$stage/work" "$stage/project/src" "$stage/result"
cp -- "$elf" "$stage/wrap.elf"
printf '%s  %s\n' "$3" "$stage/wrap.elf" | shasum -a 256 -c -
git -C "$root" archive "$revision" | tar -x -C "$stage/work"
# The split generator predates Compact64. Its encoder and prover dependencies
# must retain the width and WHIR schedule from the selected candidate build.
git -C "$root" archive "$split" verifier_evm/src/generator verifier_evm/src/templates verifier_evm/src/lib.rs | tar -x -C "$stage/work"
if [[ $1 == compact64_pow32_21_wrap22 ]]; then
    # The pinned split generator originally baked one global challenge floor.
    (cd "$stage/work"; git apply tools/reproduce/compact-split/retuned-external-floor.patch)
fi
mkdir -p "$stage/work/verifier_evm/examples"
cp "$stage/work/tools/reproduce/compact-split/generate.rs" "$stage/work/verifier_evm/examples/v33_split.rs"
(
    cd "$stage/work"
    cargo run --locked --release -p verifier_evm --example v33_split -- "$stage/wrap.elf" "$stage/project/src"
)
solc=${V33_WRAP_SOLC:-0.8.38}
forge build --root "$stage/project" --offline --use "$solc" --evm-version osaka --via-ir --optimize --optimizer-runs 1
python3 - "$stage" "$revision" "$split" "$1" "$3" <<'PY'
import hashlib
import json
from pathlib import Path
import sys
stage = Path(sys.argv[1])
source, split, profile, elf_sha = sys.argv[2:]
artifact = json.loads((stage / 'project/out/GkrWhirVerifier.sol/GkrWhirVerifier.json').read_bytes())
manifest = json.loads((stage / 'project/src/setup.json').read_bytes())
geometry = (22, 2) if profile.endswith('_wrap22') else (21, 3)
if (manifest['trace_len_log2'], manifest['pack_log2']) != geometry:
    sys.exit("compiled trace or packing differs from requested profile")
if (manifest['outer_openings'], manifest['merkle_digest_bytes']) != {'compact37': (37, 25), 'compact64': (64, 32)}[profile.split('_')[0]]:
    sys.exit("compiled wrap profile differs from requested profile")
if profile == "compact64_pow32_21_wrap22" and (manifest["batching_pow_bits"], manifest["external_pow_bits"]) != (32, 21):
    sys.exit("compiled work factors differ from requested profile")
if artifact['metadata']['compiler']['version'].split('+')[0] != '0.8.38':
    sys.exit("expected solc 0.8.38")
harness = stage / 'work/tools/reproduce/compact-split/OfflineSplit.t.sol'
manifest.update(profile=profile, candidate_revision=source, split_revision=split, l1_wrap_elf_sha256=elf_sha,
                harness_sha256=hashlib.sha256(harness.read_bytes()).hexdigest(), wrap_creation=artifact['bytecode']['object'])
package = stage / 'result/verifier.json'
package.write_text(json.dumps(manifest, sort_keys=True, separators=(',', ':')) + '\n')
print(f"{profile} verifier.json SHA-256 {hashlib.sha256(package.read_bytes()).hexdigest()}")
PY
# An existing package belongs to its original qualification run.
python3 - "$stage/result" "$out/$1" <<'PY'
from pathlib import Path
import sys
src, dst = map(Path, sys.argv[1:])
src.rename(dst)
PY
