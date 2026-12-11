#!/usr/bin/env bash
# Compare two isolated L1 wrap builds on the same GPU, using one compression proof.
set -euo pipefail
if [[ $# != 7 ]]; then
    echo 'usage: bench-v33-compact64.sh OUT_DIR GUEST_ELF COMPRESSION_PROOF TRUSTED_PARAMS EXPECTED_STATEMENT EXPECTED_RECURSION OUTER_VERIFIER' >&2
    exit 2
fi
root=$(cd -- "$(dirname -- "$0")/../.." && pwd)
out=$(realpath -m -- "$1")
elf=$(realpath -- "$2")
proof=$(realpath -- "$3")
trusted=$(realpath -- "$4")
statement=$5 recursion=$6
outer_verifier=$(realpath -e -- "$7")
[[ -f $outer_verifier && -x $outer_verifier ]] || { echo 'OUTER_VERIFIER must be an executable file' >&2; exit 2; }
for value in "$statement" "$recursion"; do
    [[ $value =~ ^(0x)?[[:xdigit:]]{64}$ ]] || { echo 'Need independently expected 32-byte statement and recursion' >&2; exit 2; }
done
for input in "$elf" "$proof" "$trusted"; do test -r "$input"; done
if ! command -v nvidia-smi >/dev/null || ! command -v cargo >/dev/null || ! command -v python3 >/dev/null; then
    echo 'Need a local CUDA GPU, nvidia-smi, Python 3 and the pinned Cargo toolchain.' >&2
    exit 2
fi
mkdir -- "$out"
cd "$root"
unset AB_PESSIMISTIC_L1_WHIR_SCHEDULE
export RUST_MIN_STACK=${RUST_MIN_STACK:-1073741824}
target_root=${CARGO_TARGET_DIR:-"$out/target"}
revision=$(git rev-parse HEAD)
mode=pessimistic-conjecture
memory_preset=${GPU_MEMORY_PRESET:-30gib}
sha256sum -- "$elf" "$proof" "$trusted" "$outer_verifier" > "$out/inputs.sha256"
printf '%s\n' "$revision" > "$out/source.sha"
nvidia-smi -L > "$out/hardware.txt"
gpu_uuid=$(nvidia-smi -i "${GPU_INDEX:-0}" --query-gpu=uuid --format=csv,noheader)
[[ $gpu_uuid =~ ^GPU-[0-9a-fA-F-]+$ ]] || { echo 'Expected one physical CUDA GPU' >&2; exit 2; }
export CUDA_VISIBLE_DEVICES="$gpu_uuid"
printf 'preset=%s\nmeasured_gpu=%s\n' "$memory_preset" "$gpu_uuid" >> "$out/hardware.txt"
case ${AB_V33_WRAP22_BENCH:-0} in
    0|1) export AB_V33_WRAP22_BENCH=${AB_V33_WRAP22_BENCH:-0} ;;
    *) echo 'AB_V33_WRAP22_BENCH must be 0 or 1' >&2; exit 2 ;;
esac
retune=${AB_V33_POW32_21_BENCH:-0}
case $retune in
    0) ;;
    1) [[ $AB_V33_WRAP22_BENCH == 1 ]] || { echo '32/21 requires wrap22' >&2; exit 2; } ;;
    *) echo 'AB_V33_POW32_21_BENCH must be 0 or 1' >&2; exit 2 ;;
esac
baseline=compact37
candidate=compact64
if [[ $retune == 1 ]]; then
    baseline=compact64
    candidate=compact64_pow32_21
fi
case ${COMPACT_BENCH_ORDER:-baseline-first} in
    baseline-first) runs=("$baseline" "$candidate") ;;
    candidate-first) runs=("$candidate" "$baseline") ;;
    *) echo 'COMPACT_BENCH_ORDER must be baseline-first or candidate-first' >&2; exit 2 ;;
esac
for profile in "${runs[@]}"; do
    export AB_V33_POW32_21_BENCH=0
    export AB_V33_COMPACT64_BENCH=0
    export_flags=()
    if [[ $profile != compact37 ]]; then
        export AB_V33_COMPACT64_BENCH=1
        export_flags+=(--compact64-benchmark)
        if [[ $profile == compact64_pow32_21 ]]; then
            export AB_V33_POW32_21_BENCH=1
            export_flags+=(--pow32-21-benchmark)
        fi
    fi
    if [[ $AB_V33_WRAP22_BENCH == 1 ]]; then
        profile=${profile}_wrap22
        export_flags+=(--wrap22-benchmark)
    fi
    dir="$out/$profile"
    mkdir -- "$dir"
    # Cargo can treat an older checkout's path dependency as fresh when the
    # absolute target is shared and source timestamps predate the cached build.
    target="$target_root/$revision/$profile"
    cargo build --locked --release -p cli --features gpu --target-dir "$target" > "$dir/build.log" 2>&1
    cli="$target/release/cli"
    sha256sum "$cli" > "$dir/cli.sha256"
    nvidia-smi -i "$gpu_uuid" --query-gpu=timestamp,index,uuid,memory.total,memory.used --format=csv,noheader,nounits -lms 50 > "$dir/vram.csv" &
    sampler=$!
    trap 'kill "$sampler" 2>/dev/null || true; wait "$sampler" 2>/dev/null || true' EXIT
    python3 - "$dir/time.json" "$cli" continue-proof --backend gpu --gpu-memory-preset "$memory_preset" \
        --proof "$proof" --elf "$elf" --target l1 --soundness-mode "$mode" --output-dir "$dir" --output-file l1.json \
        2>&1 <<'PY' | tee "$dir/prove.log"
import json
import resource
import subprocess
import sys
import time
from pathlib import Path

start = time.monotonic()
result = subprocess.run(sys.argv[2:], check=False)
elapsed = time.monotonic() - start
rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
Path(sys.argv[1]).write_text(json.dumps({
    'wall_seconds': elapsed,
    'host_max_rss_kib': rss,  # Linux CUDA benchmark runner.
    'exit_code': result.returncode,
}) + '\n')
raise SystemExit(result.returncode if result.returncode >= 0 else 128 - result.returncode)
PY
    kill "$sampler" 2>/dev/null || true
    wait "$sampler" 2>/dev/null || true
    trap - EXIT
    "$cli" export-nevm-proof --elf "$elf" --trusted-params "$trusted" --proof "$dir/l1.json" \
        --output "$dir/proof.bin" --expected-statement "$statement" --expected-recursion "$recursion" "${export_flags[@]}" \
        2>&1 | tee "$dir/export.log"
    # The export CLI verifies the inner proof, not the outer proof. Require an
    # independent offline verifier, bound to both expected public words.
    sha256sum -- "$dir/proof.bin" > "$dir/proof.sha256"
    sha256sum --check --status "$out/inputs.sha256"
    "$outer_verifier" "$profile" "$dir/proof.bin" "$statement" "$recursion" \
        2>&1 | tee "$dir/outer-verify.log"
    sha256sum --check --status "$dir/proof.sha256" "$out/inputs.sha256"
    bytes=$(wc -c < "$dir/proof.bin")
    awk -F, '{if ($5+0 > peak) peak=$5+0} END {if (!NR) exit 1; print "device_sample_peak_mib=" peak}' "$dir/vram.csv" > "$dir/summary.txt"
    printf 'outer_profile=%s\ninner_blake2s_rounds=10\nindependent_outer_verifier_exit=0\n' "$profile" >> "$dir/summary.txt"
    printf 'raw_proof_bytes=%s\nraw_headroom_to_128kib=%s\n' "$bytes" "$((131072-bytes))" >> "$dir/summary.txt"
    cat "$dir/summary.txt"
done
