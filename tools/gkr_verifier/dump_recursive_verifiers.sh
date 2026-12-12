#!/usr/bin/env bash
# Run from the workspace root with the generated native catalogue, nightly rust-src,
# llvm-tools, cargo-binutils, Python 3.11+ and the locked dependencies cached.
set -euo pipefail
if (( $# )); then echo "Usage: $0" >&2; exit 2; fi
export RUSTUP_TOOLCHAIN=nightly-2026-08-09
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$(cd "$(dirname "$0")"/../.. && pwd)/target/nc1-guests}"
cd "$(dirname "$0")"
out=full_statement_verifiers/ethproofs_soundcalc
mkdir -p "$out"
(
    # The base verifier must fit its ROM. Bound memcpy expansion on this target.
    export CARGO_PROFILE_RELEASE_OPT_LEVEL=s
    CARGO_ENCODED_RUSTFLAGS=$(python3 - <<'PY'
import tomllib
flags = tomllib.load(open(".cargo/config.toml", "rb"))["build"]["rustflags"]
flags[flags.index("force-frame-pointers")] = "force-frame-pointers=no"
print(chr(31).join(flags + ["-C", "llvm-args=-max-store-memcpy=8"]))
PY
)
    export CARGO_ENCODED_RUSTFLAGS
    name=fsv_unrolled_base_layer_sec_152
    cargo build --release --locked -Z panic-immediate-abort -Z build-std=core,alloc \
        --no-default-features --features blake2_with_compression --bin "${name}_ethproofs_soundcalc"
    host=$(rustc -vV | awk '/host:/{print $2}')
    "$(rustc --print sysroot)/lib/rustlib/$host/bin/llvm-objcopy" -R .comment \
        "$CARGO_TARGET_DIR/riscv32i-unknown-none-elf/release/${name}_ethproofs_soundcalc" \
        "$out/${name}_blake2_with_compression.elf"
)
build_recursion() {
    local name="fsv_${1}_recursion_layer_sec_152"
    ./dump_bin.sh --warnings --variant caches --blake "${2}blake2_with_compression" "${name}_ethproofs_soundcalc"
    mv "$out/$name.elf" "$out/${name}_blake2_with_compression.elf"
}
build_recursion unrolled ""
build_recursion unified verifier_common/
shasum -a 256 "$out"/fsv_*_layer_sec_152_blake2_with_compression.elf
