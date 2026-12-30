#!/usr/bin/env bash
# Run on a Linux x86-64 test host with the pinned Core toolchain and offline dependencies.
# The control uses the native library built by Core, including its own Cargo.lock.
set -euo pipefail
umask 077

if [[ "$#" != 3 ]]; then
    echo "usage: bash $0 CORE_CHECKOUT HISTORICAL_NC4 NEW_OUTPUT_DIR" >&2
    exit 2
fi
tools=$(cd "$(dirname "$0")" && pwd)
rev=6d0deb02a6d31c14c78779d4f00be7480ecb1747
core=$(cd "$1" && pwd)
wire=$(realpath -e "$2")
mkdir -m 700 -- "$3"
out=$(cd "$3" && pwd)
cd "$out"
[[ "$(uname -sm)" == 'Linux x86_64' ]]
[[ "$(git -C "$core" rev-parse "$rev:src/native")" == bc42235aa718b347bd400c2a89eceb3f4060c8cc ]]
printf '%s  %s\n' 889d31ae4e124deed1d80bb09963ee67e75d17a6f1255ad5f8aa172c06a9175b "$wire" | sha256sum --check -
git -C "$core" archive "$rev" src | tar -xf -
export CARGO_NET_OFFLINE=true
sh src/native/build.sh "$out" x86_64-pc-linux-gnu

# Compile the actual validation functor and version-hash codec without linking
# the node or using a local replacement for the verifier or Keccak.
sed -n '/^bool IsValidNEVMVersionHash(/,/^}/p; /^bool DecodeNEVMVersionHash(/,/^}/p; /^std::vector<uint8_t> EncodeNEVMVersionHash(/,/^}/p' src/primitives/transaction.cpp > receipt_source.inc
sed -n '/^class CBlobCheck$/,/^};$/p' src/validation.cpp >> receipt_source.inc
echo '00e9d002581fe828651c4368a0a6deb6f79d4c2ddc437028026ba1005feda14f  receipt_source.inc' | sha256sum --check -
g++ -std=c++20 -O2 -ffunction-sections -fdata-sections -I. -Isrc -Isrc/secp256k1/include -Isrc/univalue/include \
    -c "$tools/check_core_receipt.cpp" src/nevm/sha3.cpp src/nevm/rlp.cpp
g++ -Wl,--gc-sections check_core_receipt.o sha3.o rlp.o libsyscoin_native.a -ldl -lm -lpthread -o control
./control "$wire"
