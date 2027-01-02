#!/usr/bin/env bash
# Use the same source archive and native library as the pinned receipt control.
set -euo pipefail
umask 077
if [[ "$#" != 3 ]]; then
    echo "usage: bash $0 CORE_CHECKOUT HISTORICAL_NC4 NEW_OUTPUT_DIR" >&2
    exit 2
fi
tools=$(cd "$(dirname "$0")" && pwd)
wire=$(realpath -e "$2")
bash "$tools/check_core_receipt.sh" "$1" "$wire" "$3"
out=$(cd "$3" && pwd)

# Both policy functions and the three status bits come from the Core pin.
(
    cd "$out"
    {
        sed -n '/^    BLOCK_PODA_INDEXED  * = /,/^    BLOCK_PODA_UNCHECKED  * = /p' src/chain.h
        sed -n '/^enum class ProcessNEVMDataResult {$/,/^};$/p' src/validation.h
        sed -n '/^static bool CheckMissingPoDA(/,/^}$/p; /^static CCheckQueue<CBlobCheck> blobcheckqueue(/,/^}$/p' src/validation.cpp
    } > selected.inc
    echo 'cb95a8b12974943d6b7b9a60f1f985915987945045b89fb274fdd2fb1d946fc8  selected.inc' | sha256sum --check -
    {
        echo 'enum {'
        head -n3 selected.inc
        echo '};'
        tail -n+4 selected.inc
    } > presence_source.inc
    g++ -std=c++20 -O2 -ffunction-sections -fdata-sections -I. -Isrc -Isrc/secp256k1/include -Isrc/univalue/include \
        -c "$tools/check_core_presence.cpp"
    g++ -Wl,--gc-sections check_core_presence.o sha3.o rlp.o libsyscoin_native.a -ldl -lm -lpthread -o presence
    ./presence "$wire" > core-presence.txt
    test "$(wc -l < core-presence.txt)" = 224
)
cd "$tools/../lean"
lean -M 6300 -j1 -DwarningAsError=true --run "$tools/inspect_core_presence.lean" "$wire" > "$out/lean-presence.txt"
cmp "$out/core-presence.txt" "$out/lean-presence.txt"
echo 'PASS Core and Lean agree on 192 missing-data checks and 32 native payload checks'
