#!/usr/bin/env bash
# Compare the linked receipt control from two independent local dependency builds.
# Keep the unmodified Core build as a separate control.
set -euo pipefail
umask 077
if [[ "$#" != 6 ]]; then
    echo "usage: bash $0 CORE BASE_CHECKOUT PR_CHECKOUT PR_COMMIT HISTORICAL_NC4 NEW_DIR" >&2
    exit 2
fi
tools=$(cd "$(dirname "$0")" && pwd)
export CARGO_NET_OFFLINE=true
core=$(realpath -e "$1")
baseline=$(realpath -e "$2")
proposed=$(realpath -e "$3")
proposal=$4
wire=$(realpath -e "$5")
mkdir -m 700 -- "$6"
out=$(realpath -e "$6")
pin=e39610a689442d72f86576f8684bf3753fe11019
rev=6d0deb02a6d31c14c78779d4f00be7480ecb1747
[[ "$proposal" =~ ^[a-f0-9]{40}$ ]]
[[ "$(git -C "$proposed" rev-parse "$proposal^{commit}")" == "$proposal" ]]
[[ "$(git -C "$baseline" rev-parse "$pin:full_statement_verifier")" == "$(git -C "$proposed" rev-parse "$proposal:full_statement_verifier")" ]]
cd "$out"
bash "$tools/check_core_receipt.sh" "$core" "$wire" "$out/original"

# Use one source path so file!() and Rust locations have identical path
# bytes. Each build gets a fresh target directory and an archived source.
for side in release candidate; do
    src=$baseline
    ref=$pin
    if [[ "$side" == candidate ]]; then src=$proposed; ref=$proposal; fi
    mkdir "$side" airbender
    git -C "$src" archive "$ref" | tar -C airbender -xf -
    git -C "$core" archive "$rev" src/native | tar -xf -
    python3 -IB - "$pin" <<'PY'
from pathlib import Path
import sys
pin = sys.argv[1]
url = "https://github.com/syscoin/zksync-airbender.git"
root = Path("src/native")
manifest = root / "Cargo.toml"
lock = root / "Cargo.lock"
a = f'git = "{url}", rev = "{pin}"'
b = f'source = "git+{url}?rev={pin}#{pin}"\n'
if manifest.read_text().count(a) != 1 or lock.read_text().count(b) != 9:
    raise ValueError("unexpected Core dependency manifest")
manifest.write_text(manifest.read_text().replace(a, 'path = "../../airbender/full_statement_verifier"'))
lock.write_text(lock.read_text().replace(b, ''))
PY
    (cd src/native && cargo tree --locked --offline -e features > "$out/$side/tree")
    sh src/native/build.sh "$out/$side" x86_64-pc-linux-gnu
    g++ -Wl,--gc-sections "$out"/original/{check_core_receipt,sha3,rlp}.o "$side/libsyscoin_native.a" -ldl -lm -lpthread -o "$side/control"
    "$side/control" "$wire"
    mv airbender src "$side/"
done
cmp release/tree candidate/tree
sha256sum {original,release,candidate}/control
python3 -IB "$tools/check_core_images.py" "$out"
