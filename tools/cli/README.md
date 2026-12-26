# CLI Tool

The [counted native Ext6 profile](../../docs/native_ext6.md) uses
`--target recursion-unified` and `--soundness-mode ethproofs-soundcalc`.
Both are defaults. The prover runs one unrolled pass, bridges to the unified
machine and recurses until one machine proof and one delegation proof remain.

Some legacy choices still appear in `--help`. This profile rejects other
targets, other soundness modes and `--zk-compression-exit`. It writes the
completed proof without a base checkpoint. The old staged proving and L1
wrap examples do not apply.

## Build

Build for CPU from the repository root with the pinned Rust toolchain.

```bash
cargo build --locked --profile release-thin -p cli --features embedded_fsv
```

For CUDA, build with `--features gpu,embedded_fsv` instead. A GPU build
defaults to the GPU backend and also accepts `--backend cpu`. Allow for a
30 GiB device arena plus context and driver memory. The GPU build offers
`--gpu-memory-preset auto` (default) or `30gib` for proving.

With `embedded_fsv`, the CLI uses the compiled verifier programs and ignores
`FSV_DIR`. Without it, the CLI loads them from `FSV_DIR` or the build
checkout's `tools/gkr_verifier/full_statement_verifiers`.

## Run, prove and verify

This example uses the checked-in Fibonacci program without external input.
Use a matching `--bin` and `--text` pair or supply `--elf` in their place.
With `--bin app.bin` alone, the CLI reads the sibling `app.text` file.

```bash
set -e
export RUST_MIN_STACK=134217728
cli=target/release-thin/cli
app=examples/basic_fibonacci
mkdir -p output
"$cli" run --bin "$app/app.bin" --text "$app/app.text" --expected-results 144
"$cli" trusted-params --bin "$app/app.bin" --text "$app/app.text" \
  --backend cpu --nevm-recursion-hash --output output/trusted.json
"$cli" prove --bin "$app/app.bin" --text "$app/app.text" \
  --backend cpu --output-dir output --output-file proof.zlib
"$cli" verify --bin "$app/app.bin" --text "$app/app.text" \
  --proof output/proof.zlib --trusted-params output/trusted.json
```

When you omit `--trusted-params`, `verify` recomputes the trusted parameters
from the program and verifier guests. Only use a parameter file you trust.
The command `"$cli" l1-chain-hashes --bin "$app/app.bin" --json` reports
one native recursion identity under `chain_hashes["1"]`. For a program with
input, see the [hashed Fibonacci example](../../docs/end_to_end.md).

## Native settlement

Use the deployment's approved guest directory (`GUEST`), trusted parameters
file (`TRUSTED`) and recursion digest (`APPROVED_RECURSION`).
Set `cli` to the approved executable and `OUT` to a new output directory.
Use the assigned input JSON (`WITNESS`), its batch number (`BATCH_ID`) and
the independently derived settlement digest (`BATCH_STATEMENT`). Both
digests are 32-byte hex strings.

```bash
set -eu
backend=cpu
mkdir "$OUT"
"$cli" check-native-profile --backend "$backend" \
  --trusted-params "$TRUSTED" --expected-recursion "$APPROVED_RECURSION"
"$cli" prove --bin "$GUEST/app.bin" --text "$GUEST/app.text" \
  --backend "$backend" --batch-id "$BATCH_ID" \
  --input-type prover-input-json --input-file "$WITNESS" \
  --output-dir "$OUT" --output-file proof.zlib
"$cli" export-native-proof --bin "$GUEST/app.bin" --text "$GUEST/app.text" \
  --proof "$OUT/proof.zlib" --trusted-params "$TRUSTED" \
  --expected-recursion "$APPROVED_RECURSION" --expected-statement "$BATCH_STATEMENT" \
  --output "$OUT/proof.nc4"
```

Set `backend=gpu` for GPU proving. The preflight checks the recursion identity
and compiled backend support. Export verifies the proof, statement and
recursion identity and writes a new NC4 sidecar. Keep the schema 6 proof
artifact for verification or re-export. The `.zlib` suffix selects compressed
JSON. The sidecar has a separate binary encoding.

## Prove batch

`prove-batch` reuses one prover session for the same guest. Repeat
`--input-file` once per input, choosing `--input-type hex` (default) or
`prover-input-json` for the whole batch. Input JSON contains `prover_input`,
a base64 string encoding little-endian u32 words. File mode writes
`proof_0.json`, `proof_1.json`, … and `batch_summary.json` under `--output-dir`.

For a local picker, use `prove-batch --stream --input-type prover-input-json`
with the same guest and prover options. Send one JSON line such as
`[21,"/path/to/job"]` on stdin for each claimed batch. The directory must
contain the pinned `witness.json`. Wait for the exact stdout line
`proof-ready 21` after `proof.zlib` is written, then verify and export the
artifact before sending another request. Other lines are progress messages.
IDs may have gaps. Closing stdin finishes the scan. A failed request ends
the process. Only pass directories controlled by the local worker.
