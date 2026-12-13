# Counted native Ext6 on zkSYS

This branch builds the native unified verifier for a plain Ethproofs exit.
The prover executes the zkOS application, runs one unrolled recursion pass,
bridges to the unified machine and continues until one machine proof and one
delegation proof remain. No extra layer setting is required. The native proof
is incompatible with the Sec100 and EVM settlement artifacts.

The final verifier checks the NC1 counts in x29, including the last pair of
components. The limits are 1,024 component proofs and 10 programs including
the application. The recursion digest binds the program sequence. A caller
must also match the output statement to independently committed batch inputs.
Sec152 names the per-term parameter target. The accounting for individual
arguments does not establish a security level for the entire protocol.

## Build and check

Use the pinned Rust nightly. Rebuilding the checked-in RISC-V guests also
requires rust-src, llvm-tools-preview, cargo-binutils and Python 3.11 or later.

```sh
export RUST_MIN_STACK=134217728
cargo test --locked --profile release-thin -p verifier_generator --test generate_verifiers -- native140_catalogue --exact
tools/gkr_verifier/dump_recursive_verifiers.sh
cargo test --locked --profile release-thin -p verifier_generator --test link_native140
cargo test --locked --profile release-thin -p prover --test check_memory --test native_ext6
cargo test --locked --profile release-thin -p full_statement_verifier --test native_count --test nc1_prefix_splice
cargo test --locked --profile release-thin -p prover_pipeline --lib -- --test-threads=1
cargo build --locked --profile release-thin -p cli
```

For a portable CUDA worker, add `--features gpu,embedded_fsv` to the CLI
build. Both builds use the same counted profile. Derive trusted parameters
locally for the intended application before verifying proofs.

```sh
cli=target/release-thin/cli
"$cli" trusted-params --backend cpu --bin app.bin --text app.text \
    --nevm-recursion-hash --output trusted.json
"$cli" check-native-profile --backend cpu --trusted-params trusted.json \
    --expected-recursion "$APPROVED_RECURSION"
"$cli" export-native-proof --proof proof.zlib --bin app.bin --text app.text \
    --trusted-params trusted.json --expected-recursion "$APPROVED_RECURSION" \
    --expected-statement "$BATCH_STATEMENT" --output proof.nc4
```

Before proving, compare the approved recursion identity with the one derived
from the trusted parameters and the compiled guests. Export verifies the NC1
artifact and both independent digests before writing the NC4 sidecar. Core
decodes it in the native verifier and recovers the statement. The worker
and publisher hash the complete file. Upgrade all four together and re-export
any pending development artifacts from the original proofs.

NC4 starts with `4e 43 0c 04` and a little-endian u32 giving the retained
word stream length in bytes. Each full group of 32 words has a two-bit tag
in a leading tag array, low bits first. The modes are raw, 31-bit packed,
nonzero bitmap and all zero. Partial groups stay raw. The file, retained
stream and reconstructed proof are each limited to 2 MiB.

The encoder checks every omitted word during verifier replay. The reader
reconstructs a final Ext6 coefficient from the current sumcheck claim when
the weight is nonzero. It obtains upper siblings for two exact setup caps
from 4 MiB of built-in anchors and 4 MiB of shared derived nodes. Paths use
the ordinary BLAKE2s checks. Neither operation changes the transcript, NC1
counts, query schedule or receipt key. The anchors are generated from the
two setup trees as described in `native_sidecar/setup.rs` and checked against
the pinned cap digests.

The pipeline suite replays the raw 3,840-transfer proof from
`fixtures/native/erc20_3840.le32` and checks the statement, recursion digest
and counts. Its 1,403,572 bytes exclude the separate statement. The fixture
uses the [experimental fee schedule](https://github.com/syscoin/zksync-os/commit/8f5f6c7c011bba23bd87f27134dcf874cf36a748).
The application embeds build paths. Compare both image hashes below before
using a rebuilt guest with this proof.

## Benchmark reference

These are single RTX 5090 measurements with synthetic signed ERC-20 transfers
on the 5757 guest and experimental fee accounting. The one-pass build cut
later unified recursion from 74.873 s to 39.005 s on the larger input.
The two-stage cost of the extra pass and bridge increased by 11.257 s.
The 3,840 transfers used 424,185 accounted bytes and 136,380 serialized
pubdata bytes. The native computation limit stopped the next block.

| Transfers | Direct bridge | One pass | Components | Programs | Raw native bytes |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 320 | 39.335 s | 39.830 s | 92 | 6 | 1,403,796 |
| 3,840 | 331.273 s | 306.798 s | 735 | 8 | 1,403,572 |

Times cover proving stages only. Counts and lengths are for the one-pass run.
Lengths use little-endian u32 words. The CLI proof container and a PoDA
transaction have different encodings. The measured application had the
following SHA-256 pins and recursion identity.

```text
app.bin     1d34c5f055c544f60de59e9c19d4fd8543a67fd371a36ca2bdcc050a9e6b4120
app.text    9742b1d203da538f14d46ef9dcc1d3258e89f1dcd33ba2e66b67fe28792e479a
recursion   a196a2e7fa56dd0f91c98effca10f43a08c8e30c3823f02983763345726c3ecd
```
