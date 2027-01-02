# Counted native Ext6 on zkSYS

This branch builds the native unified verifier for a plain Ethproofs exit.
The prover executes the zkOS application, runs one unrolled recursion pass,
bridges to the unified machine and continues until one machine proof and one
delegation proof remain. No extra layer setting is required. The native proof
is incompatible with the Sec100 and EVM settlement artifacts.

The final verifier checks the NC1 counts in x29, including the last pair of
components. The limits are 4,095 component proofs and 10 programs including
the application. The recursion digest binds the program sequence.

## How to report v33 security

**The batch inputs are already committed.** The verifier's caller must match
the statement to those inputs. Replacing the original transaction list while
preserving its checked commitment requires matching that specific commitment.
Soundness must also rule out a false execution claim for the original transactions.

For the same batch, a prover can still vary the nonce, inspect the resulting
challenges and choose a result. The
[unified verifier](../verifier/src/generated/unified_reduced_machine/native140/whir.rs#L159-L171)
also reads intermediate commitments from the proof. Its 201 initial WHIR
openings check a separate claim from the shared memory check.

| Figure | Scope |
| --- | --- |
| [140.403488 modeled bits](../cs_formal_verification/syscoin/LOOKUP_BUDGET.md) | Scheduled algebraic subtotal at 4,095 components and ten programs with work credit. |
| [`q / 2^159`](../cs_formal_verification/syscoin/proofs/NativeSearchSelection.lean#L203) | Upper bound on selecting a false memory match for `q ≤ 2^64` modeled requests. Each trace must be fixed before the first answer for its key. |
| [`q / 2^140`](../cs_formal_verification/syscoin/proofs/NativeSearchWork.lean#L58) | Conditional bound on a wrong receipt. A [fixed 2⁻¹⁴⁰ bound](../cs_formal_verification/syscoin/proofs/NativeSearchAudit.lean#L60) also requires accounting for wrong acceptances beyond the allowance. |

In the uniform hash model, `q` counts all requests in the modeled streams,
including discarded attempts. At 2¹⁹ requests the memory bound is 2⁻¹⁴⁰.
The 19 work bits are already included.
The component limit cannot tell us how many attempts the prover made.

**Report 140 bits as the algebraic target.** `Sec152` describes individual
terms. 128 bits is a proposed classical system target. The production
security level remains open.
[Standard BLAKE2s-256 collision security](https://www.rfc-editor.org/rfc/rfc7693.html#section-4)
does not establish the cost of [matching a fixed commitment](https://csrc.nist.gov/projects/hash-functions)
or forging a receipt. The [Lean results](../cs_formal_verification/syscoin/README.md#what-a-prover-can-choose-by-searching-nonces)
still require production transcript and commitment binding, GKR and WHIR
event bounds, recursive execution and a bound on all remaining errors.
They establish no post-quantum rating.

## Build and check

Use the pinned Rust nightly. Regeneration rewrites the verifier catalogue
and the RISC-V binaries. Run it in a disposable checkout with rustfmt,
rust-src, llvm-tools-preview, cargo-binutils, shasum and Python 3.11 or
later. Skip this step to test the checked-in files directly.

```sh
export RUST_MIN_STACK=134217728
cargo test --locked --profile release-thin -p verifier_generator --test generate_verifiers -- native140_catalogue --exact
tools/gkr_verifier/dump_recursive_verifiers.sh
```

### Check the existing fixtures

The unified test checks the encoded length and native round trip. The
setup test checks the two pinned anchors. The NC4 digest below comes
from the separate exported artifact.

```sh
export RUST_MIN_STACK=134217728
cargo test --locked --profile release-thin -p verifier_generator --test link_native140
cargo test --locked --profile release-thin -p prover --test check_memory --test native_ext6
cargo test --locked --profile release-thin -p full_statement_verifier --features host_utils --test native_count --test nc1_prefix_splice --test unified
cargo test --locked --profile release-thin -p full_statement_verifier --features host_utils --lib native_sidecar::setup::pinned_setup_caps -- --exact
cargo test --locked --profile release-thin -p prover_pipeline --lib -- --test-threads=1
cargo build --locked --profile release-thin -p cli
```

### Produce a fresh export

Use the [native settlement procedure](../tools/cli/README.md#native-settlement)
to generate `proof.zlib` from the assigned witness and approved guest. The
LE32 test vector contains decoded proof words. It cannot replace the
compressed artifact. The example zkOS guest in this checkout has different
bytes from the fixture.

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

The pipeline suite checks the statement, recursion digest and counts of
the 320-transfer ERC-20 fixture in `fixtures/native/erc20_320.le32`.
Its 1,406,164 bytes are little-endian u32 words. The prior count is 52.
The final machine and delegation proofs bring the total to 54 components
and five programs, including the application. The corresponding NC4 file
is 1,272,278 bytes.

The following hashes identify this fixture. The statement and recursion
rows are the two 32-byte public outputs. All other rows are SHA-256 digests.

```text
app.bin     4db4cdfeb7ea2039bc687962bed9eb1e511d5baf14f5d4bd268e04b6e3375ae3
app.text    037ed107b3d5bf0102a1e3ee162d28adcdb94d11bb5cd3e3888257b05b917481
statement   5bdb824660893b91f768ffaf9f21141525350b1ac5d05b5721d233d35c0f3612
recursion   ff09ebc1e29e9640af5e393a7cb85d8747eaf8426188ff36fe96e3f1b57a9ee3
raw LE32    db83923d1011c2ed33ac5d75dde678899e0bcdbc493278efba0048e3e036ce94
NC4         889d31ae4e124deed1d80bb09963ee67e75d17a6f1255ad5f8aa172c06a9175b
```

## Historical measurements on one synthetic workload

The [FF09 ledger](../cs_formal_verification/syscoin/LOOKUP_BUDGET.md) compares
the earlier 1,024-component limit with the 4,095-component limit. At 4,095
components and ten programs, the scheduled algebraic terms give 140.403488
modeled bits. With lookup work credit removed they give 138.144399. WHIR
work and the shared 19-bit memory work credit remain fixed. See
[how to report v33 security](#how-to-report-v33-security) for the scope
of these figures.

Both runs below used one RTX 5090, the same 320-transfer witness, the
[34194ed6 guest](https://github.com/syscoin/zksync-os/commit/34194ed65f27c15beb460c536b4ee3474fdb641d)
and identical public outputs for the application. The recursion digests
differ. Each proof counted 54 components and five programs.

| Profile | First job | Two warm jobs | NC4 bytes | Warm Core median |
| --- | ---: | ---: | ---: | ---: |
| Earlier | 42.453 s | 23.499 s, 23.530 s | 1,272,861 | 4.119 ms |
| FF09 | 42.512 s | 23.610 s, 23.588 s | 1,272,278 | 4.113 ms |

The [six runs and binary digests](native_ext6_erc320.json) identify the
experimental builds. The earlier and FF09 source trees differ from their
respective verifier revisions in 18 and 11 paths. The measured builds share
the corresponding verifier schedules. Release binaries need a separate run.

GPU times include export. The first job starts the worker. The two warm
observations per profile do not establish a repeatable speed difference.
The separate Core measurements time the in-memory verifier call on Apple
Silicon with three sessions of 192 pairs after warmup. Neither test measures
settlement, capacity near the limit or throughput on a newer guest.

## Historical benchmark reference

The measurements below used an earlier verifier and the
[experimental fee schedule](https://github.com/syscoin/zksync-os/commit/8f5f6c7c011bba23bd87f27134dcf874cf36a748).
The prefix test keeps these historical counts and end parameters for
chain arithmetic. Use the fixture hashes above for current replay.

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
