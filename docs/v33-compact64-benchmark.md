# V33 Compact64 benchmark, not a release profile

The experiment compares the existing compact V33 wrapper to 64 openings on the
same ten-round BLAKE2s compression proof. Both builds use the inner profile from
[PR #20](https://github.com/syscoin/zksync-airbender/pull/20). The experiment changes only the outer schedule and the Keccak Merkle
commitment width in the opt-in build. It does not change the trace, packing, LDE
sizes, folds, or count of OOD samples. No checked-in proof, settlement contract,
deployed verifier, server pin, or default build is switched.

| Outer setting | Compact64 |
|--|--|
| Queries | 19, 17, 12, 9, 7 |
| Query work (bits) | 32, 31, 32, 32, 32 |
| Work per fold substep (bits) | 29, 30, 29, 27, 29 |
| OOD work (bits) | 23, 21, 18, 19 |
| Column batching / external work (bits) | 31 / 20 |
| Trace log / packing log / folds | 21 / 3 / 1, 4, 4, 4, 5 |
| Merkle digest | full Keccak-256, 32 bytes |

The lower-cost 64-opening research schedule projects 109,933 raw bytes in the
level-9 split encoding, not signed transaction size. Its nominal nonce work is
about 6.99× baseline; that ratio does not apply to the rest of proving. The
conditional finite-size ledger is not an end-to-end 100-bit guarantee. In
particular, the joint GKR/WHIR, Fiat–Shamir, hash binding and inner recursion
analysis must be completed before selecting release parameters.

## Measure without broadcasting

On one dedicated CUDA host, use an actual representative compression proof,
its guest and trusted parameters, and independently expected statement and
recursion words. Provide an output directory that does not already exist:

```bash
bash tools/reproduce/bench-v33-compact64.sh \
  /absolute/path/compact-bench guest.elf compression.json trusted.json \
  "$EXPECTED_STATEMENT" "$EXPECTED_RECURSION" /absolute/path/offline-outer-verifier
```

The script isolates the outer wrap and compares `compact37` and `compact64`
using the same independently verified ten-round compression proof, ten-round trusted
parameters, toolchain, GPU and memory preset (`30gib` by
default). Set `GPU_MEMORY_PRESET=auto` to measure the default allocation, and
repeat on the actual card class under consideration. `GPU_INDEX` selects the
physical card (default `0`); the same UUID is used for both runs. It records peak sampled
device usage (all GPU processes, not allocator high-water), wall time, host
RSS, raw proof bytes and the exact input and binary hashes. Compare both cold
and warm runs, set `COMPACT_BENCH_ORDER=candidate-first` on a repeat, and record
peak arena allocation separately where available. The script does not sign or
broadcast any transaction. Check the final signed envelope, EVM gas and genuine
5757-to-57 settlement separately on a disposable, pinned Liberty-enabled node.

Manual builds use `AB_V33_COMPACT64_BENCH=1` at compile time. Do not set
`AB_PESSIMISTIC_L1_WHIR_SCHEDULE` in such runs. The opt-in build accepts only the
compact outer mode and must never be published as the default prover image.
The independent verifier adapter must select regenerated artifacts for the same
ten-round inner identity and the requested outer profile. The seven-round 5757
verification artifacts cannot qualify either build. Follow the
[inner regeneration procedure](research/v33-inner-blake2s10.md) before measuring.
Its export command explicitly requires `--compact64-benchmark`.
Proofs and setup commitments from the old digest width cannot be reused as
Compact64 L1 artifacts; the input compression proof can be shared.

## Independent Osaka verifier

The split implementation is pinned at `e4ae847b2aace4595d204a4858e2c2edaeb21c44`.
The generator uses that implementation with this checkout's encoder, query schedule and
Merkle digest width. It recomputes the level-9 setup frontier, cap and final PC from the
independently hashed, regenerated ten-round **L1 recursion verifier ELF**. The application
guest and a proof artifact are distinct inputs. Generating the setup commitments requires
a high-memory proving host. Install the repository toolchain, Forge and local solc versions
0.8.38 (wrap) and 0.8.28 (offline harness), then generate both profiles.

```bash
git fetch origin e4ae847b2aace4595d204a4858e2c2edaeb21c44
for profile in compact37 compact64; do
  tools/reproduce/generate-v33-split-verifier.sh "$profile" "$L1_WRAP_ELF" "$L1_WRAP_ELF_SHA256" "$VERIFIERS"
done
```

Transfer the packages to the benchmark host and supply the two SHA-256 identities recorded
by the independent generation run. The callback creates a local Osaka EVM, deploys each
package's setup and verifier, and requires both the registry callback and the return data
to match the supplied 32-byte words. Set `V33_WRAP_SOLC` and `V33_HARNESS_SOLC` if using
compiler paths. The package binds the offline harness source digest. A runner copying the
callback into an isolated directory must set `V33_SPLIT_HARNESS` to the original
`compact-split/OfflineSplit.t.sol`. Exit status 0 means the proof and both public words
matched, 1 means the verifier rejected the proof or the verified public words differed,
and 2 means the setup, build or EVM execution failed.

```bash
export V33_SPLIT_VERIFIERS="$VERIFIERS"
export V33_COMPACT37_VERIFIER_SHA256="$PINNED_COMPACT37_SHA256"
export V33_COMPACT64_VERIFIER_SHA256="$PINNED_COMPACT64_SHA256"
tools/reproduce/bench-v33-compact64.sh "$OUT_DIR" "$APP_ELF" "$COMPRESSION_PROOF" "$TRUSTED_PARAMS" \
  "$EXPECTED_STATEMENT" "$EXPECTED_RECURSION" "$PWD/tools/reproduce/verify-v33-compact.py"
```
