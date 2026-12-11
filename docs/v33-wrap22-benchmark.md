# Four-way packed V33 wrap for the private-payment benchmark

The full ten-round pessimistic verifier guest took 2,912,745 cycles on the captured four-payment compression proof. The 2²¹-row wrap produced two chunks and correctly rejected the run. This candidate selects the existing 2²²-row circuit and packs four logical columns into each physical column. The configuration retains the packed message length of 2²⁴ and a maximum base NTT domain of 2³². The 96 combined memory and witness columns occupy 24 physical columns. The ten setup columns occupy three.

The experimental flag `AB_V33_WRAP22_BENCH=1` selects this geometry at build time. Set `AB_V33_COMPACT64_BENCH=0` for Compact37 or `1` for Compact64. The 37-opening profile uses 25-byte outer Merkle digests. The 64-opening profile uses 32-byte digests and 19, 17, 12, 9 and 7 openings by round. Both use the same ten-round inner proof. The changed packing also changes GKR batching and lookup soundness accounting. Classical and post-quantum security qualification remains open.

## Rebuild the measured inputs

The source identities below let a reviewer recover the exact revisions used on the builder.

| Component | Git revision or SHA-256 |
| --- | --- |
| Regenerated ten-round recursion guest snapshot | `50f22972f3f9c46ae7715c344f4204f8dcec6de5` |
| Pessimistic ten-round final-wrap guest ELF | `5a3ba2f5ae20637e3868165273f76b6826ca415a8219d9e9137ac44aca485ca5` |
| CUDA CLIs and GPU reference tests | `d7275d15a9ff4148f4e7eeb765b052a5a5a37dbe` |
| Independent wrap22 setup and codec | `34d401b9feb11ffd7a3384229ae1c426cf50f2cd` |
| Split verifier generator overlay | `e4ae847b2aace4595d204a4858e2c2edaeb21c44` |

The CPU builder cross-compiled the Linux CLIs with CUDA 12.9.86 for SM 120. From the CUDA revision, build each profile in a fresh target directory. Follow the repository's [ten-round guest regeneration instructions](research/v33-inner-blake2s10.md) to rebuild the snapshot independently.

```bash
export AB_V33_WRAP22_BENCH=1 CUDAARCHS=120
unset AB_PESSIMISTIC_L1_WHIR_SCHEDULE
for compact in 0 1; do
  AB_V33_COMPACT64_BENCH="$compact" cargo build --locked --release -p cli --bin cli \
    --features gpu --target-dir "$BUILD_ROOT/wrap22-$compact"
done
```

For a retained compression proof, select the matching pessimistic ten-round FSV directory and use the CLI's `continue-proof --target l1 --backend gpu` command. Use `export-nevm-proof --wrap22-benchmark` for either profile and add `--compact64-benchmark` for Compact64. Supply the application, independent trusted parameters, expected statement and expected recursion to the exporter. The four-payment benchmark supplied the application as separate binary and text files.

Independently generate both verifier packages from the generator revision above in an environment with Forge 1.7.1 and solc 0.8.38. Fetch the split generator commit before running the script.

```bash
for profile in compact37_wrap22 compact64_wrap22; do
  tools/reproduce/generate-v33-split-verifier.sh "$profile" "$L1_WRAP_ELF" \
    5a3ba2f5ae20637e3868165273f76b6826ca415a8219d9e9137ac44aca485ca5 "$VERIFIERS"
done
```

The independent verifier requires the package digest through `V33_COMPACT37_WRAP22_VERIFIER_SHA256` or `V33_COMPACT64_WRAP22_VERIFIER_SHA256`, and the package directory through `V33_SPLIT_VERIFIERS`. Use the pinned offline harness, solc 0.8.28 and the target profile when calling `tools/reproduce/verify-v33-compact.py PROFILE PROOF EXPECTED_STATEMENT EXPECTED_RECURSION`.

## GPU checks

The RTX 5090 passed both differential tests for CUDA changes in this candidate. The first compares GKR packed claim interpolation with CPU results for 96 witness/memory and ten setup claims. The second compares CUDA commitment and query opening with the CPU reference for both four-way packed oracles.

```text
proth120::tests::claims::pr_merge_claims_matches_cpu
proth120::trace::sink_tests::packed::wrap22_packed_commit_and_open_match_reference
```


## Four-payment results on RTX 5090

An independent offline Osaka split verifier accepted all four exported proofs per profile against the expected payment statement and recursion identity. Each verifier rejected the other profile's proof, an incorrect statement, an incorrect recursion identity, a truncated proof and a proof with its last authentication-path byte changed. The gas figures cover the wrap call with the test registry callback.

| Profile | Calldata bytes | Offline wrap-call gas | CUDA CLI SHA-256 | Verifier package SHA-256 |
| --- | ---: | ---: | --- | --- |
| Compact37 wrap22 | 70,235 | 2,312,033 | `c81a1f8452a7d5105f3b0383329fe920adf935a8dfcd0b8a4ce14da2ec66a3d1` | `abbf16a94fa78c669f9746baca70fbda8426dd7a7e25aef827527da50b5f8a20` |
| Compact64 wrap22 | 118,642 | 3,283,239 | `ffcbf1bf342eaef943536ed9abaed2d5e75b1a9e866e196d349ab33b837cefcc` | `d222e6061557000e1734cc6fbd9bb0a3ba3e7d6047171e335aac4ff955b9bf8f` |

| Profile | Cold full proof | Warm second proof | Exported proof SHA-256 |
| --- | ---: | ---: | --- |
| Compact37 wrap22 | 46.23–49.08 s | 18.35 s | `880fda12fc547b93e40700b4be42a996a3b888dfc74840158894a8020d44cc1f` |
| Compact64 wrap22 | 48.68–51.52 s | 20.93 s | `ced878692baf58cfa2882da0cb9e41b70b3fdae7e24b6a81b89118ff21f1b881` |

Both profiles reached 22,184 MiB of sampled total device memory. Peak host RSS was approximately 46.3–46.5 GiB. These measurements describe the private testnet workload and the 21 GiB prover arena on the rented RTX 5090.

The benchmark used the public statement `b6a0e47cbd81124a86afa9b343b18a158e11c1c0a2c86a1def4cce1f67e1bab4`, independently derived recursion identity `229b945701ad493b3800991a19b732cc4f50b5e3eba46aaff90c1b92edd16662`, and trusted parameter file SHA-256 `6f60d8295e7c701828df9514dc8a673e8a27abd161a0231a6c7e59ff235e4893`. The private witness remains with the benchmark operator. Production deployment and release qualification are separate.

## Compact64 outer work comparison

To compare the measured 31-bit batching / 20-bit external-challenge profile against 32/21, select the following compile-time flags. The prover rejects the retune unless both the Compact64 and wrap22 flags are enabled.

```bash
export AB_V33_COMPACT64_BENCH=1 AB_V33_WRAP22_BENCH=1 AB_V33_POW32_21_BENCH=1
cargo build --locked --release -p cli --bin cli --features gpu --target-dir "$BUILD_ROOT/compact64_pow32_21_wrap22"
```

Use the original wrap22 ten-round guest ELF and the same independent payment trusted parameters. When running `export-nevm-proof`, pass `--compact64-benchmark --wrap22-benchmark --pow32-21-benchmark`. Generate and pin the new verifier package independently:

```bash
tools/reproduce/generate-v33-split-verifier.sh compact64_pow32_21_wrap22 "$L1_WRAP_ELF" \
  5a3ba2f5ae20637e3868165273f76b6826ca415a8219d9e9137ac44aca485ca5 "$VERIFIERS"
sha256sum "$VERIFIERS/compact64_pow32_21_wrap22/verifier.json"
```

Give the verifier callback the independently obtained package digest in `V33_COMPACT64_POW32_21_WRAP22_VERIFIER_SHA256`. The local two-profile benchmark runner selects `compact64_wrap22` as its control and `compact64_pow32_21_wrap22` as its candidate when both `AB_V33_WRAP22_BENCH` and `AB_V33_POW32_21_BENCH` are 1. Keep each package's pin, both expected public words and the input proof fixed across repeats.

Both nonces occupy eight bytes. The expected raw length for the published four-payment geometry remains 118,642 bytes. Acceptance under the historical verifier does not identify the stronger profile because both proof-of-work predicates are nested. Qualification requires the stronger package and its effective 32/21 work factors; record the accepted raw digest, gas and timings from the actual run.
