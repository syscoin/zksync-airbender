# L1 EVM wrap verifier

The L1 wrap uses Proth120 and Keccak256. `encoding::encode_single_tx` emits the
compressed GKR and WHIR proof streams consumed by the generated fallback. The
generator derives PoW difficulties from the circuit and prover config, including
the wrap's external floor, and pins the final PC, top bits, setup and registry.
The projects are `generated_contracts/pessimistic_conjecture/merged/` and
`generated_contracts/ethproofs_soundcalc/merged/`. Both share the contract,
calldata and control producers and use level-10 setup frontiers. The pessimistic
wrap has a 2^21 trace and a cap of 8. The Ethproofs wrap has a 2^22 trace and a
cap of 32. A successful verifier call reports the statement to the pinned
registry and returns the same 64 bytes. See the [L1 wrap README](generated_contracts/README.md)
for generation, deployment, file-backed proof submission and rejection controls.

## Offline zkSYS qualification

With Forge 1.9.0 and solc 0.8.38 installed, run the checked-in pessimistic
control with `cargo test --release -p verifier_evm --test syscoin_l1_qualification repository_pessimistic_control -- --ignored --exact`.
For a candidate, use the same command with `candidate_pessimistic_wrap`. Set
`SYSCOIN_L1_ARTIFACT`, `SYSCOIN_GUEST_BIN`, and `SYSCOIN_GUEST_TEXT` to absolute
paths. Supply `SYSCOIN_EXPECTED_PUBLIC_INPUT` from the settlement batch and
`SYSCOIN_EXPECTED_RECURSION_HASH` from the independently qualified program and
recursion schedule. Both are 32-byte hex words in the verifier's LE-register order.

For the fixed `RECURSION_UNROLLED_LAYERS=0` schedule, derive the expected
recursion hash before proving. Set the same guest paths and run
`cargo test --release -p prover_pipeline --lib l1_tests::derive_pessimistic_l1_hash_without_unrolled_prefix -- --ignored --exact --nocapture`.
This recomputes setup from the release guest and the pinned verifier programs.

Set `SYSCOIN_OSAKA_CALLDATA_HEX` to a new output path to encode the qualified
candidate for upstream commit `e4ae847b2aace4595d204a4858e2c2edaeb21c44`.
That verifier uses the same pessimistic proof and a level-9 setup frontier.
The repository control pins the regenerated fixture in that same layout.
To reproduce the original upstream wire hash, run `upstream_pessimistic_control`
with its original fixture at Syscoin Airbender revision
`2432ea32c399077ebcbc0b0fa07cccf3b206e733`; the two fixtures are not interchangeable.
Execute candidate bytes against the split verifier and receipt adapter for
Osaka qualification.

The test verifies the compression sidecar against the guest, checks both
authenticated words, and submits the full Proth120 calldata to the pinned EVM
verifier in a disposable Forge VM. The local registry checks the verifier
address and both words. Controls exercise a wrong statement, a wrong recursion
hash, a modified proof and a direct callback. The test uses the generated
Amsterdam code-size settings. NEVM deployment and settlement require separate
qualification on the selected fork.
