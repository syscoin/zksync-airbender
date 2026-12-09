# Experimental V33 SHA-256 round circuit

This is a standalone circuit synthesis candidate. It does not add a new native
verifier call, enable a guest feature, or alter any existing setup or pinned
verifier. **Do not use it as a released prover.**

## Provenance and ABI

Syscoin's historical V31/V7 Airbender prototype implemented `0x7cb` at
`ac4f91d70bcadd20ee8e709d8493c85968897225`. The V31 release selected the
portable path instead (Syscoin Server #305), and the released V32 worker did not
admit the CSR. V33's native SHRINCS cache (zkOS #19) is not a circuit delegation.

The V33 candidate ports the V7 SHA-256 round relation, not the V7 generated
quotient, ROM, CUDA or verification artifacts. Its exact ABI is:

- `0x7d0` is the experimental SHA-256 round CSR. The V7 number `0x7cb`
  remains exclusively V33 KeccakSpecial5. Stock V33 rejects `0x7d0`;
  this circuit definition does not change the admitted registry.
- `x10` points to eight read/write working-state words in RAM, with **32-byte
  alignment** (the V7 prototype required only 4-byte alignment);
- `x11` points to one 4-byte-aligned schedule word in RAM, outside that state;
- `x12` is the numeric round constant. The fixed, proved application selects
  the round constants and expands the schedule; the circuit does not authenticate
  the round index on its own;
- one call computes one standard SHA-256 round. Padding, the message schedule,
  and compression feed-forward are guest code. No EVM SHA-256 rule changes.

This uses V33's regular 4 MiB ROM boundary, not the V7 2 MiB boundary. The
alignment guarantee prevents the state range wrapping or crossing a 32-byte
block. A bounded 27-bit block-number comparison checks non-aliasing without a
field-wrap ambiguity. Padding rows require zero writes.

## Local verification

```sh
cargo test --locked -p cs --features experimental_sha256_round,debug_evaluate_witness sha256_round --lib
```

At the V33 Airbender #18 base `ad7bdc95a9f3fd752a22a9ed73a2a23f26338e31`, this
compiles the standalone BabyBear GKR circuit and constructs its witness graph.
The test checks output and padding constraints against the reference transition,
and RAM-floor and non-overlap requirements using synthetic rows. The candidate
geometry uses a 2^20 row domain, 67 memory columns and 308 witness columns. This
is circuit synthesis and debug constraint evidence, not a runtime or proof
receipt and not a performance measurement.

## Integration and adoption gate

1. Wire and cross-check the direct interpreter, JIT, replayer, and witness trace
   writers against the same ABI. Refuse unsupported machines and keep the
   existing decoder and CSR set untouched in release builds.
2. Generate matched CPU/CUDA setup and witness artifacts and register the new
   circuit identity in the corresponding statement/recursion verifiers. No
   changes to the currently qualified guest, worker or verifier pins.
3. Run the same archived 5757 signed frame witnesses with stock, optimized
   portable, and delegated SHRINCS. Check all output registers and acceptance,
   fee/resource metering and non-signature behavior. Measure CSR rows as well
   as guest cycles, CPU/GPU proving time and memory, including singleton and
   full batches. The round circuit needs 64 requests per compression; ignoring
   proving overhead or reusing V7's cycle weights would not establish a win.
4. Qualify fresh pinned guest/worker/verifier artifacts and a matching private
   settlement before any public registration or deployment. Prefer the portable
   candidate if delegation does not win on real proving workloads.
