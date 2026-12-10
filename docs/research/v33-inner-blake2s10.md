# V33 full-round inner BLAKE2s candidate

This draft stacks on the V33 WHIR repair. It selects ten rounds at build
time for the **inner proof protocol**. It is not a deployment change, a
proof-supplied switch, or a change to the 5757 execution guest. PoDA blob IDs
already use ten rounds. The outer Proth120/L1 commitment and transcript
remain Keccak-256; their artifacts still need to be regenerated because the
inner verifier binaries and the recursion identity change.

The same round count applies to CPU and CUDA Merkle leaves and parents,
Fiat–Shamir commitments, challenge draws and PoW. It also applies to native
and RV32 verification, including batched Merkle openings and the compressed
verifier's aligned transcript commits. The latter use the ten-round
state-based special-opcode implementation rather than the fixed seven-round
assembly helper. Off-chain proof envelopes and trusted parameters explicitly
identify the round count; the verifier compares it with its own build. A
missing field denotes the legacy seven-round profile. That check does not
replace cryptographic verification or make a proof-supplied tag authoritative.

## Qualification before this can be used

Do not use the existing checked-in seven-round setup caps, ELF files, proof
fixtures, verifier artifacts, or trusted parameters with this draft. They
are references for the baseline, not ten-round artifacts. In an isolated
candidate checkout with the repository toolchains and enough RAM:

1. Regenerate delegation setup caps, per-circuit verifier sources and RV32
   guests with `./recreate_verifiers.sh` then
   `./tools/reproduce/reproduce.sh --skip-generate-verifiers`. Keep the
   resulting guest/setup digests separate from the seven-round deployment.
2. Regenerate the circuit, base, recursion, compression and L1 fixture chains
   in both supported soundness modes; see [the fixture procedure](../../fixtures/README.md).
   Do not resume higher layers from a seven-round checkpoint. Export a fresh
   L1 setup frontier and rebuild the Solidity verification artifacts with the
   existing Keccak outer protocol. Do not repin or register a release verifier
   until both profiles reject each other's artifacts and proof data, including
   when the outer envelope is re-labeled.
3. On the same CUDA host and V33 replay inputs, verify CPU/CUDA digest and
   transcript parity, run full proofs through the private NEVM verifier, and
   compare baseline and candidate median/p95 by stage, peak memory, proof
   bytes and delegation chunk counts. Hold the commitment/query geometry and
   batch size fixed. Include a workload just above the first Blake delegation
   domain boundary. A delegated compression adds three active rows; that is
   not a prediction of total proving time.

This restores the specified compression rounds without changing WHIR soundness
parameters or making a new security-bit claim.
