# Building reproducible verifiers

The verifier guest binaries under `tools/gkr_verifier` (`fsv_*` full-statement verifiers
and the per-circuit profiled verifiers) are committed and must be byte-identical whoever
rebuilds them. Run, from any directory:

```shell
./tools/reproduce/reproduce.sh
```

It first regenerates the guest sources for both soundness modes (`pessimistic_conjecture`
and `ethproofs_soundcalc`): the delegation circuits' setup parameters
(`circuit_defs/setups/generated/delegation_parameters_<mode>.rs`, via the `setups` crate's
`generate_delegation_circuits_artifacts` test) and every circuit's verifier
(`verifier/src/generated/<circuit>/<mode>/`, via the `verifier_generator` crate's
`generate_verifiers` test). Then it builds the binaries: the full-statement verifiers of both
modes (`full_statement_verifiers/pessimistic_conjecture/` and `full_statement_verifiers/ethproofs_soundcalc/`, the set
`verifier_common::fsv_binaries::FSV_REGISTRY` names) and the per-circuit verifiers.
`--skip-generate-verifiers` keeps the circuit verifiers already in the tree; `build.sh` passes it
because `recreate_verifiers.sh` has just regenerated them. `--skip-circuit-verifiers` builds
only the full-statement verifiers; `--only-circuit-verifiers` builds only the per-circuit
verifiers, from the generated sources already in the tree. CI checks the two sets in separate
jobs. `build.sh` passes its arguments on to the script.

Cargo binary targets end in `_pessimistic_conjecture` or `_ethproofs_soundcalc`.
The dump scripts remove the mode suffix from the ELF filename because the
containing directory already identifies the mode.

The build uses the native toolchain pinned by `tools/gkr_verifier/rust-toolchain.toml` (rustup
installs it on first use, including the `rust-src` / `llvm-tools` components and the
`riscv32i-unknown-none-elf` target) plus `cargo-binutils` for `cargo objcopy`:

```shell
cargo install cargo-binutils --version '=0.4.0'
```

No Docker or emulation is needed. The build is made host- and path-independent by:

- `rustc_wrapper.sh`, which pins cargo's `-C metadata` for guest units. cargo derives that
  hash from the absolute path of the `../../*` path dependencies and from the host triple
  (through build-script and proc-macro units); it ends up in every mangled symbol name, and
  symbol order decides the placement of functions and anonymous constants in the image,
  so without the pin the ROM bytes differed between hosts and checkouts.
- `dump_bin.sh`, which remaps the checkout root, the toolchain sysroot and the cargo
  registry to fixed prefixes in DWARF and strips the `.comment` section (rustc/LLD build
  strings, which differ between the dist toolchains of different hosts) from the `.elf`.

After the script finishes, `git status` must be clean for an already-committed commit;
`git diff --stat tools/gkr_verifier verifier/src/generated circuit_defs/setups/generated` shows
what a source change moved.

## Compact64 comparison

The isolated benchmark requires an independent **offline** outer verification
adapter in addition to the CUDA prover and exporter:

```sh
bash tools/reproduce/bench-v33-compact64.sh OUT_DIR GUEST_ELF COMPRESSION_PROOF \
  TRUSTED_PARAMS EXPECTED_STATEMENT EXPECTED_RECURSION OUTER_VERIFIER
```

The executable is called as `OUTER_VERIFIER PROFILE PROOF_BIN EXPECTED_STATEMENT
EXPECTED_RECURSION`, where `PROFILE` is `compact37` or `compact64`. Use a
locally qualified verifier for each profile, for example each profile's
regenerated EVM verifier evaluated in a local Foundry harness. The adapter
must check the outer proof against independently pinned verifier/setup
artifacts and require **both** returned public words to match the expected
values. Exit nonzero on any mismatch. The stock Compact37 verifier is not a
valid verifier for Compact64. Do not use the exporter itself as the adapter:
its checks do not establish outer-proof acceptance.

The benchmark records the adapter and input digests, verifies they are
unchanged, and writes a profile's success summary only after the adapter
succeeds and the proof bytes remain unchanged. Adapter output is recorded
in `outer-verify.log`. Verification is separate from the measured GPU
proving time; an adapter exit code does not demonstrate deployment or
settlement. Do not sign or broadcast transactions from the adapter.
