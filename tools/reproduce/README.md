# Building reproducible verifiers

Rebuild the three registered native guests and the standalone circuit fixtures
from the repository root. Each regenerated ELF must match its checked-in bytes.

```shell
./tools/reproduce/reproduce.sh
```

It first regenerates the guest sources for both soundness modes (`pessimistic_conjecture`
and `ethproofs_soundcalc`): the delegation circuits' setup parameters
(`circuit_defs/setups/generated/delegation_parameters_<mode>.rs`, via the `setups` crate's
`generate_delegation_circuits_artifacts` test) and every circuit's verifier
(`verifier/src/generated/<circuit>/<mode>/`, via the `verifier_generator` crate's
`generate_verifiers` test). It builds the three plain Sec152 guests in
`verifier_common::fsv_binaries::FSV_REGISTRY` and the per-circuit verifiers for both modes.
The setup writer regenerates the six base entries with the registered native
configuration for Ethproofs and Sec100 for the pessimistic mode. SHA has a
separate native setup. Ordinary test runs leave these files untouched. To
regenerate and check only the setup tables, run

```shell
cargo test --release -p setups generate_delegation_circuits_artifacts -- --ignored
cargo test -p full_statement_verifier --profile cli --features host_utils,verifiers --test native_caps
git diff --exit-code -- circuit_defs/setups/generated
```

The standalone Sec100 guests replay the Ext4 proof fixtures. In particular, BLAKE and
Keccak CHI use the same fixture mode as their input proofs. The native full-statement
verifiers select their Ext6 implementations separately.

The other Sec100 full-statement images are historical. The [archived L1 wrap tests](../../verifier_evm/generated_contracts/README.md)
use the two proof-specific images in `verifier_evm/tests/fixtures`.

- `--skip-generate-verifiers` reuses the generated circuit verifiers and refreshes the delegation parameters. `build.sh` passes it after
  `recreate_verifiers.sh` regenerates them.
- `--skip-circuit-verifiers` builds only the registered native guests.
- `--only-circuit-verifiers` builds only the standalone guests from existing generated sources.

CI checks the two sets in separate jobs. `build.sh` passes its arguments on to the script.

Cargo binary targets end in `_pessimistic_conjecture` or `_ethproofs_soundcalc`.
The dump scripts remove the mode suffix from the ELF filename because the
containing directory already identifies the mode.

The registered guests use the nightly toolchain pinned at the repository root.
Install its components from that directory. The standalone builds select
`tools/gkr_verifier/rust-toolchain.toml` and its components through rustup.
The native build also needs Python 3.11 or later.

```shell
rustup component add rust-src llvm-tools
rustup target add riscv32i-unknown-none-elf
cargo install cargo-binutils --version '=0.4.0' --locked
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
