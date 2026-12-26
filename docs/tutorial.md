# Airbender prover tutorial

[Build the CLI](../tools/cli/README.md#build) from the repository root.
Start with the checked-in Fibonacci program below, then follow the
[end-to-end example](end_to_end.md) for a program with input.

## Program format

Your program can be written in any language that targets the supported RISC-V
instruction set. The Rust examples run without `std`, file, network or host
syscalls. Programs read input through the nondeterminism CSR and return eight
u32 words with `riscv_common::guest_exit_success`. Use `guest_exit_error` to
abort. Rebuild older guests if the prover cannot find the single required
`EXIT_TAIL_SEQUENCE`.

`guest_exit_success` puts the application output in x10–x17 and zeros x18–x29.
Recursion guests use x18–x25 for the chain digest and x26–x29 for chain
state. The [counted native verifier](native_ext6.md) also encodes the
component count in x29.

Use `--elf app.elf` for a linked guest or pass the matching flat ROM and
text section with `--bin app.bin --text app.text`. If you omit `--text`,
the CLI looks for the sibling file with the `.text` extension.

## Running a program

`run` executes the transpiler VM and prints x10–x25. The example checks
the first output word and expects zeros in the remaining seven.

```bash
target/release-thin/cli run --bin examples/basic_fibonacci/app.bin --expected-results 144
```

Use `--cycles` to limit the run and `--machine` to choose the decoder
(`full-unsigned` by default or `reduced`). An unfinished run prints the
current registers. Confirm that the program reached its exit before
comparing output.

## Creating and verifying proofs

The [CLI guide](../tools/cli/README.md#run-prove-and-verify) shows how to
derive trusted parameters, prove the program and verify a completed artifact.
Both CPU and GPU use one unrolled recursion pass, then a bridge and unified
recursion. Verification checks the proof, profile, program hashes and
recursion history. For settlement, also check the [approved recursion
identity and batch statement](../tools/cli/README.md#native-settlement).

## Inputs and delegations

Pass the input for [dynamic Fibonacci](../examples/dynamic_fibonacci) with
`--input-file`. [Hashed Fibonacci](../examples/hashed_fibonacci) also uses
BLAKE2s delegation. Delegation circuits use dedicated CSR IDs and exchange
data through guest RAM.
