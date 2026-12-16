# Running the prover end to end

[Build the CLI](../tools/cli/README.md#build), then run these commands from
the repository root in one shell. This example uses the checked-in hashed
Fibonacci program and its hex input. For custom programs, see the
[guest format and exit convention](tutorial.md#program-format).

## 1. Check the program output

```bash
set -e
export RUST_MIN_STACK=134217728
cli=target/release-thin/cli
app=examples/hashed_fibonacci
out=$(mktemp -d)
"$cli" run --bin "$app/app.bin" --text "$app/app.text" --input-file "$app/input.txt"
```

Record the first eight words, x10–x17. The application clears x18–x25
on success. The proof uses those words for the recursion digest.

## 2. Generate a proof artifact

For a CUDA build, set `backend=gpu` in place of `backend=cpu`.
Both backends use the same [counted native profile](native_ext6.md).

```bash
backend=cpu
"$cli" prove --backend "$backend" --bin "$app/app.bin" --text "$app/app.text" \
  --input-file "$app/input.txt" --output-dir "$out" --output-file proof.json
```

For a custom guest, `--cycles-bound` limits application execution and
`--ram-size` selects guest RAM. The prover runs the full recursion
pipeline before writing the artifact.

## 3. Verify the artifact

```bash
"$cli" verify --proof "$out/proof.json" --bin "$app/app.bin" --text "$app/app.text"
```

This command derives the trusted parameters locally. Compare the first
eight verified words with step 1. For repeated verification, follow the
[CLI guide](../tools/cli/README.md#run-prove-and-verify) to generate and
reuse trusted parameters for the same program.

## 4. Exporting a settlement proof

The Fibonacci example ends at local verification. For an assigned batch,
use the [native settlement workflow](../tools/cli/README.md#native-settlement)
with the approved guest, trusted parameters, recursion digest and expected
statement. It verifies the completed artifact and writes the NC4 sidecar.
