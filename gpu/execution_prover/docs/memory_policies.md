# Offline memory policies

The Ext6 execution prover needs a 30 GiB arena in addition to device context,
driver allocations and NTT tables. Both the default `MemoryPreset::Auto` and
`MemoryPreset::GiB30` enforce this minimum. Smaller policies remain available
for individual circuits and memory sweeps.

```rust
use gpu_execution_prover::{
    ExecutionProver, ExecutionProverConfiguration, GpuBackendConfiguration, MemoryPreset,
};

let config = ExecutionProverConfiguration {
    backend: GpuBackendConfiguration {
        memory_preset: MemoryPreset::GiB30,
        ..Default::default()
    },
    ..Default::default()
};
let prover = ExecutionProver::with_configuration(config);
```

An explicit block count is allowed only with `Auto`. It must provide at least
30 GiB. Each policy must leave room for the next circuit's complete inputs.

The sweep compares valid policy combinations, including retained-monomial
and in-place recomputation. It uses maximum-capacity synthetic inputs, warmup
proofs and interleaved timing rounds. Its proof fingerprints must agree across
policies; CPU-proof parity is checked separately.

GKR policies select how many early value layers and cache layers to omit.
The forward pass uses bounded temporary storage to materialize the retained tail;
the backward pass replays the dependencies of missing inputs before consuming them.
Required carries remain materialized. `Materialize` keeps the full forward output.

Witness has three choices: commitment strategy (`AllCosets`, `PerCoset`,
`InPlace`), storage after commitment (`RawEvaluations`, `RawAndMonomials`,
`RawAndCosets`), and opening strategy (`ReuseCosets` or reconstruction via
`AllCosets`, `PerCoset`, `InPlace`). Raw evaluations remain until initial WHIR
batching. Setup and memory each have only an opening strategy. `PerCoset` uses
monomials plus one reusable coset workspace; it does not imply retaining
monomials between commitment and WHIR.

## Measure and install a preset

Set `ARENA_GIB` to the budget to qualify and `ROUNDS` to the number of timed rounds.
Build with default features plus `memory_sweep`, outside the GPU lock:

```sh
cargo check -p gpu_execution_prover --features memory_sweep --bin gpu_memory_sweep
cargo build -p gpu_execution_prover --features memory_sweep --release --bin gpu_memory_sweep
mkdir -p target/memory-policy
.agents/bin/with_gpu_lock.sh target/release/gpu_memory_sweep \
  --arena-gib "$ARENA_GIB" --rounds "$ROUNDS" \
  --output-csv target/memory-policy/sweep.csv

target/release/gpu_memory_sweep --generate-policy \
  --input-csv target/memory-policy/sweep.csv \
  --output-rust target/memory-policy/generated.rs
```

Use `--configuration` to restrict the policy candidates. Budgets accept fractional
GiB aligned to the allocator block size. Use `--circuit` for shorter lock
acquisitions and merge CSV rows before generation. `--fit-only` skips
timing for diagnostics.
Generation requires a timed, fitting winner for every circuit at each included
budget. Include only the budgets intended for installation.

Review the results, then copy the generated Rust to `gpu/circuit_prover/src/baby_bear/presets/generated.rs`,
format and rebuild. Update `PRESET_ARENA_BYTES` in
`gpu/circuit_prover/src/proof/memory_policy/presets.rs` to the installed arena
budgets. Automatic allocation uses that list, and the generated circuit matches
select each policy. Validate each installed preset with
`--replay-presets` and the same budget/circuit/output arguments. Replay exercises
installed preset selection and produces no preferred rows. Compare fingerprints,
peaks and paired proof times before shipping.

Keep measurements and captures outside git. Regenerate from one frozen build
when circuit geometry, allocator configuration, features, or scheduling change;
presets carry no runtime geometry fingerprint.
