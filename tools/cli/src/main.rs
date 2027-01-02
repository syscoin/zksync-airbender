mod native_export;
#[cfg(feature = "pow_audit")]
mod work_audit;

use base64::Engine;
use clap::{error::ErrorKind, CommandFactory, Parser, Subcommand, ValueEnum};
use prover_pipeline::{
    default_backend_for_build, deserialize_from_file, load_program_words, serialize_to_file,
    u32_from_hex_string, FsvExit, ProgramProver, ProgramProverConfig, ProgramSource, ProofArtifact,
    ProofTarget, ProverBackend, RamSize, SoundnessMode,
};
use reqwest::blocking::Client;
use riscv_transpiler::ir::simple_instruction_set::preprocess_bytecode;
use riscv_transpiler::ir::{
    DecodingOptions, FullUnsignedMachineDecoderConfig, ReducedMachineDecoderConfig,
};
use riscv_transpiler::vm::{DelegationsCounters, RamWithRomRegion, SimpleTape, State, VM};
use serde::Serialize;
use serde_json::Value;
use std::error::Error;
use std::io::{BufRead, BufWriter, Write};
use std::path::Path;
use std::{fs, iter};

use riscv_transpiler::abstractions::non_determinism::QuasiUARTSource;

const DEFAULT_CYCLES: usize = 32_000_000;
const DEFAULT_RUN_RAM_BOUND_BYTES: usize = 1 << 30;

#[derive(Parser)]
#[command(version, about, long_about = None)]
struct Cli {
    #[command(subcommand)]
    command: Commands,
}

#[derive(Clone, Debug, Default, ValueEnum, Parser)]
enum InputType {
    #[default]
    Hex,
    ProverInputJson,
}

#[derive(Clone, Debug, Parser, Default)]
struct InputConfig {
    #[arg(long)]
    input_file: Option<String>,

    #[arg(long, value_enum, default_value = "hex")]
    input_type: InputType,

    #[arg(long)]
    input_rpc: Option<String>,
    #[arg(long)]
    input_batch: Option<u64>,
}

#[derive(Clone, Debug, Parser)]
struct BackendSettings {
    /// Cycle limit for the proved program. Proving fails if execution stops before the
    /// program's exit point. Execution is unlimited when the flag is absent.
    #[arg(long)]
    cycles_bound: Option<u32>,
    #[arg(long, value_enum, default_value = "1gib")]
    ram_size: RamSize,
    /// Prove the repeatable compression guest in its build that ends with the zero-knowledge
    /// masking sequence. Only for targets with compression, in a soundness mode that has such
    /// a guest. The sequence writes anywhere in the 64 MiB that the inits and teardowns of the
    /// 2^23 trace cover, so `--ram-size 32mib` is rejected.
    #[arg(long)]
    zk_compression_exit: bool,
    /// Proving thread pool size; every core when absent.
    #[arg(long)]
    worker_threads: Option<usize>,
    /// Replay threads; the backend's default when absent.
    #[arg(long)]
    replay_threads: Option<usize>,
    /// Ext6 requires a 30 GiB arena plus device context and driver memory.
    #[cfg(feature = "gpu")]
    #[arg(long, value_enum, default_value = "auto")]
    gpu_memory_preset: GpuMemoryPreset,
}

#[cfg(feature = "gpu")]
#[derive(Clone, Copy, Debug, ValueEnum)]
enum GpuMemoryPreset {
    Auto,
    #[value(name = "30gib")]
    GiB30,
}

#[cfg(feature = "gpu")]
impl From<GpuMemoryPreset> for prover_pipeline::MemoryPreset {
    fn from(preset: GpuMemoryPreset) -> Self {
        match preset {
            GpuMemoryPreset::Auto => Self::Auto,
            GpuMemoryPreset::GiB30 => Self::GiB30,
        }
    }
}

/// `--soundness-mode` values: the [`SoundnessMode::cli_name`] spellings.
fn soundness_mode_parser() -> impl clap::builder::TypedValueParser<Value = SoundnessMode> {
    use clap::builder::TypedValueParser;
    clap::builder::PossibleValuesParser::new(SoundnessMode::ALL.iter().map(|mode| mode.cli_name()))
        .map(|name: String| SoundnessMode::from_cli_name(&name).expect("a possible value"))
}

#[derive(Clone, Debug, Parser)]
struct SoundnessArgs {
    /// Soundness mode of every proof layer and of its verifier; an input artifact in another mode
    /// is rejected.
    #[arg(
        long,
        value_parser = soundness_mode_parser(),
        default_value = SoundnessMode::EthproofsSoundnessCalc.cli_name()
    )]
    soundness_mode: SoundnessMode,
}

#[derive(Clone, Copy, Debug, ValueEnum)]
enum ChainHashTarget {
    RecursionUnified,
    L1,
}

#[derive(Clone, Debug, ValueEnum)]
enum RunMachine {
    FullUnsigned,
    Reduced,
}

#[derive(Subcommand)]
enum Commands {
    /// Check the NC1 recursion identity and backend without starting a prover.
    CheckNativeProfile {
        #[command(flatten)]
        profile: native_export::Profile,
        #[arg(long, value_enum)]
        backend: ProverBackend,
    },
    /// Verify a statement-bound unified artifact and export the native Core sidecar.
    ExportNativeProof(native_export::ExportArgs),
    /// Generate proof artifact for a single input.
    Prove {
        /// Flat ROM image (`objcopy -O binary`); pair with `--text`, or use `--elf` instead.
        #[arg(short, long, required_unless_present = "elf", conflicts_with = "elf")]
        bin: Option<String>,
        /// Text section dump; derived from `--bin` when omitted.
        #[arg(long, conflicts_with = "elf")]
        text: Option<String>,
        /// The linked ELF file, replacing `--bin`/`--text`.
        #[arg(long)]
        elf: Option<String>,
        #[clap(flatten)]
        input: InputConfig,
        #[arg(long, default_value = "output")]
        output_dir: String,
        #[arg(long, default_value = "proof.json")]
        output_file: String,
        /// Consume one preassigned CPU audit directory (54 components, five programs).
        /// Writes proof.json and work.json under ff09-attempt/complete. Never retry.
        #[cfg(feature = "pow_audit")]
        #[arg(long, conflicts_with_all = ["output_dir", "output_file"])]
        ff09_audit_dir: Option<std::path::PathBuf>,
        #[arg(long, value_enum, default_value = "recursion-unified")]
        target: ProofTarget,
        #[arg(long, value_enum)]
        backend: Option<ProverBackend>,
        #[arg(long, default_value_t = 0)]
        batch_id: u64,
        #[clap(flatten)]
        soundness: SoundnessArgs,

        #[clap(flatten)]
        settings: BackendSettings,
    },
    /// Generate proof artifacts for many input files.
    ProveBatch {
        /// Flat ROM image (`objcopy -O binary`); pair with `--text`, or use `--elf` instead.
        #[arg(short, long, required_unless_present = "elf", conflicts_with = "elf")]
        bin: Option<String>,
        /// Text section dump; derived from `--bin` when omitted.
        #[arg(long, conflicts_with = "elf")]
        text: Option<String>,
        /// The linked ELF file, replacing `--bin`/`--text`.
        #[arg(long)]
        elf: Option<String>,
        #[arg(long)]
        input_file: Vec<String>,
        /// Prove one claimed job per stdin line [batch_id, stage_dir]. The directory
        /// supplies witness.json and receives proof.zlib before proof-ready is printed.
        #[arg(long, conflicts_with_all = ["input_file", "batch_id_base", "output_dir"])]
        stream: bool,
        #[arg(long, value_enum, default_value = "hex")]
        input_type: InputType,
        #[arg(long, default_value = "output")]
        output_dir: String,
        #[arg(long, value_enum, default_value = "recursion-unified")]
        target: ProofTarget,
        #[arg(long, value_enum)]
        backend: Option<ProverBackend>,
        #[arg(long, default_value_t = 0)]
        batch_id_base: u64,
        #[clap(flatten)]
        soundness: SoundnessArgs,

        #[clap(flatten)]
        settings: BackendSettings,
    },
    /// Continue staged proving from an existing proof artifact.
    ContinueProof {
        #[arg(short, long)]
        proof: String,
        /// Flat ROM image (`objcopy -O binary`); pair with `--text`, or use `--elf` instead.
        #[arg(short, long, required_unless_present = "elf", conflicts_with = "elf")]
        bin: Option<String>,
        /// Text section dump; derived from `--bin` when omitted.
        #[arg(long, conflicts_with = "elf")]
        text: Option<String>,
        /// The linked ELF file, replacing `--bin`/`--text`.
        #[arg(long)]
        elf: Option<String>,
        #[arg(long, default_value = "output")]
        output_dir: String,
        #[arg(long, default_value = "proof.json")]
        output_file: String,
        #[arg(long, value_enum, default_value = "recursion-unified")]
        target: ProofTarget,
        #[arg(long, value_enum)]
        backend: Option<ProverBackend>,
        #[clap(flatten)]
        soundness: SoundnessArgs,
        #[clap(flatten)]
        settings: BackendSettings,
    },
    /// Verify a single proof artifact.
    Verify {
        #[arg(short, long)]
        proof: String,
        /// Flat ROM image (`objcopy -O binary`); pair with `--text`, or use `--elf` instead.
        #[arg(short, long, required_unless_present = "elf", conflicts_with = "elf")]
        bin: Option<String>,
        /// Text section dump; derived from `--bin` when omitted.
        #[arg(long, conflicts_with = "elf")]
        text: Option<String>,
        /// The linked ELF file, replacing `--bin`/`--text`.
        #[arg(long)]
        elf: Option<String>,
        #[clap(flatten)]
        soundness: SoundnessArgs,
        /// Trusted parameters produced for this program and soundness mode.
        #[arg(long)]
        trusted_params: Option<String>,
    },
    /// Compute trusted verification parameters for a program and soundness mode.
    TrustedParams {
        #[arg(short, long, required_unless_present = "elf", conflicts_with = "elf")]
        bin: Option<String>,
        #[arg(long, conflicts_with = "elf")]
        text: Option<String>,
        #[arg(long)]
        elf: Option<String>,
        #[clap(flatten)]
        soundness: SoundnessArgs,
        /// Last stage whose trusted records are needed (the L1 wrap has no record).
        #[arg(long, value_enum, default_value = "recursion-unified")]
        target: ProofTarget,
        #[arg(long, value_enum)]
        backend: Option<ProverBackend>,
        /// Record the compression guest that ends with the zero-knowledge masking sequence,
        /// for the proofs made with `--zk-compression-exit`.
        #[arg(long)]
        zk_compression_exit: bool,
        /// Print the counted native identity for one unrolled pass and a plain exit.
        #[arg(long)]
        nevm_recursion_hash: bool,
        #[arg(short, long)]
        output: String,
    },
    /// Print the native chain hash for the fixed single unrolled pass.
    L1ChainHashes {
        /// Flat ROM image (`objcopy -O binary`); pair with `--text`, or use `--elf` instead.
        #[arg(short, long, required_unless_present = "elf", conflicts_with = "elf")]
        bin: Option<String>,
        /// Text section dump; derived from `--bin` when omitted.
        #[arg(long, conflicts_with = "elf")]
        text: Option<String>,
        /// The linked ELF file, replacing `--bin`/`--text`.
        #[arg(long)]
        elf: Option<String>,
        #[clap(flatten)]
        soundness: SoundnessArgs,
        #[arg(long, value_enum, default_value = "recursion-unified")]
        target: ChainHashTarget,
        #[arg(long)]
        zk_compression_exit: bool,
        /// Print a JSON object instead of one line per recursion path.
        #[arg(long)]
        json: bool,
    },
    /// Run binary via the transpiler VM.
    Run {
        /// Flat ROM image (`objcopy -O binary`); pair with `--text`, or use `--elf` instead.
        #[arg(short, long, required_unless_present = "elf", conflicts_with = "elf")]
        bin: Option<String>,
        /// Text section dump; derived from `--bin` when omitted.
        #[arg(long, conflicts_with = "elf")]
        text: Option<String>,
        /// The linked ELF file, replacing `--bin`/`--text`.
        #[arg(long)]
        elf: Option<String>,
        #[clap(flatten)]
        input: InputConfig,
        #[arg(long)]
        cycles: Option<usize>,
        #[arg(long, num_args = 1.., value_delimiter = ',')]
        expected_results: Option<Vec<u32>>,
        #[arg(long, value_enum, default_value = "full-unsigned")]
        machine: RunMachine,
    },
}

#[derive(Debug, Serialize)]
struct BatchSummary {
    soundness_mode: &'static str,
    items: Vec<BatchSummaryItem>,
}

#[derive(Debug, Serialize)]
struct BatchSummaryItem {
    input_file: String,
    output_file: String,
    batch_id: u64,
    total_ms: u64,
}

fn fetch_input_data(input: &InputConfig) -> Result<Option<Vec<u32>>, Box<dyn Error>> {
    if let Some(input_file) = &input.input_file {
        let data = fs::read_to_string(input_file)?;
        return parse_input_data(data.trim(), &input.input_type).map(Some);
    }
    if let Some(url) = &input.input_rpc {
        let response: Value = Client::new().post(url).send()?.error_for_status()?.json()?;
        let result = response
            .get("result")
            .and_then(Value::as_str)
            .ok_or("prover input RPC must return a string result")?;
        let data = result.strip_prefix("0x").unwrap_or(result);
        return parse_input_data(data, &InputType::ProverInputJson).map(Some);
    }
    Ok(None)
}

fn parse_input_data(data: &str, input_type: &InputType) -> Result<Vec<u32>, Box<dyn Error>> {
    match input_type {
        InputType::Hex => Ok(u32_from_hex_string(data)),
        InputType::ProverInputJson => {
            let input: Value = serde_json::from_str(data)?;
            let encoded = input
                .get("prover_input")
                .and_then(Value::as_str)
                .ok_or("expected a base64 string in the prover_input field")?;
            let decoded = base64::engine::general_purpose::STANDARD.decode(encoded)?;
            let (words, remainder) = decoded.as_chunks::<4>();
            if !remainder.is_empty() {
                return Err("prover_input must contain complete little-endian u32 words".into());
            }
            Ok(words.iter().copied().map(u32::from_le_bytes).collect())
        }
    }
}

/// Construct the prover configuration from CLI backend settings.
fn make_prover_config(
    soundness_mode: SoundnessMode,
    target: ProofTarget,
    backend: Option<ProverBackend>,
    settings: BackendSettings,
) -> ProgramProverConfig {
    ProgramProverConfig {
        soundness_mode,
        target,
        backend: backend.unwrap_or_else(default_backend_for_build),
        cycles_bound: settings.cycles_bound,
        ram_size: settings.ram_size,
        compression_exit: compression_exit(settings.zk_compression_exit),
        worker_threads: settings.worker_threads,
        replay_threads: settings.replay_threads,
        #[cfg(feature = "gpu")]
        gpu_memory_preset: settings.gpu_memory_preset.into(),
        ..ProgramProverConfig::default()
    }
}

fn compression_exit(zk_compression_exit: bool) -> FsvExit {
    if zk_compression_exit {
        FsvExit::ZkMasking
    } else {
        FsvExit::Plain
    }
}

fn write_artifact(artifact: &ProofArtifact, output_dir: &str, output_file: &str) {
    let output_path = Path::new(output_dir).join(output_file);
    if let Some(parent) = output_path.parent() {
        fs::create_dir_all(parent).expect("Failed to create output directory");
    }
    if output_path
        .extension()
        .is_some_and(|extension| extension == "zlib")
    {
        proof_fixtures::write_file(&output_path, artifact);
    } else {
        let file = fs::File::create(&output_path).expect("Failed to create proof artifact");
        let mut writer = BufWriter::new(file);
        serde_json::to_writer(&mut writer, artifact).expect("Failed to serialize proof artifact");
        writer.flush().expect("Failed to write proof artifact");
    }
    println!("Proof artifact written to {}", output_path.display());
}

fn read_artifact(path: &str) -> ProofArtifact {
    if Path::new(path)
        .extension()
        .is_some_and(|extension| extension == "zlib")
    {
        proof_fixtures::read_file(path)
    } else {
        deserialize_from_file(path)
    }
}

fn main() {
    env_logger::Builder::from_env(env_logger::Env::default().default_filter_or("info"))
        .format_timestamp_millis()
        .format_module_path(false)
        .format_target(false)
        .init();

    // Proving (and the embedded verifiers) needs a much bigger stack than the
    // default main-thread stack; run all commands on a big-stack thread
    // (equivalent to RUST_MIN_STACK=1GiB for spawned threads).
    std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(run_cli)
        .expect("failed to spawn main worker thread")
        .join()
        .expect("main worker thread panicked");
}

fn prove_stream(
    input: impl BufRead,
    mut output: impl Write,
    mut prove: impl FnMut(u64, &str),
) -> Result<(), Box<dyn Error>> {
    for line in input.lines() {
        let (id, stage): (u64, String) = serde_json::from_str(&line?)?;
        prove(id, &stage);
        writeln!(output, "proof-ready {id}")?;
        output.flush()?;
    }
    Ok(())
}

fn run_cli() {
    let cli = Cli::parse();

    match cli.command {
        Commands::CheckNativeProfile { profile, backend } => {
            if let Err(error) = profile.check() {
                Cli::command()
                    .error(ErrorKind::ArgumentConflict, error.to_string())
                    .exit();
            }
            if backend == ProverBackend::Gpu && !cfg!(feature = "gpu") {
                Cli::command()
                    .error(ErrorKind::ArgumentConflict, "CLI built without GPU support")
                    .exit();
            }
        }
        Commands::ExportNativeProof(args) => {
            if let Err(error) = native_export::run(args) {
                eprintln!("Native proof export failed: {error}");
                std::process::exit(1);
            }
        }
        Commands::Prove {
            bin,
            text,
            elf,
            input,
            output_dir,
            output_file,
            #[cfg(feature = "pow_audit")]
            ff09_audit_dir,
            target,
            backend,
            batch_id,
            soundness: SoundnessArgs { soundness_mode },
            settings,
        } => {
            let source = program_source(bin, text, elf);
            let prover_config = make_prover_config(soundness_mode, target, backend, settings);

            let input_words = fetch_input_data(&input)
                .expect("Failed to fetch input")
                .unwrap_or_default();
            #[cfg(feature = "pow_audit")]
            if let Some(dir) = ff09_audit_dir {
                work_audit::prove(&dir, source, prover_config, batch_id, input_words)
                    .unwrap_or_else(|e| panic!("Audited proving failed: {e}"));
                return;
            }
            let mut prover = ProgramProver::new(source, prover_config)
                .unwrap_or_else(|e| panic!("Failed to create prover: {}", e));
            let artifact = prover
                .prove_words(batch_id, input_words)
                .unwrap_or_else(|e| panic!("Proving failed: {}", e));

            write_artifact(&artifact, &output_dir, &output_file);
        }
        Commands::ProveBatch {
            bin,
            text,
            elf,
            input_file,
            stream,
            input_type,
            output_dir,
            target,
            backend,
            batch_id_base,
            soundness: SoundnessArgs { soundness_mode },
            settings,
        } => {
            let source = program_source(bin, text, elf);
            let prover_config = make_prover_config(soundness_mode, target, backend, settings);

            let mut prover = ProgramProver::new(source, prover_config)
                .unwrap_or_else(|e| panic!("Failed to create prover: {}", e));

            let mut prove = |batch_id, input_path: &Path| {
                let input_data = fs::read_to_string(input_path)
                    .unwrap_or_else(|e| panic!("Failed to read {}: {}", input_path.display(), e));

                let parsed_words = parse_input_data(input_data.trim(), &input_type)
                    .unwrap_or_else(|e| panic!("Failed to parse {}: {e}", input_path.display()));

                prover
                    .prove_words(batch_id, parsed_words)
                    .unwrap_or_else(|e| {
                        panic!("Proving failed for {}: {}", input_path.display(), e)
                    })
            };
            if stream {
                // The picker checks each claim while holding its slot lock. It cannot
                // predict which IDs will still be available when a proof finishes.
                prove_stream(std::io::stdin().lock(), std::io::stdout(), |id, stage| {
                    let artifact = prove(id, &Path::new(stage).join("witness.json"));
                    write_artifact(&artifact, stage, "proof.zlib");
                })
                .expect("worker stream failed");
                return;
            }
            fs::create_dir_all(&output_dir).expect("Failed to create output directory");

            let mut summary = BatchSummary {
                soundness_mode: soundness_mode.cli_name(),
                items: Vec::new(),
            };

            for (idx, input_path) in input_file.iter().enumerate() {
                let batch_id = batch_id_base + idx as u64;
                let artifact = prove(batch_id, Path::new(input_path));
                let output_file = format!("proof_{}.json", idx);
                write_artifact(&artifact, &output_dir, &output_file);

                summary.items.push(BatchSummaryItem {
                    input_file: input_path.clone(),
                    output_file,
                    batch_id,
                    total_ms: artifact.timings_ms.total_ms,
                });
            }

            let summary_path = Path::new(&output_dir).join("batch_summary.json");
            serialize_to_file(&summary, &summary_path);
            println!("Batch summary written to {}", summary_path.display());
        }
        Commands::ContinueProof {
            proof,
            bin,
            text,
            elf,
            output_dir,
            output_file,
            target,
            backend,
            soundness: SoundnessArgs { soundness_mode },
            settings,
        } => {
            let prover_config = make_prover_config(soundness_mode, target, backend, settings);
            let input_artifact = read_artifact(&proof);
            let source = program_source(bin, text, elf);

            let mut prover = ProgramProver::new(source, prover_config)
                .unwrap_or_else(|e| panic!("Failed to create prover: {}", e));
            let artifact = prover
                .continue_artifact(input_artifact)
                .unwrap_or_else(|e| panic!("Continuation failed: {}", e));

            write_artifact(&artifact, &output_dir, &output_file);
        }
        Commands::Verify {
            proof,
            bin,
            text,
            elf,
            soundness: SoundnessArgs { soundness_mode },
            trusted_params,
        } => {
            let artifact = read_artifact(&proof);
            let source = program_source(bin, text, elf);
            let trusted: Option<prover_pipeline::TrustedParams> = trusted_params
                .as_ref()
                .map(|path| deserialize_from_file(path));
            let output = prover_pipeline::verify_artifact_with_trusted_params_in_mode(
                &artifact,
                &source,
                soundness_mode,
                trusted.as_ref(),
            )
            .unwrap_or_else(|e| panic!("Verification failed: {}", e));
            if artifact.target == ProofTarget::L1 {
                println!(
                    "COMPRESSION SIDECAR AND CHAIN ARE VALID. Proth proof was not verified. output={:?}",
                    output
                );
            } else {
                println!("PROOF IS VALID. output={:?}", output);
            }
        }
        Commands::TrustedParams {
            bin,
            text,
            elf,
            soundness: SoundnessArgs { soundness_mode },
            target,
            backend,
            zk_compression_exit,
            nevm_recursion_hash,
            output,
        } => {
            let source = program_source(bin, text, elf);
            let params = prover_pipeline::compute_trusted_params(
                &source,
                soundness_mode,
                target,
                backend.unwrap_or_else(default_backend_for_build),
                compression_exit(zk_compression_exit),
            )
            .unwrap_or_else(|error| panic!("Trusted parameter construction failed: {error}"));
            if nevm_recursion_hash {
                let (hash, counters) = params
                    .native_identity(target)
                    .expect("native recursion identity");
                println!("Native counters: {counters:?}");
                println!(
                    "NEVM recursion identity: {}",
                    hex::encode(prover_pipeline::chain_hash_bytes32(&hash))
                );
            }
            prover_pipeline::serialize_to_file(&params, &output);
        }
        Commands::L1ChainHashes {
            bin,
            text,
            elf,
            soundness: SoundnessArgs { soundness_mode },
            target,
            zk_compression_exit,
            json,
        } => {
            let source = program_source(bin, text, elf);
            let proof_target = match target {
                ChainHashTarget::RecursionUnified => ProofTarget::RecursionUnified,
                ChainHashTarget::L1 => ProofTarget::L1,
            };
            let hash = prover_pipeline::native_chain_hash(
                &source,
                soundness_mode,
                proof_target,
                compression_exit(zk_compression_exit),
            )
            .unwrap_or_else(|err| {
                Cli::command()
                    .error(ErrorKind::ArgumentConflict, err)
                    .exit()
            });
            let hash = format!(
                "0x{}",
                hex::encode(prover_pipeline::chain_hash_bytes32(&hash))
            );
            if json {
                println!(
                    "{}",
                    serde_json::json!({
                        "soundness_mode": soundness_mode.cli_name(),
                        "target":"recursion-unified", "compression_exit":null, "chain_hashes":{"1":hash}
                    })
                );
            } else {
                println!("unrolled layers 1: {hash}");
            }
        }
        Commands::Run {
            bin,
            text,
            elf,
            input,
            cycles,
            expected_results,
            machine,
        } => {
            let input_words = fetch_input_data(&input)
                .expect("Failed to fetch input")
                .unwrap_or_default();
            let source = program_source(bin, text, elf);
            run_binary(
                &source,
                cycles.unwrap_or(DEFAULT_CYCLES),
                input_words,
                expected_results,
                machine,
            );
        }
    }
}

fn program_source(bin: Option<String>, text: Option<String>, elf: Option<String>) -> ProgramSource {
    match (bin, text, elf) {
        (Some(bin), Some(text), None) => ProgramSource::legacy_binaries(bin, text),
        (Some(bin), None, None) => ProgramSource::legacy_binaries_from_bin(bin),
        (None, None, Some(elf)) => ProgramSource::elf(elf),
        _ => unreachable!("clap enforces exactly one of --bin / --elf"),
    }
}

fn run_binary(
    source: &ProgramSource,
    cycles: usize,
    input_data: Vec<u32>,
    expected_results: Option<Vec<u32>>,
    machine: RunMachine,
) {
    let (binary_image, text_section) =
        load_program_words(source).unwrap_or_else(|e| panic!("Failed to load program: {}", e));

    let (registers, finished) = match machine {
        RunMachine::FullUnsigned => run_binary_with_decoder::<FullUnsignedMachineDecoderConfig>(
            &binary_image,
            &text_section,
            cycles,
            input_data,
        ),
        RunMachine::Reduced => run_binary_with_decoder::<ReducedMachineDecoderConfig>(
            &binary_image,
            &text_section,
            cycles,
            input_data,
        ),
    };

    if !finished {
        println!(
            "Program did not finish within {} cycles; reporting current register state",
            cycles
        );
    }

    let result = registers[10..26]
        .iter()
        .map(|x| format!("{}", x))
        .collect::<Vec<_>>()
        .join(", ");
    println!("Result: {}", result);

    if let Some(expected_results) = expected_results {
        for (i, (a, b)) in registers[10..18]
            .iter()
            .zip(expected_results.iter().chain(iter::repeat(&0)))
            .enumerate()
        {
            if a != b {
                panic!(
                    "Expected result mismatch at x{}: got {}, expected {}",
                    10 + i,
                    a,
                    b
                );
            }
        }
    }
}

fn run_binary_with_decoder<D: DecodingOptions>(
    binary_image: &[u32],
    text_section: &[u32],
    cycles: usize,
    input_data: Vec<u32>,
) -> ([u32; 32], bool) {
    // The CLI now mirrors the active proving path: ROM comes from `.bin`, while
    // instruction decoding comes from the paired `.text` section.
    let instructions = preprocess_bytecode::<D, true>(text_section);
    let tape = SimpleTape::new(&instructions);
    let mut ram = RamWithRomRegion::<{ common_constants::ROM_SECOND_WORD_BITS }>::from_rom_content(
        binary_image,
        DEFAULT_RUN_RAM_BOUND_BYTES,
    );

    // We only need final registers for `cli run`, so counters are enough and
    // the no-op snapshotter keeps the execution path lightweight.
    let mut state = State::initial_with_counters(DelegationsCounters::default());
    let mut non_determinism_source = QuasiUARTSource::new_with_reads(input_data);
    let finished = VM::<DelegationsCounters>::run_basic_unrolled::<
        _,
        _,
        _,
        prover::field::baby_bear::base::BabyBearField,
    >(
        &mut state,
        &mut ram,
        &mut (),
        &tape,
        cycles,
        &mut non_determinism_source,
    );

    (state.registers.map(|register| register.value), finished)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stream_takes_each_assignment_from_stdin() {
        let args = ["cli", "prove-batch", "--bin", "app.bin", "--stream"];
        Cli::try_parse_from(args).unwrap();
        for flag in ["--input-file", "--batch-id-base", "--output-dir"] {
            assert!(Cli::try_parse_from(args.into_iter().chain([flag, "1"])).is_err());
        }
    }

    #[test]
    fn stream_uses_claimed_ids_and_stops_on_invalid_request() {
        let mut jobs = Vec::new();
        let mut replies = Vec::new();
        let input = b"[8, \"/stage one\"]\n[21, \"/next\"]\n[22]\n[23, \"/unused\"]\n";
        let result = prove_stream(&input[..], &mut replies, |id, path| {
            jobs.push((id, path.to_owned()));
        });
        assert!(result.is_err());
        assert_eq!(jobs, [(8, "/stage one".into()), (21, "/next".into())]);
        assert_eq!(replies, b"proof-ready 8\nproof-ready 21\n");
    }

    #[test]
    fn worker_input_decodes_complete_little_endian_words() {
        assert_eq!(
            parse_input_data(
                r#"{"prover_input":"AAAAAARDAgH/////"}"#,
                &InputType::ProverInputJson
            )
            .unwrap(),
            [0, 0x01024304, u32::MAX]
        );
        assert!(
            parse_input_data(r#"{"prover_input":""}"#, &InputType::ProverInputJson)
                .unwrap()
                .is_empty()
        );
    }

    #[test]
    fn worker_input_rejects_malformed_payloads() {
        for data in [
            r#"{}"#,
            r#"[]"#,
            r#"["AQIDBA=="]"#,
            r#"{"prover_input":null}"#,
            r#"{"prover_input":[1,2]}"#,
            r#"{"prover_input":123}"#,
            r#"{"prover_input":"invalid!"}"#,
            r#"{"prover_input":"AQ=="}"#,
            r#"{"prover_input":"AQIDBAU="}"#,
            r#"{"prover_input":"AQIDBAUG"}"#,
            r#"{"prover_input":"AQIDBAUGBw=="}"#,
        ] {
            assert!(
                parse_input_data(data, &InputType::ProverInputJson).is_err(),
                "{data}"
            );
        }
    }
}
