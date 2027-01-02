//! Isolated CPU commitment and challenge capture for the registered 5757 guest.
//! Contains private witness data. Only consume completed captures.
use cpu_execution_prover::{CpuBackendConfiguration, CpuExecutionProver};
use execution_prover::config::{BackendConfiguration, SoundnessMode};
use execution_prover::{delivery, ExecutionKind, MachineType, ProofProfile};
use prover::transcript::pow::audit::{self, owners, Quota};
use riscv_transpiler::abstractions::non_determinism::QuasiUARTSource;
use std::fs::File;
use std::io::{BufWriter, Write};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

fn path(name: &str) -> PathBuf {
    std::env::var_os(name).expect(name).into()
}
fn output(dir: &Path, name: &str) -> BufWriter<File> {
    BufWriter::new(File::create_new(dir.join(name)).unwrap())
}
fn save(dir: &Path, name: &str, words: impl IntoIterator<Item = u32>) {
    let mut out = output(dir, name);
    for w in words {
        out.write_all(&w.to_le_bytes()).unwrap();
    }
    out.flush().unwrap();
}

#[test]
#[ignore = "requires the registered guest, input words and an isolated high-memory CPU host"]
fn registered_app() {
    const BATCH: u64 = 0x1020304050607080;
    let app = path("FF09_APP_GUEST");
    let (binary, text) =
        riscv_transpiler::elf::load_legacy_binaries(&app.join("app.bin"), &app.join("app.text"));
    let bytes = std::fs::read(path("FF09_APP_WORDS")).unwrap();
    assert_eq!(bytes.len(), 3886 * 4);
    let input = bytes
        .as_chunks::<4>()
        .0
        .iter()
        .copied()
        .map(u32::from_le_bytes)
        .collect();
    let dir = path("FF09_APP_OUTPUT");
    std::fs::create_dir(&dir).unwrap();
    let mut config =
        CpuBackendConfiguration::execution_defaults(SoundnessMode::EthproofsSoundnessCalc);
    config.max_thread_pool_threads = Some(2);
    let mut prover = CpuExecutionProver::with_configuration(config);
    let profile = ProofProfile::Standard;
    eprintln!("Preparing the registered guest");
    let handle = prover.add_binary_variants(
        binary,
        text,
        &[(
            ExecutionKind::Unrolled,
            MachineType::FullUnsigned,
            &[profile],
        )],
        None,
    )[0];
    prover.finalize_setup();
    eprintln!("Starting memory commitment");
    let packets = Arc::new(Mutex::new(output(&dir, "packets.le32")));
    let sink = packets.clone();
    let quota = Quota {
        programs: 1,
        components: 54,
        lookups: 0,
    };
    let (probes, deliveries) = delivery::capture(
        quota,
        move |layout, part| {
            layout
                .write_record(&part, &mut *sink.lock().unwrap())
                .is_ok()
        },
        || {
            let (challenges, probes) = audit::capture_probes(16, 1 << 24, || {
                owners::enable(65536).unwrap();
                delivery::dispatch(0, BATCH, handle.audit_index());
                let result = prover.commit_memory(
                    BATCH,
                    &handle,
                    QuasiUARTSource::new_with_reads(input),
                    profile,
                );
                eprintln!("Commitment finished, deriving challenges");
                let challenges = prover.external_challenges(&result);
                delivery::finish_dispatch(0);
                challenges
            })
            .unwrap();
            let records = probes.log().registrations().unwrap();
            assert_eq!(records.upper(), 1);
            assert_eq!(records.starts(), [Some(0)]);
            let (owner, snapshot) = records.snapshots().next().unwrap();
            assert_eq!(owner, 0);
            save(&dir, "owner.le32", snapshot.iter().copied());
            save(
                &dir,
                "challenges.le32",
                challenges
                    .permutation_argument_linearization_challenges
                    .into_iter()
                    .chain([challenges.permutation_argument_additive_part])
                    .flat_map(|x| [x.c0, x.c1, x.c2])
                    .flat_map(|c| [c.c0.0, c.c1.0]),
            );
            save(
                &dir,
                "starts.le32",
                probes.start_rows().unwrap().into_iter().flatten(),
            );
            let mut events = output(&dir, "events.le32");
            let mut observations = output(&dir, "observations.le32");
            probes
                .write_records(&mut events, &mut observations)
                .unwrap();
            events.flush().unwrap();
            observations.flush().unwrap();
            eprintln!(
                "Observed {} owner words and {:?} for memory work",
                snapshot.len(),
                probes.log().counts[19]
            );
            probes
        },
    )
    .unwrap();
    let rows = deliveries.checked(probes.log()).unwrap();
    packets.lock().unwrap().flush().unwrap();
    eprintln!("Checked {} delegation deliveries", rows.len());
    save(&dir, "delivery.le32", rows.into_iter().flatten());
    File::create_new(dir.join("complete")).unwrap();
}
