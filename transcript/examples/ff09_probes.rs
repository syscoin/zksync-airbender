//! Re-execute one public terminal search. This archive identifies the
//! original winning nonce, not the history of the process which produced it.
use field::baby_bear::{base::BabyBearField, ext6::BabyBearExt6};
use field::PrimeField;
use std::io::{self, Write};
use transcript::pow::audit::{capture_probes, Observation};
use transcript::pow::lookup_scope;
use transcript::Blake2sTranscript;
use worker::Worker;

type Full = Blake2sTranscript<false, BabyBearExt6>;

fn main() -> io::Result<()> {
    let words: Vec<_> = include_bytes!("../../fixtures/native/erc20_320.le32")
        .chunks_exact(4)
        .map(|x| u32::from_le_bytes(x.try_into().unwrap()))
        .collect();
    let mut args = std::env::args().skip(1);
    let job = args.next().expect("memory, unified or blake");
    let threads = args.next().map_or(1, |n| n.parse::<usize>().unwrap());
    let evidence = args.next().map(std::path::PathBuf::from);
    assert!(args.next().is_none() && (1..=Worker::MAX_WORKER_SIZE).contains(&threads));
    let worker = Worker::new_with_num_threads(threads);
    let (header, tops) = (&words[227..269], &words[271..273]);
    let (message, bits, offset) = match job.as_str() {
        "memory" => (
            [
                &words[128..227],
                &[0; 13],
                &[128],
                tops,
                &[0; 13],
                &words[401..529],
                &[0x7c7],
                &[0; 15],
                &words[186274..186402],
            ]
            .concat(),
            19,
            words.len() - 66,
        ),
        "unified" => ([tops, header, &words[273..657]].concat(), 5, 657),
        "blake" => ([header, &words[186146..186530]].concat(), 3, 186530),
        _ => panic!("Expected memory, unified or blake"),
    };
    let seed = Full::commit_initial(&message);
    let recorded = u64::from(words[offset]) | (u64::from(words[offset + 1]) << 32);
    let ((advanced, winner), trace) = capture_probes(2, 1 << 22, || {
        if bits == 19 {
            Full::search_pow_for_memory(&seed, bits, &worker, || Some(2))
        } else {
            let _scope = lookup_scope();
            Full::search_pow(&seed, bits, &worker)
        }
    })
    .unwrap();
    if threads == 1 || cfg!(feature = "deterministic_pow") {
        assert_eq!(winner, recorded);
    }
    let mut out = io::BufWriter::new(io::stdout().lock());
    let mut side = if let Some(dir) = evidence {
        std::fs::create_dir(&dir)?;
        // An explicit host draw from the finalized seed. Preserve even the
        // spare words of the last digest for the independent chain checker.
        let mut state = transcript::TranscriptState::<false>::new(advanced);
        let mut draw = std::fs::File::create_new(dir.join("draw.bin"))?;
        let mut reduced = std::fs::File::create_new(dir.join("reduced.bin"))?;
        let mut last = std::fs::File::create_new(dir.join("last.bin"))?;
        let used = if bits == 19 { 42 } else { 12 };
        for (i, word) in state
            .iterator()
            .take(if bits == 19 { 48 } else { 16 })
            .enumerate()
        {
            draw.write_all(&word.to_le_bytes())?;
            if (1..=used).contains(&i) {
                let raw =
                    BabyBearField::from_raw_repr_with_reduction(word).as_u32_raw_repr_reduced();
                reduced.write_all(&raw.to_le_bytes())?;
            }
        }
        for word in state.into_seed().0 {
            last.write_all(&word.to_le_bytes())?;
        }
        draw.flush()?;
        reduced.flush()?;
        last.flush()?;
        Some((
            io::BufWriter::new(std::fs::File::create_new(dir.join("events.bin"))?),
            std::fs::File::create_new(dir.join("verification.bin"))?,
        ))
    } else {
        None
    };
    let mut issued = 0u64;
    for (index, entry) in trace.observations().iter().enumerate() {
        if let Some((events, reads)) = &mut side {
            // Four little-endian u64 words per observation in recorder order.
            // A completion refers to the issue's observation index.
            let fields = match *entry {
                Observation::Start(0) => [
                    0,
                    bits.into(),
                    threads as u64,
                    u64::from(cfg!(feature = "deterministic_pow")),
                ],
                Observation::Poll {
                    start: 0,
                    worker,
                    base,
                    observed,
                } => [1, worker, base, observed],
                Observation::Probe { start: 0, packet } => {
                    let pos = issued;
                    issued += 1;
                    [
                        2,
                        packet[0].into(),
                        u64::from(packet[1]) | (u64::from(packet[2]) << 32),
                        pos,
                    ]
                }
                Observation::Complete(i) => [3, i as u64, 0, 0],
                Observation::Publish {
                    start: 0,
                    worker,
                    nonce,
                    previous,
                } => [4, worker, nonce, previous],
                Observation::Event(0) => [5, winner, 0, 0],
                Observation::Digest { event: 0, .. } => {
                    for word in trace.verification(index).unwrap() {
                        reads.write_all(&word.to_le_bytes())?;
                    }
                    [6, 0, 0, 0]
                }
                Observation::Event(1) => [7, winner, 0, 0],
                _ => panic!("unexpected observation"),
            };
            for word in fields {
                events.write_all(&word.to_le_bytes())?;
            }
        }
        match entry {
            Observation::Probe { start: 0, packet } => {
                for word in packet {
                    out.write_all(&word.to_le_bytes())?;
                }
            }
            Observation::Digest { event: 0, words } => assert_eq!(*words, advanced.0),
            Observation::Start(0)
            | Observation::Poll { start: 0, .. }
            | Observation::Publish { start: 0, .. }
            | Observation::Complete(_)
            | Observation::Event(0 | 1) => {}
            _ => panic!("unexpected event"),
        }
    }
    let (_, report) = trace.search(0).unwrap();
    eprintln!(
        "{job} bits={bits} winner={winner} prefixes={:?} passing={:?}",
        report.prefixes, report.passing_nonces
    );
    if let Some((events, reads)) = &mut side {
        events.flush()?;
        reads.flush()?;
    }
    out.flush()
}
