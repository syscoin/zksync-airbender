//! Re-execute one public terminal search. This archive identifies the
//! original winning nonce, not the history of the process which produced it.
use field::baby_bear::ext6::BabyBearExt6;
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
    for entry in trace.observations() {
        match entry {
            Observation::Probe { start: 0, packet } => {
                for word in packet {
                    out.write_all(&word.to_le_bytes())?;
                }
            }
            Observation::Digest { event: 0, words } => assert_eq!(*words, advanced.0),
            Observation::Start(0) | Observation::Complete(_) | Observation::Event(0 | 1) => {}
            _ => panic!("unexpected event"),
        }
    }
    let (_, report) = trace.search(0).unwrap();
    eprintln!(
        "{job} bits={bits} winner={winner} prefixes={:?} passing={:?}",
        report.prefixes, report.passing_nonces
    );
    out.flush()
}
