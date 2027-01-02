use super::*;
use crate::messages::{MemoryCommitmentRequest, MemoryCommitmentResult};
use prover::transcript::pow::audit::{self, owners};
use std::alloc::Global;
use std::io::Write;

const BATCH: u64 = 0x1122334455667788;
const MAIN: CircuitType = CircuitType::Unrolled(UnrolledCircuitType::Unified);
const DELEGATION: CircuitType =
    CircuitType::Delegation(DelegationCircuitType::Blake2WithCompression);

fn request(circuit_type: CircuitType) -> WorkRequest<Global, ()> {
    WorkRequest::MemoryCommitment(MemoryCommitmentRequest {
        batch_id: BATCH,
        circuit_type,
        sequence_id: 0,
        precomputations: (),
        inits_and_teardowns: None,
        tracing_data: None,
        profile: ProofProfile::Standard,
        partial_tree_allocator: None,
    })
}

fn caps(circuit: CircuitType) -> Vec<MerkleTreeCapVarLength> {
    let (n, label) = if circuit == MAIN { (4, 0) } else { (8, 4096) };
    (0..n)
        .map(|i| MerkleTreeCapVarLength {
            cap: (0..16 / n)
                .map(|j| std::array::from_fn(|lane| label + i * 1024 + j * 8 + lane as u32))
                .collect(),
        })
        .collect()
}

fn result(circuit_type: CircuitType) -> WorkResult<Global> {
    WorkResult::MemoryCommitment(MemoryCommitmentResult {
        batch_id: BATCH,
        circuit_type,
        sequence_id: 0,
        inits_and_teardowns: None,
        tracing_data: None,
        merkle_tree_caps: caps(circuit_type),
        memory_partial_trees: None,
    })
}

fn log() -> Log {
    Log(Arc::new(Mutex::new(Journal {
        quota: Quota {
            programs: 2,
            components: 4,
            lookups: 0,
        },
        origins: Vec::new(),
        pending: None,
        completed: 0,
        entries: Vec::new(),
        inserted: 0,
        failed: false,
    })))
}

fn reserve(index: usize) -> Batch {
    dispatch(index, BATCH, 7);
    let ticket = owners::reserve().unwrap();
    let batch = attach(ticket.origin(), BATCH, 7).unwrap();
    ticket.seal(vec![9]).unwrap();
    batch
}

// This bounded callback stream exercises the transition checks. It is
// deliberately smaller than either of the production circuit domains.
fn evidence(
    batch: &Batch,
    circuit: CircuitType,
    occurrence: usize,
    fault: &str,
) -> Option<Confirmation> {
    let run = batch.enter(&request(circuit))?;
    let (width, ram, sets, lde) = if circuit == MAIN {
        (38, 3, 2, 4)
    } else {
        (225, 43, 0, 8)
    };
    let geometry = Geometry {
        rows: CHUNK_ROWS,
        circuit_rows: CHUNK_ROWS,
        width,
        ram,
        sets,
        lde,
        cap_size: 16,
        separate: true,
    };
    compiled(match fault {
        "ram" => Geometry {
            ram: ram + 1,
            ..geometry
        },
        "domain" => Geometry {
            circuit_rows: CHUNK_ROWS * 2,
            ..geometry
        },
        "merged" => Geometry {
            separate: false,
            ..geometry
        },
        _ => geometry,
    });
    let mut layout = Layout {
        job: job(BATCH, circuit, 0)?,
        occurrence,
        active_rows: 17,
        rows: CHUNK_ROWS,
        columns: width,
    };
    if fault == "tuple" {
        layout.job.sequence = 1;
    }
    let data = vec![0; 4 * CHUNK_ROWS * width];
    let part = Part::Cells {
        start: 0,
        data: &data,
    };
    if fault != "skip" {
        observe(&batch.log, layout, &part);
    }
    if fault == "duplicate" {
        observe(&batch.log, layout, &part);
    }
    if fault == "change" {
        layout.active_rows += 1;
    }
    let mut flat = join_per_coset_caps(&caps(circuit)).cap;
    if fault == "cap" {
        flat[0][0] ^= 1;
    }
    observe(&batch.log, layout, &Part::Cap(&flat));
    run.returned(&result(circuit))
}

fn complete(fault: &str) -> (Option<Deliveries>, Capture) {
    audit::capture(8, || {
        owners::enable(8).unwrap();
        let channel = log();
        REGISTER.set(Some(channel.clone()));
        let reset = Reset;
        let attempt = |index| {
            let fault = if index == 1 { fault } else { "" };
            let batch = reserve(index);
            let a = batch.issue(&request(MAIN))?;
            let b = batch.issue(&request(DELEGATION))?;
            if fault == "request" {
                batch.issue(&request(MAIN));
            }
            if fault != "unissued" {
                a.confirm();
            }
            b.confirm();
            // Different order for issuance, execution, and insertion.
            let (d, m) = std::thread::scope(|s| {
                s.spawn(|| {
                    let d = evidence(&batch, DELEGATION, 2 * index, fault)?;
                    let m = evidence(
                        &batch,
                        MAIN,
                        2 * index + usize::from(fault != "repeated"),
                        "",
                    )?;
                    Some((d, m))
                })
                .join()
                .unwrap()
            })?;
            let mut main = caps(MAIN);
            if fault == "coset" {
                main.swap(0, 1);
            }
            batch.inserted(BATCH, MAIN, 0, &main);
            if fault == "twice" {
                batch.inserted(BATCH, MAIN, 0, &main);
            }
            m.confirm();
            if fault != "unsent" {
                d.confirm();
            }
            if fault != "absent" {
                batch.inserted(BATCH, DELEGATION, 0, &caps(DELEGATION));
            }
            if fault != "incomplete" {
                finish_dispatch(index);
            }
            Some(())
        };
        assert!(attempt(0).is_some());
        let _ = attempt(1);
        drop(reset);
        if fault == "exchange" {
            channel.0.lock().unwrap().origins.swap(0, 1);
        }
        close(channel, 4)
    })
    .unwrap()
}

#[test]
fn distinct_repeated_cpu_deliveries() {
    let _single = ISOLATED.lock().unwrap();
    let (ok, log_a) = complete("");
    let (again, log_b) = complete("");
    assert!(again.unwrap().checked(&log_a).is_none());
    let rows = ok.unwrap().checked(&log_a).unwrap();
    assert_eq!(rows.len(), 4);
    for i in 0..4 {
        assert_eq!(
            rows[i][1..5],
            [(i / 2) as u32, i as u32, i as u32, (i ^ 1) as u32]
        );
        assert_eq!(rows[i][5..], rows[i ^ 2][5..]);
    }
    assert_eq!(log_b.registrations().unwrap().upper(), 2);
    if let Some(path) = std::env::var_os("FF09_TEST_DELIVERY_FILE") {
        let mut out = std::fs::File::create_new(path).unwrap();
        for w in rows.iter().flatten() {
            out.write_all(&w.to_le_bytes()).unwrap();
        }
    }
    for fault in [
        "ram",
        "domain",
        "merged",
        "tuple",
        "skip",
        "duplicate",
        "change",
        "cap",
        "request",
        "unissued",
        "repeated",
        "coset",
        "twice",
        "unsent",
        "absent",
        "incomplete",
        "exchange",
    ] {
        let (proof, capture) = complete(fault);
        assert!(proof.and_then(|p| p.checked(&capture)).is_none(), "{fault}");
    }
    for fault in [
        "no call",
        "bad ordinal",
        "double call",
        "wrong handle",
        "double reserve",
    ] {
        audit::capture(8, || {
            owners::enable(8).unwrap();
            let channel = log();
            REGISTER.set(Some(channel.clone()));
            let _reset = Reset;
            if fault != "no call" {
                dispatch(usize::from(fault == "bad ordinal"), BATCH, 7);
            }
            if fault == "double call" {
                dispatch(0, BATCH, 7);
            }
            let ticket = owners::reserve().unwrap();
            let first = attach(
                ticket.origin(),
                BATCH,
                if fault == "wrong handle" { 8 } else { 7 },
            );
            if fault == "double reserve" {
                assert!(first.is_some());
                assert!(attach(ticket.origin(), BATCH, 7).is_none());
            } else {
                assert!(first.is_none());
            }
            assert!(channel.0.lock().unwrap().failed, "{fault}");
        })
        .unwrap();
    }
}
