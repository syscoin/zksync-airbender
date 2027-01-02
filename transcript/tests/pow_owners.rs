#![cfg(feature = "pow_audit")]

use field::baby_bear::ext6::BabyBearExt6;
use transcript::pow::audit::{
    capture,
    owners::{self, Error, Owner},
};
use transcript::{Blake2sTranscript, Seed};
use worker::Worker;

type Full = Blake2sTranscript<false, BabyBearExt6>;

fn run(owner: Option<&Owner>) {
    Full::search_pow_for_registered_memory(
        &Seed([3; 8]),
        0,
        &Worker::new_with_num_threads(1),
        || Some(2),
        owner,
    );
}

// This test owns the process-wide recorder for its entire duration.
#[test]
fn slots_before_evaluation() {
    assert_eq!(owners::enable(0), Err(Error::Inactive));
    let (stale, log) = capture(16, || {
        owners::enable(4).unwrap();
        assert_eq!(owners::enable(4), Err(Error::Late));
        let first = owners::reserve().unwrap();
        let _abandoned = owners::reserve().unwrap();
        let second = owners::reserve().unwrap().seal(vec![23, 33]).unwrap();
        let first = first.seal(vec![23, 33]).unwrap();
        assert!(first.matches(&[23, 33]));
        assert!(!first.matches(&[23, 34]));
        run(Some(&second));
        Full::search_pow(&Seed([3; 8]), 0, &Worker::new_with_num_threads(1));
        run(Some(&first));
        std::thread::scope(|s| s.spawn(|| run(Some(&second))).join().unwrap());
        first
    })
    .unwrap();
    let r = log.registrations().unwrap();
    assert_eq!(r.upper(), 3);
    assert_eq!(r.starts(), [Some(2), None, Some(0), Some(2)]);
    assert_eq!(
        r.snapshots().collect::<Vec<_>>(),
        [(0, &[23, 33][..]), (2, &[23, 33][..])]
    );
    let (_, log) = capture(4, || {
        owners::enable(2).unwrap();
        let _same = owners::reserve().unwrap().seal(vec![23, 33]).unwrap();
        run(Some(&stale));
    })
    .unwrap();
    assert!(matches!(log.registrations(), Err(Error::Invalid)));
    let (_, log) = capture(4, || {
        owners::enable(2).unwrap();
        Full::search_pow_for_memory(&Seed([3; 8]), 0, &Worker::new_with_num_threads(1), || {
            Some(2)
        });
    })
    .unwrap();
    assert!(matches!(log.registrations(), Err(Error::Invalid)));
    assert_eq!(log.counts[0].candidates, 1);
    let (_, log) = capture(2, || {
        owners::enable(1).unwrap();
        assert!(owners::reserve().unwrap().seal(vec![23, 33]).is_none());
    })
    .unwrap();
    assert!(matches!(log.registrations(), Err(Error::Invalid)));
    let (_, log) = capture(1, || {
        owners::enable(9).unwrap();
        let _one = owners::reserve().unwrap();
        assert!(owners::reserve().is_none());
    })
    .unwrap();
    assert!(matches!(log.registrations(), Err(Error::Invalid)));
    let (pending, _) = capture(2, || {
        owners::enable(1).unwrap();
        owners::reserve().unwrap()
    })
    .unwrap();
    let (_, log) = capture(2, || {
        owners::enable(1).unwrap();
        assert!(pending.seal(vec![1]).is_none());
    })
    .unwrap();
    assert!(matches!(log.registrations(), Err(Error::Invalid)));
    #[cfg(panic = "unwind")]
    {
        let (_, log) = capture(4, || {
            owners::enable(3).unwrap();
            let token = owners::reserve().unwrap().seal(vec![23]).unwrap();
            let aborted = std::panic::catch_unwind(|| {
                Full::search_pow_for_registered_memory(
                    &Seed([0; 8]),
                    0,
                    &Worker::new_with_num_threads(1),
                    || panic!("abandoned while reading components"),
                    Some(&token),
                );
            });
            assert!(aborted.is_err());
        })
        .unwrap();
        assert_eq!(log.registrations().unwrap().starts(), [Some(0)]);
        assert!(log.events.is_empty());
        assert!(log.checked_attempts().is_err());
    }
}
