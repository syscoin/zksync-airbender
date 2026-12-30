//! Test instrumentation for a single synchronous CPU memory job. The
//! memory-only columns go out of scope before the full witness is built.
//! Retain their raw words just until the second commitment input is ready.
use prover::field::PrimeField;
use std::cell::RefCell;
use std::rc::Rc;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Origin {
    NonMemory,
    Memory,
    Standalone,
    Delegation(u32),
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Job {
    pub batch: u64,
    pub family: u32,
    pub sequence: usize,
    pub rows: usize,
    pub width: usize,
}

impl Job {
    fn origin(self) -> Origin {
        match self.family {
            1..=4 => Origin::NonMemory,
            16 | 17 => Origin::Memory,
            255 => Origin::Standalone,
            1991 | 1996..=1998 => Origin::Delegation(self.family),
            _ => panic!("unexpected application family"),
        }
    }
}

struct Slot {
    job: Job,
    token: Rc<()>,
    words: Option<Vec<Vec<u32>>>,
    used: Option<usize>,
}

thread_local! {
    static SLOT: RefCell<Option<Slot>> = const { RefCell::new(None) };
}

/// The guard cannot move to another thread or outlive a successful comparison.
/// A dropped, unused guard is an error unless its caller is already unwinding.
#[must_use]
pub struct Guard(Rc<()>);

impl Guard {
    pub fn begin(job: Job) -> Self {
        let token = Rc::new(());
        SLOT.with_borrow_mut(|cell| {
            assert!(cell.is_none(), "nested memory replay");
            *cell = Some(Slot {
                job,
                token: token.clone(),
                words: None,
                used: None,
            });
        });
        Self(token)
    }

    /// Length of the originating trace before padding. Standalone
    /// initialization and teardown sets have no execute column.
    pub fn used(&self) -> Option<usize> {
        SLOT.with_borrow(|cell| {
            let slot = cell.as_ref().expect("no memory replay");
            assert!(Rc::ptr_eq(&self.0, &slot.token) && slot.words.is_some());
            slot.used
        })
    }

    pub fn compare<F: PrimeField>(self, job: Job, columns: &[&[F]]) -> u64 {
        let slot = SLOT.take().expect("no memory replay");
        assert!(
            Rc::ptr_eq(&self.0, &slot.token) && slot.job == job,
            "wrong memory job"
        );
        let original = slot.words.expect("missing memory callback");
        assert_eq!(columns.len(), job.width);
        assert_eq!(original.len(), job.width);
        let mut checked = 0u64;
        for (i, (left, right)) in original.iter().zip(columns).enumerate() {
            assert_eq!(left.len(), job.rows);
            assert_eq!(right.len(), job.rows);
            if i + 1 == job.width {
                // Exercise the very last coordinate without altering either live input.
                let start = job.rows.saturating_sub(4096);
                let mut control = left[start..].to_vec();
                *control.last_mut().unwrap() ^= 1;
                assert_eq!(
                    first_difference(&control, &right[start..]),
                    Some(job.rows - start - 1)
                );
            }
            if let Some(row) = first_difference(left, right) {
                panic!(
                    "memory mismatch in family {}, column {i}, row {row}",
                    job.family
                );
            }
            checked += left.len() as u64;
        }
        assert_eq!(checked, (job.width as u64) * (job.rows as u64));
        checked
    }
}

impl Drop for Guard {
    fn drop(&mut self) {
        if SLOT.take().is_some() && !std::thread::panicking() {
            panic!("unfinished memory replay");
        }
    }
}

fn first_difference<F: PrimeField>(words: &[u32], values: &[F]) -> Option<usize> {
    assert_eq!(words.len(), values.len());
    words
        .iter()
        .zip(values)
        .position(|(a, b)| *a != b.as_u32_raw_repr())
}

pub(crate) fn observe<F: PrimeField>(origin: Origin, columns: &[&[F]], used: Option<usize>) {
    SLOT.with_borrow_mut(|cell| {
        let Some(slot) = cell else { return };
        assert!(slot.words.is_none(), "duplicate memory callback");
        assert_eq!(slot.job.origin(), origin);
        assert!(slot.job.rows > 0 && slot.job.width > 0);
        assert_eq!(columns.len(), slot.job.width);
        assert_eq!(used.is_none(), origin == Origin::Standalone);
        assert!(used.is_none_or(|n| n <= slot.job.rows));
        slot.used = used;
        slot.words = Some(
            columns
                .iter()
                .map(|c| {
                    assert_eq!(c.len(), slot.job.rows);
                    c.iter().map(|v| v.as_u32_raw_repr()).collect()
                })
                .collect(),
        );
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use prover::field::baby_bear::base::BabyBearField as F;
    use std::panic::catch_unwind;

    const JOB: Job = Job {
        batch: 7,
        family: 1,
        sequence: 0,
        rows: 5,
        width: 2,
    };

    fn inputs() -> [[F; 5]; 2] {
        std::array::from_fn(|c| std::array::from_fn(|r| F::from_u32_unchecked((5 * c + r) as u32)))
    }

    fn clean() {
        let data = inputs();
        let cols = [&data[0][..], &data[1][..]];
        let guard = Guard::begin(JOB);
        observe(Origin::NonMemory, &cols, Some(3));
        assert_eq!(guard.used(), Some(3));
        assert_eq!(guard.compare(JOB, &cols), 10);
    }

    #[test]
    fn reject_wrong_cells_even_after_a_valid_prefix() {
        let data = inputs();
        let cols = [&data[0][..], &data[1][..]];
        for i in 0..10 {
            let mut wrong = data;
            wrong[i / 5][i % 5] = F::from_u32_unchecked(99);
            assert!(catch_unwind(|| {
                let guard = Guard::begin(JOB);
                observe(Origin::NonMemory, &cols, Some(3));
                guard.compare(JOB, &[&wrong[0], &wrong[1]]);
            })
            .is_err());
            clean();
        }
    }

    #[test]
    fn reject_missed_repeated_crossed_and_unwound_jobs() {
        for failure in 0..12 {
            assert!(catch_unwind(|| {
                let data = inputs();
                let cols = [&data[0][..], &data[1][..]];
                let guard = Guard::begin(JOB);
                match failure {
                    0 => {
                        guard.compare(JOB, &cols);
                        return;
                    }
                    1 => {
                        drop(Guard::begin(JOB));
                    }
                    10 => observe(Origin::NonMemory, &cols, None),
                    11 => observe(Origin::NonMemory, &cols, Some(6)),
                    2 => observe(Origin::Memory, &cols, Some(3)),
                    3 => observe(Origin::NonMemory, &cols[..1], Some(3)),
                    4 => observe(Origin::NonMemory, &[cols[0], &cols[1][..4]], Some(3)),
                    _ => (),
                }
                observe(Origin::NonMemory, &cols, Some(3));
                match failure {
                    5 => observe(Origin::NonMemory, &cols, Some(3)),
                    6 => panic!("interrupted replay"),
                    7 => return,
                    8 => {
                        guard.compare(Job { family: 2, ..JOB }, &cols);
                        return;
                    }
                    9 => {
                        guard.compare(JOB, &[cols[1], cols[0]]);
                        return;
                    }
                    _ => (),
                }
                guard.compare(JOB, &cols);
            })
            .is_err());
            clean();
        }
    }

    #[test]
    fn concurrent_jobs_have_distinct_slots() {
        let barrier = std::sync::Barrier::new(2);
        std::thread::scope(|s| {
            for id in [1, 2] {
                let start = &barrier;
                s.spawn(move || {
                    let job = Job { family: id, ..JOB };
                    let mut data = inputs();
                    data[0][0] = F::from_u32_unchecked(id);
                    let cols = [&data[0][..], &data[1][..]];
                    let guard = Guard::begin(job);
                    observe(Origin::NonMemory, &cols, Some(3));
                    start.wait();
                    assert_eq!(guard.compare(job, &cols), 10);
                });
            }
        });
    }
}
