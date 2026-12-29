//! A Standard CPU run is a sequence of joined program launches. A guest
//! image or batch ID can repeat. Neither serves as an occurrence number.

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Family {
    Machine(u32),
    Standalone,
    Delegation(u32),
}

pub type Slot = (Family, usize);

#[cfg(feature = "pow_audit")]
thread_local! {
    pub(super) static JOB: std::cell::Cell<Option<Slot>> = const { std::cell::Cell::new(None) };
}

#[must_use]
pub struct JobScope {
    #[cfg(feature = "pow_audit")]
    previous: Option<Slot>,
    thread_bound: core::marker::PhantomData<*const ()>,
}

impl Drop for JobScope {
    fn drop(&mut self) {
        #[cfg(feature = "pow_audit")]
        JOB.set(self.previous);
    }
}

/// On the CPU proof caller, outside the nested lookup and WHIR scopes.
#[inline(always)]
pub fn job_scope(_slot: impl FnOnce() -> Slot) -> JobScope {
    #[cfg(feature = "pow_audit")]
    super::audit::start_job();
    JobScope {
        #[cfg(feature = "pow_audit")]
        previous: JOB.replace(Some(_slot())),
        thread_bound: core::marker::PhantomData,
    }
}

/// Read the outer sequence lengths before memory work starts. No coset
/// expansion, and no extra bin for an inline Unified teardown window.
#[inline(always)]
pub fn committed(_bins: impl FnOnce() -> Vec<(Family, usize)>) {
    #[cfg(feature = "pow_audit")]
    super::audit::mark(|| Marker::Committed(_bins()));
}

#[cfg(feature = "pow_audit")]
pub use enabled::*;

#[cfg(feature = "pow_audit")]
mod enabled {
    use super::{Family, Slot};
    use crate::pow::audit::mark;

    #[derive(Clone, Copy, Debug, Eq, PartialEq)]
    pub enum Stage {
        App,
        Unrolled,
        Bridge,
        Loop(usize),
    }

    impl Stage {
        pub(in crate::pow) fn at(i: usize) -> Self {
            match i {
                0 => Self::App,
                1 => Self::Unrolled,
                2 => Self::Bridge,
                _ => Self::Loop(i - 3),
            }
        }
    }

    pub struct Proof {
        pub memory: u64,
        pub lookups: Vec<(Slot, u64)>,
        /// Programs and components verified by this guest, excluding itself.
        pub inherited: Option<(usize, usize)>,
    }

    pub(in crate::pow) enum Marker {
        Begin(Stage),
        Committed(Vec<(Family, usize)>),
        Finish(Proof),
        Verified(usize, usize),
    }

    pub fn begin(stage: Stage) {
        mark(|| Marker::Begin(stage));
    }

    pub fn finish(proof: impl FnOnce() -> Proof) {
        mark(|| Marker::Finish(proof()));
    }

    pub fn verified(programs: usize, components: usize) {
        mark(|| Marker::Verified(programs, components));
    }
}
