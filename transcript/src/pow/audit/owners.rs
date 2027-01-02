//! Optional private registration data. An id denotes a particular call in
//! this capture, even if a second call produces identical words. Keep the
//! allocation, sealing, and start reservation in the same recorder.
use super::{Capture, ACTIVE};
use std::sync::Arc;

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Inactive,
    Late,
    Invalid,
}

pub(super) struct Book {
    scope: Arc<()>,
    slots: Vec<Option<Arc<[u32]>>>,
    ids: Vec<Option<usize>>,
    remaining: usize,
    failed: bool,
}

/// Call inside an isolated capture before any work. The event limit also
/// limits reservations. The separate word allowance bounds retained data.
pub fn enable(words: usize) -> Result<(), Error> {
    let mut active = ACTIVE.lock().unwrap();
    let log = active.as_mut().ok_or(Error::Inactive)?;
    if log.owners.is_some()
        || !log.starts.is_empty()
        || !log.events.is_empty()
        || log.jobs != 0
        || !log.markers.is_empty()
    {
        return Err(Error::Late);
    }
    log.owners = Some(Book {
        scope: Arc::new(()),
        slots: Vec::new(),
        ids: Vec::new(),
        remaining: words,
        failed: false,
    });
    Ok(())
}

/// A reservation can be moved but can be sealed at most once. An abandoned
/// reservation is still a slot in the returned table.
pub struct Reservation {
    scope: Arc<()>,
    id: usize,
}

/// A handle can be borrowed repeatedly without creating another owner.
pub struct Owner {
    reservation: Reservation,
    data: Arc<[u32]>,
}

pub fn reserve() -> Option<Reservation> {
    let mut active = ACTIVE.lock().unwrap();
    let log = active.as_mut()?;
    let book = log.owners.as_mut()?;
    let id = book.slots.len();
    if id == log.limit {
        book.failed = true;
        return None;
    }
    book.slots.push(None);
    Some(Reservation {
        scope: book.scope.clone(),
        id,
    })
}

/// A clone of the registration identity, without the ability to seal it.
/// Include the capture identity since ordinals restart on each capture.
#[derive(Clone)]
pub struct Origin {
    scope: Arc<()>,
    id: usize,
}

impl Reservation {
    pub fn origin(&self) -> Origin {
        Origin {
            scope: self.scope.clone(),
            id: self.id,
        }
    }

    pub fn seal(self, words: Vec<u32>) -> Option<Owner> {
        let data: Arc<[u32]> = words.into();
        let mut active = ACTIVE.lock().unwrap();
        let book = active.as_mut()?.owners.as_mut()?;
        if !Arc::ptr_eq(&self.scope, &book.scope) || data.is_empty() || data.len() > book.remaining
        {
            book.failed = true;
            return None;
        }
        book.remaining -= data.len();
        book.slots[self.id] = Some(data.clone());
        Some(Owner {
            reservation: self,
            data,
        })
    }
}

impl Owner {
    pub fn matches(&self, words: &[u32]) -> bool {
        self.data.as_ref() == words
    }
}

pub(in crate::pow) enum Source<'a> {
    Other,
    Memory(Option<&'a Owner>),
}

impl Book {
    pub(super) fn start(&mut self, index: usize, source: Source<'_>) {
        let id = match source {
            Source::Other => None,
            Source::Memory(Some(owner)) if Arc::ptr_eq(&self.scope, &owner.reservation.scope) => {
                Some(owner.reservation.id)
            }
            Source::Memory(_) => {
                self.failed = true;
                None
            }
        };
        self.failed |= index != self.ids.len();
        self.ids.push(id);
    }
}

/// Holds original preimage material. No automatic logging or serialization.
pub struct Records<'a>(&'a Book);

impl Capture {
    /// Only the owner projection is returned here. It covers unmatched starts.
    /// Receipt acceptance separately requires the complete work checks.
    pub fn registrations(&self) -> Result<Records<'_>, Error> {
        let book = self.owners.as_ref().ok_or(Error::Inactive)?;
        if book.failed || book.ids.len() != self.starts.len() {
            return Err(Error::Invalid);
        }
        Ok(Records(book))
    }
}

impl Records<'_> {
    pub fn contains(&self, origin: &Origin, index: usize) -> bool {
        Arc::ptr_eq(&self.0.scope, &origin.scope)
            && origin.id == index
            && self.0.slots.get(index).is_some_and(Option::is_some)
    }

    pub fn upper(&self) -> usize {
        self.0.slots.len()
    }

    pub fn snapshots(&self) -> impl Iterator<Item = (usize, &[u32])> {
        self.0
            .slots
            .iter()
            .enumerate()
            .filter_map(|(i, data)| Some((i, data.as_deref()?)))
    }

    pub fn starts(&self) -> &[Option<usize>] {
        &self.0.ids
    }
}
