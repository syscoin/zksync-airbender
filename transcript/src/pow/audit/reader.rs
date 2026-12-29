//! Full-round verification and draw observations for one isolated native
//! reader. The native verifier runs on a joined thread. Thread-local
//! recording on its caller would silently miss the whole execution.
use super::CaptureError;
use std::{sync::Mutex, thread::ThreadId};

/// Ordering is physical. Contents can include private transcript material.
#[derive(PartialEq, Eq)]
pub enum Read {
    /// Before the work assertion, so rejected checks have no implied draw.
    Verify {
        seed: [u32; 8],
        nonce: u64,
        bits: u32,
        digest: [u32; 8],
    },
    /// One block copied by draw_raw, indexed from zero within this draw.
    Raw {
        block: usize,
        count: usize,
        words: [u32; 8],
    },
    /// One consumed word. The retained block includes any unused padding.
    Next { offset: usize, words: [u32; 8] },
}

struct Reader {
    owner: Option<ThreadId>,
    data: Vec<Read>,
    limit: usize,
    error: Option<CaptureError>,
}

static ACTIVE: Mutex<Option<Reader>> = Mutex::new(None);

pub(crate) fn observe<const REDUCED: bool>(make: impl FnOnce() -> Read) {
    if REDUCED {
        return;
    }
    let mut active = ACTIVE.lock().unwrap();
    let Some(reader) = active.as_mut() else {
        return;
    };
    let id = std::thread::current().id();
    if *reader.owner.get_or_insert(id) != id {
        reader.error = Some(CaptureError::Busy);
    } else if reader.data.len() >= reader.limit {
        reader.error = Some(CaptureError::Truncated);
    } else {
        reader.data.push(make());
    }
}

struct Reset;
impl Drop for Reset {
    fn drop(&mut self) {
        ACTIVE.lock().unwrap().take();
    }
}

/// Capture the single native verifier thread, including its WHIR draws.
/// Use an isolated process and join the verifier inside the closure. The
/// caller must check the verification result and the required read schedule.
pub fn capture_reader<T>(
    limit: usize,
    run: impl FnOnce() -> T,
) -> Result<(T, Vec<Read>), CaptureError> {
    let mut slot = ACTIVE.lock().unwrap();
    if slot.is_some() {
        return Err(CaptureError::Busy);
    }
    *slot = Some(Reader {
        owner: None,
        data: Vec::new(),
        limit,
        error: None,
    });
    drop(slot);
    let _reset = Reset;
    let result = run();
    let mut slot = ACTIVE.lock().unwrap();
    let reader = slot.as_mut().unwrap();
    if let Some(error) = reader.error {
        return Err(error);
    }
    Ok((result, std::mem::take(&mut reader.data)))
}
