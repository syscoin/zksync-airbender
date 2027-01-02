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

/// Preserve the full order and fail on any lossy index conversion.
pub fn encode_reader(reads: &[Read]) -> Result<Vec<u8>, String> {
    let mut out = Vec::new();
    let mut put = |words: &[u32]| {
        out.extend(words.iter().copied().flat_map(u32::to_le_bytes));
    };
    let narrow = |i| u32::try_from(i).map_err(|_| "reader index exceeds 32 bits");
    for read in reads {
        match *read {
            Read::Verify {
                seed,
                nonce,
                bits,
                digest,
            } => {
                put(&[0]);
                put(&seed);
                put(&[nonce as u32, (nonce >> 32) as u32, bits]);
                put(&digest);
            }
            Read::Raw {
                block,
                count,
                words,
            } => {
                put(&[1, narrow(block)?, narrow(count)?]);
                put(&words);
            }
            Read::Next { offset, words } => {
                put(&[2, narrow(offset)?]);
                put(&words);
            }
        }
    }
    Ok(out)
}

/// Extra observations are kept separately so the existing verifier wire
/// remains unchanged. Each step identifies the number of prior reads.
/// Records contain tag, prior reads, payload length, seed and payload.
/// 0 = commitment, 1 = draw_digest, 2 = explicit advance (new seed).
#[derive(Default, PartialEq, Eq)]
pub struct TranscriptLog {
    words: Vec<u32>,
}

impl TranscriptLog {
    pub fn words(&self) -> &[u32] {
        &self.words
    }
}

struct Reader {
    details: TranscriptLog,
    max_words: Option<usize>,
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

pub(crate) fn step<const REDUCED: bool>(tag: u32, seed: &[u32; 8], data: &[u32]) {
    if REDUCED {
        return;
    }
    let mut active = ACTIVE.lock().unwrap();
    let Some(reader) = active.as_mut() else {
        return;
    };
    let Some(limit) = reader.max_words else {
        return;
    };
    if reader.error.is_some() {
        return;
    }
    let id = std::thread::current().id();
    if *reader.owner.get_or_insert(id) != id {
        reader.error = Some(CaptureError::Busy);
        return;
    }
    let out = &mut reader.details.words;
    let (Ok(prior), Ok(len)) = (u32::try_from(reader.data.len()), u32::try_from(data.len())) else {
        reader.error = Some(CaptureError::Truncated);
        return;
    };
    if data
        .len()
        .checked_add(11)
        .is_none_or(|n| n > limit.saturating_sub(out.len()))
    {
        reader.error = Some(CaptureError::Truncated);
        return;
    }
    out.extend([tag, prior, len]);
    out.extend_from_slice(seed);
    out.extend_from_slice(data);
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
    record(limit, None, run).map(|(value, data, _)| (value, data))
}

/// Capture commitments and direct digest views in the same single-thread
/// scope as the verifier observations. Neither limit scales the other.
pub fn capture_transcript<T>(
    limit: usize,
    max_words: usize,
    run: impl FnOnce() -> T,
) -> Result<(T, Vec<Read>, TranscriptLog), CaptureError> {
    record(limit, Some(max_words), run)
}

fn record<T>(
    limit: usize,
    max_words: Option<usize>,
    run: impl FnOnce() -> T,
) -> Result<(T, Vec<Read>, TranscriptLog), CaptureError> {
    let mut slot = ACTIVE.lock().unwrap();
    if slot.is_some() {
        return Err(CaptureError::Busy);
    }
    *slot = Some(Reader {
        owner: None,
        details: TranscriptLog::default(),
        max_words,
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
    Ok((
        result,
        std::mem::take(&mut reader.data),
        std::mem::take(&mut reader.details),
    ))
}
