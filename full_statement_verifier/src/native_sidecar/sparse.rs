use super::{alloc::vec::Vec, MAX_WORDS};

fn classify(group: &[u32; 32]) -> (u8, u32) {
    let mut bits = 0;
    let mut occupied = 0;
    for (j, &word) in group.iter().enumerate() {
        bits |= word;
        occupied |= u32::from(word != 0) << j;
    }
    // A bitmap costs one word. Ties use the dense representation.
    let low = bits >> 31 == 0;
    let mode = if occupied == 0 {
        3
    } else if occupied.count_ones() + 1 + u32::from(low) < 32 {
        2
    } else if low {
        1
    } else {
        0
    };
    (mode, occupied)
}

pub(super) fn pack(words: &[u32]) -> Vec<u8> {
    if words.len() > MAX_WORDS {
        return Vec::new();
    }
    let (groups, tail) = words.as_chunks::<32>();
    let header = 4 + groups.len().div_ceil(4);
    let size = core::mem::size_of_val(words);
    let mut out = Vec::with_capacity(header + size);
    out.extend_from_slice(&(size as u32).to_le_bytes());
    out.resize(header, 0);
    for (i, group) in groups.iter().enumerate() {
        let (mode, mut map) = classify(group);
        out[4 + i / 4] |= mode << (2 * (i % 4));
        match mode {
            0 => out.extend(group.iter().flat_map(|w| w.to_le_bytes())),
            1 => {
                // Spread word 31 over the spare high bits of the other 31 words.
                for (j, word) in group[..31].iter().enumerate() {
                    out.extend_from_slice(&(word | ((group[31] >> j) << 31)).to_le_bytes());
                }
            }
            2 => {
                out.extend_from_slice(&map.to_le_bytes());
                while map != 0 {
                    out.extend_from_slice(&group[map.trailing_zeros() as usize].to_le_bytes());
                    map &= map - 1;
                }
            }
            _ => {}
        }
    }
    out.extend(tail.iter().flat_map(|w| w.to_le_bytes()));
    out
}

pub(super) fn unpack(bytes: &[u8]) -> Option<Vec<u32>> {
    let (length, bytes) = bytes.split_first_chunk::<4>()?;
    let size = u32::from_le_bytes(*length) as usize;
    if !size.is_multiple_of(4) || size / 4 > MAX_WORDS {
        return None;
    }
    let words = size / 4;
    let groups = words / 32;
    let (tags, data) = bytes.split_at_checked(groups.div_ceil(4))?;
    if !groups.is_multiple_of(4) && tags.last()? >> (2 * (groups % 4)) != 0 {
        return None;
    }
    let (data, tail) = data.as_chunks::<4>();
    if !tail.is_empty() || data.len() > words {
        return None;
    }
    let mut data = data.iter().copied().map(u32::from_le_bytes);
    let mut out = Vec::new();
    out.try_reserve_exact(words).ok()?;
    for i in 0..groups {
        let mode = (tags[i / 4] >> (2 * (i % 4))) & 3;
        let mut group = [0; 32];
        match mode {
            0 => {
                for word in &mut group {
                    *word = data.next()?;
                }
            }
            1 => {
                for j in 0..31 {
                    let word = data.next()?;
                    group[j] = word & 0x7fff_ffff;
                    group[31] |= (word >> 31) << j;
                }
            }
            2 => {
                let mut map = data.next()?;
                while map != 0 {
                    let word = data.next()?;
                    if word == 0 {
                        return None;
                    }
                    group[map.trailing_zeros() as usize] = word;
                    map &= map - 1;
                }
            }
            _ => {}
        }
        if classify(&group).0 != mode {
            return None;
        }
        out.extend_from_slice(&group);
    }
    if data.len() != words % 32 {
        return None;
    }
    out.extend(data);
    Some(out)
}

#[test]
fn sparse_roundtrip() {
    let mut words = [0; 159];
    words[..32].fill(u32::MAX);
    words[32..64].fill(0x7fff_ffff);
    words[64] = 1;
    words[95] = u32::MAX;
    words[128..].fill(7);
    assert_eq!(pack(&words)[4], 0b11_10_01_00);
    for n in 0..=words.len() {
        assert_eq!(unpack(&pack(&words[..n])).as_deref(), Some(&words[..n]));
    }
}

#[test]
fn sparse_requires_canonical_encoding() {
    let mut words = [1; 32];
    words[31] = 0;
    let mut bytes = pack(&words);
    for n in 0..bytes.len() {
        assert_eq!(unpack(&bytes[..n]), None);
    }
    bytes.extend_from_slice(&1u32.to_le_bytes());
    assert_eq!(unpack(&bytes), None);
    bytes[4] = 0; // Dense words that fit in 31 bits.
    assert_eq!(unpack(&bytes), None);
    assert_eq!(unpack(&[128, 0, 0, 0, 7]), None); // Nonzero padding.
    words[2..].fill(0);
    let mut bitmap = pack(&words);
    bitmap[9] = 0; // Explicit zero in a populated slot.
    assert_eq!(unpack(&bitmap), None);
    assert_eq!(unpack(&[1, 0, 0, 0]), None);
    assert_eq!(unpack(&((MAX_WORDS as u32 + 1) * 4).to_le_bytes()), None);
}
