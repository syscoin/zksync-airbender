//! Opt-in private export from the registered Unrolled test. The column
//! order is physical. No zero padding or empty address window is omitted.
use crate::upstream::BF;
use std::fs::{DirBuilder, File};
use std::io::{BufReader, BufWriter, Read, Write};
use std::path::PathBuf;
use std::sync::OnceLock;

const BLOCK: usize = 4096;
const P: u32 = 2_013_265_921;
const ONE: u32 = ((1u64 << 32) % (P as u64)) as u32;
const LITERAL: u32 = u32::MAX;
static DIRECTORY: OnceLock<PathBuf> = OnceLock::new();

pub(super) fn start() {
    if let Some(dir) = std::env::var_os("FF09_COLUMN_OUTPUT") {
        let mut builder = DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            builder.mode(0o700);
        }
        let path = PathBuf::from(dir);
        builder.create(&path).unwrap();
        assert!(DIRECTORY.set(path).is_ok());
    }
}

pub(super) fn finish() {
    if let Some(dir) = DIRECTORY.get() {
        File::create_new(dir.join("complete"))
            .unwrap()
            .sync_all()
            .unwrap();
    }
}

fn prefix(column: &[BF], used: usize) -> bool {
    used <= column.len()
        && column[..used].iter().all(|x| x.0 == ONE)
        && column[used..].iter().all(|x| x.0 == 0)
}

fn put(w: &mut impl Write, x: u32) {
    w.write_all(&x.to_le_bytes()).unwrap();
}

fn get(r: &mut impl Read) -> u32 {
    let mut data = [0; 4];
    r.read_exact(&mut data).unwrap();
    u32::from_le_bytes(data)
}

fn emit(w: &mut impl Write, columns: &[&[BF]]) {
    for (i, column) in columns.iter().enumerate() {
        put(w, i as u32);
        assert!(column.len().is_multiple_of(BLOCK));
        for block in column.as_chunks::<BLOCK>().0 {
            if block.iter().all(|x| x.0 == block[0].0) {
                assert!(block[0].0 < P);
                put(w, block[0].0);
            } else {
                put(w, LITERAL);
                for x in block {
                    assert!(x.0 < P);
                    put(w, x.0);
                }
            }
        }
    }
}

// Independent cursor in the expanded column, including the last cell.
// Never print the contents of a mismatching private field element.
fn agrees(r: &mut impl Read, columns: &[&[BF]]) -> bool {
    for (i, column) in columns.iter().enumerate() {
        if get(r) != i as u32 || !column.len().is_multiple_of(BLOCK) {
            return false;
        }
        let mut start = 0;
        while start < column.len() {
            let word = get(r);
            let mut constant = true;
            for x in &column[start..start + BLOCK] {
                let v = if word == LITERAL { get(r) } else { word };
                if v >= P || v != x.0 {
                    return false;
                }
                constant &= v == column[start].0;
            }
            if constant && word == LITERAL {
                return false;
            }
            start += BLOCK;
        }
    }
    r.read(&mut [0]).unwrap() == 0
}

pub(super) fn save(
    shape: [u32; 8],
    mask: Option<usize>,
    used: Option<usize>,
    columns: &[&[BF]],
    cap: &[[u32; 8]],
    tops: &[u32],
) {
    let Some(dir) = DIRECTORY.get() else { return };
    let tag = shape[0];
    assert_eq!(columns.len(), shape[3] as usize);
    assert!(columns.iter().all(|c| c.len() == shape[2] as usize));
    let (selector, active) = match (mask, used) {
        (Some(i), Some(n)) if tag != 255 => {
            assert!(tops.is_empty() && prefix(columns[i], n));
            (u32::try_from(i).unwrap(), u32::try_from(n).unwrap())
        }
        (None, None) if tag == 255 => {
            assert_eq!(tops.len(), 8);
            (u32::MAX, 0)
        }
        _ => panic!("unexpected execute metadata"),
    };
    assert_eq!(cap.len(), 16);
    let mut header = vec![
        0x31433946,
        super::full_replay::BATCH as u32,
        (super::full_replay::BATCH >> 32) as u32,
    ];
    header.extend(shape);
    header.extend([selector, active]);
    header.extend(cap.as_flattened());
    header.extend(tops);
    let path = dir.join(format!("{tag}.le32"));
    let mut out = BufWriter::new(File::create_new(&path).unwrap());
    for &word in &header {
        put(&mut out, word);
    }
    emit(&mut out, columns);
    out.flush().unwrap();
    out.get_ref().sync_all().unwrap();
    drop(out);
    let mut input = BufReader::new(File::open(path).unwrap());
    assert!(header.iter().all(|&x| get(&mut input) == x) && agrees(&mut input, columns));
    eprintln!(
        "PASS physical columns {tag} selector {selector} active {active} rows {} width {}",
        shape[2], shape[3]
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn check_positions_not_just_weight() {
        let mut c = vec![BF(ONE); BLOCK + 2];
        c[BLOCK] = BF(0);
        c[BLOCK + 1] = BF(0);
        assert!(prefix(&c, BLOCK));
        assert!(!prefix(&c, BLOCK + 1));
        c.swap(BLOCK - 1, BLOCK);
        assert!(!prefix(&c, BLOCK));
        c.swap(BLOCK - 1, BLOCK);
        c[BLOCK] = BF(P);
        assert!(!prefix(&c, BLOCK));
        assert!(!prefix(&c, BLOCK + 3));
    }

    #[test]
    fn exact_column_boundaries() {
        let mut a = vec![BF(0); 2 * BLOCK];
        let b = vec![BF(ONE); 2 * BLOCK];
        a[BLOCK - 1] = BF(7);
        a[BLOCK] = BF(8);
        let mut data = Vec::new();
        emit(&mut data, &[&a, &b]);
        assert!(agrees(&mut data.as_slice(), &[&a, &b]));
        assert!(!agrees(&mut data.as_slice(), &[&b, &a]));
        a.swap(BLOCK - 1, BLOCK);
        assert!(!agrees(&mut data.as_slice(), &[&a, &b]));
        a.swap(BLOCK - 1, BLOCK);
        data.push(0);
        assert!(!agrees(&mut data.as_slice(), &[&a, &b]));
        data.pop();
        let last = data.len() - 4;
        data[last..].copy_from_slice(&LITERAL.to_le_bytes());
        data.extend(ONE.to_le_bytes().repeat(BLOCK));
        assert!(!agrees(&mut data.as_slice(), &[&a, &b]));
    }
}
