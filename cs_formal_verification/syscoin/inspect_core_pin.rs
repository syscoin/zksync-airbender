
// The borrowed input stays alive for the entire call and the separate
// output buffer contains exactly 64 writable bytes.
fn dispatch(wire: &[u8]) -> Option<[u8; 64]> {
    let mut answer = [0x5au8; 64];
    // SAFETY: distinct live slices and the precise input length as above.
    if unsafe { sysnat_verify(wire.as_ptr(), wire.len(), answer.as_mut_ptr()) } {
        Some(answer)
    } else {
        assert_eq!(answer, [0x5a; 64]);
        None
    }
}
fn main() {
    let file = std::env::args().nth(1).unwrap();
    let raw = std::fs::read("fixtures/native/erc20_320.le32").unwrap();
    let (chunks, tail) = raw.as_chunks::<4>();
    assert!(tail.is_empty());
    let words: Vec<u32> = chunks.iter().copied().map(u32::from_le_bytes).collect();
    let wire = thread::Builder::new().stack_size(1 << 27)
        .spawn(move || native_sidecar::encode(&words)).unwrap().join().unwrap().unwrap();
    assert_eq!(wire.len(), 1_272_278);
    let receipt = dispatch(&wire).expect("historical control must be accepted");
    let id = receipt.iter().map(|b| format!("{b:02x}")).collect::<String>();
    println!("HISTORICAL {} {}", wire.len(), id);
    assert_eq!(&id[..64],"ff09ebc1e29e9640af5e393a7cb85d8747eaf8426188ff36fe96e3f1b57a9ee3");
    eprintln!("CONTROL empty");
    assert!(dispatch(&[]).is_none());
    eprintln!("CONTROL nine-byte mock");
    assert!(dispatch(&[0x4e,0x43,0x0c,0x04,0x80,0,0,0,3]).is_none());
    eprintln!("CONTROL truncated");
    assert!(dispatch(&wire[..wire.len()-1]).is_none());
    std::fs::write(file, wire).unwrap();
    println!("PASS empty, mock and truncated inputs refused without writing a receipt");
}
