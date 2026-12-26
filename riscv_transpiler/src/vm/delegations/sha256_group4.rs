use super::*;
use common_constants::{sha256_group4::ROUND_CONSTANTS, SHA256_GROUP4_CSR_REGISTER};

/// The write order is also the snapshot order and the indirect column order.
pub(crate) fn addresses(
    rom_end: usize,
    ram_limit: usize,
    [state, schedule, group]: [u32; 3],
) -> [u32; 24] {
    assert!(group < 16, "SHA-256 group outside 0..16");
    let limit = ram_limit.min(1 << 30);
    for (base, len) in [(state, 32), (schedule, 64)] {
        assert!(base.is_multiple_of(len), "unaligned SHA-256 buffer");
        assert!(base as usize >= rom_end, "SHA-256 buffer in ROM");
        assert!(
            u64::from(base) + u64::from(len) <= limit as u64,
            "SHA-256 buffer outside RAM"
        );
    }
    assert!(
        state + 32 <= schedule || schedule + 64 <= state,
        "overlapping SHA-256 buffers"
    );
    std::array::from_fn(|i| {
        if i < 8 {
            state + 4 * i as u32
        } else {
            schedule + 4 * (i as u32 - 8)
        }
    })
}

/// FIPS 180-4 compression with a sliding schedule. Feed-forward belongs to the guest.
/// Advance the schedule on every call, including groups 12..15.
pub fn apply(words: &mut [u32; 24], group: u32) {
    let (state, schedule) = words.split_first_chunk_mut::<8>().unwrap();
    for &k in &ROUND_CONSTANTS.as_chunks::<4>().0[group as usize] {
        let [a, b, c, d, e, f, g, h] = *state;
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ (!e & g);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t1 = h
            .wrapping_add(s1)
            .wrapping_add(ch)
            .wrapping_add(k)
            .wrapping_add(schedule[0]);
        let t2 = s0.wrapping_add(maj);
        *state = [t1.wrapping_add(t2), a, b, c, d.wrapping_add(t1), e, f, g];

        let x = schedule[1];
        let y = schedule[14];
        let sigma0 = x.rotate_right(7) ^ x.rotate_right(18) ^ (x >> 3);
        let sigma1 = y.rotate_right(17) ^ y.rotate_right(19) ^ (y >> 10);
        let next = schedule[0]
            .wrapping_add(sigma0)
            .wrapping_add(schedule[9])
            .wrapping_add(sigma1);
        schedule.copy_within(1.., 0);
        schedule[15] = next;
    }
}

#[inline(never)]
pub(crate) fn call<C: Counters, S: Snapshotter<C>, R: RAM, E: ExecutionObserver<C>>(
    state: &mut State<C>,
    ram: &mut R,
    snapshotter: &mut S,
) {
    let regs = [10, 11, 12].map(|r| read_register::<C, 3>(state, r));
    let addrs = addresses(R::ROM_BYTE_SIZE, ram.ram_byte_limit(), regs);
    touch_x0::<C, 2>(state);
    let mut words = addrs.map(|addr| ram.peek_word(addr));
    apply(&mut words, regs[2]);
    let ts = state.timestamp | 3;
    for (addr, value) in addrs.into_iter().zip(words) {
        let (prev, old) = ram.write_word(addr, value, ts);
        snapshotter.append_memory_read(addr, old, prev, ts);
    }
    state.counters.bump_sha256_group4(1);
    E::on_delegation(state, SHA256_GROUP4_CSR_REGISTER, 1);
    default_increase_pc(state);
    increment_family_counter::<C, ADD_SUB_LUI_AUIPC_MOP_CIRCUIT_FAMILY_IDX>(state);
}
