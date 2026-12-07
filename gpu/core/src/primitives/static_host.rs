use crate::allocator::host::ConcurrentStaticHostAllocator;
use era_cudart::memory::{memory_copy, CudaHostAllocFlags, HostAllocation as CudaHostAllocation};
use era_cudart::result::CudaResult;
use era_cudart::slice::{CudaSlice, DeviceSlice};
use std::mem::{size_of, MaybeUninit};

pub type StaticPinnedBox<T> = Box<[T], ConcurrentStaticHostAllocator>;

pub fn alloc_static_pinned_vec<T>(len: usize) -> CudaResult<Vec<T, ConcurrentStaticHostAllocator>> {
    assert!(len > 0, "static pinned allocations must be non-empty");
    let bytes = len
        .checked_mul(size_of::<T>())
        .expect("static pinned allocation size overflow");
    assert!(
        bytes > 0,
        "zero-sized static pinned element types are unsupported"
    );
    let allocation = CudaHostAllocation::alloc(bytes, CudaHostAllocFlags::DEFAULT)?;
    // These boxed slices own a dedicated pinned allocation each, so they do not need chunked
    // reuse. Use 1-byte chunks to make the allocator's bookkeeping match the exact byte size.
    let allocator = ConcurrentStaticHostAllocator::new([allocation], 0);
    Ok(Vec::with_capacity_in(len, allocator))
}

pub fn alloc_static_pinned_box_from_slice<T: Copy>(values: &[T]) -> CudaResult<StaticPinnedBox<T>> {
    let mut allocation = alloc_static_pinned_vec(values.len())?;
    allocation.extend_from_slice(values);
    Ok(allocation.into_boxed_slice())
}

/// Copy initialized device values after the producing stream has completed its writes.
pub fn copy_static_pinned_from_device<T: Copy>(
    source: &DeviceSlice<T>,
) -> CudaResult<StaticPinnedBox<T>> {
    let mut host = alloc_static_pinned_vec(source.len().max(1))?;
    if !source.is_empty() {
        // SAFETY: MaybeUninit<T> preserves T's size and alignment. The borrowed device address
        // and its element count are unchanged, and the transfer reads only initialized values.
        let device = unsafe {
            DeviceSlice::from_raw_parts(source.as_ptr().cast::<MaybeUninit<T>>(), source.len())
        };
        // SAFETY: a successful blocking CUDA device-to-host copy fills the entire requested slice.
        unsafe {
            initialize_from_copy(&mut host, source.len(), |destination| {
                memory_copy(destination, device)
            })?;
        }
    }
    Ok(host.into_boxed_slice())
}

/// # Safety
/// On success, the synchronous copy must have initialized every supplied slot with a valid T.
unsafe fn initialize_from_copy<T: Copy, A: std::alloc::Allocator, E>(
    host: &mut Vec<T, A>,
    len: usize,
    copy: impl FnOnce(&mut [MaybeUninit<T>]) -> Result<(), E>,
) -> Result<(), E> {
    assert!(host.is_empty() && len <= host.capacity());
    copy(&mut host.spare_capacity_mut()[..len])?;
    // SAFETY: the private caller's synchronous transfer initializes every destination on success.
    unsafe { host.set_len(len) };
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::num::NonZeroU32;

    #[test]
    fn synchronous_copy_publishes_the_complete_prefix() {
        let mut rows = Vec::with_capacity(3);
        let values = [NonZeroU32::new(1).unwrap(), NonZeroU32::new(2).unwrap()];
        // SAFETY: the closure initializes both supplied slots before success.
        unsafe {
            initialize_from_copy(&mut rows, 2, |out| {
                out.write_copy_of_slice(&values);
                Ok::<_, ()>(())
            })
        }
        .unwrap();
        assert_eq!(rows, values);
    }

    #[test]
    fn interrupted_copy_keeps_partial_storage_unpublished() {
        let mut rows = Vec::with_capacity(2);
        // SAFETY: this closure always returns an error and cannot publish any elements.
        let result = unsafe {
            initialize_from_copy(&mut rows, 2, |out| {
                out[0].write(NonZeroU32::new(1).unwrap());
                Err("copy interrupted")
            })
        };
        assert_eq!(result, Err("copy interrupted"));
        assert!(rows.is_empty());
    }
}
