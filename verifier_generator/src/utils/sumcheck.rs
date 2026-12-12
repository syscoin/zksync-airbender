use proc_macro2::TokenStream;
use quote::quote;

use crate::field_wrapper::FieldWrapper;

pub fn generate_sumcheck_helpers<MW: FieldWrapper>() -> TokenStream {
    let quartic_struct = MW::quartic_struct();
    let quartic_zero = MW::quartic_zero();
    let quartic_one = MW::quartic_one();

    let fma_result = MW::add_assign_product(quote! { result }, quote! { value }, quote! { weight });
    let sub_left_right = MW::sub_assign(quote! { left }, quote! { right });
    let mul_right_c = MW::mul_assign(quote! { right }, quote! { c });

    quote! {
        #[inline(always)]
        pub fn dot_eq<const N: usize>(values: &[#quartic_struct; N], eq: &[#quartic_struct; N]) -> #quartic_struct {
            let mut result = #quartic_zero;
            for i in 0..N {
                let value = unsafe { *values.get_unchecked(i) };
                let weight = unsafe { *eq.get_unchecked(i) };
                #fma_result;
            }
            result
        }

        #[doc = " LSB-first eq table over a claim point in plain VARIABLE order"]
        #[doc = " (the LSB-binding convention): table index bit `b` pairs with"]
        #[doc = " `challenges[b]`, matching the prover's `make_eq_table_lsb_first`."]
        #[inline(always)]
        pub fn make_eq_poly<const M: usize, const N: usize>(
            challenges: &[#quartic_struct; M],
            buf: &mut LazyVec<#quartic_struct, N>,
        ) {
            assert_eq!(N, 1 << M);
            unsafe { buf.set_unchecked(0, #quartic_one) };
            if M > 0 {
                // The root is one: write its children directly, avoiding 1*c.
                let right = unsafe { *challenges.get_unchecked(0) };
                let mut left = #quartic_one;
                #sub_left_right;
                unsafe {
                    buf.set_unchecked(0, left);
                    buf.set_unchecked(1, right);
                }
                let mut size = 2usize;
                for idx in 1..M {
                    let c = unsafe { *challenges.get_unchecked(idx) };
                    let half = size;
                    for i in (0..half).rev() {
                        let prev = unsafe { *buf.get_unchecked(i) };
                        let mut right = prev;
                        #mul_right_c;
                        let mut left = prev;
                        // prev*(1-c) = prev - prev*c, in the same field.
                        #sub_left_right;
                        unsafe {
                            buf.set_unchecked(i, left);
                            buf.set_unchecked(i + half, right);
                        }
                    }
                    size *= 2;
                }
            }
            unsafe { buf.set_len(N) };
        }
    }
}
