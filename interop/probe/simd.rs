// Appended inside algebra::montgomery in the disposable source tree.

#[allow(
    unsafe_code,
    reason = "AVX2 runtime dispatch with the crate's CPU check"
)]
pub(crate) fn probe_avx(
    input: &Array<Elem, U256>,
    inverse: bool,
) -> Option<([[i16; 256]; 7], Array<Elem, U256>)> {
    #[cfg(all(
        any(target_arch = "x86", target_arch = "x86_64"),
        target_feature = "sse2"
    ))]
    if avx2_cpuid::get() {
        let mut trace = [[0; 256]; 7];
        // SAFETY: these functions require exactly the feature checked above.
        let answer = unsafe {
            if inverse {
                avx2::trace_ntt_inverse(input, &mut trace)
            } else {
                avx2::trace_ntt(input, &mut trace).0
            }
        };
        return Some((trace, answer));
    }
    let _ = (input, inverse);
    None
}

#[allow(
    unsafe_code,
    reason = "AVX2 runtime dispatch with the crate's CPU check"
)]
pub(crate) fn probe_shuffles() -> Option<[[i16; 256]; 4]> {
    #[cfg(all(
        any(target_arch = "x86", target_arch = "x86_64"),
        target_feature = "sse2"
    ))]
    if avx2_cpuid::get() {
        // SAFETY: the shuffle probe requires exactly the feature checked above.
        return Some(unsafe { avx2::trace_shuffles() });
    }
    None
}
