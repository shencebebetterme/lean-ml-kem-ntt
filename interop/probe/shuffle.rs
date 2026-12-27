// Appended inside the private AVX2 module. The original functions act on
// distinct nonzero tags, so a zero fill cannot masquerade as lane zero.
#[target_feature(enable = "avx2")]
pub(super) fn trace_shuffles() -> [[i16; 256]; 4] {
    let input = Array::from_fn(|i| Elem::new(u16::try_from(i + 1).unwrap()));
    core::array::from_fn(|stage| {
        let mut v = load(&input);
        for pair in v.chunks_exact_mut(2) {
            let (a, b) = (pair[0], pair[1]);
            (pair[0], pair[1]) = match stage {
                0 => swap_halves(a, b),
                1 => swap_quarters(a, b),
                2 => split_eighths(a, b),
                3 => join_eighths(a, b),
                _ => unreachable!(),
            };
        }
        store(v)
    })
}
