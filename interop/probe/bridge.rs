//! Appended to the private crate root in a disposable, hash-checked build tree.
//! All inputs to this harness are public deterministic test data.
use crate::algebra::{
    BaseField, Elem, Ntt, NttInverse, NttPolynomial, NttVector, Polynomial, Vector,
    multiply_accumulate, prepare, probe_avx, probe_gamma,
};
use array::{
    Array, ArraySize,
    sizes::{U1, U2, U3, U4, U256},
};
use module_lattice::{
    MultiplyNtt,
    montgomery::{self, MontgomeryField, Zetas},
};

pub type Coefficients = [u16; 256];
pub type Trace = [[i16; 256]; 7];
pub type Pair = (Coefficients, Coefficients);

const Z: Zetas<i16, 128> = Zetas::<i16, 128>::new(BaseField::MONTGOMERY, 17);

fn elements(xs: &Coefficients) -> Array<Elem, U256> {
    assert!(xs.iter().all(|&x| x < 3329));
    Array::from_fn(|i| Elem::new(xs[i]))
}

fn coefficients(xs: &Array<Elem, U256>) -> Coefficients {
    core::array::from_fn(|i| xs[i].0)
}

pub fn tables() -> ([i16; 128], [i16; 128], [u16; 128], [i16; 4]) {
    let (z, z_inv, scale, scale_inv) = montgomery::probe_tables(&Z);
    let p = BaseField::MONTGOMERY;
    (
        z,
        z_inv,
        core::array::from_fn(probe_gamma),
        [scale, scale_inv, p.qinv(), p.r2()],
    )
}

pub fn shuffles() -> Option<[[i16; 256]; 4]> {
    crate::algebra::probe_shuffles()
}

pub fn transform(xs: &Coefficients, inverse: bool) -> (Trace, Option<Trace>, Coefficients) {
    let f = elements(xs);
    let mut trace = [[0; 256]; 7];
    // Compare the traced copy, original portable function and the original
    // ml-kem entry point (including runtime SIMD dispatch if available).
    let (traced, portable, dispatched) = if inverse {
        (
            montgomery::trace_ntt_inverse(&mut trace, &f, &Z),
            montgomery::ntt_inverse(&f, &Z),
            NttPolynomial::new(f).ntt_inverse().0,
        )
    } else {
        (
            montgomery::trace_ntt(&mut trace, &f, &Z),
            montgomery::ntt(&f, &Z),
            Polynomial::new(f).ntt().0,
        )
    };
    assert_eq!(traced, portable, "trace changed the result");
    assert_eq!(
        dispatched, portable,
        "dispatched and portable transforms differ"
    );
    let packed = probe_avx(&f, inverse).map(|(stages, answer)| {
        assert_eq!(answer, dispatched, "AVX2 trace changed the result");
        stages
    });
    (trace, packed, coefficients(&dispatched))
}

pub fn convolution(x: &Coefficients, y: &Coefficients) -> Coefficients {
    let x = Polynomial::new(elements(x)).ntt();
    let y = Polynomial::new(elements(y)).ntt();
    let product = BaseField::multiply_ntt(&x, &y);
    coefficients(&product.ntt_inverse().0)
}

fn products<K: ArraySize>(pairs: &[Pair]) -> (Coefficients, Coefficients) {
    let a = NttVector::<K>::new(Array::from_fn(|i| {
        NttPolynomial::new(elements(&pairs[i].0))
    }));
    let b = NttVector::<K>::new(Array::from_fn(|i| {
        NttPolynomial::new(elements(&pairs[i].1))
    }));
    let mac = multiply_accumulate(&a, &prepare(&b));

    // Interpret the same inputs as coefficients. Exercise the vector NTT,
    // preparation, wide accumulation and a single dispatched inverse.
    let x = Vector::<K>::new(Array::from_fn(|i| Polynomial::new(elements(&pairs[i].0))));
    let y = Vector::<K>::new(Array::from_fn(|i| Polynomial::new(elements(&pairs[i].1))));
    let dot = multiply_accumulate(&x.ntt(), &prepare(&y.ntt())).ntt_inverse();
    (coefficients(&mac.0), coefficients(&dot.0))
}

pub fn mac_and_dot(pairs: &[Pair]) -> (Coefficients, Coefficients) {
    match pairs.len() {
        1 => products::<U1>(pairs),
        2 => products::<U2>(pairs),
        3 => products::<U3>(pairs),
        4 => products::<U4>(pairs),
        _ => panic!("K must be in 1..=4"),
    }
}
