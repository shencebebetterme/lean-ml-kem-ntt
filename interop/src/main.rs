//! Generate deterministic public records for the Lean differential checker.
#![forbid(unsafe_code)]

use ml_kem::lean_probe::{self, Coefficients, Pair};
use std::fmt::{Display, Write};

fn csv(xs: &[impl Display]) -> String {
    let mut out = String::new();
    for (i, x) in xs.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        write!(out, "{x}").unwrap();
    }
    out
}

fn emit(label: &str, x: &Coefficients) {
    for (kind, inv) in [("fwd", false), ("inv", true)] {
        let (stages, packed, output) = lean_probe::transform(x, inv);
        let mut line = format!("{kind} {label} {}", csv(x));
        for ys in stages.into_iter().chain(packed.into_iter().flatten()) {
            write!(line, " {}", csv(&ys)).unwrap();
        }
        println!("{line} {}", csv(&output));
    }
}

struct Samples(u64);

impl Samples {
    fn vector(&mut self) -> Coefficients {
        std::array::from_fn(|_| {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            u16::try_from(self.0 % 3329).unwrap()
        })
    }
}

fn products(label: &str, pairs: &[Pair; 4]) {
    for k in 1..=4 {
        let mut line = format!("mac{k} {label}");
        for (a, b) in &pairs[..k] {
            write!(line, " {} {}", csv(a), csv(b)).unwrap();
        }
        let (mac, dot) = lean_probe::mac_and_dot(&pairs[..k]);
        println!("{line} {} {}", csv(&mac), csv(&dot));
    }
    let (x, y) = &pairs[0];
    println!(
        "conv {label} {} {} {}",
        csv(x),
        csv(y),
        csv(&lean_probe::convolution(x, y))
    );
}

fn main() {
    let all = match std::env::args().skip(1).collect::<Vec<_>>().as_slice() {
        [] => false,
        [flag] if flag == "--all" => true,
        _ => panic!("usage: ntt-oracle [--all]"),
    };
    #[cfg(all(
        any(target_arch = "x86", target_arch = "x86_64"),
        target_feature = "sse2"
    ))]
    let has_avx2 = std::is_x86_feature_detected!("avx2");
    #[cfg(not(all(
        any(target_arch = "x86", target_arch = "x86_64"),
        target_feature = "sse2"
    )))]
    let has_avx2 = false;
    println!("ntt-v3 avx2={has_avx2}");
    let (z, z_inv, g, scale) = lean_probe::tables();
    let mut tables = format!(
        "tables constants {} {} {} {}",
        csv(&z),
        csv(&z_inv),
        csv(&g),
        csv(&scale)
    );
    let shuffles = lean_probe::shuffles();
    assert_eq!(has_avx2, shuffles.is_some());
    if let Some(origins) = shuffles {
        for row in origins {
            write!(tables, " {}", csv(&row)).unwrap();
        }
    }
    println!("{tables}");
    let unit = |k: usize| std::array::from_fn(|i| u16::from(i == k));
    emit("zero", &[0; 256]);
    emit("ones", &[1; 256]);
    emit("max", &[3328; 256]);
    emit(
        "alternating",
        &std::array::from_fn(|i| if i % 2 == 0 { 0 } else { 3328 }),
    );
    emit("ramp", &std::array::from_fn(|i| u16::try_from(i).unwrap()));
    emit(
        "middle",
        &std::array::from_fn(|i| 1664 + u16::from(i % 2 != 0)),
    );
    for i in 0..256 {
        if all || [0, 1, 2, 31, 32, 127, 128, 255].contains(&i) {
            emit(&format!("basis-{i}"), &unit(i));
        }
    }
    products("wrap", &[(unit(255), unit(1)); 4]);
    products("max", &[([3328; 256], [3328; 256]); 4]);
    let mut samples = Samples(0x6d6c_6b65_6d2d_6e74);
    for i in 0..if all { 32 } else { 4 } {
        let label = format!("sample-{i}");
        emit(&label, &samples.vector());
        products(
            &label,
            &std::array::from_fn(|_| (samples.vector(), samples.vector())),
        );
    }
}
