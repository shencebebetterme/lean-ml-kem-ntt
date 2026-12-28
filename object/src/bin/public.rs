//! Unmodified registry implementation. Only the public output for ACVP test seeds.
#![forbid(unsafe_code)]

use ml_kem::{DecapsulationKey, KeyExport, MlKem512, MlKem768, MlKem1024, Seed};
use std::io::{self, BufRead, Write};

fn public_key(rank: &str, hex: &str) -> Result<Vec<u8>, &'static str> {
    if hex.len() != 128 || !hex.is_ascii() {
        return Err("expected a 64-byte test seed");
    }
    let mut seed = Seed::default();
    for (i, slot) in seed.iter_mut().enumerate() {
        *slot = u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).map_err(|_| "bad seed")?;
    }
    macro_rules! public {
        ($p:ty) => {
            DecapsulationKey::<$p>::from_seed(seed)
                .encapsulation_key()
                .to_bytes()
                .to_vec()
        };
    }
    Ok(match rank {
        "2" => public!(MlKem512),
        "3" => public!(MlKem768),
        "4" => public!(MlKem1024),
        _ => return Err("bad rank"),
    })
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut out = io::BufWriter::new(io::stdout().lock());
    for line in io::stdin().lock().lines() {
        let line = line?;
        let mut words = line.split_ascii_whitespace();
        let (Some(id), Some(k), Some(seed), None) =
            (words.next(), words.next(), words.next(), words.next())
        else {
            return Err("expected case, rank and seed".into());
        };
        let bytes = public_key(k, seed)?;
        write!(out, "{} ", id.parse::<u32>()?)?;
        for b in bytes {
            write!(out, "{b:02x}")?;
        }
        writeln!(out)?;
    }
    out.flush()?;
    Ok(())
}
