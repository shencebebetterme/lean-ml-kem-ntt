//! Compare the release test executable with Lean rows, after static linking.
//! The loader is outside the model. Read the file-backed PT_LOAD data.
use super::{Region, Result};
use object::{Object, ObjectSegment, SegmentFlags, elf};

/// Require the named interval to be backed by one loadable file range.
pub(super) fn mapped<'a>(
    file: &object::File<'a>,
    address: u64,
    width: usize,
    text: bool,
) -> Result<&'a [u8]> {
    segment(
        file,
        address,
        width,
        elf::PF_R | if text { elf::PF_X } else { 0 },
    )
}

pub(super) fn check_slot(file: &object::File<'_>, address: u64) -> Result<()> {
    segment(file, address, 8, elf::PF_R | elf::PF_W)?;
    Ok(())
}

fn segment<'a>(
    file: &object::File<'a>,
    address: u64,
    width: usize,
    expected: u32,
) -> Result<&'a [u8]> {
    let mut data = None;
    for segment in file.segments() {
        if let Some(bytes) = segment.data_range(address, width as u64)? {
            if segment.flags() != (SegmentFlags::Elf { p_flags: expected }) {
                return Err("unexpected segment permissions".into());
            }
            if data.replace(bytes).is_some() {
                return Err("ambiguous load range".into());
            }
        }
    }
    data.ok_or_else(|| "no file-backed load range".into())
}

const ENCODE: &str = "_ZN6ml_kem3pke22EncryptionKey$LT$P$GT$8to_bytes17h";

// Rust monomorphizes EncryptionKey::to_bytes three times. The observed
// symbol lengths and instruction boundaries are stable for this build.
// Each loop includes the input LEA and any alignment NOPs. Each tail
// copies the two 16-byte halves of rho from their actual struct offsets.
pub(super) fn encoders() -> Vec<(u64, Region)> {
    let mut spans = Vec::new();
    for (size, rows, tail) in [
        (0x1ef, &[0x2c..0x8a, 0xfa..0x15a][..], 0x1bf),
        (0x29f, &[0x2c..0x7a, 0xea..0x14a, 0x1b3..0x20a][..], 0x26f),
        (
            0x36f,
            &[0x2c..0x8a, 0xfa..0x15a, 0x1c3..0x21a, 0x283..0x2da][..],
            0x33f,
        ),
    ] {
        let region = |name, span| Region {
            name,
            prefix: ENCODE,
            span,
            table_bytes: 0,
        };
        for span in rows {
            spans.push((size, region("encode", span.clone())));
        }
        spans.push((size, region("rho", tail..tail + 30)));
    }
    spans
}
// Rust 1.95.0 hoists the row pointer and the counter reset away from the
// vectorized loop. The zero-displacement row at rank 3 sets the counter
// first. Later rows load the mask into XMM2 before entering the loop.
// For each row record (pointer, reset, optional mask load, loop head).
pub(super) fn sse_encoders() -> Vec<(u64, Region)> {
    let mut spans = Vec::new();
    let first = (0x18, 0x24, None, 0x40);
    let second = (0xca, 0x12e, Some(0x141), 0x150);
    for (size, rows, tail) in [
        (0x26f, &[first, second][..], 0x23f),
        (
            0x34f,
            &[
                (0x2c, 0x1d, None, 0x30),
                (0xb0, 0x114, Some(0x127), 0x130),
                (0x1b6, 0x213, Some(0x226), 0x230),
            ][..],
            0x31f,
        ),
        (
            0x46f,
            &[
                first,
                second,
                (0x1d6, 0x233, Some(0x246), 0x250),
                (0x2d6, 0x333, Some(0x346), 0x350),
            ][..],
            0x43f,
        ),
    ] {
        let mut push = |name, span| {
            spans.push((
                size,
                Region {
                    name,
                    prefix: ENCODE,
                    span,
                    table_bytes: 0,
                },
            ))
        };
        for &(pointer, reset, mask, start) in rows {
            let length = if reset < pointer {
                push("sse", reset..reset + 2);
                push("sse", pointer..pointer + 3);
                128
            } else {
                push("sse", pointer..pointer + 7);
                push("sse", reset..reset + 3);
                if let Some(addr) = mask {
                    push("sse", addr..addr + 8);
                    134
                } else {
                    138
                }
            };
            push("sse", start..start + length);
        }
        push("rho", tail..tail + 30);
    }
    spans
}
