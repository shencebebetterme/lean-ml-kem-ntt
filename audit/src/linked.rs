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

// Rust monomorphizes EncryptionKey::to_bytes three times. The observed
// symbol lengths and instruction boundaries are stable for this build.
// Each loop includes the input LEA and any alignment NOPs. Each tail
// copies the two 16-byte halves of rho from their actual struct offsets.
pub(super) fn encoders() -> Vec<(u64, Region)> {
    const ENCODE: &str = "_ZN6ml_kem3pke22EncryptionKey$LT$P$GT$8to_bytes17h";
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
