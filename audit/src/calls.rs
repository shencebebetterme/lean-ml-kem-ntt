//! Check the parts before and after the arithmetic spans. An indirect
//! call is represented by its opcode, normalized displacement, and a
//! target tag checked against the object or dynamic relocation.
use super::{REGIONS, Region, Result, matches_symbol};
use object::{
    Object, ObjectSymbol, ObjectSymbolTable, Relocation, RelocationFlags, RelocationTarget,
    SymbolKind, elf,
};

pub(super) fn wrappers(linked: bool) -> Vec<(u64, Region)> {
    let mut spans = Vec::new();
    for (r, size, entry, exit) in [
        (&REGIONS[0], 0x960, "forward.entry", "forward.exit"),
        (&REGIONS[1], 0xb39, "inverse.entry", "inverse.exit"),
        (&REGIONS[2], 0x7e0, "canonical.entry", "canonical.exit"),
    ] {
        if linked && r.name == "inverse" {
            continue;
        }
        let region = |name, span| Region {
            name,
            span,
            prefix: r.prefix,
            table_bytes: 0,
        };
        spans.push((size, region(entry, 0..r.span.start)));
        spans.push((size, region(exit, r.span.end..size as usize)));
    }
    spans
}

pub(super) fn is_wrapper(region: &Region) -> bool {
    region.name.ends_with(".entry") || region.name.ends_with(".exit")
}

const MEMCPY: &[u8] = &[1, 0];
const CANONICAL: &[u8] = &[2, 0];

pub(super) fn archive_target(file: &object::File<'_>, r: Relocation) -> Result<&'static [u8]> {
    if r.has_implicit_addend()
        || r.addend() != -4
        || r.flags()
            != (RelocationFlags::Elf {
                r_type: elf::R_X86_64_GOTPCREL,
            })
    {
        return Err("expected GOTPCREL call with addend -4".into());
    }
    let RelocationTarget::Symbol(index) = r.target() else {
        return Err("call has no symbol".into());
    };
    let sym = file.symbol_by_index(index)?;
    if sym.is_undefined() && sym.name()? == "memcpy" {
        return Ok(MEMCPY);
    }
    if sym.kind() == SymbolKind::Text
        && !sym.is_undefined()
        && matches_symbol(sym.name()?, REGIONS[2].prefix)
    {
        return Ok(CANONICAL);
    }
    Err("unrecognized call symbol".into())
}

pub(super) fn linked_target(file: &object::File<'_>, slot: u64) -> Result<&'static [u8]> {
    super::linked::check_slot(file, slot)?;
    let mut relocs = file
        .dynamic_relocations()
        .ok_or("missing dynamic relocations")?
        .filter(|(addr, _)| *addr == slot);
    let (_, r) = relocs.next().ok_or("no dynamic relocation at call slot")?;
    if relocs.next().is_some() || r.has_implicit_addend() {
        return Err("expected a single explicit dynamic relocation".into());
    }
    match r.flags() {
        RelocationFlags::Elf {
            r_type: elf::R_X86_64_GLOB_DAT,
        } if r.addend() == 0 => {
            let RelocationTarget::Symbol(index) = r.target() else {
                return Err("missing imported function".into());
            };
            let table = file.dynamic_symbol_table().ok_or("no dynamic symbols")?;
            let sym = table.symbol_by_index(index)?;
            if sym.is_undefined() && sym.name()? == "memcpy" {
                return Ok(MEMCPY);
            }
        }
        RelocationFlags::Elf {
            r_type: elf::R_X86_64_RELATIVE,
        } if r.target() == RelocationTarget::Absolute => {
            let addr = u64::try_from(r.addend())?;
            if file.symbols().any(|sym| {
                sym.address() == addr
                    && sym.kind() == SymbolKind::Text
                    && !sym.is_undefined()
                    && sym
                        .name()
                        .is_ok_and(|s| matches_symbol(s, REGIONS[2].prefix))
            }) {
                return Ok(CANONICAL);
            }
        }
        _ => {}
    }
    Err("unexpected dynamic call binding".into())
}
