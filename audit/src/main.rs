#![forbid(unsafe_code)]
//! Read the locked rlib without GNU tools or the Python ELF parser. Decode
//! whole functions from their symbols before comparing the interval rows
//! emitted from the compiled Lean declarations in tests/Rows.lean. The
//! linked check resolves the actual RIP displacements in the public client.

mod calls;
mod linked;

use iced_x86::{Decoder, DecoderOptions, FlowControl, Instruction, Mnemonic, Register};
use object::{
    Architecture, BinaryFormat, Object, ObjectKind, ObjectSection, ObjectSymbol, Relocation,
    RelocationFlags, RelocationTarget, SectionFlags, SymbolKind, elf, read::archive::ArchiveFile,
};
use std::{
    collections::{BTreeMap, BTreeSet},
    env, fs,
    io::{self, Read},
    ops::Range,
};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

struct Region {
    name: &'static str,
    prefix: &'static str,
    span: Range<usize>,
    // LEA takes the address of an array. Its extent comes from the
    // subsequent loop, while a direct operand has an ISA-defined width.
    table_bytes: usize,
}

const REGIONS: [Region; 6] = [
    Region {
        name: "forward",
        prefix: "_ZN6ml_kem7algebra10montgomery4avx23ntt17h",
        span: 0x23..0x92f,
        table_bytes: 512,
    },
    Region {
        name: "inverse",
        prefix: "_ZN6ml_kem7algebra10montgomery4avx211ntt_inverse17h",
        span: 0x25..0xb06,
        table_bytes: 512,
    },
    Region {
        name: "canonical",
        prefix: "_ZN14module_lattice10montgomery12canonicalize17h",
        span: 0xa..0x7d8,
        table_bytes: 0,
    },
    Region {
        name: "prepare",
        prefix: "_ZN6ml_kem7algebra10montgomery11PreparedNtt3new8new_avx217h",
        span: 0x1b..0xf1,
        table_bytes: 256,
    },
    Region {
        name: "accumulate",
        prefix: "_ZN6ml_kem7algebra10montgomery10accumulate15accumulate_avx217h",
        span: 0x7..0x2e2,
        table_bytes: 0,
    },
    Region {
        name: "addition",
        prefix: "_ZN14module_lattice10montgomery3add17h",
        span: 0xb..0x3e8,
        table_bytes: 0,
    },
];

fn matches_symbol(name: &str, prefix: &str) -> bool {
    name.strip_prefix(prefix)
        .and_then(|s| s.strip_suffix('E'))
        .is_some_and(|s| s.len() == 16 && s.bytes().all(|b| b.is_ascii_hexdigit()))
}

fn object_bytes(raw: &[u8]) -> Result<&[u8]> {
    let archive = ArchiveFile::parse(raw)?;
    let mut member = None;
    for item in archive.members() {
        let item = item?;
        if item.name().ends_with(b".o") && member.replace(item.data(raw)?).is_some() {
            return Err("ambiguous archive members".into());
        }
    }
    member.ok_or("missing object in rlib".into())
}

fn require_flags<'a>(section: &impl ObjectSection<'a>, executable: bool) -> Result<()> {
    let SectionFlags::Elf { sh_flags } = section.flags() else {
        return Err("missing section flags".into());
    };
    let mask = elf::SHF_ALLOC | elf::SHF_EXECINSTR | elf::SHF_WRITE | elf::SHF_COMPRESSED;
    let expected = elf::SHF_ALLOC | if executable { elf::SHF_EXECINSTR } else { 0 };
    if sh_flags & u64::from(mask) != u64::from(expected) {
        return Err("unexpected ELF section permissions or compression".into());
    }
    Ok(())
}

// For an ELF PC32 displacement the linker writes S + A - P. At execution
// the CPU adds the address *after* the instruction. Use the decoder's
// displacement offset, rather than assuming that the field ends the row.
fn resolve<'a>(
    file: &object::File<'a>,
    rel: Relocation,
    rip_bias: usize,
    width: usize,
) -> Result<&'a [u8]> {
    if rel.flags()
        != (RelocationFlags::Elf {
            r_type: elf::R_X86_64_PC32,
        })
        || rel.has_implicit_addend()
        || width == 0
        || !width.is_multiple_of(2)
    {
        return Err("expected an explicit PC32 reference to whole words".into());
    }
    let RelocationTarget::Symbol(target) = rel.target() else {
        return Err("missing relocation symbol".into());
    };
    let symbol = file.symbol_by_index(target)?;
    let section = file.section_by_index(symbol.section_index().ok_or("undefined constant")?)?;
    require_flags(&section, false)?;
    let address = i128::from(symbol.address()) + i128::from(rel.addend()) + rip_bias as i128;
    section
        .data_range(address.try_into()?, width as u64)?
        .ok_or("constant extends past section".into())
}

fn literal_width(region: &Region, ins: &Instruction) -> usize {
    if ins.mnemonic() == Mnemonic::Lea {
        region.table_bytes
    } else {
        ins.memory_size().size()
    }
}

fn literal<'a>(
    file: &object::File<'a>,
    region: &Region,
    decoder: &Decoder<'_>,
    ins: &Instruction,
    relocs: &mut BTreeMap<usize, Relocation>,
) -> Result<&'a [u8]> {
    if !ins.is_ip_rel_memory_operand() {
        return Ok(&[]);
    }
    let offsets = decoder.get_constant_offsets(ins);
    if ins.memory_base() != Register::RIP
        || offsets.displacement_size() != 4
        || ins.ip_rel_memory_address() != ins.next_ip()
    {
        return Err("unexpected IP-relative displacement".into());
    }
    let field = ins.ip() as usize + offsets.displacement_offset();
    let rel = relocs.remove(&field).ok_or("missing PC32 relocation")?;
    resolve(
        file,
        rel,
        ins.len() - offsets.displacement_offset(),
        literal_width(region, ins),
    )
}

fn check_row(row: &str, name: &str, code: &[u8], data: &[u8]) -> Result<()> {
    let mut fields = row.split('\t');
    if fields.next() != Some(name) {
        return Err("wrong region".into());
    }
    let bytes = code.iter().map(u8::to_string).collect::<Vec<_>>().join(",");
    if fields.next() != Some(&bytes) {
        return Err("instruction bytes or boundary differ".into());
    }
    let words = data
        .chunks_exact(2)
        .map(|p| u16::from_le_bytes([p[0], p[1]]).to_string())
        .collect::<Vec<_>>()
        .join(",");
    if fields.next() != Some(&words) || fields.next().is_some() {
        return Err(if name.ends_with(".entry") || name.ends_with(".exit") {
            "call target differs"
        } else {
            "referenced words differ"
        }
        .into());
    }
    Ok(())
}

#[derive(Default)]
struct Stats {
    instructions: usize,
    bytes: usize,
    calls: usize,
    relocations: usize,
    words: usize,
    branches: usize,
}

fn verify(
    file: &object::File<'_>,
    region: &Region,
    rows: &mut std::str::Lines<'_>,
    stats: &mut Stats,
    function_size: Option<u64>,
) -> Result<()> {
    let linked = file.kind() != ObjectKind::Relocatable;
    let mut symbols = file.symbols().filter(|s| {
        s.kind() == SymbolKind::Text
            && function_size.is_none_or(|size| s.size() == size)
            && s.name()
                .is_ok_and(|name| matches_symbol(name, region.prefix))
    });
    let symbol = symbols.next().ok_or("missing text symbol")?;
    if symbols.next().is_some() {
        return Err("ambiguous text symbol".into());
    }
    let section = file.section_by_index(symbol.section_index().ok_or("undefined function")?)?;
    require_flags(&section, true)?;
    let body = section
        .data_range(symbol.address(), symbol.size())?
        .ok_or("truncated function")?;
    let offset = symbol
        .address()
        .checked_sub(section.address())
        .ok_or("bad symbol address")?;
    let mut relocs = BTreeMap::new();
    for (place, rel) in section.relocations() {
        if let Some(p) = place.checked_sub(offset) {
            let p = usize::try_from(p)?;
            if region.span.contains(&p) && relocs.insert(p, rel).is_some() {
                return Err("duplicate relocation".into());
            }
        }
    }
    let base = if linked { symbol.address() } else { 0 };
    if linked && linked::mapped(file, base, body.len(), true)? != body {
        return Err("text section differs from mapped bytes".into());
    }
    let mut decoder = Decoder::with_ip(64, body, base, DecoderOptions::NONE);
    let mut starts = BTreeSet::new();
    let mut jumps = Vec::new();
    let mut covered = 0;
    while decoder.can_decode() {
        let pc = decoder.position();
        let ins = decoder.decode();
        let end = decoder.position();
        if ins.is_invalid() {
            return Err(format!("invalid instruction at +{pc:#x}").into());
        }
        if !region.span.contains(&pc) {
            continue;
        }
        if pc != region.span.start + covered || end > region.span.end {
            return Err("partial instruction or gap in region".into());
        }
        starts.insert(pc);
        let is_call = calls::is_wrapper(region) && ins.flow_control() == FlowControl::IndirectCall;
        match ins.flow_control() {
            FlowControl::Next => {}
            FlowControl::IndirectCall if is_call => {}
            FlowControl::Return if region.name.ends_with(".exit") && end == body.len() => {}
            FlowControl::ConditionalBranch => jumps.push(
                ins.near_branch_target()
                    .checked_sub(base)
                    .ok_or("branch before function")? as usize,
            ),
            _ => return Err("unexpected control transfer inside interval".into()),
        }
        let mut code = body[pc..end].to_vec();
        let data = if is_call {
            let offsets = decoder.get_constant_offsets(&ins);
            if code.len() != 6
                || code[..2] != [0xff, 0x15]
                || ins.memory_base() != Register::RIP
                || offsets.displacement_offset() != 2
                || offsets.displacement_size() != 4
            {
                return Err(format!("+{pc:#x} unsupported call encoding").into());
            }
            if linked {
                code[2..].fill(0);
                calls::linked_target(file, ins.ip_rel_memory_address())
            } else {
                let reloc = relocs
                    .remove(&(pc + 2))
                    .ok_or_else(|| format!("+{pc:#x} missing call relocation"))?;
                calls::archive_target(file, reloc)
            }
        } else if linked && ins.is_ip_rel_memory_operand() {
            // Compare every byte except the actual 4-byte linker patch.
            // Its target must supply exactly the same ordered words.
            let offsets = decoder.get_constant_offsets(&ins);
            let width = literal_width(region, &ins);
            if ins.memory_base() != Register::RIP
                || offsets.displacement_size() != 4
                || width == 0
                || !width.is_multiple_of(2)
            {
                return Err("unsupported linked reference".into());
            }
            if region.name == "sse"
                && (width != 16 || !ins.ip_rel_memory_address().is_multiple_of(16))
            {
                return Err(format!("+{pc:#x} expected an aligned 16-byte mask").into());
            }
            let start = offsets.displacement_offset();
            code[start..start + 4].fill(0);
            linked::mapped(file, ins.ip_rel_memory_address(), width, false)
        } else {
            literal(file, region, &decoder, &ins, &mut relocs)
        }
        .map_err(|e| format!("+{pc:#x} {e}"))?;
        check_row(
            rows.next().ok_or("missing Lean row")?,
            region.name,
            &code,
            data,
        )
        .map_err(|e| format!("+{pc:#x} {e}"))?;
        covered += ins.len();
        stats.instructions += 1;
        stats.bytes += ins.len();
        if is_call {
            stats.calls += 1;
        } else if !data.is_empty() {
            stats.relocations += 1;
            stats.words += data.len() / 2;
        }
    }
    if !relocs.is_empty() || covered != region.span.len() {
        return Err("unconsumed relocation or incomplete interval".into());
    }
    if jumps.iter().any(|pc| !starts.contains(pc)) {
        return Err("branch target is not an instruction in this region".into());
    }
    stats.branches += jumps.len();
    Ok(())
}

fn main() -> Result<()> {
    let mut args = env::args_os().skip(1);
    let first = args
        .next()
        .ok_or("expected an rlib, --linked PATH or --linked-sse PATH")?;
    let sse = first == "--linked-sse";
    let linked = first == "--linked" || sse;
    let path = if linked {
        args.next().ok_or("expected executable")?
    } else {
        first
    };
    if args.next().is_some() {
        return Err("unexpected argument".into());
    }
    let raw = fs::read(path)?;
    let bytes: &[u8] = if linked { &raw } else { object_bytes(&raw)? };
    let file = object::File::parse(bytes)?;
    let expected_kind = if linked {
        matches!(file.kind(), ObjectKind::Dynamic | ObjectKind::Executable)
    } else {
        file.kind() == ObjectKind::Relocatable
    };
    if file.format() != BinaryFormat::Elf
        || !expected_kind
        || !file.is_little_endian()
        || !file.is_64()
        || file.architecture() != Architecture::X86_64
    {
        return Err("unexpected ELF format for this mode".into());
    }
    let mut input = String::new();
    io::stdin().read_to_string(&mut input)?;
    let mut rows = input.lines();
    let mut stats = Stats::default();
    for region in &REGIONS {
        if linked && region.name == "inverse" {
            continue;
        }
        verify(&file, region, &mut rows, &mut stats, None)
            .map_err(|e| format!("{} {e}", region.name))?;
    }
    if linked {
        let encoders = if sse {
            linked::sse_encoders()
        } else {
            linked::encoders()
        };
        for (size, region) in encoders {
            verify(&file, &region, &mut rows, &mut stats, Some(size))
                .map_err(|e| format!("{} {size} {e}", region.name))?;
        }
    }
    for (size, region) in calls::wrappers(linked) {
        verify(&file, &region, &mut rows, &mut stats, Some(size))
            .map_err(|e| format!("{} {e}", region.name))?;
    }
    if rows.next().is_some() {
        return Err("trailing Lean row".into());
    }
    let mode = if linked { "executable" } else { "archive" };
    println!(
        "Rust ELF {mode} matched {} bytes, {} instructions, {} conditional branches, {} calls, {} data references and {} referenced words.",
        stats.bytes,
        stats.instructions,
        stats.branches,
        stats.calls,
        stats.relocations,
        stats.words
    );
    Ok(())
}
