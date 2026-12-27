"""Translate the fixed AVX2 register schedule to an executable Lean program."""

import re


def short_calls(block, tables, inverse):
    """Lift one 32-word block over the eight disjoint register pairs."""
    lines = [line.strip() for line in block.splitlines() if line.strip()]
    if len(lines) != 9:
        raise ValueError("unexpected AVX2 short network size")
    result = []
    for i, line in enumerate(lines):
        lhs = "(pair[0], pair[1])" if i == len(lines) - 1 else "let (a, b)"
        args = "pair[0], pair[1]" if i == 0 else "a, b"
        call = re.fullmatch(
            rf"{re.escape(lhs)} = (\w+)\({re.escape(args)}(?:, lanes\(&(\w+), i\))?\);", line
        )
        if not call:
            raise ValueError(f"unexpected register assignment: {line}")
        name, table = call.groups()
        if table is None:
            if name not in ("swap_halves", "swap_quarters", "split_eighths", "join_eighths"):
                raise ValueError(f"unsupported register operation: {name}")
            result.append(f"  let r := shuffle {name} r")
        else:
            if name != ("inverse_butterfly" if inverse else "butterfly") or table not in tables:
                raise ValueError(f"unknown AVX2 layer: {line}")
            first, repeat, down = tables[table]
            result.append(f"  let r := layer (AVX2.short {repeat}) {name} {first} {down} r")
    return result


def long_calls(block, wrapper, inverse, body):
    """One table entry is consumed for each block of 2 * WIDTH vectors."""
    op = "inverse_butterfly" if inverse else "butterfly"
    update = "-" if inverse else "+"
    down = str(inverse).lower()
    name = "ntt_inverse_layer" if inverse else "ntt_layer"
    compact = " ".join(body(block, f"fn {name}<").split())
    expected = (
        "for block in v.chunks_exact_mut(2 * WIDTH) { "
        "let zeta = ( _mm256_set1_epi16(ZETAS[*k]), _mm256_set1_epi16(ZETAS_QINV[*k]), ); "
        f"*k {update}= 1; "
        "let (lo, hi) = block.split_at_mut(WIDTH); for (a, b) in lo.iter_mut().zip(hi) { "
        f"(*a, *b) = {op}(*a, *b, zeta); " + "} }"
    )
    if compact != expected:
        raise ValueError(f"unsupported {name} block or counter")
    start = re.findall(r"^let mut k = (\d+);$", wrapper, re.M)
    widths = re.findall(rf"^{name}::<(\d+)>\(&mut v, &mut k\);$", wrapper, re.M)
    if len(start) != 1 or len(widths) != 4 or wrapper.count(f"{name}::<") != 4:
        raise ValueError(f"unexpected {name} schedule")
    result = [f"  let k := {start[0]}"]
    for i, width in enumerate(widths):
        result.append(f"  let r := layer (AVX2.long {width}) {op} k {down} r")
        if i + 1 < len(widths):
            result.append(f"  let k := k {update} 8 / {width}")
    return result


def program(simd, inverse, body):
    name = "ntt_inverse" if inverse else "ntt"
    wrapper = body(simd, f"pub(super) fn {name}(")
    pair_loop = "for (i, pair) in v.chunks_exact_mut(2).enumerate()"
    tables = re.findall(
        r"^const (\w+): Lanes = Lanes::new\((\d+), (\d+), (true|false)\);$", simd, re.M
    )
    args = {key: (first, repeat, down) for key, first, repeat, down in tables}
    if len(tables) != 6 or len(args) != 6:
        raise ValueError("expected six AVX2 lane tables")
    short = short_calls(body(wrapper, pair_loop), args, inverse)
    long = long_calls(simd, wrapper, inverse, body)
    check_outer(wrapper, inverse, pair_loop)
    steps = short + ["  let r := centerLanes reduce r"] + long if inverse else long + short
    label = "inverse" if inverse else "forward"
    return (
        f"def {label}Program (x : Lanes) : Run :=\n"
        "  let r : Run := { lanes := x }\n" + "\n".join(steps) + "\n  r\n\n"
    )


def check_outer(wrapper, inverse, pair_loop):
    """Require the remaining Rust statements to match the Lean wrapper."""
    i = wrapper.index(pair_loop)
    end = wrapper.index("\n}", i) + 2
    top = re.sub(r"//[^\n]*", "", wrapper[:i] + "SHORT" + wrapper[end:])
    top = re.sub(r"let mut k = \d+;", "INIT", top)
    name = "ntt_inverse_layer" if inverse else "ntt_layer"
    top = re.sub(rf"{name}::<\d+>\(&mut v, &mut k\);", "LONG", top)
    wide = "INIT LONG LONG LONG LONG"
    center = "for x in &mut v { *x = reduce(*x); }"
    expected = "let mut v = load(input); "
    if inverse:
        expected += (
            f"SHORT {center} {wide} "
            "let scale = ( _mm256_set1_epi16(INV_NTT_SCALE), "
            "_mm256_set1_epi16(qinv_multiple(INV_NTT_SCALE)), ); "
            "for x in &mut v { *x = multiply(*x, scale); } canonicalize(&store(v))"
        )
    else:
        expected += f"{wide} SHORT {center} NttPolynomial::new(canonicalize(&store(v)))"
    if " ".join(top.split()) != expected:
        raise ValueError("unexpected AVX2 wrapper order or reduction")


def check_lane_builder(simd, body):
    """These array writes are represented by AVX2.short and the layer counter."""
    expected = (
        "let mut out = Self { zeta: [[0; 16]; 8], zeta_qinv: [[0; 16]; 8], }; "
        "let mut pair = 0; while pair < 8 { let mut lane = 0; while lane < 16 { "
        "let offset = pair * (16 / repeat) + lane / repeat; "
        "let k = if descending { first - offset } else { first + offset }; "
        "out.zeta[pair][lane] = ZETAS[k]; out.zeta_qinv[pair][lane] = ZETAS_QINV[k]; "
        "lane += 1; } pair += 1; } out"
    )
    if " ".join(body(simd, "const fn new(first:").split()) != expected:
        raise ValueError("unsupported AVX2 lane table builder")


def check_portable(fn, wrapper, block):
    """Guard the handwritten loop model and the one conditional stage."""
    inverse = fn == "ntt_inverse"
    update = "-" if inverse else "+"
    before = block.split("for (a, b) in lo.iter_mut().zip(hi.iter_mut())")[0]
    prefix = (
        "let q = params::<F>().q; for block in f.chunks_exact_mut(2 * LEN).take(ITERATIONS) { "
        "let (zeta, zeta_qinv) = (zetas.zetas[*k], zetas.zetas_qinv[*k]); "
        f"*k {update}= 1; let (lo, hi) = block.split_at_mut(LEN);"
    )
    if " ".join(before.split()) != prefix:
        raise ValueError(f"unsupported {fn} loop or counter")
    suffix = wrapper[wrapper.index("let mut f:"):]
    suffix = re.sub(rf"^{fn}_layer::<F, N, \d+, \d+>\(&mut f, zetas, &mut k\);$",
                    "STEP", suffix, flags=re.M)
    steps = " ".join(["STEP"] * 7)
    extra = "if N == 256 { " + f"{fn}_layer::<F, N, 1, 128>(&mut f, zetas, &mut k); " + "}"
    expected = "let mut f: [F::Lane; 256] = core::array::from_fn(|i| signed(input[i])); "
    if inverse:
        expected += (
            f"let mut k = N - 1; {extra} {steps} assert!(k == 0); "
            "for x in &mut f { *x = F::Lane::fqmul(*x, zetas.inv_scale, zetas.inv_scale_qinv, params.q); } "
        )
    else:
        expected += f"let mut k = 1; {steps} {extra} assert!(k == N); " + "for x in &mut f { *x = F::reduce(*x); } "
    if " ".join(suffix.split()) != expected + "canonicalize::<F>(&f)":
        raise ValueError(f"unexpected portable {fn} wrapper")
