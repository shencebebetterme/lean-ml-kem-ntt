#!/usr/bin/env python3
"""Check correspondence at the original Rust source boundary in memory."""

import argparse
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from extract import OUTPUT, generate, sources


def replace_once(originals, index, old, new):
    result = list(originals)
    if result[index].count(old) != 1:
        raise ValueError(f"ambiguous test edit: {old}")
    result[index] = result[index].replace(old, new)
    return result


def check_proofs(generated, theorem=None):
    """Elaborate the original proofs with fresh definitions, never saved oleans."""
    files = [OUTPUT.parent / name for name in ("Network.lean", "Refinement.lean")]
    imports = ("import CryptoAutomation.Sequence\nimport MlKem.Machine.Product\n"
               "import MlKem.AVX2.Trace\n")
    proofs = "\n".join(re.sub(r"^import .+\n", "", p.read_text(), flags=re.M) for p in files)
    if theorem:
        # Compile only through the intended theorem. Lean restores its
        # command state after the check, so the theorem cannot leak.
        mode = {
            "forwardPair_eq": "reflexivity",
            "step_eq": "reflexivity",
            "origins": "table 0",
            "forwardProgram_eq": "unsolved",
            "inverseProgram_eq": "unsolved",
        }[theorem]
        header = f"theorem {theorem} "
        if proofs.count(header) != 1:
            raise ValueError(f"ambiguous proof target: {theorem}")
        name = proofs.index(header)
        start = proofs.rindex("/--", 0, name) if proofs[:name].rstrip().endswith("-/") else name
        end = proofs.index("\n\n", name)
        proofs = proofs[:start] + f"#crypto_reject {mode} in\n" + proofs[start:end] + "\n"
    text = "import CryptoAutomation.Negative\n" + imports + generated + "\n" + proofs
    run = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"], cwd=ROOT, input=text,
        text=True, capture_output=True, timeout=100
    )
    report = run.stdout + run.stderr
    if run.returncode:
        raise RuntimeError(f"unexpected error checking {theorem or 'baseline'}:\n{report[:2000]}")
    if theorem:
        if report.count("Checked expected failure (") != 1:
            raise RuntimeError(f"missing Lean diagnostic for {theorem}:\n{report[:1200]}")
        print(f"Changed quotation rejected by {theorem}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--proof-tests", action="store_true")
    args = parser.parse_args()
    files = sources()
    expected = generate(*files)
    if expected != OUTPUT.read_text():
        raise ValueError("the source control must start from the pinned quotations")
    if args.proof_tests:
        check_proofs(expected)

    # Unsupported changes must stop before producing Lean terms.
    rejected = [
        (0, "if N == 256 {\n        ntt_layer::<", "if N == 128 {\n        ntt_layer::<",
         "unexpected portable ntt wrapper"),
        (0, "*k -= 1;", "*k += 1;", "unsupported ntt_inverse loop or counter"),
        (2, "pair * (16 / repeat)", "pair * (8 / repeat)", "unsupported AVX2 lane table builder"),
        (2, "lanes(&NTT_LEN_8, i)", "lanes(&NTT_LEN_8, i + 1)", "unexpected register assignment"),
        (2, "*k += 1;", "*k -= 1;", "unsupported ntt_layer block or counter"),
    ]
    for index, old, new, diagnostic in rejected:
        edited = replace_once(files, index, old, new)
        try:
            generate(*edited)
        except ValueError as error:
            if diagnostic not in str(error):
                raise
        else:
            raise RuntimeError(f"expected rejection at {diagnostic}")

    # Supported changes must reach a specific Lean obligation. Check both
    # the data path and the schedule, with no change to any proof script.
    call = "let (a, b) = join_eighths(a, b);\n        let (a, b) = swap_quarters(a, b);"
    swapped = "\n        ".join(reversed(call.split("\n        ")))
    accepted = [
        (0, "*b = *a - t;", "*b = *a + t;", "forwardPair_eq"),
        (1, "mul(a1, i32::from(b.b1_gamma[i]))", "mul(a0, i32::from(b.b1_gamma[i]))", "step_eq"),
        (2, "::<0x20>", "::<0x21>", "origins"),
        (2, call, swapped, "forwardProgram_eq"),
        (2, "::new(127, 2, true)", "::new(126, 2, true)", "inverseProgram_eq"),
    ]
    for index, old, new, theorem in accepted:
        fresh = generate(*replace_once(files, index, old, new))
        if fresh == expected:
            raise ValueError(f"ignored the source edit for {theorem}")
        if args.proof_tests:
            check_proofs(fresh, theorem)
    print(f"Checked {len(rejected)} structural and {len(accepted)} translated source edits.")


if __name__ == "__main__":
    main()
