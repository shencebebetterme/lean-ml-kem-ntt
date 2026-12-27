#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
if (( $# > 1 )); then echo "usage: $0 [--lean|--all]" >&2; exit 2; fi
case "${1:-}" in
    --lean|--all|"") ;;
    *) echo "usage: $0 [--lean|--all]" >&2; exit 2 ;;
esac

(cd vendor/lean-crypto-automation && sha256sum --quiet -c SHA256SUMS)
lake build MlKem +CryptoAutomation.Audit +CryptoAutomation.Negative
lake env lean -DwarningAsError=true tests/Smoke.lean
lake env lean -DwarningAsError=true tests/Audit.lean
lake env leanchecker MlKem
lake env leanexport MlKem -- \
    MlKem.Stage.loop_eq_layer MlKem.ntt_eq_direct MlKem.product_correct \
    MlKem.Machine.forward_inverse MlKem.Machine.inverse_forward \
    MlKem.Machine.lazy_bound MlKem.Machine.accumulate_correct \
    MlKem.AVX2.roundtrip MlKem.AVX2.forwardTrace_correct MlKem.AVX2.inverseTrace_correct \
    MlKem.Source.forward_direct MlKem.Source.inverse_correct \
    MlKem.Source.product_correct MlKem.Source.accumulate_correct \
    MlKem.ntt_dot MlKem.Source.dot_correct MlKem.Source.Simd.dot_correct \
    MlKem.Source.Simd.origins MlKem.Source.Simd.forwardProgram_eq MlKem.Source.Simd.inverseProgram_eq \
    MlKem.Source.Simd.forward_direct MlKem.Source.Simd.inverse_correct \
    MlKem.AVX2.schedule_slot MlKem.AVX2.layout_inverse \
    MlKem.Source.Simd.forwardTrace_agree MlKem.Source.Simd.forwardTrace_coefficient \
    MlKem.Source.Simd.inverseTrace_difference MlKem.Source.Simd.inverseTrace_coefficient \
    MlKem.Source.Simd.inverseMidpoint_rep MlKem.Source.Simd.product_correct |
    lake env nanoda_bin tests/nanoda.json

if [[ ${1:-} == --lean ]]; then exit 0; fi
python3 scripts/extract.py --check
if [[ ${1:-} == --all ]]; then
    python3 tests/source.py --proof-tests
else
    python3 tests/source.py
fi
python3 scripts/prepare.py
lake build compare
cargo fmt --manifest-path interop/Cargo.toml --check
rustfmt --edition 2024 --check interop/probe/*.rs
cargo clippy --locked --manifest-path interop/Cargo.toml -- -D warnings
cargo build --locked --release --manifest-path interop/Cargo.toml
oracle=interop/target/release/ntt-oracle
if [[ ${1:-} == --all ]]; then
    "$oracle" --all | .lake/build/bin/compare --all
    python3 scripts/trace.py --check
else
    "$oracle" | .lake/build/bin/compare
fi
python3 tests/negative.py
