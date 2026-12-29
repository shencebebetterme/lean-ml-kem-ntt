#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
if (( $# > 1 )); then echo "usage: $0 [--lean|--all]" >&2; exit 2; fi
case "${1:-}" in
    --lean|--all|"") ;;
    *) echo "usage: $0 [--lean|--all]" >&2; exit 2 ;;
esac

(cd vendor/lean-crypto-tactics && sha256sum --quiet -c SHA256SUMS)
lake build MlKem +CryptoAutomation.Audit +CryptoAutomation.Negative
lake env lean -DwarningAsError=true tests/Smoke.lean
lake env lean -DwarningAsError=true tests/Audit.lean
# Keep the independent module replay inside the memory budget of a small runner.
LEAN_NUM_THREADS=1 lake env leanchecker MlKem
python3 vendor/lean-crypto-tactics/scripts/replay.py MlKem tests/nanoda.json \
    MlKem.Object.Witness.first_change MlKem.Object.Witness.unit_differences MlKem.Object.Witness.selected_word \
    MlKem.Object.Witness.edit_core MlKem.Object.Witness.units MlKem.Object.Witness.separates \
    MlKem.Object.Canonical.scanned MlKem.Object.Canonical.correct \
    MlKem.Object.Addition.scanned MlKem.Object.Addition.core_word MlKem.Object.Addition.correct \
    MlKem.PublicKey.pack_val MlKem.PublicKey.bytes_eq MlKem.PublicKey.recover \
    MlKem.PublicKey.encode_eq MlKem.PublicKey.encode_length MlKem.PublicKey.operands_eq \
    MlKem.PublicKey.row_correct MlKem.PublicKey.rowAt_correct \
    MlKem.PublicKey.key_correct MlKem.PublicKey.key_length \
    MlKem.Object.Encoder.decoded MlKem.Object.Encoder.decodedTail \
    MlKem.Object.Encoder.packet_eq MlKem.Object.Encoder.chunk_eq \
    MlKem.Object.Encoder.loop_eq MlKem.Object.Encoder.execute_eq \
    MlKem.Object.Encoder.separated MlKem.Object.Encoder.image_byte MlKem.Object.Encoder.reads \
    MlKem.Object.Encoder.suffix_eq MlKem.Object.Encoder.serialize_eq \
    MlKem.Object.Encoder.publicBytes_correct \
    MlKem.Object.Frame.decoded MlKem.Object.Frame.size_eq MlKem.Object.Frame.fields \
    MlKem.Object.Frame.mask MlKem.Object.Frame.aligned_eq MlKem.Object.Frame.geometry \
    MlKem.Object.Frame.copies MlKem.Object.Frame.spill MlKem.Object.Frame.copy_eq \
    MlKem.Object.Frame.save_slots MlKem.Object.Frame.save_input MlKem.Object.Frame.saved_slot \
    MlKem.Object.Frame.compute_eq MlKem.Object.Frame.unchanged MlKem.Object.Frame.post \
    MlKem.Object.Frame.correct MlKem.Object.Frame.invoke_eq MlKem.Object.Frame.product_correct \
    MlKem.Object.Client.forwards_eq MlKem.Object.Client.rows_eq \
    MlKem.Object.Client.publicBytes_correct MlKem.Object.Client.fixture_valid \
    MlKem.Object.SsePack.decoded MlKem.Object.SsePack.lane_eq MlKem.Object.SsePack.emit_eq \
    MlKem.Object.SsePack.chunk_eq MlKem.Object.SsePack.loop_eq MlKem.Object.SsePack.execute_eq \
    MlKem.Object.SsePack.serialize_eq MlKem.Object.SsePack.agrees MlKem.Object.SsePack.publicBytes_correct \
    MlKem.Object.Prepare.scanned MlKem.Object.Prepare.correct \
    MlKem.Object.Mac.scanned MlKem.Object.Mac.scaled MlKem.Object.Mac.reduction \
    MlKem.Object.Mac.step_inv MlKem.Object.Mac.fold_inv MlKem.Object.Mac.correct \
    MlKem.Object.Window.example_layout MlKem.Object.Window.left_word MlKem.Object.Window.right_word \
    MlKem.Object.Window.params_eq MlKem.Object.Window.enter_eq MlKem.Object.Window.advance_eq \
    MlKem.Object.Window.source_eq MlKem.Object.Window.feed_eq MlKem.Object.Window.loop_eq \
    MlKem.Object.Window.outer_eq MlKem.Object.Window.accumulate_eq MlKem.Object.Window.dot_correct \
    MlKem.Object.transform_eq MlKem.Object.accumulate_eq MlKem.Object.multiply_eq \
    MlKem.Object.arithmetic_counts \
    MlKem.Object.Access.safe_at MlKem.Object.Access.read_origin \
    MlKem.Object.decoded MlKem.Object.write_counts MlKem.Object.checked \
    MlKem.Object.shift_scale MlKem.Object.add_negative MlKem.Object.core_correct \
    MlKem.Object.forward_eq MlKem.Object.inverse_eq MlKem.Object.forward_direct \
    MlKem.Object.inverse_correct MlKem.Object.product_correct MlKem.Object.dot_correct \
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
    MlKem.Source.Simd.inverseMidpoint_rep MlKem.Source.Simd.product_correct \
    MlKem.Vectored.sound MlKem.Vectored.complete MlKem.Vectored.Delivery.positions \
    MlKem.Vectored.Delivery.cell MlKem.Vectored.Delivery.cut

lake env lean -DwarningAsError=true --run tests/Object.lean
lake env lean -DwarningAsError=true --run tests/ProductObject.lean
lake env lean -DwarningAsError=true --run tests/Addition.lean
lake env lean -DwarningAsError=true --run tests/Encoder.lean
lake env lean -DwarningAsError=true --run tests/Migration.lean
lake env lean -DwarningAsError=true --run tests/Frame.lean
lake env lean -DwarningAsError=true --run tests/Window.lean
python3 tests/encoding.py
lake env lean --trust=0 -DwarningAsError=true tests/Vectored.lean
python3 -S tests/vectored.py
if [[ ${1:-} == --lean ]]; then exit 0; fi
cargo fmt --manifest-path object/Cargo.toml --check
cargo clippy --locked --manifest-path object/Cargo.toml -- -D warnings
python3 scripts/object_code.py --check
cargo fmt --manifest-path audit/Cargo.toml --check
cargo clippy --locked --manifest-path audit/Cargo.toml -- -D warnings
python3 tests/elf.py
python3 tests/linked.py
clients=(.build/object/x86_64-unknown-linux-gnu/release/public)
if [[ ${1:-} == --all ]]; then
    python3 tests/migration.py
    clients+=(.build/object-1.95/x86_64-unknown-linux-gnu/release/public)
fi
client=$(sha256sum "${clients[@]}")
python3 scripts/extract.py --check
if [[ ${1:-} == --all ]]; then
    python3 scripts/keys.py --both --all
    lake build witness
    python3 scripts/figure.py --check
    python3 tests/source.py --proof-tests
else
    python3 scripts/keys.py
    python3 tests/source.py
fi
python3 scripts/public_rows.py
python3 tests/key_controls.py
printf '%s\n' "$client" | sha256sum --check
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
