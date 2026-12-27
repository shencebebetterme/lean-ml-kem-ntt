# Reading a register trace

Open [index.html](index.html) from a local checkout. All assets load from the
same directory. No build, package install, server or AVX2 host is needed to
inspect the recorded data. Use the language button for 中文.

For a single portable copy, run `python3 scripts/bundle.py` from the
repository root. Open `.build/ntt-explorer.html` or copy just that file
to another machine. Pass a different destination as the command's only
argument if needed. The [bundler](../../scripts/bundle.py) embeds the exact
assets from this directory. The offline content policy permits each script
by its digest. No external fonts, scripts, styles or data are loaded.

## Reproduce the first observation

1. Start with **Sample 0**, **Inverse**, **Stage 3**, coefficient **37**.
   The butterfly adds −456 and −1230. The AVX2 sum stays at −1686. The
   portable code reduces the sum to 1643. These differ by exactly 3329.
2. Select **45**, the paired output. It uses the signed difference and
   the twiddle at index 29. The diagram follows the selected output.
3. Return to **37** and select **Stage 4**. A centered Barrett reduction
   intervenes between these two captures. Stage 4's AVX2 inputs come from
   that Lean calculation. Both outputs come from the next hardware capture.
4. Switch to **Forward** and step through the final three stages. The
   selected logical index stays fixed while its register address changes.
   Arrow keys move across physical positions. Home and End go to the ends
   of a register. The number control navigates logical indices instead.

Rows are the 16 registers and columns are the 16 signed 16-bit lanes in
each register. The number in a cell is a logical coefficient index. Color
shows the sign and relative magnitude within that layer. The match count
requires exact signed equality of each Rust path with its own Lean model
and equal field residues across the two paths. The final coefficient is
taken **after** unpacking and canonicalization, including inverse scaling.

## General result

[Source.Trace](../../MlKem/Source/Trace.lean) contains the exact Lean
functions used to populate the two model columns. The proof of
`Simd.inverseTrace_difference` covers any canonical input, layer and
physical position. It shows divisibility by 3329, so a difference of two
or more moduli is also possible. To see two, choose **All 3328**,
**Inverse**, **Stage 1**, coefficient **0**. The signed words are −2 and
6656. The [proof guide](../proof.md) explains the tighter bound after
the midpoint.

## Where the numbers come from

[Compare.lean](../../Compare.lean) checks the entire 67-record quick suite
before emitting data for four inputs in both directions. Each of the 8
records includes seven 256-lane snapshots per backend, independently
computed Lean words, and a final dispatch result and specification value.
The register maps and twiddles are also exported by Lean. See the
[source map](../source.md) for capture locations and what the proofs cover.

```sh
scripts/check.sh --all                 # includes comparison to the stored capture
python3 scripts/trace.py --check       # replay using the two built executables
node --test tests/trace.mjs            # Node 20+ checks all 14,336 displayed positions
```

Regenerate with `python3 scripts/trace.py` on an AVX2 host after building
the oracle and checker. Without AVX2, replay compares the stored hardware
measurements to a freshly computed Lean trace. Regeneration is disabled on
such hosts. The script never substitutes simulated values for Rust samples.
The [negative tests](../../tests/negative.py) exercise this fallback with an
altered lane even on machines that support AVX2.

[The optional browser smoke test](../../tests/browser.cjs) uses Playwright
Core and a local Chromium executable. With `playwright-core` available to
Node and `CHROMIUM_PATH` set to the browser, run `node tests/browser.cjs`.
It exercises offline navigation at five widths in both languages and color
schemes. Set `VIEWER_FILE=.build/ntt-explorer.html` to test a bundled copy.
To refresh the README screenshot, set
`PREVIEW_PNG=docs/trace/preview.png` for that command.
