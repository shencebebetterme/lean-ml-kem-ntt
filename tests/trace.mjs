import assert from "node:assert/strict";
import test from "node:test";
import "../docs/trace/data.js";
import "../docs/trace/layout.js";

const data = globalThis.nttTrace;
const { inspect, residue } = globalThis.nttLayout;

test("every physical lane maps to one logical coefficient and agrees with Lean", () => {
  assert.equal(data.version, 1);
  assert.equal(data.records.length, 8);
  for (const { label } of data.records) {
    for (let stage = 0; stage < 7; stage++) {
      const state = inspect(data, label, stage);
      assert.equal(state.matched, 256);
      assert.equal(new Set(state.physical.map(x => x.index)).size, 256);
      for (let i = 0; i < 256; i++) {
        const lane = state.logical[i];
        assert.equal(state.physical[lane.position].index, i);
        const { lo, hi, a, b, x, y, factor, result, expected } = state.butterfly(i);
        assert.equal(hi - lo, state.length);
        assert.ok(i === lo || i === hi);
        assert.equal(i === lo ? x : y, lane.packed);
        assert.equal(residue(x), residue(state.inverse ? a + b : a + b * factor));
        assert.equal(residue(y), residue(state.inverse ? (b - a) * factor : a - b * factor));
        assert.equal(result, expected);
        if (stage === 6) assert.equal(result, residue(lane.packed * (state.inverse ? 3303 : 1)));
      }
    }
  }
});

test("the displayed inverse midpoint is centered and preserves residues", () => {
  for (const row of data.records.filter(r => r.label.startsWith("inv/"))) {
    const before = inspect(data, row.label, 2);
    assert.deepEqual(row.midpointLean, before.logical.map(x => residue(x.packed + 1664) - 1664));
  }
});

test("signed differences are visible while a corrupted lane is rejected", () => {
  const state = inspect(data, "inv/sample-0", 2);
  const lane = state.logical[37];
  assert.equal(lane.port, 1643);
  assert.equal(lane.packed, -1686);
  assert.equal(state.different, 61);
  const copy = structuredClone(data);
  copy.records.find(row => row.label === "inv/sample-0").avx2Rust[2][lane.position]++;
  assert.equal(inspect(copy, "inv/sample-0", 2).matched, 255);
});
