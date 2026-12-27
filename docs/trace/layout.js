// Pullback maps are exported by Lean. A physical position reads one logical
// coefficient. A different map can apply before and after the same butterfly.
(() => {
  "use strict";
  const identity = Array.from({ length: 256 }, (_, i) => i);
  const residue = x => ((x % 3329) + 3329) % 3329;

  function inspect(data, label, stage) {
    const record = data.records.find(row => row.label === label);
    if (!record || !Number.isInteger(stage) || stage < 0 || stage > 6) {
      throw new RangeError("Unknown trace or stage");
    }
    const inverse = label.startsWith("inv/");
    const stride = k => inverse ? 2 << k : 128 >> k;
    const order = k => data["packed" + stride(k)] ?? identity;
    const logical = Array(256);
    const length = stride(stage);
    const physical = order(stage).map((index, position) => {
      const port = record.portableRust[stage][index];
      const packed = record.avx2Rust[stage][position];
      const portLean = record.portableLean[stage][index];
      const packedLean = record.avx2Lean[stage][position];
      const match = port === portLean && packed === packedLean && residue(port) === residue(packed);
      const cell = { index, position, port, portLean, packed, packedLean, match };
      logical[index] = cell;
      return cell;
    });

    // At the inverse midpoint a modeled centered reduction occurs after the
    // length-8 capture and before the length-16 arithmetic.
    const input = i => stage === 0 ? record.input[i]
      : inverse && stage === 3 ? record.midpointLean[i]
      : record.avx2Rust[stage - 1][order(stage - 1).indexOf(i)];

    function butterfly(index) {
      const block = Math.floor(index / (2 * length));
      const lo = 2 * length * block + index % length;
      const hi = lo + length;
      const blocks = 128 / length;
      const z = inverse ? 2 * blocks - 1 - block : blocks + block;
      return {
        lo, hi, a: input(lo), b: input(hi),
        x: logical[lo].packed, y: logical[hi].packed,
        z, factor: data.twiddles[z], mont: data.montgomery[z],
        result: record.canonicalRust[index], expected: record.canonicalLean[index],
      };
    }
    return {
      physical, logical, inverse, length, butterfly,
      matched: physical.filter(cell => cell.match).length,
      different: physical.filter(cell => cell.port !== cell.packed).length,
    };
  }

  globalThis.nttLayout = { inspect, residue };
})();
