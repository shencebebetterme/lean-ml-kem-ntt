(() => {
  "use strict";
  const data = globalThis.nttTrace;
  const { inspect, residue } = globalThis.nttLayout;
  const $ = id => document.getElementById(id);
  const put = (id, text) => { $(id).textContent = text; };
  const words = {
    en: {
      title: "NTT lane explorer", intro: "Compare Rust and Lean at each of the seven butterfly layers.",
      input: "Input", sample: "Sample 0", ramp: "Ramp 0–255", max: "All 3328",
      direction: "Direction", forward: "Forward", inverse: "Inverse", registers: "AVX2 registers",
      instructions: "Each cell shows a coefficient index. Select one to inspect its signed value.",
      selected: "Selected", paired: "Paired", positive: "Positive", negative: "Negative",
      coefficient: "Coefficient", portable: "Portable", backend: "Backend", butterfly: "AVX2 butterfly",
      result: "Final coefficient", provenance: "Recorded Rust traces · q = 3329 · 256 coefficients",
      previous: "Previous coefficient", next: "Next coefficient", lane: "Lane",
      matched: "match Lean", register: "Register", stage: "Stage", stages: "Transform stages",
      lanes: "Lanes", inputWord: "In", outputWord: "Out", mismatch: "The stored measurements and model disagree.",
      same: "The two backends produce the same signed value here.",
      difference: (n, k) => "The signed values differ by " + (n === 1 ? "" : n + " × ") + "3329. Both reduce to " + k + ".",
      distinct: n => n + " of 256 signed values differ at this stage.",
      forwardOp: "Multiply the second input by the twiddle, then add or subtract it from the first.",
      inverseOp: "Keep the sum unreduced. Multiply the second input minus the first by the twiddle.",
      middle: "Inputs here use the modeled midpoint reduction after stage 3.",
      check: "Rust = Lean", disagree: "Mismatch", language: "中文",
    },
    zh: {
      title: "NTT 通道查看器", intro: "逐层对照 Rust 的实测值和 Lean 的计算结果。",
      input: "输入", sample: "样例 0", ramp: "递增 0–255", max: "全为 3328",
      direction: "变换方向", forward: "正向", inverse: "逆向", registers: "AVX2 寄存器",
      instructions: "格内数字是系数下标。选择任一格子查看有符号数值。",
      selected: "选中", paired: "配对", positive: "正数", negative: "负数",
      coefficient: "系数下标", portable: "便携版", backend: "后端", butterfly: "AVX2 蝶形运算",
      result: "最终系数", provenance: "Rust 实测轨迹 · 模数 3329 · 256 个系数",
      previous: "上一个系数", next: "下一个系数", lane: "通道", matched: "与 Lean 一致",
      register: "寄存器", stage: "层", stages: "选择变换层",
      lanes: "通道", inputWord: "输入", outputWord: "输出", mismatch: "实测数据与模型结果存在不一致。",
      same: "两个后端在这个位置给出相同的有符号值。",
      difference: (n, k) => "两个有符号值相差 " + (n === 1 ? "" : n + " × ") + "3329，模 3329 后都为 " + k + "。",
      distinct: n => "这一层有 " + n + " 个位置的有符号值不同。",
      forwardOp: "第二个输入乘以旋转因子，再用第一个输入分别加、减这个乘积。",
      inverseOp: "和暂不约减。第二个输入减去第一个输入，差值再乘以旋转因子。",
      middle: "这里的输入取自 Lean 模拟的第三层结束后的集中约减。",
      check: "Rust = Lean", disagree: "不一致", language: "English",
    },
  };

  let lang = navigator.language.startsWith("zh") ? "zh" : "en";
  let direction = "inv";
  let stage = 2;
  let index = 37;
  let state;
  const stages = [];
  const cells = [];
  const add = (parent, tag, text = "") => {
    const node = document.createElement(tag);
    node.textContent = text;
    parent.append(node);
    return node;
  };
  const signed = n => String(n).replace("-", "−");

  function select(i, focus = false) {
    index = i;
    const t = words[lang];
    const lane = state.logical[index];
    const pair = state.butterfly(index);
    const lower = pair.lo === index;
    const partner = lower ? pair.hi : pair.lo;
    const half = Math.floor((lane.position % 16) / 8);
    $("grid").dataset.half = half;
    document.querySelectorAll("button[data-half]").forEach(button => {
      const second = button.dataset.half === "1";
      button.textContent = t.lanes + (second ? " 8–15" : " 0–7");
      button.setAttribute("aria-pressed", String(Number(button.dataset.half) === half));
    });
    for (const cell of state.physical) {
      const button = cells[cell.position];
      button.classList.toggle("partner", cell.index === partner);
      button.setAttribute("aria-pressed", String(cell.index === index));
      button.tabIndex = cell.index === index ? 0 : -1;
    }
    if (focus) cells[lane.position].focus();
    if ($("slot").valueAsNumber !== index) $("slot").value = index;
    $("prev").disabled = index === 0;
    $("next").disabled = index === 255;
    put("address", t.register + " R" + Math.floor(lane.position / 16) + " · " +
      t.lane + " " + lane.position % 16);
    for (const key of ["port", "portLean", "packed", "packedLean"]) put(key, signed(lane[key]));
    put("portMod", residue(lane.port));
    put("packedMod", residue(lane.packed));
    const delta = Math.abs(lane.port - lane.packed) / 3329;
    $("explain").classList.toggle("mismatch", !lane.match);
    put("explain", lane.match ? (delta === 0 ? t.same : t.difference(delta, residue(lane.port))) +
      (state.different ? " " + t.distinct(state.different) : "") : t.mismatch);
    for (const k of ["a", "b", "x", "y"]) {
      put(k, signed(pair[k]));
      put(k + "Label", (k === "a" || k === "b" ? t.inputWord : t.outputWord) +
        " [" + (k === "a" || k === "x" ? pair.lo : pair.hi) + "]");
    }
    $("lo").classList.toggle("active", lower);
    $("hi").classList.toggle("active", !lower);
    $("wiring").className = lower ? "lower" : "upper";
    put("zeta", "ζ[" + pair.z + "] = " + pair.factor);
    put("mont", "Montgomery " + signed(pair.mont));
    put("operation", state.inverse ? t.inverseOp + (stage === 3 ? " " + t.middle : "") : t.forwardOp);
    put("final", (pair.result === pair.expected ? t.check : t.disagree) + " · " + pair.result);
  }

  function update() {
    const t = words[lang];
    state = inspect(data, direction + "/" + $("input").value, stage);
    document.querySelectorAll("[data-direction]").forEach(button => {
      button.setAttribute("aria-pressed", String(button.dataset.direction === direction));
    });
    stages.forEach((button, i) => {
      const length = state.inverse ? 2 << i : 128 >> i;
      button.setAttribute("aria-pressed", String(stage === i));
      button.firstChild.textContent = t.stage + " " + (i + 1);
      button.lastChild.textContent = "ℓ " + length;
      button.setAttribute("aria-label", lang === "en" ?
        "Stage " + (i + 1) + ", length " + length : "第 " + (i + 1) + " 层，层长 " + length);
    });
    put("matched", state.matched + " / 256 " + t.matched);
    $("matched").classList.toggle("mismatch", state.matched !== 256);
    const peak = Math.max(1, ...state.physical.map(cell => Math.abs(cell.packed)));
    for (const lane of state.physical) {
      const button = cells[lane.position];
      button.textContent = lane.index;
      button.setAttribute("aria-label", t.coefficient + " " + lane.index + ", R" +
        Math.floor(lane.position / 16) + ", " + t.lane + " " + lane.position % 16 +
        ", AVX2 " + lane.packed);
      button.classList.toggle("mismatch", !lane.match);
      const shade = lane.packed < 0 ? "cold" : lane.packed > 0 ? "warm" : "light";
      const intensity = lane.packed === 0 ? 85 : 20 + 62 * Math.sqrt(Math.abs(lane.packed) / peak);
      button.style.setProperty("--shade", "var(--" + shade + ")");
      button.style.setProperty("--intensity", intensity.toFixed(1) + "%");
    }
    select(index);
  }

  function renderLanguage() {
    const t = words[lang];
    document.documentElement.lang = lang;
    document.title = t.title + " · RustCrypto ML-KEM";
    document.querySelectorAll("[data-i18n]").forEach(el => { el.textContent = t[el.dataset.i18n]; });
    $("prev").setAttribute("aria-label", t.previous);
    $("next").setAttribute("aria-label", t.next);
    $("grid").setAttribute("aria-label", t.registers);
    $("stages").setAttribute("aria-label", t.stages);
    put("language", t.language);
    update();
  }

  for (let i = 0; i < 7; i++) {
    const button = add($("stages"), "button");
    button.type = "button";
    add(button, "span");
    add(button, "b");
    button.addEventListener("click", () => { stage = i; update(); });
    stages.push(button);
  }

  const columns = add(add($("grid"), "thead"), "tr");
  add(columns, "th", "R/L");
  for (let i = 0; i < 16; i++) add(columns, "th", i).scope = "col";
  const table = add($("grid"), "tbody");
  for (let r = 0; r < 16; r++) {
    const row = add(table, "tr");
    add(row, "th", "R" + r).scope = "row";
    for (let j = 0; j < 16; j++) {
      const pos = r * 16 + j;
      const button = add(add(row, "td"), "button");
      button.type = "button";
      button.addEventListener("click", () => select(state.physical[pos].index));
      button.addEventListener("keydown", event => {
        const dest = {
          ArrowLeft: j > 0 ? pos - 1 : pos, ArrowRight: j < 15 ? pos + 1 : pos,
          ArrowUp: Math.max(0, r - 1) * 16 + j, ArrowDown: Math.min(15, r + 1) * 16 + j,
          Home: r * 16, End: r * 16 + 15,
        }[event.key];
        if (Number.isInteger(dest)) {
          event.preventDefault();
          select(state.physical[dest].index, true);
        }
      });
      cells.push(button);
    }
  }
  document.querySelectorAll("[data-direction]").forEach(button => {
    button.addEventListener("click", () => { direction = button.dataset.direction; update(); });
  });
  document.querySelectorAll("button[data-half]").forEach(button => {
    button.addEventListener("click", () => {
      const pos = state.logical[index].position;
      const target = pos - (pos % 16) + pos % 8 + 8 * Number(button.dataset.half);
      select(state.physical[target].index);
    });
  });
  $("input").addEventListener("change", update);
  $("slot").addEventListener("input", () => {
    const i = $("slot").valueAsNumber;
    if (Number.isInteger(i) && i >= 0 && i < 256) select(i);
  });
  $("slot").addEventListener("change", () => { $("slot").value = index; });
  $("prev").addEventListener("click", () => select(Math.max(0, index - 1)));
  $("next").addEventListener("click", () => select(Math.min(255, index + 1)));
  $("language").addEventListener("click", () => { lang = lang === "en" ? "zh" : "en"; renderLanguage(); });
  renderLanguage();
})();
