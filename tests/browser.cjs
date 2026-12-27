// Optional browser smoke test. NODE_PATH can point to a local playwright-core.
// Set CHROMIUM_PATH for a local executable. PREVIEW_PNG captures the initial view.
const assert = require("node:assert/strict");
const { resolve } = require("node:path");
const { pathToFileURL } = require("node:url");
const { chromium } = require("playwright-core");

async function exercise(browser, width, height, locale, colorScheme) {
  const page = await browser.newPage({ viewport: { width, height }, locale, colorScheme, offline: true });
  const errors = [];
  page.on("pageerror", e => errors.push(e.message));
  page.on("console", c => { if (c.type() === "error") errors.push(c.text()); });
  const file = process.env.VIEWER_FILE || resolve(__dirname, "../docs/trace/index.html");
  await page.goto(pathToFileURL(file).href);
  const at = selector => page.locator(selector);
  const fits = async () => {
    assert.deepEqual(errors, []);
    const clipping = await page.evaluate(() =>
      [...document.querySelectorAll("html, button, td, th, p, .panel, .heading, fieldset, footer")]
        .filter(e => e.scrollWidth > e.clientWidth + 1).map(e => e.tagName + " " + e.id));
    assert.deepEqual(clipping, []);
  };
  await fits();
  assert.equal(await at("#grid button").count(), 256);
  assert.equal(await at("#port").textContent(), "1643");
  assert.equal(await at("#packed").textContent(), "−1686");
  if (width === 1160 && process.env.PREVIEW_PNG) {
    await page.screenshot({ path: process.env.PREVIEW_PNG, fullPage: true });
  }
  assert.equal(await at("#grid button:visible").count(), width <= 540 ? 128 : 256);
  if (width <= 540) {
    for (const half of ["1", "0"]) {
      await at("button[data-half='" + half + "']").click();
      assert.equal(await at("#grid").getAttribute("data-half"), half);
      assert.equal(await at("#grid [aria-pressed=true]:visible").count(), 1);
    }
  }
  await at("#slot").fill("255");
  assert.ok(await at("#next").isDisabled());
  await at("#prev").click();
  assert.equal(await at("#slot").inputValue(), "254");
  await at("#grid button:visible").first().click();
  for (const key of ["Home", "ArrowDown", "ArrowRight", "End"]) await page.keyboard.press(key);
  assert.equal(await at("#grid [aria-pressed=true]:visible").textContent(), await at("#slot").inputValue());
  assert.equal(await at("#grid button:focus").getAttribute("aria-pressed"), "true");
  await at("#language").click();
  assert.equal(await at("html").getAttribute("lang"), locale.startsWith("zh") ? "en" : "zh");
  for (const dir of ["fwd", "inv"]) {
    await at("button[data-direction='" + dir + "']").click();
    for (const [j, example] of ["basis-255", "max", "ramp", "sample-0"].entries()) {
      await at("#input").selectOption(example);
      await at("#stages button").nth(2 * j).click();
      assert.match(await at("#matched").textContent(), /^256 \/ 256/);
      assert.equal(await at("#grid .partner").count(), 1);
      assert.equal(await at("#grid [aria-pressed=true]:visible").count(), 1);
    }
  }
  await fits();
  await page.close();
  console.log("Passed offline", width, locale, colorScheme);
}

async function main() {
  const browser = await chromium.launch({ executablePath: process.env.CHROMIUM_PATH });
  try {
    for (const options of [
      [1160, 960, "en-US", "light"], [1024, 1024, "zh-CN", "dark"],
      [375, 850, "en-US", "light"], [320, 730, "zh-CN", "light"], [900, 1024, "en-US", "dark"],
    ]) await exercise(browser, ...options);
  } finally {
    await browser.close();
  }
}
main().catch(e => { console.error(e); process.exitCode = 1; });
