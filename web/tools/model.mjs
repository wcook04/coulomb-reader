// Pictures of one model: node --experimental-strip-types tools/model.mjs SCENE OUTFOLDER [widths] with SITE=http://127.0.0.1:5330/
// Each is taken at the width of the pane on a laptop, a large window and a phone, by day and at night, at rest and after STEPS: a JSON list
// of {"drag":[x1,y1,x2,y2]} in parts of the picture, {"click":"selector"}, {"key":"ArrowLeft","on":"selector","times":5} or {"wait":ms}.
import { mkdirSync } from "node:fs";
import { open } from "./browser.mjs";
const [scene, out, widths = "470,690,358"] = process.argv.slice(2), site = process.env.SITE ?? "http://127.0.0.1:5330/", steps = JSON.parse(process.env.STEPS ?? "[]");
mkdirSync(out, { recursive: true });
const b = await open();
for (const w of widths.split(",").map(Number)) for (const theme of ["light", "dark"]) {
  const p = await b.newPage({ viewport: { width: w + 32, height: w < 400 ? 760 : w > 600 ? 1300 : 860 } }), bad = [];
  p.on("pageerror", (e) => bad.push(String(e))); p.on("console", (m) => m.type() === "error" && bad.push(m.text()));
  await p.goto(`${site}tools/model.html?scene=${scene}&w=${w}&theme=${theme}`); await p.waitForSelector(`[data-scene="${scene}"] svg`, { timeout: 15000 }); await p.waitForTimeout(500);
  const shot = (k) => p.screenshot({ path: `${out}/${scene}-${w}-${theme}-${k}.png`, fullPage: true });
  await shot(0);
  let k = 0;
  for (const s of steps) {
    const box = await p.locator(`[data-scene="${scene}"] svg`).first().boundingBox();
    if (s.drag) { const at = (x, y) => [box.x + x * box.width, box.y + y * box.height]; await p.mouse.move(...at(s.drag[0], s.drag[1])); await p.mouse.down(); await p.mouse.move(...at(s.drag[2], s.drag[3]), { steps: 20 }); await p.mouse.up(); }
    if (s.click) await p.click(s.click);
    if (s.key) { await p.focus(s.on); for (let i = 0; i < (s.times ?? 1); i++) await p.keyboard.press(s.key); }
    await p.waitForTimeout(s.wait ?? 250); await shot(++k);
  }
  const wide = await p.evaluate(() => document.documentElement.scrollWidth - innerWidth);
  console.log(w, theme, wide > 0 ? `wider than the page by ${wide}` : "fits", bad.join(" | ").slice(0, 400)); await p.close();
}
await b.close();
