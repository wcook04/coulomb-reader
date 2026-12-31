// Sets TeX formulas with KaTeX while the text is built, so that the page needs no KaTeX of its own.  Called by tools/text.py.
//   node tools/math.mjs set < {"macros": {...}, "items": [{"tex": "...", "display": true}, ...]}
//       prints [{"html", "w", "b"} or {"error"}, ...]: w is the width of the formula and b that of its widest part that no line may break, both in
//       the em of the formula, measured in Chromium with KaTeX's own fonts. src/math.css shrinks a formula by these two numbers.
//   node tools/math.mjs try < {"macros", "items"}   the same without the widths, to find what KaTeX refuses.
import { createHash } from "node:crypto";
import { existsSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { createRequire } from "node:module";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { children, together } from "./breaks.mjs";

const WEB = new URL("../web/", import.meta.url).pathname;
const DIST = join(WEB, "node_modules/katex/dist");
const katex = createRequire(join(WEB, "package.json"))("katex");
const esc = (s) => s.replace(/&/g, "&amp;").replace(/"/g, "&quot;").replace(/</g, "&lt;").replace(/>/g, "&gt;");

/** Marks each \quad between the parts of a display, outside braces and environments, as the first place where a line may break. */
function parts(tex) {
  let depth = 0;
  return tex.replace(/\\(?:begin|left)\b|\\(?:end|right)\b|\\q?quad\b|\\.|[{}]/gs, (t) => {
    if (t === "{" || t === "\\begin" || t === "\\left") depth++;
    if (t === "}" || t === "\\end" || t === "\\right") depth--;
    return depth === 0 && /quad$/.test(t) ? `${t}\\allowbreak ` : t;
  });
}
const HTML = '<span class="katex-html" aria-hidden="true">';
/** Puts the parts of a display into <span class="run">, one in another, so that a narrow column breaks a line first at a wide space, then after a
 *  relation, then outside brackets, and only then at any operator. */
function runs(html) {
  const [head, body] = html.split(HTML), bases = children(body.replace(/<\/span><\/span>$/, ""));
  if (bases.length < 2 || bases.some(([c]) => c !== "katex-base")) return html;
  let open = 0;
  const parts = bases.map(([, el]) => {
    const inside = children(el.replace(/^<[^>]*>/, "").replace(/<\/span>$/, "")).map(([c]) => c.split(" "));
    for (const c of inside) open = Math.max(0, open + c.includes("mopen") - c.includes("mclose"));
    const last = inside.findLast((c) => !c.includes("mspace") || c.includes("allowbreak")) ?? [];
    // How good a place its end is: 3 a wide space, 2 a relation, 1 an operator, 0 within brackets.
    return { el, end: last.includes("allowbreak") ? 3 : open ? 0 : last.includes("mrel") ? 2 : 1 };
  });
  const wrap = (list, level) => {
    if (!level || list.length < 2) return list.map((x) => x.el).join("");
    const groups = [[]];
    list.forEach((x, i) => { groups.at(-1).push(x); if (x.end >= level && i < list.length - 1) groups.push([]); });
    return groups.length < 2 ? wrap(list, level - 1) : groups.map((g) => g.length < 2 ? g[0].el : `<span class="run">${wrap(g, level - 1)}</span>`).join("");
  };
  return `${head}${HTML}${wrap(parts, 3)}</span></span>`;
}

/** One formula. The TeX is kept in `data-tex`, so the copy of it that KaTeX puts into the MathML is left out. */
function set({ tex, display }, macros) {
  try {
    const html = katex.renderToString(display ? parts(tex) : tex, { displayMode: display, throwOnError: true, strict: false, macros: { ...macros } });
    return { html: (display ? runs(html.replace(/^<span class="katex-display">(.*)<\/span>$/s, "$1")) : together(html)).replace(/<annotation\b.*?<\/annotation>/s, "").replace('<span class="katex">', `<span class="katex" data-tex="${esc(tex.trim())}">`) };
  } catch (e) { return { error: e.message }; }
}

/** Gives each formula its widths. Those that were measured before come from a file in the folder of temporary files, so that a second run needs no browser. */
async function widths(all) {
  const file = join(tmpdir(), `coulomb-reader-widths-${katex.version}.json`), kept = existsSync(file) ? JSON.parse(readFileSync(file, "utf8")) : {};
  const key = (x) => createHash("sha256").update(x.html).digest("hex").slice(0, 16), keys = all.map(key), fresh = new Map(all.map((x, i) => [keys[i], x]).filter(([k]) => !kept[k]));
  if (fresh.size) {
    await measure([...fresh.values()]);
    for (const [k, x] of fresh) kept[k] = [x.w, x.b];
    writeFileSync(`${file}.${process.pid}`, JSON.stringify(kept)); renameSync(`${file}.${process.pid}`, file);
  }
  all.forEach((x, i) => { [x.w, x.b] = kept[keys[i]]; });
}

async function measure(all) {
  const { open } = await import(join(WEB, "tools/browser.mjs"));
  const dir = mkdtempSync(join(tmpdir(), "math-")), browser = await open();
  try {
    writeFileSync(join(dir, "m.html"), `<!doctype html><meta charset="utf-8"><link rel="stylesheet" href="${pathToFileURL(join(DIST, "katex.css"))}"><style>body{font-size:100px}.katex{font-size:1em!important}p{margin:0;width:max-content;white-space:nowrap}.katex-mathml{display:none!important}</style>${all.map((x) => `<p>${x.html ?? ""}</p>`).join("")}`);
    const page = await browser.newPage();
    await page.goto(String(pathToFileURL(join(dir, "m.html"))));
    await page.evaluate(() => Promise.all([...document.fonts].map((f) => f.load())));
    const sizes = await page.evaluate(() => {
      const w = (e) => e.getBoundingClientRect().width / 100;
      // Within .nb a line breaks only at a <wbr>.
      const lines = (nb) => [...nb.children].reduce((all, e) => { if (e.localName === "wbr") all.push(0); else all[all.length - 1] += w(e); return all; }, [0]);
      return [...document.querySelectorAll("p")].map((p) => [w(p), ...[...p.querySelectorAll(".katex-html > .katex-base, .run > .katex-base")].map(w), ...[...p.querySelectorAll(".katex-html > .nb")].flatMap(lines)]);
    });
    sizes.forEach(([w, ...parts], i) => { const up = (x) => Math.ceil(x * 10) / 10; all[i].w = up(w); all[i].b = up(Math.max(0, ...parts)); });
  } finally { await browser.close(); rmSync(dir, { recursive: true, force: true }); }
}

const { macros, items } = JSON.parse(readFileSync(0, "utf8"));
const all = items.map((x) => set(x, macros));
if (process.argv[2] !== "try" && !all.some((x) => x.error) && all.length) await widths(all);
process.stdout.write(JSON.stringify(all));
