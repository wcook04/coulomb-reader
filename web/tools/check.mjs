// Reads the whole page and presses everything on it, at eight window sizes, and prints what is wrong and how much was read and pressed.
// Everywhere: errors and failed requests, sideways scrolling, text over text, text that is cut off, covered or under 13 px, formulas wider
// than their place, too little contrast. The passages: one lit at a time, the pane about that passage, with its tabs, its place name and its
// own note. Then the switch between the two texts, the changes, the questions and guides, the links and the way back, the sections and topics,
// the sheet of a phone, the keyboard, and the place kept. The text has hundreds of passages: two sizes press all of them, the others a part.
//   node tools/check.mjs [name of a size]          (with the site running; SITE is another address, PAGES=3 opens three browsers of about 2 GB each)
//   ONLY=links,dark node tools/check.mjs          only those of the checks below; ALL=1 prints every place of a fault, TIMES=1 how long each check takes
//   LONG=1500 ONLY=dark node tools/check.mjs little    more seconds for each check, on a busy computer
//   SHARE=2/8 ONLY=notes node tools/check.mjs phone    the second eighth of the notes, so that all of them can be read side by side
//   SAMPLE=1 ONLY=passages,dark node tools/check.mjs phone    a shorter sample of passage holds and dark mode
//   BREAK='<JavaScript>' node tools/check.mjs      runs that in the page first, to see that a check can fail
import { existsSync, readdirSync, readFileSync } from "node:fs";
import { open, SITE } from "./browser.mjs";
import { labelOf } from "../src/graph/graph.ts";

const SIZES = [["laptop", 1440, 790], ["phone", 390, 844], ["small", 1100, 760], ["tablet", 820, 1180], ["monitor", 2560, 1313], ["little", 360, 640], ["desktop", 2000, 1040], ["narrow", 900, 700]];
/** The sizes that press everything, one for each kind of page. The others repeat only a part of it. */
const FULL = ["laptop", "phone"], PAGES = Number(process.env.PAGES ?? 1), LONG = Number(process.env.LONG ?? 600), [SHARE, SHARES] = (process.env.SHARE ?? "1/1").split("/").map(Number);
const began = Date.now(), file = (f, none) => { const u = new URL(f, import.meta.url); return existsSync(u) ? JSON.parse(readFileSync(u, "utf8")) : none; };

/** Check the joined records against the passages served by this site. Quoted words keep
    their own index even when several passages of the edition come from one paragraph. */
const { records, graph: MAP, original } = file("../content/joined.json");
const NOTES = Object.fromEntries(Object.entries(records).map(([id, r]) => [id, r.note]));
const CHANGES = file("../content/changes.json", {}), PAIRS = file("../content/aligned.json", {}), GRAPH = new Set(MAP.nodes.map((n) => n.id));
const PAPERS = Object.fromEntries(await Promise.all(["funnel", "original"].map(async (v) => {
  const r = await fetch(`${SITE}data/${v}.json`);
  if (!r.ok) throw new Error(`${r.status} data/${v}.json`);
  return [v, await r.json()];
})));
const extra = new Map();
for (const [owner, note] of Object.entries(NOTES)) note.points.forEach((point, i) => {
  for (const id of Object.keys(point.originalWords ?? {})) if (original[id] !== owner) extra.set(id, [...(extra.get(id) ?? []), `${id}~${owner}~${i}`]);
});
const sectionsOf = (v) => PAPERS[v].sections.map((s) => ({ id: s.id, level: s.level, first: s.passages.find((p) => p.id !== "abstract-1")?.id }));
const passagesOf = (v) => PAPERS[v].sections.flatMap((s) => s.passages.map((p) => {
  const ours = v === "funnel" ? p.id : original[p.id], n = NOTES[ours], c = v === "funnel" ? CHANGES[p.id] : undefined;
  const marks = (n?.points ?? []).flatMap((x, i) => (v === "funnel" ? x.words : x.originalWords?.[p.id]) ? [`${p.id}~${i}`] : []);
  const others = extra.get(p.id) ?? [];
  return {
    id: p.id, kind: p.kind, section: s.id, topic: n?.topic, name: p.id === "abstract-1" ? "About this edition" : p.kind === "ref" ? `Reference ${p.n ?? p.id.split("-").at(-1)}` : p.kind === "statement" && p.n ? `${p.what} ${p.n}` : p.kind === "figure" && p.n ? `Figure ${p.n}` : undefined,
    asks: n?.rows?.length ?? 0, points: (n?.points.length ?? 0) + others.length, steps: n?.guide?.length ?? 0, scene: !!n?.scene, marks: [...marks, ...others],
    funnelOnly: v === "original" ? (n?.points.length ?? 0) - marks.length : 0,
    kinds: c?.kinds.length ?? 0, from: c?.from ?? [], tabs: ["note", ...(CHANGES[ours]?.full?.length ? ["full"] : []), ...(GRAPH.has(ours) || (p.kind === "ref" && labelOf(MAP, p)) ? ["graph"] : []), ...(c && !(c.kinds.every((k) => k === "same") && !c.why) ? ["changes"] : []), ...(records[ours]?.lean.length ? ["lean"] : [])],
  };
}));
const ALL = { funnel: passagesOf("funnel"), original: passagesOf("original") }, PASSAGES = ALL.funnel, SECTIONS = { funnel: sectionsOf("funnel"), original: sectionsOf("original") };
const ASKS = PASSAGES.filter((p) => p.points).filter((_, i) => i % SHARES === SHARE - 1).reduce((n, p) => n + p.asks, 0), STEPS = PASSAGES.reduce((n, p) => n + p.steps, 0);
/** The figures with a moving point, and the passages with a model. */
const MOVING = readdirSync(new URL("../../edition/figures", import.meta.url)).filter((f) => f.endsWith(".live.json")).length, MODELS = PASSAGES.filter((p) => p.scene).length;
/** Every passage that has something of its own, and of the others one in `n`. */
const some = (n, all = PASSAGES) => all.filter((p, i) => i % n === 0 || p.points || p.kinds || p.kind === "figure").map((p) => p.id);
// A short check has every 29th passage and five more: the abstract, the main theorem, a definition, a long passage and a formula that is
// fitted to its place.
const sample = process.env.SAMPLE === "1";
const inspect = (n) => sample
  ? PASSAGES.filter((p, i) => i % Math.max(29, n) === 0 || ["abstract-2", "1.2-6", "1.1.1-1", "5.2-15", "8.3-19"].includes(p.id)).map((p) => p.id)
  : some(n);
if (sample) console.log("Sampling passage holds and dark mode. All other checks keep their usual coverage.");
/** Passages to try the hands on: a paragraph, a statement that the graph knows, and one that a reader can have in the middle of a text. */
const TEXTS = PASSAGES.filter((p) => p.kind === "text"), ONE = TEXTS[Math.floor(TEXTS.length / 3)].id, STATED = (PASSAGES.find((p) => p.kind === "statement" && p.tabs.length > 1 && p.points) ?? PASSAGES.find((p) => p.kind === "statement" && p.tabs.length > 1) ?? PASSAGES.find((p) => p.kind === "statement")).id;

/** Runs in the page. What is wrong with everything drawn in `scope`, and how many pieces of text were read. The words
    after a line “|” say where, so that one fault in many places is one fault. */
function look(scope) {
  const out = [], short = (s) => s.trim().replace(/\s+/g, " ").slice(0, 50), over = document.documentElement.scrollWidth - innerWidth;
  if (over > 1) out.push(`scrolls sideways by ${over} px`);
  const canvas = (window.__c ??= Object.assign(document.createElement("canvas"), { width: 1, height: 1 }).getContext("2d", { willReadFrequently: true })), known = (window.__k ??= new Map());
  const rgba = (c) => { if (!known.has(c)) { canvas.clearRect(0, 0, 1, 1); canvas.fillStyle = c; canvas.fillRect(0, 0, 1, 1); const d = canvas.getImageData(0, 0, 1, 1).data; known.set(c, [d[0], d[1], d[2], d[3] / 255]); } return known.get(c); };
  const on = (a, b) => [0, 1, 2].map((i) => a[i] * a[3] + b[i] * (1 - a[3])).concat(1);
  const lum = (c) => [0, 1, 2].map((i) => c[i] / 255).map((v) => (v <= 0.03928 ? v / 12.92 : ((v + 0.055) / 1.055) ** 2.4)).reduce((s, v, i) => s + v * [0.2126, 0.7152, 0.0722][i], 0);
  const LAYERS = ".topbar, .where__list, .contents, .pane, .pane-open, .skip-link";
  const texts = [], root = document.querySelector(scope);
  if (!root) return { out: [`there is no ${scope}`], read: 0 };
  // Nothing in the pane or in the text stands still while the rest of it scrolls.
  for (const el of root.querySelectorAll("*")) if (el.closest(".pane__body, .paper")) { const p = getComputedStyle(el).position; if (p === "sticky" || p === "fixed") out.push(`stands still over the text: ${el.className || el.tagName}`); }
  const it = document.createTreeWalker(root, NodeFilter.SHOW_TEXT);
  let read = 0;
  while (it.nextNode()) {
    const t = it.currentNode, el = t.parentElement;
    if (!t.data.trim() || el.closest("noscript, script, style, .visually-hidden, .skip-link, .katex") || !el.checkVisibility({ opacityProperty: true, visibilityProperty: true })) continue;
    const s = getComputedStyle(el), svg = el.closest("svg"), px = parseFloat(s.fontSize) * (svg?.getScreenCTM?.()?.a ?? 1);
    if (s.clip.startsWith("rect(0") || s.clipPath === "inset(50%)") continue;
    read++;
    if (px < 12.95 && !el.closest("sup, sub, .mo-sub, .mo svg tspan")) out.push(`${px.toFixed(1)} px: ${short(t.data)}`);
    const r = document.createRange(); r.selectNodeContents(t);
    let clip = { left: -1e6, top: -1e6, right: 1e6, bottom: 1e6 }, cut; const layer = el.closest(LAYERS), grounds = [];
    for (let p = el; p; p = p.parentElement) {
      const q = getComputedStyle(p), bg = rgba(q.backgroundColor);
      if (bg[3] > 0 && !grounds.some((g) => g[3] === 1)) grounds.push(bg);
      if (p.matches(".blk[data-lit]") && !el.closest(".blk__n") && !grounds.some((g) => g[3] === 1)) { const wash = getComputedStyle(p, "::after"), c = rgba(wash.backgroundColor); grounds.push([c[0], c[1], c[2], c[3] * wash.opacity]); }
      if (p === document.documentElement || p === document.body || !/auto|scroll|hidden|clip/.test(q.overflowX + q.overflowY)) continue;
      const b = p.getBoundingClientRect(), scrolls = /auto|scroll/.test(q.overflowY);
      // A row that ends in an ellipsis and has a tip counts as far as it is shown.
      if (q.textOverflow === "ellipsis" && el.closest("[title]")) cut = b;
      if (!scrolls || p.scrollWidth <= p.clientWidth + 1) for (const c of r.getClientRects()) if (c.width > 1 && (Math.min(c.right, cut?.right ?? 1e6) > b.right + 1.5 || c.left < b.left - 1.5 || (!scrolls && (c.bottom > b.bottom + 2 || c.top < b.top - 2)))) { out.push(`cut off | ${short(t.data)}`); break; }
      if (/auto|scroll/.test(q.overflowX) && p.scrollWidth > p.clientWidth + 1) out.push(`scrolls sideways inside: ${short(p.textContent)}`);
      clip = { left: Math.max(clip.left, b.left), top: Math.max(clip.top, b.top), right: Math.min(clip.right, b.right), bottom: Math.min(clip.bottom, b.bottom) };
    }
    const ground = grounds.reverse().reduce((under, g) => on(g, under), [255, 255, 255, 1]), ink = on(rgba(svg && s.fill !== "none" ? s.fill : s.color), ground), [hi, lo] = [lum(ink), lum(ground)].sort((a, b) => b - a), ratio = (hi + 0.05) / (lo + 0.05);
    if (!el.closest(":disabled") && ratio < (px >= 24 || (px >= 18.6 && +s.fontWeight >= 700) ? 3 : 4.5) - 0.02) out.push(`too little contrast in ${el.closest(".paper, .pane, .topbar, .contents")?.className.split(" ")[0] ?? "the page"} ${el.className?.baseVal ?? (el.className || el.tagName)} | ${ratio.toFixed(2)}, “${short(t.data)}”`);
    let seen = false;
    for (const c of r.getClientRects()) {
      if (c.width < 1.5) continue;
      if (Math.min(c.right, cut?.right ?? 1e6) > innerWidth + 1 || c.left < -1) out.push(`outside the window: ${short(t.data)}`);
      const x = { left: Math.max(c.left, clip.left), top: Math.max(c.top, clip.top) + c.height * 0.22, right: Math.min(c.right, clip.right), bottom: Math.min(c.bottom, clip.bottom) - c.height * 0.22 };
      if (x.right - x.left <= 1 || x.bottom - x.top <= 1) continue;
      texts.push({ ...x, layer, t, say: short(t.data) });
      // What is on top at the middle of a line is the line itself. The page may pass under the bar and under the sheet.
      const top = !seen && x.top > 0 && x.bottom < innerHeight && document.elementFromPoint((x.left + x.right) / 2, (x.top + x.bottom) / 2);
      if (!top) continue;
      seen = true;
      // The letters of a model let a press through to what lies under them. What is drawn after a letter covers it, if it is not transparent.
      const model = el.closest(".mo svg");
      if (model?.contains(top)) { const q = getComputedStyle(top); if (!(top.compareDocumentPosition(el) & Node.DOCUMENT_POSITION_PRECEDING) || q.fill === "none" || rgba(q.fill)[3] * q.fillOpacity * q.opacity < 0.5) continue; }
      // A formula has helper boxes without a height, which draw nothing.
      if (!top.contains(el) && !el.contains(top) && !(top.closest(".katex") && top.getBoundingClientRect().height < 1) && !(top.closest(".katex") && top.closest(".psg, .view, .ln, figcaption")?.contains(el)) && !(top.closest(LAYERS) && top.closest(LAYERS) !== layer)) out.push(`covered by ${top.className?.baseVal ?? (top.className || top.tagName)}: ${short(t.data)}`);
    }
  }
  // A formula is read as a whole: its signs stand over each other by design.
  for (const m of root.querySelectorAll(".katex")) {
    const inner = m.querySelector(".katex-html"), r = inner?.getBoundingClientRect(); if (!r?.width || !m.checkVisibility({ opacityProperty: true, visibilityProperty: true })) continue;
    read++; const px = parseFloat(getComputedStyle(m).fontSize), say = `the formula ${short(m.dataset.tex ?? m.textContent)}`; if (px < (innerWidth < 375 || (m.closest(".eq-m")?.clientWidth ?? 999) < 320 ? 10 : 11.5)) out.push(`${px.toFixed(1)} px: ${say}`);
    const box = m.closest(".psg, .pane__body, figcaption, h2, h3, .contents, .topbar")?.getBoundingClientRect(), parts = [...inner.children].map((x) => x.getBoundingClientRect()), right = Math.max(...parts.map((x) => x.right)), left = Math.min(...parts.map((x) => x.left));
    if (box && (right > box.right + 7 || left < box.left - 7)) out.push(`a formula is wider than its place by ${Math.round(Math.max(right - box.right, box.left - left))} px | ${short(m.dataset.tex ?? "")}`);
  }
  texts.sort((a, b) => a.top - b.top);
  for (let i = 0; i < texts.length; i++) for (let j = i + 1; j < texts.length && texts[j].top < texts[i].bottom; j++) {
    const a = texts[i], c = texts[j];
    if (a.t !== c.t && a.layer === c.layer && Math.min(a.right, c.right) - Math.max(a.left, c.left) > 1.5 && Math.min(a.bottom, c.bottom) - Math.max(a.top, c.top) > 1.5) out.push(`text over text: “${a.say}” and “${c.say}”`);
  }
  return { out: [...new Set(out)], read };
}

/** Runs in the page before anything else: the hands and eyes of the checks, as window.T. */
function hands({ all, sections, one }) {
  const T = (window.T = { found: [], did: {}, one, /** The passages of the text that is open. */ get passages() { return all[document.querySelector(".paper")?.dataset.v ?? "funnel"]; }, known: (to, at = to.split("?")[0]) => Object.values(all).some((l) => l.some((x) => x.id === at)) || Object.values(sections).some((l) => l.some((s) => s.id === at)) }), $ = (s, of = document) => of.querySelector(s), $$ = (s, of = document) => [...of.querySelectorAll(s)];
  Object.assign(T, { $, $$ });
  T.say = (what, where = "") => void T.found.push([what, where]);
  T.count = (what, n = 1) => { T.did[what] = (T.did[what] ?? 0) + n; };
  T.take = () => { const x = { found: T.found, did: T.did }; T.found = []; T.did = {}; return x; };
  T.look = (scope, where) => { const { out, read } = window.__look(scope); T.count("texts", read); for (const x of out) { const [what, which] = x.split(" | "); T.say(what, [which, where].filter(Boolean).join(", ")); } };
  T.tick = () => new Promise((r) => { const c = new MessageChannel(); c.port1.onmessage = () => { c.port1.close(); r(); }; c.port2.postMessage(0); });
  T.frame = () => new Promise((r) => requestAnimationFrame(() => requestAnimationFrame(() => setTimeout(r))));
  /** A moment after a scroll: the lit passage and the left column have followed. */
  T.after = () => new Promise((r) => requestAnimationFrame(() => setTimeout(r, 4)));
  T.until = async (f, ms = 2500) => { for (const end = performance.now() + ms; ;) { const x = f(); if (x || performance.now() > end) return x; await new Promise((r) => setTimeout(r, 3)); } };
  /** The words without the marks that only keep a line from breaking, such as the one in the name of a model. */
  T.squash = (s) => (s ?? "").replace(/\u2060/g, "").replace(/\s+/g, " ").trim();
  T.bar = () => $(".topbar").getBoundingClientRect().bottom;
  /** Where the part of the window ends in which the text can be read. */
  T.foot = () => (one && $(".pane") ? $(".pane").getBoundingClientRect().top : innerHeight);
  T.lit = () => $$(".blk[data-lit]").map((x) => x.id.slice(2));
  T.held = () => $(".blk[data-lit='held']")?.id.slice(2);
  /** Puts something at a part of the window's height, and returns where it stands. */
  T.put = (el, part = 0.4) => { const b = el.getClientRects()[0] ?? el.getBoundingClientRect(); scrollBy({ top: b.top - innerHeight * part, behavior: "instant" }); };
  /** A press at a point of an element, as a finger or a mouse gives it. What stands over that point is a fault. */
  T.press = async (el, where, b = el.getClientRects()[0]) => {
    const stood = $$(".blk").find((x) => x.getBoundingClientRect().bottom > T.bar() + 4); T.stood = stood && { id: stood.id, top: stood.getBoundingClientRect().top };
    if (!b) { T.say("cannot be pressed, because it is not drawn", where); return; }
    const x = b.left + b.width / 2, y = b.top + b.height / 2, top = document.elementFromPoint(x, y), at = { bubbles: true, cancelable: true, composed: true, clientX: x, clientY: y, view: window, detail: 1 };
    if (!top || !(el.contains(top) || top.contains(el) || (top.closest(".katex") && top.closest(".blk, .view")?.contains(el)))) T.say(`cannot be pressed under ${top ? top.className?.baseVal ?? (top.className || top.tagName) : "the edge of the window"}`, where);
    const on = top && el.contains(top) ? top : el, pointer = { ...at, pointerId: 1, pointerType: one ? "touch" : "mouse", isPrimary: true };
    on.dispatchEvent(new PointerEvent("pointerdown", pointer)); on.dispatchEvent(new PointerEvent("pointerup", pointer)); on.dispatchEvent(new MouseEvent("click", at));
    await T.tick(); await T.tick();
  };
  /** A press inside the pane, which scrolls to it first. The page itself stays. */
  T.inPane = async (el, where) => { const y = scrollY; el.scrollIntoView({ block: "nearest" }); await T.press(el, where); if (!one && Math.abs(scrollY - y) > 1) T.say(`a press in the pane moves the page by ${Math.round(scrollY - y)} px`, where); };
  T.key = async (key) => { (document.activeElement ?? document.body).dispatchEvent(new KeyboardEvent("keydown", { key, bubbles: true, cancelable: true })); await T.tick(); await T.tick(); };
  /** The first plain words of a passage, and the box of their first line. */
  // A marked phrase opens Lean. Choose plain words to exercise holding the passage itself.
  T.words = (id) => {
    const block = document.getElementById(`p-${id}`), text = block.querySelector(".psg, figcaption");
    const it = document.createTreeWalker(text, NodeFilter.SHOW_TEXT);
    while (it.nextNode()) {
      const t = it.currentNode, el = t.parentElement;
      // On a phone a dotted word opens its definition, which the check of the marks covers.
      if (!t.data.trim() || el.closest("a, button, [role=button], .term, svg, .visually-hidden, .katex") || !el.checkVisibility()) continue;
      const r = document.createRange(); r.selectNodeContents(t);
      const box = [...r.getClientRects()].find((b) => b.width > 16);
      if (box) return { el, box };
    }
    // A paragraph can consist entirely of a linked display. Its margin remains a passage target.
    const b = block.getBoundingClientRect();
    for (const f of [0.5, 0.25, 0.75, 0.1, 0.9]) for (const x of [b.right - 1, b.left + 1]) {
      const y = b.top + b.height * f, el = document.elementFromPoint(x, y);
      if (el && block.contains(el) && !el.closest("a, button, [role=button]")) return { el: block, box: new DOMRect(x - 1, y - 1, 2, 2) };
    }
    return { el: block, box: new DOMRect(b.right - 2, b.top + 1, 2, 2) };
  };
  /** The beginning of a passage. A figure can be higher than the window. */
  T.top = (id) => { const { top } = document.getElementById(`p-${id}`).getBoundingClientRect(); return { top: top + 2, bottom: top + 22 }; };
  T.hold = async (id, part, where = id) => { let w = T.words(id); scrollBy({ top: w.box.top - innerHeight * part, behavior: "instant" }); w = T.words(id); const y = scrollY; await T.press(w.el, where, w.box); await T.still(); return { y, words: () => T.words(id).box }; };
  /** The sheet of a phone rises for a moment. */
  T.still = async () => { await Promise.all(($(".pane")?.getAnimations() ?? []).map((a) => a.finished.catch(() => undefined))); };
  T.close = async () => { if (T.held()) { await T.press($(".pane__close"), "the Close button"); await T.until(() => !$(".pane")); } };
  T.tab = async (t) => { await T.press($(`#tab-${t}`), `tab ${t}`); };
  /** One passage is lit, and the pane is about it. */
  T.about = (id, where = id) => {
    const lit = T.lit(), pane = $(".pane"), p = T.passages.find((x) => x.id === (id ?? lit[0]));
    if (lit.length !== 1) T.say(`${lit.length} passages are lit`, where);
    if (id && lit[0] !== id) T.say(`the lit passage is ${lit[0]}`, where);
    if (!pane) return T.say("there is no pane", where);
    if (pane.dataset.at !== lit[0]) T.say(`the pane is about ${pane.dataset.at}`, where);
    if (p?.name && T.squash($(".pane__place span").textContent) !== p.name) T.say(`the place name is ${$(".pane__place span").textContent} and not ${p.name}`, where);
    if (T.squash($(".pane__body").innerText).length < 12) T.say("the pane is blank", where);
  };
  /** The words that were pressed can be read above the sheet and under the bar. */
  T.inSight = (b, what, where) => { if (b.top < T.bar() - 1 || b.bottom > T.foot() + 1) T.say(`${what} ${b.top < T.bar() - 1 ? "above the window or under the bar" : one ? "under the sheet" : "below the window"}`, where); };
  /** A place that a link leads to: a passage, or the heading of a section. */
  T.target = (at) => document.getElementById(`p-${at}`) ?? document.getElementById(`h-${at}`);
  T.arrived = async (at, where) => {
    await T.still(); await T.frame();
    if (/^o?abstract/.test(at) && scrollY <= 1 && T.target(at)?.getBoundingClientRect().top < T.foot() - 40) return;
    if (!T.target(at)) { T.say(`a link leads to no place: ${at}`, where); return; }
    const b = T.target(at).getBoundingClientRect(), last = document.documentElement.scrollHeight - innerHeight - scrollY < 2;
    if (b.top < T.bar() || b.top > (last ? innerHeight : T.foot()) - 40) T.say(`does not arrive: ${b.top < T.bar() ? "its place is above the window" : b.top > innerHeight - 40 ? "its place is below the window" : "its place is under the sheet"}`, where);
  };
  /** The way back from a link returns to the exact place, by its button, by Escape or by the browser. */
  T.back = async (y, how, where) => {
    const button = $(".topbar__back"), was = T.stood, off = () => { const el = was && document.getElementById(was.id); return el ? Math.round(el.getBoundingClientRect().top - was.top) : Math.round(scrollY - y); };
    if (!button) T.say("leaves no way back in the bar", where);
    if (how === "Escape") await T.key("Escape"); else if (how === "the button" && button) await T.press(button, where); else history.back();
    await T.until(() => !$(".topbar__back") && Math.abs(off()) <= 1, 600); await T.frame();
    // The scroll position may differ where a passage above has taken its final height. The text stands where it stood.
    if (Math.abs(off()) > 1) T.say("the way back misses the place", `${where}, by ${how}, ${off()} px`);
    if ($(".topbar__back")) T.say("the way back stays after its use", where);
  };
}

/* ---- The checks. Each one starts on a page that has just been loaded. `p` is the page, and `size` says what kind of page it is. ---- */
const CHECKS = {
  /** Both texts as they open: all the words, every mark of a note, every control with a name. */
  async page(p, { full, start }) {
    for (const v of ["funnel", "original"]) {
      if (v === "original") await start("#/?v=original");
      await p.evaluate(async (v) => {
        const { T } = window, { $, $$ } = T;
        T.look("body", v);
        for (const x of T.passages) for (const m of x.marks) if (!$(`.rd-words[data-note="${m}"]`, T.target(x.id))) T.say("the words of a point are not in the text", m);
        if ($$(".blk").length !== T.passages.length) T.say(`${$$(".blk").length} passages are on the page and ${T.passages.length} in the text`, v);
        if ($(".versions__one[aria-pressed='true']")?.dataset.v !== v) T.say("the switch does not say which text is open", v);
        if (!T.one) T.about(T.passages.find((p) => p.id !== "abstract-1").id, `${v}, as the page opens`); else if ($(".pane")) T.say("the sheet is open before anything is pressed");
        for (const a of $$(".paper a[href^='#/']")) if (!T.known(a.getAttribute("href").slice(2))) T.say("a link leads to no place", `${a.getAttribute("href")} in ${a.closest("[id]")?.id}`);
        for (const x of $$(".drawing__none")) T.say("a drawing is missing", x.closest(".blk").id);
        for (const x of $$("a, button, [role=button][tabindex='0']")) if (x.checkVisibility() && !(x.getAttribute("aria-label") || T.squash(x.textContent) || x.querySelector("img")?.alt)) T.say("a control has no name", x.className);
        T.count("passages read", $$(".blk").length);
      }, v);
      if (!full) break;
    }
  },
  /** Passages held in turn, on every tab. The tab stays the chosen one, and a passage without it shows Explanation. */
  async passages(p, { full, one }) {
    await p.evaluate(async ({ list, few, probe }) => {
      const { T } = window, { $, $$, one } = T, parts = [0.3, 0.42, 0.52, 0.62, 0.8], ways = ["Close", "a second press", "Escape", "Back", "a press beside the text"];
      let k = 0;
      for (const tab of ["note", "full", "graph", "changes", "lean"]) {
        const with_ = T.passages.filter((x) => x.tabs.includes(tab)); if (!with_.length) continue;
        await T.hold(with_.find((x) => x.id === probe)?.id ?? with_[0].id, 0.4); await T.tab(tab); if (one) await T.close();
        // Of the other tabs, some passages that have them, and two that do not.
        const ids = tab === "note" ? list : [...with_.filter((_, i) => i % few === 0).map((x) => x.id), ...T.passages.filter((x) => !x.tabs.includes(tab)).slice(3, 5).map((x) => x.id)];
        for (const id of ids) {
          const x = T.passages.find((q) => q.id === id), shown = x.tabs.includes(tab) ? tab : "note", where = `${id}, ${tab}`, { y, words } = await T.hold(id, parts[k % 5], where);
          // Full loads a section on demand. Check the text and the position of
          // the pressed line after the sheet has fitted the loaded section.
          if (shown === "full") {
            if (!await T.until(() => $(".pane .full__psg, .pane .full__fig"))) T.say("the Full tab did not load its passage", where);
            await T.frame();
          }
          T.count("passages held"); if ($(".pane")) T.inSight(words(), "the pressed words are", where);
          if (one && $(".pane") && $(".pane").dataset.tab !== shown) { T.say("the chosen tab is lost when the sheet closes", where); await T.tab(shown); await T.still(); }
          T.about(id, where);
          if (!T.held()) T.say("a press does not hold the passage", where);
          if (!$(".pane")) continue;
          if (!one && Math.abs(scrollY - y) > 1) T.say(`the press moves the page by ${Math.round(scrollY - y)} px`, where);
          const has = $$(".tabs__tab").map((t) => t.id.slice(4)).join(" "), now = $(".tabs__tab[aria-selected='true']")?.id.slice(4);
          if (has !== x.tabs.join(" ")) T.say(`its tabs are ${has} and not ${x.tabs.join(" ")}`, id);
          if (now !== shown || $(".pane").dataset.tab !== shown) T.say(`the tab is ${now} and not ${shown}`, where);
          if (shown === "note" && x.points) { const n = [$$(".bullets li").length, $$(".ask__q").length, $$(".steps .step").length].join(); if (n !== [x.points, x.asks, x.steps].join()) T.say(`points, questions and steps are ${n}`, where); if ($$(".note__edition").length !== x.funnelOnly) T.say("the funnel-edition labels do not match the supplementary explanations", where); if (x.scene && !$(".note__scene svg, .note__scene canvas")) T.say("the moving picture is missing", where); }
          if (shown === "changes") { if ($$(".kinds__one").length !== x.kinds) T.say("the kinds of change are not those of the passage", where); /* A passage that the paper does not have says so. */ if ($$(".changes section").length < 1 && !$(".changes > .changes__most")) T.say("the Changes tab shows no text", where); }
          if (shown === tab) { T.look(".pane", where); T.count("tabs read"); }
          // The sheet closes in five ways, and the page is where it was.
          if (one) {
            const way = ways[(k + Math.floor(k / 5)) % 5];
            if (way === "Close") await T.press($(".pane__close"), where); else if (way === "Escape") await T.key("Escape"); else if (way === "Back") history.back();
            else if (way === "a second press") { const w = T.words(id); if (w.box.bottom < T.foot() && w.box.top > T.bar()) await T.press(w.el, where, w.box); else history.back(); } else { $(".paper").dispatchEvent(new MouseEvent("click", { bubbles: true, cancelable: true })); await T.tick(); }
            if (!(await T.until(() => !$(".pane"), 800))) { T.say(`${way} does not close the sheet`, where); await T.close(); }
            await T.frame();
            if (Math.abs(scrollY - y) > 1) T.say("after the sheet closes the page is not where it was", `${where}, by ${way}, ${Math.round(scrollY - y)} px`);
            if (T.lit().length) T.say("a passage stays lit without the sheet", where);
          }
          k++;
        }
      }
    }, { list: inspect(full ? (one ? 6 : 3) : 24), few: full && !sample ? 9 : 40, probe: STATED });
  },
  /** The switch: the lit passage gives way to the corresponding one at the same height, and back to itself. */
  async switch(p, { full, start }) {
    const authors = new Map(ALL.original.map((passage) => [passage.id, passage]));
    const targets = Object.fromEntries(PASSAGES.filter((passage) => passage.from.length).map((passage) => {
      const named = passage.kind === "statement" && passage.name && passage.from.find((id) => authors.get(id)?.kind === "statement" && authors.get(id)?.name === passage.name);
      return [passage.id, named || passage.from[0]];
    }));
    const sample = some(24).filter((_, i, all) => i % Math.ceil(all.length / (full ? 9 : 3)) === 0);
    await p.evaluate(async ({ list, targets }) => {
      const { T } = window, { $, one } = T, other = async (v) => { await T.press($(`.versions__one[data-v="${v}"]`), `the switch to ${v}`); if (!(await T.until(() => $(".paper")?.dataset.v === v, 8000))) T.say("the switch does not change the text", v); await T.until(() => !$(".paper[data-later]"), 4000); await T.frame(); };
      const top = (id) => document.getElementById(`p-${id}`).getBoundingClientRect().top;
      for (const [i, id] of list.entries()) { const held = one || i % 2 === 0;
        const where = `${id}, ${held ? "held" : "lit by the scroll"}`; await T.hold(id, [0.3, 0.45, 0.6][i % 3], where);
        // On a phone the sheet is over the text, and the bar stays free.
        if (!held) { await T.key("Escape"); await T.frame(); if (T.lit()[0] !== id) continue; }
        const was = top(id), before = scrollY; await other("original");
        const now = T.lit()[0] ?? (one ? undefined : "nothing"); T.count("turns of the text");
        if ((!one || held) && targets[id] && now !== undefined && now !== targets[id]) T.say(`the authors’ text lights ${now}, expected ${targets[id]}`, where);
        if (!one && now === "nothing") { T.say("no passage is lit after the switch", where); continue; }
        if (now && now !== "nothing") {
          // Near the ends of the page there may be nothing left to scroll by.
          const free = scrollY > 2 && scrollY < document.documentElement.scrollHeight - innerHeight - 2;
          if (was > T.bar() && free && Math.abs(top(now) - was) > 2) T.say(`the switch moves the lit passage by ${Math.round(top(now) - was)} px`, where);
          if (held !== !!T.held() && !one) T.say(held ? "the switch lets go of the passage" : "the switch holds a passage", where);
        }
        if (i % 6 === 0) { T.look(".topbar", "after the switch"); if ($(".pane")) T.look(".pane", `beside the authors’ text, ${now}`); }
        await other("funnel"); const back = T.lit()[0];
        if (!one && back !== id) T.say(`the switch back lights ${back}`, where);
        // The passages above take their heights first.
        if (back === id) await T.until(() => Math.abs(top(id) - was) <= 6, 4500);
        if (back === id && Math.abs(top(id) - was) > 6 && before > 2) T.say(`after two switches the passage is ${Math.round(top(id) - was)} px from where it was`, where);
        if (!location.hash.includes("v=original") === false) T.say("the address still names the authors’ text", where);
      }
    }, { list: [...new Set(["1.2-6", ...sample])], targets });
    // The text of the other version is asked for early, and a press before it has come is remembered.
    if (!full) return;
    let kept = []; await p.route(/data\/original\.json/, (r) => (kept ? void kept.push(r) : void r.continue()));
    await start(); await p.evaluate(async () => { const { T } = window, { $ } = T; await T.press($(".versions__one[data-v='original']"), "the switch, before the text has come"); await T.frame(); if (!$(".versions__one[aria-busy='true']") && $(".paper").dataset.v === "funnel") T.say("nothing says that the other text is on its way"); });
    const late = kept; kept = undefined; for (const r of late) await r.continue();
    await p.waitForFunction(() => document.querySelector(".paper").dataset.v === "original", undefined, { timeout: 5000 }).catch(() => p.evaluate(() => window.T.say("a press on the switch is lost while the text loads")));
    await p.unroute(/data\/original\.json/);
  },
  /** The Explanation tab: every question opens and closes. Every number of a note leads to its source, and every link to its place and back. */
  async notes(p, { full }) {
    await p.evaluate(async ([at, of]) => {
      const { T } = window, { $, $$, one } = T;
      for (const x of T.passages.filter((x) => x.points).filter((_, i) => i % of === at)) {
        await T.hold(x.id, 0.3); if (!$(".pane")) continue;
        if ($(".pane").dataset.tab !== "note") await T.tab("note");
        const by = $$(".ask__a"); if (by.length > 1) T.say("more than one question is open from the start", x.id); else if (by[0] && by[0].getBoundingClientRect().bottom > $(".pane__body").getBoundingClientRect().bottom + 2) T.say("the answer that is open from the start is not whole in the pane", x.id);
        const ask = (i) => $$(".ask__q")[i];
        for (let i = 0; i < x.asks; i++) {
          const where = `${x.id}, question ${i + 1}`;
          if (ask(i).getAttribute("aria-expanded") === "true") await T.inPane(ask(i), where);
          if (ask(i).parentElement.querySelector(".ask__a")) T.say("a question does not close", where);
          await T.inPane(ask(i), where); T.count("questions");
          if (T.squash(ask(i).parentElement.querySelector(".ask__a")?.innerText).length < 10) { T.say("a question does not open", where); continue; }
          T.look(".pane", where);
        }
        for (const el of $$(".cite-n button")) {
          const words = T.squash(el.textContent), where = `${x.id}, number ${words}`; await T.inPane(el, where); await T.frame(); T.count("numbers of notes");
          const li = $(".src li[data-lit]"), b = li?.getBoundingClientRect(), v = $(".pane__body").getBoundingClientRect();
          if (!li || $$(".src li[data-lit]").length !== 1 || T.squash($(".src__n", li).textContent) !== words) T.say("the number of a note does not light its source", where); else if (b.top < v.top - 1 || Math.min(b.bottom, b.top + v.height) > v.bottom + 1) T.say("the lit source is out of sight in the pane", where);
        }
        for (let i = 0; i < $$(".pane a[href^='#/']").length; i++) {
          const a = $$(".pane a[href^='#/']")[i], to = a.getAttribute("href").slice(2), where = `${x.id}, the link ${T.squash(a.textContent)}`;
          a.scrollIntoView({ block: "nearest" }); let was, same = 0; await T.until(() => { const { top } = a.getBoundingClientRect(); same = top === was ? same + 1 : 0; was = top; return same > 5; }, 1500);
          // On a busy computer the pane can take a moment to scroll there.
          const seen = () => { const b = a.getClientRects()[0]; return b && a.contains(document.elementFromPoint(b.left + b.width / 2, b.top + b.height / 2)); };
          if (!seen()) { a.scrollIntoView({ block: "nearest" }); await T.until(seen, 1500); }
          await T.frame(); const y = scrollY, answers = () => $$(".pane .ask__q").map((q) => q.getAttribute("aria-expanded")).join(), before = answers(); await T.press(a, where); T.count("links in notes"); await T.arrived(to, where); await T.back(y, "the button", where); await T.still();
          if (T.held() !== x.id) T.say(`the way back from a link in a note holds ${T.held()}`, where);
          if (answers() !== before) T.say("the way back from a link in a note opens or closes answers", where);
        }
        if (one) await T.close();
      }
    }, full ? [SHARE - 1, SHARES] : [0, 6]);
  },
  /** The guides to the figures: a step lights its own marks and makes others faint, and nothing stays faint afterwards. */
  async guides(p) {
    await p.evaluate(async () => {
      const { T } = window, { $, $$, one } = T;
      for (const x of T.passages.filter((x) => x.steps)) {
        await T.hold(x.id, 0.7); await T.tab("note");
        const marks = () => $$(".drawing svg [class*='f-'], .drawing svg [class*='s-']", document.getElementById(`p-${x.id}`)).filter((m) => m.getClientRects().length), dim = (m) => { for (let e = m; e && !e.matches(".blk"); e = e.parentElement) if (+getComputedStyle(e).opacity < 0.5) return true; return false; }, faint = () => marks().filter(dim);
        const settled = async () => { await T.frame(); await Promise.all(document.getAnimations().filter((a) => a instanceof CSSTransition).map((a) => a.finished.catch(() => undefined))); await T.tick(); };
        const over = async (el, type) => { el.dispatchEvent(new PointerEvent(type, { bubbles: true, pointerType: "mouse", relatedTarget: type === "pointerout" ? document.body : null })); await T.tick(); await settled(); };
        if (!(await T.until(() => marks().length, 2000))) { T.say("a figure with a guide has no marks with roles", x.id); continue; }
        if (faint().length) T.say("marks are faint before a step is pointed at", x.id);
        for (let i = 0; i < x.steps; i++) {
          const where = `${x.id}, step ${i + 1}`, step = () => $$(".steps .step")[i];
          if (!one) { const y = scrollY; await over(step(), "pointerover"); if (!faint().length) T.say("a step makes nothing faint", where); if (faint().length === marks().length) T.say("a step lights nothing", where); if (Math.abs(scrollY - y) > 1) T.say("pointing at a step moves the page", where); await over(step(), "pointerout"); if (faint().length) T.say("marks stay faint when the pointer has left the step", where); }
          step().scrollIntoView({ block: "nearest" }); await T.press($(".step__n", step()), where); await settled(); T.count("steps");
          const off = faint(), on = marks().filter((m) => !off.includes(m));
          if ($(".step__n", step()).getAttribute("aria-pressed") !== "true" || !on.length) { T.say("a press on a step does not keep its marks lit", where); continue; }
          if (T.held() !== x.id) T.say("a press on a step does not hold the figure", where);
          if (!on.some((m) => { const b = m.getBoundingClientRect(); return b.bottom > T.bar() && b.top < T.foot(); })) T.say("the marks of a pressed step are out of sight", where);
          if (i % 2) await T.key("Escape"); else await T.press($(".step__n", step()), where);
          await settled(); if (faint().length || $(".steps .step[data-on]")) T.say("the marks stay faint after the step is let go", where);
          if (T.held() !== x.id) T.say("letting go of a step lets go of the figure", where);
        }
        if (one) await T.close();
      }
    });
  },
  /** The figures that move: the point on a boundary, by its button and by its line, and the models in the pane, by their button and by the keys.
      Nothing beside them may change its place. */
  async moving(p) {
    await p.evaluate(async () => {
      const { T } = window, { $, $$, one } = T, wait = (ms) => new Promise((r) => setTimeout(r, ms));
      for (const m of $$(".blk [class^='s-']")) if (getComputedStyle(m).stroke === "none") T.say("a line of a drawing is not drawn", m.closest(".blk").id.slice(2));
      for (const row of $$(".paper .live__row")) {
        const where = row.closest(".blk").id.slice(2), play = $(".live__play", row);
        row.scrollIntoView({ block: "center" }); await T.frame();
        if (!play) { T.say("a figure has no button for its moving point", where); continue; }
        const plate = row.parentElement, points = () => $$(".live__point:not([data-off])", plate).map((x) => x.getAttribute("transform")).join(), shown = () => !!$(".live__marks[data-on]", plate), high = document.documentElement.scrollHeight;
        const was = points(); play.click(); await wait(60); if (!shown()) T.say("the button shows no moving point", where);
        await wait(1500); if (points() === was) T.say("the point does not move", where);
        if (document.documentElement.scrollHeight !== high) T.say("the page changes its height while a point moves", where);
        play.click(); await wait(40); const there = points(); await wait(1500); if (points() !== there) T.say("the point does not stop", where);
        const range = $("input", row), set = Object.getOwnPropertyDescriptor(HTMLInputElement.prototype, "value").set, says = $(".live__says", row), line = $(".live__line", row).getBoundingClientRect();
        for (let k = 0; k <= 24; k++) {
          set.call(range, (Number(range.max) * k) / 24); range.dispatchEvent(new Event("input", { bubbles: true })); await T.tick();
          if (says.scrollWidth > says.clientWidth + 1 || says.getBoundingClientRect().height > 48) T.say("the words beside the line do not fit", `${where}: ${T.squash(says.innerText)}`);
        }
        if (document.documentElement.scrollHeight !== high) T.say("the words beside the line change the height of the page", where);
        const stops = $$(".live__stop", row).map((x) => x.getBoundingClientRect());
        stops.forEach((b, k) => { if (k && b.left < stops[k - 1].right - 1) T.say("the stops on the line cover each other", where); });
        if (line.width < 120) T.say("the line under the figure is too short", where);
        T.count("moving points");
      }
      for (const x of T.passages.filter((x) => x.scene)) {
        await T.hold(x.id, 0.7); await T.tab("note");
        const box = () => $(".note__scene figure");
        if (!(await T.until(() => box()?.querySelector("svg"), 3000))) { T.say("a model is not drawn", x.id); continue; }
        const high = box().offsetHeight, state = () => box().innerHTML, play = $$("button", box()).find((b) => /^Play/.test(T.squash(b.textContent)));
        if (!play) T.say("a model has no Play button", x.id);
        else { const was = state(); let moved = false; play.click(); for (let k = 0; k < 7; k++) { await wait(320); moved ||= state() !== was; } if (!moved) T.say("Play changes nothing", x.id); if (Math.abs(box().offsetHeight - high) > 1) T.say("a model changes its height while it plays", x.id); play.click(); await wait(40); }
        for (const s of $$("[role='slider'], input[type='range']", box())) {
          if (!s.getAttribute("aria-label") && !s.getAttribute("aria-labelledby")) T.say("a handle has no name", x.id);
          if (s.matches("input") || !s.checkVisibility({ opacityProperty: true, visibilityProperty: true })) continue;
          const was = state(); s.focus();
          for (const key of ["ArrowLeft", "ArrowRight", "ArrowRight", "ArrowUp"]) { s.dispatchEvent(new KeyboardEvent("keydown", { key, bubbles: true, cancelable: true })); await wait(260); if (state() !== was) break; }
          if (state() === was) T.say("the keys do not move a handle", x.id);
        }
        if (box().scrollWidth > box().clientWidth + 1) T.say("a model is wider than the pane", x.id);
        T.count("models"); document.activeElement?.blur(); if (one) await T.close();
      }
    });
  },
  /** The links of the text: to a passage, a section or a reference, from the page at rest and from the held passage. The larger drawings. */
  async links(p, { full }) {
    await p.evaluate(async (every) => {
      const { T } = window, { $, $$, one } = T, ways = ["the button", "Escape", "the browser"];
      for (const [i, a] of $$(".paper a[href^='#/']").filter((_, i) => i % every === 0).entries()) {
        if (a.matches(".full")) continue;
        const to = a.getAttribute("href").slice(2), id = a.closest(".blk")?.id.slice(2), where = `${T.squash(a.textContent)} in ${id ?? "a heading"}`, from = id && i % 2 ? "with its passage held" : "at rest", at = `${where}, ${from}`;
        if (T.held()) { if (one) await T.close(); else await T.key("Escape"); }
        if (from !== "at rest") await T.hold(id, 0.3);
        // After a long jump the passages on the way get their real heights, so the link is brought to the middle again, as a reader would.
        for (let n = 0, off = 1e6; n < 4 && Math.abs(off) > 60; n++) { off = a.getClientRects()[0].top - (T.bar() + T.foot()) / 2; scrollBy({ top: off, behavior: "instant" }); await T.frame(); }
        const y = scrollY; await T.press(a, at); T.count("links"); await T.arrived(to, at);
        const says = T.squash($(".topbar__back")?.innerText); if (!/^Back to ./.test(says)) T.say(`the way back says “${says}”`, at);
        if (i % 9 === 0) T.look(".topbar", "bar with the way back");
        await T.back(y, ways[i % 3], at); await T.still();
        if (from !== "at rest" && T.held() !== id) T.say("the way back does not restore the pane", at);
      }
      // Words that name a step of the detailed version open it in the pane, and leave no way back.
      for (const a of $$(".paper a.full").filter((_, i) => i % every === 0)) {
        const id = a.closest(".blk").id.slice(2), where = `${T.squash(a.textContent)} in ${id}`; if (T.held()) { if (one) await T.close(); else await T.key("Escape"); }
        T.put(a, 0.3); await T.frame(); await T.press(a, where); T.count("links to the detailed version"); await T.still(); await T.frame();
        if (T.held() !== id) T.say("a link to the detailed version does not hold its passage", where);
        if (!(await T.until(() => $(".pane .full__psg, .pane .full__fig")))) T.say("a link to the detailed version does not open it", where);
        if ($(".topbar__back")) T.say("a link to the detailed version leaves a way back", where);
        // The tab opens at the passage that carries out these words, and marks it if there are others.
        const to = new URLSearchParams(a.getAttribute("href").split("?")[1]).get("f");
        if (to) {
          await T.until(() => $(`.pane [data-full="${to}"]`)); await T.frame(); const el = $(`.pane [data-full="${to}"]`), body = $(".pane__body");
          if (!el) { T.say(`the detailed version of this passage lacks ${to}`, where); continue; }
          const p = el.getBoundingClientRect(), b = body.getBoundingClientRect(), end = body.scrollTop + body.clientHeight >= body.scrollHeight - 2; T.count("steps found in the detailed version");
          if ($$(".pane .full__one").length > 1 && !el.matches("[data-lit]")) T.say(`the passage ${to} is not marked`, where);
          if (p.top < b.top - 2 || (p.top > b.top + 40 && !end) || p.top > b.bottom - 20) T.say(`the tab does not open at ${to}`, where);
          // Above the passage stand the words that were pressed, which are marked in the text. A press on them shows them there.
          const same = $$(`a.full[href$="f=${to}"]`, a.closest(".blk")), words = $$(".full__step", el);
          if (words.length !== same.length || words.some((w, k) => T.squash(w.textContent) !== T.squash(same[k].textContent))) T.say(`above ${to} stand ${words.map((w) => T.squash(w.textContent)).join(", ") || "no words"}`, where);
          if (!same.every((x) => x.matches("[data-picked]"))) T.say("the pressed words are not marked in the text", where);
          if (words.length === same.length) {
            await T.press(words[same.indexOf(a)], where); await T.still(); const w = a.getBoundingClientRect(), low = one ? $(".pane").getBoundingClientRect().top : innerHeight;
            if (T.held() !== id || !$(`.pane [data-full="${to}"]`)) T.say("the words above a passage lead away from it", where);
            if (w.bottom < 0 || w.top > low) T.say("the words above a passage do not show their place in the text", where);
          }
        }
      }
      if (one) await T.close(); else await T.key("Escape");
      for (const el of $$(".enlarge").filter((x) => x.offsetWidth)) {
        const where = el.closest(".blk").id; T.put(el, 0.5); const y = scrollY; await T.press(el, where); await T.frame(); T.count("larger drawings");
        const d = $("dialog[open]"); if (!d) { T.say("the larger drawing does not open", where); continue; }
        if ($(".large__body", d).getBoundingClientRect().height < innerHeight * 0.5) T.say("the larger drawing has little room", where);
        await T.press($(".large__top button", d), where); await T.frame(); if ($("dialog[open]")) T.say("the larger drawing does not close", where); if (Math.abs(scrollY - y) > 1) T.say("the larger drawing moves the page", where);
      }
    }, full ? 11 : 60);
  },
  /** Every section, by the left column or by the list in the bar, and back. Every topic steps through its passages in their order. */
  async sections(p, { column, full }) {
    await p.evaluate(async ({ column, sections, every, topics }) => {
      const { T } = window, { $, $$, one } = T, reveal = async () => { if (column) { $(".contents").scrollTop = 0; if (!$(".contents[data-reveal]")) await T.press($(".here"), "the block of the left column"); } else if (!$(".where__list")) await T.press($(".where__now"), "the name of the section in the bar"); await T.tick(); };
      if (column) { const list = $(".contents__list"); if (!list.inert || getComputedStyle(list).visibility !== "hidden" || $(".where")?.checkVisibility()) T.say("the left column is not hidden at rest"); }
      const ways = ["the button", "Escape", "the browser"], rows = column ? ".toc a" : ".where__list > a", goes = (id) => $$(rows).find((a) => a.getAttribute("href").replace(/\?.*/, "") === `#/${id}`);
      for (const [i, s] of sections.filter((s, i) => s.level === 2 || i % every === 0).entries()) {
        const where = `section ${s.id}`; scrollTo(0, i % 2 ? 1500 : 4000); await T.until(() => column || $(".where__now")?.checkVisibility()); await T.frame(); const y = scrollY;
        await reveal();
        if (!column) { const c = $(".where__list [aria-current]").getBoundingClientRect(); if (c.bottom > innerHeight || c.top < T.bar()) T.say("the list opens with the present section out of sight", where); }
        // The left column shows the parts of the section that the reader is in.
        if (!goes(s.id)) { const chapter = goes(s.id.split(".")[0]); if (!chapter) { T.say("the list lacks a section", where); continue; } chapter.scrollIntoView({ block: "nearest" }); await T.frame(); await T.press(chapter, where); await T.frame(); await reveal(); }
        const a = goes(s.id); if (!a) { T.say("the list lacks a section", where); continue; }
        if (i === 1) { T.look(column ? ".contents" : ".topbar", "the list of sections"); const v = (column ? $(".contents") : $(".where__list")).getBoundingClientRect(); if (v.bottom > innerHeight + 1) T.say("the list of sections goes below the window"); }
        const here = scrollY; a.scrollIntoView({ block: "nearest" }); await T.frame(); a.scrollIntoView({ block: "nearest" }); await T.press(a, where); T.count("sections");
        if ($(".where__list")) T.say("the list of sections stays open after a press", where);
        await T.arrived(s.id, where);
        if (!one) T.about(undefined, where);
        await T.back(here, ways[i % 3], where); T.found = T.found.filter(([w, at]) => !(w === "the way back stays after its use" && at === where)); while ($(".topbar__back")) { history.back(); if (!(await T.until(() => !$(".topbar__back")))) break; }
      }
      if (!column || !topics.length) return;
      for (const topic of topics) {
        const its = T.passages.filter((x) => x.topic === topic).map((x) => x.id), row = () => $(`.topics__row[data-topic="${topic}"]`);
        if (T.held()) { await T.key("Escape"); await T.key("Escape"); } scrollTo(0, 60); await T.after(); scrollTo(0, 0); await T.after(); await T.until(() => T.lit()[0] === T.passages.find((p) => p.id !== "abstract-1").id); await reveal();
        if (!row()) { T.say("the list lacks a topic", topic); continue; }
        const start = T.passages.findIndex((p) => p.id !== "abstract-1");
        const order = [...T.passages.slice(start + 1), ...T.passages.slice(0, start + 1)].filter((p) => its.includes(p.id)).map((p) => p.id);
        for (const [k, id] of order.slice(0, 5).entries()) { const where = `topic ${topic}, press ${k + 1}`; row().scrollIntoView({ block: "nearest" }); await T.press(row(), where); await T.frame(); T.count("steps through topics"); T.about(id, where); T.inSight(T.top(id), "the passage is", where); }
        T.look(".contents", "the topics");
      }
    }, { column, sections: SECTIONS.funnel, every: full ? 4 : 13, topics: [...new Set(PASSAGES.map((x) => x.topic).filter(Boolean))] });
  },
  /** Auto select: from the top to the end every passage is lit in its turn, one at a time, in sight, and the pane always has something to say. */
  async follow(p, { one, full, w, h }) {
    if (one) return;
    await p.evaluate(async ({ full, pick }) => {
      const { T } = window, { $ } = T, met = [], end = () => document.documentElement.scrollHeight - innerHeight, far = full ? end() : Math.min(end(), 9000);
      for (let y = 0; ; y = Math.min(end(), y + (end() - y < 1.2 * innerHeight ? 40 : full ? 300 : 340))) {
        scrollTo({ top: y, behavior: "instant" }); await T.after(); T.count("places on the way down");
        const id = T.lit()[0], b = document.getElementById(`p-${id}`)?.getBoundingClientRect();
        if (id && met.at(-1) !== id) { met.push(id); T.about(undefined, `at ${Math.round(y / 500) * 500} px`); }
        if (b && (b.bottom < T.bar() || b.top > innerHeight)) T.say("the lit passage is out of sight", id);
        if ($(".mode-switch__side[aria-pressed='true']")?.textContent !== "Auto select") T.say("the pane does not say Auto select", id);
        if (y >= end() || y > far) break;
      }
      const all = T.passages.filter((x) => x.id !== "abstract-1").map((x) => x.id), missed = all.slice(0, all.indexOf(met.at(-1))).filter((x) => !met.includes(x) && document.getElementById(`p-${x}`).offsetHeight > 420);
      for (const x of missed) T.say("Auto select passes over a passage", x);
      if (met.some((x, i) => i && all.indexOf(x) < all.indexOf(met[i - 1]))) T.say("Auto select goes back while the page scrolls down");
      T.count("passages followed", new Set(met).size);
    }, { full });
    // The wheel does the same, and a held passage stays while the page scrolls under it.
    await p.evaluate(() => scrollTo(0, 0)); await p.mouse.move(w * 0.4, h / 2);
    await p.mouse.wheel(0, 1500); await p.waitForFunction(() => scrollY > 1400); await p.waitForTimeout(60);
    await p.evaluate(async ([a, b]) => { const { T } = window; if (T.lit()[0] === T.passages.find((p) => p.id !== "abstract-1").id) T.say("Auto select does not follow the wheel"); await T.hold(a, 0.4); scrollBy(0, 2500); await T.frame(); T.about(a, "held while the page scrolls"); await T.press(T.$(".mode-switch__side"), "Auto select"); T.about(undefined, "after Auto select is pressed"); if (T.held()) T.say("the button Auto select does not let go"); await T.press(T.$$(".mode-switch__side")[1], "Manual"); if (!T.held()) T.say("the button Manual does not hold");
      // Escape lets go, and the pane stays on that passage until the page scrolls.
      await T.key("Escape"); await T.hold(b, 0.7); await T.frame(); await T.key("Escape"); await T.frame(); if (T.held()) T.say("Escape does not let go"); T.about(b, "after Escape, before the page scrolls"); scrollBy(0, 1500); await T.after(); await T.frame(); if (T.lit()[0] === b) T.say("after Escape the pane does not follow the page again"); }, [ONE, STATED]);
    // The Close button leaves the text alone, where it was, and Notes brings the pane back.
    await p.evaluate(async (a) => {
      const { T } = window, { $, $$ } = T; if (T.held()) await T.key("Escape"); T.put($$(".blk:not(.fig)")[12], 0.3); await T.frame();
      const id = T.lit()[0], at = () => document.getElementById(`p-${id}`).getBoundingClientRect().top, was = at();
      await T.press($(".pane__close"), "Close"); await T.frame(); T.count("pane closed and opened");
      if ($(".pane") || T.lit().length) T.say("Close leaves the pane or the lit passage");
      if (Math.abs(at() - was) > 2) T.say(`Close moves the text by ${Math.round(at() - was)} px`);
      if (!$(".pane-open")) return T.say("Close leaves no button that brings the pane back");
      T.look("body", "without the pane"); await T.press($(".pane-open"), "Notes"); await T.frame(); T.about(undefined, "after Notes");
      if (Math.abs(at() - was) > 2) T.say("Notes moves the text");
      await T.press($(".pane__close"), "Close"); await T.hold(a, 0.4); T.about(a, "a press on a passage without the pane");
    }, ONE);
  },
  /** The keyboard: real keys, as a reader presses them. */
  async keyboard(p, { one, column, full }) {
    const press = async (...keys) => { for (const k of keys) await p.keyboard.press(k); }, say = (what, where) => p.evaluate(([a, b]) => window.T.say(a, b), [what, where]);
    const soon = (f, x) => p.waitForFunction(f, x, { timeout: 1200, polling: 10 }).catch(() => undefined), tabIs = (t) => soon((t) => document.querySelector(".pane")?.dataset.tab === t, t), free = () => soon(() => !window.T.held()), loose = () => p.evaluate(async () => { const { T } = window; document.activeElement?.blur(); if (T.held()) { if (T.one) await T.close(); else await T.key("Escape"); } });
    const now = () => p.evaluate(() => { const { T } = window, a = document.activeElement; return { lit: T.lit()[0], held: T.held(), focus: a?.closest(".pane") ? (a.id || a.className) : a?.className ?? "", tab: document.querySelector(".pane")?.dataset.tab }; });
    // The passages by j, back by k, and by the arrow keys. The beginning of each is in sight.
    await p.evaluate(async (n) => {
      const { T } = window, all = T.passages.filter((x) => x.id !== "abstract-1").map((x) => x.id).slice(0, n);
      for (const [key, list] of [["j", all.slice(1)], ["k", all.slice(0, -1).reverse()], ["ArrowRight", all.slice(1, 6)], ["ArrowLeft", all.slice(0, 5).reverse()]]) for (const id of list) { await T.key(key); await T.still(); T.count("steps by keys"); T.about(id, `${id}, by ${key}`); T.inSight(T.top(id), "a step by keys leaves the passage", `${id}, by ${key}`); }
      if (T.one) await T.close(); else await T.key("Escape");
    }, full ? 45 : 20);
    // The numbers choose the tab.
    const tabs = PASSAGES.find((x) => x.id === STATED).tabs, by = [...tabs.map((t, i) => [`${i + 1}`, t]), ["1", "note"]];
    await p.evaluate((id) => window.T.hold(id, 0.3), STATED);
    for (const [k, t] of by) { await press(k); await tabIs(t); const x = await now(); if (x.tab !== t) await say(`the key ${k} shows ${x.tab} and not ${t}`); }
    // Enter on the number of a passage: the focus goes into the pane, and Escape gives it back.
    if (!one) {
      await loose(); const s = `#p-${STATED.replace(/\./g, "\\.")} .blk__n`;
      await p.evaluate((s) => { const el = document.querySelector(s); window.T.put(el, 0.5); el.focus({ preventScroll: true }); }, s);
      await press("Enter"); await soon(() => document.activeElement?.matches(".pane__body")); await p.evaluate(() => window.T.count("opened by Enter"));
      const x = await now(); if (!(await p.evaluate(() => document.activeElement?.matches(".pane__body")))) await say("after Enter the focus is not in the pane", x.focus || "the page");
      await press("Escape"); await free(); await p.waitForTimeout(60);
      if (!(await p.evaluate((s) => document.activeElement === document.querySelector(s), s))) await say("Escape does not give the focus back");
    }
    // The tabs by the arrow keys, in a circle.
    await loose(); await p.evaluate(async (id) => { const { T } = window; await T.hold(id, 0.3); await T.tab("note"); document.querySelector("#tab-note").focus(); }, STATED);
    for (const [k, t] of [...tabs.slice(1), "note"].map((t) => ["ArrowRight", t]).concat([["ArrowLeft", tabs.at(-1)], ["Home", "note"], ["End", tabs.at(-1)]])) { if (tabs.length < 2) break; await press(k); await tabIs(t); const x = await now(); if (x.tab !== t || x.focus !== `tab-${t}` || x.held !== STATED) await say(`${k} on the tabs leads to ${x.tab}, with the focus on ${x.focus}, at ${x.held}`); await p.evaluate(() => window.T.count("arrow keys on the tabs")); }
    // The switch between the texts, by Tab and Enter.
    await loose(); await p.focus(".versions__one[data-v='original']"); await press("Enter"); await soon(() => document.querySelector(".paper").dataset.v === "original");
    if (await p.evaluate(() => document.querySelector(".paper").dataset.v !== "original" || !document.activeElement?.matches(".versions__one"))) await say("the switch does not work by the keyboard, or loses the focus");
    await p.focus(".versions__one[data-v='funnel']"); await press("Enter"); await soon(() => document.querySelector(".paper").dataset.v === "funnel");
    // Tab through the page: the focus is always on something that is drawn, in sight and named, and never in the list that is hidden.
    await loose(); await p.evaluate(async () => { scrollTo(0, 0); await window.T.frame(); document.body.tabIndex = -1; document.body.focus(); document.body.removeAttribute("tabindex"); });
    for (let i = 0; i < (full ? 90 : 30); i++) {
      await press("Tab");
      const again = await p.evaluate(() => {
        const { T } = window, a = document.activeElement; if (!a || a === document.body) return true;
        const b = a.getClientRects()[0], name = a.getAttribute("aria-label") || T.squash(a.textContent) || a.querySelector("img")?.alt, where = `${(name ?? "").slice(0, 40)} (${a.className?.baseVal ?? (a.className || a.tagName)})`, hidden = a.closest(".contents__list") && !a.closest(".contents[data-reveal]");
        if (!b || !a.checkVisibility({ visibilityProperty: true, opacityProperty: true }) || hidden) T.say("Tab reaches something hidden", where); else if (!a.matches(".topbar *, .skip-link, .contents *, .pane *") && (b.bottom < T.bar() || b.top > T.foot())) T.say("Tab reaches something out of sight", where);
        if (!name) T.say("a control has no name", where);
        T.count("stops of Tab"); const all = (window.__stops ??= new Set()), again = all.has(a); all.add(a); return again;
      });
      if (again) break;
    }
    if (column) await p.evaluate(async () => { const { T } = window, { $ } = T; document.activeElement?.blur(); await T.tick(); document.dispatchEvent(new PointerEvent("pointerdown", { bubbles: true })); await T.tick(); if ($(".contents[data-reveal]")) return T.say("the left column stays open when the focus leaves it"); const a = $("a", $(".contents__list")); a.focus(); if (document.activeElement === a) T.say("the hidden list of the left column takes the focus"); });
    // A control that is only a picture says what it is when it is pointed at.
    await p.evaluate(async ([id, tabs]) => { const { T } = window; await T.hold(id, 0.3); for (const t of tabs) { await T.tab(t); for (const el of T.$$(t === tabs[0] ? "a, button, [role=button][tabindex='0']" : ".pane :is(a, button)")) { if (!el.checkVisibility({ visibilityProperty: true })) continue; T.count("names of controls"); const words = T.squash(el.textContent), name = el.getAttribute("aria-label") || words || el.querySelector("img")?.alt; if (!name) T.say("a control has no name", el.className); else if (!words && !el.title) T.say("a control has neither words nor a tip", name); } } }, [STATED, tabs]);
  },
  /** The sheet is pulled down with a finger, and real taps do what the presses above do. */
  async sheet(p, { one, h }) {
    if (!one) return;
    const cdp = await p.context().newCDPSession(p), say = (what, where) => p.evaluate(([a, b]) => window.T.say(a, b), [what, where]);
    for (const [name, part, far] of [["its upper edge", ".pane__top", 160], ["a tab", "#tab-note", 160], ["its upper edge, a short way", ".pane__top", 30]]) {
      const before = await p.evaluate((id) => { const { T } = window; T.put(T.words(id).el, 0.75); return scrollY; }, ONE), w = await p.evaluate((id) => { const b = window.T.words(id).box; return [b.left + 20, b.top + b.height / 2]; }, ONE);
      await p.touchscreen.tap(...w); await p.waitForSelector(".pane", { timeout: 1500 }).catch(() => say("a tap on a passage opens no sheet")); await p.evaluate(() => window.T.still());
      await p.evaluate((id) => window.T.inSight(window.T.words(id).box, "after a tap the pressed words are", id), ONE);
      const b = await p.locator(part).boundingBox(), x = b.x + (part === ".pane__top" ? b.width * 0.75 : b.width / 2), from = b.y + b.height / 2, touch = (type, y) => cdp.send("Input.dispatchTouchEvent", { type, touchPoints: y ? [{ x, y }] : [] });
      await touch("touchStart", from); for (let k = 1; k < 9; k++) { await touch("touchMove", from + (k * far) / 8); await p.waitForTimeout(far < 50 ? 40 : 12); } await touch("touchEnd"); await p.waitForTimeout(150);
      const open = await p.locator(".pane").count(), y = await p.evaluate(() => { window.T.count("sheets pulled down"); return scrollY; });
      if (far > 50 && open) await say(`pulling the sheet down by ${name} does not close it`); if (far > 50 && !open && Math.abs(y - before) > 1) await say(`after the sheet is pulled down the page is ${Math.round(y - before)} px from where it was`, name);
      if (far < 50 && !open) await say("a slow pull of 30 px closes the sheet"); if (far < 50 && open && await p.evaluate(() => { const b = document.querySelector(".pane").getBoundingClientRect(); return Math.abs(b.bottom - innerHeight) > 1; })) await say("the sheet does not go back after a short pull");
      if (open) await p.evaluate(() => window.T.close());
    }
    // A page that the reader has scrolled with the sheet open stays where it is when the sheet closes.
    await p.evaluate(async ([h, id]) => { const { T } = window; await T.hold(id, 0.8); scrollBy(0, h * 0.6); await T.frame(); const y = scrollY; await T.close(); await T.frame(); if (Math.abs(scrollY - y) > 1) T.say(`closing the sheet moves a page that was scrolled since by ${Math.round(scrollY - y)} px`); }, [h, ONE]);
  },
  /** The marks of the changes with their cards, the terms of the glossary, and what the address and Back do after a turn to the other text. */
  async marks(p, { full, start }) {
    const say = (what, where) => p.evaluate(([a, b]) => window.T.say(a, b), [what, where]);
    await p.evaluate(async ({ list, pairs }) => {
      const { T } = window, { $, $$ } = T, card = () => $(".tip"), key = (k) => dispatchEvent(new KeyboardEvent("keydown", { key: k, bubbles: true }));
      const open = async (el) => { T.put(el); await T.frame(); await new Promise((r) => setTimeout(r, 60)); el.click(); return T.until(card, 800); };
      const on = () => $(".paper").hasAttribute("data-changes"), turn = async () => { key("c"); await T.frame(); };
      const inside = (where) => { const b = card().getBoundingClientRect(); if (b.left < 0 || b.right > innerWidth || b.top < T.bar() - 1 || b.bottom > innerHeight) T.say("a card reaches over the edge of the window", where); if (card().scrollWidth > card().clientWidth + 1) T.say("the words of a card are wider than the card", where); T.look(".tip", where); };
      if (on()) T.say("the changes are marked before anybody asks");
      const plain = $(".paper").textContent.length; await turn(); if (!on()) T.say("the key C does not show the changes");
      for (const id of list) {
        T.put(T.target(id)); if (!await T.until(() => $(".sx", T.target(id)) || !pairs[id].some((x) => x.kind !== "same"), 2000)) { T.say("a passage that was changed has no mark", id); continue; }
        for (const [n, x] of pairs[id].entries()) {
          const where = `${id}/${n}`, el = $$(`.sx[data-sx="${where}"]`).find((y) => !y.closest("a")) ?? $(`.sx[data-sx="${where}"]`); if (x.kind === "same") { if (el) T.say("an unchanged sentence is marked", where); continue; }
          if (!el) { T.say("a changed sentence has no mark", where); continue; }
          if (el.dataset.kind !== x.kind) T.say("a mark has another kind than its sentence", where);
          if (n > 2) continue;
          if (!await open(el)) { T.say("a changed sentence opens no card", where); continue; }
          await T.until(() => !x.from || $(".tip__said"), 6000); await T.frame(); T.count("cards of sentences");
          if ($$(".tip__said").length !== (x.from?.length ?? 0)) T.say("a card does not have the sentences of the other text", where);
          inside(where);
        }
        await T.key("Escape"); await T.frame(); if (card()) T.say("Escape does not close a card", id); if (T.held() && T.one) await T.close();
      }
      await turn(); if (on()) T.say("the key C does not hide the changes"); if ($(".paper").textContent.length !== plain) T.say("the marks leave something behind in the text");
      for (const el of $$(".paper .term").filter((_, i, all) => i % Math.ceil(all.length / (list.length * 2)) === 0)) {
        const where = `${el.dataset.term}, ${el.closest(".blk").id}`; if (!await open(el)) { T.say("a term opens no card", where); continue; }
        T.count("cards of terms"); inside(where); await T.key("Escape"); if (T.held() && T.one) await T.close();
      }
      key("g"); if (!await T.until(() => $("dialog.book[open]"), 1000)) return T.say("the key G does not open the glossary");
      T.look("dialog.book .gloss", "the glossary"); for (const _ of $$(".gloss")) T.count("terms in the glossary");
      const body = $(".book__body"); if (body.scrollWidth > body.clientWidth + 1) T.say("the glossary is wider than its window");
      $("dialog.book .control").click(); await T.frame(); if ($("dialog.book")) T.say("the glossary does not close");
    }, { list: Object.keys(PAIRS).filter((_, i, all) => i % Math.ceil(all.length / (full ? 14 : 4)) === 3), pairs: PAIRS });
    // A turn to the other text: its address opens at the same place, and Back returns to the text that was left.
    // The scroll position itself changes as the passages above are measured, so the place is that of the passage.
    const state = (id) => p.evaluate((id) => ({ hash: location.hash, y: scrollY, top: document.getElementById(`p-${id}`)?.getBoundingClientRect().top, v: document.querySelector(".paper").dataset.v }), id);
    for (const id of ["3.2-5", "8.3-12"]) {
      await start(`#/?s=${id}`); await p.waitForTimeout(700); const was = await state(id);
      if (was.y < 500) await say("an address that names the place of the reader opens somewhere else", id);
      await p.evaluate(() => { const { T } = window; T.$('.versions__one[data-v="original"]').click(); return T.until(() => T.$(".paper")?.dataset.v === "original", 8000); }); await p.waitForTimeout(900);
      const there = await state(); if (!/[?&]s=o/.test(there.hash)) await say("the address does not say where the reader is after the switch", `${id}, ${there.hash}`);
      // A busy computer can take a second to begin. The place counts once the page has come to rest.
      await p.evaluate(() => history.back()); let back; for (let i = 0, last; i < 16; i++) { await p.waitForTimeout(500); back = await state(id); if (back.v === "funnel" && back.y === last) break; last = back.y; }
      if (back.v !== "funnel" || !(Math.abs(back.top - was.top) <= 6)) await say("Back after the switch does not return to the text that was left", `${id}, ${back.v}, ${Math.round(back.top - was.top)} px`);
      await start(there.hash); await p.waitForTimeout(700); const copied = await state(); if (copied.y < 500 || copied.v !== "original") await say("the copied address opens somewhere else", there.hash);
      await p.evaluate(() => window.T.count("turns and back"));
    }
  },
  /** The bar at many widths: its groups of words and buttons keep apart, also in the sections with the longest names and beside the way back. */
  async bar(p, { full, touch, w, h, start }) {
    if (!full) return;
    const longest = ALL.funnel.filter((x) => /^\d+\.\d+\.\d+-/.test(x.id)).at(-1).id;
    for (const at of ["", `#/${longest}`, "#/ref-3", `#/${longest}, then a link`]) {
      await start(at.replace(/,.*/, ""));
      if (at.includes(",")) await p.evaluate(async () => { const { T } = window; if (T.held() && T.one) await T.close(); const a = T.$$(".paper .blk a.ref[href^='#/']").find((x) => x.getBoundingClientRect().top > T.bar() + 60); T.put(a); await T.frame(); await T.press(a, "a link in the text"); if (!(await T.until(() => T.$(".topbar__back")))) T.say("leaves no way back in the bar", "a link in the text"); });
      // The whole text is set again at each width, which takes a second or two.
      for (const width of touch ? (at.includes(",") ? [320, 390, 753] : [320, 344, 360, 390, 407, 640, 753, 896]) : [897, 1100, 1398, 1440]) {
        await p.setViewportSize({ width, height: h }); await p.waitForTimeout(70);
        await p.evaluate(([where, width]) => {
          const { T } = window, { $, $$ } = T; T.count("widths of the bar");
          const ink = (g) => { const b = $$("*", g).filter((e) => e.checkVisibility() && (e.matches("svg, img, button") || [...e.childNodes].some((n) => n.nodeType === 3 && n.data.trim()))).map((e) => e.getBoundingClientRect()).filter((r) => r.width); return { name: g.className, left: Math.min(...b.map((r) => r.left)), right: Math.max(...b.map((r) => r.right)) }; };
          const groups = [".fam-lockup", ".topbar__back", ".versions", ".marks", ".where", ".topbar__views"].map((s) => $(s)).filter((e) => e?.checkVisibility()).map((g) => (g.matches("button") ? { name: g.className, left: g.getBoundingClientRect().left, right: g.getBoundingClientRect().right } : ink(g))).sort((a, b) => a.left - b.left);
          groups.slice(1).forEach((g, i) => { const gap = Math.round(g.left - groups[i].right); if (gap < 3) T.say(`${groups[i].name} and ${g.name} in the bar are ${gap} px apart`, `${width} px wide, ${where || "the top"}`); });
          if (groups.at(-1).right > innerWidth - 4 || groups[0].left < 4) T.say("the bar reaches the edge of the window", `${width} px wide, ${where || "the top"}`);
        }, [at, width]);
      }
      await p.setViewportSize({ width: w, height: h });
    }
  },
  /** The place: an address opens at it, a reload keeps it, and a turned device keeps it. */
  async place(p, { touch, w, h, full, start }) {
    const say = (what, where) => p.evaluate(([a, b]) => window.T.say(a, b), [what, where]), y = () => p.evaluate(() => Math.round(scrollY));
    // The passage at the top of the window and its height there. The scroll position itself changes as the passages above it are measured.
    const line = () => p.evaluate(() => { const low = document.querySelector(".topbar").getBoundingClientRect().height + 12, el = [...document.querySelectorAll(".paper .blk")].find((x) => x.getBoundingClientRect().bottom > low); return { id: el.id, top: Math.round(el.getBoundingClientRect().top) }; });
    const tab = PASSAGES.find((x) => x.id === STATED).tabs.at(-1), figure = PASSAGES.filter((x) => x.kind === "figure").at(-1)?.id, late = SECTIONS.funnel.filter((s) => /\.\d/.test(s.id)).at(-1).id, theirs = ALL.original.filter((x) => x.kind === "statement").at(-1).id;
    for (const at of (full ? [late, figure, "ref-6", theirs, `${STATED}?t=${tab}`, "5.2?v=original"] : [STATED, late]).filter(Boolean)) {
      await start(`#/${at}`); await p.evaluate(async (hash) => {
        const { T } = window, [id, q] = hash.split("?"); T.count("addresses"); await T.until(() => !T.$("[data-waiting]") && document.fonts.status === "loaded", 8000); await T.frame(); await T.arrived(id, `the address #/${hash}`);
        if (/-/.test(id)) { T.about(id, `the address #/${hash}`); if (T.held() !== id) T.say("an address does not hold its passage", hash); }
        if (T.$(".paper").dataset.v !== (/^o|original/.test(hash) ? "original" : "funnel")) T.say("an address opens the other text", hash);
        if (q?.startsWith("t=") && T.$(".pane").dataset.tab !== q.slice(2)) T.say("an address does not open its tab", hash);
      }, at);
    }
    for (const to of [15200]) {
      await start(); await p.evaluate((to) => scrollTo(0, to), to); await p.waitForTimeout(320); const was = await line();
      await start(null); await p.waitForTimeout(150); await p.evaluate(() => window.T.count("reloads"));
      const is = await line();
      if (is.id !== was.id || Math.abs(is.top - was.top) > 2) await say(`a reload at ${to} px moves the text`, `${was.id} at ${was.top} px, then ${is.id} at ${is.top} px`);
    }
    if (touch) for (const id of [STATED]) {
      await start(`#/${id}`); const at = () => p.evaluate((id) => Math.round(document.getElementById(`p-${id}`).getBoundingClientRect().top), id), was = await at();
      await p.setViewportSize({ width: h, height: w }); await p.waitForTimeout(1500); await p.waitForFunction(([id, high]) => { const { top } = document.getElementById(`p-${id}`).getBoundingClientRect(); return top >= 0 && top <= high; }, [id, w / 2], { timeout: 3000 }).catch(() => undefined); await p.evaluate(() => window.T.count("turns"));
      if (await at() < 0 || await at() > w / 2) await say(`turning the device moves the passage from ${was} px to ${await at()} px`, id);
      await p.setViewportSize({ width: w, height: h }); await p.waitForTimeout(600); await p.waitForFunction(([id, was]) => Math.abs(document.getElementById(`p-${id}`).getBoundingClientRect().top - was) <= 40, [id, was], { timeout: 1500 }).catch(() => undefined);
      if (Math.abs(await at() - was) > 40) await say(`turning the device back moves the passage by ${await at() - was} px`, id);
    }
  },
  /** Dark, by the switch: the page, and the tabs of some passages. */
  async dark(p, { full }) {
    await p.locator(".topbar__scheme").click(); await p.waitForFunction(() => document.documentElement.dataset.theme === "dark", undefined, { timeout: 1500 }).catch(() => p.evaluate(() => window.T.say("the switch to dark mode does nothing")));
    await p.waitForTimeout(300);
    await p.evaluate(async (list) => {
      const { T } = window, { $, one } = T; T.look("body", "dark");
      for (const id of list) for (const tab of T.passages.find((x) => x.id === id).tabs) { await T.hold(id, 0.3); if (!$(".pane")) continue; if ($(".pane").dataset.tab !== tab) await T.tab(tab); T.count("tabs read in the dark"); T.look(".pane", `dark, ${id}, ${tab}`); if (one) await T.close(); }
    }, inspect(full ? 24 : 160));
  },
  /** With movement allowed, as most readers have it: the steps still arrive, and the sheet still leaves the words in sight. */
  async motion(p, { full, start }) {
    if (!full) return;
    await p.emulateMedia({ reducedMotion: "no-preference" }); await start();
    await p.evaluate(async (list) => {
      const { T } = window; const rest = async () => { let y; for (let same = 0; same < 4; same = y === scrollY ? same + 1 : 0) { y = scrollY; await new Promise((r) => setTimeout(r, 50)); await T.frame(); } };
      if (T.one) for (const [i, id] of list.entries()) { await T.hold(id, [0.42, 0.52, 0.62, 0.7, 0.8][i]); T.count("steps with movement"); T.inSight(T.words(id).box, "with movement allowed the pressed words are", id); await T.close(); }
      else for (const n of [1, 4, 9]) { for (let i = 0; i < n; i++) { await T.key("j"); await new Promise((r) => setTimeout(r, 25)); } await rest(); T.count("steps with movement"); const id = T.held(); T.about(id); T.inSight(T.top(id), "with movement allowed a step leaves the passage", id); }
    }, TEXTS.filter((_, i) => i % 11 === 3).slice(0, 5).map((x) => x.id));
    await p.emulateMedia({ reducedMotion: "reduce" });
  },
};
/** What each check has to have done, or it found nothing to press. */
const LEAST = { page: { "passages read": PASSAGES.length }, passages: { "passages held": 15, "tabs read": 15 }, switch: { "turns of the text": 2 }, sections: { sections: 7 }, keyboard: { "steps by keys": 40, "stops of Tab": 20, "names of controls": 20 }, marks: { "cards of sentences": 4, "cards of terms": 4, "terms in the glossary": 150, "turns and back": 2 }, links: { links: 3 }, dark: { "tabs read in the dark": 5 }, place: { reloads: 1, addresses: 2 } };

/** The checks of each part of a size. The two full sizes are done in four parts at the same time. The others leave out what depends only on the
    kind of the page, and do not load it again between the checks. */
const PARTS = [["page", "passages", "notes", "guides", "moving"], ["switch", "links", "dark", "motion", "bar"], ["marks"], ["sections", "follow", "keyboard", "sheet", "place"]];
const SHORT = { marks: ["narrow", "monitor"], follow: ["narrow", "monitor"], keyboard: ["narrow", "tablet"], place: ["tablet", "little"], sheet: ["little"], motion: [], bar: [] };

async function size(browser, [name, w, h], part) {
  const found = new Map(), did = {}, one = w <= 896, touch = one, full = FULL.includes(name), column = w >= 1399;
  const add = (what, where) => { if (!found.has(what)) found.set(what, new Set()); if (where) found.get(what).add(where); };
  const page = await browser.newPage({ viewport: { width: w, height: h }, colorScheme: "light", hasTouch: touch, isMobile: touch, reducedMotion: "reduce" });
  page.setDefaultTimeout(15000); page.setDefaultNavigationTimeout(30000);
  await page.addInitScript(`window.__look = ${look}; (${hands})(${JSON.stringify({ all: ALL, sections: SECTIONS, one })}); ${process.env.BREAK ? `addEventListener("DOMContentLoaded", () => { ${process.env.BREAK} });` : ""}`);
  // Vite changes the page when somebody saves a file. A check in which that happened is done again.
  let heard = [], touched = false;
  page.on("pageerror", (e) => heard.push(`error: ${e.message}`));
  page.on("console", (m) => { if (/^\[vite\].*(update|reload|connection lost)/i.test(m.text())) touched = true; else if (m.type() === "error" || m.type() === "warning") heard.push(`console: ${m.text().slice(0, 160)}`); });
  page.on("response", (r) => { if (r.status() >= 400) heard.push(`${r.status()} ${r.url()}`); });
  /** Loads the page at an address, or again where it is, and waits for the text, the typefaces and the figures. */
  const start = async (hash = "", whole = true) => {
    if (hash === null) await page.reload({ waitUntil: "domcontentloaded" }); else { await page.goto("about:blank"); await page.goto(SITE + hash, { waitUntil: "domcontentloaded" }); }
    await page.waitForFunction((whole) => document.querySelector(".blk") && document.fonts.status === "loaded" && !document.querySelector(".paper[data-later]") && (!whole || !document.querySelector("[data-waiting]")), whole, { timeout: 15000 });
    await page.evaluate(() => window.T.frame());
  };
  /** Back to the top of the funnel edition, as after a new visit, without reading the text again. */
  const clear = async () => {
    const fine = !full && !page.url().startsWith("about") && await page.evaluate(async () => { const { T } = window; if (!T || document.querySelector(".read[data-alone], .paper:not([data-v='funnel'])")) return false; document.activeElement?.blur(); history.pushState(null, "", "#/"); dispatchEvent(new PopStateEvent("popstate")); await T.frame(); scrollTo(0, 0); await T.frame(); return !document.querySelector(".where__list, dialog[open]"); }).catch(() => false);
    if (!fine) await start();
  };
  const times = {};
  for (const [check, run] of Object.entries(CHECKS)) {
    if (process.env.ONLY ? !process.env.ONLY.split(",").includes(check) || (part && !part.includes(check)) : part ? !part.includes(check) : SHORT[check] && !SHORT[check].includes(name)) continue;
    const from = Date.now();
    for (let turn = 1; turn < 4; turn++) {
      heard = []; touched = false; let broke, late, got = { found: [], did: {} };
      const keep = (x) => { got.found.push(...x.found); for (const [k, v] of Object.entries(x.did)) got.did[k] = (got.did[k] ?? 0) + v; }, fresh = async (...a) => { keep(await page.evaluate(() => window.T?.take() ?? { found: [], did: {} })); await start(...a); };
      try { await clear(); await Promise.race([run(page, { one, touch, full, column, w, h, start: fresh }), new Promise((_, no) => { late = setTimeout(() => no(new Error(`takes more than ${LONG} s`)), LONG * 1000); })]); } catch (e) { broke = e.message.split("\n").slice(0, 2).join(" "); }
      clearTimeout(late);
      await page.evaluate(() => window.T.take()).then(keep).catch(() => undefined);
      if ((touched || /context was destroyed|navigation/i.test(broke ?? "")) && turn < 3) { console.log(`(${name}: the site changed during “${check}”, which is done again)`); await page.waitForTimeout(800); continue; }
      if (touched) add("the site kept changing, so this check is not to be believed", check);
      if (broke) add(`the check itself stopped: ${broke}`, check);
      // What a stopped check still does would show as faults of the next one.
      if (broke) await page.goto("about:blank").catch(() => undefined);
      for (const x of heard) add(x, check);
      for (const [what, where] of got.found) add(what, where);
      for (const [k, v] of Object.entries(got.did)) did[k] = (did[k] ?? 0) + v;
      const least = { ...LEAST[check], ...(check === "notes" && full && { questions: ASKS }), ...(check === "guides" && { steps: STEPS }), ...(check === "moving" && { "moving points": MOVING, models: MODELS }), ...(check === "follow" && !one && { "passages followed": full ? PASSAGES.length * 0.4 : 6 }) };
      for (const [k, n] of Object.entries(least)) if ((got.did[k] ?? 0) < n) add(`only ${got.did[k] ?? 0} ${k} of at least ${n}`, check);
      break;
    }
    times[check] = Date.now() - from;
  }
  if (process.env.TIMES) console.log(name, JSON.stringify(times));
  await page.close();
  return { name: `${name}, ${w} by ${h}`, found, did, took: Math.round(Object.values(times).reduce((a, b) => a + b, 0) / 1000) };
}

/** The files and addresses that the page and the notes link to. The site's own files are asked for, and the others need a whole address. */
async function links(browser) {
  const found = new Map(), page = await browser.newPage(); await page.goto(SITE); await page.waitForSelector(".blk");
  const all = [...new Set([new URL("licences.txt", SITE).href, ...await page.$$eval(".topbar a, .paper a:not([href^='#'])", (x) => x.map((a) => a.href)), ...Object.values(NOTES).flatMap((x) => [...(x.points ?? []), ...(x.rows ?? [])].flatMap((n) => (n.source?.to ? [new URL(n.source.to, SITE).href] : [])))])];
  await Promise.all(all.map(async (to) => {
    if (!to.startsWith(new URL(SITE).origin)) { if (!/^https?:\/\/[\w.-]+\.\w+(\/|$)/.test(to)) found.set(`not an address: ${to}`, new Set()); return; }
    const r = await page.request.get(to.split("#")[0]); const kind = /\.pdf/.test(to) ? "pdf" : /\.txt/.test(to) ? "text/plain" : ""; if (!r.ok() || !r.headers()["content-type"].includes(kind)) found.set(`${r.status()} ${to}${kind ? ` is not ${kind}` : ""}`, new Set());
  }));
  await page.close(); return { name: "files and addresses", found, did: { "links read": all.length } };
}

// PAGES of them at a time, each in its own browser, the long ones first. A page that is finished gives its place to the next. A size is
// printed as soon as its last part is finished.
const only = process.argv[2], sizes = SIZES.filter(([n]) => !only || n === only);
if (!sizes.length) { console.log(`no size is called ${only}: ${SIZES.map(([n]) => n).join(", ")}`); process.exit(1); }
const jobs = [...sizes.flatMap((s) => (FULL.includes(s[0]) ? PARTS : [undefined]).map((part) => ({ of: s[0], run: (b) => size(b, s, part) }))), { of: "links", run: links }], left = {}, sums = {};
for (const { of } of jobs) left[of] = (left[of] ?? 0) + 1;
let wrong = 0;
function tell(of, { name, found, did }) {
  const sum = (sums[of] ??= { found: new Map(), did: {} });
  if (name) sum.name = name;
  for (const [k, v] of found) sum.found.set(k, new Set([...(sum.found.get(k) ?? []), ...v]));
  for (const [k, v] of Object.entries(did)) sum.did[k] = (sum.did[k] ?? 0) + v;
  if (--left[of]) return;
  wrong += sum.found.size;
  console.log(`${sum.name ?? of}: ${Object.entries(sum.did).filter(([, v]) => v).map(([k, v]) => `${v} ${k}`).join(", ") || "nothing read"}. ${sum.found.size ? `${sum.found.size} wrong:` : "Nothing wrong."}`);
  for (const [what, where] of [...sum.found].slice(0, 60)) { const all = [...where]; console.log(`  ${what}${all.length ? `: ${all.slice(0, process.env.ALL ? 200 : 4).join("; ")}${all.length > 4 && !process.env.ALL ? ` and ${all.length - 4} more` : ""}` : ""}`); }
}
await Promise.all(Array.from({ length: Math.min(PAGES, jobs.length) }, async () => {
  const b = await open();
  for (let job = jobs.shift(); job; job = jobs.shift()) tell(job.of, await job.run(b).catch((e) => ({ found: new Map([[`the check itself stopped: ${e.message.split("\n").slice(0, 3).join(" ")}`, new Set()]]), did: {} })));
  await b.close();
}));
console.log(`${Math.round((Date.now() - began) / 1000)} s`);
process.exitCode = wrong ? 1 : 0;
