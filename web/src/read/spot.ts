// The reader's place: the passage at the top of the window, and the letter in it that begins the first whole line there. It is found
// again when the lines of the text break elsewhere, because the device was turned or the window became narrower.
export interface Spot { /** The id of a passage or a heading. */ id: string; /** The letter, counted in the text of that element. */ letter: number; /** How far down the window that line stood. */ top: number; /** Of a figure that begins above the window, the part of its height that is above the first line. */ part?: number; /** The width of the window. */ width: number }

const bar = () => document.querySelector(".topbar")?.getBoundingClientRect().height ?? 0;

/** The title, the headings and the passages, in their order, from the first section that reaches below `line`. */
function* stops(root: HTMLElement, line: number): Generator<HTMLElement> {
  for (const part of root.children) {
    if (part.getBoundingClientRect().bottom <= line) continue;
    for (const x of part.children) if (x.matches("h1, h2, h3, h4, .blk")) yield x as HTMLElement;
  }
}
/** The text of an element as it is drawn. The copy of a formula for a screen reader has no place of its own, and counts as nothing. */
function drawn(el: Element): Text[] {
  const it = document.createTreeWalker(el, NodeFilter.SHOW_ELEMENT | NodeFilter.SHOW_TEXT, (n) => (n instanceof Element ? (n.classList.contains("katex-mathml") ? NodeFilter.FILTER_REJECT : NodeFilter.FILTER_SKIP) : NodeFilter.FILTER_ACCEPT)), all: Text[] = [];
  for (let t = it.nextNode() as Text | null; t; t = it.nextNode() as Text | null) all.push(t);
  return all;
}
/** The box of one letter. */
function letterAt(el: Element, letter: number, texts = drawn(el)): DOMRect {
  let left = letter;
  for (const t of texts) {
    if (left < t.length) {
      const r = document.createRange();
      r.setStart(t, left); r.setEnd(t, left + 1);
      return r.getBoundingClientRect();
    }
    left -= t.length;
  }
  return el.getBoundingClientRect();
}

export function spotNow(root: HTMLElement): Spot | undefined {
  const line = bar() + 4;
  if (window.scrollY < 8) return;
  let el: HTMLElement | undefined;
  for (const x of stops(root, line + 8)) if (x.getBoundingClientRect().bottom > line + 8) { el = x; break; }
  if (!el) return;
  const box = el.getBoundingClientRect();
  if (box.top >= line || el.matches(".fig")) return { id: el.id, letter: 0, top: box.top, width: window.innerWidth, ...(box.top < line && { part: (line - box.top) / box.height }) };
  const texts = drawn(el);
  let low = 0, high = texts.reduce((n, t) => n + t.length, 0) - 1;
  while (low < high) { const mid = (low + high) >> 1; if (letterAt(el, mid, texts).top >= line) high = mid; else low = mid + 1; }
  // Of a passage that is there from its first letter, the place is that of its edge, as `goToSpot` looks for it.
  return { id: el.id, letter: low, top: low ? letterAt(el, low, texts).top : box.top, width: window.innerWidth };
}

export function goToSpot(spot: Spot | undefined): void {
  const el = spot && document.getElementById(spot.id);
  if (el && spot.part !== undefined) { const b = el.getBoundingClientRect(); return window.scrollBy({ top: b.top + b.height * spot.part - bar() - 4, behavior: "instant" }); }
  if (el) window.scrollBy({ top: (spot.letter ? letterAt(el, spot.letter) : el.getBoundingClientRect()).top - (spot.width === window.innerWidth ? spot.top : Math.max(spot.top, bar() + 4)), behavior: "instant" });
}

/** Keeps the place while `root` is on the page. */
export function keepSpot(root: HTMLElement): { stop(): void } {
  let spot = spotNow(root), width = window.innerWidth, until = 0, asked = 0, timers: number[] = [];
  const save = () => { asked = 0; if (window.innerWidth === width && performance.now() > until) spot = spotNow(root); };
  const scroll = () => { if (window.innerWidth === width) asked ||= window.setTimeout(save, 60); };
  const back = () => { if (spot) goToSpot(spot); else window.scrollTo({ top: 0, behavior: "instant" }); };
  // The columns change, then the figures take their new sizes, so the place is looked for again a few times.
  const resize = () => {
    if (window.innerWidth === width) return;
    width = window.innerWidth; until = performance.now() + 500;
    timers.forEach(clearTimeout); clearTimeout(asked); asked = 0;
    timers = [0, 40, 140, 350].map((ms) => window.setTimeout(back, ms));
    requestAnimationFrame(back);
  };
  window.addEventListener("scroll", scroll, { passive: true }); window.addEventListener("resize", resize);
  return { stop: () => { window.removeEventListener("scroll", scroll); window.removeEventListener("resize", resize); timers.forEach(clearTimeout); clearTimeout(asked); } };
}
