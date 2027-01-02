// Where the page scrolls, and when. Holding a passage never moves it. A link inside the page does, and Back returns to the place that
// was left. The page keeps its own scroll positions, because the browser would also restore one when the sheet of a phone closes.
import { useEffect, useLayoutEffect, type RefObject } from "react";
import { keepNear, left, ONE_COLUMN, read, type Left } from "../place";
import { passageAt } from "./useFollow";
import { goToSpot, spotNow, type Spot } from "./spot";

/** "5.1-3" is a passage and "5.1" the heading of a section. */
const target = (root: HTMLElement | null, at: string) => root?.querySelector<HTMLElement>(`#${CSS.escape(`p-${at}`)}, #${CSS.escape(`h-${at}`)}`);
/** The first passage of a section begins at the heading. */
export const beginning = (el: HTMLElement): number => { const h = el.previousElementSibling; return (h?.matches("h2, h3, h4") ? h : el).getBoundingClientRect().top; };
const bar = () => document.querySelector(".topbar")?.getBoundingClientRect().height ?? 0;

/** Scrolls to a passage or a heading. What is whole in the window stays where it is, unless the page has only just opened. */
function arrive(root: HTMLElement | null, at: string, first = false): void {
  const el = target(root, at);
  if (!el) return;
  // On a phone the sheet covers the lower part of the window.
  const one = window.matchMedia(ONE_COLUMN).matches, sheet = one && el.matches(".blk") ? Math.max(document.querySelector<HTMLElement>(".pane")?.offsetHeight ?? 0, window.innerHeight * 0.3) : 0, low = window.innerHeight - sheet;
  // The abstract is under the title, and has the top of the page where some of it shows.
  if (/^o?abstract/.test(at)) { window.scrollTo({ top: 0, behavior: "instant" }); if (el.getBoundingClientRect().top < low - 60) return el.focus({ preventScroll: true }); }
  const box = el.getBoundingClientRect(), whole = box.top >= bar() + 8 && box.bottom <= low - 8;
  if (first || !whole) window.scrollTo({ top: Math.max(0, window.scrollY + beginning(el) - bar() - 24), behavior: "instant" });
  el.focus({ preventScroll: true });
}

/** The place that was left: the same line at the same height, and where none was kept, the same scroll position. */
const back = ({ y, spot }: Left) => (spot && document.getElementById((spot as Spot).id) ? goToSpot(spot as Spot) : window.scrollTo({ top: y, behavior: "instant" }));

/** Does it again while the passages near the new place take their heights, until the reader does something. */
function steady(root: HTMLElement | null, run: () => void): void {
  run();
  const sizes = new ResizeObserver(run), ends = ["wheel", "touchstart", "pointerdown", "keydown", "resize", "place", "popstate"];
  const stop = () => { sizes.disconnect(); clearTimeout(late); for (const e of ends) window.removeEventListener(e, stop, true); }, late = window.setTimeout(() => stop(), 4000);
  for (const e of ends) window.addEventListener(e, stop, { capture: true, passive: true });
  if (root) sizes.observe(root);
}

/** Runs when the text that the address asks for is the one on the page. */
function withText(root: RefObject<HTMLElement | null>, run: () => void): void {
  const { v, at } = read(window.location.hash), from = performance.now(), until = from + 8000;
  // On a phone the sheet comes first, because the text has the room to scroll its last passages above it only then.
  const sheet = () => !at?.includes("-") || !window.matchMedia(ONE_COLUMN).matches || document.querySelector(".pane") || performance.now() - from > 300;
  const look = () => { if (root.current?.dataset.v === v && sheet()) steady(root.current, run); else if (performance.now() < until) requestAnimationFrame(look); };
  look();
}

export function useMoves(root: RefObject<HTMLElement | null>): void {
  // The first place: the passage of the address, or where the reader was before a reload.
  useLayoutEffect(() => {
    window.history.scrollRestoration = "manual";
    const here = read(window.location.hash), was = left(), at = here.at ?? here.near;
    const go = () => { if (was.y !== undefined) back(was); else if (at) arrive(root.current, at, true); };
    go();
    // The typefaces and the figures change the heights as they arrive, so the place is found again each time the page grows or shrinks,
    // until the reader scrolls, presses or types, or the window or the address changes. A page that is shorter for a moment scrolls
    // by itself, so a changed scroll position alone does not end this.
    const settle = new ResizeObserver(go);
    const ends = ["wheel", "touchstart", "pointerdown", "keydown", "resize", "place", "popstate"];
    const stop = () => { settle.disconnect(); clearTimeout(late); for (const e of ends) window.removeEventListener(e, stop, true); }, late = window.setTimeout(() => stop(), 15000);
    for (const e of ends) window.addEventListener(e, stop, { capture: true, passive: true });
    settle.observe(root.current!);
    const leave = () => keepNear(root.current && window.scrollY > 200 ? passageAt(root.current) : undefined, { ...window.history.state, y: window.scrollY, spot: root.current && spotNow(root.current) });
    // A browser can load the page again without keeping what is written as it closes, so the place is kept at each rest, and in a longer
    // movement every 0.7 s. Safari refuses more than 100 such entries in 30 s.
    let rest = 0, moved = 0;
    const scroll = () => {
      const now = performance.now();
      moved ||= now; clearTimeout(rest);
      rest = window.setTimeout(() => { moved = 0; leave(); }, Math.max(0, Math.min(250, moved + 700 - now)));
    };
    window.addEventListener("pagehide", leave); window.addEventListener("scroll", scroll, { passive: true });
    return () => { stop(); clearTimeout(rest); window.removeEventListener("pagehide", leave); window.removeEventListener("scroll", scroll); };
  }, []);
  useEffect(() => {
    // The sheet of a phone closes, and opens again, without a move.
    let sheet = left().sheet;
    const go = () => withText(root, () => { const { at } = read(window.location.hash); if (at) arrive(root.current, at); });
    const place = () => { sheet = left().sheet; };
    const pop = () => {
      const was = sheet, now = left(), { at } = read(window.location.hash);
      sheet = now.sheet;
      // Closing the sheet moves the page back by itself (Read.tsx). An entry that had a sheet and was left by a link has its own place.
      if (was && !now.sheet) return;
      withText(root, () => { if (now.y !== undefined) back(now); else if (at) arrive(root.current, at); else window.scrollTo({ top: 0, behavior: "instant" }); });
    };
    window.addEventListener("go", go); window.addEventListener("place", place); window.addEventListener("popstate", pop);
    return () => { window.removeEventListener("go", go); window.removeEventListener("place", place); window.removeEventListener("popstate", pop); };
  }, []);
}
