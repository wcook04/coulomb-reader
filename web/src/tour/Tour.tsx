// The guided tour, after the one of the Constitution Reader. Each step is a small card beside the
// thing it describes, with that thing ringed in amber and the rest of the page dimmed. Between steps
// the card fades out where it is, the page is opened and scrolled so the next thing is in view, then
// the ring glides and resizes from the last thing to the next and the card comes back beside it. A step
// whose thing is not on this screen is passed over.
//
// It plays by itself and a click anywhere goes on. It is modal: focus stays in the card, the arrow
// keys and Enter move through it, Escape closes it. It has an entry of its own in the browser's history,
// so Back closes it too, and the page returns to the line it was left at (read/move.ts). With reduced
// motion everything cuts.
//
// A step can light more than its own thing (`also`), join two lit things with a line (`link`), and
// show what its thing does (`demo`): a drawn pointer goes to a control and presses it, or carries a
// strand of the moving picture, on the real page, so the reader sees the result. Where a step is far
// from the last one or in the other text, the dimming closes over the page while it changes.

import { useEffect, useLayoutEffect, useRef, useState } from "react";
import { TOUR } from "../copy";
import { current, keepTab, ONE_COLUMN, read } from "../place";
import { spotNow } from "../read/spot";
import { barFoot } from "../read/useFollow";
import type { Place } from "../types";
import { tour } from "../tourState";
import { DRAG_REST, dragLegs, firstStep, keyAction, lineCrosses, linkPath, pickTarget, placeCard, stepFrom, type Box } from "./logic";
import { warmTour } from "./preload";
import { NARROW_STEPS, STEPS, TOUCH_STEPS, type Drag } from "./steps";
import "./tour.css";

/** The button the tour was started from, where the first glide begins and focus returns. */
const helpOpener = () => document.querySelector<HTMLElement>(".topbar__tour");

const NARROW = "(max-width: 37.5em)";
const still = () => window.matchMedia("(prefers-reduced-motion: reduce)").matches;
const narrow = () => window.matchMedia(NARROW).matches;
const oneColumn = () => window.matchMedia(ONE_COLUMN).matches;
const touch = () => window.matchMedia("(pointer: coarse)").matches;

/** Change the address without adding to the history: the whole tour is one entry. */
function go(hash: string) {
  if (hash === window.location.hash) return;
  window.history.replaceState({ tour: true }, "", hash);
  window.dispatchEvent(new Event("place"));
}
/** Whether a place is in the other text, or so far down or up this one that nobody would follow a scroll there. */
function distant({ v, at }: Place): boolean {
  const el = document.getElementById(`p-${at}`);
  if (v !== current().v || !el) return true;
  const { top, bottom } = el.getBoundingClientRect(), high = window.innerHeight;
  return top > high * 1.5 || bottom < high * -0.5;
}

const topEdge = barFoot;
const drawn = (el: HTMLElement) => {
  const rect = el.getBoundingClientRect();
  return rect.width > 0 && rect.height > 0;
};
/** What a thing scrolls with: the body of the pane, or the page (null). The bar and the pane itself stay where they are (undefined). */
function scroller(el: Element): HTMLElement | null | undefined {
  const body = el.closest<HTMLElement>(".pane__body");
  if (body && body !== el) return body;
  return el.closest(".pane, .topbar") ? undefined : null;
}
/** The top of the pane where it is a sheet over the lower part of the text. */
const sheetTop = (): number => (oneColumn() ? document.querySelector(".pane")?.getBoundingClientRect().top : undefined) ?? window.innerHeight;
/** The space a step's thing should sit in: inside the pane, or under the bar and above the sheets on a narrow window. */
function room(el: Element, sheet: number) {
  const body = scroller(el)?.getBoundingClientRect();
  if (body) return { top: body.top, bottom: body.bottom };
  // Above the sheet of the pane the card stands over or under its thing, wherever that is.
  const pane = sheetTop();
  return { top: topEdge() + 8, bottom: (pane < window.innerHeight ? pane : window.innerHeight - sheet) - 8 };
}
const inRoom = (el: HTMLElement, sheet = 0) => {
  if (scroller(el) === undefined) return true;
  const rect = el.getBoundingClientRect();
  const { top, bottom } = room(el, sheet);
  // A thing taller than the room is in view when its top is. In the pane, which is small, it begins at the very top.
  return rect.top >= top && (rect.bottom <= bottom || (rect.height > bottom - top && rect.top < top + (scroller(el) ? 10 : 80)));
};
/** The part of a thing that can be seen: a sheet over the text covers what is under it, the pane cuts off what it has scrolled away, and
    a card at the foot of the window covers what is below `foot`. */
function seen(el: Element, foot = Infinity): Box {
  const rect = el.getBoundingClientRect();
  const from = scroller(el);
  const body = from?.getBoundingClientRect();
  const top = body ? Math.max(rect.top, body.top + 6) : rect.top;
  const bottom = body ? Math.min(rect.bottom, body.bottom - 6) : from === null ? Math.min(rect.bottom, sheetTop() - 16) : rect.bottom;
  return { left: rect.left, top, width: rect.width, height: Math.max(0, Math.min(bottom, foot) - top) };
}
/** In the window, and not under something else of the page. */
const onScreen = (el: HTMLElement) => {
  const box = seen(el);
  if (!(box.height > 0 && box.top + box.height > topEdge() && box.top < window.innerHeight) && !el.closest(".topbar")) return false;
  const x = Math.max(0, Math.min(window.innerWidth - 1, box.left + box.width / 2));
  const y = Math.max(0, Math.min(window.innerHeight - 1, (Math.max(box.top, el.closest(".topbar") ? 0 : topEdge()) + Math.min(box.top + box.height, window.innerHeight)) / 2));
  const top = document.elementsFromPoint(x, y).find((each) => !each.closest(".tour, .tour-dim, .tour-ring, .tour-cursor, .tour-edge-label"));
  return !top || el.contains(top) || top.contains(el);
};
const find = (selectors: readonly string[]) =>
  pickTarget(selectors, (selector) => [...document.querySelectorAll<HTMLElement>(selector)], drawn, onScreen);
/** The one a demo presses: the first that is wholly in sight, where there is one. */
const findWhole = (selectors: readonly string[]) =>
  pickTarget(selectors, (selector) => [...document.querySelectorAll<HTMLElement>(selector)].filter((el) => onScreen(el) && inRoom(el)), drawn, () => true) ?? find(selectors);
/** Where a ring may start: under the bar, except round a thing in the bar. */
const roof = (el: Element | null) => (el?.closest(".topbar") ? 2 : topEdge() + 2);
const same = (a: Box | null, b: Box | null) => !!a && !!b && a.left === b.left && a.top === b.top && a.width === b.width && a.height === b.height;

/** Bring a thing into the room, smoothly unless the reader asked for less motion: to its middle beside the pane, and to its top above a sheet. */
function bringIntoView(el: HTMLElement, sheet: number, instant = false) {
  const from = scroller(el);
  if (from === undefined) return;
  const rect = el.getBoundingClientRect();
  const { top, bottom } = room(el, sheet);
  const spare = bottom - top - rect.height;
  const above = from ? 6 : spare < 0 || oneColumn() ? 8 : spare / 2;
  (from ?? window).scrollBy({ top: rect.top - top - above, behavior: still() || instant ? "instant" : "smooth" });
}

/** What the tour found, to be put back at its end. */
interface Began {
  /** The reader had closed the pane. */
  closed: boolean;
  /** Gives the pane back the tab that the reader chose last. */
  tab(): void;
}

/** The page is back at the reader's own entry, and returns to the line they left (read/move.ts). The rest is put back here. */
function settleBack(began: Began) {
  began.tab();
  requestAnimationFrame(() => {
    if (began.closed) document.querySelector<HTMLElement>(".pane__close")?.click();
    helpOpener()?.focus({ preventScroll: true });
  });
}

/** The ring's box: six pixels round its thing, kept two pixels inside the window so all of it shows. */
function ring(box: Box, floor = 2) {
  const left = Math.max(2, box.left - 6);
  const top = Math.max(floor, box.top - 6);
  const right = Math.min(window.innerWidth - 2, box.left + box.width + 6);
  const bottom = Math.min(window.innerHeight - 2, box.top + box.height + 6);
  return { left, top, width: Math.max(0, right - left), height: Math.max(0, bottom - top) };
}

/** What the stage is lighting now: read every frame by the loop that draws the dimming, the rings and the line. */
interface Lit {
  el: HTMLElement | null;
  /** No thing for this step: only the dimming. */
  none: boolean;
  also: readonly (readonly string[])[];
  link: boolean;
  words: string;
  /** Between two pages: no holes, so the page is not seen changing under the dimming. */
  shut: boolean;
  /** The tour is closing: the hole opens out to the whole window, and the page is back. */
  wide: boolean;
  /** Nothing below this is lit: the card stands there. */
  foot: number;
  /** The card, where the window had no place for it that covers nothing lit. What it covers is lit down to its upper edge. */
  under: Box | null;
  /** The rings glide to their things until this time, then keep to them exactly. */
  glideUntil: number;
}

const hole = (box: Box) => {
  const r = Math.min(10, box.width / 2, box.height / 2);
  const { left: x, top: y, width: w, height: h } = box;
  return `M${x + r} ${y}H${x + w - r}A${r} ${r} 0 0 1 ${x + w} ${y + r}V${y + h - r}A${r} ${r} 0 0 1 ${x + w - r} ${y + h}H${x + r}A${r} ${r} 0 0 1 ${x} ${y + h - r}V${y + r}A${r} ${r} 0 0 1 ${x + r} ${y}Z`;
};
const round = (box: Box): Box => ({ left: Math.round(box.left), top: Math.round(box.top), width: Math.round(box.width), height: Math.round(box.height) });

/** Where the reader clicked to go on: a ring opens there at once, so the click is seen to have landed. */
function ripple(x: number, y: number) {
  if (still() || (!x && !y)) return;
  const mark = document.createElement("div");
  mark.className = "tour-click";
  mark.style.left = `${Math.round(x)}px`;
  mark.style.top = `${Math.round(y)}px`;
  document.body.append(mark);
  window.setTimeout(() => mark.remove(), 520);
}

export function Tour() {
  const [steps] = useState(() => (oneColumn() ? NARROW_STEPS : touch() ? TOUCH_STEPS : STEPS));
  const began = useRef<Began | null>(null);
  // The tour's own entry in the history. The one it leaves keeps the reader's place.
  useLayoutEffect(() => {
    if (began.current) return;
    began.current = { closed: !oneColumn() && !document.querySelector(".pane"), tab: keepTab() };
    window.getSelection()?.removeAllRanges();
    const paper = document.querySelector<HTMLElement>(".paper");
    window.history.replaceState({ ...window.history.state, y: window.scrollY, spot: paper && spotNow(paper) }, "");
    window.history.pushState({ tour: true }, "");
  }, []);
  // A step whose thing is not on this screen is passed over, never shown ringing nothing.
  const [skip] = useState(() => new Set<string>());
  const way = useRef<1 | -1>(1);
  const [n, setN] = useState(() => firstStep(steps, (step) => skip.has(step.id)) ?? 0);
  // The ring starts on the Help button, so the first glide comes from where the reader clicked.
  const [box, setBox] = useState<Box | null>(() => {
    const opener = helpOpener();
    return opener && drawn(opener) ? seen(opener) : null;
  });
  // The step whose thing has been found (or given up on); until then the card is out of sight.
  const [found, setFound] = useState(-1);
  const [missing, setMissing] = useState(false);
  const [travel, setTravel] = useState(false);
  const [ready, setReady] = useState(false);
  const [tick, setTick] = useState(0);
  // Down while the tour goes to the other text or far down this one: the dimming closes over the page,
  // the page changes and settles unseen, and the dimming opens again on the next thing.
  const [curtain, setCurtain] = useState(false);
  useEffect(warmTour, []);
  const [sheet, setSheet] = useState(narrow);
  const card = useRef<HTMLDivElement>(null);
  const placedFor = useRef(-1);
  const step = steps[n];
  const ended = useRef(false);
  const lit = useRef<Lit>({ el: helpOpener(), none: false, also: [], link: false, words: "", shut: false, wide: false, foot: Infinity, under: null, glideUntil: 0 });
  const edgeLabel = useRef<HTMLDivElement>(null);
  const dim = useRef<SVGPathElement>(null);
  const veil = useRef<SVGPathElement>(null);
  const light = useRef<SVGRadialGradientElement>(null);
  const edge = useRef<SVGGElement>(null);
  const mainRing = useRef<HTMLDivElement>(null);
  const alsoRings = useRef<(HTMLDivElement | null)[]>([]);
  const cursor = useRef<HTMLDivElement>(null);
  /** On the way out: first the dimming closes over the tour's page, then it opens on the reader's own. */
  const [leaving, setLeaving] = useState<"closing" | "opening" | null>(null);
  // The tour plays by itself: each step stays for its demo and a moment more, then the next comes.
  // Going on or back by hand, or asking for less motion, hands the pace to the reader.
  const [auto, setAuto] = useState(() => !still());
  const end = () => {
    if (ended.current) return;
    ended.current = true;
    const back = (then: () => void) => {
      const home = () => {
        if (began.current) settleBack(began.current);
        then();
      };
      window.addEventListener("popstate", home, { once: true });
      window.history.back();
    };
    if (still()) return back(tour.end);
    // The dimming closes, the page goes back under it to where the reader began, and a hole opens out to the whole window as it lifts.
    lit.current = { ...lit.current, shut: true };
    setCurtain(true);
    setLeaving("closing");
    const open = () => {
      lit.current = { ...lit.current, wide: true, shut: false };
      setLeaving("opening");
      window.setTimeout(tour.end, 300);
    };
    window.setTimeout(() => back(() => requestAnimationFrame(() => requestAnimationFrame(open))), 150);
  };
  // Back in the browser closes the tour: the page is at the reader's own entry again.
  useEffect(() => {
    const away = () => {
      if (ended.current) return;
      ended.current = true;
      tour.end();
      if (began.current) settleBack(began.current);
    };
    window.addEventListener("popstate", away);
    return () => window.removeEventListener("popstate", away);
  }, []);
  /** When the tour last went on by itself. */
  const wentOn = useRef(-Infinity);
  /** A press of the reader's. One made as the tour goes on by itself asks for that same step, so it moves nothing more. */
  const press = (by: 1 | -1) => {
    setAuto(false);
    if (by === 1 && performance.now() - wentOn.current < 900) return;
    move(by);
  };
  const move = (by: 1 | -1) => {
    way.current = by;
    const next = stepFrom(steps, n, by, (each) => skip.has(each.id));
    if (next === null) {
      if (by === 1) end();
      return;
    }
    setN(next);
  };

  useEffect(() => {
    const media = window.matchMedia(NARROW);
    const change = () => setSheet(media.matches);
    media.addEventListener("change", change);
    return () => media.removeEventListener("change", change);
  }, []);

  // Open the step's page, find its thing, bring it into view, wait for the page to stop moving, then
  // move the ring there and show the card. After that the ring keeps to its thing as the page scrolls.
  useEffect(() => {
    setReady(false);
    lit.current = { ...lit.current, also: [], link: false, words: "" };
    // Already at that passage: the address keeps the tab that a demo opened there, and so does the pane.
    const wanted = read(step.at);
    const here = current();
    const next = here.at === wanted.at && here.v === wanted.v ? window.location.hash : step.at;
    // Far away or in the other text: close the dimming first, change the page under it, and scroll there at once.
    const paging = next !== window.location.hash && distant(wanted) && !still();
    // After a change of place, give the pane a moment to take what the step describes.
    let wait = next === window.location.hash ? 0 : 3;
    let pageTimer = 0;
    if (paging) {
      lit.current = { ...lit.current, shut: true };
      setCurtain(true);
      wait = 4;
      pageTimer = window.setTimeout(() => go(next), 150);
    } else go(next);
    const t0 = performance.now();
    const sheetHeight = () => (narrow() ? (card.current?.offsetHeight ?? 0) : 0);
    const foot = step.edge === "foot" && card.current ? window.innerHeight - card.current.offsetHeight - (narrow() ? 14 : 26) : Infinity;
    let el: HTMLElement | null = null;
    let phase: "seek" | "settle" | "landed" = "seek";
    let covered = paging;
    /** The other lit things that were off the screen when the step's own thing was found. */
    let sought: HTMLElement[] = [];
    let again = 0;
    let last: Box | null = null;
    let steady = 0;
    let frame = 0;
    let gone = false;
    const timers: number[] = [];
    const later = (fn: () => void, ms: number) => timers.push(window.setTimeout(fn, ms));
    const land = (to: Box | null) => {
      phase = "landed";
      gone = !to;
      setMissing(!to);
      // With nothing to ring, the ring shrinks to a point in the middle of the window and only the dimming stays.
      setBox(to ?? { left: window.innerWidth / 2, top: window.innerHeight / 2, width: 0, height: 0 });
      setCurtain(false);
      lit.current = { shut: false, wide: false, foot, el: to ? el : null, none: !to, also: step.also ?? [], under: null, link: !!step.link, words: step.linkWords ?? "", glideUntil: still() ? 0 : performance.now() + 760 };
      setFound(n);
      setTravel(true);
      // The other things the step lights are brought on screen too (a chart for the charts switch),
      // and the card waits for that scroll so it is placed clear of them.
      const others: HTMLElement[] = [];
      for (const selectors of to ? (step.also ?? []) : []) {
        const other = find(selectors);
        if (!other) continue;
        others.push(other);
      }
      const began = performance.now();
      let before = "";
      const show = () => {
        const now = others.map((other) => Math.round(other.getBoundingClientRect().top)).join();
        if ((now === before && others.every(onScreen)) || performance.now() - began > 1500 || still()) {
          setReady(true);
          // Placed once more a moment later, in case one of them was still on its way.
          later(() => setTick((was) => was + 1), 450);
        }
        else {
          before = now;
          later(show, 90);
        }
      };
      if (others.length) later(show, 60);
      else later(() => setReady(true), 50);
      later(() => setTravel(false), 780);
      // The page may still move a moment later (the sheet of a phone takes another height with another
      // tab). If that has carried the thing out of view, bring it back once.
      if (to) later(() => !ended.current && el && el.isConnected && !inRoom(el, sheetHeight()) && bringIntoView(el, sheetHeight()), 900);
    };
    // Each frame while settling: the thing's box, until it has held still for four frames (or a second).
    const settle = (startedAt: number) => {
      if (ended.current) return;
      if (!el || !el.isConnected) {
        phase = "seek";
        return;
      }
      const now = seen(el);
      steady = same(now, last) ? steady + 1 : 0;
      last = now;
      if (steady >= 3 || performance.now() - startedAt > 1100) {
        // The sections above may have taken their heights meanwhile and moved the page: put the far
        // thing on screen again, a few times at most, then land.
        const lost = sought.filter((other) => other.isConnected && !onScreen(other));
        if (lost.length && again < 4) {
          again += 1;
          for (const other of lost) bringIntoView(other, sheetHeight(), true);
          steady = 0;
          frame = requestAnimationFrame(() => settle(performance.now()));
          return;
        }
        land(now);
      }
      else frame = requestAnimationFrame(() => settle(startedAt));
    };
    const seek = () => {
      if (ended.current) return;
      if (phase === "landed") {
        // Keep to the thing as the page scrolls or redraws; find it again if the page replaced it.
        if (gone) return;
        if (!el?.isConnected || !drawn(el)) el = find(step.target) ?? el;
        // A new thing in its place: the ring glides to it.
        if (el && lit.current.el !== el) lit.current = { ...lit.current, el, glideUntil: still() ? 0 : performance.now() + 620 };
        if (el) {
          const now = seen(el);
          setBox((was) => (same(was, now) ? was : now));
        }
        return;
      }
      if (phase === "settle") return;
      if (wait > 0) {
        wait -= 1;
        return;
      }
      el = find(step.target);
      if (el) {
        phase = "settle";
        const found = el;
        const begin = () => {
          // Under cover the page jumps to its place; in the open it scrolls there. The passage that the
          // step is at comes first, then what else is lit, then the step's own thing.
          // The abstract is under the title, and has the top of the page.
          const passage = document.getElementById(`p-${wanted.at}`);
          if (passage && !inRoom(passage, sheetHeight())) {
            if (wanted.at?.includes("abstract")) window.scrollTo({ top: 0, behavior: covered || still() ? "instant" : "smooth" });
            else bringIntoView(passage, sheetHeight(), covered);
          }
          for (const other of far) if (!inRoom(other, sheetHeight())) bringIntoView(other, sheetHeight(), true);
          if (!inRoom(found, sheetHeight())) bringIntoView(found, sheetHeight(), covered);
          steady = 0;
          last = null;
          const startedAt = performance.now();
          frame = requestAnimationFrame(() => settle(startedAt));
        };
        // Another lit thing is off the screen: close the dimming, jump there, and open on it, so no
        // long scroll is watched.
        const far = (step.also ?? []).flatMap((selectors) => {
          const other = find(selectors);
          return other && !onScreen(other) ? [other] : [];
        });
        sought = far;
        if (far.length && !covered && !still()) {
          covered = true;
          lit.current = { ...lit.current, shut: true };
          setCurtain(true);
          later(begin, 140);
        } else begin();
        return;
      }
      // A second and a half without it: it is not on this screen. Pass over it in the direction of travel.
      if (performance.now() - t0 > 1600) {
        window.clearInterval(timer);
        skip.add(step.id);
        const next = stepFrom(steps, n, way.current, (each) => skip.has(each.id)) ?? stepFrom(steps, n, 1, (each) => skip.has(each.id));
        if (next === null) end();
        else setN(next);
      }
    };
    seek();
    const timer = window.setInterval(seek, 60);
    const onMove = () => phase === "landed" && seek();
    window.addEventListener("resize", onMove);
    window.addEventListener("scroll", onMove, true);
    return () => {
      window.clearInterval(timer);
      window.clearTimeout(pageTimer);
      cancelAnimationFrame(frame);
      timers.forEach((each) => window.clearTimeout(each));
      window.removeEventListener("resize", onMove);
      window.removeEventListener("scroll", onMove, true);
    };
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [n]);

  // The card goes beside the ring, on the first of the step's sides with room. On a narrow window it
  // is a sheet at the foot and the stylesheet places it.
  useLayoutEffect(() => {
    const node = card.current;
    // Until the step's own thing is found the box in hand is the last step's: the card fades out where it is.
    if (!node || !ready || found !== n) return;
    if (sheet) {
      delete node.dataset.flat;
      // A sheet at the foot of what the reader can see: the visual viewport, which a page wider than a
      // phone's window would otherwise push part of the card out of.
      const port = window.visualViewport;
      node.style.width = port ? `${Math.round(port.width)}px` : "";
      node.style.left = port ? `${Math.round(port.offsetLeft)}px` : "";
      node.style.bottom = port ? "auto" : "";
      // The card never covers what it names. Where a lit thing sits at the foot (the pane), it stands
      // just above that, or under another lit thing, or failing that at the top of the window. The lit
      // things can still be moving into place, so this is looked at again until the step changes.
      const place = () => {
        const lights = [...(missing || !box ? [] : [ring(box)]), ...(step.also ?? []).flatMap((selectors) => {
          const other = find(selectors);
          return other ? [ring(seen(other))] : [];
        })].filter((each) => each.height > 0);
        const top0 = port ? port.offsetTop : 0;
        const foot = top0 + (port ? port.height : window.innerHeight);
        const height = node.offsetHeight;
        const clear = (y: number) => y >= top0 && y + height <= foot + 1 && lights.every((each) => y >= each.top + each.height + 8 || y + height <= each.top - 8);
        const highest = Math.min(...lights.map((each) => each.top), foot);
        const under = Math.max(...lights.map((each) => each.top + each.height), 0) + 12;
        const beside = lights.flatMap((each) => [each.top - height - 12, each.top + each.height + 12]).filter((y) => y >= topEdge() + 4);
        const edge = { top: topEdge() + 8, foot: foot - height };
        const free = [foot - height, highest - height - 12, under, ...beside, topEdge() + 4, top0].find(clear);
        const y = step.edge ? edge[step.edge] : (free ?? foot - height);
        if (!step.edge) lit.current.under = free === undefined ? { left: 0, top: y, width: window.innerWidth, height } : null;
        if (Math.abs(parseFloat(node.style.top) - y) < 2 && node.dataset.side?.startsWith("sheet")) return;
        node.style.top = `${Math.round(y)}px`;
        node.dataset.side = y === foot - height ? "sheet" : "sheet-up";
      };
      place();
      const again = window.setInterval(place, 250);
      return () => window.clearInterval(again);
    }
    const view = { width: window.innerWidth, height: window.innerHeight, top: topEdge() };
    // Clear of the other lit things as they will be: found now, since the loop draws them a frame later.
    const others = (step.also ?? []).flatMap((selectors) => {
      const other = find(selectors);
      return other ? [ring(seen(other), view.top)] : [];
    });
    const subject = missing || !box ? null : ring(box);
    node.style.bottom = "";
    if (step.edge) {
      node.style.width = "";
      delete node.dataset.flat;
      node.style.left = `${Math.round((view.width - node.offsetWidth) / 2)}px`;
      node.style.top = `${Math.round(step.edge === "top" ? view.top + 12 : view.height - node.offsetHeight - 12)}px`;
      node.dataset.side = "over";
      return;
    }
    // Beside its thing if it can be: as it is, or narrower, or wide and flat, its words and its buttons
    // in one row. With no room beside it, the first of these that covers nothing lit, or else least.
    const as = ([width, flat]: readonly [string, boolean]) => {
      node.style.width = width;
      node.toggleAttribute("data-flat", flat);
      return placeCard(subject, { width: node.offsetWidth, height: node.offsetHeight }, view, step.sides, others);
    };
    const forms = [["", false], ["19rem", false], ["", true]] as const;
    let placed = as(forms[0]);
    if (placed.side === "over") {
      const tried = [placed, as(forms[1]), as(forms[2])];
      const beside = tried.findIndex((each) => each.side !== "over");
      const least = Math.min(...tried.map((each) => each.covers));
      placed = as(forms[beside >= 0 ? beside : tried.findIndex((each) => each.covers === least)]);
    }
    lit.current.under = placed.covers ? { left: placed.left, top: placed.top, width: node.offsetWidth, height: node.offsetHeight } : null;
    // A new step's card opens in its place; only within a step does it glide to a better one.
    const fresh = placedFor.current !== n;
    placedFor.current = n;
    if (fresh) node.dataset.jump = "";
    node.style.left = `${placed.left}px`;
    node.style.top = `${placed.top}px`;
    if (fresh) {
      void node.offsetWidth;
      delete node.dataset.jump;
    }
    node.style.setProperty("--caret", `${placed.caret}px`);
    node.dataset.side = placed.side;
  }, [box, n, ready, found, sheet, missing, step.sides, step.also, step.edge, tick]);

  const shown = found === n && ready;
  useEffect(() => {
    if (shown) card.current?.querySelector<HTMLElement>(".tour__next")?.focus({ preventScroll: true });
  }, [n, shown]);

  // The stage: every frame, the dimming with a hole for each lit thing, a ring round each, and the
  // line between two of them. The boxes glide to their things for a moment after a step lands and
  // keep to them exactly after that, through scrolling and the page's own changes.
  useEffect(() => {
    let frame = 0;
    let then = performance.now();
    const drawn0 = lit.current.el;
    let main: Box | null = drawn0 && drawn(drawn0) ? ring(seen(drawn0)) : null;
    const also: (Box | null)[] = [];
    let sought: Lit["also"] | null = null;
    let soughtAt = 0;
    let others: (HTMLElement | null)[] = [];
    let wrote = "";
    let wasShut = false;
    const centre = (box: Box): Box => ({ left: box.left + box.width / 2, top: box.top + box.height / 2, width: 0, height: 0 });
    // Closing over a page change is quick and has no bounce: the hole must be shut before the page changes.
    const close = (box: Box | null, dt: number): Box | null => {
      if (!box) return null;
      const f = dt > 0 ? 1 - Math.exp(-dt * 30) : 1;
      const to = centre(box);
      return { left: box.left + (to.left - box.left) * f, top: box.top + (to.top - box.top) * f, width: box.width * (1 - f), height: box.height * (1 - f) };
    };
    // Each box is carried to its thing on a spring (a little past, then back), one speed per edge.
    const speeds = new Map<number, [number, number, number, number]>();
    const toward = (slot: number, from: Box | null, to: Box | null, dt: number): Box | null => {
      if (!to || !from || dt <= 0) {
        speeds.delete(slot);
        return to;
      }
      const v = speeds.get(slot) ?? [0, 0, 0, 0];
      const step = (i: number, x: number, target: number) => {
        v[i] += ((target - x) * 230 - v[i] * 23) * dt;
        return x + v[i] * dt;
      };
      speeds.set(slot, v);
      return { left: step(0, from.left, to.left), top: step(1, from.top, to.top), width: Math.max(0, step(2, from.width, to.width)), height: Math.max(0, step(3, from.height, to.height)) };
    };
    const put = (node: HTMLElement | null | undefined, box: Box | null) => {
      if (!node) return;
      node.hidden = !box;
      if (!box) return;
      node.style.left = `${box.left}px`;
      node.style.top = `${box.top}px`;
      node.style.width = `${box.width}px`;
      node.style.height = `${box.height}px`;
    };
    const draw = (now: number) => {
      frame = requestAnimationFrame(draw);
      const state = lit.current;
      const dt = Math.min(0.032, (now - then) / 1000);
      const k = now < state.glideUntil || state.wide ? dt : 0;
      // The frame the dimming opens again after a page change: each hole opens out from its own middle.
      const reopen = wasShut && !state.shut;
      wasShut = state.shut;
      then = now;
      const width = window.innerWidth;
      const height = window.innerHeight;
      /** What is lit of a thing: down to the card, where the card stands over the foot of it. */
      const shown = (el: HTMLElement): Box => {
        const box = seen(el, state.foot);
        const over = state.under;
        const covered = over && box.top < over.top - 40 && box.left < over.left + over.width && over.left < box.left + box.width;
        return covered ? { ...box, height: Math.min(box.height, over.top - 16 - box.top) } : box;
      };
      if (state.wide) main = toward(0, main ?? { left: width / 2, top: height / 2, width: 0, height: 0 }, { left: -60, top: -60, width: width + 120, height: height + 120 }, k);
      else if (state.shut) main = close(main, dt);
      else if (state.none) main = null;
      else if (state.el?.isConnected && drawn(state.el)) {
        const want = ring(shown(state.el), roof(state.el));
        main = toward(0, reopen || !main ? centre(want) : main, want, k);
      }
      // The other lit things are looked up a few times a second, not every frame, and measured every frame.
      if (state.also !== sought || now - soughtAt > 220 || others.some((each) => each && !each.isConnected)) {
        sought = state.also;
        soughtAt = now;
        // One that something else covers is not lit: the light would fall on what covers it.
        others = state.also.map((selectors) => {
          const other = find(selectors);
          return other && onScreen(other) ? other : null;
        });
      }
      const count = Math.max(also.length, state.also.length);
      for (let i = 0; i < count; i += 1) {
        const other = state.also[i] ? others[i] : null;
        let want = other ? ring(shown(other), roof(other)) : null;
        // Nothing of it in the window, or it is the step's own thing: no second hole.
        if (want && (want.width < 8 || want.height < 8)) want = null;
        if (state.shut) also[i] = close(also[i] ?? null, dt);
        else if (state.wide) also[i] = null;
        else also[i] = toward(i + 1, want && (reopen || !also[i]) ? centre(want) : (also[i] ?? null), want, k);
      }
      also.length = state.also.length;
      const least = state.shut ? 6 : 0;
      const holes = [main, ...also].flatMap((each) => (each && each.width > least && each.height > least ? [round(each)] : []));
      // One lit thing inside another is already lit: a second hole there would darken it again.
      const inside = (a: Box, b: Box) => a !== b && a.left >= b.left - 12 && a.top >= b.top - 12 && a.left + a.width <= b.left + b.width + 12 && a.top + a.height <= b.top + b.height + 12;
      const open = holes.filter((each) => !holes.some((other) => inside(each, other) && !(inside(other, each) && holes.indexOf(other) > holes.indexOf(each))));
      const d = `M0 0H${width}V${height}H0Z${open.map(hole).join("")}`;
      // Nothing moved since the last frame: nothing to draw.
      const key = `${d}|${state.link}|${state.words}`;
      if (key === wrote) return;
      wrote = key;
      dim.current?.setAttribute("d", d);
      veil.current?.setAttribute("d", d);
      // The dimming is lightest round the lit thing and deepens away from it, like a lamp held to it.
      const spot = light.current;
      if (spot && main) {
        spot.setAttribute("cx", String(Math.round(main.left + main.width / 2)));
        spot.setAttribute("cy", String(Math.round(main.top + main.height / 2)));
        spot.setAttribute("r", String(Math.round(Math.max(width, height) * 0.62 + Math.max(main.width, main.height) / 2)));
      }
      put(mainRing.current, !state.shut && !state.wide && main && main.width > 0 ? round(main) : null);
      for (let i = 0; i < 2; i += 1) put(alsoRings.current[i], !state.shut && also[i] ? round(also[i] as Box) : null);
      const between = !state.shut && !state.wide && state.link && main && also[0] ? linkPath(round(main), round(also[0])) : null;
      // A line that would run across another lit thing is left out.
      const line = between && lineCrosses(between.d, also.slice(1).filter((each): each is Box => !!each).map(round)) ? null : between;
      // The line's words, in a bordered label the line runs into and out of, where the run is long enough.
      const words = edgeLabel.current;
      if (words) {
        if (words.textContent !== state.words) words.textContent = state.words;
        const fits = !!line && !!state.words && line.label.room >= words.offsetWidth + 28;
        words.dataset.on = fits ? "" : "no";
        if (fits && line) {
          words.style.left = `${line.label.x}px`;
          words.style.top = `${line.label.y}px`;
        }
      }
      const group = edge.current;
      if (group) {
        group.style.display = line ? "" : "none";
        if (line) {
          group.querySelectorAll("path").forEach((each) => each.setAttribute("d", line.d));
          const [from, to] = [...group.querySelectorAll("circle")];
          from?.setAttribute("cx", String(line.start.x));
          from?.setAttribute("cy", String(line.start.y));
          to?.setAttribute("cx", String(line.end.x));
          to?.setAttribute("cy", String(line.end.y));
        }
      }
    };
    frame = requestAnimationFrame(draw);
    return () => cancelAnimationFrame(frame);
  }, []);

  // The demo: once the card is up, a drawn pointer goes to each control in turn and presses it on the
  // real page, or takes hold of a strand and carries it.
  const showing = found === n && ready && !leaving;
  useEffect(() => {
    if (!showing || !step.demo?.length) return;
    let live = true;
    const timers: number[] = [];
    const wait = (ms: number) => new Promise<void>((done) => timers.push(window.setTimeout(done, ms)));
    const pointer = cursor.current;
    const quiet = still();
    // A control is pressed near its middle, and words that run over two lines are pressed on the first.
    const line = (el: Element) => el.getClientRects()[0] ?? el.getBoundingClientRect();
    const at = (el: Element) => {
      const rect = line(el);
      return { x: rect.left + Math.min(rect.width / 2, 150), y: rect.top + Math.min(rect.height / 2, 30) };
    };
    const moveTo = (x: number, y: number) => {
      if (!pointer) return;
      pointer.style.transform = `translateX(${Math.round(x)}px)`;
      const inner = pointer.firstElementChild as HTMLElement | null;
      if (inner) inner.style.transform = `translateY(${Math.round(y)}px)`;
    };
    // What a press lands on flashes once, so the eye is on it when it changes.
    const flash = (el: HTMLElement) => {
      if (quiet) return;
      const rect = line(el);
      const mark = document.createElement("div");
      mark.className = "tour-flash";
      mark.style.left = `${Math.round(rect.left - 4)}px`;
      mark.style.top = `${Math.round(rect.top - 4)}px`;
      mark.style.width = `${Math.round(Math.min(rect.width, 420) + 8)}px`;
      mark.style.height = `${Math.round(Math.min(rect.height, 64) + 8)}px`;
      document.body.append(mark);
      timers.push(window.setTimeout(() => mark.remove(), 700));
    };
    /** Lets go of the strand where it was taken, if the step is left while the pointer carries it. */
    let letGo: (() => void) | null = null;
    // The picture is told what a real pointer would tell it. Larger angles are on the left, and the two
    // dotted uprights of the picture are one turn apart.
    const carry = async (el: HTMLElement, turns: Drag["turns"]) => {
      const picture = el.closest("svg");
      const [none, one] = picture ? [...picture.querySelectorAll(".st-turn")].map((mark) => mark.getBoundingClientRect().left) : [];
      if (!picture || one === undefined) return;
      const turn = none - one;
      const { x, y } = at(el);
      const tell = (type: string, by: number) => picture.dispatchEvent(new PointerEvent(type, { bubbles: true, isPrimary: true, clientX: x - by * turn, clientY: y }));
      letGo = () => {
        tell("pointermove", 0);
        tell("pointerup", 0);
      };
      tell("pointerdown", 0);
      if (pointer) pointer.dataset.jump = "";
      let from = 0;
      const legs = dragLegs(turns);
      for (const [i, to] of turns.entries()) {
        const start = performance.now();
        await new Promise<void>((done) => {
          const frame = (now: number) => {
            if (!live) return;
            const u = quiet ? 1 : Math.min(1, Math.max(0, (now - start) / legs[i]));
            const by = from + (to - from) * u * u * (3 - 2 * u);
            tell("pointermove", by);
            moveTo(x - by * turn, y);
            if (u < 1) requestAnimationFrame(frame);
            else done();
          };
          requestAnimationFrame(frame);
        });
        from = to;
        await wait(quiet ? 900 : DRAG_REST);
        if (!live) return;
      }
      letGo = null;
      tell("pointerup", from);
      if (pointer) delete pointer.dataset.jump;
    };
    const run = async () => {
      await wait(quiet ? 200 : 300);
      let out = false;
      for (const act of step.demo ?? []) {
        if (!live) return;
        if (act.wait) await wait(quiet ? 0 : act.wait);
        if (!live) return;
        const el = findWhole(act.press ?? act.drag?.strand ?? []);
        if (!el) continue;
        // Never press a thing out of sight or under the card: bring it clear first, and let the page settle.
        // Over a card at the foot there is room for one thing to read, which goes to the top.
        const over = card.current?.getBoundingClientRect();
        const its = el.getBoundingClientRect();
        const hidden = !!over && its.left < over.right && over.left < its.right && its.top < over.bottom && over.top < its.bottom;
        if (!onScreen(el) || hidden || step.edge === "foot") {
          bringIntoView(el, narrow() ? (over?.height ?? 0) : 0);
          await wait(quiet ? 60 : 420);
          if (!live) return;
        }
        if (pointer && !quiet) {
          const to = at(el);
          if (!out) {
            // It comes in from just below and right of where it is going.
            pointer.dataset.jump = "";
            moveTo(to.x + 120, to.y + 90);
            void pointer.offsetWidth;
            delete pointer.dataset.jump;
            pointer.dataset.on = "";
            out = true;
          }
          moveTo(to.x, to.y);
          await wait(520);
          if (!live) return;
          // Keep to the control if the page moved under it.
          if (el.isConnected) {
            const now = at(el);
            moveTo(now.x, now.y);
          }
          pointer.dataset.press = "";
          await wait(150);
          if (!live) return;
        }
        if (act.drag) await carry(el, act.drag.turns);
        else if (el.isConnected) {
          flash(el);
          el.click();
        }
        if (!live) return;
        timers.push(window.setTimeout(() => pointer && delete pointer.dataset.press, 260));
        // What the act lit may sit where the card is: place the card again once the page has moved.
        for (const ms of [450, 900]) timers.push(window.setTimeout(() => live && setTick((was) => was + 1), ms));
        // After its last act the pointer goes, so only the result is left to look at.
        if (act === step.demo?.at(-1)) timers.push(window.setTimeout(() => pointer && delete pointer.dataset.on, 520));
        await wait(act.hold ?? 1000);
      }
    };
    void run();
    return () => {
      live = false;
      letGo?.();
      timers.forEach((each) => window.clearTimeout(each));
      if (pointer) {
        delete pointer.dataset.on;
        delete pointer.dataset.press;
        delete pointer.dataset.jump;
      }
      document.querySelectorAll(".tour-flash").forEach((each) => each.remove());
      // What the demo chose and the page would keep (the whole graph, the lit step of a figure) is put back.
      const open = step.leave && find(step.leave);
      if (open) open.click();
    };
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [showing, n]);

  // How long a step stays when the tour is playing by itself: its demo, then time to see the result.
  const stay = (() => {
    const carried = (drag?: Drag) => (drag ? dragLegs(drag.turns).reduce((sum, leg) => sum + leg + DRAG_REST, 0) : 0);
    const demo = (step.demo ?? []).reduce((sum, act) => sum + (act.wait ?? 0) + 670 + carried(act.drag) + (act.hold ?? 1000), 0);
    return demo ? 300 + demo + 750 : 2800;
  })();
  const lastStep = stepFrom(steps, n, 1, (each) => skip.has(each.id)) === null;
  const playing = auto && showing && !lastStep;
  useEffect(() => {
    if (!playing) return;
    const timer = window.setTimeout(() => {
      wentOn.current = performance.now();
      move(1);
    }, stay);
    return () => window.clearTimeout(timer);
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [playing, n]);

  // The keys: Escape closes, the arrows and Enter move, Tab stays in the card. The page's own keys
  // wait until the tour is over.
  useEffect(() => {
    const key = (event: KeyboardEvent) => {
      if (event.metaKey || event.ctrlKey || event.altKey) return;
      const node = card.current;
      event.stopPropagation();
      if (event.key === "Tab" && node) {
        const stops = [...node.querySelectorAll<HTMLElement>("button:not([disabled])")];
        const at = stops.indexOf(document.activeElement as HTMLElement);
        const next = event.shiftKey ? (at <= 0 ? stops.length - 1 : at - 1) : at === stops.length - 1 ? 0 : at + 1;
        stops[next]?.focus();
        event.preventDefault();
        return;
      }
      // Enter on Back or the close button does what that button says; anywhere else it goes on.
      if (event.key === "Enter" && node?.contains(document.activeElement) && document.activeElement instanceof HTMLButtonElement) return;
      const action = event.key === "Enter" ? "next" : keyAction(event.key);
      if (!action) {
        // Space on a button presses it; other keys are the page's, held back while the tour runs.
        if (!(event.key === " " && document.activeElement instanceof HTMLButtonElement)) event.preventDefault();
        return;
      }
      event.preventDefault();
      if (event.repeat && action !== "close") return;
      if (action === "close") end();
      else press(action === "next" ? 1 : -1);
    };
    // Focus that leaves the card (a click on the dimmed page, a screen reader's jump) comes back to it.
    const back = (event: FocusEvent) => {
      // Once the tour has ended the focus is the "?" button's, not the closing card's.
      if (ended.current) return;
      const node = card.current;
      if (node && !node.contains(event.target as Node)) node.querySelector<HTMLElement>(".tour__next")?.focus({ preventScroll: true });
    };
    window.addEventListener("keydown", key, true);
    document.addEventListener("focusin", back);
    return () => {
      window.removeEventListener("keydown", key, true);
      document.removeEventListener("focusin", back);
    };
  });

  const place = steps.slice(0, n + 1).filter((each) => !skip.has(each.id)).length;
  const total = steps.length - skip.size;
  const last = stepFrom(steps, n, 1, (each) => skip.has(each.id)) === null;
  const first = stepFrom(steps, n, -1, (each) => skip.has(each.id)) === null;
  const motion = still() ? "still" : undefined;
  return (
    <>
      {/* The dimming, with a hole for each lit thing, and the line between two of them. A click anywhere on it goes on. */}
      <svg className="tour-dim" aria-hidden="true" data-motion={motion} data-curtain={curtain ? "" : undefined} data-leaving={leaving === "opening" ? "" : undefined} onPointerDown={(event) => event.preventDefault()}
        onClick={(event) => {
          ripple(event.clientX, event.clientY);
          press(1);
        }}
      >
        <defs>
          <radialGradient ref={light} id="tour-light" gradientUnits="userSpaceOnUse" cx="50%" cy="50%" r="70%">
            <stop offset="0" className="tour-dim__near" />
            <stop offset="0.5" className="tour-dim__mid" />
            <stop offset="1" className="tour-dim__far" />
          </radialGradient>
        </defs>
        {/* While the page changes: the page's own ground colour over it, with the holes closing in it.
            It lies under the dimming, so the screen keeps its tone and its light while the page changes. */}
        <path ref={veil} className="tour-dim__veil" fillRule="evenodd" />
        <path ref={dim} className="tour-dim__shade" fillRule="evenodd" fill="url(#tour-light)" />
        <g ref={edge} key={found} className="tour-edge" style={{ display: "none" }}>
          <path pathLength={1} />
          {/* A pulse that runs along the line, from the thing chosen to where it opens. */}
          <path className="tour-edge__flow" pathLength={1} />
          <circle r={3.5} />
          <circle r={3.5} />
        </g>
      </svg>
      <div ref={mainRing} className="tour-ring" aria-hidden="true" data-travel={travel ? "" : undefined} data-motion={motion} data-leaving={leaving === "opening" ? "" : undefined} hidden>
        {/* One pulse each time the ring lands on a new thing. */}
        {!missing && found >= 0 && <span key={found} className="tour-ring__pulse" />}
        {/* A light runs twice round the ring when it lands, then rests. */}
        {!missing && found >= 0 && <span key={`light-${found}`} className="tour-ring__light" />}
      </div>
      {[0, 1].map((each) => (
        <div
          key={each}
          ref={(node) => {
            alsoRings.current[each] = node;
          }}
          className="tour-ring tour-ring--also"
          aria-hidden="true"
          data-motion={motion}
          data-leaving={leaving === "opening" ? "" : undefined}
          hidden
        />
      ))}
      <div ref={edgeLabel} key={`words-${found}`} className="tour-edge-label" aria-hidden="true" data-on="no" data-motion={motion} data-leaving={leaving === "opening" ? "" : undefined} />
      <div ref={cursor} className="tour-cursor" aria-hidden="true" data-motion={motion}>
        <span className="tour-cursor__y">
          <span className="tour-cursor__press" />
          <span className="tour-cursor__press tour-cursor__press--late" />
          <svg width="22" height="26" viewBox="0 0 22 26">
            <path d="M2 2v19l5.2-4.6 3.5 8 3-1.3-3.5-7.9H17z" />
          </svg>
        </span>
      </div>
      <div
        ref={card}
        className="tour"
        role="dialog"
        aria-modal="true"
        aria-labelledby="tour-title"
        aria-describedby={step.body ? "tour-body" : undefined}
        tabIndex={-1}
        data-waiting={shown && !leaving ? undefined : ""}
        data-motion={motion}
        onClick={(event) => {
          // Anywhere on the card but its buttons goes on, like the rest of the page.
          if ((event.target as Element).closest("button")) return;
          ripple(event.clientX, event.clientY);
          press(1);
        }}
      >
        <span className="tour__caret" aria-hidden="true" />
        <div className="tour__head">
          <h2 id="tour-title" className="tour__title">
            {step.title}
          </h2>
          <button type="button" className="tour__close" onClick={end} aria-label={TOUR.close} aria-keyshortcuts="Escape">
            <svg width="14" height="14" viewBox="0 0 14 14" aria-hidden="true">
              <path d="M3 3l8 8M11 3l-8 8" fill="none" stroke="currentColor" strokeWidth="1.5" strokeLinecap="round" />
            </svg>
          </button>
        </div>
        {step.body && (
          <p id="tour-body" className="tour__body">
            {step.body}
          </p>
        )}
        <div className="tour__foot">
          <p className="tour__count visually-hidden">
            {TOUR.count(place, total)}
          </p>
          {/* How far through; the step in hand is a bar that fills with the time left while the tour plays by itself. */}
          <p className="tour__dots" aria-hidden="true">
            {steps.map((each, index) =>
              skip.has(each.id) ? null : (
                <span key={each.id} data-on={index === n ? "" : undefined} data-done={index < n ? "" : undefined}>
                  {index === n && playing && <i key={n} style={{ animationDuration: `${stay}ms` }} />}
                </span>
              ),
            )}
          </p>
          {!first && (
            <button type="button" className="control tour__back" onClick={() => press(-1)}>
              {TOUR.back}
            </button>
          )}
          <button type="button" className="control tour__next" onClick={() => press(1)}>
            {last ? TOUR.done : TOUR.next}
          </button>
        </div>
      </div>
    </>
  );
}
