// The open text with one passage lit, and the pane that is about it. In a wide window the sections and topics stand on the left.
import { Fragment, memo, useCallback, useEffect, useLayoutEffect, useMemo, useRef, useState, type MouseEvent, type RefObject } from "react";
import { flushSync } from "react-dom";
import { CREDIT, PANE, READ, SWITCH } from "../copy";
import { GraphTab, LeanTab } from "../parts";
import { goTo, hold, left, ONE_COLUMN, read, release, show, showFull, showLean, tabOf, turnTo, usePlace, useMarks } from "../place";
import { reducedMotion } from "../theme";
import type { Paper, Tab, Version } from "../types";
import { ChangesTab } from "./ChangesTab";
import { Contents, topicsIn } from "./Contents";
import { CHANGED, destination, graphFor, labelOf, leanOf, linksIn, NOTES, original, oursOf, readingOf, rowForAnswer, tabsOf, tieForPoint, topicOf } from "./content";
import { captions, Drawings } from "./Figure";
import { FullTab, stepsIn } from "./FullTab";
import { fades, usePointed } from "./guide";
import { headed } from "./headed";
import { Html } from "./Html";
import { annotated } from "./mark";
import { beginning, useMoves } from "./move";
import { NoteTab, Places } from "./NoteTab";
import { Pane } from "./Pane";
import { inside, proofEnds, refNumber, seats, short, type Papers, type Seat } from "./paper";
import { goToSpot, keepSpot, spotNow } from "./spot";
import type { TopicId } from "./topics";
import { exact, turned } from "./twin";
import { marks } from "./changed";
import { termed } from "./terms";
import { say } from "./notice";
import { barFoot, litNow, passageAt, readingLine, sectionsOf, useAway, useFollow } from "./useFollow";

function useMedia(query: string, print = false): boolean {
  const [on, set] = useState(() => window.matchMedia(query).matches);
  useEffect(() => {
    const media = window.matchMedia(query), change = () => set(media.matches), before = () => flushSync(() => set(true));
    media.addEventListener("change", change);
    if (print) { window.addEventListener("beforeprint", before); window.addEventListener("afterprint", change); }
    return () => { media.removeEventListener("change", change); window.removeEventListener("beforeprint", before); window.removeEventListener("afterprint", change); };
  }, [query, print]);
  return on;
}

/** Whether a passage is near the window, or has been since the changes were shown. */
function useNear(el: RefObject<HTMLElement | null>, on: boolean): boolean {
  const [near, set] = useState(false);
  useEffect(() => {
    if (!on) return set(false);
    const see = new IntersectionObserver((all) => { if (all.some((x) => x.isIntersecting)) { set(true); see.disconnect(); } }, { rootMargin: "1200px 0px" });
    see.observe(el.current!);
    return () => see.disconnect();
  }, [el, on]);
  return near;
}

/** One passage, with its number in the margin. Its topic gives the number, the bar and the wash their colour. */
const Block = memo(function Block({ seat: { passage: p, n, name }, topic, ours, ends, changes: asked }: { /** Its changed sentences are marked. */ changes?: boolean; seat: Seat; topic?: TopicId; /** The passage of the funnel edition whose note stands beside it. */ ours?: string; ends?: { first: boolean; last: boolean } }) {
  const el = useRef<HTMLElement>(null), near = useNear(el, !!asked), changes = asked && near;
  const { html, panels } = useMemo(() => {
    const reading = readingOf(p.id, ours), text = changes ? marks(p.id, p.html) : p.html;
    const points = (reading?.points ?? []).flatMap(({ words, tie, lean }) => words ? [{ id: tie, words, interactive: true, title: lean ? "Read in Lean" : "Read the explanation" }] : []);
    // Make the ties before detaching panel captions. Their words sit under the individual drawings.
    const tied = annotated(text, points, reading?.symbols, p.id);
    const caption = p.kind === "figure" ? captions({ ...p, html: tied }) : undefined;
    const seen = new Set<string>();
    return { html: termed(headed(p, caption?.all ?? tied, ends), p.kind === "ref" ? undefined : ours ?? p.id, seen), panels: caption?.each.map((x) => termed(x, ours, seen)) };
  }, [p, ours, ends, changes]);
  const number = <button type="button" className="blk__n" aria-label={PANE.open(inside(name))} title={n ? undefined : PANE.open(inside(name))} data-hold={p.id}>{n}</button>, id = `p-${p.id}`;
  if (p.kind === "figure") return <figure ref={el} className="blk fig" id={id} data-topic={topic} tabIndex={-1}>{number}<Drawings passage={p} panels={panels} at={ours} name={name} margin /><Html as="figcaption" className="fig__caption" html={`<b>${p.n ? `${p.what ?? "Figure"} ${p.n}.` : ""}</b> ${html}`} /></figure>;
  // A work has its number in the text, as the citations write it.
  return <div ref={el as RefObject<HTMLDivElement>} className={`blk blk--${p.kind}`} id={id} data-topic={topic} tabIndex={-1}>{number}<Html className={`psg psg--${p.kind}`} html={p.kind === "ref" ? `<p><span class="refno">[${refNumber(p)}]</span> ${html}</p>` : html} /></div>;
});

/** A phrase can cross an emphasis, a citation or a panel caption. Restrict the search to its
    block and the open pane rather than traversing every formula in both columns on pointer moves. */
function tiedTo(key: string): Element[] {
  const block = document.getElementById(`p-${key.split("~")[0]}`), pane = document.getElementById("notes");
  const selector = `[data-note="${CSS.escape(key)}"]`;
  return [block, pane].flatMap((el) => el ? [...el.querySelectorAll(selector)] : []);
}

/** The words of a passage that name the steps which this passage of the detailed version carries out, in the order of the text. */
const wordsOf = (id: string, from: string): Element[] => [...(document.getElementById(`p-${id}`)?.querySelectorAll(`a.full[href$="f=${CSS.escape(from)}"]`) ?? [])];

/** While a step of a guide is pointed at, the marks of the figure that it is not about are faint. */
function Fades() { const on = usePointed(); return on ? <style>{fades(on)}</style> : null; }

/** How a passage came to be held by the keyboard, so that Escape gives the focus back. */
let byKeys = false;
window.addEventListener("keydown", () => { byKeys = true; }, true);
window.addEventListener("pointerdown", () => { byKeys = false; }, true);

export type Turn = (v: Version) => void;
export function Read({ papers, paper, turn: turnRef }: { papers: Papers; paper: Paper; /** The switch between the texts, which the bar calls. */ turn: RefObject<Turn | null> }) {
  const place = usePlace(), one = useMedia(ONE_COLUMN, true), wide = useMedia("(min-width: 87.41em)"), root = useRef<HTMLDivElement>(null), v = paper.version;
  const all = useMemo(() => seats(paper), [paper]), ours = useMemo(() => oursOf(paper), [paper]), links = useMemo(() => linksIn(paper), [paper]);
  const funnel = useMemo(() => (papers.funnel ? seats(papers.funnel) : new Map<string, Seat>()), [papers.funnel]), theirs = useMemo(() => papers.original && { paper: papers.original, all: seats(papers.original) }, [papers.original]);
  const topics = useMemo(() => new Map([...all.keys()].flatMap((id) => { const t = topicOf(ours, id); return t ? [[id, t] as const] : []; })), [all, ours]), ends = useMemo(() => new Map(paper.sections.flatMap((s) => [...proofEnds(s)])), [paper]);
  const [alone, setAlone] = useState(false), [over, setOver] = useState<TopicId>(), first = all.has("abstract-2") ? "abstract-2" : all.keys().next().value!;
  const held = place.at && all.has(place.at) ? place.at : undefined, mine = (id?: string) => (id && all.has(id) ? id : undefined);
  // A passage that the reader lets go of, or that comes with the other text, stays in the pane until they scroll.
  const followed = mine(useFollow(root, !one, v)), follow = followed === "abstract-1" ? first : followed ?? first, [kept, setKept] = useState<string>(), keptAt = useRef<number>(undefined), at = held ?? (one || alone ? undefined : (mine(kept) ?? follow)), seat = at ? all.get(at)! : undefined;
  const away = useAway(one ? undefined : held), here = at && !away ? at : follow, hidden = !seat || (alone && !one);
  const tabs = seat ? tabsOf(seat.passage, v, ours.get(at!)) : [], tab: Tab = tabs.includes(tabOf(place)) ? tabOf(place) : "note", opener = useRef<HTMLElement | null>(null);

  useMoves(root);
  useEffect(() => keepSpot(root.current!).stop, []);
  // A place that is asked for by an address or a link brings the pane back.
  useEffect(() => { if (held) setAlone(false); }, [held, place.t, place.point, place.answer]);
  useEffect(() => {
    if (!kept) return;
    const go = () => { if (keptAt.current === undefined || Math.abs(window.scrollY - keptAt.current) > 2) { keptAt.current = undefined; setKept(undefined); } };
    window.addEventListener("scroll", go, { passive: true });
    return () => window.removeEventListener("scroll", go);
  }, [kept]);
  useLayoutEffect(() => {
    const el = at && !hidden ? document.getElementById(`p-${at}`) : null;
    el?.setAttribute("data-lit", held ? "held" : "follow");
    return () => el?.removeAttribute("data-lit");
  }, [at, held, hidden, v]);

  // The whole text is long to lay out. At first only what is near the window is, and the other sections follow one by one in idle moments,
  // the nearest first. What the reader is at stays where it is while the sections above it take their heights.
  const [later, setLater] = useState(true);
  useEffect(() => {
    if (!later) return;
    const all = sectionsOf(root.current!);
    for (const s of all) s.removeAttribute("data-now");
    let timer = 0, last = 0;
    const next = () => {
      // Not while the page glides to a passage, which a scroll from here would stop.
      if (performance.now() - stepped.current < 900) return void (timer = window.setTimeout(next, 200));
      const seen = (x?: Element | null) => { const b = x?.getBoundingClientRect(); return b && b.bottom > barFoot() && b.top < window.innerHeight ? x : undefined; };
      const here = seen(litNow()) ?? document.getElementById(`p-${passageAt(root.current!)}`), top = here?.getBoundingClientRect().top;
      // One look at where they stand, and then as many as hold a dozen passages, so that each turn is short.
      const far = new Map(all.map((s) => { const b = s.getBoundingClientRect(); return [s, b.top > window.innerHeight ? b.top : b.bottom < 0 ? -b.bottom : 0]; }));
      all.sort((a, b) => far.get(a)! - far.get(b)!);
      for (let n = 0; all.length && n < 12;) { const s = all.shift()!; n += s.childElementCount; s.setAttribute("data-now", ""); }
      const moved = here ? here.getBoundingClientRect().top - top! : 0;
      if (Math.abs(moved) > 0.5) { const rests = keptAt.current === window.scrollY; window.scrollBy({ top: moved, behavior: "instant" }); if (rests) keptAt.current = window.scrollY; }
      // The browser notes the size of each as it draws the next picture, and can then leave out what is far from the window.
      if (all.length) timer = window.setTimeout(next, 16); else last = requestAnimationFrame(() => { last = requestAnimationFrame(() => { timer = window.setTimeout(() => setLater(false), 100); }); });
    };
    timer = window.setTimeout(next, 60);
    return () => { clearTimeout(timer); cancelAnimationFrame(last); };
  }, [later, v]);
  // Lines of another width, or other typefaces, give the sections other heights.
  useEffect(() => {
    const again = () => setLater(true);
    let width = root.current!.clientWidth, on = true;
    const sizes = new ResizeObserver(() => { const now = root.current!.clientWidth; if (now !== width) { width = now; again(); } });
    sizes.observe(root.current!); void document.fonts.ready.then(() => on && again());
    return () => { on = false; sizes.disconnect(); };
  }, []);

  // The other text takes the place of this one. The passage that corresponds to the lit one comes to the same height in the window. Of a
  // passage that begins above the window, the part on the reading line stays there.
  // `turnedTo` is that passage and `turnedPart` that part of it. The next turn starts from them, unless the reader has scrolled, so that two
  // turns lead back to the same line also where one of the two passages is much longer than the other.
  const settling = useRef<ResizeObserver>(undefined), turnedTo = useRef<string>(undefined), turnedPart = useRef<number>(undefined);
  turnRef.current = (to) => {
    const next = papers[to];
    if (!next || to === v) return;
    const still = turnedTo.current && all.has(turnedTo.current) && Math.abs(window.scrollY - (keptAt.current ?? -9)) < 3 ? turnedTo.current : undefined;
    const from = one && !held ? (still ?? passageAt(root.current!) ?? first) : here, a = document.getElementById(`p-${from}`)!.getBoundingClientRect(), twin = turned(from, paper, next, CHANGED, original);
    const keepHeld = held && (held === from ? twin : turned(held, paper, next, CHANGED, original)), line = readingLine(), part = a.top >= barFoot() ? undefined : ((from === still && turnedPart.current) || (line - a.top) / a.height);
    settling.current?.disconnect(); turnedTo.current = twin; turnedPart.current = part;
    const spot = spotNow(root.current!), name = all.get(from)!.name, alike = from.endsWith("abstract-1") || !!exact(from, paper, next, CHANGED, original);
    const settle = () => {
      const b = twin && document.getElementById(`p-${twin}`)?.getBoundingClientRect();
      if (b) window.scrollBy({ top: part === undefined ? b.top - a.top : b.top + b.height * part - line, behavior: "instant" });
      keptAt.current = window.scrollY;
    };
    const reading = keepHeld ? readingOf(keepHeld) : undefined;
    const point = tieForPoint(reading, place.point) ? place.point : undefined;
    const answer = rowForAnswer(reading, place.answer) !== undefined ? place.answer : undefined;
    flushSync(() => { setLater(true); turnTo(to, one ? undefined : keepHeld, twin, spot, { point, answer }); if (!one && !held && !alone) { keptAt.current = window.scrollY; setKept(twin); } });
    settle();
    say(alike ? undefined : SWITCH.only(name, v));
    const arrived = twin ? document.getElementById(`p-${twin}`) : null;
    arrived?.setAttribute("data-arrived", ""); window.setTimeout(() => arrived?.removeAttribute("data-arrived"), 1500);
    // Sections and drawings take their sizes a moment later. A press, a key or a scroll by the reader ends this.
    const sizes = settling.current = new ResizeObserver(settle), ends = ["wheel", "touchstart", "pointerdown", "keydown", "resize", "place", "popstate"];
    const end = () => { sizes.disconnect(); clearTimeout(timer); for (const e of ends) window.removeEventListener(e, end, true); }, timer = window.setTimeout(end, 4000);
    for (const e of ends) window.addEventListener(e, end, { capture: true, passive: true });
    sizes.observe(root.current!);
  };

  /** Moves a passage to the reading line, or to the top where it is long. */
  const bring = useCallback((id: string, smooth = false) => {
    const el = document.getElementById(`p-${id}`);
    if (!el) return;
    const b = el.getBoundingClientRect(), from = beginning(el), tall = b.bottom - from, top = barFoot(), high = (one && document.querySelector(".pane") ? window.innerHeight * 0.5 : window.innerHeight) - top;
    window.scrollBy({ top: from - top - Math.max(24, Math.min(high * 0.3 - 10, (high - tall) / 2)), behavior: smooth && !reducedMotion() ? "smooth" : "instant" });
  }, [one]);
  /** When the last step was made. While the page still moves to a passage, the next step counts from it. */
  const stepped = useRef(-Infinity);
  const step = (by: 1 | -1, list = [...all.keys()]) => {
    const order = [...all.keys()], from = order.indexOf(performance.now() - stepped.current < 900 && held ? held : here), these = list.map((x) => order.indexOf(x));
    const to = by > 0 ? (these.find((i) => i > from) ?? these[0]) : (these.findLast((i) => i < from) ?? these.at(-1)!);
    stepped.current = performance.now();
    hold(order[to]); bring(order[to], true);
  };

  // On a phone the passage moves up to the bar when it is pressed, so that the sheet leaves as much of it in sight as it can, and in a
  // long passage what was pressed stays in sight, also when the sheet grows. The page goes back when the sheet closes. `down` is the
  // place in the page that was pressed, `from` where the page was before, and `to` where it was put. A scroll by the reader ends this.
  const press = useRef<{ from: number; to: number; down: number; fitted?: string } | undefined>(undefined), sheet = one && !!seat;
  const pressed = (e: MouseEvent) => {
    if (!one) return;
    const b = (e.target as HTMLElement).getBoundingClientRect(), y = window.scrollY, was = press.current;
    press.current = { from: was?.from ?? y, to: y, down: y + (e.clientY || b.top + b.height / 2) };
  };
  useEffect(() => {
    if (!one) return;
    const drop = () => { press.current = undefined; }, scroll = () => { if (press.current && Math.abs(window.scrollY - press.current.to) > 3) drop(); };
    // Back closes the sheet, and the page goes back. Any other step through the history has its own place (move.ts).
    let had = left().sheet;
    const place = () => { had = left().sheet; }, pop = () => { const closes = had && !left().sheet; place(); if (!closes) drop(); };
    const all: [string, () => void][] = [["scroll", scroll], ["place", place], ["popstate", pop], ["go", drop], ["resize", drop]];
    for (const [e, f] of all) window.addEventListener(e, f, { capture: true, passive: true });
    return () => { for (const [e, f] of all) window.removeEventListener(e, f, { capture: true }); };
  }, [one]);
  useLayoutEffect(() => {
    if (!sheet) return;
    const pane = document.querySelector<HTMLElement>(".pane")!, el = document.getElementById(`p-${at}`)!;
    const fit = () => {
      const m = press.current, high = barFoot(), low = window.innerHeight - pane.offsetHeight, b = el.getBoundingClientRect();
      if (!m) return;
      const y = m.down - window.scrollY;
      if (y < b.top - 12 || y > b.bottom + 12 || (b.top >= high && b.bottom <= low) || (m.fitted === at && y > high && y < low - 32)) return;
      const top = b.top - high - 14;
      window.scrollBy({ top: y - top > low - 32 ? y - (high + low) / 2 : top, behavior: "instant" });
      m.to = window.scrollY; m.fitted = at;
    };
    fit();
    const sizes = new ResizeObserver(fit);
    sizes.observe(pane);
    return () => sizes.disconnect();
  }, [sheet, at, tab]);
  useLayoutEffect(() => {
    if (!sheet) return;
    // The room below the text goes with the sheet, so the page may already have moved by itself.
    return () => { const m = press.current; press.current = undefined; if (m) window.scrollTo({ top: m.from, behavior: "instant" }); };
  }, [sheet]);
  /** Changes the columns. The passage that the reader is on stays where it is, or the top line of the window where it began above that. */
  const columns = (change: () => void) => {
    const el = document.getElementById(`p-${here}`)!, top = el.getBoundingClientRect().top, spot = top > barFoot() + 4 && top < window.innerHeight ? { id: el.id, letter: 0, top, width: window.innerWidth } : spotNow(root.current!);
    flushSync(change); goToSpot(spot);
    let y = window.scrollY;
    const sizes = new ResizeObserver(() => { if (Math.abs(window.scrollY - y) > 2) return sizes.disconnect(); goToSpot(spot); y = window.scrollY; });
    sizes.observe(root.current!); window.setTimeout(() => sizes.disconnect(), 500);
  };

  const letGo = () => { if (!one && !away) { keptAt.current = window.scrollY; setKept(held); } release(); const to = opener.current; opener.current = null; if (to?.isConnected) to.focus({ preventScroll: true }); };
  /** After a press by the keyboard the focus goes to the pane. */
  const enter = (from: HTMLElement) => { if (!byKeys) return; opener.current = from; requestAnimationFrame(() => document.querySelector<HTMLElement>(".pane__body")?.focus({ preventScroll: true })); };
  /** Goes to a place that a link names. A note of the funnel edition beside the authors' text leads to the place in that text, where there is one. */
  const go = (to: string, from: string) => {
    const next = destination(to, v);
    goTo(next.at, from, spotNow(root.current!), next.v);
  };
  const [extraLean, setExtraLean] = useState<{ at: string; name: string }>();
  const [definitions, setDefinitions] = useState<{ id: string; matches: number[] }>();
  /** On the phone a long passage can extend behind the sheet. Tapping a note brings its
      own phrase into view. An automatic change of passage never moves the page. */
  const reveal = (item: string | Element | undefined) => {
    const phrase = typeof item === "string" ? tiedTo(item).find((el) => el.classList.contains("rd-words")) : item;
    if (!phrase) return;
    const { top, bottom } = phrase.getBoundingClientRect(), high = barFoot() + 14;
    const low = (one ? document.getElementById("notes")!.closest(".pane")!.getBoundingClientRect().top : window.innerHeight) - 14;
    const by = top < high ? top - high : bottom > low ? Math.min(bottom - low, top - high) : 0;
    if (by) window.scrollBy({ top: by, behavior: reducedMotion() ? "instant" : "smooth" });
  };
  const choose = (item: string) => {
    setDefinitions(undefined);
    const point = reading ? reading.points.find((p) => p.tie === item)?.point : undefined;
    setExtraLean(point ? undefined : { at: at!, name: item });
    hold(at!, point ?? null);
    reveal(item);
  };
  const openLean = (id: string, item: string) => {
    setDefinitions(undefined);
    setExtraLean(undefined);
    const point = readingOf(id, ours.get(id))?.points.find((p) => p.tie === item)?.point;
    showLean(id, point);
    setAlone(false);
    requestAnimationFrame(() => {
      const pane = document.querySelector<HTMLElement>(".pane__body");
      if (pane) pane.scrollTop = 0;
      if (byKeys) pane?.focus({ preventScroll: true });
    });
  };
  const openDefinitions = (id: string, formula: HTMLElement) => {
    const keys = byKeys;
    if (keys) opener.current = formula;
    setExtraLean(undefined); setDefinitions({ id, matches: formula.dataset.defs!.split(",").map(Number) });
    hold(id, null); show("note"); setAlone(false);
    requestAnimationFrame(() => {
      const pane = document.getElementById("notes"), list = pane?.querySelector<HTMLElement>(".note__symbols");
      const first = list?.querySelector<HTMLAnchorElement>("[data-match] a");
      if (!pane || !list || !first || pane.closest<HTMLElement>(".pane")?.dataset.at !== id) return;
      const start = list.offsetHeight <= pane.clientHeight - 16 ? list : first;
      pane.scrollTop += start.getBoundingClientRect().top - pane.getBoundingClientRect().top - 8;
      if (keys) first.focus({ preventScroll: true });
    });
  };
  const click = (e: MouseEvent) => {
    if (e.metaKey || e.ctrlKey || e.shiftKey || e.button) return;
    const target = e.target as HTMLElement, link = target.closest<HTMLAnchorElement>("a"), blk = target.closest<HTMLElement>(".blk"), id = blk?.id.slice(2);
    if (link?.getAttribute("href")?.startsWith("#/")) {
      e.preventDefault();
      // Words that name a step which the detailed version carries out open it in the pane.
      if (link.matches(".full") && id) { showFull(id, read(link.hash).from); setAlone(false); return enter(link); }
      const to = read(link.hash).at, s = paper.sections.find((x) => x.id === link.closest<HTMLElement>("[data-section]")?.dataset.section);
      // The passage that the link is in is held when the reader comes back.
      if (to) { if (id && !one) hold(id); go(to, id ? inside(all.get(id)!.name) : s ? short(s) : ""); }
      return;
    }
    // On a phone a press on a marked word opens its card (Tip.tsx), and the sheet would cover it.
    if (one && !held && target.closest(".term, .sx")) return;
    const number = target.closest<HTMLElement>("[data-hold]");
    if (number) { hold(number.dataset.hold!); setAlone(false); return enter(number); }
    if (link || target.closest("button, dialog") || window.getSelection()?.isCollapsed === false) return;
    if (!id) { if (one) letGo(); return; }
    const formula = target.closest<HTMLElement>(".rd-symbols");
    if (formula) return openDefinitions(id, formula);
    const phrase = target.closest<HTMLElement>(".rd-words[role=button]");
    if (phrase?.dataset.note) {
      if (byKeys) opener.current = phrase;
      const tie = phrase.dataset.note, point = readingOf(id, ours.get(id))?.points.find((p) => p.tie === tie);
      if (point?.lean) return openLean(id, tie);
      setDefinitions(undefined); setExtraLean(undefined); hold(id, point?.point ?? null); show("note"); setAlone(false);
      return enter(phrase);
    }
    if (one && id === held) return letGo();
    hold(id);
  };
  // The words of a point and the point itself light each other.
  const lightAt = useRef<string>(undefined);
  const light = (target: EventTarget | null) => {
    const id = target instanceof Element ? target.closest<HTMLElement>("[data-note]")?.dataset.note : undefined;
    if (id === lightAt.current) return;
    for (const key of [lightAt.current, id]) if (key) {
      for (const el of tiedTo(key)) el.toggleAttribute("data-on", key === id);
    }
    lightAt.current = id;
  };

  useEffect(() => {
    const key = (e: KeyboardEvent) => {
      const on = (where: string) => e.target instanceof Element && !!e.target.closest(where);
      if (e.defaultPrevented || e.metaKey || e.ctrlKey || e.altKey || on("[role='menu'], dialog")) return;
      if ((e.key === "Enter" || e.key === " ") && on(".rd-words[role=button], .rd-symbols") && !on("a")) {
        e.preventDefault(); (e.target as HTMLElement).click(); return;
      }
      if (e.key === "Escape") { if (held && !document.querySelector(".topbar__back, .where__list")) { e.preventDefault(); letGo(); } return; }
      // The arrows belong to the tabs, and to a part of the pane that uses them, while one of these has the focus.
      if (e.key.startsWith("Arrow") && on("[role='tablist'], [role='slider'], [data-keys]")) return;
      const t = tabs[+e.key - 1];
      if (t) show(t); else if (e.key === "j" || e.key === "ArrowRight") step(1); else if (e.key === "k" || e.key === "ArrowLeft") step(-1); else return;
      e.preventDefault();
    };
    window.addEventListener("keydown", key);
    return () => window.removeEventListener("keydown", key);
  });

  const marked = useMarks(), shownOne = tab === "changes" && !hidden ? at : undefined;
  const body = useMemo(() => paper.sections.map((s) => (
    <section key={s.id} className={`sec sec--${/^\d/.test(s.id) ? "n" : s.id}`} data-section={s.id} aria-labelledby={`h-${s.id}`}>
      {(() => { const H = `h${s.level}` as "h2"; return <H id={`h-${s.id}`} tabIndex={-1}>{s.number && <span className="sec__n">{s.number}</span>}<span dangerouslySetInnerHTML={{ __html: s.title }} /></H>; })()}
      {s.passages.filter((p) => p.id !== "abstract-1").map((p) => <Block key={p.id} seat={all.get(p.id)!} topic={topics.get(p.id)} ours={ours.get(p.id)} ends={ends.get(p.id)} changes={p.kind !== "ref" && (marked || p.id === shownOne)} />)}
    </section>
  )), [paper, all, topics, ours, ends, marked, shownOne]);
  const note = at ? ours.get(at) : undefined, reading = at ? readingOf(at, note) : undefined, label = seat && labelOf(seat.passage, note), drawn = v === "original" && note && NOTES[note]?.guide ? funnel.get(note) : undefined;
  const items = seat && tab === "lean" ? leanOf(seat.passage, note, funnel) : [];
  const graph = useMemo(() => tab === "graph" ? graphFor(v, at) : undefined, [v, at, tab]);
  const selectedExtra = extraLean && extraLean.at === at ? extraLean.name : undefined;
  const chosen = held && place.point ? tieForPoint(reading, place.point) : selectedExtra;
  const answer = held ? rowForAnswer(reading, place.answer) : undefined;
  const picked = tab === "lean" ? (items.find((x) => (x.tie ?? x.name) === chosen) ?? items[0])?.tie : tab === "note" ? chosen : undefined;
  useLayoutEffect(() => {
    if (!picked) return;
    const els = tiedTo(picked);
    els.forEach((el) => el.setAttribute("data-picked", ""));
    return () => els.forEach((el) => el.removeAttribute("data-picked"));
  }, [picked, tab, hidden]);
  // The words that name a step are marked while the pane shows where the detailed version carries it out.
  const step_ = held && tab === "full" ? place.from : undefined;
  useLayoutEffect(() => {
    const words = step_ ? wordsOf(at!, step_) : [];
    words.forEach((el) => el.setAttribute("data-picked", ""));
    return () => words.forEach((el) => el.removeAttribute("data-picked"));
  }, [at, step_]);
  const steps = useMemo(() => (tab === "full" && v === "funnel" && seat ? stepsIn(seat.passage.html) : []), [tab, v, seat]);
  const credit = all.get("abstract-1");
  /** Goes from the pane to a place, with a way back to this passage. */
  const leave = (to: string) => { if (!one) hold(at!); go(to, inside(seat!.name)); };
  return (
    <div className="read" data-alone={(alone && !one) || undefined} onMouseOver={(e) => light(e.target)} onMouseLeave={() => light(null)} onFocus={(e) => light(e.target)} onBlur={(e) => light(e.relatedTarget)}>
      {wide && <Contents paper={paper} all={all} topics={topics} at={here} onOver={setOver} onSection={(s) => goTo(s.id, short(all.get(follow)!.section), spotNow(root.current!))} onTopic={(t, back) => { setAlone(false); step(back ? -1 : 1, topicsIn(topics).find((x) => x.id === t)!.at); }} />}
      <article className="paper" ref={root} data-v={v} data-later={later || undefined} data-changes={marked || undefined} onClickCapture={pressed} onClick={click}>
        <Fragment key={v}>
          <header className="top">
            <h1 id="top" dangerouslySetInnerHTML={{ __html: paper.title }} />
            <p className="top__by">{paper.authors.map((a, i) => <Fragment key={a}>{i > 0 && ", "}<span>{a}</span></Fragment>)}</p>
            {credit && <Block seat={credit} topic={topics.get(credit.passage.id)} ours={credit.passage.id} />}
            {CREDIT[v] && <p className="top__credit" dangerouslySetInnerHTML={{ __html: CREDIT[v]! }} />}
            {one && <p className="top__how">{READ.tap}</p>}
          </header>
          {body}
        </Fragment>
      </article>
      {!hidden && <Pane at={at!} name={seat.name} topic={topics.get(at!)} tabs={tabs} tab={tab} held={!!held} away={away} one={one}
        onGo={leave} onAuto={() => { if (away) opener.current = null; letGo(); }} onManual={() => hold(at!)} onReturn={() => bring(at!, true)} onClose={() => { if (one) letGo(); else columns(() => { if (held) release(); setAlone(true); }); }}>
        {tab === "note" && (note && reading ? <NoteTab key={at} onLean={(item) => openLean(at!, item)} onLocate={choose} selected={picked} addressedAnswer={answer} matches={definitions?.id === at ? definitions?.matches : undefined} note={reading} at={note} here={at!} redrawn={drawn && { passage: drawn.passage, name: drawn.name }} /> : <Places seat={seat} link={links.get(at!)} all={all} />)}
        {tab === "full" && <FullTab key={at} ids={CHANGED[note ?? ""]?.full ?? []} from={held ? place.from : undefined} steps={steps} onStep={(from, nth) => { showFull(at!, from); reveal(wordsOf(at!, from)[nth]); }} />}
        {graph && <GraphTab label={label} graph={graph} onGo={leave} />}
        {tab === "changes" && <ChangesTab key={at} change={CHANGED[at!]} theirs={theirs} />}
        {tab === "lean" && <LeanTab items={items} symbols={reading ? reading.symbols : undefined} here={at} selected={chosen} onSelect={choose} />}
      </Pane>}
      {alone && !one && <button type="button" className="pane-open" onClick={() => columns(() => setAlone(false))}>{PANE.notes}</button>}
      <Fades />
      {over && <style>{`.blk[data-topic="${over}"]::before { opacity: 1 !important; }`}</style>}
    </div>
  );
}
