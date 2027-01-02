// The card over a word of the glossary or over a changed sentence, after the term card of the Constitution Reader. There is one for the whole
// page. It opens above the word and stays while the pointer is on the word or on the card. Escape closes it. From the keyboard, Enter on a
// word goes to the card's own buttons.
import { useEffect, useLayoutEffect, useRef, useState } from "react";
import { CHANGES, GLOSSARY } from "../copy";
import { goTo } from "../place";
import { kindOf, noteOn, partners, partOf, said } from "./changed";
import { destination } from "./content";
import { openGlossary } from "./Glossary";
import { Html } from "./Html";
import { inside, type Seat } from "./paper";
import { spotNow } from "./spot";
import { termOf } from "./terms";
import { barFoot } from "./useFollow";
import type { Version } from "../types";

const EDGE = 8, GAP = 8, WORD = ".term, .sx";
export type Seats = Record<Version, Map<string, Seat> | undefined>;

/** Goes to a passage from the card, with a way back to the passage that the word is in. */
function leave(el: HTMLElement, to: string, seats: Seats, v: Version): void {
  const from = el.closest<HTMLElement>(".blk")?.id.slice(2) ?? el.closest<HTMLElement>(".pane")?.dataset.at, next = destination(to, v), name = from && seats[v]?.get(from)?.name;
  goTo(next.at, name ? inside(name) : "", spotNow(document.querySelector<HTMLElement>(".paper")!), next.v);
}

export function Tip({ v, seats }: { v: Version; seats: Seats }) {
  const [el, set] = useState<HTMLElement>(), card = useRef<HTMLDivElement>(null), shown = useRef<HTMLElement>(undefined);
  shown.current = el;
  useEffect(() => { el?.setAttribute("aria-describedby", "tip"); return () => el?.removeAttribute("aria-describedby"); }, [el]);
  useEffect(() => {
    let timer = 0, touch = false;
    const word = (t: EventTarget | null) => (t instanceof Element ? t.closest<HTMLElement>(WORD) : null), mine = (t: EventTarget | null) => t instanceof Node && !!card.current?.contains(t);
    const later = (next: HTMLElement | undefined, wait: number) => { clearTimeout(timer); timer = window.setTimeout(() => set(next), wait); };
    const over = (e: PointerEvent) => {
      if (e.pointerType === "touch") return;
      const w = word(e.target);
      // A pointer that only crosses the text opens nothing.
      if (w) later(w, card.current ? 90 : w.classList.contains("sx") ? 220 : 110); else if (mine(e.target)) clearTimeout(timer);
    };
    const out = (e: PointerEvent) => { if (e.pointerType !== "touch" && (word(e.target) || mine(e.target))) later(undefined, 200); };
    const down = (e: PointerEvent) => { touch = e.pointerType === "touch"; if (touch ? !word(e.target) && !mine(e.target) : !mine(e.target)) later(undefined, 0); };
    // A phone gives a tap beside a small word to that word, but only in the click. The guided tour presses a word without a pointer, and
    // so does a screen reader. A press that followed a link opens nothing.
    const click = (e: MouseEvent) => { if ((touch || e.detail === 0) && !mine(e.target) && !e.defaultPrevented) later(word(e.target) ?? undefined, 0); };
    const focus = (e: FocusEvent) => { const w = word(e.target); if (w?.matches(":focus-visible")) later(w, 0); };
    const blur = (e: FocusEvent) => { if ((word(e.target) || mine(e.target)) && !mine(e.relatedTarget)) later(undefined, 0); };
    const key = (e: KeyboardEvent) => {
      if (e.key === "Escape" && card.current) { e.preventDefault(); e.stopPropagation(); set(undefined); }
      else if (e.key === "Enter" && (e.target as Element).classList?.contains("term") && card.current) { e.preventDefault(); e.stopPropagation(); card.current.querySelector<HTMLElement>("button, a")?.focus({ preventScroll: true }); }
    };
    // A card closes when the page moves under it. What scrolls elsewhere, such as the pane, leaves it open.
    const away = (e: Event) => { if (e.type === "scroll" && e.target instanceof Element && !e.target.contains(shown.current ?? null)) return; if (!mine(e.target)) { clearTimeout(timer); set(undefined); } };
    const on = { pointerover: over, pointerout: out, pointerdown: down, click, focusin: focus, focusout: blur };
    for (const [k, f] of Object.entries(on)) document.addEventListener(k, f as EventListener);
    window.addEventListener("keydown", key, true); window.addEventListener("scroll", away, true); window.addEventListener("popstate", away); window.addEventListener("go", away);
    return () => {
      clearTimeout(timer);
      for (const [k, f] of Object.entries(on)) document.removeEventListener(k, f as EventListener);
      window.removeEventListener("keydown", key, true); window.removeEventListener("scroll", away, true); window.removeEventListener("popstate", away); window.removeEventListener("go", away);
    };
  }, []);
  // All the parts of the sentence are lit, and so are those that say the same in the Changes tab.
  const key = el?.dataset.sx;
  useEffect(() => {
    if (!key) return;
    const all = [key, ...partners(key)].flatMap((k) => [...document.querySelectorAll(`.sx[data-sx="${CSS.escape(k)}"]`)]);
    for (const x of all) x.setAttribute("data-on", "");
    return () => { for (const x of all) x.removeAttribute("data-on"); };
  }, [key]);
  useLayoutEffect(() => {
    const node = card.current;
    if (!node || !el) return;
    // A sentence can have several parts and lines. The card belongs to its first line that is in the window.
    const parts = key ? [...(el.closest(".blk, .pane__body") ?? document).querySelectorAll(`.sx[data-sx="${CSS.escape(key)}"]`)] : [el], top = barFoot() + EDGE;
    const lines = parts.flatMap((x) => [...x.getClientRects()]).filter((r) => r.width), seen = lines.filter((r) => r.bottom > top && r.top < window.innerHeight), box = seen[0] ?? lines[0] ?? el.getBoundingClientRect();
    const foot = Math.max(...(seen.length ? seen : [box]).map((r) => r.bottom)), high = box.top - GAP - node.offsetHeight, low = foot + GAP;
    // In the guided tour the tour's own card is above.
    const y = high >= top && !document.querySelector(".tour-dim") ? high : low + node.offsetHeight <= window.innerHeight - EDGE ? low : Math.max(top, window.innerHeight - node.offsetHeight - EDGE);
    node.style.left = `${Math.round(Math.max(EDGE, Math.min(box.left - 12, window.innerWidth - node.offsetWidth - EDGE)))}px`; node.style.top = `${Math.round(y)}px`;
  });
  if (!el?.isConnected) return null;
  const t = termOf(el.dataset.term), close = () => set(undefined);
  if (t) return (
    <div ref={card} id="tip" className="tip" role="tooltip">
      <p className="tip__label">{t.term}</p>
      <Html as="p" html={t.plain} />
      {t.example && <p className="tip__more"><b>{GLOSSARY.example}</b> <Html as="span" html={t.example} /></p>}
      <p className="tip__foot">
        {t.at && seats.funnel?.has(t.at) && <button type="button" onClick={() => { close(); leave(el, t.at!, seats, v); }}>{GLOSSARY.at(seats.funnel.get(t.at)!.name)}</button>}
        <button type="button" onClick={() => { close(); openGlossary(t.id); }}>{GLOSSARY.all}</button>
      </p>
    </div>
  );
  if (!key) return null;
  const kind = kindOf(key), other: Version = key.startsWith("o") ? "funnel" : "original", to = partners(key).filter((k) => seats[other]?.has(partOf(k).id)), note = noteOn(key);
  return (
    <div ref={card} id="tip" className="tip tip--sx" role="tooltip" data-kind={kind}>
      <p className="tip__label"><i className="swatch" data-kind={kind} />{CHANGES.kind[kind]}</p>
      {!partners(key).length ? <p>{other === "original" ? CHANGES.noneTheirs : CHANGES.noneOurs}</p> : !seats[other] ? <p>{CHANGES.loading}</p> : <>
        <p className="tip__where">{CHANGES.saysIn[other]}</p>
        {to.map((k) => <Html key={k} as="p" className="tip__said" html={said(k, seats[other]!.get(partOf(k).id)!.passage.html)} />)}
      </>}
      {note && <Html as="p" className="tip__more" html={note} />}
      {to.length > 0 && <p className="tip__foot"><button type="button" onClick={() => { close(); const from = el.closest<HTMLElement>(".blk")?.id.slice(2); goTo(partOf(to[0]).id, from ? inside(seats[v]!.get(from)!.name) : "", spotNow(document.querySelector<HTMLElement>(".paper")!), other); }}>{CHANGES.see[other]}</button></p>}
    </div>
  );
}
