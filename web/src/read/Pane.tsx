// The pane beside the text. It is about one passage: the one that the reader holds, or the one on the reading line. In a narrow window
// it is a sheet over the lower part, and there only while a passage is held. After the pane of the Frontier Essay Reader.
import { useEffect, useLayoutEffect, useRef, type MouseEvent, type PointerEvent, type ReactNode, type RefObject } from "react";
import { PANE } from "../copy";
import { read, show } from "../place";
import type { Tab } from "../types";
import { inside } from "./paper";
import { forget, leave, leftAt } from "./NoteTab";
import { topicName, type TopicId } from "./topics";

export interface PaneProps {
  /** The lit passage. */ at: string; /** The name of its place, such as “Theorem 3.11”. */ name: string; topic?: TopicId;
  /** The tabs that have something for it, the one that is shown, and what is in that. */ tabs: Tab[]; tab: Tab; children: ReactNode;
  held: boolean; /** The held passage has left the window. */ away?: "above" | "below"; one: boolean;
  /** A link in the pane to a place in the paper. */ onGo(at: string): void; onAuto(): void; onManual(): void; onReturn(): void; onClose(): void;
}
export function Pane({ at, name, topic, tabs, tab, children, held, away, one, onGo, onAuto, onManual, onReturn, onClose }: PaneProps) {
  const box = useRef<HTMLElement>(null), body = useRef<HTMLDivElement>(null);
  // Another passage or another tab starts at the top, except after a way back.
  useLayoutEffect(() => {
    const was = tab === "note" ? leftAt(at) : undefined;
    body.current!.scrollTop = was?.top ?? 0;
    if (!was) return;
    const used = setTimeout(forget);
    return () => clearTimeout(used);
  }, [at, tab]);
  const keys = (e: React.KeyboardEvent) => {
    const i = tabs.indexOf(tab), to = { ArrowRight: tabs[(i + 1) % tabs.length], ArrowLeft: tabs[(i - 1 + tabs.length) % tabs.length], Home: tabs[0], End: tabs.at(-1) }[e.key];
    if (!to) return;
    e.preventDefault(); show(to);
    box.current!.querySelector<HTMLElement>(`#tab-${to}`)?.focus({ preventScroll: true });
  };
  const follow = (e: MouseEvent) => {
    const link = (e.target as HTMLElement).closest<HTMLAnchorElement>("a[href^='#/']"), to = link && read(link.getAttribute("href")!).at;
    if (!to || e.defaultPrevented || e.metaKey || e.ctrlKey || e.shiftKey || e.button) return;
    e.preventDefault(); leave(at, body.current!); onGo(to);
  };
  // The sheet follows the finger down, and closes when it has gone far or fast enough.
  const drag = useRef<{ y: number; t: number; on?: boolean } | null>(null);
  const start = (e: PointerEvent) => { drag.current = { y: e.clientY, t: e.timeStamp }; };
  const move = (e: PointerEvent) => {
    const d = drag.current;
    if (!d || (!d.on && e.clientY - d.y < 8)) return;
    if (!d.on) { d.on = true; box.current!.setPointerCapture(e.pointerId); }
    box.current!.style.translate = `0 ${Math.max(0, e.clientY - d.y)}px`;
  };
  const end = (e: PointerEvent) => {
    const d = drag.current; drag.current = null;
    if (!d?.on) return;
    const far = e.clientY - d.y, fast = far / Math.max(1, e.timeStamp - d.t);
    box.current!.style.translate = "";
    if (e.type === "pointerup" && (far > 90 || (far > 24 && fast > 0.5))) onClose();
  };
  return (
    <aside ref={box} className="pane" aria-label={PANE.label} data-at={at} data-topic={topic} data-tab={tab} onPointerMove={one ? move : undefined} onPointerUp={one ? end : undefined} onPointerCancel={one ? end : undefined}>
      <div className="pane__top" onPointerDown={one ? start : undefined}>
        <div className="tabs" role="tablist" aria-label={PANE.tabs} onKeyDown={keys}>
          {tabs.map((t, i) => <button key={t} type="button" role="tab" id={`tab-${t}`} className="tabs__tab" aria-controls="notes" aria-selected={t === tab} aria-keyshortcuts={String(i + 1)} tabIndex={t === tab ? 0 : -1} onClick={() => show(t)}>{PANE.short[t] ? <><span className="tabs__long">{PANE.tab[t]}</span><span className="tabs__short" aria-label={PANE.tab[t]}>{PANE.short[t]}</span></> : PANE.tab[t]}</button>)}
        </div>
        <button type="button" className="pane__close" aria-label={PANE.close} title={PANE.close} onClick={onClose}><svg viewBox="0 0 12 12" width="13" height="13" aria-hidden="true"><path d="M2 2l8 8M10 2l-8 8" fill="none" stroke="currentColor" strokeWidth="1.5" strokeLinecap="round" /></svg></button>
      </div>
      <div ref={body} className="pane__body" id="notes" role="tabpanel" aria-labelledby={`tab-${tab}`} tabIndex={-1} onClick={follow}>{children}</div>
      <div className="pane__bar">
        <button type="button" className="pane__place" title={PANE.back(inside(name))} onClick={onReturn}><span>{unbroken(name)}{away && <svg className="pane__away" viewBox="0 0 12 12" width="12" height="12" aria-hidden="true"><path d={away === "above" ? "M6 10.5v-9M2.5 5 6 1.5 9.5 5" : "M6 1.5v9M2.5 7 6 10.5 9.5 7"} fill="none" stroke="currentColor" strokeWidth="1.5" strokeLinecap="round" strokeLinejoin="round" /></svg>}</span>{topic && <span className="pane__topic">{topicName(topic)}</span>}</button>
        <div className="mode-switch" role="group" aria-label={PANE.mode}>
          <button type="button" className="mode-switch__side" aria-pressed={!held} title={PANE.autoTip} aria-keyshortcuts={held ? "Escape" : undefined} onClick={held ? onAuto : undefined}>{PANE.auto}</button>
          <button type="button" className="mode-switch__side" aria-pressed={held} title={PANE.manualTip} onClick={held ? undefined : onManual}>{PANE.manual}</button>
        </div>
      </div>
      {!one && <Level pane={box} at={at} />}
    </aside>
  );
}

/** The count of a proof step, “9 of 22”, stays on one line. */
const unbroken = (name: string) => name.replace(/(\d+) of (\d+)$/, "$1\u00a0of\u00a0$2");

/** A short mark on the edge of the pane at the height of the passage, so that the eye finds the one from the other. */
function Level({ pane, at }: { pane: RefObject<HTMLElement | null>; at: string }) {
  const mark = useRef<HTMLSpanElement>(null);
  useEffect(() => {
    const line = mark.current!, el = document.getElementById(`p-${at}`);
    if (!el) return;
    let asked = 0;
    const place = () => {
      asked = 0;
      const a = el.getBoundingClientRect(), b = pane.current!.getBoundingClientRect(), from = Math.max(a.top, b.top), to = Math.min(a.bottom, b.bottom);
      line.hidden = to - from < 4;
      line.style.top = `${from - b.top}px`; line.style.height = `${Math.max(0, to - from)}px`;
    };
    const ask = () => { asked ||= requestAnimationFrame(place); };
    const sizes = new ResizeObserver(ask);
    sizes.observe(el); sizes.observe(document.querySelector(".paper")!);
    window.addEventListener("scroll", ask, { passive: true }); window.addEventListener("resize", ask);
    place();
    return () => { cancelAnimationFrame(asked); sizes.disconnect(); window.removeEventListener("scroll", ask); window.removeEventListener("resize", ask); };
  }, [pane, at]);
  return <span ref={mark} className="pane__level" aria-hidden="true" hidden />;
}
