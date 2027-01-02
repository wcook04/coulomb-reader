// A point that moves along the boundary or the path of a figure in all its panels at once. It follows the pointer on the drawing, the line
// under it, or plays by itself. The line has the sides in the colours of the drawing and the stops with their numbers.
import { useCallback, useEffect, useLayoutEffect, useRef, useState, type CSSProperties, type RefObject } from "react";
import { createPortal } from "react-dom";
import { LIVE } from "../copy";
import { reducedMotion } from "../theme";
import { Html } from "./Html";
import { at, end, fromLine, line, nearest, rest, row, rows, spot, toLine, trail, within, type Live } from "./live";
import { plain } from "./pieces";

let all: Promise<Record<string, Live>> | undefined;
const ways = () => (all ??= import("virtual:live").then((m) => m.default));
const SPEED = 1150; // milliseconds from one stop to the next

export function Follow({ name, on }: { name: string; /** The drawing. */ on: RefObject<HTMLDivElement | null> }) {
  const [live, set] = useState<Live>();
  useEffect(() => { let here = true; void ways().then((x) => here && set(x[name]), () => undefined); return () => { here = false; }; }, [name]);
  return live && on.current ? <Point live={live} on={on.current} /> : <div className="live__row" aria-hidden="true" />;
}

function Point({ live: l, on }: { live: Live; on: HTMLDivElement }) {
  const time = useRef(0), bar = useRef<HTMLDivElement>(null), marks = useRef<SVGGElement>(null), thumb = useRef<HTMLSpanElement>(null), range = useRef<HTMLInputElement>(null), halt = useRef(0), fade = useRef(0);
  const [shown, show] = useState(false), [playing, setPlaying] = useState(false), [key, setKey] = useState("c1"), cases = rows(l), [now, setRow] = useState(cases[0]), n = end(l), r = rest(l), wide = line(l);
  const draw = useCallback((t: number) => {
    time.current = within(l, t);
    const g = marks.current, x = l.closed || t < n ? toLine(l, t) : wide;
    setKey(at(l, t).key);
    if (range.current) range.current.value = String(x);
    if (thumb.current) thumb.current.style.left = `${(100 * x) / wide}%`;
    if (!g) return;
    l.tracks.forEach((track, i) => {
      const [a, b, line] = ["a", "b", "line"].map((k) => g.querySelector(`[data-${k}="${i}"]`)), p = spot(l, track, t);
      a!.setAttribute("transform", `translate(${p[0].toFixed(1)} ${p[1].toFixed(1)})`); line!.setAttribute("d", trail(l, track, l.closed ? t + n : t));
      if (b) { const q = spot(l, track, t + n / 2); b.setAttribute("transform", `translate(${q[0].toFixed(1)} ${q[1].toFixed(1)})`); }
    });
  }, [l, n, wide]);
  useLayoutEffect(() => draw(time.current), [draw, shown]);
  const stop = useCallback(() => { cancelAnimationFrame(halt.current); clearTimeout(halt.current); halt.current = 0; setPlaying(false); }, []);
  const see = useCallback(() => { clearTimeout(fade.current); show(true); }, []), leave = useCallback((after = 500) => { clearTimeout(fade.current); fade.current = window.setTimeout(() => show(false), after); }, []);
  useEffect(() => () => { stop(); clearTimeout(fade.current); }, [stop]);

  // Words that have found no room beside the line stand in the middle under it.
  useLayoutEffect(() => {
    const el = bar.current!, see = () => { const [a, , c] = el.children as unknown as HTMLElement[]; el.toggleAttribute("data-under", c.offsetTop >= a.offsetTop + a.offsetHeight); }, o = new ResizeObserver(see);
    see(); o.observe(el); return () => o.disconnect();
  }, []);

  // The pointer on the drawing. A finger has to be put on the line itself, so that the page still scrolls.
  useEffect(() => {
    const find = (e: PointerEvent) => {
      const b = on.getBoundingClientRect(), k = l.box[2] / b.width, f = nearest(l, [(e.clientX - b.left) * k, (e.clientY - b.top) * k], time.current);
      return f.far < (e.pointerType === "mouse" ? 12 : 22) * k ? f : undefined;
    };
    const move = (e: PointerEvent) => { if (halt.current || (e.pointerType !== "mouse" && e.type === "pointermove")) return; const f = find(e); if (!f) { if (e.pointerType === "mouse") leave(); return; } see(); setRow(f.row); draw(f.t); };
    const out = () => { if (!halt.current) leave(); };
    on.addEventListener("pointermove", move); on.addEventListener("pointerdown", move); on.addEventListener("pointerleave", out);
    return () => { on.removeEventListener("pointermove", move); on.removeEventListener("pointerdown", move); on.removeEventListener("pointerleave", out); };
  }, [on, l, draw, see, leave]);

  const play = () => {
    if (playing) { stop(); return leave(4000); }
    see(); setPlaying(true);
    // Every row once, from the one that is shown.
    const from = l.closed ? time.current : time.current > n - 0.1 ? 0 : time.current, first = cases.indexOf(now), turns = cases.length, start = performance.now();
    const to = l.closed ? from + n * turns : n * turns, set = (t: number) => { const k = Math.min(turns - 1, Math.floor((l.closed ? t - from : t) / n)); setRow(cases[(first + k) % turns]); draw(l.closed ? t : t - k * n); };
    const done = () => { stop(); leave(2500); };
    if (reducedMotion()) {
      const step = (k: number) => { const t = Math.floor(from) + k; if (t > to) return done(); set(Math.min(to, t + r / 2)); halt.current = window.setTimeout(step, 1400, k + 1); };
      return step(0);
    }
    const frame = (ms: number) => { const t = from + Math.max(0, ms - start) / SPEED; if (t >= to) { set(to); return done(); } set(t); halt.current = requestAnimationFrame(frame); };
    halt.current = requestAnimationFrame(frame);
  };
  const i = Number(key.slice(1)) - 1, here = key[0] === "c" ? l.stops[i].say : l.sides[i].say, role = key[0] === "s" ? l.sides[i].role : "ink";
  const size = 4.2, says = [...new Set([l.name, ...l.stops.map((s) => s.say), ...l.sides.map((s) => s.say)])];
  return (
    <>
      {createPortal(
        <svg className="live__marks" viewBox={l.box.join(" ")} aria-hidden="true" data-on={shown || undefined}>
          <g ref={marks}>
            {l.tracks.map((t, k) => <path key={k} data-line={k} className="live__trail" data-off={row(t) !== now || undefined} />)}
            {l.sheets === 2 && l.tracks.map((t, k) => <g key={k} data-b={k} className="live__other" data-off={row(t) !== now || undefined}><circle r={size - 0.6} /></g>)}
            {l.tracks.map((t, k) => <g key={k} data-a={k} className="live__point" data-off={row(t) !== now || undefined} style={{ "--side": `var(--fig-${role})` } as CSSProperties}><circle r={size + 4.5} className="live__halo" /><circle r={size} /></g>)}
          </g>
        </svg>, on)}
      <div ref={bar} className="live__row" onClick={(e) => e.stopPropagation()}>
        <button type="button" className="live__play" data-playing={playing || undefined} aria-label={playing ? LIVE.stop : LIVE.play(plain(l.name))} title={playing ? LIVE.stop : LIVE.play(plain(l.name))} onClick={play}><svg width="11" height="12" viewBox="0 0 11 12" aria-hidden="true">{playing ? <path d="M1 1h9v10H1z" /> : <path d="M1 0.5v11L10.5 6z" />}</svg></button>
        <div className="live__line" data-open={!l.closed || undefined}>
          {l.sides.map((s, k) => <span key={k} className="live__side" style={{ left: `${(100 * k) / wide}%`, width: `${100 / wide}%`, "--side": `var(--fig-${s.role})` } as CSSProperties} />)}
          {[...l.stops, ...(l.closed ? [l.stops[0]] : [])].map((s, k) => <span key={k} className="live__stop" data-plain={!s.n || undefined} data-here={(shown && key[0] === "c" && k % l.stops.length === i) || undefined} style={{ left: `${(100 * k) / wide}%` }}><Html as="span" html={s.n} /></span>)}
          <span ref={thumb} className="live__thumb" data-on={(shown && key[0] === "s") || undefined} style={{ "--side": `var(--fig-${role})` } as CSSProperties} />
          <input ref={range} type="range" min={0} max={wide} step={0.02} defaultValue={0} aria-label={LIVE.place(plain(l.name))} aria-valuetext={plain(here)}
            onChange={(e) => { stop(); see(); const x = Number(e.target.value); draw(x >= wide ? n - (l.closed ? 0.001 : 0) : fromLine(l, x)); }} onFocus={see} onBlur={() => leave()} onPointerDown={see} onPointerUp={() => leave(4000)}
            onKeyDown={(e) => e.stopPropagation()} />
        </div>
        {/* All the texts lie in one place, so that it is as high as the longest and the page keeps its height. */}
        <div className="live__says">
          {says.map((x) => <Html key={x} as="p" html={x} className={x === (shown ? here : l.name) ? undefined : "live__unsaid"} />)}
        </div>
      </div>
    </>
  );
}
