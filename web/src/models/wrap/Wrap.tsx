// The wrapped curves of Figure 6, and the strand diagram of an intersection point as in Figure 7(a). React draws the marks once for each width, a
// movement writes their places straight into the SVG, and only a new sentence is drawn by React. All numbers come from model.ts.
import { useCallback, useEffect, useLayoutEffect, useMemo, useRef, useState, type KeyboardEvent, type PointerEvent, type ReactNode } from "react";
import type { Scene } from "../../types";
import { reducedMotion } from "../../theme";
import { capture, It, place, Play, Says, Sub, useBox, usePlay } from "../kit";
import { b, curveU, curveY, cut, dots, EPS, hidden, meets, MOST, RED, shown, solve, strand, turned, wrap, wrapping, type Curve, type Line } from "./model";
import "./wrap.css";

export const Wrap = ({ scene }: { scene: Scene }) => (scene === "points" ? <Points /> : <Turns />);

const px = (v: number) => v.toFixed(2), clamp = (v: number, lo: number, hi: number) => Math.min(hi, Math.max(lo, v)), signed = (k: number) => (k < 0 ? `−${-k}` : `${k}`);
/** The part of the height beyond s = ±1 that is drawn, where the curves have a constant argument. */
const OUT = 1.05;
/** In a wide pane everything is drawn larger, the letters too. */
const scale = (w: number) => Math.min(1.3, Math.max(1, w / 620));

/** A dragged wrapping rests at a whole number of turns when it is this close to one. */
const near = (t: number) => (Math.abs(t - Math.round(t)) < 0.025 ? Math.round(t) : t);

/** The marks that move, by name. */
function useMarks() {
  const all = useRef(new Map<string, Element>()), held = useRef(new Map<string, (el: Element | null) => void>());
  const mark = (name: string) => { let f = held.current.get(name); if (!f) held.current.set(name, (f = (el) => { if (el) all.current.set(name, el); else all.current.delete(name); })); return f; };
  const put = useCallback((name: string, at: Record<string, string | number>) => { const el = all.current.get(name); if (el) for (const a in at) el.setAttribute(a, String(at[a])); }, []);
  return [mark, put] as const;
}

/** A cylinder cut open: `mid` is arg = 0, W is one turn. */
interface Box { left: number; mid: number; W: number; top: number; H: number; x(turns: number): number; y(s: number): number }
const box = (left: number, W: number, top: number, H: number): Box => ({ left, mid: left + W / 2, W, top, H, x: (v) => left + W / 2 + v * W, y: (s) => top + (H / 2) * (1 - s / OUT) });
const draw = (c: Box, lines: Line[]) => lines.map((l) => l.map(([x, s], i) => `${i ? "L" : "M"}${px(c.x(x))} ${px(c.y(s))}`).join("")).join("");

const Name = ({ k, w, x, y, at }: { k: 1 | 2; w?: boolean; x?: number; y?: number; at?: (el: Element | null) => void }) => (
  <text ref={at} className={`wr-T wr-T--${k === 1 ? "one" : "two"}`} x={x} y={y} textAnchor="middle"><tspan className="mo-cal">T</tspan>{w && <tspan className="mo-it wr-low" dy="-7" dx="3">w</tspan>}<tspan className="mo-it wr-low" dy={w ? 11 : 4} dx={w ? -11 : 0}>c</tspan><tspan className="wr-lower" dy="2">{k}</tspan></text>
);
/** The ends, the dashed sides with their arrowheads, and the names of the ends, as in the figures. */
const Cylinder = ({ c, of, level }: { c: Box; of: string; level?: boolean }) => {
  const foot = c.top + c.H, mid = c.y(level ? -0.2 : 0);
  return <g>
    {[0, 1].map((i) => <g key={i}><line className="wr-side" x1={c.left + i * c.W} x2={c.left + i * c.W} y1={c.top} y2={foot} /><path className="wr-same" d={`M${c.left + i * c.W} ${mid - 6}l4.5 9h-9z`} /></g>)}
    {level && <line className="wr-level" x1={c.left} x2={c.left + c.W} y1={c.y(0)} y2={c.y(0)} />}
    <path className="wr-rim" d={`M${c.left} ${c.top}h${c.W}M${c.left} ${foot}h${c.W}`} />
    <text className="wr-end" x={c.left - 6} y={c.top + 5} textAnchor="end"><tspan className="mo-it">{of}</tspan> = ∞</text>
    {level && <text className="wr-end" x={c.left - 6} y={c.y(0) + 5} textAnchor="end">|<tspan className="mo-it">{of}</tspan>| = 1</text>}
    <text className="wr-end" x={c.left - 6} y={foot + 5} textAnchor="end"><tspan className="mo-it">{of}</tspan> = 0</text>
  </g>;
};
const Stop = ({ c }: { c: Box }) => <><rect className="wr-stop" x={c.x(-EPS - 0.09)} y={c.top - 3.5} width={0.09 * c.W} height={7} /><text className="wr-stopname" x={c.x(-EPS - 0.03)} y={c.top - 9} textAnchor="end">stop</text></>;
/** The number of a point stands where the curve, which falls to the right, is not. */
const beside = (k: number): { dx: number; dy: number; anchor: "start" | "end" } => (k >= 0 ? { dx: -9, dy: 17, anchor: "end" } : { dx: 9, dy: -7, anchor: "start" });

// ---------------------------------------------------------------------------------------------------------------- Figure 6
const YS = [-2, -1, 0, 1, 2], US = [0, -1, -2], SLIDE = 44;

function Turns() {
  const [root, { w: wide, tall }] = useBox<HTMLElement>(), [mark, put] = useMarks(), now = useRef(1), [said, say] = useState(1);
  const g = useMemo(() => {
    if (!wide) return undefined;
    const f = scale(wide), w = wide / f, names = 50, W = (w - 2 * names - 18) / 2, H = Math.round(clamp(Math.min(0.5 * w, tall * 0.29), 196, 256)), top = 29;
    return { f, w, high: top + H + 26, y: box(names, W, top, H), u: box(2 * names + 8 + W, W, top, H), slide: (wide - 104) / f };
  }, [wide, tall]);
  const along = (t: number) => 12 + (t / MOST) * (g!.slide - 62);

  const show = useCallback((t: number) => {
    if (!g) return;
    now.current = t;
    const ends = wrap(turned(t));
    for (const [name, c, f, all] of [["y", g.y, curveY(t), YS], ["u", g.u, curveU(t), US]] as const) {
      // With no wrapping the two curves coincide. The brown one is then wider, so that both are seen.
      put(name, { d: draw(c, cut(f, -OUT, OUT)), style: `stroke-width:${px(2 + 4 * Math.max(0, 1 - t / 0.06))}px` });
      put(`${name}name`, { x: px(clamp(c.x(ends), c.left + 8, c.left + c.W - 8)) }); put(`${name}low`, { cx: px(c.x(ends)) }); put(`${name}high`, { cx: px(c.x(wrap(-f(1)))) });
      const on = t > 0 ? meets(f) : [];
      for (const k of all) { const p = on.find((q) => q.turns === k); put(`${name}${k}`, p ? { transform: `translate(${px(c.mid)} ${px(c.y(p.s))})`, opacity: 1 } : { opacity: 0 }); }
    }
    const x = 12 + (t / MOST) * (g.slide - 62);
    put("knob", { transform: `translate(${px(x)} 15)`, "aria-valuenow": t.toFixed(2), "aria-valuetext": spoken(t) }); put("done", { x2: px(x) });
    say(shown(t));
  }, [g, put]);
  useLayoutEffect(() => show(now.current), [show]);

  const from = useRef(1), stops = () => [from.current, 0, 1, 2, from.current];
  const { playing, play, stop } = usePlay([1300, 2600, 2600, 1700], (leg, u) => { const s = stops(); show(s[leg] + u * (s[leg + 1] - s[leg])); });
  const start = () => { if (!playing) from.current = now.current; play(); };

  const held = useRef<{ x: number; end: number; way: number } | undefined>(undefined);
  const down = (e: PointerEvent<SVGSVGElement>) => {
    if (e.button || !g) return;
    const [x, y] = place(e);
    stop(); capture(e); e.preventDefault();
    // The upper end of the y-curve moves to the left, all others to the right.
    held.current = { x, end: turned(now.current), way: x < g.y.left + g.y.W + 4 && y < g.y.y(0) ? -1 : 1 };
  };
  const drag = (e: PointerEvent<SVGSVGElement>) => { const h = held.current; if (h && g) show(near(wrapping(clamp(h.end + (h.way * (place(e)[0] - h.x)) / g.y.W, 0, turned(MOST))))); };
  const drop = () => { held.current = undefined; };

  const grip = useRef<number | undefined>(undefined);
  const slide = (e: PointerEvent<SVGSVGElement>) => { if (grip.current !== undefined && g) { const t = clamp(((place(e)[0] - grip.current - 12) / (g.slide - 62)) * MOST, 0, MOST); show(near(t)); } };
  const grasp = (e: PointerEvent<SVGSVGElement>) => { if (e.button || !g) return; stop(); capture(e); const by = place(e)[0] - along(now.current); grip.current = Math.abs(by) < 22 ? by : 0; slide(e); };
  const keys = (e: KeyboardEvent) => {
    const k = e.shiftKey ? 0.25 : 0.05, t = now.current, to = { ArrowRight: t + k, ArrowUp: t + k, ArrowLeft: t - k, ArrowDown: t - k, PageUp: t + 0.5, PageDown: t - 0.5, Home: 0, End: MOST }[e.key];
    if (to === undefined) return;
    e.preventDefault(); e.stopPropagation(); stop(); show(clamp(Math.round(to * 100) / 100, 0, MOST));
  };

  return (
    <figure className="mo" ref={root} data-scene="turns" aria-label="The cylinders of y and u, cut open, with the curve of the first Lagrangian wrapped and that of the second unwrapped">
      {g && <svg className="wr-picture" data-scene="turns" width={g.w * g.f} height={g.high * g.f} viewBox={`0 0 ${g.w} ${g.high}`} onPointerDown={down} onPointerMove={drag} onPointerUp={drop} onPointerCancel={drop} aria-hidden="true">
        <rect width={g.w} height={g.high} fill="transparent" />
        <Cylinder c={g.y} of="y" /><Cylinder c={g.u} of="u" /><Stop c={g.u} />
        {([["y", g.y, YS], ["u", g.u, US]] as const).map(([name, c, all]) => <g key={name}>
          <path ref={mark(name)} className="wr-one" /><line className="wr-two" x1={c.mid} x2={c.mid} y1={c.top} y2={c.top + c.H} />
          <circle ref={mark(`${name}low`)} className="wr-tip" r={5} cy={c.top + c.H} />{name === "y" && <circle ref={mark("yhigh")} className="wr-tip" r={5} cy={c.top} />}
          <Name k={2} x={c.mid} y={c.top - 14} /><Name k={1} w at={mark(`${name}name`)} y={c.top + c.H + 21} />
          {name === "y" && RED.map((a, i) => <g key={a}><path className="wr-red" d={`M${c.x(a) - 4.5} ${c.y(0) - 4.5}l9 9m0 -9l-9 9`} /><text className="wr-redname" x={c.x(a) - (!i && c.W < 130 ? 5 : 0)} y={c.y(0) + (i ? -11 : 21)} textAnchor="middle"><Sub of="a" i={i + 1} /></text></g>)}
          {all.map((k) => { const at = beside(k); return <g key={k} ref={mark(`${name}${k}`)}><circle className="wr-point" r={4.5} /><text x={at.dx} y={at.dy} textAnchor={at.anchor}>{name === "u" ? `(${-k || 0})` : signed(k)}</text></g>; })}
        </g>)}
      </svg>}
      <div className="mo-line">
        {g && <svg className="wr-slide" width={g.slide * g.f} height={SLIDE * g.f} viewBox={`0 0 ${g.slide} ${SLIDE}`} onPointerDown={grasp} onPointerMove={slide} onPointerUp={() => { grip.current = undefined; }} onPointerCancel={() => { grip.current = undefined; }}>
          <rect width={g.slide} height={SLIDE} fill="transparent" />
          <line className="wr-track" x1={along(0)} x2={along(MOST)} y1={15} y2={15} /><line ref={mark("done")} className="wr-done" x1={along(0)} y1={15} y2={15} />
          {[0, 1, 2].map((n) => <g key={n}><line className="wr-tick" x1={along(n)} x2={along(n)} y1={20} y2={25} /><text className="wr-count" x={along(n) - (n === 2 ? 4 : 0)} y={40} textAnchor={n === 2 ? "start" : "middle"}>{n === 2 ? "2 turns" : n}</text></g>)}
          <g ref={mark("knob")} className="mo-knob wr-knob" role="slider" tabIndex={0} aria-label="Wrapping of the first Lagrangian, in full turns" aria-valuemin={0} aria-valuemax={MOST} onKeyDown={keys}><circle className="mo-reach" r={13} /><circle className="mo-ring" r={8} /></g>
        </svg>}
        <Play playing={playing} onClick={start} />
      </div>
      {/* A screen reader hears the same from the slider. */}<Says quiet lines={wide < 430 ? 3 : 2}>{counted(said)}</Says>
    </figure>
  );
}
const C = ({ i }: { i: number }) => <><It>c</It><sub>{i}</sub></>;
const Same = () => <span style={{ whiteSpace: "nowrap" }}><C i={1} /> = <C i={2} /></span>;
const tally = (t: number) => (t > 0 ? [meets(curveY(t)).length, meets(curveU(t)).length] : [0, 0]), points = (n: number) => `${n} point${n === 1 ? "" : "s"}`;
const turnsOf = (t: number) => (t === 1 ? "one full turn" : t === 2 ? "two full turns" : `${t} turns`);
const spoken = (t: number): string => { const [y, u] = tally(t); return t ? `${t.toFixed(2)} turns: ${points(y)} in the cylinder of y and ${u} in the cylinder of u` : "no wrapping: the two curves coincide"; };
function counted(t: number): ReactNode {
  if (!t) return <>With <Same /> and no wrapping, the brown and the blue curve coincide in both cylinders.</>;
  const [y, u] = tally(t), K = (y - 1) / 2;
  return <>With <Same />, {turnsOf(t)} and a small angle give {points(y)} in the cylinder of <It>y</It> (<Nb>{K ? <>|<It>k</It>| ≤ {K}</> : <><It>k</It> = 0</>}</Nb>) and {u} in that of <It>u</It> (<Nb>{K ? <>0 ≤ <It>n</It> ≤ {u - 1}</> : <><It>n</It> = 0</>}</Nb>).</>;
}
const Nb = ({ children }: { children: ReactNode }) => <span style={{ whiteSpace: "nowrap" }}>{children}</span>;

// ------------------------------------------------------------------------------------------------------------- Figure 7(a)
type Pair = readonly [k: number, n: number];
const FY = curveY(MOST), FU = curveU(MOST), KS = meets(FY), NS = meets(FU).map((p) => ({ turns: 0 - p.turns, s: p.s })), FIRST: Pair = [-1, 2], TOUR: Pair[] = [[1, 2], [1, 0], [0, 1], [-2, 1]];
const smooth = (u: number) => u * u * (3 - 2 * u), same = (p: Pair, q: Pair) => p[0] === q[0] && p[1] === q[1], LEAN = 0.28;
/** An arrowhead at a point, pointing along a direction on the page. */
const head = (x: number, y: number, dx: number, dy: number) => `translate(${px(x)} ${px(y)}) rotate(${px((Math.atan2(dy, dx) * 180) / Math.PI)})`;

function Points() {
  const [root, { w: wide, tall }] = useBox<HTMLElement>(), [mark, put] = useMarks(), now = useRef<Pair>(FIRST), [to, setTo] = useState<Pair>(FIRST), goal = useRef<Pair>(FIRST), halt = useRef(() => {}), [used, use] = useState(false);
  const g = useMemo(() => {
    if (!wide) return undefined;
    const f = scale(wide), w = wide / f, R = Math.round(clamp(w * 0.092, 27, 50)), names = w < 400 ? 46 : 50, gap = Math.round(clamp(w * 0.05 - 14, 1, 20)), W = (w - 2 * R - 4 - 2 * names - 2 * gap) / 2;
    const H = Math.round(clamp(Math.min(0.56 * w, tall * 0.32), 226, 280)), top = 26, left = 2 * R + 4 + gap + names, tallness = H * 0.62;
    return { f, w, R, high: top + H + 26, y: box(left, W, top, H), u: box(left + W + gap + names, W, top, H), rx: (x: number) => R + 2 + R * Math.sin(2 * Math.PI * x), ry: (x: number, h: number) => top + H / 2 + tallness / 2 - h * tallness + LEAN * R * Math.cos(2 * Math.PI * x) };
  }, [wide, tall]);

  const show = useCallback((at: Pair) => {
    now.current = at;
    if (!g) return;
    const [k, n] = at;
    for (const [name, c, f, v] of [["y", g.y, FY, k], ["u", g.u, FU, -n]] as const) {
      const s = solve(f, v) ?? 0, far = Math.abs(v), sign = Math.sign(v), off = Math.abs(v - Math.round(v));
      // Between two intersection points the brown curve has left the blue line, so no path returns along it.
      put(`${name}one`, { d: far < 0.01 ? "" : draw(c, cut(f, 0, s)) });
      put(`${name}two`, { y1: px(c.y(0)), y2: px(c.y(s)), opacity: far < 0.01 ? 0 : clamp(1.5 - 6 * off, 0, 1) });
      put(`${name}mark`, { transform: `translate(${px(c.x(wrap(-v)))} ${px(c.y(s))})` });
      // Arrowheads: one on each turn of the brown path, away from c, and one on the blue path, back to it.
      [0.3, 1.3].forEach((q, i) => {
        const a = solve(f, sign * q) ?? 0, d = 0.004 * sign, go = [(f(a) - f(a + d)) * c.W, c.y(a + d) - c.y(a)];
        put(`${name}head${i}`, { opacity: clamp((far - q - 0.25) * 5, 0, 1), ...(sign && { transform: head(c.x(wrap(-sign * q)), c.y(a), go[0], go[1]) }) });
      });
      const back = (s + (far > 1 ? solve(f, sign * (far - 1)) ?? 0 : 0)) / 2;
      put(`${name}back`, { opacity: far < 0.7 ? 0 : clamp(1.5 - 6 * off, 0, 1), transform: head(c.mid, c.y(back), 0, sign) });
    }
    const path = (back: boolean) => strand(k).filter((p) => p.back === back).map((p) => p.line.map(([x, h], i) => `${i ? "L" : "M"}${px(g.rx(x))} ${px(g.ry(x, h))}`).join("")).join("");
    put("front", { d: path(false) }); put("behind", { d: path(true) });
    dots(n).forEach((d, j) => put(`dot${j}`, { cx: px(g.rx(-k * d.h)), cy: px(g.ry(-k * d.h, d.h)), opacity: d.seen, "data-back": String(hidden(k * d.h)) }));
  }, [g, put]);
  useLayoutEffect(() => show(now.current), [show]);
  useEffect(() => () => halt.current(), []);
  // A finger on a mark drags it. The browser takes touch-action only from the whole SVG, so the page is kept from scrolling here.
  useEffect(() => {
    const el = root.current!, hold = (e: TouchEvent) => { if ((e.target as Element).closest(".wr-mark")) e.preventDefault(); };
    el.addEventListener("touchstart", hold, { passive: false });
    return () => el.removeEventListener("touchstart", hold);
  }, [root]);

  const from = useRef<Pair>(FIRST), stops = useRef<Pair[]>([]), tour = TOUR.filter((p) => !same(p, to));
  const choose = (p: Pair) => { if (!same(goal.current, p)) { goal.current = p; setTo(p); } };
  const { playing, play, stop } = usePlay([...tour, 0].map(() => 2600), (leg, u) => {
    const a = stops.current[leg], z = stops.current[leg + 1], v = smooth(Math.min(1, u / 0.75));
    show([a[0] + v * (z[0] - a[0]), a[1] + v * (z[1] - a[1])]); if (v > 0.6) choose(z);
  });
  /** The marks move along the brown curves to the chosen pair. A new choice on the way changes only where they go. */
  const go = (p: Pair) => {
    stop(); choose(p); halt.current();
    if (reducedMotion()) return show(p);
    let last = performance.now(), id = 0;
    const near = (v: number, z: number, dt: number) => { const d = z - v, by = Math.min(5, Math.max(0.6, 8 * Math.abs(d))) * dt; return Math.abs(d) <= by ? z : v + Math.sign(d) * by; };
    const run = (t: number) => { const dt = clamp((t - last) / 1000, 0, 0.05), [k, n] = now.current; last = t; show([near(k, p[0], dt), near(n, p[1], dt)]); if (!same(now.current, p)) id = requestAnimationFrame(run); };
    id = requestAnimationFrame(run); halt.current = () => cancelAnimationFrame(id);
  };
  const start = () => { if (playing) return go(goal.current); halt.current(); from.current = goal.current; stops.current = [now.current, ...tour, from.current]; play(); };

  const held = useRef<"y" | "u" | undefined>(undefined), tap = useRef(false), drop = () => { held.current = undefined; tap.current = false; };
  const pick = (e: PointerEvent<SVGSVGElement>) => {
    if (!held.current || !g) return;
    const y = place(e)[1], c = g[held.current], all = held.current === "y" ? KS : NS, best = all.reduce((p, q) => (Math.abs(c.y(q.s) - y) < Math.abs(c.y(p.s) - y) ? q : p)).turns, next: Pair = held.current === "y" ? [best, goal.current[1]] : [goal.current[0], best];
    if (playing || !same(next, goal.current)) { use(true); go(next); }
  };
  const down = (e: PointerEvent<SVGSVGElement>) => {
    if (e.button || !g) return;
    const x = place(e)[0], on = (["y", "u"] as const).find((c) => x > g[c].left - 6 && x < g[c].left + g[c].W + 6);
    if (!on) return;
    held.current = on; e.currentTarget.dataset.pressed = "";
    // A finger beside the mark may be about to scroll the page. Then the browser cancels it, and only a tap chooses.
    if (e.pointerType === "touch" && !(e.target as Element).closest(".wr-mark")) { tap.current = true; return; }
    capture(e); pick(e);
  };
  const moved = (e: PointerEvent<SVGSVGElement>) => { if (!tap.current) pick(e); };
  const up = (e: PointerEvent<SVGSVGElement>) => { if (tap.current) pick(e); drop(); };
  const keys = (on: "y" | "u") => (e: KeyboardEvent) => {
    const up = ({ ArrowUp: 1, ArrowRight: 1, ArrowDown: -1, ArrowLeft: -1, PageUp: 1, PageDown: -1, Home: -9, End: 9 } as Record<string, number>)[e.key];
    if (!up) return;
    e.preventDefault(); e.stopPropagation(); delete (e.currentTarget as SVGGElement).ownerSVGElement!.dataset.pressed;
    const [k, n] = goal.current; use(true); go(on === "y" ? [clamp(k + up, -MOST, MOST), n] : [k, clamp(n - up, 0, MOST)]);
  };

  return (
    <figure className="mo" ref={root} data-scene="points" aria-label="An intersection point in the cylinders of y and u, and its strand diagram on a cylinder">
      {g && <svg className="wr-picture" data-scene="points" data-narrow={g.w < 400 || undefined} width={g.w * g.f} height={g.high * g.f} viewBox={`0 0 ${g.w} ${g.high}`} onPointerDown={down} onPointerMove={moved} onPointerUp={up} onPointerCancel={drop}>
        <Round g={g} mark={mark} /><text x={g.rx(0)} y={g.y.top + g.y.H + 20} textAnchor="middle"><tspan className="mo-it">D</tspan>(<tspan className="mo-it">p</tspan>)</text>
        <Cylinder c={g.y} of="y" level /><Cylinder c={g.u} of="u" level /><Stop c={g.u} />
        {([["y", g.y, FY, KS], ["u", g.u, FU, NS]] as const).map(([name, c, f, all]) => <g key={name}>
          <Still c={c} f={f} />
          <path ref={mark(`${name}one`)} className="wr-one wr-path" /><line ref={mark(`${name}two`)} className="wr-two wr-path" x1={c.mid} x2={c.mid} />
          {all.map((p) => { const at = beside(name === "y" ? p.turns : -p.turns); return <g key={p.turns} transform={`translate(${c.mid} ${px(c.y(p.s))})`}><circle className="wr-point wr-pick" r={4.5} /><text className={p.turns === to[name === "y" ? 0 : 1] ? "wr-chosen" : undefined} x={at.dx} y={at.dy} textAnchor={at.anchor}>{name === "y" ? signed(p.turns) : `(${p.turns})`}</text></g>; })}
          {name === "y" && c.W > 108 && <text x={c.mid + 9} y={c.y(0) - 8}><Sub of="c" i="1" /> = <Sub of="c" i="2" /></text>}
          {["head0", "head1", "back"].map((h) => <path key={h} ref={mark(name + h)} className="wr-head" d="M6 0L-5 -4.5L-2.5 0L-5 4.5Z" />)}
          <Name k={2} x={c.mid} y={c.top - 10} /><Name k={1} w x={c.x(b(MOST))} y={c.top + c.H + 20} />
          <rect className="wr-strip" x={c.left} y={c.top} width={c.W} height={c.H} />
          <g ref={mark(`${name}mark`)} className="mo-knob wr-mark" role="slider" tabIndex={0} aria-orientation="vertical" aria-label={`Intersection point in the cylinder of ${name}`} aria-valuemin={-MOST} aria-valuemax={name === "y" ? MOST : 0} aria-valuenow={name === "y" ? to[0] : -to[1] || 0} aria-valuetext={name === "y" ? `k = ${to[0]}: the strand ${turning(to[0])}` : `n = ${to[1]}: the strand ${carrying(to[1])}`} onKeyDown={keys(name)}>
            <circle className="mo-reach" r={11} /><circle className="mo-ring" r={6.5} />
          </g>
        </g>)}
      </svg>}
      <div className="mo-line wr-row"><Says quiet={playing} lines={wide < 430 ? 4 : wide < 600 ? 3 : 2}>(<It>k</It>, <It>n</It>) = ({signed(to[0])}, {to[1]}): the strand {turning(to[0])} and {carrying(to[1])}.{!used && <span className="wr-hint"> Choose another point.</span>}</Says><Play playing={playing} onClick={start} /></div>
    </figure>
  );
}
const turning = (k: number) => (k ? `turns ${Math.abs(k) === 1 ? "once" : "twice"} to the ${k > 0 ? "left" : "right"} round the cylinder` : "does not turn");
const carrying = (n: number) => `carries ${["no dots", "one dot", "two dots"][n]}`;
const Still = ({ c, f }: { c: Box; f: Curve }) => <><path className="wr-one" d={draw(c, cut(f, -OUT, OUT))} /><line className="wr-two" x1={c.mid} x2={c.mid} y1={c.top} y2={c.top + c.H} /></>;

/** The cylinder of the strand diagram in perspective, with c_1 below and c_2 above, both in front. */
function Round({ g, mark }: { g: { R: number; rx(x: number): number; ry(x: number, h: number): number }; mark: (name: string) => (el: Element | null) => void }) {
  const { R } = g, flat = LEAN * R, x = g.rx(0), low = g.ry(0.25, 0), high = g.ry(0.25, 1);
  return <g>
    <path className="wr-hidden" d={`M${x - R} ${low}A${R} ${flat} 0 0 1 ${x + R} ${low}`} />
    <path ref={mark("behind")} className="wr-strand wr-strand--back" />
    <path className="wr-rim" d={`M${x - R} ${high}V${low}A${R} ${flat} 0 0 0 ${x + R} ${low}V${high}M${x - R} ${high}A${R} ${flat} 0 1 0 ${x + R} ${high}A${R} ${flat} 0 1 0 ${x - R} ${high}`} />
    <path ref={mark("front")} className="wr-strand" />
    <line className="wr-bar wr-bar--one" x1={x - 7} x2={x + 7} y1={g.ry(0, 0)} y2={g.ry(0, 0)} /><line className="wr-bar wr-bar--two" x1={x - 7} x2={x + 7} y1={g.ry(0, 1)} y2={g.ry(0, 1)} />
    {[0, 1].map((j) => <circle key={j} ref={mark(`dot${j}`)} className="wr-dot" r={5} />)}
    <text className="wr-T--one" x={x} y={g.ry(0, 0) + 20} textAnchor="middle"><Sub of="c" i="1" /></text><text className="wr-T--two" x={x} y={high - flat - 8} textAnchor="middle"><Sub of="c" i="2" /></text>
  </g>;
}
