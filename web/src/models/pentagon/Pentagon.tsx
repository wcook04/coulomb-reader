// Figure 12 as one picture: on the left the pentagon with its six regions and one point in it, on the right the image of the disk for this
// point. Both are moved by hand. React draws the marks once for each width; a movement writes their places straight into the SVG (`draw`),
// and only the sentence is drawn by React. The mathematics, with the one choice that is made, is in model.ts.
import { useCallback, useEffect, useLayoutEffect, useMemo, useRef, useState, type KeyboardEvent, type PointerEvent, type ReactNode } from "react";
import type { Scene } from "../../types";
import { reducedMotion } from "../../theme";
import { arrows, capture, place, Play, Says, Sub, useBox, usePlay } from "../kit";
import { CORNERS, depth, ENDS, ends, IMAGE, mapAt, marks, NODES, PENTAGON, pointOf, REGIONS, sentence, settle, SIDES, slits, SPLIT, splits, spoken, START, take, TOUR, track, TRIANGLE, nearest, type Line, type Pair, type Pt, type Region, type State, type Track } from "./model";
import "./pentagon.css";

const px = (x: number) => x.toFixed(2), PAIRS = Object.keys(SPLIT) as Pair[], REGION = [1, 2, 3, 4, 5, 6] as Region[], LAG = ["", "one", "two", "three"];
type Name = "point" | "y" | "m0" | "m1";

/** Sizes in the units of the SVG, which are pixels times f: in a wide pane everything is drawn larger, the letters too. */
function layout(wide: number, tall: number) {
  const f = Math.min(1.2, Math.max(1, wide / 560)), w = wide / f, top = 14, foot = 24, side = 17, edge = 13;
  const u = Math.min(0.225 * w, (Math.max(250, Math.min(0.4 * tall, 350)) / f - top - foot) / 2.086), H = top + foot + 2.086 * u, v = Math.min((w - 1.7 * u - 2 * side - 2 * edge - 10) / 6.6, 58, (H - 26) / 5.7);
  // What is left of the width stands between the two pictures and beside them.
  const free = w - 1.7 * u - 2 * side - 6.6 * v - 2 * edge, left = edge + free / 4, right = w - side - 1.7 * u - free / 4, up = (H - 5.7 * v) / 2;
  return { f, w, H, u, v, mid: left + 6.6 * v + (right - left - 6.6 * v) / 2, P: ([x, h]: Pt): Pt => [left + (x + 3.3) * v, up - h * v], I: ([x, h]: Pt): Pt => [right + x * u, top + (2.38 - h) * u], back: ([x, y]: Pt): Pt => [(x - left) / v - 3.3, (up - y) / v], image: ([x, y]: Pt): Pt => [(x - right) / u, 2.38 - (y - top) / u] };
}
type Layout = ReturnType<typeof layout>;
/** The last pixels before a side of the pentagon belong to the side, so that it is easily reached: away from the centre everything is a little
 *  larger for the pointer than it is drawn. The point stays within 5 px of the pointer. */
const CENTRE: Pt = [0, -2.7], wider = (p: Pt, v: number, back = false): Pt => { const by = 1 + 5 / (3.3 * v), k = back ? 1 / by : by; return [CENTRE[0] + k * (p[0] - CENTRE[0]), CENTRE[1] + k * (p[1] - CENTRE[1])]; };
const path = (pts: readonly Pt[], at: (p: Pt) => Pt) => `M${pts.map((p) => at(p).map(px).join(" ")).join("L")}Z`;
const between = ([a, b]: readonly [Pt, Pt], at: (p: Pt) => Pt) => { const [x1, y1] = at(a), [x2, y2] = at(b); return { x1: px(x1), y1: px(y1), x2: px(x2), y2: px(y2) }; };
/** The small triangle and the image with the lines that the turning points move on, which go on beyond the corners 1 and 6. */
const WAYS: [Line, Pt, Pt][] = [[1, NODES.L, CORNERS[1]], [1, CORNERS[6], NODES.R], [2, CORNERS[1], NODES.Q], [3, CORNERS[6], NODES.P]];
const EDGES: [Line, Pt, Pt][] = [[1, CORNERS[3], CORNERS[4]], [1, CORNERS[6], CORNERS[1]], [2, CORNERS[4], CORNERS[5]], [2, CORNERS[1], CORNERS[2]], [3, CORNERS[2], CORNERS[3]], [3, CORNERS[5], CORNERS[6]]];
const TAGS: Record<1 | 2 | 3 | 4 | 5 | 6, Pt> = { 1: [-15, 15], 2: [0, 18], 3: [11, 5], 4: [-11, 5], 5: [-11, 5], 6: [1, -15] };

export function Pentagon({ scene }: { scene: Scene }) {
  const [root, { w, tall }] = useBox<HTMLElement>(), g = useMemo(() => (w ? layout(w, tall) : undefined), [w, tall]);
  const now = useRef<State>(mapAt(START)), els = useRef(new Map<string, Element>()), from = useRef<Pt>(START), [says, setSays] = useState(() => sentence(mapAt(START)));
  const mark = (name: string) => (el: Element | null) => { if (el) els.current.set(name, el); else els.current.delete(name); };

  /** Everything that moves, put where the map is now. */
  const draw = useCallback(() => {
    if (!g) return;
    const s = now.current, at = marks(s), cut = splits(s), node = ends(s), words = sentence(s), aloud = spoken(words), dot = g.P(pointOf(s)), one = s.k === 1;
    const put = (name: string, to: Record<string, string | number>) => { const el = els.current.get(name); if (el) for (const a in to) el.setAttribute(a, String(to[a])); };
    const on = (name: string, is: boolean) => els.current.get(name)?.classList.toggle("is-on", is);
    put("point", { transform: `translate(${px(dot[0])} ${px(dot[1])})`, "aria-valuenow": s.k, "aria-valuetext": aloud });
    REGION.forEach((k) => {
      on(`region${k}`, k === s.k);
      const [x, y] = g.P(REGIONS[k].name); put(`number${k}`, { opacity: Math.max(0, Math.min(1, (Math.hypot(x - dot[0], y - 5 - dot[1]) - 13) / 5)) });
    });
    PAIRS.forEach((p) => { on(`side${p}`, cut.includes(p)); on(`piece${p}`, cut.includes(p)); });
    for (const e in ENDS) on(`end${e}`, cut.length === 2 && Math.hypot(...g.P(ENDS[e as keyof typeof ENDS]).map((c, i) => c - dot[i])) < 0.01);
    const thick = slits(s);
    // Where a turning point nearly covers the node, only the square of the node is drawn.
    const [m, n] = at.map(g.I), together = Math.hypot(m[0] - n[0], m[1] - n[1]) < 6;
    [0, 1].forEach((j) => { const t = thick[j]; put(`slit${j}`, t ? { ...between([t[1], t[2]], g.I), class: `pg-slit s-lag${LAG[t[0]]}` } : { x1: 0, x2: 0, y1: 0, y2: 0, class: "pg-none" }); });
    (["y", "m0", "m1"] as const).forEach((name) => {
      const i = name === "m1" ? 1 : 0, [x, y] = g.I(at[i]), el = els.current.get(name) as SVGGElement | undefined, off = (name === "y") !== one;
      put(name, { transform: `translate(${px(x)} ${px(y)})`, tabindex: off ? -1 : 0, "aria-hidden": String(off), "aria-valuenow": Math.round(100 * at[i][1]), "aria-valuetext": aloud });
      el?.classList.toggle("is-off", off); el?.classList.toggle("is-node", !!node[i]); el?.classList.toggle("is-under", together && !node[i] && node.some(Boolean));
    });
    // The name of y_0 stands to the left of the line of (12), at the height of y_0, and below the number 1.
    const y = g.I(at[0])[1]; put("name", { transform: `translate(${px(g.I(CORNERS[1])[0] - 15)} ${px(Math.min(g.I([0, 0.86])[1], Math.max(g.I(CORNERS[1])[1] + 33, y + 5)))})` });
    on("name", one);
    setSays(words);
  }, [g]);
  useLayoutEffect(draw, [draw]);

  const set = useCallback((s: State) => { now.current = s; draw(); }, [draw]);
  const stops = (i: number) => (i < 0 || i === TOUR.length - 1 ? from.current : TOUR[i]);
  const { playing, play, stop } = usePlay(TOUR.map(() => 1750), (leg, t) => { const a = stops(leg - 1), b = stops(leg); set(mapAt([a[0] + t * (b[0] - a[0]), a[1] + t * (b[1] - a[1])])); });
  const start = () => { drop(); if (!playing) from.current = pointOf(now.current); play(); };

  // What is held: the point of the pentagon, or a mark of the image. `by` leads from the pointer to it, so that it does not jump to the pointer.
  // After a press elsewhere in the pentagon `by` shrinks to nothing within a moment, so the point comes to the pointer.
  const held = useRef<{ name: Name; by: Pt; at: Pt; first: Pt; way?: Track; came?: number } | undefined>(undefined), glide = useRef(0), touched = useRef(false);
  useEffect(() => () => cancelAnimationFrame(glide.current), []);
  // A finger on a mark moves the mark. `touch-action` on a part of an SVG does not keep the browser from moving the page, this does: the
  // press has come as a pointer event before, so it is known here whether a mark is held.
  useEffect(() => {
    const el = root.current, keep = (e: TouchEvent) => { if (held.current && e.cancelable) e.preventDefault(); };
    el?.addEventListener("touchstart", keep, { passive: false });
    return () => el?.removeEventListener("touchstart", keep);
  }, [root]);
  const follow = () => {
    const h = held.current;
    if (!h || !g) return;
    const left = h.came === undefined ? 1 : Math.max(0, 1 - (performance.now() - h.came) / 200), to: Pt = [h.at[0] + h.by[0] * left ** 2, h.at[1] + h.by[1] * left ** 2];
    if (h.name === "point") return set(mapAt(wider(g.back(to), g.v)));
    if (!h.way && h.name === "y") {
      const d: Pt = [h.at[0] - h.first[0], h.at[1] - h.first[1]], s = now.current;
      if (s.k === 1 && depth(TRIANGLE, s.u) < 1e-6 && !Number.isNaN(d[0])) {
        // From a side of the triangle the first few pixels decide which of the marks moves. It starts from where it is.
        if (Math.hypot(...d) < 4) return;
        const way = take(s, [d[0], -d[1]]), [x, y] = g.I(marks(s)[0]);
        if (!way) return;
        h.by = [x - h.at[0], y - h.at[1]];
        if (way !== "y") { h.way = way; h.name = `m${way.i}`; set(way.at(s.u)); focus(h.name); els.current.get(h.name)?.setAttribute("data-held", ""); return; }
      }
      h.first = [NaN, NaN];
    }
    const p = g.image(to);
    set(h.way ? h.way.at(p) : { k: 1, u: nearest(TRIANGLE, p) });
  };
  const hold = (name: Name, at: Pt, come: boolean) => {
    const s = now.current, [x, y] = name === "point" ? g!.P(wider(pointOf(s), g!.v, true)) : g!.I(marks(s)[name === "m1" ? 1 : 0]);
    held.current = { name, by: [x - at[0], y - at[1]], at, first: at, way: name === "m0" || name === "m1" ? track(s, name === "m0" ? 0 : 1) : undefined, came: come && !reducedMotion() ? performance.now() : undefined };
    if (come && reducedMotion()) held.current.by = [0, 0];
    if (come) { const step = () => { follow(); if (held.current?.came !== undefined && performance.now() - held.current.came < 200) glide.current = requestAnimationFrame(step); }; step(); }
  };
  const inside = (p: Pt) => { const q = g!.back(p), n = nearest(PENTAGON, q); return Math.hypot(n[0] - q[0], n[1] - q[1]) * g!.v < 12; };
  const focus = (name: Name) => (els.current.get(name) as SVGGElement | undefined)?.focus({ preventScroll: true });
  const down = (e: PointerEvent<SVGSVGElement>) => {
    if (e.button || !g) return;
    const at = place(e), one = now.current.k === 1, far = (name: Name) => { const [x, y] = name === "point" ? g.P(pointOf(now.current)) : g.I(marks(now.current)[name === "m1" ? 1 : 0]); return Math.hypot(x - at[0], y - at[1]); };
    const all: Name[] = at[0] < g.mid ? ["point"] : one ? ["y"] : ["m0", "m1"], name = all.reduce((a, b) => (far(b) < far(a) ? b : a)), near = far(name) < 23;
    // A finger elsewhere than on a mark moves the page; a tap in the pentagon is a click.
    touched.current = e.pointerType === "touch" && !near;
    if (touched.current || !(near || (name === "point" ? inside(at) : far(name) < 60))) return;
    stop(); capture(e); e.preventDefault();
    e.currentTarget.dataset.pressed = ""; focus(name);
    els.current.get(name)?.setAttribute("data-held", "");
    hold(name, at, name === "point" && !near);
  };
  const drag = (e: PointerEvent<SVGSVGElement>) => { const h = held.current; if (!h) return; h.at = place(e); follow(); };
  const rest = (had: boolean) => { set(settle(now.current)); if (had && now.current.k === 1) focus("y"); };
  const drop = () => {
    const h = held.current;
    if (!h) return;
    ["point", "y", "m0", "m1"].forEach((n) => els.current.get(n)?.removeAttribute("data-held"));
    if (h.came !== undefined) { h.came = -Infinity; cancelAnimationFrame(glide.current); follow(); }
    held.current = undefined; rest(h.name !== "point");
  };
  const tap = (e: React.MouseEvent<SVGSVGElement>) => {
    if (!touched.current || !g) return;
    touched.current = false;
    const at = place(e as unknown as PointerEvent<SVGSVGElement>);
    if (at[0] > g.mid || !inside(at)) return;
    stop(); hold("point", at, true);
    window.setTimeout(() => { if (held.current?.at === at) drop(); }, 230);
  };
  const keys = (name: Name) => (e: KeyboardEvent) => {
    const d = g && arrows(e, 4);
    if (!d) return;
    delete (e.currentTarget as SVGGElement).ownerSVGElement!.dataset.pressed; stop();
    const s = now.current;
    if (name === "point") { const [x, y] = g.P(pointOf(s)); return set(mapAt(g.back([x + d[0], y + d[1]]))); }
    const way = name === "y" ? take(s, [d[0], -d[1]]) : track(s, name === "m0" ? 0 : 1);
    if (!way) return;
    const i = way === "y" ? 0 : way.i, [x, y] = g.I(marks(s)[i]), to = g.image([x + d[0], y + d[1]]);
    set(way === "y" ? { k: 1, u: nearest(TRIANGLE, to) } : way.at(to));
    if (way !== "y" && name === "y") focus(`m${i}` as Name);
    rest(true);
  };

  return (
    <figure className="mo pg" ref={root} data-scene={scene} aria-label="On the left the pentagon of maps y with its six regions, on the right the image of the disk for one point of the pentagon">
      {g && <Picture g={g} mark={mark} keys={keys} on={{ onPointerDown: down, onPointerMove: drag, onPointerUp: drop, onPointerCancel: drop, onClick: tap }} />}
      <div className="pg-foot"><Says quiet={playing} lines={w < 420 ? 3 : 2}>{letters(says)}</Says><Play playing={playing} onClick={start} /></div>
    </figure>
  );
}
/** The letters in the sentence are set as mathematics. */
const letters = (text: string): ReactNode[] => text.split(/(\{[^}]+\})/).map((p, i) => {
  if (!(i % 2)) return p;
  const name = p.slice(1, -1);
  if (name === "y") return <span key={i} className="pg-math"><i className="mo-it">y</i><sub>0</sub></span>;
  return name[0] === "T" ? <span key={i} className="pg-math"><span className="mo-cal">T</span><sub>{name[1]}</sub></span> : <span key={i} className="pg-math">{name}<sub><i className="mo-it">y</i></sub></span>;
});

type Handlers = Pick<React.SVGProps<SVGSVGElement>, "onPointerDown" | "onPointerMove" | "onPointerUp" | "onPointerCancel" | "onClick">;
function Picture({ g, mark, keys, on }: { g: Layout; mark: (name: string) => (el: Element | null) => void; keys: (name: Name) => (e: KeyboardEvent) => void; on: Handlers }) {
  const { P, I } = g, lag = (k: Line, p: Pt, dx: number, dy: number, anchor: "start" | "middle" | "end") => { const [x, y] = I(p); return <text className={`pg-lag f-lag${LAG[k]}`} x={x + dx} y={y + dy} textAnchor={anchor}><tspan className="mo-cal">T</tspan><tspan className="mo-sub" dy="3">{k}</tspan></text>; };
  const knob = (name: Name, label: string, inner: ReactNode) => <g ref={mark(name)} className={`mo-knob pg-${name === "m0" || name === "m1" ? "turn" : name}`} role="slider" tabIndex={0} aria-label={label} aria-valuemin={name === "point" ? 1 : 0} aria-valuemax={name === "point" ? 6 : 238} onKeyDown={keys(name)}><circle className="mo-reach" r={22} /><circle className="pg-halo f-mark" r={12} />{inner}<rect className="pg-node f-mark" x={-6} y={-6} width={12} height={12} /></g>;
  return (
    <svg className="pg-picture" width={g.w * g.f} height={g.H * g.f} viewBox={`0 0 ${g.w} ${g.H}`} {...on}>
      <g className="pg-pentagon">
        {REGION.map((k) => <path key={k} ref={mark(`region${k}`)} className="pg-region" d={path(REGIONS[k].drawn, P)} />)}
        <path className="pg-outline s-ink" d={path(PENTAGON, P)} />
        {PAIRS.map((p) => <line key={p} ref={mark(`side${p}`)} className="pg-side s-mark" {...between(SIDES[p], P)} />)}
        {REGION.map((k) => { const [x, y] = P(REGIONS[k].name); return <text key={k} ref={mark(`number${k}`)} className="pg-number" x={x} y={y} textAnchor="middle">({k})</text>; })}
        {(Object.keys(ENDS) as (keyof typeof ENDS)[]).map((e) => { const [x, y] = P(ENDS[e]), l = e === "(36)"; return <text key={e} ref={mark(`end${e}`)} className="pg-end" x={x + (l ? -12 : 12)} y={y + 35} textAnchor={l ? "start" : "end"}>{e}<tspan className="mo-it mo-sub" dy="3">y</tspan></text>; })}
      </g>
      <g className="pg-image">
        <path className="f-disk" d={path(IMAGE, I)} /><path className="f-disktwo" d={path(TRIANGLE, I)} />
        {PAIRS.map((p) => <path key={p} ref={mark(`piece${p}`)} className="pg-piece f-mark" d={path(SPLIT[p].piece, I)} />)}
        {WAYS.map(([k, a, b], i) => <line key={i} className={`pg-way s-lag${LAG[k]}`} {...between([a, b], I)} />)}
        {EDGES.map(([k, a, b], i) => <line key={i} className={`pg-edge s-lag${LAG[k]}`} {...between([a, b], I)} />)}
        {[0, 1].map((j) => <line key={j} ref={mark(`slit${j}`)} />)}
        {([1, 2, 3, 4, 5, 6] as const).map((c) => { const [x, y] = I(CORNERS[c]), [dx, dy] = TAGS[c]; return <g key={c}><circle className="f-ink" r={3} cx={x} cy={y} /><text className={c === 1 || c === 6 ? "pg-on" : ""} x={x + dx} y={y + dy} textAnchor="middle">{c}</text></g>; })}
        {lag(1, [0.95, 2.38 - 0.7 * 0.95], 5, -6, "start")}{lag(2, [0, 0.546], 1, 21, "middle")}{lag(3, [0.92, 0.7 * 0.92], 6, 14, "start")}
        <text ref={mark("name")} className="pg-name pg-on" textAnchor="middle"><Sub of="y" i="0" /></text>
      </g>
      {knob("point", "Point of the pentagon", <circle className="mo-ring" r={7} />)}
      {knob("m0", "First turning point of the boundary", <circle className="pg-dot f-mark" r={6.5} />)}
      {knob("m1", "Second turning point of the boundary", <circle className="pg-dot f-mark" r={6.5} />)}
      {knob("y", "Critical value y 0", <circle className="mo-ring" r={6} />)}
    </svg>
  );
}
