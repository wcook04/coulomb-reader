// The moving picture. Above, a strand diagram; below, the cylinder of y cut open, with the same horizontal axis. React draws the marks once for each
// width; a movement writes their places straight into the SVG (`draw`), and only a change of the result is drawn by React.
import { useCallback, useEffect, useId, useLayoutEffect, useMemo, useRef, useState, type KeyboardEvent, type PointerEvent, type ReactNode } from "react";
import "katex/dist/katex.min.css";
import type { StrandScene as Scene } from "../types";
import { bezier, centre, corners, lifts, slopes, type Pt, type Strand } from "./model";
import { count, keep, SCENES, sentence, spoken, type SceneData } from "./scenes";
import "./strands.css";

const px = (x: number) => x.toFixed(2);
const straight = (h: Strand): Strand => [h[0], (h[0] + h[2]) / 2, h[2]];
/** The strand as a path. `y` gives the heights of the three levels. */
function path(h: Strand, x: (theta: number) => number, y: readonly number[]): string {
  const { low, high } = bezier(h);
  return `M${px(x(h[0]))} ${y[0]}Q${px(x(low))} ${(y[0] + y[1]) / 2} ${px(x(h[1]))} ${y[1]}Q${px(x(high))} ${(y[1] + y[2]) / 2} ${px(x(h[2]))} ${y[2]}`;
}

/** In a wide pane everything is drawn larger, the letters too. */
const scale = (w: number) => Math.min(1.3, Math.max(1, w / 620));
/** Sizes for a picture w wide, in pixels before that scale. One turn has the same length along both axes of the cylinder, so angles are true. */
function layout(s: SceneData, wide: number, high: number) {
  const f = scale(wide), w = wide / f, tall = high / f;
  const H = Math.round(Math.max(248, Math.min(0.58 * w, tall * 0.5 - 130))), left = 48, right = w - 36, top = 12, row = 46, foot = 26;
  const a = Math.round((H - top - row - foot) * 0.42), b = H - top - row - foot - a, low = top + a + row, unit = (right - left) / (s.window[1] - s.window[0]);
  const widest = Math.max(...s.strands.flatMap((h) => s.range.map((m) => Math.max(Math.abs(h[0] - m), Math.abs(h[2] - m)))));
  return { f, w, H, left, right, levels: [top + a, top + a / 2, top] as const, low, b, zero: low + b / 2, unit, d: (widest * unit) / (0.46 * b), x: (t: number) => left + (s.window[1] - t) * unit, y: (r: number) => low + b / 2 - r * unit };
}
type Layout = ReturnType<typeof layout>;

const T = ({ k, x, y }: { k: number; x: number; y: number }) => <text className={`st-T st-${k}`} x={x} y={y}><tspan className="st-cal">T</tspan><tspan className="st-sub" dy="3">{k}</tspan></text>;
/** A vertex as in Figure 1: (i) for a black strand, [i] for a red one. */
const Vertex = ({ of, x, y, red }: { of: string; x: number; y: number; red?: boolean }) => <text className={red ? "st-name st-name--red" : "st-name"} x={x} y={y} textAnchor="middle">{of[0]}<tspan className="st-it">{of[1]}</tspan>{of[2]}</text>;

/** A small strand diagram in the result. `dots` is the number of dots on each strand. */
function Small({ s, strands, dots = [], part, unit, f, red, live }: { s: SceneData; strands: readonly Strand[]; dots?: number[]; part: readonly [number, number]; unit: number; f: number; /** How many lifts of the red strand are shown. */ red: number; live?: (k: number, el: SVGPathElement | null) => void }) {
  const [x, y] = small(part, unit), wide = Math.round((part[1] - part[0]) * unit);
  return (
    <svg className="st-small" width={wide * f} height={TALL * f} viewBox={`0 0 ${wide} ${TALL}`} aria-hidden="true">
      {s.red.slice(0, red).map((a) => <line key={a} className="st-red" x1={x(a)} x2={x(a)} y1={2} y2={TALL - 2} />)}
      {strands.map((h, k) => <path key={k} ref={live && ((el) => live(k, el))} className="st-strand" d={path(h, x, y)} />)}
      {strands.map((h, k) => Array.from({ length: dots[k] ?? 0 }, (_, j) => { const t = (j + 1) / (dots[k] + 1); return <circle key={`${k}${j}`} className="st-dot" r={4} cx={x(h[0] + t * (h[2] - h[0]))} cy={y[0] + t * (y[2] - y[0])} />; }))}
    </svg>
  );
}
const TALL = 52;
const small = (part: readonly [number, number], unit: number): [(t: number) => number, readonly [number, number, number]] => [(t) => (part[1] - t) * unit, [TALL - 2, TALL / 2, 2]];

const Eta = ({ power = 1 }: { power?: number }) => <span className="st-eta"><i>η</i>{power > 1 && <sup>{power}</sup>}</span>;
/** The right side of the equation: relation (c), (b) or (a) of Figure 1. */
function Result({ scene, k, unit, f }: { scene: Scene; k: number; unit: number; f: number }) {
  const s = SCENES[scene], to = s.strands.map(straight), one = (dots?: number[]) => <Small s={s} strands={to} dots={dots} part={[s.part[0], k > 1 ? s.small[1] : s.part[1]]} unit={unit} f={f} red={Math.max(1, k)} />;
  if (!k) return one();
  if (scene === "red") return <><Eta power={k} />{one([k])}</>;
  return scene === "same" ? <span className="st-zero">0</span> : <><Eta />{one([0, 1])}<span className="st-op">−</span><Eta />{one([1, 0])}</>;
}
const SAID: Record<Scene, (k: number) => string> = {
  red: (k) => (k ? `η${k > 1 ? " squared" : ""} times the straight strand with ${k > 1 ? "two dots" : "one dot"}` : "the straight strand"),
  adjacent: (k) => (k ? "η times the straight strands with a dot on (i), minus η times the straight strands with a dot on (j)" : "the two straight strands"),
  same: (k) => (k ? "zero" : "the two straight strands"),
};

export function Strands({ scene }: { scene: Scene }) {
  const s = SCENES[scene], id = useId(), root = useRef<HTMLElement>(null), now = useRef<Strand[]>([...s.strands]), marks = useRef(new Map<string, Element>()), halt = useRef(() => {});
  const [size, setSize] = useState<[number, number]>([0, 0]), [k, setK] = useState(() => count(s, s.strands)), [playing, setPlaying] = useState(false);
  const g = useMemo(() => (size[0] ? layout(s, size[0], size[1]) : undefined), [s, size]), unit = Math.min(1, Math.max(0.8, size[0] / 480)) * (s.red.length ? 62 : 100), f = scale(size[0]);
  const mark = (name: string) => (el: Element | null) => { if (el) marks.current.set(name, el); else marks.current.delete(name); };

  /** Everything that moves, put where the middle points are now. */
  const draw = useCallback(() => {
    if (!g) return;
    const all = now.current, put = (name: string, at: Record<string, string | number>) => { const el = marks.current.get(name); if (el) for (const a in at) el.setAttribute(a, String(at[a])); };
    const at = (p: Pt) => `${px(g.x(p.theta))} ${px(g.y(p.r))}`, [mx, my] = small(s.small, unit), n = count(s, all);
    const aside = (j: number) => { const by = all.length > 1 ? g.x(all[j][1]) - g.x(all[1 - j][1]) : 24; return Math.sign(by) * Math.max(0, 24 - Math.abs(by)) / 2; };
    all.forEach((h, j) => {
      const x = g.x(h[1]), t = corners(h, g.d);
      put(`strand${j}`, { d: path(h, g.x, g.levels) }); put(`small${j}`, { d: path(h, mx, my) });
      put(`knob${j}`, { transform: `translate(${px(x)} ${g.levels[1]})`, "aria-valuenow": (-h[1]).toFixed(2), "aria-valuetext": spoken(scene, n, h[1]) });
      put(`line${j}`, { x1: px(x), x2: px(x) }); put(`guide${j}`, { x1: px(x), x2: px(x) }); put(`foot${j}`, { cx: px(x) });
      // The label of T_2 stands under the end of its line, and two of them keep apart. With a red point the numbers of the axis can be there, so
      // it stands to the right of the foot, and where T_3 comes near the foot, to the left and above T_3.
      const foot = g.low + g.b - 7, low = Math.max(g.y(t[0].r), g.y(t[1].r)), near = low > foot - 17;
      put(`two${j}`, { transform: s.red.length ? `translate(${px(x + (near ? -25 : 6))} ${px(near ? low - 9 : foot)})` : `translate(${px(x - 9 + aside(j))} ${g.low + g.b + 17})` });
      put(`disk${j}`, { d: `M${at(t[0])}L${at(t[1])}L${at(t[2])}Z` });
      put(`side${j}1`, { d: `M${at(t[0])}L${at(t[2])}` }); put(`side${j}2`, { d: `M${at(t[0])}L${at(t[1])}` }); put(`side${j}3`, { d: `M${at(t[1])}L${at(t[2])}` });
      t.forEach((p, i) => put(`corner${j}${i}`, { cx: px(g.x(p.theta)), cy: px(g.y(p.r)) }));
    });
    if (s.red.length) { const on = lifts(all[0], s.red[0]); s.red.forEach((_, j) => marks.current.get(`red${j}`)?.classList.toggle("is-on", on.includes(j))); }
    else { const c = n ? centre(all[0], all[1], g.d) : undefined; marks.current.get("common")?.classList.toggle("is-on", !!c); if (c) { put("common", { transform: `translate(${at(c)})` }); put("lead", { y2: px(g.low - 3 - g.y(c.r)) }); put("name", { transform: `translate(0 ${px(g.low - 8 - g.y(c.r))})` }); } }
    setK(n);
  }, [g, s, scene, unit]);

  useLayoutEffect(() => {
    const el = root.current!, read = () => setSize((was) => { const next: [number, number] = [el.clientWidth, window.innerHeight]; return was[0] === next[0] && was[1] === next[1] ? was : next; });
    read();
    const see = new ResizeObserver(read);
    see.observe(el); window.addEventListener("resize", read);
    return () => { see.disconnect(); window.removeEventListener("resize", read); };
  }, []);
  useLayoutEffect(draw, [draw]);
  const stop = useCallback(() => { halt.current(); halt.current = () => {}; setPlaying(false); }, []);
  useEffect(() => { now.current = [...s.strands]; draw(); return stop; }, [s, stop]); // eslint-disable-line react-hooks/exhaustive-deps

  const move = (j: number, x: number) => { now.current = now.current.map((h, i) => (i === j ? [h[0], keep(s, now.current, j, x), h[2]] : h)); draw(); };
  const play = () => {
    if (playing) return stop();
    const from = now.current.map((h) => h[1]), away = (to: number[], at: number[]) => Math.max(...to.map((x, i) => Math.abs(x - at[i]))) > 0.1;
    // A place where the middle points already are is left out. If no other is left, they go to where they were at first.
    const tour = s.tour.filter((to) => away(to, from)), stops = [from, ...(tour.length ? tour : [s.strands.map((h) => h[1])]), from], place = (at: number[]) => { now.current = now.current.map((h, i) => [h[0], at[i], h[2]]); draw(); };
    setPlaying(true);
    if (window.matchMedia("(prefers-reduced-motion: reduce)").matches) {
      // No movement: the same positions, one after the other.
      const step = (i: number) => { place(stops[i]); if (i + 1 === stops.length) return setPlaying(false); const id = window.setTimeout(step, 1600, i + 1); halt.current = () => clearTimeout(id); };
      return step(1);
    }
    // Each leg takes a time that grows with its length, so that the speed is about the same everywhere.
    const legs = stops.slice(1).map((to, i) => 700 + 1900 * Math.max(...to.map((x, j) => Math.abs(x - stops[i][j]))));
    let leg = 0, start = performance.now();
    const next = () => { const id = requestAnimationFrame(frame); halt.current = () => cancelAnimationFrame(id); }, frame = (t: number) => {
      while (leg < legs.length && t - start >= legs[leg]) start += legs[leg++];
      if (leg === legs.length) { place(from); return setPlaying(false); }
      const u = Math.max(0, (t - start) / legs[leg]), e = u * u * (3 - 2 * u);
      place(stops[leg].map((x, j) => x + e * (stops[leg + 1][j] - x)));
      next();
    };
    next();
  };

  // A press anywhere in the picture takes the strand whose middle point is nearest, and does not move it until the pointer moves.
  const held = useRef<{ j: number; by: number } | undefined>(undefined);
  const theta = (e: PointerEvent<SVGSVGElement>) => -(e.clientX - e.currentTarget.getBoundingClientRect().left) / (g as Layout).f / (g as Layout).unit;
  const down = (e: PointerEvent<SVGSVGElement>) => {
    if (e.button || !g) return;
    stop();
    const x = theta(e), far = now.current.map((h) => Math.abs(g.x(h[1]) / g.unit + x)), j = far.indexOf(Math.min(...far));
    held.current = { j, by: now.current[j][1] - x };
    // The drawn pointer of the tour is no pointer that the browser knows, so it cannot be captured.
    if (e.nativeEvent.isTrusted) e.currentTarget.setPointerCapture(e.pointerId);
    e.preventDefault();
    e.currentTarget.dataset.pressed = "";
    (marks.current.get(`knob${j}`) as SVGGElement).focus({ preventScroll: true });
  };
  const drag = (e: PointerEvent<SVGSVGElement>) => { if (held.current) move(held.current.j, theta(e) + held.current.by); };
  const drop = () => { held.current = undefined; };
  const keys = (j: number) => (e: KeyboardEvent) => {
    // Along the picture to the right is towards smaller angles.
    const step = e.shiftKey ? 0.1 : 0.02, x = now.current[j][1], to = { ArrowRight: x - step, ArrowUp: x - step, ArrowLeft: x + step, ArrowDown: x + step, PageUp: x - 0.1, PageDown: x + 0.1, Home: s.range[1], End: s.range[0] }[e.key];
    if (to === undefined) return;
    // The keys that move the page and choose a passage are not for the page here.
    e.preventDefault(); e.stopPropagation(); delete (e.currentTarget as SVGGElement).ownerSVGElement!.dataset.pressed; stop(); move(j, to);
  };

  return (
    <figure className="st" ref={root} data-scene={scene} aria-label="A strand diagram above, and below it the holomorphic triangles on the cylinder of y">
      {g && <Picture g={g} s={s} clip={id} mark={mark} on={{ onPointerDown: down, onPointerMove: drag, onPointerUp: drop, onPointerCancel: drop }} keys={keys} />}
      <div className="st-line">
        <div className="st-sum" role="img" aria-label={`The product is ${SAID[scene](k)}.`}>
          <Small s={s} strands={s.strands} part={s.small} unit={unit} f={f} red={Math.max(1, k)} live={(j, el) => mark(`small${j}`)(el)} />
          <span className="st-op">=</span>
          <span className="st-result" key={k}><Result scene={scene} k={k} unit={unit} f={f} /></span>
        </div>
        <button type="button" className="control st-play" onClick={play}><svg width="11" height="12" viewBox="0 0 11 12" aria-hidden="true">{playing ? <path d="M1 1h9v10H1z" /> : <path d="M1 0.5v11L10.5 6z" />}</svg>{playing ? "Stop" : "Play"}</button>
      </div>
      <p className="st-says" aria-live={playing ? "off" : "polite"}>{italic(sentence(scene, k))}</p>
    </figure>
  );
}
/** η and ħ = 0 in the sentence are set as mathematics. */
const italic = (text: string): ReactNode[] => text.split(/(η|ħ = 0)/).map((p, i) => (i % 2 ? <span key={i} className="st-math"><i className="st-it">{p[0]}</i>{p.slice(1)}</span> : p));

type Handlers = Pick<React.SVGProps<SVGSVGElement>, "onPointerDown" | "onPointerMove" | "onPointerUp" | "onPointerCancel">;
function Picture({ g, s, clip, mark, on, keys }: { g: Layout; s: SceneData; clip: string; mark: (name: string) => (el: Element | null) => void; on: Handlers; keys: (j: number) => (e: KeyboardEvent) => void }) {
  const [y1, , y3] = g.levels, sl = slopes(g.d), far = 4, foot = g.low + g.b, last = s.strands[s.strands.length - 1], turns = [0, 1];
  // A line k ends at the right edge, or before it at the top or the bottom; its label stands beside that end.
  const end = (k: number) => Math.max(g.low + 8, Math.min(foot - 4, g.y((s.window[0] - last[k]) / sl[k]) + 5)), near = Math.max(0, 21 - (end(0) - end(2))) / 2;
  // In a narrow pane the name of the red point reaches the vertical below (i), which then starts under the name.
  const tight = s.red.length > 0 && (s.red[0] - last[0]) * g.unit < 86;
  return (
    <svg className="st-picture" width={g.w * g.f} height={g.H * g.f} viewBox={`0 0 ${g.w} ${g.H}`} {...on}>
      <clipPath id={clip}><rect x={g.left} y={g.low} width={g.right - g.left} height={g.b} /></clipPath>
      <g className="st-axes">
        {turns.map((n) => <line key={n} className="st-turn" x1={g.x(n)} x2={g.x(n)} y1={y3} y2={foot} />)}
        <line x1={g.left} x2={g.right} y1={g.zero} y2={g.zero} />
        <path d={`M${g.left} ${g.low - 4}V${foot}H${g.right}`} />
        {turns.map((n) => <text key={n} x={g.x(n)} y={foot + 18} textAnchor="middle">{n ? "2" : "0"}{n !== 0 && <tspan className="st-it">π</tspan>}</text>)}
        <path className="st-way" d={`M${g.left} ${foot}h-9m5 -4l-5 4l5 4M${g.left} ${g.low - 4}v-9m-4 5l4 -5l4 5`} />
        <text x={g.right + 3} y={foot + 18}>arg <tspan className="st-it">y</tspan></text>
        <text x={g.left - 6} y={g.low + 2} textAnchor="end">log |<tspan className="st-it">y</tspan>|</text>
        <text x={g.left - 5} y={g.zero + 4} textAnchor="end">0</text>
      </g>
      {g.levels.map((y, k) => <g key={k}><line className={`st-level st-${k + 1}`} x1={g.left} x2={g.right} y1={y} y2={y} /><T k={k + 1} x={g.right + 6} y={y + 5} /></g>)}
      <g clipPath={`url(#${clip})`}>
        {s.strands.map((_, j) => <path key={j} ref={mark(`disk${j}`)} className="st-disk" />)}
        {s.strands.map((h, j) => [0, 2].map((k) => <line key={`${j}${k}`} className={`st-lag st-${k + 1}`} x1={g.x(h[k] - sl[k] * far)} y1={g.y(-far)} x2={g.x(h[k] + sl[k] * far)} y2={g.y(far)} />))}
        {s.strands.map((_, j) => <line key={j} ref={mark(`line${j}`)} className="st-lag st-2" y1={g.low} y2={foot} />)}
        {s.strands.map((_, j) => [1, 2, 3].map((k) => <path key={`${j}${k}`} ref={mark(`side${j}${k}`)} className={`st-side st-${k}`} />))}
      </g>
      {s.strands.map((h, j) => <g key={j} className="st-guides">{[0, 2].map((k) => <line key={k} className={`st-${k + 1}`} x1={g.x(h[k])} x2={g.x(h[k])} y1={k ? y3 : tight ? g.low - 2 : y1 + 26} y2={g.zero} />)}<line ref={mark(`guide${j}`)} className="st-2" y1={g.levels[1]} y2={g.low} /></g>)}
      {s.red.map((a) => <g key={a}><line className="st-red" x1={g.x(a)} x2={g.x(a)} y1={y3 - 4} y2={y1 + 4} /><line className="st-red st-red--guide" x1={g.x(a)} x2={g.x(a)} y1={y1 + 26} y2={g.zero} /></g>)}
      {s.strands.map((_, j) => <path key={j} ref={mark(`strand${j}`)} className="st-strand st-strand--main" />)}
      {s.strands.map((h, j) => <g key={j}>
        {[0, 2].map((k) => <circle key={k} className={`st-end st-${k + 1}`} r={3.5} cx={g.x(h[k])} cy={g.levels[k]} />)}
        {[0, 2].map((k) => <circle key={k} className={`st-end st-${k + 1}`} r={3} cx={g.x(h[k])} cy={g.zero} />)}
        <circle ref={mark(`foot${j}`)} className="st-end st-2" r={3} cy={g.zero} />
        {[0, 1, 2].map((i) => <circle key={i} ref={mark(`corner${j}${i}`)} className="st-corner" r={3} />)}
        <Vertex of={s.names[j]} x={g.x(h[0])} y={y1 + 19} />
      </g>)}
      {s.names[0] === "(j)" && <Arrow from={g.x(s.strands[0][0]) + 14} to={g.x(last[0]) - 14} y={y1 + 14.5} />}
      {s.red.map((a, j) => <g key={a}>
        <Vertex of="[i]" red x={g.x(a)} y={y1 + 19} />
        <g ref={mark(`red${j}`)} className="st-point st-point--red" transform={`translate(${px(g.x(a))} ${g.zero})`}><circle className="st-halo" r={12} /><path className="st-core" d="M-5 -5L5 5M5 -5L-5 5" /></g>
        <text className="st-name st-name--red" x={g.x(a) + 5} y={g.low - 7}>{j ? <>arg <tspan className="st-it">a</tspan> + 2<tspan className="st-it">π</tspan></> : <>red point <tspan className="st-it">a</tspan></>}</text>
      </g>)}
      {!s.red.length && <g ref={mark("common")} className="st-point"><line ref={mark("lead")} className="st-lead" y1={-5} /><circle className="st-halo" r={11} /><circle className="st-core" r={5} /><g ref={mark("name")}><rect className="st-ground" x={-47} y={-11} width={94} height={16} /><text className="st-name" textAnchor="middle">common point</text></g></g>}
      <T k={1} x={g.right + 6} y={end(0) + near} /><T k={3} x={g.right + 6} y={end(2) - near} />
      {s.strands.map((_, j) => <g key={j} ref={mark(`two${j}`)}><T k={2} x={0} y={0} /></g>)}
      {s.strands.map((_, j) => <g key={j} ref={mark(`knob${j}`)} className="st-knob" role="slider" tabIndex={0} aria-label={`Middle point of the strand ${s.names[j]}${s.names[0] === s.names[1] ? `, ${j ? "second" : "first"} of two` : ""}`} aria-valuemin={-s.range[1]} aria-valuemax={-s.range[0]} aria-orientation="horizontal" onKeyDown={keys(j)}>
        <circle className="st-reach" r={22} /><circle className="st-ring" r={6.5} /><path d="M-12 -4.5l-6 4.5l6 4.5zM12 -4.5l6 4.5l-6 4.5z" />
      </g>)}
    </svg>
  );
}
const Arrow = ({ from, to, y }: { from: number; to: number; y: number }) => <path className="st-arrow" d={`M${px(from)} ${y}H${px(to)}m-5 -4l5 4l-5 4`} />;
