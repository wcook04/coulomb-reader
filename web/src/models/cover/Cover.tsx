// The hexagon of Figure 13 and, beside it, the double cover S over the present z_0. A movement writes the places straight into the SVG (`draw`);
// React draws only what changes in steps: the sentence, and which names are shown.
import { useCallback, useLayoutEffect, useMemo, useRef, useState, type KeyboardEvent, type PointerEvent, type ReactNode } from "react";
import type { Scene } from "../../types";
import { reducedMotion } from "../../theme";
import { arrows, capture, It, place, Play, Says, Sub, useBox, usePlay } from "../kit";
import { abs, add, ARC, by, clamp, components, cover, CUT, ends, inside, node, over, point, points, ray, sides, snap, sub, turn, unsnap, where, ZETA, type C, type Pair, type Where } from "./model";
import "./cover.css";

const px = (x: number) => x.toFixed(2), DEG = Math.PI / 180;
const LAG = ["", "one", "two", "three"], INDEX = ["12", "23", "13"], SIDE = ["(14)", "(25)", "(36)"];
const START: C = [0.5, 0.1];

/** Sizes for a pane w wide. In a wide pane everything is drawn larger, the letters too. */
function layout(wide: number, tall: number) {
  const f = Math.min(1.2, Math.max(1, wide / 560)), w = wide / f, slim = w < 420, U = Math.min(90, Math.max(50, tall * 0.11), (w - 80) / (slim ? 5.15 : 4.7)), R = Math.min((slim ? 1.35 : 1.2) * U, (w - 2.66 * U - 80) / 2);
  const half = 1.33 * U + 20, H = Math.round(2 * (1.42 * U + 19)), rest = Math.max(0, w - 2 * (R + 17) - 2 * half);
  return { f, w, slim, H, R, U, hx: R + 17 + rest * 0.3, sx: w - half - rest * 0.3, y: H / 2 };
}
type Layout = ReturnType<typeof layout>;
/** z = y + ix stands at the place (x, y) of the hexagon, and the SVG counts downwards. S is not turned over. */
const onD = (g: Layout, z: C): C => [g.hx + g.R * z[1], g.y - g.R * z[0]], fromD = (g: Layout, x: number, y: number): C => [(g.y - y) / g.R, (x - g.hx) / g.R];
const onS = (g: Layout, s: C): C => [g.sx + g.U * s[0], g.y - g.U * s[1]], fromS = (g: Layout, x: number, y: number): C => [(x - g.sx) / g.U, (g.y - y) / g.U];
const line = (pts: C[]) => pts.map((p) => `${px(p[0])} ${px(p[1])}`).join("L"), to = (p: C) => `translate(${px(p[0])} ${px(p[1])})`;
const nameOf = (j: number, g: Layout): C => onD(g, by(CUT - (j === 2 ? 29 : g.slim ? 31 : 34) / g.R, ZETA[j]));

/** Where the name z_0 stands beside its ring: the first direction in which it covers no name and no line, and the present one if it is free. */
const WAYS = [180, 150, 210, 120, 240, 0, 20, 160, -20, 200, 30, -30, 45, -45, 135, 225, 60, -60, 90, -90].map((a) => by(22, turn(a * DEG)));
function beside(g: Layout, z: C, now: number): number {
  const [x, y] = onD(g, z), free = (i: number) => {
    const cx = x + WAYS[i][0], cy = y - WAYS[i][1];
    return [[-10, -6], [10, -6], [-10, 9], [10, 9]].every(([a, b]) => inside(by(0.985, fromD(g, cx + a, cy + b)))) && ZETA.every((_, j) => { const n = nameOf(j, g); return Math.abs(n[0] - cx) > 26 || Math.abs(n[1] - cy) > 17; });
  };
  if (free(now)) return now;
  const i = WAYS.findIndex((_, n) => free(n));
  // Where there is no room inside, the name stands outside the hexagon, on the left or on the right.
  return i >= 0 ? i : z[1] < 0 ? 0 : 5;
}

/** Where the name q stands beside its ring: on the right where it has room, or else where it stands, or else where the room is greatest. The room
 *  is the distance to the nearest of `lines`, points of the boundary of S. All in pixels from q, upwards. */
const ROUND = [0, 180, 90, -90, 45, 135, -45, -135, 22, 158, -22, -158, 67, 113, -67, -113].map((a) => turn(a * DEG));
function besideQ(lines: C[], far: number, now: number): number {
  const room = (i: number) => { const c = by(far, ROUND[i]); return Math.min(...lines.map((l) => abs(sub(l, c)))); };
  if (room(0) > 9.5) return 0;
  if (room(now) > 7.5) return now;
  const all = ROUND.map((_, i) => room(i)); return all.indexOf(Math.max(...all));
}

const Z0 = () => <span className="cv-math"><It>z</It><sub>0</sub></span>;
const Zeta = ({ j }: { j: number }) => <span className="cv-math"><It>ζ</It><sub>{INDEX[j - 1]}</sub></span>;
const Q = () => <It>q</It>, S = () => <span className="mo-cal">S</span>;
/** A component, with its nodes in italics. */
const Part = ({ of }: { of: string }) => <span className="cv-math">{[...of].map((c, i) => (/[abq]/.test(c) ? <It key={i}>{c}</It> : c))}</span>;
const list = (of: string[]): ReactNode[] => of.map((c, i) => <span key={c}>{i ? (i + 1 === of.length ? " and " : ", ") : ""}<Part of={c} /></span>);
/** `line`: z_0 is so far from the middle of its side that the line to ζ is seen. */
function says(w: Where, line: boolean): ReactNode {
  switch (w.at) {
    case "inside": return <><Z0 /> inside: <S /> is one disk with six marked points, and <Q /> is its point over <Z0 />.</>;
    case "near": return <><Z0 /> near <Zeta j={w.j} />: <span className="mo-cal">D</span> is stretched here, and the part of <S /> with <Part of={String(w.j)} />, <Q /> and <Part of={String(w.j + 3)} /> is enlarged.</>;
    case "arc": return <><Z0 /> on arc {w.arc}: <S /> splits at <Q /> into {list(components(w))}.</>;
    case "side": return <><Z0 /> → <Zeta j={w.j} />{line ? " along the thin line" : ""}, side {SIDE[w.j - 1]}: <S /> splits into {list(components(w))}.</>;
    case "end": return <>Side {SIDE[w.j - 1]} meets arc {w.arc}: <S /> splits into {list(components(w))}.</>;
  }
}
/** The same in words, for the slider. */
function spoken(w: Where): string {
  const zeta = (j: number) => `zeta ${INDEX[j - 1].split("").join(" ")}`, parts = components(w).join(", ");
  return w.at === "inside" ? "z 0 is inside the disk D. S is one disk."
    : w.at === "near" ? `z 0 is near ${zeta(w.j)}. S is one disk. D is stretched here, and the part of S with ${w.j}, q and ${w.j + 3} is enlarged.`
    : w.at === "arc" ? `z 0 is on arc ${w.arc}. S splits at q into ${parts}.`
    : w.at === "side" ? `z 0 tends to ${zeta(w.j)}, side ${SIDE[w.j - 1]}. S splits into ${parts}.`
    : `Side ${SIDE[w.j - 1]} meets arc ${w.arc}. S splits into ${parts}.`;
}
type Seen = "two" | "one" | "middle";
const key = (w: Where) => JSON.stringify(w);

/** From the start to arc 2, to the centre, to side (36), along it, and back. A place that is held is there twice. */
const AT: C = by(CUT, ZETA[2]), ALONG = add(AT, by(0.8, sub(ends(2)[0], AT)));
const TOUR: C[] = [[1, 0], [1, 0], [0, 0], AT, AT, ALONG, ALONG], MS = [1300, 1100, 1500, 2000, 1100, 1300, 700, 1900];

export function Cover({ scene }: { scene: Scene }) {
  const [root, { w, tall }] = useBox<HTMLElement>(), g = useMemo(() => (w ? layout(w, tall) : undefined), [w, tall]);
  const now = useRef<C>(START), marks = useRef(new Map<string, SVGElement>()), way = useRef(0), wayQ = useRef(0), gapSide = useRef(-1), from = useRef<C>(START);
  const [at, setAt] = useState<Where>(() => where(START)), [along, setLine] = useState(false), [seen, setSeen] = useState<Seen>();
  const mark = (name: string) => (el: SVGElement | null) => { if (el) marks.current.set(name, el); else marks.current.delete(name); };
  const put = (name: string, a: Record<string, string>) => { const el = marks.current.get(name); if (el) for (const k in a) el.setAttribute(k, a[k]); };

  const draw = useCallback(() => {
    if (!g) return;
    const p = now.current, c = cover(p), here = where(p), pieces = sides(c).map((l) => l.map((s) => onS(g, s)));
    put("fill", { d: `M${line(pieces.flat())}Z` });
    pieces.forEach((l, n) => put(`side${n}`, { d: `M${line(l)}` }));
    points(c).forEach((m, i) => { const q = onS(g, m.at); put(`dot${i}`, { cx: px(q[0]), cy: px(q[1]) }); put(`num${i}`, { x: px(q[0] + 13 * m.out[0]), y: px(q[1] - 13 * m.out[1] + 5) }); });
    // The name of a node stands in the wider of the two gaps between the disks that meet there. The outer disk fills 45° on both sides of its
    // direction, the middle one all that is behind its tangent.
    const n = node(c), lean = Math.asin(n.way[0] * n.out[1] - n.way[1] * n.out[0]), deg45 = 45 * DEG;
    if (Math.abs(lean) > 5 * DEG) gapSide.current = Math.sign(lean);
    const gap = turn(Math.atan2(n.way[1], n.way[0]) + gapSide.current * (deg45 + (deg45 + gapSide.current * lean) / 2));
    [1, -1].forEach((sign, i) => {
      put(`node${i}`, { transform: to(onS(g, by(sign, n.at))) });
      const name = marks.current.get(`name${i}`); if (name) name.style.transform = `translate(${px(sign * 17 * gap[0])}px, ${px(5 - sign * 17 * gap[1])}px)`;
    });
    // The names a and b are wider than a line, so they count as nearer.
    const split = here.at === "side" || here.at === "end", far = g.slim ? 13 : 16, lines = pieces.flat().map((l): C => [l[0] - g.sx, g.y - l[1]]);
    if (split) for (const sign of [1, -1]) { const m = add(by(sign * g.U, n.at), by(sign * 17, gap)), d = abs(m); lines.push(by((d - 6) / d, m)); }
    wayQ.current = besideQ(lines, far, wayQ.current);
    const q = marks.current.get("q"), to_ = by(far, ROUND[wayQ.current]); if (q) q.style.transform = `translate(${px(g.sx + to_[0])}px, ${px(g.y - to_[1] + 3)}px)`;
    const z = onD(g, p); way.current = beside(g, p, way.current);
    put("knob", { transform: to(z), "aria-valuenow": String(Math.round(100 * abs(p))), "aria-valuetext": spoken(here) });
    const name = marks.current.get("z0"); if (name) name.style.transform = `translate(${WAYS[way.current][0]}px, ${5 - WAYS[way.current][1]}px)`;
    name?.classList.toggle("is-out", !inside(fromD(g, z[0] + WAYS[way.current][0], z[1] - WAYS[way.current][1])));
    ZETA.forEach((_, j) => { const q = nameOf(j, g); marks.current.get(`cut${j}`)?.classList.toggle("is-under", Math.abs(q[0] - z[0]) < 24 && Math.abs(q[1] - z[1]) < 16); });
    put("ray", { d: here.at === "side" || here.at === "end" ? `M${line(ray(p).map((q) => onD(g, q)))}` : "" });
    setLine(here.at === "side" && abs(sub(p, by(CUT, ZETA[here.j - 1]))) * g.R > 9);
    setAt((was) => (key(was) === key(here) ? was : here));
  }, [g]);
  useLayoutEffect(draw, [draw]);

  // A finger on the ring moves z_0 and never the page. The browser takes touch-action of the ring together with that of the picture, which lets
  // the page scroll, so the ring says it by itself.
  useLayoutEffect(() => {
    const el = marks.current.get("knob"); if (!el) return;
    const keep = (e: Event) => { if (e.cancelable) e.preventDefault(); };
    el.addEventListener("touchstart", keep, { passive: false });
    return () => el.removeEventListener("touchstart", keep);
  }, [g]);

  // A point of S with the other point over the same point of D.
  const probe = useRef<Pair | undefined>(undefined);
  const show = (pair: Pair | undefined) => {
    // On a side q is on the middle disk, and all of that disk is over ζ.
    if (pair && g && !pair.middle && !(cover(now.current).lam > 1e6) && abs(pair.up) * g.U < 7) pair = { p: now.current, up: [0, 0], middle: false };
    probe.current = pair;
    if (pair && g) {
      const c = cover(now.current), down = pair.middle ? ZETA[c.j] : pair.p;
      put("down", { transform: to(onD(g, down)) }); put("up0", { transform: to(onS(g, pair.up)) }); put("up1", { transform: to(onS(g, by(-1, pair.up))) });
    }
    setSeen(pair && (abs(pair.up) === 0 ? "one" : pair.middle ? "middle" : "two"));
  };
  const move = (p: C) => { now.current = p; draw(); if (probe.current) show(undefined); };

  const still = reducedMotion(), stops = still ? TOUR.filter((p, i) => p !== TOUR[i - 1] && !(i && abs(sub(p, TOUR[i - 1])) < 1e-9)) : TOUR;
  const { playing, play, stop } = usePlay(still ? [...stops, 0].map(() => 1) : MS, (leg, t) => {
    const a = leg ? stops[leg - 1] : from.current, b = leg < stops.length ? stops[leg] : from.current;
    move(t === 1 ? b : clamp(add(a, by(t, sub(b, a)))));
  });
  // Play lets go of a ring that is still held, so that only one thing moves z_0.
  const start = () => { if (!playing) { cancelAnimationFrame(glide.current); held.current = undefined; delete marks.current.get("knob")?.dataset.held; from.current = now.current; } play(); };

  // The ring keeps its distance from the pointer. After a press elsewhere in the hexagon that distance goes to zero in a fifth of a second.
  const held = useRef<{ off: C; last: C; wait?: [number, number] } | undefined>(undefined), glide = useRef(0), probing = useRef(false);
  const follow = () => { const h = held.current; if (h) move(snap(add(h.last, h.off))); };
  const come = () => {
    const h = held.current; if (!h) return;
    h.wait = undefined; const far = h.off, t0 = performance.now(); cancelAnimationFrame(glide.current);
    if (reducedMotion()) { h.off = [0, 0]; return follow(); }
    const run = (t: number) => { const u = Math.min(1, Math.max(0, (t - t0) / 200)); h.off = by((1 - u) ** 2, far); if (held.current === h || !held.current) { move(snap(add(h.last, h.off))); if (u < 1) glide.current = requestAnimationFrame(run); } };
    glide.current = requestAnimationFrame(run);
  };
  const zone = (x: number) => (g && x < (g.hx + g.R + 14 + g.sx - 1.25 * g.U) / 2 ? "D" : "S");
  const down = (e: PointerEvent<SVGSVGElement>) => {
    if (e.button || !g) return;
    const [x, y] = place(e), p = fromD(g, x, y), z = onD(g, now.current), own = Math.hypot(x - z[0], y - z[1]) < 24;
    cancelAnimationFrame(glide.current);
    if (zone(x) === "S") { stop(); probing.current = true; capture(e); return show(point(cover(now.current), fromS(g, x, y))); }
    if (!own && abs(p) > 1.15) return;
    stop(); capture(e); show(undefined);
    held.current = { off: sub(unsnap(now.current), p), last: p };
    const knob = marks.current.get("knob")!; knob.dataset.held = ""; e.currentTarget.dataset.pressed = "";
    if (e.pointerType !== "touch") e.preventDefault();
    knob.focus({ preventScroll: true });
    // A finger beside the ring may be about to scroll the page. It moves z_0 when it is lifted or goes sideways.
    if (!own) { if (e.pointerType === "touch") held.current.wait = [x, y]; else come(); }
  };
  const drag = (e: PointerEvent<SVGSVGElement>) => {
    if (!g) return;
    const [x, y] = place(e), p = fromD(g, x, y), h = held.current;
    if (h) { h.last = p; if (!h.wait) return follow(); if (Math.hypot(x - h.wait[0], y - h.wait[1]) > 6) come(); return; }
    if (playing || (e.pointerType === "touch" && !probing.current)) return;
    if (zone(x) === "S") return show(point(cover(now.current), fromS(g, x, y)));
    const z = onD(g, now.current);
    show(inside(p) && Math.hypot(x - z[0], y - z[1]) > 15 ? over(cover(now.current), p) : undefined);
  };
  const drop = (e: PointerEvent<SVGSVGElement>) => { if (held.current?.wait && e.type === "pointerup") come(); held.current = undefined; probing.current = false; delete marks.current.get("knob")?.dataset.held; };
  const leave = (e: PointerEvent<SVGSVGElement>) => { if (!held.current && e.pointerType !== "touch") show(undefined); };

  const pressed = (e: KeyboardEvent) => { delete (e.currentTarget as SVGElement).closest("svg")!.dataset.pressed; stop(); cancelAnimationFrame(glide.current); };
  const keys = (e: KeyboardEvent) => {
    const d = arrows(e, 0.03);
    if (d) { pressed(e); return move(clamp(add(now.current, [-d[1], d[0]]))); }
    if (e.key === "Home") { e.preventDefault(); e.stopPropagation(); pressed(e); move([0, 0]); }
  };
  const first = () => { if (!probe.current) show(over(cover(now.current), [0.45, -0.35])); };
  const keysS = (e: KeyboardEvent) => {
    const d = arrows(e, 0.04); if (!d) return;
    pressed(e); const c = cover(now.current), next = point(c, add(probe.current?.up ?? [0, 0], [d[0], -d[1]])); if (next) show(next);
  };

  return (
    <figure className="mo cv" ref={root} data-scene={scene} aria-label="On the left the hexagon of positions of the branch point, on the right the double cover S over the present position">
      {g && (
        <svg className="cv-picture" width={g.w * g.f} height={g.H * g.f} viewBox={`0 0 ${g.w} ${g.H}`} onPointerDown={down} onPointerMove={drag} onPointerUp={drop} onPointerCancel={drop} onPointerLeave={leave}>
          <Hexagon g={g} at={at} mark={mark} />
          <g tabIndex={0} role="slider" className="cv-cover" aria-label="A point of S" aria-valuemin={0} aria-valuemax={2} aria-valuenow={seen === "one" ? 1 : 2} onKeyDown={keysS} onFocus={(e) => { if (e.currentTarget.matches(":focus-visible") && !probing.current) first(); }} onBlur={() => show(undefined)}
            aria-valuetext={seen === "one" ? "q, the only point over z 0" : seen === "middle" ? "a point over zeta" : "one of two points over one point of D"}>
            <text className="mo-cal cv-name" x={g.sx - 1.25 * g.U - (g.slim ? 12 : 4)} y={g.y - 1.2 * g.U}>S</text>
            <path ref={mark("fill")} className="cv-fill" />
            {ARC.map((k, n) => <path key={n} ref={mark(`side${n}`)} className={`cv-side cv-${LAG[k]}`} />)}
            {ARC.map((_, i) => <circle key={i} ref={mark(`dot${i}`)} className="cv-dot" r={3.2} />)}
            {ARC.map((_, i) => <text key={i} ref={mark(`num${i}`)} textAnchor="middle">{i + 1}</text>)}
            {["a", "b"].map((n, i) => <g key={n} ref={mark(`node${i}`)} className={`cv-node${at.at === "side" || at.at === "end" ? " is-on" : ""}`}><rect x={-3.5} y={-3.5} width={7} height={7} /><text ref={mark(`name${i}`)} className="mo-it cv-beside" textAnchor="middle">{n}</text></g>)}
            <circle className="cv-q" cx={g.sx} cy={g.y} r={5} />
            <text ref={mark("q")} className="mo-it cv-mark cv-beside" textAnchor="middle">q</text>
          </g>
          <g ref={mark("knob")} className="mo-knob cv-knob" role="slider" tabIndex={0} aria-label="Branch point z 0 in D" aria-valuemin={0} aria-valuemax={100} onKeyDown={keys}>
            <circle className="mo-reach" r={22} /><circle className="cv-halo" r={12} /><circle className="mo-ring" r={6.5} />
            <g ref={mark("z0")} className="cv-beside"><text className="cv-mark" textAnchor="middle"><Sub of="z" i="0" /></text></g>
          </g>
          {["down", "up0", "up1"].map((n) => <circle key={n} ref={mark(n)} className={`cv-probe${seen ? " is-on" : ""}`} r={4.5} />)}
        </svg>
      )}
      <div className="cv-foot">
        <Says quiet={playing || !!seen} lines={w < 440 ? 3 : 2}>{seen === "two" ? <>These two points of <S /> lie over one point of <span className="mo-cal">D</span>.</> : seen === "one" ? <><Q /> is the only point of <S /> over <Z0 />.</> : seen === "middle" && "j" in at ? <>All of the middle disk lies over <Zeta j={at.j} />.</> : says(at, along)}</Says>
        <Play playing={playing} onClick={start} />
      </div>
    </figure>
  );
}

/** D with its three corners cut off. Nothing in it moves. */
function Hexagon({ g, at, mark }: { g: Layout; at: Where; mark: (name: string) => (el: SVGElement | null) => void }) {
  const arc = (from: number, r = g.R) => Array.from({ length: 21 }, (_, i) => onD({ ...g, R: r }, turn((from + 3 * i) * DEG)));
  const on = (is: boolean) => (is ? " is-on" : "");
  return (
    <g>
      <path className="cv-ground" d={`M${line([0, 1, 2].flatMap((j) => arc([-30, 90, 210][j])))}Z`} />
      <text className="mo-cal cv-name" x={g.hx - g.R - 4} y={g.y - 1.2 * g.U}>D</text>
      {ZETA.map((z, j) => {
        const [a, b] = ends(j).map((e) => onD(g, e)), c = onD(g, z), t = onD(g, by(1 + (j === 2 ? 17 : 16) / g.R, z)), n = nameOf(j, g);
        return (
          <g key={j}>
            <path className="cv-hidden" d={`M${line(arc([-90, 30, 150][j]))}`} />
            <circle className="cv-zeta" cx={c[0]} cy={c[1]} r={3} />
            <text x={t[0]} y={t[1] + 5} textAnchor="middle"><Sub of="ζ" i={INDEX[j]} /></text>
            <line className={`cv-cut${on("j" in at && at.at !== "near" && at.j === j + 1)}`} x1={a[0]} y1={a[1]} x2={b[0]} y2={b[1]} />
            <text ref={mark(`cut${j}`)} className="cv-cutname" visibility={g.R < 52 ? "hidden" : undefined} x={n[0]} y={n[1] + 5} textAnchor="middle">{SIDE[j]}</text>
          </g>
        );
      })}
      {[1, 2, 3].map((k) => {
        // The names of the arcs 1 and 3 stand a little lower than the middle of the arc, where the picture is narrower.
        const m = onD(g, by(1 + (k === 2 ? 17 : 20) / g.R, turn([224, 0, 136][k - 1] * DEG)));
        return <g key={k} className={`cv-${LAG[k]}`}><path className={`cv-side${on("arc" in at && at.arc === k)}`} d={`M${line(arc([210, -30, 90][k - 1]))}`} /><text className="cv-arcname" x={m[0]} y={m[1] + 5} textAnchor="middle">arc {k}</text></g>;
      })}
      {ZETA.flatMap((_, j) => ends(j)).map((e, i) => { const q = onD(g, e); return <circle key={i} className="cv-dot" cx={q[0]} cy={q[1]} r={3.2} />; })}
      <path ref={mark("ray")} className="cv-ray" />
    </g>
  );
}
