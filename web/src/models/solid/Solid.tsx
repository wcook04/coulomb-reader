// The associahedron, turned by hand, with the broken disk of the face, edge or corner that is lit. In the second scene the hexagon and the
// pentagon are inside it. React draws the marks once for each width. A movement writes their places straight into the SVG (`draw`).
import { useCallback, useEffect, useLayoutEffect, useMemo, useRef, useState, type KeyboardEvent, type PointerEvent, type ReactNode } from "react";
import type { Scene } from "../../types";
import { reducedMotion } from "../../theme";
import { Play, Says, arrows, capture, place, useBox, usePlay } from "../kit";
import { CORNERS, CURVE, DIAGONALS, EDGES, FACE, FRONT, POINT, SECTION, away, broken, camera, dot, ends, facing, hull, inside, isSquare, key, mid, reach, room, seen, splitting, stack, type Broken, type Diagonal, type P2, type P3, type Surface, type View } from "./model";
import { FACES, SURFACES, centreOf, find, pair, sentence, sideOf, type Piece } from "./pieces";
import "./solid.css";

const px = (x: number) => x.toFixed(2), path = (ps: readonly P2[]) => `M${ps.map((p) => `${px(p[0])} ${px(p[1])}`).join("L")}Z`;
const clamp = (x: number, a: number, b: number) => Math.min(b, Math.max(a, x)), rad = Math.PI / 180;
/** The ring under the solid, a little lower than its lowest corner. Its knob is in front when the solid is seen from the front. */
const RING = 0.72, FOOT = 1.95, KNOB: P3 = [0, -RING, -FOOT], SLOPE = 50;
const EDGE_AT = EDGES.map(ends), CORNER_AT = CORNERS.map((c) => POINT.get(key(c))!);
const PART = { up: SECTION.pentagon.corners.map((c) => c.at[0]).filter((p) => p[2] > -1e-7), down: SECTION.pentagon.corners.map((c) => c.at[0]).filter((p) => p[2] < 1e-7) };

// ---- Names
/** A name stands in its face, or to the left (-1) or right (1) of the solid with a line to its mark, or is not shown. */
type Spot = "in" | -1 | 1 | "off";
interface Name { id: string; of?: Surface; text: ReactNode; wide: number; mark: string }
const em = (s: string) => [...s].reduce((n, c) => n + (c === "|" ? 0.28 : "()".includes(c) ? 0.39 : c > "9" ? 0.72 : 0.5), 0);
const name = (id: string, s: string, mark = id, of?: Surface, text: ReactNode = s): Name => ({ id, of, text, wide: em(s), mark });
const letter = (s: string) => name(s, s, "", undefined, <tspan className="mo-it">{s}</tspan>);
/** L and R are the corners with these letters in the figure. */
const LETTERS: Record<string, P3> = { L: POINT.get("23 56 234")!, R: POINT.get("12 45 345")! };
const NAMES: Record<"faces" | "surfaces", Name[]> = {
  faces: [...DIAGONALS.map((f) => name(f, splitting(f))), letter("L"), letter("R")],
  surfaces: [...SECTION.hexagon.sides.filter((s) => s.on.length === 2).map((s) => name(pair(s.on), pair(s.on), sideOf("hexagon", key(s.on)), "hexagon")), ...SECTION.pentagon.sides.map((s) => name(s.on[0], splitting(s.on[0]), sideOf("pentagon", s.on[0]), "pentagon"))],
};
interface Placed { spot: Spot; alpha: number; x: number; y: number }

// ---- Sizes
function layout(w: number, tall: number) {
  const wide = w >= 420, k = w >= 620 ? 1.1 : 1, font = 15 * k, side = 3.28 * font + 9, high = clamp(tall * (w >= 620 ? 0.39 : 0.35), 272, 390);
  const s = wide ? Math.min((high - 20) / 3.78, ((w - 138) / 2 - side) / 1.25) : clamp((w / 2 - side) / 1.25, 50, 72);
  const cy = 10 + 1.7 * s, foot = Math.round(cy + 2.08 * s + 10), block = wide ? 2 * (1.25 * s + side) : w, free = w - block - 6;
  // The radius for 1, 2, 3 or 4 disks. Only with up to three disks can a number stand at the left or the right end.
  const r = [1, 2, 3, 4].map((n) => (wide ? Math.min(n < 4 ? 34 : 27, n < 4 ? (free - 30) / (2 * n) : (free - 12) / 8) : [26, 26, 20, 17][n - 1])), field = wide ? [Math.min(free / 2 + 2, 8 * 17 + 24), 2 * r[3] + 20, 2 * r[3] + 58 + 2 * font] : [4 * r[1] + 20, 50, 50];
  return { w, wide, font, s, cx: block / 2, cy, foot, H: wide ? foot : foot + 102, r, field, disks: wide ? ([block + (w - block) / 2, foot / 2 - 14] as P2) : ([w / 2, foot + 54] as P2) };
}
type Layout = ReturnType<typeof layout>;

/** Where the tour of Play is, by the part t of one turn: the faces, or the sides of the surfaces, that are then in front. */
const TOUR: Record<"faces" | Surface | "both", string[]> = {
  faces: ["123", "56", "23", "234", "34", "61", "345", "45", "12"],
  hexagon: ["123", "23 56", "234", "34 61", "345", "12 45"].map((s) => sideOf("hexagon", s)),
  pentagon: ["56", "23", "61", "45", "12"].map((s) => sideOf("pentagon", s)),
  both: [["pentagon", "56"], ["hexagon", "23 56"], ["pentagon", "23"], ["hexagon", "34 61"], ["pentagon", "61"], ["pentagon", "45"], ["hexagon", "12 45"], ["pentagon", "12"]].map(([of, s]) => sideOf(of as Surface, s)),
};

export function Solid({ scene }: { scene: Scene }) {
  const which = scene === "surfaces" ? "surfaces" : "faces", all = which === "faces" ? FACES : SURFACES, names = NAMES[which];
  const [root, box] = useBox<HTMLElement>(), g = useMemo(() => (box.w ? layout(Math.min(box.w, 760), box.tall) : undefined), [box]);
  const marks = useRef(new Map<string, Element>()), view = useRef<View>({ ...FRONT }), placed = useRef(new Map<string, Placed>()), then = useRef(0);
  const [chosen, choose] = useState(which === "faces" ? "12" : "curve"), [hover, setHover] = useState<string>(), [tour, setTour] = useState<string>();
  const [on, setOn] = useState<Record<Surface, boolean>>({ hexagon: true, pentagon: true }), both = on.hexagon && on.pentagon;
  const open = useMemo(() => all.filter((p) => !p.of || on[p.of]), [all, on]), shown = find(all, tour ?? hover ?? chosen);
  const mark = (key: string) => (el: Element | null) => { if (el) marks.current.set(key, el); else marks.current.delete(key); };
  const state = useRef({ shown, on }); state.current = { shown, on };

  /** Puts everything where the view has it. Returns whether a name is still on its way. */
  const draw = useCallback((): boolean => {
    if (!g) return false;
    const { x: cx, y: cy, w } = camera(view.current), to = (p: P3): P2 => [g.cx + g.s * dot(cx, p), g.cy + g.s * dot(cy, p)];
    const put = (key: string, at: Record<string, string | number>) => { const el = marks.current.get(key); if (el) for (const a in at) el.setAttribute(a, String(at[a])); };
    const line = (key: string, [p, q]: readonly P2[], more: Record<string, string | number> = {}) => put(key, { x1: px(p[0]), y1: px(p[1]), x2: px(q[0]), y2: px(q[1]), ...more });
    const { shown: lit, on: open } = state.current, flat = {} as Record<Diagonal, P2[]>, front = {} as Record<Diagonal, number>;
    for (const f of DIAGONALS) {
      flat[f] = FACE[f].map(to); front[f] = facing(f, w);
      put(`face ${f}`, { d: path(flat[f]), "data-back": front[f] > 0 ? "" : "true" });
    }
    EDGES.forEach((e, i) => {
      const at = EDGE_AT[i].map(to), here = seen(e, w), heavy = which === "faces" ? Math.max(0, ...e.filter(isSquare).map((f) => clamp(front[f] * 9, 0, 1))) : 0;
      line(`edge ${i}`, at, { visibility: here ? "visible" : "hidden", "stroke-width": px((which === "faces" ? 1.4 : 1.1) + 1.5 * heavy) });
      line(`hidden ${i}`, at, { visibility: here ? "hidden" : "visible" });
    });
    const outline = hull(CORNER_AT.map(to)), ring = g.s * RING, foot = to([0, 0, -FOOT]), se = Math.sin(view.current.el * rad);
    // ---- The ring: its farther half is drawn first, under the solid.
    const ry = Math.max(0.01, Math.abs(ring * se)), half = (sweep: 0 | 1) => `M${px(foot[0] - ring)} ${px(foot[1])}A${px(ring)} ${px(ry)} 0 0 ${sweep} ${px(foot[0] + ring)} ${px(foot[1])}`;
    put("ring far", { d: half(se > 0 ? 1 : 0) }); put("ring near", { d: half(se > 0 ? 0 : 1) });
    const turned = ((((-view.current.az + 180) % 360) + 360) % 360) - 180, knob = to(KNOB);
    put("knob", { transform: `translate(${px(knob[0])} ${px(knob[1])})`, "aria-valuenow": Math.round(turned), "aria-valuetext": `In front: ${DIAGONALS.filter((f) => front[f] > 0.05).map(splitting).join(", ")}` });
    // ---- The surfaces. Seen from above, the part of the pentagon under the hexagon is drawn first, and the part above it last.
    if (which === "surfaces") {
      put("surface hexagon", { d: path(SECTION.hexagon.corners.map((c) => to(c.at[0]))) });
      put("surface far", { d: path((se > 0 ? PART.down : PART.up).map(to)) }); put("surface near", { d: path((se > 0 ? PART.up : PART.down).map(to)) });
      for (const s of SURFACES) if (s.kind === "side") line(s.id, s.at.map(to), { "data-back": seen(s.on, w) ? "" : "true" });
      const c = CURVE.map(to); line("curve", c);
      c.forEach((p, i) => put(`end ${i}`, { cx: px(p[0]), cy: px(p[1]) }));
      const n = Math.hypot(c[1][0] - c[0][0], c[1][1] - c[0][1]) || 1, side = c[1][0] >= c[0][0] ? 1 : -1;
      put("y", { x: px((c[0][0] + c[1][0]) / 2 + (side * 11 * (c[1][1] - c[0][1])) / n), y: px((c[0][1] + c[1][1]) / 2 - (side * 11 * (c[1][0] - c[0][0])) / n + 3) });
    }
    // ---- What is lit
    const edge = lit.kind === "edge" ? ends(lit.on) : lit.at.length > 1 ? lit.at : undefined, tip = lit.kind === "corner" ? POINT.get(lit.id)! : lit.kind === "tip" ? lit.at[0] : undefined;
    if (edge) line("band", edge.map(to)); if (tip) { const p = to(tip); put("spot", { cx: px(p[0]), cy: px(p[1]) }); }
    put("band", { visibility: edge ? "visible" : "hidden" }); put("spot", { visibility: tip ? "visible" : "hidden" });

    // ---- The names
    const now = performance.now(), dt = reducedMotion() ? 1e9 : Math.min(50, now - then.current), h = g.font + 3, list = names.filter((n) => !n.of || open[n.of]);
    then.current = now;
    let busy = false;
    const want = new Map<string, { spot: Spot; at: P2; to: P2; up: number }>(), mean = to([0, 0, 0]);
    /** Whether a name here would be under the knob. */
    const under = (p: P2, wide: number) => Math.abs(p[0] - knob[0]) < wide / 2 + 20 && Math.abs(p[1] - knob[1]) < h / 2 + 8;
    for (const n of list) {
      const old = placed.current.get(n.id)?.spot, wpx = n.wide * g.font;
      let spot: Spot, at: P2, target: P2;
      if (which === "faces" && !LETTERS[n.id]) {
        const f = n.id, r = room(flat[f], wpx, g.font * 0.8);
        at = target = r.at;
        // Once it is in the face it stays there a little longer than it would need to get in, so that it does not go to and fro.
        spot = front[f] < (old === "off" || !old ? 0.16 : 0.1) ? "off" : r.spare > (old === "in" ? 0.5 : 2.5) && !under(r.at, wpx) ? "in" : sideways(target[0] - g.cx, old);
      } else if (LETTERS[n.id]) {
        at = target = to(LETTERS[n.id]);
        const rim = Math.min(...outline.map((a, i) => away(target, a, outline[(i + 1) % outline.length])));
        spot = rim > (old === "off" || !old ? 0.5 : 2) || !seen(n.id === "L" ? ["23", "56", "234"] : ["12", "45", "345"], w) ? "off" : Math.abs(target[0] - g.cx) < 20 ? "off" : target[0] < g.cx ? -1 : 1;
      } else {
        const p = find(SURFACES, n.mark), c = centreOf(p), ahead = dot(c, w);
        target = to(c); at = target;
        if (n.of === "hexagon") {
          // In front of the axis or behind it, the name stands under the side or above it. Otherwise it stands beside the solid.
          const near = Math.abs(target[0] - g.cx) < (old === "in" ? 0.46 : 0.4) * g.s;
          spot = near ? "in" : target[0] < g.cx ? -1 : 1;
          // It stands nearer to the right end, where the corner of the pentagon is not in its way.
          if (near) { const [a, b] = p.at.map(to), t = 0.24 * Math.sign(b[0] - a[0]); target = [target[0] + t * (b[0] - a[0]), target[1] + t * (b[1] - a[1])]; }
          const c2 = CURVE.map(to), yx = (c2[0][0] + c2[1][0]) / 2, yy = (c2[0][1] + c2[1][1]) / 2 - 8, by = Math.sign(ahead) * (se > 0 ? 1 : -1) * (h * 0.72);
          // Where the letter y is, which happens when the hexagon is seen from its edge, the name goes to the other side of its line.
          at = [target[0], target[1] + (Math.abs(target[0] - yx) < 26 && Math.abs(target[1] + by - yy) < 15 ? -by : by)];
        } else spot = sideways(target[0] - g.cx, old);
      }
      want.set(n.id, { spot, at, to: target, up: 0 });
    }
    for (const side of [-1, 1] as const) {
      const here = list.filter((n) => (want.get(n.id)!).spot === side), ys = stack(here.map((n) => { const y = want.get(n.id)!.to[1]; return y + (n.wide < 1 || n.of === "hexagon" ? 0 : n.of && y < mean[1] ? 0.8 : 0.34) * (y - mean[1]); }), h + 1, h / 2 + (g.wide && which === "surfaces" ? 42 : 2), g.foot - h / 2 - 2);
      here.forEach((n, i) => {
        const y = ys[i], q = want.get(n.id)!; let x = reach(outline, y - h / 2, y + h / 2, side);
        if (!Number.isFinite(x)) x = g.cx;
        // The ring is in the way of a name that is as low as it.
        if (y + h / 2 > foot[1] - ry - 4) x = side * Math.max(side * x, side * (g.cx + side * (ring + 6)));
        q.at = [clamp(x + side * (7 + (n.wide * g.font) / 2), (n.wide * g.font) / 2, 2 * g.cx - (n.wide * g.font) / 2), y];
      });
    }
    // A name at a side of the hexagon goes to the other side of its line where a name beside the solid is in its way.
    for (const n of list) {
      const q = want.get(n.id)!;
      if (q.spot === "in" && n.of && list.some((m) => { const o = want.get(m.id)!; return typeof o.spot === "number" && Math.abs(o.at[0] - q.at[0]) < ((m.wide + n.wide) * g.font) / 2 + 4 && Math.abs(o.at[1] - q.at[1]) < h; })) q.at = [q.at[0], 2 * q.to[1] - q.at[1]];
    }
    for (const n of names) {
      const q = want.get(n.id) ?? { spot: "off" as Spot, at: [0, 0] as P2, to: [0, 0] as P2 }, new_ = !placed.current.has(n.id);
      const p = placed.current.get(n.id) ?? { spot: q.spot, alpha: q.spot === "off" ? 0 : 1, x: q.at[0], y: q.at[1] };
      if (new_) placed.current.set(n.id, p);
      // To another place a name goes unseen: it fades, and appears there.
      if (p.spot !== q.spot) { p.alpha = Math.max(0, p.alpha - dt / 110); if (p.alpha <= 0 || p.spot === "off") { p.spot = q.spot; p.alpha = 0; [p.x, p.y] = q.at; } busy ||= p.spot !== "off" || q.spot !== "off"; }
      else if (p.spot !== "off") {
        if (p.alpha < 1) { p.alpha = Math.min(1, p.alpha + dt / 150); busy = true; }
        // In a face the name moves with it. Beside the solid it follows a little later, so that two names change places smoothly.
        const e = p.spot === "in" && which === "faces" ? 1 : 1 - Math.exp(-dt / 60);
        p.x += e * (q.at[0] - p.x); p.y += e * (q.at[1] - p.y);
        if (Math.hypot(q.at[0] - p.x, q.at[1] - p.y) > 0.3) busy = true; else [p.x, p.y] = q.at;
      }
      const side = typeof p.spot === "number" && p.spot === q.spot && n.wide > 1 ? p.spot : 0, a = p.spot === "off" ? 0 : p.alpha;
      put(`name ${n.id}`, { x: px(p.x), y: px(p.y + g.font * 0.33), opacity: px(a), "data-in": String(p.spot === "in"), visibility: a ? "visible" : "hidden" });
      put(`lead ${n.id}`, { x1: px(p.x - (side * n.wide * g.font) / 2 - side * 2), y1: px(p.y), x2: px(q.to[0]), y2: px(q.to[1]), opacity: px(side ? a : 0) });
      put(`dot ${n.id}`, { cx: px(q.to[0]), cy: px(q.to[1]), opacity: px(side ? a : 0) });
    }
    return busy;
  }, [g, names, which]);

  // ---- One loop for what moves by itself: the swing after a drag, a turn to what the keys have chosen, and the names.
  const frame = useRef(0), motion = useRef<((now: number) => boolean) | undefined>(undefined);
  const wake = useCallback(() => {
    if (frame.current) return;
    const run = (now: number) => { frame.current = 0; if (motion.current && !motion.current(now)) motion.current = undefined; if (draw() || motion.current) frame.current = requestAnimationFrame(run); };
    frame.current = requestAnimationFrame(run);
  }, [draw]);
  const show = useCallback(() => { if (draw()) wake(); }, [draw, wake]);
  useLayoutEffect(() => { placed.current.clear(); }, [g]);
  useLayoutEffect(show, [show, shown, on]);
  useEffect(() => () => { cancelAnimationFrame(frame.current); frame.current = 0; }, [wake]);
  const turn = (az: number, el: number) => { view.current = { az, el: clamp(el, -SLOPE, SLOPE) }; };
  const glide = (az: number, el: number) => {
    const from = { ...view.current }, d = ((((az - from.az + 180) % 360) + 360) % 360) - 180, start = performance.now();
    if (reducedMotion()) { turn(from.az + d, el); return show(); }
    motion.current = (now) => { const u = clamp((now - start) / 520, 0, 1), e = u * u * (3 - 2 * u); turn(from.az + e * d, from.el + e * (el - from.el)); return u < 1; };
    wake();
  };

  const stops = TOUR[which === "faces" ? "faces" : both ? "both" : on.hexagon ? "hexagon" : "pentagon"], from = useRef<View>({ ...FRONT });
  const still = reducedMotion(), N = stops.length;
  // One turn to the left. The pieces light in the order in which they come to the front.
  const at = (t: number) => { turn(from.current.az - 360 * t, from.current.el); const turned = (((FRONT.az - view.current.az) / 360) % 1) + 2; setTour(t >= 1 ? undefined : stops[Math.floor(((turned + (which === "faces" ? 1 / 24 : both ? 0 : on.hexagon ? 1 / 12 : 0)) % 1) * N)]); show(); };
  const { playing, play, stop } = usePlay(still ? [...stops.map(() => 0), 0] : [1400 * N], (leg, t) => at(still ? (leg === N ? 1 : (leg + 0.2) / N) : t));
  const halt = useCallback(() => { stop(); motion.current = undefined; setTour(undefined); }, [stop]);
  const start = () => { if (playing) return halt(); halt(); setHover(undefined); from.current = { ...view.current }; play(); };

  // ---- Pointing and dragging
  const pick = (p: P2, near: number): string | undefined => {
    if (!g) return;
    const { x: cx, y: cy, w } = camera(view.current), to = (q: P3): P2 => [g.cx + g.s * dot(cx, q), g.cy + g.s * dot(cy, q)];
    const nearest = (ps: readonly { id: string; at: readonly P3[] }[], within: number) => ps.map((q) => ({ id: q.id, d: away(p, to(q.at[0]), to(q.at[q.at.length - 1])) })).filter((q) => q.d < within).sort((a, b) => a.d - b.d)[0]?.id;
    if (which === "faces") {
      const corner = nearest(CORNERS.map((c, i) => ({ id: key(c), at: [CORNER_AT[i]], on: c })).filter((c) => seen(c.on, w)), near + 2);
      return corner ?? nearest(EDGES.map((e, i) => ({ id: key(e), at: EDGE_AT[i], on: e })).filter((e) => seen(e.on, w)), near) ?? DIAGONALS.find((f) => facing(f, w) > 0 && inside(p, FACE[f].map(to)));
    }
    const tips = open.filter((q) => q.kind === "tip"), sides = open.filter((q) => q.kind === "side" || q.kind === "curve");
    return nearest(tips.filter((q) => seen(q.on, w)), near) ?? nearest(sides, near) ?? [...(w[2] > 0 ? (["up", "hexagon", "down"] as const) : (["down", "hexagon", "up"] as const))].map((k) => (k === "hexagon" ? { of: k, at: SECTION.hexagon.corners.map((c) => c.at[0]) } : { of: "pentagon" as Surface, at: PART[k] })).find((q) => on[q.of] && inside(p, q.at.map(to)))?.of;
  };
  const held = useRef<{ x: number; y: number; at: View; by: number; moved: boolean; past: [number, number, number][] } | undefined>(undefined);
  const down = (e: PointerEvent<SVGSVGElement>) => {
    if (e.button || !g) return;
    halt();
    const [x, y] = place(e), knob = (e.target as Element).closest("[data-knob]"), behind = dot(KNOB, camera(view.current).w) + FOOT * Math.sin(view.current.el * rad) < 0;
    // The front of the solid goes with the pointer. The knob is nearer to the axis, and behind it the other way round.
    held.current = { x, y, at: { ...view.current }, by: knob ? (behind ? -1 : 1) / (RING * g.s) : 1 / (1.12 * g.s), moved: false, past: [] };
    capture(e); e.currentTarget.dataset.held = ""; e.currentTarget.dataset.pressed = "";
    if (e.pointerType !== "touch") e.preventDefault();
    if (knob) (marks.current.get("knob") as SVGGElement).focus({ preventScroll: true });
  };
  const moveTo = (e: PointerEvent<SVGSVGElement>) => {
    const [x, y] = place(e), h = held.current;
    if (!h) { if (e.pointerType !== "touch" && !playing) { const p = pick([x, y], 8); setHover(p); } return; }
    if (!h.moved && Math.hypot(x - h.x, y - h.y) < 4) return;
    if (!h.moved) { h.moved = true; h.x = x; h.y = y; }
    turn(h.at.az - ((x - h.x) * h.by) / rad, h.at.el + (e.pointerType === "touch" ? 0 : ((y - h.y) * Math.abs(h.by)) / rad));
    h.past = [...h.past.filter((q) => e.timeStamp - q[0] < 90), [e.timeStamp, view.current.az, view.current.el]];
    show();
  };
  const drop = (e: PointerEvent<SVGSVGElement>) => {
    const h = held.current;
    held.current = undefined; delete e.currentTarget.dataset.held;
    if (!h || !g) return;
    if (!h.moved) { const p = e.type === "pointerup" ? pick(place(e), e.pointerType === "touch" ? 15 : 8) : undefined; if (p) choose(p); return; }
    const a = h.past[0], b = h.past[h.past.length - 1], ms = b ? b[0] - a[0] : 0;
    if (e.type !== "pointerup" || reducedMotion() || ms < 12 || e.timeStamp - b[0] > 60) return;
    let va = clamp((b[1] - a[1]) / ms, -0.35, 0.35), ve = clamp((b[2] - a[2]) / ms, -0.2, 0.2), last = performance.now();
    motion.current = (now) => { const dt = clamp(now - last, 0, 40), slow = Math.exp(-dt / 190); last = now; turn(view.current.az + va * dt, view.current.el + ve * dt); va *= slow; ve *= slow; return Math.hypot(va, ve) > 0.004; };
    wake();
  };
  const leave = () => { if (!held.current) setHover(undefined); };
  const turnKeys = (e: KeyboardEvent) => {
    const d = arrows(e, 4);
    if (d) { halt(); turn(view.current.az - d[0], view.current.el + d[1]); show(); }
    else if (e.key === "Home") { e.preventDefault(); e.stopPropagation(); halt(); glide(FRONT.az, FRONT.el); } else return;
    marks.current.get("picture")!.removeAttribute("data-pressed");
  };
  const pieceKeys = (e: KeyboardEvent) => {
    const d = arrows({ ...e, key: e.key, shiftKey: false, preventDefault: () => e.preventDefault(), stopPropagation: () => e.stopPropagation() } as KeyboardEvent, 1), i = open.findIndex((p) => p.id === chosen), n = open.length;
    const k = d ? i + d[0] - d[1] : e.key === "Home" ? 0 : e.key === "End" ? n - 1 : undefined;
    if (k === undefined) return;
    if (!d) { e.preventDefault(); e.stopPropagation(); }
    halt(); setHover(undefined); marks.current.get("picture")!.removeAttribute("data-pressed");
    const p = open[(k + n) % n];
    choose(p.id);
    // What is hidden is turned to the front.
    if (p.on.length && !p.on.every((f) => facing(f, camera(view.current).w) > 0.1)) {
      const c = mid(p.kind === "face" ? FACE[p.on[0]] : p.kind === "edge" ? ends(p.on) : p.kind === "corner" ? [POINT.get(p.id)!] : p.at);
      if (Math.hypot(c[0], c[1]) > 0.1) glide(Math.atan2(c[1], c[0]) / rad + 90, clamp((Math.atan2(c[2], Math.hypot(c[0], c[1])) / rad) * 0.8, -40, 40) || 15);
    }
  };
  const toggle = (s: Surface) => {
    const other: Surface = s === "hexagon" ? "pentagon" : "hexagon", next = on[s] && !on[other] ? { hexagon: s !== "hexagon", pentagon: s !== "pentagon" } : { ...on, [s]: !on[s] };
    halt(); setHover(undefined); setOn(next as Record<Surface, boolean>);
    // What is lit says which surface has come, or what the two have in common.
    choose(next.hexagon && next.pentagon ? "curve" : next.hexagon ? "hexagon" : "pentagon");
  };

  const say = sentence(shown, both);
  return (
    <figure className="mo so" ref={root} data-scene={scene} style={g && ({ "--so-font": `${g.font}px`, "--so-high": `${g.H}px` } as React.CSSProperties)} aria-label={which === "faces" ? "The associahedron, and the broken disk of one of its faces, edges or corners" : "The associahedron with the hexagon and the pentagon inside it, and the broken disk of what is lit"}>
      {g && <div className="so-stage" data-wide={g.wide || undefined}>
        <svg ref={mark("picture")} className="so-picture" width={g.w} height={g.H} viewBox={`0 0 ${g.w} ${g.H}`} onPointerDown={down} onPointerMove={moveTo} onPointerUp={drop} onPointerCancel={drop} onPointerLeave={leave}>
          <path ref={mark("ring far")} className="so-ring so-ring--far" />
          {DIAGONALS.map((f) => <path key={f} ref={mark(`face ${f}`)} className="so-face" data-lit={which === "surfaces" ? undefined : shown.on.includes(f) ? (shown.kind === "face" ? "all" : "part") : undefined} />)}
          {EDGES.map((_, i) => <line key={i} ref={mark(`hidden ${i}`)} className="so-hidden" />)}
          {which === "surfaces" && ([["far", "pentagon"], ["hexagon", "hexagon"], ["near", "pentagon"]] as const).map(([k, of]) => <path key={k} ref={mark(`surface ${k}`)} className="so-surface" data-of={of} data-off={on[of] ? undefined : ""} data-lit={shown.id === of ? "" : undefined} />)}
          <line ref={mark("band")} className="so-band" /><circle ref={mark("spot")} className="so-spot" r={9} />
          {EDGES.map((_, i) => <line key={i} ref={mark(`edge ${i}`)} className="so-edge" />)}
          {which === "surfaces" && <>
            {SURFACES.filter((p) => p.kind === "side").map((p) => <line key={p.id} ref={mark(p.id)} className="so-side" data-off={on[p.of!] ? undefined : ""} />)}
            <line ref={mark("curve")} className="so-curve" />{CURVE.map((_, i) => <circle key={i} ref={mark(`end ${i}`)} className="so-end" r={4} />)}
          </>}
          {names.map((n) => <g key={n.id} className="so-name">{n.wide > 1 && <><line ref={mark(`lead ${n.id}`)} className="so-lead" />{which === "faces" && <circle ref={mark(`dot ${n.id}`)} className="so-dot" r={2} />}</>}</g>)}
          {names.map((n) => <text key={n.id} ref={mark(`name ${n.id}`)} className="so-text" data-lit={which === "faces" && shown.on.includes(n.id) ? (shown.kind === "face" ? "all" : "part") : undefined} textAnchor="middle">{n.text}</text>)}
          {which === "surfaces" && <text ref={mark("y")} className="so-y" textAnchor="middle"><tspan className="mo-it">y</tspan></text>}
          <path ref={mark("ring near")} className="so-ring" />
          <g ref={mark("knob")} data-knob="" className="mo-knob so-knob" role="slider" tabIndex={0} aria-label="Turn the solid" aria-valuemin={-180} aria-valuemax={180} aria-valuenow={0} onKeyDown={turnKeys}>
            <circle className="mo-reach" r={20} /><path className="so-way" d="M-12 -4.5l-6 4.5l6 4.5zM12 -4.5l6 4.5l-6 4.5z" /><circle className="mo-ring" r={6.5} />
          </g>
          <g className="so-broken" role="slider" tabIndex={0} aria-label={which === "faces" ? "Face, edge or corner" : "Surface, side, corner or curve"} aria-valuemin={1} aria-valuemax={open.length} aria-valuenow={Math.max(1, open.findIndex((p) => p.id === shown.id) + 1)} aria-valuetext={say} onKeyDown={pieceKeys}>
            <rect className="so-focus" x={g.disks[0] - g.field[0]} y={g.disks[1] - g.field[1]} width={2 * g.field[0]} height={g.field[1] + g.field[2]} rx={6} />
            <Disks piece={shown} g={g} />
          </g>
        </svg>
        <div className="so-tools">
          {which === "surfaces" && <div className="so-switch" role="group" aria-label="Surfaces shown">{(["hexagon", "pentagon"] as const).map((s) => <button key={s} type="button" className="control" aria-pressed={on[s]} onClick={() => toggle(s)}>{s === "hexagon" ? "Hexagon" : "Pentagon"}</button>)}</div>}
          <Play playing={playing} onClick={start} />
        </div>
      </div>}
      <Says quiet={playing} lines={box.w < 420 ? 3 : 2}>{maths(say)}</Says>
    </figure>
  );
}
/** To the left or the right of the solid. Near the middle a name stays on its side. */
const sideways = (dx: number, old?: Spot): Spot => (dx < (old === -1 ? 14 : old === 1 ? 5 : 9) ? -1 : 1);
/** Splittings, numbers and letters of the mathematics in the sentence. */
const maths = (s: string): ReactNode[] => s.split(/(\d+\|\d+|\(\d\d\)|[𝒟𝒮]|t₁∘s|\by\b|\b\d\b)/u).map((p, i) => (i % 2 === 0 ? p : <span key={i} className="so-math">{p === "𝒟" || p === "𝒮" ? <span className="mo-cal">{p === "𝒟" ? "D" : "S"}</span> : p === "y" ? <i className="mo-it">y</i> : p === "t₁∘s" ? <><i className="mo-it">t</i><sub>1</sub>∘<i className="mo-it">s</i></> : p}</span>));

// ---- The broken disk
/** Each new disk comes out of the old ones that had its marked points: a disk splits, or two become one. */
function Disks({ piece, g }: { piece: Piece; g: Layout }) {
  const root = useRef<SVGGElement>(null), now = useRef<{ fs: readonly Diagonal[]; b: Broken; r: number } | undefined>(undefined);
  const word = key(piece.on);
  useLayoutEffect(() => {
    const el = root.current!, fs = word ? word.split(" ") : [], b = broken(fs), was = now.current, end = g.r[b.disks.length - 1];
    const old = was?.b ?? b, pairs: [P2, P2][] = [], shares = (p: number[], q: number[]) => p.some((x) => q.includes(x));
    b.disks.forEach((d) => { const from = old.disks.filter((o) => shares(o.points, d.points)); (from.length ? from : [old.disks.find((o) => !o.points.length) ?? old.disks[0]]).forEach((o) => pairs.push([o.at, d.at])); });
    old.disks.forEach((o) => { if (!b.disks.some((d) => shares(o.points, d.points))) pairs.push([o.at, (b.disks.find((d) => !d.points.length) ?? b.disks[0]).at]); });
    const rims = [...el.querySelectorAll(".so-rim")], fills = [...el.querySelectorAll(".so-disk")], dots = [...el.querySelectorAll(".so-point")], nodes = [...el.querySelectorAll(".so-node")];
    const put = (e: number) => {
      const first = was?.r ?? end, r = first + e * (end - first);
      const mix = (p: P2, q: P2): P2 => [p[0] + e * (q[0] - p[0]), p[1] + e * (q[1] - p[1])];
      rims.forEach((_, i) => { const p = pairs[i], here = p && (e < 1 || pairs.findIndex((q) => q[1][0] === p[1][0] && q[1][1] === p[1][1]) === i); for (const c of [rims[i], fills[i]]) { c.setAttribute("visibility", here ? "visible" : "hidden"); if (here) { const [x, y] = mix(...p); c.setAttribute("r", px(r)); c.setAttribute("cx", px(r * x)); c.setAttribute("cy", px(r * y)); } } });
      dots.forEach((d, i) => { const p = mix(old.points[i].at, b.points[i].at), o = mix(old.points[i].out, b.points[i].out), l = Math.hypot(...o) || 1; d.setAttribute("transform", `translate(${px(r * p[0])} ${px(r * p[1])})`); const t = d.querySelector("text")!; t.setAttribute("x", px((11 * o[0]) / l)); t.setAttribute("y", px((11 * o[1]) / l + 5)); });
      nodes.forEach((n, i) => { const f = DIAGONALS[i], k = fs.indexOf(f), j = was ? was.fs.indexOf(f) : k, p = k < 0 ? undefined : j < 0 ? b.nodes[k] : mix(old.nodes[j], b.nodes[k]); n.setAttribute("visibility", p ? "visible" : "hidden"); if (p) { const z = j < 0 ? e : 1; n.setAttribute("transform", `translate(${px(r * p[0])} ${px(r * p[1])}) scale(${px(z)})`); } });
    };
    // What is drawn at the part e of the way, from which the next change starts when it comes before the end of this one.
    const keep = (e: number) => {
      const mix = (p: P2, q: P2): P2 => [p[0] + e * (q[0] - p[0]), p[1] + e * (q[1] - p[1])], first = was?.r ?? end;
      now.current = { fs, r: first + e * (end - first), b: {
        disks: b.disks.map((d) => ({ ...d, at: mix(pairs.find((q) => q[1] === d.at)![0], d.at) })),
        points: b.points.map((p, i) => ({ at: mix(old.points[i].at, p.at), out: mix(old.points[i].out, p.out) })),
        nodes: b.nodes.map((p, k) => { const j = was ? was.fs.indexOf(fs[k]) : -1; return j < 0 ? p : mix(old.nodes[j], p); }),
      } };
    };
    if (!was || was.fs.join() === fs.join() || reducedMotion()) { keep(1); return put(1); }
    const start = performance.now(); let id = 0;
    const run = (t: number) => { const u = clamp((t - start) / 300, 0, 1); const e = 1 - (1 - u) ** 3; put(e); keep(e); if (u < 1) id = requestAnimationFrame(run); };
    put(0); keep(0); id = requestAnimationFrame(run);
    return () => cancelAnimationFrame(id);
  }, [word, g.r]);
  // Under the disks stand the names of the faces, as in panel (c). A corner with a disk in the middle of the others is two rows high.
  const on = piece.on.length, tall = on ? Math.max(...broken(piece.on).disks.map((d) => Math.abs(d.at[1]))) + 1 : 1, below = g.r[on] * tall + 38;
  const pool = Array.from({ length: 12 }, (_, i) => i);
  return (
    <g ref={root} transform={`translate(${px(g.disks[0])} ${px(g.disks[1])})`}>
      {pool.map((i) => <circle key={i} className="so-rim" />)}{pool.map((i) => <circle key={i} className="so-disk" />)}
      {[1, 2, 3, 4, 5, 6].map((k) => <g key={k} className="so-point"><circle r={2.6} /><text textAnchor="middle">{k}</text></g>)}
      {DIAGONALS.map((f) => <rect key={f} className="so-node" x={-3.5} y={-3.5} width={7} height={7} />)}
      {g.wide && <g key={word} className="so-under">{piece.on.map((f, i) => <text key={f} y={px(below + i * (g.font + 4))} textAnchor="middle">{splitting(f)}</text>)}</g>}
    </g>
  );
}
