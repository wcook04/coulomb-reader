// The point that moves along one boundary or one path in every panel of a figure at once. Its way comes from the source of the drawing:
// tools/live.py puts it into edition/figures/NAME.live.json. The time t counts stops: from k to k + rest(live) the point is at stop k + 1, and from
// there to k + 1 it goes along side k + 1. In a panel without a piece for that time it waits. The stops correspond to each other exactly.
// Between them the speed is the same everywhere on a side, which is a choice and not computed from the holomorphic map.
export type Spot = readonly [number, number];
export interface Track { /** "b", "b1", or with a row before it "a.y": of several rows only one is shown at a time. */ panel: string; /** Pieces by their time, "s1" for a side and "c1" for a stop. A piece has several lines where it crosses a dashed side. */ way: Record<string, Spot[][]> }
export interface Live {
  /** What the point moves along. */ name: string; closed?: boolean; /** 2 if two points half the way apart lie over one point of a disk. */ sheets?: 1 | 2;
  stops: { n: string; say: string }[]; sides: { role: string; say: string }[];
  box: [number, number, number, number]; tracks: Track[];
}
/** The part of a unit of time that is spent at a stop: long if a panel has a piece for it. */
export const rest = (l: Live): number => (l.tracks.some((t) => Object.keys(t.way).some((k) => k[0] === "c")) ? 0.42 : 0.12);
export const end = (l: Live): number => (l.closed ? l.stops.length : l.stops.length - 1 + rest(l));
/** A time inside the way: round a closed one, and at most the ends of an open one. */
export const within = (l: Live, t: number): number => { const n = end(l); return l.closed ? ((t % n) + n) % n : Math.min(n, Math.max(0, t)); };
/** Where the point is: at a stop, or on a side, and which part of it is done. */
export function at(l: Live, time: number): { key: string; i: number; u: number } {
  const t = within(l, time), r = rest(l), i = Math.min(l.stops.length - 1, Math.floor(t)), f = t - i;
  return f < r - 1e-9 || i >= l.sides.length ? { key: `c${i + 1}`, i, u: Math.min(1, f / r) } : { key: `s${i + 1}`, i, u: Math.max(0, (f - r) / (1 - r)) };
}
/** The rows of a figure whose panels repeat the same way for several cases. Most have one. */
export const rows = (l: Live): string[] => [...new Set(l.tracks.map((t) => row(t)))];
export const row = (t: Track): string => (t.panel.includes(".") ? t.panel.split(".")[0] : "");
/** The line under the figure gives a stop little room: its place for a time, and back. */
const AT = 0.16;
export function toLine(l: Live, time: number): number { const t = within(l, time), r = rest(l), i = Math.min(l.stops.length - 1, Math.floor(t)), f = t - i; return i + (i >= l.sides.length ? 0 : f < r ? (f / r) * AT : AT + ((f - r) / (1 - r)) * (1 - AT)); }
export function fromLine(l: Live, x: number): number { const r = rest(l), i = Math.min(l.stops.length - 1, Math.floor(x)), f = x - i; return i + (f < AT ? (f / AT) * r : r + ((f - AT) / (1 - AT)) * (1 - r)); }
/** The length of that line. */
export const line = (l: Live): number => (l.closed ? l.stops.length : l.stops.length - 1);
const long = (way: Spot[]): number => way.reduce((s, p, i) => (i ? s + Math.hypot(p[0] - way[i - 1][0], p[1] - way[i - 1][1]) : 0), 0);
/** The point at the part u of the length of a piece. */
export function along(piece: Spot[][], u: number): Spot {
  const all = piece.map(long);
  let d = Math.min(1, Math.max(0, u)) * all.reduce((a, b) => a + b, 0);
  for (let k = 0; k < piece.length; k++) {
    const way = piece[k];
    if (d > all[k] && k + 1 < piece.length) { d -= all[k]; continue; }
    for (let i = 1; i < way.length; i++) {
      const [p, q] = [way[i - 1], way[i]], s = Math.hypot(q[0] - p[0], q[1] - p[1]);
      if (d <= s || i === way.length - 1) { const v = s ? Math.min(1, d / s) : 0; return [p[0] + v * (q[0] - p[0]), p[1] + v * (q[1] - p[1])]; }
      d -= s;
    }
  }
  return piece[0][0];
}
/** The place on a track at a time. While there is no piece, it is the end of the last one, or the start of the first. */
export function spot(l: Live, track: Track, time: number): Spot {
  const a = at(l, time), now = track.way[a.key];
  if (now) return along(now, a.u);
  const order = l.stops.flatMap((_, i) => [`c${i + 1}`, `s${i + 1}`]), from = order.indexOf(a.key), n = order.length;
  for (let k = 1; k < n; k++) { const j = from - k; if (j < 0 && !l.closed) break; const was = track.way[order[(j + n) % n]]; if (was) { const last = was[was.length - 1]; return last[last.length - 1]; } }
  for (let k = 1; k < n; k++) { const next = track.way[order[(from + k) % n]]; if (next) return next[0][0]; }
  return [0, 0];
}
/** The way behind the point, as an SVG path. It is broken where the point jumps to the other dashed side. */
export function trail(l: Live, track: Track, time: number, back = 0.55, steps = 26): string {
  let d = "", last: Spot | undefined;
  const size = Math.max(l.box[2], l.box[3]);
  for (let k = steps; k >= 0; k--) {
    const t = time - (back * k) / steps;
    if (!l.closed && t < 0) continue;
    const p = spot(l, track, t);
    d += `${last && Math.hypot(p[0] - last[0], p[1] - last[1]) < size / 12 ? "L" : "M"}${p[0].toFixed(1)} ${p[1].toFixed(1)}`; last = p;
  }
  return d;
}
/** The time at which a track is nearest to a place, and how far it is then. Of two times that are equally near, the one closer to `now`. */
export function nearest(l: Live, p: Spot, now: number): { t: number; far: number; row: string } {
  const n = end(l), r = rest(l), steps = 48; let best = { t: now, far: Infinity, row: "", rank: Infinity };
  const apart = (t: number) => { const d = Math.abs(t - now); return l.closed ? Math.min(d, n - d) : d; };
  for (const track of l.tracks) for (const key of Object.keys(track.way)) {
    const i = Number(key.slice(1)) - 1, [from, for_] = key[0] === "c" ? [i, r] : [i + r, 1 - r];
    for (let k = 0; k <= steps; k++) {
      const u = k / steps, q = along(track.way[key], u), far = Math.hypot(q[0] - p[0], q[1] - p[1]), t = from + for_ * Math.min(u, 0.9999), rank = far + 2 * apart(t);
      if (rank < best.rank) best = { t, far, row: row(track), rank };
    }
  }
  return { t: best.t, far: best.far, row: best.row };
}
