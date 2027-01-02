// The pentagon of holomorphic maps y for t_1 s (Figure 12). Everything here is in the units of edition/figures/double-covers.tex:
// x = -arg y to the right, h = log|y| upwards, and the lines of T_1, T_2, T_3 have the slopes -M, vertical, M.
//
// THE LINES. Each T_k gives two parallel lines. The sides of the image lie on them as follows:
//   T_1:  (34) on h = 2.38 - Mx,   (61) on h = 1.834 - Mx      T_2:  (45) on x = 0,   (12) on x = 0.42
//   T_3:  (56) on h = 0.546 + Mx,  (23) on h = Mx
// The turning points lie on the lines of (61), (12) and (56), which are the lines that contain the sides of the small triangle. On these
// three lines we use one coordinate t: t = x on T_1 and T_3, and t = h on T_2.
export type Pt = readonly [x: number, h: number];
export type Line = 1 | 2 | 3;
export type Region = 1 | 2 | 3 | 4 | 5 | 6;
const M = 0.7, ONE = { far: 2.38, near: 1.834 }, TWO = { far: 0, near: 0.42 }, THREE = { far: 0, near: 0.546 };

/** The point with coordinate t on the line of (61), (12) or (56). */
export const on = (line: Line, t: number): Pt => (line === 1 ? [t, ONE.near - M * t] : line === 2 ? [TWO.near, t] : [t, THREE.near + M * t]);

// THE LIMITS, from the crossings of these lines. A line -M of height c and a line M of height d cross at x = (c - d)/2M.
//   On T_1, the line of (61):  L = crossing with (45), x = 0;  the corner 1, x = 0.42;  the corner 6, x = (1.834 - 0.546)/1.4 = 0.92;
//                              R = crossing with (23), x = 1.834/1.4 = 1.31.
//   On T_2, the line of (12):  X = crossing with (56), h = 0.546 + 0.7*0.42 = 0.84;  the corner 1, h = 1.834 - 0.294 = 1.54;
//                              Q = crossing with (34), h = 2.38 - 0.294 = 2.086.
//   On T_3, the line of (56):  X, x = 0.42;  the corner 6, x = 0.92;  P = crossing with (34), x = (2.38 - 0.546)/1.4 = 1.31.
const meet = (c: number, d: number) => (c - d) / (2 * M);
export const T1 = { L: TWO.far, one: TWO.near, six: meet(ONE.near, THREE.near), R: meet(ONE.near, THREE.far) };
export const T2 = { X: on(3, TWO.near)[1], one: on(1, TWO.near)[1], Q: ONE.far - M * TWO.near };
export const T3 = { X: TWO.near, six: T1.six, P: meet(ONE.far, THREE.near) };
export const CORNERS: Record<1 | 2 | 3 | 4 | 5 | 6, Pt> = {
  1: on(1, T1.one), 2: [TWO.near, M * TWO.near], 3: [meet(ONE.far, THREE.far), M * meet(ONE.far, THREE.far)], 4: [0, ONE.far], 5: [0, THREE.near], 6: on(1, T1.six),
};
/** The five points at which a turning point reaches another side of the image. */
export const NODES = { X: on(2, T2.X), P: on(3, T3.P), Q: on(2, T2.Q), R: on(1, T1.R), L: on(1, T1.L) };
export const TRIANGLE: readonly Pt[] = [NODES.X, CORNERS[6], CORNERS[1]];
export const IMAGE: readonly Pt[] = [CORNERS[4], CORNERS[5], NODES.X, CORNERS[2], CORNERS[3]];

// THE PARAMETERS of a map. In (1) u is the critical value y_0 itself, a point of the triangle 1 6 X. In the other regions u has the
// coordinates of the two turning points, on the lines LINES[k]. The boundary runs, with the limits at which the region ends:
//   (2)  6 > a > b > 1 on T_1     u = (a,b),  L <= a <= 6,  1 <= b <= R,  a <= b: a pentagon
//   (3)  1 > r > p > 2 on T_2     u = (r,p),  X <= r <= 1,  r <= p <= Q
//   (4)  5 > p > r > 6 on T_3     u = (p,r),  X <= r <= 6,  r <= p <= P
//   (5)  5 > p > 6 > q > 1        u = (p,q),  p on T_3 from 6 to P,  q on T_1 from 6 to R
//   (6)  6 > q > 1 > p > 2        u = (q,p),  q on T_1 from 1 to L,  p on T_2 from 1 to Q
// The order in u is such that a turning point keeps its place in u when it goes round a corner: a of (2) is p of (5) and q of (6), q of
// (6) is r of (3), and so on. At a = b, r = p the slit has length zero, and the map is the one of (1) with y_0 at this point.
export interface State { k: Region; u: Pt }
export const LINES: Record<2 | 3 | 4 | 5 | 6, readonly [Line, Line]> = { 2: [1, 1], 3: [2, 2], 4: [3, 3], 5: [3, 1], 6: [1, 2] };
/** y_0 (twice) in (1), the two turning points in the other regions. */
export const marks = ({ k, u }: State): [Pt, Pt] => (k === 1 ? [u, u] : [on(LINES[k][0], u[0]), on(LINES[k][1], u[1])]);
/** The parts of a line that the boundary passes more than once: between the turning points, or from the corner 6 or 1 to each of them. */
export function slits(s: State): [Line, Pt, Pt][] {
  const [a, b] = marks(s);
  if (s.k === 1) return [];
  if (s.k < 5) return [[LINES[s.k][0], a, b]];
  const c = CORNERS[s.k === 5 ? 6 : 1];
  return [[LINES[s.k][0], c, a], [LINES[s.k][1], c, b]];
}

// THE SIDES. A turning point at X, P, R, L or Q touches another side of the image there, and the triangle with two neighbouring marked
// points and this node splits off. Each side of the pentagon is the set of maps with one of the five splittings.
export type Pair = "61" | "45" | "12" | "56" | "23";
export const SPLIT: Record<Pair, { node: Pt; rest: string; piece: readonly Pt[] }> = {
  "61": { node: NODES.X, rest: "2345", piece: [CORNERS[6], CORNERS[1], NODES.X] },
  "45": { node: NODES.P, rest: "6123", piece: [CORNERS[4], CORNERS[5], NODES.P] },
  "12": { node: NODES.R, rest: "3456", piece: [CORNERS[1], CORNERS[2], NODES.R] },
  "56": { node: NODES.L, rest: "1234", piece: [CORNERS[5], CORNERS[6], NODES.L] },
  "23": { node: NODES.Q, rest: "4561", piece: [CORNERS[2], CORNERS[3], NODES.Q] },
};
const EPS = 1e-7, same = (a: number, b: number) => Math.abs(a - b) < EPS, equal = (a: Pt, b: Pt) => same(a[0], b[0]) && same(a[1], b[1]);
/** For each of the two marks the pair that splits off at it, if it is at a node. */
export const ends = (s: State): [Pair | undefined, Pair | undefined] => marks(s).map((m) => (Object.keys(SPLIT) as Pair[]).find((p) => equal(SPLIT[p].node, m))) as [Pair | undefined, Pair | undefined];
/** The pairs that split off: none inside the pentagon, one on a side, two at a corner. */
export const splits = (s: State): Pair[] => [...new Set(ends(s).filter((p) => p !== undefined))];

// THE DRAWN PENTAGON, with the coordinates of the figure (upwards positive). T is the point of the upper side where y_0 = X.
const along = (a: Pt, b: Pt, t: number): Pt => [a[0] + t * (b[0] - a[0]), a[1] + t * (b[1] - a[1])];
const TL: Pt = [-1.9, 0], TR: Pt = [1.9, 0], E: Pt = [3.3, -3.3], B: Pt = [0, -5.7], W: Pt = [-3.3, -3.3], T: Pt = [0, 0], I1: Pt = [-1, -2.8], I2: Pt = [1, -2.8];
const M4 = along(TL, W, 0.52), M3 = along(TR, E, 0.52), M5 = along(W, B, 0.5), M6 = along(E, B, 0.5);
export const PENTAGON: readonly Pt[] = [TL, TR, E, B, W];
export const SIDES: Record<Pair, readonly [Pt, Pt]> = { "61": [TL, TR], "23": [TR, E], "56": [E, B], "12": [B, W], "45": [W, TL] };
export const ENDS = { "(36)": W, "(14)": E };
/** Each region as it is drawn, and the same polygon in its parameters. Corresponding vertices have the same place in the two lists. */
export const REGIONS: Record<Region, { drawn: readonly Pt[]; par: readonly Pt[]; name: Pt }> = {
  1: { drawn: [T, I1, I2], par: TRIANGLE, name: [0, -2.35] },
  2: { drawn: [I1, I2, M6, B, M5], par: [[T1.six, T1.six], [T1.one, T1.one], [T1.L, T1.one], [T1.L, T1.R], [T1.six, T1.R]], name: [0, -3.9] },
  3: { drawn: [T, TR, M3, I2], par: [[T2.X, T2.X], [T2.X, T2.Q], [T2.one, T2.Q], [T2.one, T2.one]], name: [1.4, -1.1] },
  4: { drawn: [T, TL, M4, I1], par: [[T3.X, T3.X], [T3.P, T3.X], [T3.P, T3.six], [T3.six, T3.six]], name: [-1.4, -1.1] },
  5: { drawn: [I1, M4, W, M5], par: [[T3.six, T1.six], [T3.P, T1.six], [T3.P, T1.R], [T3.six, T1.R]], name: [-2.1, -3.0] },
  6: { drawn: [I2, M3, E, M6], par: [[T1.one, T2.one], [T1.one, T2.Q], [T1.L, T2.Q], [T1.L, T2.one]], name: [2.1, -3.0] },
};
const KS = [1, 2, 3, 4, 5, 6] as const;

// THE CHART is a choice, and it is the only one. Both polygons of a region are convex. Each is cut into triangles from the mean of its
// vertices, and each triangle is mapped to the corresponding one by the affine map. This is continuous and one-to-one, its inverse is the
// same map with the two lists exchanged, and it is affine on each edge, so that two regions agree on their common edge. For (1) it is the
// affine map of two triangles. The parameters and their limits do not depend on it.
function carry(from: readonly Pt[], to: readonly Pt[], p: Pt): Pt {
  const mean = (v: readonly Pt[]): Pt => [v.reduce((s, q) => s + q[0], 0) / v.length, v.reduce((s, q) => s + q[1], 0) / v.length];
  const c = mean(from), d = mean(to);
  let best: Pt = d, least = -Infinity;
  from.forEach((a, i) => {
    const j = (i + 1) % from.length, b = from[j], w = area(c, a, b), s = area(c, p, b) / w, t = area(c, a, p) / w, r = 1 - s - t, m = Math.min(r, s, t);
    if (m > least) { least = m; best = [r * d[0] + s * to[i][0] + t * to[j][0], r * d[1] + s * to[i][1] + t * to[j][1]]; }
  });
  return best;
}
const area = (a: Pt, b: Pt, c: Pt) => (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]);
/** How far inside a convex polygon a point is: the least distance to the line of an edge, negative outside. */
export function depth(poly: readonly Pt[], p: Pt): number {
  const turn = Math.sign(area(poly[0], poly[1], poly[2]));
  return Math.min(...poly.map((a, i) => { const b = poly[(i + 1) % poly.length]; return (turn * area(a, b, p)) / Math.hypot(b[0] - a[0], b[1] - a[1]); }));
}
/** The point itself if it is in the convex polygon, otherwise the nearest point of the polygon. */
export function nearest(poly: readonly Pt[], p: Pt): Pt {
  if (depth(poly, p) >= 0) return p;
  let best = poly[0], least = Infinity;
  poly.forEach((a, i) => {
    const b = poly[(i + 1) % poly.length], d: Pt = [b[0] - a[0], b[1] - a[1]], t = ((p[0] - a[0]) * d[0] + (p[1] - a[1]) * d[1]) / (d[0] ** 2 + d[1] ** 2), q = along(a, b, Math.max(0, Math.min(1, t))), far = Math.hypot(q[0] - p[0], q[1] - p[1]);
    if (far < least) { least = far; best = q; }
  });
  return best;
}
/** The map that a point of the drawn pentagon stands for. */
export function mapAt(p: Pt): State {
  const q = nearest(PENTAGON, p), deep = KS.map((k) => depth(REGIONS[k].drawn, q)), k = KS[deep.findIndex((d) => d >= Math.max(...deep) - 1e-12)];
  return { k, u: carry(REGIONS[k].drawn, REGIONS[k].par, q) };
}
export const pointOf = ({ k, u }: State): Pt => carry(REGIONS[k].par, REGIONS[k].drawn, u);

// A TURNING POINT MOVES while the other one, `fixed`, stays. Where it can go is a part of one line, or of two lines that meet at a corner:
// at 6 the regions (2) and (5), or (4) and (5), and at 1 the regions (2) and (6), or (3) and (6). An arm runs from the inner end, which is
// this corner or the other turning point, to the node at which the disk splits.
interface Arm { k: 2 | 3 | 4 | 5 | 6; line: Line; from: number; to: number }
export interface Track { i: 0 | 1; arms: Arm[]; at(p: Pt): State }
export function track(s: State, i: 0 | 1): Track {
  if (s.k === 1) throw new Error("There is no turning point in (1)");
  const fixed = s.u[1 - i], line = LINES[s.k][1 - i];
  const arm = (k: Arm["k"], from: number, to: number): Arm => ({ k, line: LINES[k][i], from, to });
  let arms: Arm[];
  if (i === 0) {
    if (line === 1) arms = fixed < T1.six ? [arm(2, fixed, T1.L)] : [arm(2, T1.six, T1.L), arm(5, T3.six, T3.P)];
    else if (line === 2) arms = fixed < T2.one ? [arm(3, fixed, T2.X)] : [arm(6, T1.one, T1.L), arm(3, T2.one, T2.X)];
    else arms = [arm(4, fixed, T3.P)];
  } else if (line === 1) arms = fixed > T1.one ? [arm(2, fixed, T1.R)] : [arm(2, T1.one, T1.R), arm(6, T2.one, T2.Q)];
  else if (line === 3) arms = fixed < T3.six ? [arm(4, fixed, T3.X)] : [arm(5, T1.six, T1.R), arm(4, T3.six, T3.X)];
  else arms = [arm(3, fixed, T2.Q)];
  // The pointer is anywhere in the plane. With the unit directions d, e of the two arms, <p - corner, d - e>/(1 - <d,e>) is the distance from
  // the corner on the first arm and minus this distance on the second, and it is linear in p. So the mark never jumps from arm to arm.
  const start = on(arms[0].line, arms[0].from), d = direction(arms[0]), e = arms[1] && direction(arms[1]);
  const at = (p: Pt): State => {
    const v: Pt = [p[0] - start[0], p[1] - start[1]], far = e ? (dot(v, d) - dot(v, e)) / (1 - dot(d, e)) : dot(v, d), a = far < 0 && arms[1] ? arms[1] : arms[0], long = length(a);
    const r = a === arms[0] ? Math.max(0, far) : -far, t = r >= long ? a.to : a.from + (r / long) * (a.to - a.from);
    return { k: a.k, u: i === 0 ? [t, fixed] : [fixed, t] };
  };
  return { i, arms, at };
}
const dot = (a: Pt, b: Pt) => a[0] * b[0] + a[1] * b[1];
const length = (a: Arm) => { const p = on(a.line, a.from), q = on(a.line, a.to); return Math.hypot(q[0] - p[0], q[1] - p[1]); };
/** The direction does not depend on the length, so it is also right for an arm of length zero. */
const direction = (a: Arm): Pt => { const sign = Math.sign(a.to - a.from) || 1, n = Math.hypot(1, M); return a.line === 2 ? [0, sign] : [sign / n, ((a.line === 1 ? -M : M) * sign) / n]; };

/** The lines on which y_0 lies, with its coordinate there. */
const edges = (y: Pt): [2 | 3 | 4, number][] => ([[2, 1, y[0]], [3, 2, y[1]], [4, 3, y[0]]] as const).filter(([, line, t]) => equal(on(line, t), y)).map(([k, , t]) => [k, t]);
/** y_0 is moved in the direction d. Inside the triangle, or into it, y_0 itself moves. From a side of it and along this side, one turning point
 *  leaves the other. */
export function take(s: State, d: Pt): Track | "y" | undefined {
  if (s.k !== 1) return undefined;
  const size = Math.hypot(...d), here = edges(s.u);
  if (!here.length) return "y";
  let best: Track | undefined, most = 0.3;
  for (const [k, t] of here) for (const i of [0, 1] as const) {
    const way = track({ k, u: [t, t] }, i);
    for (const a of way.arms) { const c = dot(direction(a), d) / size; if (length(a) > EPS && c > most) { most = c; best = way; } }
  }
  const into = depth(TRIANGLE, [s.u[0] + (d[0] / size) * 1e-3, s.u[1] + (d[1] / size) * 1e-3]) > 0;
  return into && most < 0.85 ? "y" : best;
}
/** Two turning points at the same place are the critical value y_0 on a side of the triangle. */
export const settle = (s: State): State => (s.k > 1 && s.k < 5 && same(s.u[0], s.u[1]) ? { k: 1, u: marks(s)[0] } : s);

// WHAT THE MAP IS NOW. {T1} and {y} stand for letters, which the picture sets as mathematics.
const list = (s: string) => [...s].join(",\u00a0"), both = (s: string) => [...s].join(" and ");
export function sentence(raw: State): string {
  const s = settle(raw), cut = splits(s), at = marks(s);
  if (cut.length === 2) {
    const rest = [..."123456"].filter((c) => !cut.some((p) => p.includes(c))).join(""), name = { "36": "(36)", "14": "(14)" }[rest];
    return `At ${name ? `the corner {${name}}` : "this corner"} the disk splits into disks with ${both(cut[0])}, with ${both(cut[1])}, and with ${both(rest)}.`;
  }
  if (cut.length) return `On the side ${cut[0]}|${SPLIT[cut[0]].rest} the disk splits into a disk with ${both(cut[0])} and a disk with ${list(SPLIT[cut[0]].rest)}.`;
  const corner = (p: Pt) => ([1, 6] as const).find((c) => equal(CORNERS[c], p));
  if (s.k === 1) {
    const c = corner(s.u), [edge] = edges(s.u);
    if (c) return `The critical point is at the marked point ${c}.`;
    return edge ? `The critical point is on the boundary, with critical value {y} on {T${LINES[edge[0]][0]}}.` : "In (1) the critical point is inside the disk, with critical value {y}.";
  }
  const [k, l] = LINES[s.k], stay = at.findIndex((p, i) => corner(p) && limit(s, i));
  // A turning point at the corner at which its line begins is no turning point. In (2) the line goes on beyond 1 and 6.
  if (stay >= 0) return `The boundary turns back at one point of {T${LINES[s.k][1 - stay]}}. The slit begins at ${corner(at[stay])}.`;
  return k === l ? `In (${s.k}) the boundary turns back at two points of {T${k}}.` : `In (${s.k}) the boundary turns back at a point of {T${k}} and at a point of {T${l}}.`;
}
/** Whether the turning point i is where its region ends at a corner: a = 6, b = 1 in (2), r = 1 in (3), r = 6 in (4), and each one in (5), (6). */
function limit({ k, u }: State, i: number): boolean {
  const end = { 1: [], 2: [T1.six, T1.one], 3: [T2.one, NaN], 4: [NaN, T3.six], 5: [T3.six, T1.six], 6: [T1.one, T2.one] }[k][i];
  return end !== undefined && same(u[i], end);
}
export const spoken = (text: string): string => text.replaceAll("{y}", "y 0").replaceAll(/\{T(\d)\}/g, "T $1").replaceAll(/\{\((\d)(\d)\)\}/g, "$1 $2").replaceAll("|", " and ");

/** At first y_0 is inside the small triangle. */
export const START: Pt = [-0.08, -1.5];
/** Once through the six regions, with a stay at a point of the side 23|4561 and at the corner (36) on the way. */
const SIDE = along(TR, E, 0.4);
export const TOUR: readonly Pt[] = [[0.95, -0.75], SIDE, SIDE, [2.2, -3.2], [0.25, -4.5], [-2.0, -3.2], W, W, [-1.35, -1.0], START];
