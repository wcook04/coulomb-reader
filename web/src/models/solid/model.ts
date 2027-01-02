// The associahedron of a hexagon in space, the two surfaces in it, and the broken disks on its faces.
//
// COMBINATORICS. The marked points 1, ..., 6 of the disk are the sides of a hexagon. A diagonal separates them into two blocks of
// neighbours and stands for a node. Diagonals that do not cross are nodes that occur on one disk. So a face of the solid is a diagonal, an
// edge a pair and a corner a triple of diagonals that do not cross: 9, 21 and 14 of them.
//
// COORDINATES, those of edition/figures/associahedron.tex. Write u(a) = (cos a, sin a, 0), H = 1.7 and d = 1.15.
//   12, 34, 56 lie in the planes u(a)·p + z/H = 1 with a = -30, 90, 210 degrees. They meet in the corner U = (0, 0, H).
//   45, 61, 23 lie in the planes u(a)·p - z/H = 1 with the same a, so z -> -z is the map k -> k + 3 of the marked points.
//   123, 345, 234 lie in the planes u(a)·p = d with a = -90, 30, 150 degrees.
// The solid is where all nine left sides are at most the right sides, hence convex. A corner is the common point of its three planes.
//
// SURFACES, those of edition/figures/slices.tex, drawn as plane sections. The hexagon is z = 0, the points fixed by k -> k + 3. The
// pentagon is -y - z/2 = 0.45. They meet where z = 0 and y = -0.45. Only the faces and edges on which the sides lie have a meaning.
export type P3 = readonly [number, number, number];
export type P2 = readonly [number, number];
/** A diagonal by its block that is written first: "12" for 12|3456. */
export type Diagonal = string;
export const H = 1.7, D = 1.15, SLICE = 0.45;

export const DIAGONALS: readonly Diagonal[] = ["12", "23", "34", "45", "56", "61", "123", "234", "345"];
const block = (f: Diagonal) => [...f].map(Number);
/** The name of a face in the figure: the block, and the other points in cyclic order after it. */
export function splitting(f: Diagonal): string {
  const on = block(f), last = on[on.length - 1];
  return `${f}|${Array.from({ length: 6 - on.length }, (_, k) => ((last + k) % 6) + 1).join("")}`;
}
export const isSquare = (f: Diagonal) => f.length === 3;
/** Two diagonals cross unless a block of one is contained in a block of the other. */
export function cross(f: Diagonal, g: Diagonal): boolean {
  const a = block(f), b = block(g), both = a.filter((k) => b.includes(k)).length;
  return both > 0 && both < a.length && both < b.length && 6 - a.length - b.length + both > 0;
}
export const key = (fs: readonly Diagonal[]) => DIAGONALS.filter((f) => fs.includes(f)).join(" ");
const sets = (n: number, from = 0): Diagonal[][] => (n === 0 ? [[]] : DIAGONALS.slice(from).flatMap((f, i) => sets(n - 1, from + i + 1).filter((s) => s.every((g) => !cross(f, g))).map((s) => [f, ...s])));
export const EDGES = sets(2), CORNERS = sets(3);

export interface Plane { n: P3; h: number }
const rad = Math.PI / 180, level = (a: number, z: number, h: number): Plane => ({ n: [Math.cos(a * rad), Math.sin(a * rad), z], h });
export const PLANES: Record<Diagonal, Plane> = {
  "12": level(-30, 1 / H, 1), "34": level(90, 1 / H, 1), "56": level(210, 1 / H, 1), "45": level(-30, -1 / H, 1), "61": level(90, -1 / H, 1), "23": level(210, -1 / H, 1),
  "123": level(-90, 0, D), "345": level(30, 0, D), "234": level(150, 0, D),
};
export const dot = (a: P3, b: P3) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
const times = (a: P3, b: P3): P3 => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
/** The common point of three planes, by Cramer's rule. */
function meet(a: Plane, b: Plane, c: Plane): P3 {
  const bc = times(b.n, c.n), ca = times(c.n, a.n), ab = times(a.n, b.n), det = dot(a.n, bc);
  return [0, 1, 2].map((i) => (a.h * bc[i] + b.h * ca[i] + c.h * ab[i]) / det) as unknown as P3;
}
/** The corners, by the key of their three faces. */
export const POINT = new Map<string, P3>(CORNERS.map((c) => [key(c), meet(PLANES[c[0]], PLANES[c[1]], PLANES[c[2]])]));
/** The two ends of the edge on these two faces. */
export const ends = (e: readonly Diagonal[]): P3[] => CORNERS.filter((c) => e.every((f) => c.includes(f))).map((c) => POINT.get(key(c))!);
export const mid = (ps: readonly P3[]): P3 => [0, 1, 2].map((i) => ps.reduce((s, p) => s + p[i], 0) / ps.length) as unknown as P3;
/** Points of a plane with the normal n, in order round their centre. */
function around(ps: readonly P3[], n: P3): P3[] {
  const c = mid(ps), e1 = ([0, 1, 2] as const).map((i) => ps[0][i] - c[i]) as unknown as P3, e2 = times(n, e1), l1 = Math.hypot(...e1), l2 = Math.hypot(...e2);
  const at = (p: P3) => { const v = p.map((x, i) => x - c[i]) as unknown as P3; return Math.atan2(dot(v, e2) / l2, dot(v, e1) / l1); };
  return [...ps].sort((p, q) => at(p) - at(q));
}
/** The corners of a face in order. */
export const FACE: Record<Diagonal, P3[]> = Object.fromEntries(DIAGONALS.map((f) => [f, around(CORNERS.filter((c) => c.includes(f)).map((c) => POINT.get(key(c))!), PLANES[f].n)]));

// ---- The two surfaces
export type Surface = "hexagon" | "pentagon";
export const CUT: Record<Surface, Plane> = { hexagon: { n: [0, 0, 1], h: 0 }, pentagon: { n: [0, -1, -0.5], h: SLICE } };
/** A side or a corner of a surface: the faces that contain all of it, and its ends. */
export interface Bit { of: Surface; on: Diagonal[]; at: P3[] }
const EPS = 1e-9, same = (p: P3, q: P3) => Math.hypot(p[0] - q[0], p[1] - q[1], p[2] - q[2]) < 1e-7;
const facesAt = (p: P3) => DIAGONALS.filter((f) => Math.abs(dot(PLANES[f].n, p) - PLANES[f].h) < 1e-7);
/** The corners of a surface are where its plane meets the edges of the solid. Two neighbours share a face, or two if the side is an edge. */
function section(of: Surface): { corners: Bit[]; sides: Bit[] } {
  const { n, h } = CUT[of], found: P3[] = [];
  for (const e of EDGES) {
    const [p, q] = ends(e), a = dot(n, p) - h, b = dot(n, q) - h;
    const hits = Math.abs(a) < EPS || Math.abs(b) < EPS ? [p, q].filter((_, i) => Math.abs(i ? b : a) < EPS) : a * b < 0 ? [[0, 1, 2].map((i) => p[i] + (a / (a - b)) * (q[i] - p[i])) as unknown as P3] : [];
    for (const x of hits) if (!found.some((y) => same(x, y))) found.push(x);
  }
  const ring = around(found, n);
  return { corners: ring.map((p) => ({ of, on: facesAt(p), at: [p] })), sides: ring.map((p, i) => { const q = ring[(i + 1) % ring.length], on = facesAt(q); return { of, on: facesAt(p).filter((f) => on.includes(f)), at: [p, q] }; }) };
}
export const SECTION: Record<Surface, { corners: Bit[]; sides: Bit[] }> = { hexagon: section("hexagon"), pentagon: section("pentagon") };
/** The curve for y, from the side (14) of the hexagon to the side (36). Its ends are the corners of the pentagon with z = 0. */
export const CURVE: P3[] = SECTION.pentagon.corners.filter((c) => Math.abs(c.at[0][2]) < 1e-7).map((c) => c.at[0]).sort((p, q) => p[0] - q[0]);
/** The marked points that stay on the middle disk of an edge. For the sides of the hexagon on edges they are its name: (14), (25), (36). */
export const middle = (e: readonly Diagonal[]): number[] => cells(e).find((c) => c.nodes.length === 2)!.points;

// ---- Broken disks
/** One disk of a broken disk: its marked points, and its nodes as indices of the diagonals. */
export interface Cell { points: number[]; nodes: number[]; /** Points, and nodes as -1 - index, counterclockwise. */ round: number[] }
/** The disks into which these diagonals cut the disk with six marked points. */
export function cells(fs: readonly Diagonal[]): Cell[] {
  let parts: number[][] = [[1, 2, 3, 4, 5, 6]];
  fs.forEach((f, i) => {
    const on = block(f);
    parts = parts.flatMap((part) => {
      // A node that is there already stands for the points behind it: it is in the block if they are.
      const behind = (x: number) => (x > 0 ? on.includes(x) : far(fs[-1 - x], part).every((k) => on.includes(k)));
      const inside = part.map(behind), n = inside.filter(Boolean).length;
      if (n < 2 || part.length - n < 2) return [part];
      const k = inside.findIndex((v, j) => v && !inside[(j + part.length - 1) % part.length]), turned = [...part.slice(k), ...part.slice(0, k)];
      return [[...turned.slice(0, n), -1 - i], [...turned.slice(n), -1 - i]];
    });
  });
  return parts.map((round) => ({ round, points: round.filter((x) => x > 0).sort((a, b) => a - b), nodes: round.filter((x) => x < 0).map((x) => -1 - x) }));
}
/** The block of f on the other side of its node, seen from a part of the disk. */
function far(f: Diagonal, part: readonly number[]): number[] {
  const on = block(f), off = [1, 2, 3, 4, 5, 6].filter((k) => !on.includes(k)), mine = part.filter((x) => x > 0);
  if (mine.length) return mine.some((k) => on.includes(k)) ? off : on;
  return on.length === 2 ? on : off;
}

/** A broken disk in the plane, with disks of radius 1, y downwards. */
export interface Broken { disks: { at: P2; points: number[] }[]; /** The place of k = 1, ..., 6 and the direction away from its disk. */ points: { at: P2; out: P2 }[]; nodes: P2[] }
const way = (deg: number): P2 => [Math.cos(deg * rad), -Math.sin(deg * rad)];
/**
 * The disks stand in a row, as in panel (c) of the figure: 1 is on the left disk, or above on a middle one, and the numbers run
 * counterclockwise. If a disk has three nodes, the others stand to its left, to its right, and above or below it.
 */
export function broken(fs: readonly Diagonal[]): Broken {
  const all = cells(fs), out: Broken = { disks: [], points: Array(6), nodes: Array(fs.length) };
  const put = (c: Cell, at: P2, angles: number[], first: number) => {
    // `first` is the element of the cell at angles[0]. The others follow counterclockwise.
    const k = c.round.indexOf(first), n = c.round.length;
    out.disks.push({ at, points: c.points });
    angles.forEach((a, i) => { const x = c.round[(k + i) % n], d = way(a), p: P2 = [at[0] + d[0], at[1] + d[1]]; if (x > 0) out.points[x - 1] = { at: p, out: d }; else out.nodes[-1 - x] = p; });
  };
  /** One node at the angle a, and the marked points round the rest. */
  const end = (n: number, a: number) => [0, ...({ 2: [120, 240], 3: [90, 180, 270], 4: [60, 120, 240, 300] } as Record<number, number[]>)[n]].map((x) => x + a);
  if (!fs.length) { put(all[0], [0, 0], [120, 180, 240, 300, 0, 60], 1); return out; }
  const hub = all.find((c) => c.nodes.length === 3), other = (c: Cell, node: number) => all.find((x) => x !== c && x.nodes.includes(node))!;
  if (hub) {
    const up = fs.includes("61"), left = fs.findIndex((f) => f === (up ? "23" : "12")), y = up ? 1 : -1;
    put(hub, [0, y], up ? [180, 0, 90] : [180, 270, 0], -1 - left);
    for (const c of all) if (c !== hub) { const n = out.nodes[c.nodes[0]], dx = n[0], dy = n[1] - y; put(c, [2 * dx, y + 2 * dy], end(2, Math.atan2(dy, -dx) / rad), -1 - c.nodes[0]); }
    return out;
  }
  const row = (from: Cell): Cell[] => { const r = [from]; for (let i = 0; i < fs.length; i++) { const c = r[i], node = c.nodes.find((n) => !r[i - 1]?.nodes.includes(n))!; r.push(other(c, node)); } return r; };
  const tips = all.filter((c) => c.nodes.length === 1), lay = (r: Cell[]): Broken => {
    out.disks = [];
    r.forEach((c, i) => {
      const at: P2 = [2 * i - (r.length - 1), 0], left = i ? c.nodes.find((n) => r[i - 1].nodes.includes(n))! : -1;
      if (!i) return put(c, at, end(c.points.length, 0), -1 - c.nodes[0]);
      if (i === r.length - 1) return put(c, at, end(c.points.length, 180), -1 - left);
      // Below from the left node to the right one, then above and back.
      const k = c.round.indexOf(-1 - left), turned = [...c.round.slice(k), ...c.round.slice(0, k)], below = turned.findIndex((x, j) => j > 0 && x < 0) - 1, above = turned.length - 2 - below;
      const arc = (n: number, a: number) => (n === 2 ? [a + 60, a + 120] : n ? [a + 90] : []);
      put(c, at, [180, ...arc(below, 180), 360, ...arc(above, 0)], -1 - left);
    });
    return out;
  };
  const one = tips.find((c) => c.points.includes(1)), r = row(one ?? tips[0]);
  lay(r);
  return one || out.points[0].at[1] < 0 ? out : lay(r.reverse());
}

// ---- The view
/** Turned by az to the right and raised by el, as in the figure, where az = 5 and el = 20 degrees. x to the right, y downwards, w towards the reader. */
export interface View { az: number; el: number }
export const FRONT: View = { az: 5, el: 20 };
export function camera({ az, el }: View): { x: P3; y: P3; w: P3 } {
  const ca = Math.cos(az * rad), sa = Math.sin(az * rad), ce = Math.cos(el * rad), se = Math.sin(el * rad);
  return { x: [ca, sa, 0], y: [sa * se, -ca * se, -ce], w: [sa * ce, -ca * ce, se] };
}
/** How much a face is turned towards the reader: the cosine of the angle between its normal and the line of sight. */
export const facing = (f: Diagonal, w: P3) => dot(PLANES[f].n, w) / Math.hypot(...PLANES[f].n);
/** An edge or a corner is seen if one of its faces is, and so is a side of a surface. */
export const seen = (on: readonly Diagonal[], w: P3) => on.some((f) => facing(f, w) > 0);

// ---- Plane geometry for the names and for pointing
export const inside = (p: P2, poly: readonly P2[]): boolean => {
  let all = 0;
  poly.forEach((a, i) => { const b = poly[(i + 1) % poly.length]; all += Math.sign((b[0] - a[0]) * (p[1] - a[1]) - (b[1] - a[1]) * (p[0] - a[0])); });
  return Math.abs(all) === poly.length;
};
export function away(p: P2, a: P2, b: P2): number {
  const dx = b[0] - a[0], dy = b[1] - a[1], l = dx * dx + dy * dy, t = l ? Math.min(1, Math.max(0, ((p[0] - a[0]) * dx + (p[1] - a[1]) * dy) / l)) : 0;
  return Math.hypot(p[0] - a[0] - t * dx, p[1] - a[1] - t * dy);
}
/**
 * The place for a name w wide and h high in a convex polygon, and the room that is left round it (negative if it does not fit). With
 * m_i(p) = the distance of p from side i, minus the half width of the box across that side, p is the minimum of the sum of exp(-m_i / s).
 * This sum is smooth and strictly convex, so the place moves continuously with the polygon. Found by Newton's method.
 */
export function room(poly: readonly P2[], w: number, h: number): { at: P2; spare: number } {
  const c: [number, number] = [0, 0];
  poly.forEach((p) => { c[0] += p[0] / poly.length; c[1] += p[1] / poly.length; });
  const sides = poly.map((a, i) => { const b = poly[(i + 1) % poly.length], l = Math.hypot(b[0] - a[0], b[1] - a[1]) || 1; let n: P2 = [(a[1] - b[1]) / l, (b[0] - a[0]) / l], k = n[0] * a[0] + n[1] * a[1]; if (n[0] * c[0] + n[1] * c[1] < k) { n = [-n[0], -n[1]]; k = -k; } return { n, k: k + (Math.abs(n[0]) * w + Math.abs(n[1]) * h) / 2 }; });
  const s = 5, at = c, m = (i: number, p: P2) => sides[i].n[0] * p[0] + sides[i].n[1] * p[1] - sides[i].k, low = (p: P2) => Math.min(...sides.map((_, i) => m(i, p)));
  const cost = (p: P2, base: number) => sides.reduce((z, _, i) => z + Math.exp((base - m(i, p)) / s), 0);
  for (let it = 0; it < 30; it++) {
    const base = low(at); let gx = 0, gy = 0, xx = 1e-9, xy = 0, yy = 1e-9;
    sides.forEach(({ n }, i) => { const e = Math.exp((base - m(i, at)) / s); gx -= (e * n[0]) / s; gy -= (e * n[1]) / s; xx += (e * n[0] * n[0]) / s / s; xy += (e * n[0] * n[1]) / s / s; yy += (e * n[1] * n[1]) / s / s; });
    const det = xx * yy - xy * xy, dx = -(yy * gx - xy * gy) / det, dy = -(xx * gy - xy * gx) / det, was = cost(at, base);
    let t = 1;
    while (t > 1e-4 && cost([at[0] + t * dx, at[1] + t * dy], base) > was) t /= 2;
    at[0] += t * dx; at[1] += t * dy;
    if (Math.hypot(t * dx, t * dy) < 0.01) break;
  }
  return { at, spare: low(at) };
}
/** How far a convex polygon reaches to the right (side 1) or to the left (-1) between two heights. */
export function reach(hull: readonly P2[], y0: number, y1: number, side: 1 | -1): number {
  let best = -Infinity;
  hull.forEach((a, i) => {
    const b = hull[(i + 1) % hull.length], lo = Math.max(y0, Math.min(a[1], b[1])), hi = Math.min(y1, Math.max(a[1], b[1]));
    if (lo > hi) return;
    for (const y of [lo, hi]) { const t = a[1] === b[1] ? 0 : (y - a[1]) / (b[1] - a[1]); best = Math.max(best, side * (a[0] + t * (b[0] - a[0]))); if (a[1] === b[1]) best = Math.max(best, side * b[0]); }
  });
  return side * best;
}
/** The convex hull, in order. */
export function hull(ps: readonly P2[]): P2[] {
  const s = [...ps].sort((a, b) => a[0] - b[0] || a[1] - b[1]), half = (q: P2[]) => { const o: P2[] = []; for (const p of q) { while (o.length > 1 && (o[o.length - 1][0] - o[o.length - 2][0]) * (p[1] - o[o.length - 2][1]) - (o[o.length - 1][1] - o[o.length - 2][1]) * (p[0] - o[o.length - 2][0]) <= 0) o.pop(); o.push(p); } o.pop(); return o; };
  return [...half(s), ...half([...s].reverse())];
}
/** Names one above the other: each as near to its height as the others and the limits allow, with `gap` between their centres. */
export function stack(want: readonly number[], gap: number, top: number, bottom: number): number[] {
  // Least squares under y[i+1] >= y[i] + gap is isotonic regression of want[i] - i gap: neighbours in the wrong order are averaged.
  const order = want.map((_, i) => i).sort((a, b) => want[a] - want[b] || a - b), pools: { sum: number; n: number }[] = [];
  order.forEach((i, k) => { let p = { sum: want[i] - k * gap, n: 1 }; while (pools.length && pools[pools.length - 1].sum / pools[pools.length - 1].n > p.sum / p.n) { const q = pools.pop()!; p = { sum: p.sum + q.sum, n: p.n + q.n }; } pools.push(p); });
  const flat = pools.flatMap((p) => Array<number>(p.n).fill(p.sum / p.n)), out: number[] = [];
  order.forEach((i, k) => { out[i] = Math.max(top, Math.min(bottom - (order.length - 1) * gap, flat[k])) + k * gap; });
  return out;
}
