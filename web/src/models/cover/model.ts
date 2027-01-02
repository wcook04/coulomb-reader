// The mathematics of the picture of S → D. Complex numbers are pairs [re, im].
//
// 1. D is the unit disk with ζ_12, ζ_23, ζ_13 at the angles -60°, 60°, 180°, counterclockwise, so arc 2 is the one about the angle 0, arc 3 the one
//    about 120° and arc 1 the one about 240°. In the hexagon D is drawn as its mirror image: z = y + ix stands at the place (x, y), which puts
//    ζ_12, ζ_23, ζ_13 at 150°, 30°, 270° as in Figure 13.
// 2. The double cover with branch point z_0. With s² = z - z_0, S is the region |s² + z_0| ≤ 1 (a Cassini oval), q is s = 0, and the two sheets are
//    exchanged by s → -s. On the boundary z = e^{iθ} we have z - z_0 = z(1 - z_0 z̄), and 1 - z_0 z̄ has real part ≥ 0, so
//        s(θ) = e^{iθ/2} (1 - z_0 e^{-iθ})^{1/2},  principal root,
//    is continuous in θ and in z_0 together, with s(θ + 2π) = -s(θ). The points 1, 2, 3 are s(-60°), s(60°), s(180°) and 4, 5, 6 are their negatives.
//    No choice is left: D is simply connected and no ζ is inside it, so z_0 cannot go round one.
// 3. z_0 on an arc: |s² + z_0| ≤ 1 is a lemniscate, whose two halves meet at s = 0. Each half maps to D bijectively.
// 4. Near ζ. Let k = (1 - ζ̄z)/(1 + ζ̄z). It carries D to Re k ≥ 0, ζ to 0 and -ζ to ∞, and z = ζ(1 - k)/(1 + k), so
//        z - z_0 = 2ζ(k_0 - k) / ((1 + k)(1 + k_0)),
//    which keeps its relative precision however near z and z_0 are to ζ. The direction in which z_0 tends to ζ is arg k_0, in [-90°, 90°].
// 5. The enlargement. The map k → λk with λ ≥ 1 is an automorphism of D that fixes ±ζ and moves points away from ζ. Let z', z_0' be the images and
//    s'² = z' - z_0'. Then s' is another coordinate of the same S, with the same q and the same exchange of sheets, and by 4
//        s' = s (λ (1 + k)(1 + k_0) / ((1 + λk)(1 + λk_0)))^{1/2}.
//    (1 + k)/(1 + λk) has positive real part, so the root is the product of two principal roots and is 1 for λ = 1. S is drawn by
//        F = A s + B s',   A + B = 1,
//    a holomorphic function on S. So angles are true. For λ = 1 it is s itself. Let z_0 → ζ and λ → ∞ with λk_0 fixed. Where z stays away from ζ,
//    z' → -ζ, so F → ±B s'(-ζ) + A s: half a lemniscate, moved to a node. Where z' stays away from -ζ, z → ζ and s → 0, so F → B s': the middle
//    disk, a double cover of D with branch point z_0', over ζ alone. It meets the other two at z' = -ζ: these are the nodes a and b. So
//    the limit of the one picture is the chain of three disks. With |λk_0| = 1, z_0' runs over the diameter perpendicular to ζ as the
//    direction arg k_0 runs from -90° to 90°, and at its ends the middle disk splits at q, as it must where a side meets an arc.
//    (That F is injective on S is tested in model.test.ts by its boundary curve, for z_0 throughout the hexagon.)
// 6. The hexagon. Its points p are those of D with Re(ζ̄p) ≤ cos 30° for each ζ. It is D with each ζ replaced by the directions at ζ: p stands for
//    the z_0 with k_0 = k(p)/g, where g = 1 for Re(ζ̄p) ≤ 1/2 and g → ∞ at the cut. So z_0 = p outside the three corners; in a corner the
//    direction arg k is kept and the distance from ζ is stretched, until the cut is ζ itself. On the circle k is imaginary, so arcs go to arcs.

export type C = readonly [number, number];
export const add = (a: C, b: C): C => [a[0] + b[0], a[1] + b[1]];
export const sub = (a: C, b: C): C => [a[0] - b[0], a[1] - b[1]];
export const mul = (a: C, b: C): C => [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]];
export const by = (t: number, a: C): C => [t * a[0], t * a[1]];
export const conj = (a: C): C => [a[0], -a[1]];
export const abs = (a: C): number => Math.hypot(a[0], a[1]);
export const div = (a: C, b: C): C => { const n = b[0] * b[0] + b[1] * b[1]; return [(a[0] * b[0] + a[1] * b[1]) / n, (a[1] * b[0] - a[0] * b[1]) / n]; };
/** The principal root, with real part ≥ 0. */
export const root = (a: C): C => { const r = abs(a), x = Math.sqrt(Math.max(0, (r + a[0]) / 2)), y = Math.sqrt(Math.max(0, (r - a[0]) / 2)); return [x, a[1] < 0 ? -y : y]; };
export const turn = (angle: number): C => [Math.cos(angle), Math.sin(angle)];

const DEG = Math.PI / 180;
/** The angles of ζ_12, ζ_23, ζ_13, which are also those of the points 1, 2, 3 before they are halved. */
export const ANGLES = [-60 * DEG, 60 * DEG, 180 * DEG] as const;
export const ZETA: readonly C[] = [[0.5, -Math.sqrt(0.75)], [0.5, Math.sqrt(0.75)], [-1, 0]];
/** The distance of a cut from the centre, as in the figure, and the line behind which a corner begins. */
export const CUT = Math.sqrt(0.75), CORNER = 0.5;
/** The parts of s and s' in the picture. */
const A = 0.55, B = 0.45;

/** Re(ζ̄p): how far p lies in the direction of ζ. */
const along = (j: number, p: C): number => p[0] * ZETA[j][0] + p[1] * ZETA[j][1];
export const nearest = (p: C): number => { const x = ZETA.map((_, j) => along(j, p)); return x.indexOf(Math.max(...x)); };
const toK = (j: number, z: C): C => { const u = mul(conj(ZETA[j]), z), k = div([1 - u[0], -u[1]], [1 + u[0], u[1]]); return [Math.max(0, k[0]), k[1]]; };
const fromK = (j: number, k: C): C => mul(ZETA[j], div([1 - k[0], -k[1]], [1 + k[0], k[1]]));
/** How far p is through its corner, from 0 to 1, and the factor g there. */
const depth = (x: number): number => Math.min(1, Math.max(0, (x - CORNER) / (CUT - CORNER)));
const stretch = (v: number): number => Math.max(1e-3, 1 - v * v) ** -3;

/** A double cover: the corner j in which p lies or which is nearest, k of z_0 there, and the factor λ of the enlargement. */
export interface Cover { j: number; k0: C; lam: number; depth: number }
export function cover(p: C): Cover {
  const j = nearest(p), v = depth(along(j, p)), k = toK(j, p), g = stretch(v);
  return { j, k0: by(1 / g, k), lam: g * (v > 0 ? abs(k) ** -(v * v * (3 - 2 * v)) : 1), depth: v };
}
/** The branch point z_0 itself. */
export const branch = (c: Cover): C => fromK(c.j, c.k0);

/** The branch point z_0' of the enlarged picture. */
export const waist = (c: Cover): C => fromK(c.j, by(c.lam, c.k0));

const one = (k: C, lam = 1): C => [1 + lam * k[0], lam * k[1]];
/** The place in the picture of the point of S with coordinate s over the point k. */
const place = (c: Cover, s: C, k: C): C => mul(s, add([A, 0], by(B * Math.sqrt(c.lam), mul(root(div(one(k), one(k, c.lam))), root(div(one(c.k0), one(c.k0, c.lam)))))));
/** k of the point under s: z - z_0 = s² solved for k. */
const under = (c: Cover, s: C): C => { const a = div(mul(mul(s, s), one(c.k0)), by(2, ZETA[c.j])); return div(sub(c.k0, a), one(a)); };
const square = (c: Cover, k: C): C => div(mul(by(2, ZETA[c.j]), sub(c.k0, k)), mul(one(k), one(c.k0)));
/** s on the boundary over the angle φ from ζ, continuous in φ. */
function edge(c: Cover, phi: number): { s: C; k: C } {
  const k: C = [0, -Math.tan(phi / 2)], ratio = mul(square(c, k), turn(-ANGLES[c.j] - phi));
  return { s: mul(turn((ANGLES[c.j] + phi) / 2), root([Math.max(0, ratio[0]), ratio[1]])), k };
}

const THIRD = 120 * DEG, N = 36, M = 14;
/** The angles at which one arc is drawn: even on D, even on the enlarged D', and close together beside z_0 and z_0', where s turns fast. */
function samples(c: Cover, from: number): number[] {
  const out: number[] = [], to = from + THIRD, arg = (k: C) => Math.atan2(-2 * k[1], 1 - k[0] * k[0] - k[1] * k[1]);
  const wrap = (a: number) => (a < from - 1e-12 && a + 2 * Math.PI <= to ? a + 2 * Math.PI : a), back = (a: number) => wrap(2 * Math.atan(Math.tan(a / 2) / c.lam));
  const put = (a: number) => { if (a > from && a < to) out.push(a); };
  const f0 = arg(c.k0), f1 = arg(by(c.lam, c.k0));
  for (let i = 1; i < N; i++) put(from + (THIRD * i) / N);
  for (let i = -M; i <= M; i++) { const d = (i / M) ** 3; put(wrap(f0 + d)); if (c.lam > 1) put(back(f1 + d)); }
  if (c.lam > 1) for (let i = -2 * N + 1; i < 2 * N; i++) put(back((Math.PI * i) / (2 * N)));
  return [from, ...out.sort((a, b) => a - b), to];
}
const minus = (a: C): C => [-a[0], -a[1]];
/** The boundary of S in six pieces, counterclockwise: piece n goes from the point n+1 to the next one. */
export function sides(c: Cover): C[][] {
  const out: C[][] = [];
  ([[0, 0], [THIRD, 1], [-THIRD, 5]] as const).forEach(([from, step]) => {
    const line = samples(c, from).map((phi) => { const e = edge(c, phi); return place(c, e.s, e.k); }), n = (c.j + step) % 6;
    out[n] = line; out[(n + 3) % 6] = line.map(minus);
  });
  return out;
}
/** The arc of D, 1, 2 or 3, under each of the six pieces. */
export const ARC = [2, 3, 1, 2, 3, 1] as const;

/** The derivative of the picture in s, by a central difference of relative size 10^-5. */
function slope(c: Cover, s: C): C {
  const h = by(1e-5, s), u = add(s, h), v = sub(s, h);
  return div(sub(place(c, u, under(c, u)), place(c, v, under(c, v))), by(2, h));
}
const unit = (a: C): C => by(1 / (abs(a) || 1), a);
/** The points 1 to 6 with the outward normal at each. The normal at z is z, and dz = 2s ds. */
export function points(c: Cover): { at: C; out: C }[] {
  const half = [0, 1, 2].map((i) => {
    const e = i === c.j ? edge(c, 0) : edge(c, ANGLES[i] - ANGLES[c.j]), sign = i === c.j ? { s: e.s, k: [0, 0] as C } : e;
    return { at: place(c, sign.s, sign.k), out: unit(mul(slope(c, sign.s), div(ZETA[i], sign.s))) };
  });
  return [...half, ...half.map((h) => ({ at: minus(h.at), out: minus(h.out) }))];
}
/** The node a, over z' = -ζ, between the point j and its opposite; b is its negative. And the direction of the component that hangs there, and the
 *  outward normal of the middle disk, -ζ/s'. */
export function node(c: Cover): { at: C; way: C; out: C } {
  const q = waist(c), half = (ANGLES[c.j] + Math.PI) / 2, t = turn(half);
  const s = mul(t, root(sub([1, 0], mul(q, conj(mul(t, t))))));
  return { at: by(B, s), way: t, out: unit(div(mul(t, t), s)) };
}

// ---- the hexagon -------------------------------------------------------------------------------------------------------------------------
const near = (p: C, a: C, b: C): C => { const d = sub(b, a), t = Math.min(1, Math.max(0, ((p[0] - a[0]) * d[0] + (p[1] - a[1]) * d[1]) / (d[0] * d[0] + d[1] * d[1]))); return add(a, by(t, d)); };
/** The corners of the hexagon at the two ends of the side at ζ. */
export const ends = (j: number): [C, C] => [turn(ANGLES[j] - 30 * DEG), turn(ANGLES[j] + 30 * DEG)];
/** The point of the boundary of the hexagon that is nearest to p. */
export function boundary(p: C): C {
  const all = ZETA.map((_, j) => { const [a, b] = ends(j); return near(p, a, b); }), r = abs(p);
  if (r > 0 && along(nearest(p), by(1 / r, p)) <= CUT) all.push(by(1 / r, p));
  return all.reduce((best, x) => (abs(sub(x, p)) < abs(sub(best, p)) ? x : best));
}
export const inside = (p: C): boolean => abs(p) <= 1 && along(nearest(p), p) <= CUT;
export const clamp = (p: C): C => (inside(p) ? p : boundary(p));
/** A pointer is hardly ever exactly on the boundary. A strip along it, SNAP wide, is the boundary itself, and the next strip is drawn out to meet it. */
const SNAP = 0.03, FREE = 0.12;
/** The nearest point of the boundary, which is a corner of the hexagon if one is very near. */
const edgeOf = (p: C): C => { const e = boundary(p); return [0, 1, 2].flatMap(ends).find((v) => abs(sub(v, e)) < 0.04) ?? e; };
export function snap(raw: C): C {
  if (!inside(raw)) return edgeOf(raw);
  const e = boundary(raw), d = abs(sub(raw, e));
  return d >= FREE ? raw : d <= SNAP ? edgeOf(raw) : add(e, by(((d - SNAP) * FREE) / (FREE - SNAP) / d, sub(raw, e)));
}
/** A place of the pointer that snap takes to p. */
export function unsnap(p: C): C {
  const e = boundary(p), d = abs(sub(p, e));
  return d >= FREE || d < 1e-9 ? p : add(e, by((SNAP + (d * (FREE - SNAP)) / FREE) / d, sub(p, e)));
}

/** Where z_0 is: inside, in a cut corner, on an arc, on a side, or where a side meets an arc. `j` is 1, 2, 3 for ζ_12, ζ_23, ζ_13. */
export type Where = { at: "inside" } | { at: "near"; j: number } | { at: "side"; j: number } | { at: "arc"; arc: number } | { at: "end"; j: number; arc: number };
export function where(p: C): Where {
  const j = nearest(p), side = along(j, p) > CUT - 1e-7, arc = abs(p) > 1 - 1e-7;
  // Arc j+1 follows ζ_j counterclockwise: arc 2 after ζ_12, arc 3 after ζ_23, arc 1 after ζ_13.
  const after = mul(conj(ZETA[j]), p)[1] > 0, a = after ? (j + 1) % 3 + 1 : j + 1;
  return side && arc ? { at: "end", j: j + 1, arc: a } : side ? { at: "side", j: j + 1 } : arc ? { at: "arc", arc: a } : along(j, p) > CORNER ? { at: "near", j: j + 1 } : { at: "inside" };
}
const six = (n: number) => ((n - 1) % 6) + 1;
/** The components of S as in the text. */
export function components(w: Where): string[] {
  if (w.at === "arc") return [["(456q)", "(q123)"], ["(234q)", "(q561)"], ["(345q)", "(q612)"]][w.arc - 1];
  if (w.at !== "side" && w.at !== "end") return ["S"];
  const j = w.j, b = `(${six(j + 4)}${six(j + 5)}b)`, a = `(a${six(j + 1)}${six(j + 2)})`;
  if (w.at === "side") return [b, `(${j}a${j + 3}b)`, a];
  // After ζ_j the middle disk splits into {b, j} and {a, j+3}, before it into {j, a} and {j+3, b}.
  return w.arc === j ? [b, `(q${j + 3}b)`, `(${j}aq)`, a] : [b, `(b${j}q)`, `(qa${j + 3})`, a];
}

/** The direction from which z_0 tends to ζ, as a line in the hexagon from ζ to p: the points with the arg k of p. */
export const ray = (p: C): C[] => { const j = nearest(p), k = toK(j, p); return Array.from({ length: 13 }, (_, i) => fromK(j, by(i / 12, k))); };

// ---- a point of S and the point of D under it ----------------------------------------------------------------------------------------------
/** The place in the hexagon of the point k of D, by 6: the p with k(p)/g(p) = k, found by bisection along its direction. */
function drawn(j: number, k: C): C {
  const z = fromK(j, k), i = nearest(z), ki = i === j ? k : toK(i, z), r = abs(ki);
  if (along(i, z) <= CORNER) return z;
  if (r === 0) return by(CUT, ZETA[i]);
  const at = (t: number) => fromK(i, by(t / r, ki));
  let lo = r, hi = 1;
  for (let n = 0; n < 60; n++) { const t = (lo + hi) / 2, x = along(i, at(t)); if (x > CUT || t / stretch(depth(x)) < r) lo = t; else hi = t; }
  return at(hi);
}
/** `p` is the place in the hexagon, `up` the place of one point of S over it; the other is its negative. `middle`: it is on the middle disk. */
export interface Pair { p: C; up: C; middle: boolean }
/** The two points of S over the point drawn at p. */
export function over(c: Cover, p: C): Pair {
  const j = nearest(p), k = by(1 / stretch(depth(along(j, p))), toK(j, p)), kc = j === c.j ? k : toK(c.j, fromK(j, k)), s = root(square(c, kc));
  return { p, up: place(c, s, kc), middle: false };
}
/** The point of S at the place `at` of the picture, by Newton's method in s from the nearest of some known points. */
export function point(c: Cover, at: C): Pair | undefined {
  let best: C = [0, 0], far = abs(at);
  const try1 = (k: C) => { const s = root(square(c, k)), f = place(c, s, k); for (const sign of [1, -1]) { const d = Math.hypot(at[0] - sign * f[0], at[1] - sign * f[1]); if (d < far) { far = d; best = by(sign, s); } } };
  for (let i = 0; i < 9; i++) for (let n = 0; n < 24; n++) { const k = toK(c.j, by((i + 0.5) / 9, turn((n * Math.PI) / 12 + 0.01))); try1(k); if (c.lam > 1) try1(by(1 / c.lam, k)); }
  let s = best;
  if (abs(s) > 0) for (let n = 0; n < 12; n++) { const k = under(c, s), step = div(sub(place(c, s, k), at), slope(c, s)); const size = abs(step) / abs(s); s = sub(s, size > 0.5 ? by(0.5 / size, step) : step); }
  const k = under(c, s), f = place(c, s, k);
  if (!(abs(sub(f, at)) < 1e-3) && abs(at) > 0.02) return;
  if (k[0] < -1e-3 * Math.max(1 / c.lam, abs(k))) return;
  const kk: C = [Math.max(0, k[0]), k[1]];
  return { p: drawn(c.j, kk), up: f, middle: c.lam > 1e6 && abs(kk) < 1e-5 };
}
