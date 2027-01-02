// The mathematics of the wrapped curves. One black point and c_1 = c_2 = c with θ = 0, which is the case of Example 5.3-10 (Example 1.7b).
// Angles are counted in turns, so arg = 1 is 2π. The height s stands for log|·|, scaled so that the curves have a constant argument for |s| ≥ 1.
//
// 1. The curves (5.3-5). With h_t = t χ_1 + b χ_0 and h_t^- = t min(χ_1, 0) + b^- χ_0, in turns, T_{c_1} wrapped by t is
//      arg y = h_t(s),   arg u = h_t^-(s),
//    and T_{c_2} is arg y = 0, arg u = 0. Both χ are odd and nondecreasing, and equal to ±1 for |s| ≥ 1. χ_1 = 0 for |s| ≤ FLAT, where the red points
//    are. χ_0 = sin(πs/2) grows strictly on [-1, 1], so h_t and h_t^- do too, for t > 0. They are once differentiable here. Smoothing them changes no
//    value at the ends, and by 2 no count. b = b^- = EPS t/(t + 0.4) grows from 0 at t = 0 towards EPS, the place of the stop, and EPS is less than the
//    distance 1/4 from c to a_1 and a_2.
// 2. The points. The two curves meet where arg y, or arg u, is an integer. The ranges are
//      h_t: (-t - b, t + b),   h_t^-: (-t - b, b)   with 0 < b < 1,
//    and each value in them is taken once. So the points are k with |k| < t + b in the cylinder of y, and h^- = -n with 0 ≤ n < t + b in that of u.
//    For t = N ≥ 1 this is |k| ≤ N and 0 ≤ n ≤ N, since 0 < b < 1: 2N + 1 points and N + 1 points, as in Example 5.3-10.
// 3. The strand (5.3-11, 5.3-12). The path starts at c on |y| = 1, follows T_{c_1}^w to the point k, where its argument has grown by k turns, and returns
//    along T_{c_2}, where the argument is constant. So arg y along the strand grows by k, and it is homotopic to the straight strand arg y = k τ, 0 ≤ τ ≤ 1.
//    In the cylinder of u the argument goes from 0 to -n in the same way: n clockwise turns, the weight.
// 4. The page. Its horizontal coordinate is x = -arg, so the argument grows to the left as in the figures. A strand with k > 0 therefore goes to
//    the left where it is in front, and the point k > 0 lies above |y| = 1. On the cylinder in perspective x = 0 is in front.

export const EPS = 0.16, FLAT = 0.1, MOST = 2;
/** The red points a_1 and a_2, as places on the page (x = -arg). */
export const RED = [-0.25, 0.25] as const;
const ROUND = 0.2, clamp = (v: number, lo: number, hi: number) => Math.min(hi, Math.max(lo, v));

/** From 0 to 1, with derivative 0 at both ends and constant speed between ROUND and 1 - ROUND. */
function ramp(v: number): number {
  const u = Math.min(v, 1 - v), c = 1 - ROUND, r = u < ROUND ? (u * u) / (2 * ROUND * c) : (u - ROUND / 2) / c;
  return v <= 0.5 ? r : 1 - r;
}
export const chi0 = (s: number): number => Math.sin((Math.PI / 2) * clamp(s, -1, 1));
export const chi1 = (s: number): number => Math.sign(s) * ramp(clamp((Math.abs(s) - FLAT) / (1 - FLAT), 0, 1));
export const b = (t: number): number => (EPS * t) / (t + 0.4);

export type Curve = (s: number) => number;
/** arg y and arg u on the curve wrapped by t turns. */
export const curveY = (t: number): Curve => (s) => t * chi1(s) + b(t) * chi0(s);
export const curveU = (t: number): Curve => (s) => t * Math.min(chi1(s), 0) + b(t) * chi0(s);

/** The place where a curve has the argument `arg`, or none if this is not strictly between its values at the ends. */
export function solve(f: Curve, arg: number): number | undefined {
  let lo = -1, hi = 1;
  if (!(f(lo) < arg && arg < f(hi))) return undefined;
  for (let i = 0; i < 48; i++) { const m = (lo + hi) / 2; if (f(m) < arg) lo = m; else hi = m; }
  return (lo + hi) / 2;
}
/** All intersection points with arg = 0, by their number of turns. */
export function meets(f: Curve): { turns: number; s: number }[] {
  const out: { turns: number; s: number }[] = [];
  for (let k = Math.ceil(f(-1)); k <= f(1); k++) { const s = solve(f, k); if (s !== undefined) out.push({ turns: k, s }); }
  return out;
}
/** How far an end has turned, and the wrapping for which it has turned so far. */
export const turned = (t: number): number => t + b(t);
export function wrapping(end: number): number {
  let lo = 0, hi = MOST;
  for (let i = 0; i < 40; i++) { const m = (lo + hi) / 2; if (turned(m) < end) lo = m; else hi = m; }
  return end <= 0 ? 0 : (lo + hi) / 2;
}
/** The wrapping as the sentence writes it: to one decimal, or to two, cut off, where one decimal would have another number of points. */
export function shown(t: number): number {
  const count = (v: number) => (v > 0 ? meets(curveY(v)).length : 0), near = Math.round(t * 10) / 10;
  return count(near) === count(t) ? near : Math.max(0.01, Math.floor(t * 100 + 1e-9) / 100);
}
/** The place on the strip -1/2 ≤ x < 1/2. */
export const wrap = (x: number): number => x - Math.floor(x + 0.5);

export type Line = [x: number, s: number][];
/** The part of a curve from height s0 to height s1, cut where it crosses the dashed sides. Each piece has x in [-1/2, 1/2]. */
export function cut(f: Curve, s0: number, s1: number, steps = 160): Line[] {
  const lo = Math.min(s0, s1), hi = Math.max(s0, s1), at = [lo];
  for (let m = Math.ceil(f(lo) - 0.5); m + 0.5 <= f(hi); m++) { const s = solve(f, m + 0.5); if (s !== undefined && s > lo && s < hi) at.push(s); }
  at.push(hi);
  return at.slice(1).map((end, i) => {
    const from = at[i], n = Math.max(2, Math.ceil(((end - from) / 2) * steps)), by = Math.round(f((from + end) / 2));
    return Array.from({ length: n + 1 }, (_, j): [number, number] => { const s = from + ((end - from) * j) / n; return [clamp(by - f(s), -0.5, 0.5), s]; });
  });
}

/** The straight strand with k turns, cut into the parts in front (|x| ≤ 1/4 modulo 1) and behind. Each part is given by its places x and heights τ. */
export function strand(k: number): { back: boolean; line: Line }[] {
  const at = [0], far = Math.abs(k);
  for (let q = 0.25; q < far; q += 0.5) at.push(q / far);
  at.push(1);
  return at.slice(1).map((end, i) => ({ back: i % 2 === 1, line: Array.from({ length: 25 }, (_, j): [number, number] => { const h = at[i] + ((end - at[i]) * j) / 24; return [-k * h, h]; }) }));
}
/** The dots of a strand of weight n, at equal distances. Between two weights the next dot comes in from the upper end. */
export const dots = (n: number): { h: number; seen: number }[] => Array.from({ length: MOST }, (_, j) => ({ h: Math.min(1, (j + 1) / (n + 1)), seen: clamp(n - j, 0, 1) }));
/** Whether the place x turns from the front is behind the cylinder. */
export const hidden = (x: number): boolean => Math.cos(2 * Math.PI * x) < -1e-9;
