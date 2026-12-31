// The mathematics of the moving picture. Angles are measured in turns, so that the circle is R/Z, and log y = r + iθ is drawn with the
// same unit in both directions. A strand is a lift to R of its angles at the three levels: h[0] at the bottom, on the configuration c_1,
// h[1] in the middle, on c_2, and h[2] at the top, on c_3 (main.tex 1572, 2107-2110: the source of a strand diagram is at the bottom, and
// D_23 ∘ D_12 has D_23 on top). The wrapped Lagrangian T_k is the line θ = h_k + s_k r with s_1 > s_2 > s_3 equally spaced, which is
// T_1 > T_2 > T_3 (main.tex 1849, 1857: T_1 is ahead for large r and behind for small r). On the page r increases upwards and θ to the
// left, as in edition/figures and in the drawings of the paper, so that the page has the orientation of the complex plane of log y.
//
// 1. Corners. T_k and T_l meet where (s_k - s_l) r = h_l - h_k. With d the spacing of the slopes, r_12 = (h_2 - h_1)/d and
//    r_23 = (h_3 - h_2)/d. The three lines pass through one point exactly when r_12 = r_23, that is when h_2 = (h_1 + h_3)/2.
// 2. The point (a, 0). Relative to T_2, the lines T_1 and T_3 are θ' = (h_1 - h_2) + d r and θ' = (h_3 - h_2) - d r. If h_1 + h_3 > 2 h_2
//    they meet at θ' > 0, and the open triangle is 0 < θ' < min of the two. On r = 0 this is h_2 < θ < min(h_1, h_3). If h_1 + h_3 < 2 h_2 it is
//    max(h_1, h_3) < θ < h_2 in the same way. So (a, 0) is inside exactly when a separates h_2 from both h_1 and h_3. Nothing here used
//    that a is one lift and no other, so the disk in C^* covers the red point as often as there are integers n with a + n in that interval.
// 3. Two strands h and g. The sides of their triangles are parallel in pairs, so f_g = ρ f_h + c in log y, where ρ = size(g)/size(h) is real.
//    Such a map is holomorphic and carries corner to corner, also for ρ < 0, where it turns the triangle by half a turn. So it carries the
//    holomorphic map f_h of the disk to f_g. The difference f_h - f_g has its three boundary arcs on the lines θ = (h_k - g_k) + s_k r: it is
//    the map of the strand h - g, and by 2 it takes the value 0 inside the disk exactly when 0 separates h_2 - g_2 from the other two
//    differences. It is injective (or constant, for ρ = 1), so that happens at one point of the disk at most. There f_h = c/(1 - ρ), the centre of the
//    similarity. For ρ = 1 the triangles are translates and there is no such point, or the strands are equal. If one triangle is a point p,
//    the centre is p.

export type Strand = readonly [number, number, number];
export interface Pt { theta: number; r: number }
/** The slopes of the three lines, with spacing d. */
export const slopes = (d: number): Strand => [d, 0, -d];
/** Where the lines of levels k and l meet. */
export const meet = (h: Strand, s: Strand, k: number, l: number): Pt => { const r = (h[l] - h[k]) / (s[k] - s[l]); return { theta: h[k] + s[k] * r, r }; };
/** The corners p_12, p_23, p_13 of the triangle. */
export const corners = (h: Strand, d: number): [Pt, Pt, Pt] => { const s = slopes(d); return [meet(h, s, 0, 1), meet(h, s, 1, 2), meet(h, s, 0, 2)]; };
/** Twice the distance of the middle point from the straight strand, with its side. The triangle has sides proportional to it. */
export const size = (h: Strand): number => h[0] + h[2] - 2 * h[1];
/** The open interval in which the triangle meets the circle r = 0, or none. */
export function slice(h: Strand): [number, number] | undefined {
  const lo = Math.min(h[0], h[2]), hi = Math.max(h[0], h[2]);
  return h[1] < lo ? [h[1], lo] : h[1] > hi ? [hi, h[1]] : undefined;
}
/** The integers n for which the triangle covers the lift a + n of the red point. */
export function lifts(h: Strand, a: number): number[] {
  const on = slice(h), out: number[] = [];
  if (on) for (let n = Math.floor(on[0] - a) + 1; a + n < on[1]; n++) out.push(n);
  return out;
}
export const minus = (h: Strand, g: Strand): Strand => [h[0] - g[0], h[1] - g[1], h[2] - g[2]];
/** How often the two disks have a common value at a common point of the disk, over all lifts. */
export const common = (h: Strand, g: Strand): number => lifts(minus(h, g), 0).length;
/** The centre of the similarity that carries the triangle of h to that of g. None if one is a translate of the other. */
export function centre(h: Strand, g: Strand, d: number): Pt | undefined {
  const p = corners(h, d)[2], q = corners(g, d)[2], a = size(h), b = size(g);
  // f_h = c/(1 - ρ) with c = q - ρp and ρ = b/a is (aq - bp)/(a - b), which also holds when a = 0.
  return a === b ? undefined : { theta: (a * q.theta - b * p.theta) / (a - b), r: (a * q.r - b * p.r) / (a - b) };
}

/**
 * The strand between its levels: t = 0 at the bottom, 1/2 in the middle, 1 at the top. It is a parabola on each half, once differentiable, monotone
 * on each half, and straight when h_2 is the mean of h_1 and h_3. So it crosses a vertical line exactly where its levels say.
 */
export function bezier(h: Strand): { mid: number; low: number; high: number } {
  const p = h[1] - h[0], q = h[2] - h[1], mid = p * q > 0 ? (2 * p * q) / (p + q) : 0;
  // Control points of the two parabolas: the tangent at the middle level meets the levels a quarter of the way below and above it.
  return { mid, low: h[1] - mid / 2, high: h[1] + mid / 2 };
}
export function angle(h: Strand, t: number): number {
  const { low, high } = bezier(h), [a, c, b, s] = t < 0.5 ? [h[0], low, h[1], 2 * t] : [h[1], high, h[2], 2 * t - 1];
  return (1 - s) * (1 - s) * a + 2 * s * (1 - s) * c + s * s * b;
}
