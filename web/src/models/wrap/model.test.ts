import { describe, expect, it } from "vitest";
import { b, chi0, chi1, curveU, curveY, cut, dots, EPS, FLAT, hidden, meets, MOST, RED, shown, solve, strand, turned, wrap, wrapping, type Curve } from "./model";

const S = Array.from({ length: 401 }, (_, i) => -1.2 + (2.4 * i) / 400), T = Array.from({ length: 81 }, (_, i) => (MOST * i) / 80);
/** The crossings of x = 0 counted along the cut curve itself, without solving an equation. */
const crossings = (f: Curve) => { let n = 0; for (const p of cut(f, -1.04, 1.04, 900)) for (let i = 1; i < p.length; i++) if (p[i - 1][0] > 0 !== p[i][0] > 0) n++; return n; };

describe("the functions of 5.3-5", () => {
  it("are nondecreasing, ±1 at the ends, and χ_1 = 0 at the red points", () => {
    for (const f of [chi0, chi1]) { S.slice(1).forEach((s, i) => expect(f(s)).toBeGreaterThanOrEqual(f(S[i]))); expect(f(-1.1)).toBe(-1); expect(f(1.1)).toBe(1); }
    expect(Math.abs(chi1(FLAT))).toBe(0); expect(Math.abs(chi1(-FLAT / 2))).toBe(0);
  });
  it("b grows from 0, stays below the stop, and that is nearer than the red points", () => {
    expect(b(0)).toBe(0);
    T.slice(1).forEach((t, i) => { expect(b(t)).toBeGreaterThan(b(T[i])); expect(b(t)).toBeLessThan(EPS); });
    for (const a of RED) expect(Math.abs(a)).toBeGreaterThan(EPS);
  });
  it("the isotopy is positive: the argument never decreases at infinity and never increases at 0", () => {
    for (const c of [curveY, curveU]) T.slice(1).forEach((t, i) => { expect(c(t)(1)).toBeGreaterThanOrEqual(c(T[i])(1)); expect(c(t)(-1)).toBeLessThanOrEqual(c(T[i])(-1)); });
  });
  it("the u-curve never reaches the stop and the y-curve crosses no red point", () => {
    for (const t of T) { expect(curveU(t)(1)).toBeLessThan(EPS); for (const s of S) if (Math.abs(s) <= FLAT) expect(Math.abs(curveY(t)(s))).toBeLessThan(Math.abs(RED[0])); }
  });
});

describe("the intersection points", () => {
  it("are those of Example 5.3-10 after N full turns", () => {
    for (const N of [1, 2]) {
      expect(meets(curveY(N)).map((p) => p.turns)).toEqual(Array.from({ length: 2 * N + 1 }, (_, i) => i - N));
      expect(meets(curveU(N)).map((p) => 0 - p.turns)).toEqual(Array.from({ length: N + 1 }, (_, i) => N - i));
    }
  });
  it("are as many as the crossings of the drawn curves, for every t > 0", () => {
    for (const t of T.slice(1)) { expect(crossings(curveY(t))).toBe(meets(curveY(t)).length); expect(crossings(curveU(t))).toBe(meets(curveU(t)).length); }
  });
  it("are counted in the sentence as they are drawn, also just before a new one appears", () => {
    for (let i = 1; i <= 20000; i++) { const t = (MOST * i) / 20000, n = shown(t); expect(n).toBeGreaterThan(0); expect(Math.abs(n - t)).toBeLessThan(0.0501); for (const c of [curveY, curveU]) expect(meets(c(n)).length).toBe(meets(c(t)).length); }
  });
  it("lie on the curve, k > 0 above |y| = 1 and every n > 0 below |u| = 1", () => {
    for (const p of meets(curveY(2))) { expect(curveY(2)(p.s)).toBeCloseTo(p.turns, 9); expect(Math.round(p.s * 1e6) * p.turns > 0).toBe(p.turns !== 0); }
    for (const p of meets(curveU(2))) expect(p.s).toBeLessThan(1e-6);
    expect(solve(curveU(2), 1)).toBeUndefined();
  });
});

describe("the drawing", () => {
  it("cuts the curve at the dashed sides and keeps every point", () => {
    for (const t of T) for (const c of [curveY, curveU]) {
      const all = cut(c(t), -1.04, 1.04);
      all.forEach((p, i) => { for (const [x, s] of p) { expect(Math.abs(x)).toBeLessThanOrEqual(0.5); expect(Math.abs(wrap(x + c(t)(s)))).toBeLessThan(1e-6); } if (i) expect(Math.abs(p[0][0] - all[i - 1].at(-1)![0])).toBeCloseTo(1, 6); });
    }
  });
  it("turns an end back into the wrapping", () => { for (const t of T) expect(wrapping(turned(t))).toBeCloseTo(t, 8); });
  it("gives a strand that starts in front, goes to the left for k > 0, and ends after k turns", () => {
    for (const k of [-2, -1, -0.4, 0, 0.7, 1, 2]) {
      const p = strand(k);
      expect(p[0].back).toBe(false); expect(p.at(-1)!.line.at(-1)![0]).toBeCloseTo(-k, 12);
      for (const { back, line } of p) expect(Math.cos(2 * Math.PI * line[12][0]) < 0).toBe(back);
      expect(p.filter((q) => q.back).length).toBe(Math.floor(Math.abs(k) + 0.75));
      for (const { back, line } of p) expect(hidden(line[12][0])).toBe(back);
    }
  });
  it("shows n dots inside the strand", () => { for (const n of [0, 1, 2]) { const on = dots(n).filter((d) => d.seen); expect(on.length).toBe(n); for (const d of on) expect(d.h).toBeLessThan(1); } });
});
