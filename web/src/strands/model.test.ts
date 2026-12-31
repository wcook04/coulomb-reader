import { describe, expect, test, vi } from "vitest";
import { angle, centre, common, corners, lifts, meet, minus, size, slice, slopes, type Pt, type Strand } from "./model";
import { SCENES, keep } from "./scenes";

// Thousands of random cases: a busy computer needs more than the usual five seconds.
vi.setConfig({ testTimeout: 60_000 });

// The same random numbers each time.
let seed = 7;
const random = () => { seed = (seed * 48271) % 2147483647; return seed / 2147483647; };
const strand = (w = 3): Strand => [w * (random() - 0.5), w * (random() - 0.5), w * (random() - 0.5)];
const N = 20000;
/** Barycentric coordinates of x, found without anything that model.ts says about the triangle. */
function weights([a, b, c]: Pt[], x: Pt): number[] {
  const area = (p: Pt, q: Pt, s: Pt) => (q.theta - p.theta) * (s.r - p.r) - (s.theta - p.theta) * (q.r - p.r), all = area(a, b, c);
  return [area(x, b, c) / all, area(a, x, c) / all, area(a, b, x) / all];
}
const inside = (t: Pt[], x: Pt) => weights(t, x).every((w) => w > 0);
const at = (t: Pt[], w: number[]): Pt => ({ theta: t.reduce((s, p, i) => s + w[i] * p.theta, 0), r: t.reduce((s, p, i) => s + w[i] * p.r, 0) });
const near = (p: Pt, q: Pt, e = 1e-6) => Math.hypot(p.theta - q.theta, p.r - q.r) < e;

describe("one strand", () => {
  test("corners lie on both lines, and the triangle is a point exactly for the straight strand", () => {
    for (let i = 0; i < N; i++) {
      const h = strand(), d = 0.5 + 5 * random(), s = slopes(d);
      for (const [k, l] of [[0, 1], [1, 2], [0, 2]]) { const p = meet(h, s, k, l); expect(Math.abs(p.theta - h[l] - s[l] * p.r)).toBeLessThan(1e-9); expect(p.r).toBeCloseTo((h[l] - h[k]) / (s[k] - s[l]), 9); }
      const [p, q, o] = corners(h, d);
      expect(Math.abs(p.r - q.r)).toBeCloseTo(Math.abs(size(h)) / d, 9);
      const [a, b, c] = corners([h[0], (h[0] + h[2]) / 2, h[2]], d);
      expect(near(a, b) && near(b, c)).toBe(true);
      if (Math.abs(size(h)) > 1e-6) expect(near(p, q, 1e-9) || near(q, o, 1e-9)).toBe(false);
    }
  });
  test("a lift of the red point is inside exactly when it separates the middle level from the other two", () => {
    for (let i = 0; i < N; i++) {
      const h = strand(), a = random(), t = corners(h, 0.5 + 5 * random()), covered = lifts(h, a);
      for (let n = -4; n <= 4; n++) {
        const side = h.map((x) => x > a + n), alone = side[0] === side[2] && side[1] !== side[0];
        expect(inside(t, { theta: a + n, r: 0 })).toBe(alone);
        expect(covered.includes(n)).toBe(alone);
      }
    }
  });
  test("the slice is where the triangle meets r = 0", () => {
    for (let i = 0; i < N; i++) { const h = strand(), t = corners(h, 2), x = 4 * (random() - 0.5), on = slice(h); expect(inside(t, { theta: x, r: 0 })).toBe(!!on && on[0] < x && x < on[1]); }
  });
  test("the drawn strand passes through its levels, crosses the red lines as they say, and is straight when it should be", () => {
    for (let i = 0; i < 3000; i++) {
      const h = strand(), a = 3 * (random() - 0.5), M = 80, xs = Array.from({ length: M + 1 }, (_, j) => angle(h, j / M));
      expect(xs[0]).toBeCloseTo(h[0], 12); expect(xs[M / 2]).toBeCloseTo(h[1], 12); expect(xs[M]).toBeCloseTo(h[2], 12);
      const turns = xs.slice(1).filter((x, j) => x > a !== xs[j] > a).length;
      expect(turns).toBe(Number(h[0] > a !== h[1] > a) + Number(h[1] > a !== h[2] > a));
      const s: Strand = [h[0], (h[0] + h[2]) / 2, h[2]], t = random();
      expect(angle(s, t)).toBeCloseTo(h[0] + t * (h[2] - h[0]), 12);
    }
  });
});

describe("two strands", () => {
  test("the disks agree at one point, the centre of the similarity, exactly when the strands form a bigon", () => {
    let bigons = 0, turned = 0;
    for (let i = 0; i < N; i++) {
      const h = strand(), g = strand(), d = 0.5 + 5 * random(), s = corners(h, d), t = corners(g, d), rho = size(g) / size(h), c = centre(h, g, d)!;
      // One triangle is the image of the other, corner to corner.
      const shift = { theta: t[0].theta - rho * s[0].theta, r: t[0].r - rho * s[0].r };
      for (const k of [1, 2]) expect(Math.hypot(t[k].theta - rho * s[k].theta - shift.theta, t[k].r - rho * s[k].r - shift.r)).toBeLessThan(1e-6 * (1 + Math.abs(rho)));
      // The two maps are affine in the same barycentric coordinates. Their difference is the triangle of h - g, and it has the value 0 at w.
      const w = weights(corners(minus(h, g), d), { theta: 0, r: 0 }), one = at(s, w), two = at(t, w), scale = 1e-6 * (1 + Math.max(...w.map(Math.abs)));
      expect(near(one, two, scale) && near(one, c, scale)).toBe(true);
      const sign = minus(h, g).map((x) => x > 0), bigon = sign[0] === sign[2] && sign[1] !== sign[0];
      expect(w.every((x) => x > 0)).toBe(bigon);
      expect(inside(s, c)).toBe(bigon); expect(inside(t, c)).toBe(bigon);
      expect(lifts(minus(h, g), 0).includes(0)).toBe(bigon);
      if (bigon) { bigons++; if (rho < 0) turned++; }
    }
    expect(bigons).toBeGreaterThan(1000); expect(turned).toBeGreaterThan(300); expect(bigons - turned).toBeGreaterThan(300);
  });
  test("a triangle that is a point has that point as the centre", () => {
    for (let i = 0; i < N; i++) { const a = random(), h = strand(), c = centre(h, [a, a, a], 2)!; expect(near(c, { theta: a, r: 0 })).toBe(true); expect(common(h, [a, a, a])).toBe(lifts(h, a).length); }
  });
  test("translates have no common point", () => { expect(centre([0, 1, 0], [0.5, 1.5, 0.5], 2)).toBeUndefined(); expect(common([0, 1, 0], [0.5, 1.5, 0.5])).toBe(0); });
});

test("in every position that a reader can reach, the drawn strands cross as their levels say", () => {
  for (const id of ["adjacent", "same"] as const) {
    const s = SCENES[id], [lo, hi] = s.range;
    for (let x = lo; x <= hi; x += 0.013) for (let y = lo; y <= hi; y += 0.013) {
      if (Math.abs(x - y) < 0.004) continue;
      const h: Strand = [s.strands[0][0], x, s.strands[0][2]], g: Strand = [s.strands[1][0], y, s.strands[1][2]], M = 60;
      let turns = 0;
      for (let j = 1; j <= M; j++) if (angle(h, j / M) > angle(g, j / M) !== angle(h, (j - 1) / M) > angle(g, (j - 1) / M)) turns++;
      expect(turns).toBe(x < y ? 2 : 0);
      expect(common(h, g)).toBe(x < y ? 1 : 0);
    }
  }
});
test("the red scene reaches two lifts, and a middle point never stands on a red strand", () => {
  const s = SCENES.red, [h0, , h2] = s.strands[0], seen = new Set<number>();
  for (let x = s.range[0]; x <= s.range[1]; x += 0.001) { const m = keep(s, s.strands, 0, x); for (const a of s.red) expect(Math.abs(m - a)).toBeGreaterThan(0.004); seen.add(lifts([h0, m, h2], s.red[0]).length); }
  expect([...seen].sort()).toEqual([0, 1, 2]);
});
