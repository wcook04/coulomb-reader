import { describe, expect, it } from "vitest";
import { abs, add, ARC, boundary, branch, by, components, cover, CUT, div, ends, inside, mul, node, over, point, points, sides, snap, sub, turn, unsnap, where, ZETA, type C } from "./model";

const DEG = Math.PI / 180, close = (a: C, b: C, e = 1e-6) => expect(abs(sub(a, b))).toBeLessThan(e);
const mid = (arc: number): C => turn([240, 0, 120][arc - 1] * DEG);
/** Points throughout the closed hexagon. */
const grid: C[] = [];
for (let x = -1; x <= 1.0001; x += 0.08) for (let y = -1; y <= 1.0001; y += 0.08) if (inside([x, y])) grid.push([x, y]);
for (let j = 0; j < 3; j++) { const [a, b] = ends(j); for (let t = 0; t <= 1; t += 0.1) grid.push(add(a, by(t, sub(b, a)))); for (let t = 0; t <= 60; t += 6) grid.push(mul(b, turn(t * DEG))); }

describe("the double cover", () => {
  it("is the regular hexagon of Figure 13 for z_0 = 0, with 3 at the top", () => points(cover([0, 0])).forEach((p, i) => { close(p.at, turn((-30 + 60 * i) * DEG)); close(p.out, p.at, 1e-4); }));
  it("has its marked points over the ζ, outside the corners in the coordinate s itself", () => {
    for (const p of grid) { const c = cover(p); if (c.depth > 0) continue; close(branch(c), p); points(c).forEach((q, i) => close(add(mul(q.at, q.at), p), ZETA[i % 3])); }
  });
  it("has a boundary that runs through 1, ..., 6 counterclockwise and lies over the circle", () => {
    for (const p of grid) {
      const c = cover(p), all = sides(c), dots = points(c);
      all.forEach((line, n) => {
        close(line[0], dots[n].at, 2e-4); close(line[line.length - 1], dots[(n + 1) % 6].at, 2e-4);
        if (c.depth === 0) { const z = line.map((s) => add(mul(s, s), p)); z.forEach((w) => expect(abs(w)).toBeCloseTo(1, 6)); const m = mid(ARC[n]); z.forEach((w) => expect(w[0] * m[0] + w[1] * m[1]).toBeGreaterThan(0.499)); }
      });
    }
  });
  it("is drawn injectively: the boundary curve does not cross itself and goes round once", () => {
    const left = (a: C, b: C, c: C) => (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]);
    for (const p of grid) {
      const w = where(p), line = sides(cover(p)).flatMap((l) => l.slice(0, -1)), n = line.length;
      let area = 0, crossings = 0;
      for (let i = 0; i < n; i++) {
        const a = line[i], b = line[(i + 1) % n]; area += a[0] * b[1] - a[1] * b[0];
        for (let k = i + 2; k < n; k++) {
          if (i === 0 && k === n - 1) continue;
          const u = line[k], v = line[(k + 1) % n];
          if (left(a, b, u) * left(a, b, v) < -1e-16 && left(u, v, a) * left(u, v, b) < -1e-16) {
            // At a node or at q two parts of the curve touch. Anything else would be a fault.
            const at = by(0.5, add(a, u)), nodes = [[0, 0] as C, node(cover(p)).at, by(-1, node(cover(p)).at)];
            if (w.at === "inside" || w.at === "near" || Math.min(...nodes.map((q) => abs(sub(q, at)))) > 0.03) crossings++;
          }
        }
      }
      expect(area, String(p)).toBeGreaterThan(0.5); expect(crossings, `${p}`).toBe(0);
    }
  });
  it("moves continuously with z_0", () => {
    const step = 1e-3;
    for (const p of grid) for (const d of [[step, 0], [0, step]] as C[]) {
      const q = add(p, d); if (!inside(q) || abs(boundary(p)) === 0 || abs(sub(boundary(p), p)) < 0.02) continue;
      points(cover(p)).forEach((a, i) => close(a.at, points(cover(q))[i].at, 0.02));
    }
  });
});

describe("the limits", () => {
  it("splits at q on an arc, with 2, 3, 4 above and 5, 6, 1 below for arc 2", () => {
    const y = points(cover([1, 0])).map((p) => p.at[1]);
    expect([y[1], y[2], y[3]].every((v) => v > 0.1)).toBe(true); expect([y[4], y[5], y[0]].every((v) => v < -0.1)).toBe(true);
  });
  it("has for z_0 → ζ_13 a round middle disk with 3 above, 6 below, a on the left, b on the right", () => {
    const c = cover(by(CUT, ZETA[2])), p = points(c).map((x) => x.at), a = node(c).at;
    close(p[2], [0, 0.45], 1e-3); close(p[5], [0, -0.45], 1e-3); close(a, [-0.45, 0], 1e-3);
    for (const i of [3, 4]) expect(p[i][0]).toBeLessThan(a[0]); for (const i of [0, 1]) expect(p[i][0]).toBeGreaterThan(-a[0]);
  });
  it("places q in the middle disk by the direction of z_0", () => {
    // From q the boundary of the middle disk is seen with harmonic measure. In the disk coordinate with centre q the nodes are at ±90° and the
    // points j, j+3 at ψ and ψ + 180°, where ψ is the direction of z_0 from the normal at ζ: (R_j / R_node)² = -e^{2iψ}.
    for (const t of [0.1, 0.3, 0.5, 0.8]) for (let j = 0; j < 3; j++) {
      const [e, f] = ends(j), p = add(e, by(t, sub(f, e))), c = cover(p), k = by(c.lam, c.k0), psi = Math.atan2(k[1], k[0]);
      // In k' the map to the disk with centre k0' is (k' - k0')/(k' + conj k0'), equal to 1 at the node k' = ∞.
      const w = div(by(-1, k), [k[0], -k[1]]);
      close(w, by(-1, turn(2 * psi))); expect(abs(k)).toBeCloseTo(1, 6);
    }
  });
  it("has nodes where the boundary comes together", () => {
    for (let j = 0; j < 3; j++) { const c = cover(by(CUT, ZETA[j])), a = node(c).at, d = sides(c).map((l) => Math.min(...l.map((x) => abs(sub(x, a))))).sort((x, y) => x - y); expect(d[1]).toBeLessThan(0.02); expect(d[2]).toBeGreaterThan(0.1); }
  });
  it("names the components as in 8.3-10", () => {
    const side = (j: number) => components(where(by(CUT, ZETA[j - 1]))).join(""), arc = (n: number) => components(where(mid(n))).join("");
    expect([side(3), side(1), side(2)]).toEqual(["(12b)(3a6b)(a45)", "(56b)(1a4b)(a23)", "(61b)(2a5b)(a34)"]);
    expect([arc(1), arc(2), arc(3)]).toEqual(["(456q)(q123)", "(234q)(q561)", "(345q)(q612)"]);
  });
  it("names the components where a side meets an arc as the picture has them", () => {
    for (let j = 0; j < 3; j++) ends(j).forEach((e) => {
      const w = where(e), c = cover(e), p = points(c).map((x) => x.at), a = node(c).at; expect(w.at).toBe("end");
      // The middle disk splits at q; each name says which of a and b is with the point j.
      const names = components(w), same = p[j][0] * a[0] + p[j][1] * a[1] > 0;
      expect(names.some((n) => n.includes(String(j + 1)) && n.includes("a") && n.includes("q"))).toBe(same);
    });
  });
});

describe("the hexagon", () => {
  it("has its sides in the order of the text", () => {
    const seen: string[] = []; for (let t = -60; t < 300; t += 60) { const w = where(boundary(by(0.99, turn(t * DEG)))); seen.push(w.at === "side" ? `side ${w.j}` : w.at === "arc" ? `arc ${w.arc}` : w.at); }
    expect(seen).toEqual(["side 1", "arc 2", "side 2", "arc 3", "side 3", "arc 1"]);
  });
  it("holds the pointer to the boundary and gives the place back", () => { for (const p of grid) { expect(inside(by(1 - 1e-9, snap(p)))).toBe(true); if (abs(sub(boundary(p), p)) > 1e-6) close(snap(unsnap(p)), p, 1e-5); } });
});

describe("a point of S", () => {
  it("is found again from its place in the picture", () => {
    for (const p of grid.filter((_, i) => i % 4 === 0)) for (const d of [[0.1, 0.2], [-0.5, 0.3], [0.3, -0.6], [-0.75, 0.05]] as C[]) {
      const c = cover(p), two = over(c, d), one = point(c, two.up)!;
      expect(one, `${p} ${d}`).toBeDefined(); close(one.up, two.up, 2e-3); close(one.p, d, 1e-2);
    }
  });
  it("is over ζ on the middle disk", () => { const c = cover(by(CUT, ZETA[2])); expect(point(c, [0.1, 0.1])!.middle).toBe(true); expect(point(c, [-0.9, 0.1])!.middle).toBe(false); expect(point(c, [0, 0.8])).toBeUndefined(); });
});
