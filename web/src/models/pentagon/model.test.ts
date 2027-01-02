import { describe, expect, it } from "vitest";
import { CORNERS, depth, ends, LINES, mapAt, marks, NODES, on, PENTAGON, pointOf, REGIONS, sentence, settle, SIDES, slits, SPLIT, splits, START, take, TOUR, track, TRIANGLE, type Pair, type Pt, type Region, type State } from "./model";

const mix = (a: Pt, b: Pt, t: number): Pt => [a[0] + t * (b[0] - a[0]), a[1] + t * (b[1] - a[1])];
const close = (a: Pt, b: Pt, to = 9) => { expect(a[0]).toBeCloseTo(b[0], to); expect(a[1]).toBeCloseTo(b[1], to); };
const KS = [1, 2, 3, 4, 5, 6] as Region[];
/** The boundary of the image in the order in which it is passed, from the order of the turning points that the comment in model.ts lists. */
function boundary(s: State): Pt[] {
  const c = CORNERS, [m, n] = marks(s);
  const a = s.k === 2 ? [m, n] : s.k === 5 ? [n] : s.k === 6 ? [m] : [], b = s.k === 3 ? [m, n] : s.k === 6 ? [n] : [], d = s.k === 4 ? [m, n] : s.k === 5 ? [m] : [];
  return [c[6], ...a, c[1], ...b, c[2], c[3], c[4], c[5], ...d];
}
function winding(path: Pt[], p: Pt): number {
  let sum = 0;
  path.forEach((a, i) => { const b = path[(i + 1) % path.length], u = [a[0] - p[0], a[1] - p[1]], v = [b[0] - p[0], b[1] - p[1]]; sum += Math.atan2(u[0] * v[1] - u[1] * v[0], u[0] * v[0] + u[1] * v[1]); });
  return Math.round(sum / (2 * Math.PI)) || 0;
}
const grid = (n: number): Pt[] => Array.from({ length: n * n }, (_, i): Pt => [-3.3 + (6.6 * ((i % n) + 0.37)) / n, -5.7 + (5.7 * (Math.floor(i / n) + 0.41)) / n]).filter((p) => depth(PENTAGON, p) > 0);

describe("the lines", () => {
  it("have the crossings that the figure lists", () => {
    close(CORNERS[1], [0.42, 1.54]); close(CORNERS[2], [0.42, 0.294]); close(CORNERS[3], [1.7, 1.19]); close(CORNERS[4], [0, 2.38]); close(CORNERS[5], [0, 0.546]); close(CORNERS[6], [0.92, 1.19]);
    close(NODES.X, [0.42, 0.84]); close(NODES.P, [1.31, 1.463]); close(NODES.Q, [0.42, 2.086]); close(NODES.R, [1.31, 0.917]); close(NODES.L, [0, 1.834]);
  });
});

describe("the chart", () => {
  it("is one-to-one, and the two directions are inverse", () => { for (const p of grid(60)) close(pointOf(mapAt(p)), p); });
  it("meets all six regions, with parameters inside their limits", () => {
    const met = new Set<number>();
    for (const p of grid(60)) { const s = mapAt(p); met.add(s.k); expect(depth(REGIONS[s.k].par, s.u)).toBeGreaterThan(0); }
    expect([...met].sort()).toEqual(KS);
  });
  it("gives the same marks on both sides of an edge between two regions", () => {
    let edges = 0;
    for (const k of KS) for (const l of KS) if (k < l) {
      const common = REGIONS[k].drawn.filter((p) => REGIONS[l].drawn.includes(p));
      if (common.length < 2) continue;
      edges++;
      for (const t of [0, 0.3, 0.7, 1]) {
        const p = mix(common[0], common[1], t), inside = (r: Region) => { const c = REGIONS[r].drawn.reduce((a, q): Pt => [a[0] + q[0] / REGIONS[r].drawn.length, a[1] + q[1] / REGIONS[r].drawn.length], [0, 0] as Pt); return marks(mapAt(mix(p, c, 1e-9))); };
        const a = inside(k), b = inside(l);
        close(a[0], b[0], 6); close(a[1], b[1], 6);
      }
    }
    expect(edges).toBe(7);
  });
});

describe("the image", () => {
  it("has the small triangle covered twice and the rest once, for every map", () => {
    for (const p of grid(14)) {
      const path = boundary(mapAt(p));
      for (let x = 0.0137; x < 1.7; x += 0.083) for (let h = 0.31; h < 2.38; h += 0.0917) {
        const q: Pt = [x, h], inner = depth(TRIANGLE, q);
        // The image is not convex: the line of (12) cuts it into the quadrilateral 4 5 X Q and the triangle 2 3 Q.
        const whole = Math.max(depth([CORNERS[4], CORNERS[5], NODES.X, NODES.Q], q), depth([CORNERS[2], CORNERS[3], NODES.Q], q));
        if (Math.abs(inner) < 1e-6 || Math.abs(whole) < 1e-6) continue;
        expect(winding(path, q)).toBe(inner > 0 ? 2 : whole > 0 ? 1 : 0);
      }
    }
  });
  it("is drawn thick exactly where the boundary passes more than once", () => {
    for (const p of grid(16)) {
      const s = mapAt(p), path = boundary(s);
      for (const line of [1, 2, 3] as const) for (let t = 0.003; t < 2.1; t += 0.0171) {
        const q = on(line, t), dist = (a: Pt, b: Pt) => { const n = Math.hypot(b[0] - a[0], b[1] - a[1]); return n < 1e-9 ? 1 : Math.hypot(q[0] - a[0], q[1] - a[1]) + Math.hypot(q[0] - b[0], q[1] - b[1]) - n; };
        const passes = path.filter((a, i) => dist(a, path[(i + 1) % path.length]) < 1e-9).length;
        // Another side can cross the line in this point, so the thick part is compared with the passes along the line only.
        const thick = slits(s).some(([l, a, b]) => l === line && dist(a, b) < 1e-9);
        if (thick) expect(passes).toBeGreaterThan(1); else expect(passes).toBeLessThan(2);
      }
    }
  });
});

describe("the sides", () => {
  it("are the maps with the five splittings", () => {
    for (const pair of Object.keys(SIDES) as Pair[]) for (const t of [0.01, 0.2, 0.5, 0.52, 0.9, 0.99]) expect(splits(mapAt(mix(...SIDES[pair], t)))).toEqual([pair]);
    for (const p of grid(40)) expect(splits(mapAt(p))).toEqual([]);
  });
  it("have two splittings at a corner, and the ends are (36) and (14)", () => {
    expect(PENTAGON.map((p) => [...splits(mapAt(p))].sort().join())).toEqual(["45,61", "23,61", "23,56", "12,56", "12,45"]);
    expect(sentence(mapAt(PENTAGON[4]))).toBe("At the corner {(36)} the disk splits into disks with 4 and 5, with 1 and 2, and with 3 and 6.");
    expect(sentence(mapAt(PENTAGON[2]))).toContain("{(14)}");
  });
  it("split off a triangle whose node lies on the side of the image that the slit reaches", () => { for (const s of Object.values(SPLIT)) expect(s.piece).toContain(s.node); });
  it("name the mark at the node", () => expect(ends(mapAt(mix(...SIDES["23"], 0.2)))).toEqual([undefined, "23"]));
});

describe("a mark that is dragged", () => {
  it("follows a point on its own line exactly, and the other mark stays", () => {
    for (const p of grid(20)) {
      const s = mapAt(p);
      if (s.k === 1) continue;
      for (const i of [0, 1] as const) {
        const way = track(s, i), at = way.at(marks(s)[i]);
        expect(at.k).toBe(s.k); close(at.u, s.u);
        for (const arm of way.arms) for (const t of [0.2, 0.8, 1]) {
          const to = on(arm.line, arm.from + t * (arm.to - arm.from)), next = way.at(to);
          close(marks(next)[i], to); close(marks(next)[1 - i], marks(s)[1 - i]); expect(next.k).toBe(arm.k);
          expect(depth(REGIONS[next.k].par, next.u)).toBeGreaterThan(-1e-9);
          expect(splits(next).length).toBe(t === 1 ? 1 : 0);
        }
      }
    }
  });
  it("never jumps, and neither does the point of the pentagon", () => {
    for (const p of grid(12)) {
      const s = mapAt(p);
      if (s.k === 1) continue;
      for (const i of [0, 1] as const) {
        const way = track(s, i);
        for (const centre of [CORNERS[1], CORNERS[6]]) {
          let was: Pt | undefined;
          for (let n = 0; n <= 360; n++) {
            const q = pointOf(way.at([centre[0] + 0.5 * Math.cos((n * Math.PI) / 180), centre[1] + 0.5 * Math.sin((n * Math.PI) / 180)]));
            if (was) expect(Math.hypot(q[0] - was[0], q[1] - was[1])).toBeLessThan(0.1);
            was = q;
          }
        }
      }
    }
  });
  it("leaves the other one along the line, or goes back into the triangle", () => {
    const s: State = { k: 1, u: on(1, 0.7) };
    const left = take(s, [-1, 0.7]), right = take(s, [1, -0.7]);
    expect(typeof left === "object" && left.i).toBe(0); expect(typeof right === "object" && right.i).toBe(1);
    expect(take(s, [-0.7, -1])).toBe("y"); expect(take(s, [0.7, 1])).toBeUndefined();
    expect(take({ k: 1, u: [0.6, 1.15] }, [1, 0])).toBe("y");
    if (typeof left === "object") expect(settle(left.at(on(1, 0.9)))).toEqual({ k: 1, u: on(1, 0.7) });
  });
});

describe("the sentence", () => {
  it("says what the map is in each region and on the edges between them", () => {
    expect(sentence(mapAt(START))).toBe("In (1) the critical point is inside the disk, with critical value {y}.");
    expect(sentence(mapAt([0, -4]))).toBe("In (2) the boundary turns back at two points of {T1}.");
    expect(sentence(mapAt([-2.1, -3]))).toBe("In (5) the boundary turns back at a point of {T3} and at a point of {T1}.");
    expect(sentence({ k: 2, u: [0.7, 0.7] })).toBe("The critical point is on the boundary, with critical value {y} on {T1}.");
    expect(sentence({ k: 2, u: [0.92, 1.2] })).toBe("The boundary turns back at one point of {T1}. The slit begins at 6.");
    expect(sentence({ k: 2, u: [0.42, 1.2] })).toBe("In (2) the boundary turns back at two points of {T1}.");
  });
  it("names every region once in the tour", () => {
    const met: number[] = [];
    [START, ...TOUR].slice(0, -1).forEach((a, i) => { for (let t = 0; t <= 1; t += 0.01) { const { k } = mapAt(mix(a, TOUR[i], t)); if (met[met.length - 1] !== k) met.push(k); } });
    expect(met).toEqual([1, 3, 6, 2, 5, 4, 1]);
  });
  it("has the lines of the turning points", () => expect(LINES[5]).toEqual([3, 1]));
});
