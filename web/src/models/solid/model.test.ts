import { describe, expect, test } from "vitest";
import * as m from "./model";
import { FACES, SURFACES, find, sentence, sideOf } from "./pieces";

const near = (a: number, b: number) => expect(Math.abs(a - b)).toBeLessThan(1e-9);
const at = (...f: string[]) => m.POINT.get(m.key(f))!;
const H = 1.7, d = 1.15, zq = H * (1 - d / 2), wq = (2 - d) / Math.sqrt(3);

describe("the combinatorics", () => {
  test("9 faces, 21 edges, 14 corners", () => { expect([m.DIAGONALS.length, m.EDGES.length, m.CORNERS.length]).toEqual([9, 21, 14]); });
  test("six pentagons and three squares", () => { for (const f of m.DIAGONALS) { expect(m.EDGES.filter((e) => e.includes(f)).length).toBe(m.isSquare(f) ? 4 : 5); expect(m.FACE[f].length).toBe(m.isSquare(f) ? 4 : 5); } });
  test("each edge has two corners", () => { for (const e of m.EDGES) expect(m.ends(e).length).toBe(2); });
  test("the names are those of the figure", () => { expect(m.DIAGONALS.map(m.splitting)).toEqual(["12|3456", "23|4561", "34|5612", "45|6123", "56|1234", "61|2345", "123|456", "234|561", "345|612"]); });
  test("the corners are the ones listed in associahedron.tex", () => {
    const listed = ["12 34 56", "23 45 61", "123 12 56", "123 12 45", "123 23 45", "123 23 56", "345 12 34", "345 12 45", "345 45 61", "345 34 61", "234 34 56", "234 23 56", "234 23 61", "234 34 61"];
    expect(m.CORNERS.map(m.key).sort()).toEqual(listed.map((s) => m.key(s.split(" "))).sort());
  });
});

describe("the solid", () => {
  test("every face is planar, and the solid is convex with no other corner in a face", () => {
    for (const f of m.DIAGONALS) for (const c of m.CORNERS) { const s = m.dot(m.PLANES[f].n, m.POINT.get(m.key(c))!) - m.PLANES[f].h; if (c.includes(f)) near(s, 0); else expect(s).toBeLessThan(-0.05); }
  });
  test("neighbours in the order of a face share an edge", () => {
    for (const f of m.DIAGONALS) m.FACE[f].forEach((p, i, all) => { const q = all[(i + 1) % all.length]; expect(m.EDGES.some((e) => e.includes(f) && m.ends(e).includes(p) && m.ends(e).includes(q))).toBe(true); });
  });
  test("the coordinates are those of the figure", () => {
    const same = (p: m.P3, q: number[]) => p.forEach((x, i) => near(x, q[i]));
    same(at("12", "34", "56"), [0, 0, H]); same(at("23", "45", "61"), [0, 0, -H]);
    same(at("123", "12", "56"), [0, -d, zq]); same(at("123", "12", "45"), [wq, -d, 0]); same(at("123", "23", "56"), [-wq, -d, 0]);
    const c = Math.cos(Math.PI / 6), s = 0.5;
    same(at("345", "12", "45"), [d * c + wq * s, d * s - wq * c, 0]); same(at("234", "23", "56"), [-d * c - wq * s, d * s - wq * c, 0]);
  });
  test("k -> k + 3 is z -> -z", () => {
    const turn = (f: string) => m.DIAGONALS.find((g) => { const on = [...f].map((k) => ((Number(k) + 2) % 6) + 1).join(""); return g === on || m.splitting(g).split("|")[1] === on; })!;
    for (const c of m.CORNERS) { const p = m.POINT.get(m.key(c))!, q = m.POINT.get(m.key(c.map(turn)))!; near(p[0], q[0]); near(p[1], q[1]); near(p[2], -q[2]); }
  });
  test("five faces are seen from the front, and the other four from behind", () => {
    const show = (az: number) => m.DIAGONALS.filter((f) => m.facing(f, m.camera({ az, el: 20 }).w) > 0);
    expect(show(5)).toEqual(["12", "23", "45", "56", "123"]); expect(show(185)).toEqual(expect.arrayContaining(["34", "61", "234", "345"]));
  });
});

describe("the surfaces", () => {
  test("the sides of the hexagon lie on three edges and in three squares, in the order of 8.3-10", () => {
    const on = m.SECTION.hexagon.sides.map((s) => m.key(s.on)), want = ["23 56", "234", "34 61", "345", "12 45", "123"], k = on.indexOf(want[0]);
    const turned = [...on.slice(k), ...on.slice(0, k)];
    expect([want, [want[0], ...want.slice(1).reverse()]]).toContainEqual(turned);
    expect(m.middle(["23", "56"])).toEqual([1, 4]); expect(m.middle(["34", "61"])).toEqual([2, 5]); expect(m.middle(["12", "45"])).toEqual([3, 6]);
    for (const s of m.SECTION.hexagon.sides) if (s.on.length === 2) expect(m.ends(s.on).every((p) => s.at.some((q) => Math.hypot(p[0] - q[0], p[1] - q[1], p[2] - q[2]) < 1e-9))).toBe(true);
  });
  test("the sides of the pentagon lie in five pentagons, all but 34|5612", () => {
    expect(m.SECTION.pentagon.sides.map((s) => m.key(s.on)).sort()).toEqual(["12", "23", "45", "56", "61"]);
    expect(m.SECTION.pentagon.corners.map((s) => m.key(s.on)).sort()).toEqual(["12 45", "12 56", "23 56", "23 61", "45 61"]);
  });
  test("the curve lies in both planes and ends on (14) and (36)", () => {
    expect(m.CURVE.length).toBe(2);
    for (const p of m.CURVE) for (const s of ["hexagon", "pentagon"] as const) near(m.dot(m.CUT[s].n, p), m.CUT[s].h);
    const on = m.CURVE.map((p) => m.DIAGONALS.filter((f) => Math.abs(m.dot(m.PLANES[f].n, p) - m.PLANES[f].h) < 1e-9));
    expect(on.map(m.key)).toEqual(["23 56", "12 45"]);
  });
});

describe("the broken disks", () => {
  const all = [[], ...m.DIAGONALS.map((f) => [f]), ...m.EDGES, ...m.CORNERS];
  test("n nodes give n + 1 disks with at least three special points, and the dimensions add up", () => {
    for (const s of all) { const c = m.cells(s); expect(c.length).toBe(s.length + 1); for (const x of c) expect(x.round.length).toBeGreaterThan(2); expect(c.reduce((t, x) => t + x.round.length - 3, 0)).toBe(3 - s.length); expect(c.flatMap((x) => x.points).sort()).toEqual([1, 2, 3, 4, 5, 6]); }
  });
  test("every node separates the blocks of its face", () => {
    for (const s of all) s.forEach((f, i) => {
      const c = m.cells(s), seen = new Set<number>(), go = (k: number) => { if (seen.has(k)) return; seen.add(k); c.forEach((x, j) => { if (x.nodes.some((n) => n !== i && c[k].nodes.includes(n))) go(j); }); };
      go(c.findIndex((x) => x.nodes.includes(i)));
      const part = [...seen].flatMap((k) => c[k].points).sort().join(""), blocks = m.splitting(f).split("|").map((b) => [...b].sort().join(""));
      expect(blocks).toContain(part);
    });
  });
  test("the drawing: disks touch at the nodes and nowhere else, and the numbers run counterclockwise round the whole", () => {
    for (const s of all) {
      const b = m.broken(s), c = m.cells(s);
      expect(b.disks.length).toBe(s.length + 1); expect(b.nodes.filter(Boolean).length).toBe(s.length); expect(b.points.filter(Boolean).length).toBe(6);
      b.disks.forEach((x, i) => b.disks.slice(i + 1).forEach((y) => expect(Math.hypot(x.at[0] - y.at[0], x.at[1] - y.at[1])).toBeGreaterThan(2 - 1e-9)));
      b.nodes.forEach((n) => expect(b.disks.filter((x) => Math.abs(Math.hypot(x.at[0] - n[0], x.at[1] - n[1]) - 1) < 1e-9).length).toBe(2));
      // On each disk the special points have the cyclic order of `cells`, counterclockwise (y is downwards).
      for (const x of c) {
        const disk = b.disks.find((y) => m.key(y.points.map(String)) === m.key(x.points.map(String)) && y.points.join() === x.points.join())!;
        const angle = x.round.map((r) => { const p = r > 0 ? b.points[r - 1].at : b.nodes[-1 - r]; return Math.atan2(-(p[1] - disk.at[1]), p[0] - disk.at[0]); });
        const gaps = angle.map((a, i) => (((angle[(i + 1) % angle.length] - a) % (2 * Math.PI)) + 2 * Math.PI) % (2 * Math.PI));
        near(gaps.reduce((t, g) => t + g, 0), 2 * Math.PI); expect(Math.min(...gaps)).toBeGreaterThan(0.9);
      }
    }
  });
  test("on the sides (36), (14), (25) the disks are those listed in 8.3-10", () => {
    const turns = (r: string[]) => r.map((_, i) => [...r.slice(i), ...r.slice(0, i)].join("")).sort()[0];
    for (const [on, a, b, list] of [[["12", "45"], "45", "12", ["12b", "3a6b", "a45"]], [["23", "56"], "23", "56", ["56b", "1a4b", "a23"]], [["34", "61"], "34", "61", ["61b", "2a5b", "a34"]]] as const)
      expect(m.cells(on).map((c) => turns(c.round.map((x) => (x > 0 ? String(x) : on[-1 - x] === a ? "a" : on[-1 - x] === b ? "b" : "?")))).sort()).toEqual(list.map((x) => turns([...x])).sort());
  });
  test("12|3456 and 123|456 are drawn as in panel (c)", () => {
    const deg = (p: m.P2) => Math.round((Math.atan2(-p[1], p[0]) * 180) / Math.PI + 360) % 360;
    expect(m.broken(["12"]).points.map((p) => deg(p.out))).toEqual([120, 240, 240, 300, 60, 120]);
    expect(m.broken(["123"]).points.map((p) => deg(p.out))).toEqual([90, 180, 270, 270, 0, 90]);
  });
});

describe("the places of the names", () => {
  test("a box fits exactly where room says so", () => {
    expect(m.room([[0, 0], [100, 0], [100, 40], [0, 40]], 40, 20).spare).toBeCloseTo(10, 0);
    expect(m.room([[0, 0], [30, 0], [30, 40], [0, 40]], 40, 20).spare).toBeLessThan(0);
  });
  test("the place moves continuously as the solid turns", () => {
    for (const f of m.DIAGONALS) for (let az = 0, was: m.P2 | undefined; az < 360; az += 0.5) {
      const c = m.camera({ az, el: 20 });
      if (m.facing(f, c.w) < 0.15) { was = undefined; continue; }
      const p = m.room(m.FACE[f].map((x) => [75 * m.dot(c.x, x), 75 * m.dot(c.y, x)] as const), 50, 16).at;
      if (was) expect(Math.hypot(p[0] - was[0], p[1] - was[1])).toBeLessThan(2.5);
      was = p;
    }
  });
  test("stacked names keep apart and inside", () => { const y = m.stack([10, 12, 11, 90], 18, 0, 100); const s = [...y].sort((a, b) => a - b); for (let i = 1; i < 4; i++) expect(s[i] - s[i - 1]).toBeGreaterThan(18 - 1e-9); expect(s[0]).toBeGreaterThanOrEqual(0); expect(s[3]).toBeLessThanOrEqual(100); });
});

describe("the sentences", () => {
  const all = [...FACES, ...SURFACES];
  test("one for each of 44 faces, edges and corners, and for the surfaces, their sides and corners and the curve", () => { expect([FACES.length, SURFACES.length]).toEqual([44, 1 + 13 + 11]); expect(new Set(all.map((p) => p.id)).size).toBe(all.length); });
  test("they fit two lines of the pane on a laptop", () => { for (const p of all) expect(sentence(p).length, sentence(p)).toBeLessThan(126); });
  test("the sides have the names of the text", () => {
    expect(sentence(find(SURFACES, sideOf("hexagon", "12 45")))).toContain("The side (36) of the hexagon lies on the edge 12|3456, 45|6123.");
    expect(sentence(find(SURFACES, sideOf("hexagon", "23 56")))).toContain("(14)"); expect(sentence(find(SURFACES, sideOf("hexagon", "34 61")))).toContain("(25)");
  });
});
