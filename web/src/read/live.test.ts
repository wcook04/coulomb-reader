import { describe, expect, it } from "vitest";
import { readdirSync, readFileSync } from "node:fs";
import { join } from "node:path";
import { along, at, end, fromLine, nearest, rest, spot, toLine, trail, type Live } from "./live";

const square: Live = {
  name: "", closed: true, sheets: 2, box: [0, 0, 300, 300], stops: ["1", "2", "3", "4"].map((n) => ({ n, say: n })), sides: ["1", "2", "3", "4"].map((say) => ({ role: "ink", say })),
  tracks: [
    { panel: "b", way: { s1: [[[0, 0], [100, 0]]], s2: [[[100, 0], [100, 60]], [[0, 60], [0, 100]]], s3: [[[0, 100], [100, 100]]], s4: [[[100, 100], [0, 0]]] } },
    { panel: "a", way: { c1: [[[200, 0], [200, 50]]], c3: [[[200, 50], [200, 0]]] } },
  ],
};
describe("the point on a boundary", () => {
  it("rests at a stop and then goes along the side", () => {
    expect(at(square, 0)).toMatchObject({ key: "c1", u: 0 });
    expect(at(square, rest(square))).toMatchObject({ key: "s1" });
    expect(at(square, 4)).toMatchObject({ key: "c1" });
    expect(at(square, -0.01).key).toBe("s4");
  });
  it("crosses a dashed side by length", () => { expect(along(square.tracks[0].way.s2, 0.25)).toEqual([100, 25]); expect(along(square.tracks[0].way.s2, 0.8)).toEqual([0, 80]); });
  it("waits where a panel has no piece", () => {
    expect(spot(square, square.tracks[0], 1.1)).toEqual([100, 0]);
    expect(spot(square, square.tracks[1], 1.5)).toEqual([200, 50]);
    expect(spot(square, square.tracks[1], 3.9)).toEqual([200, 0]);
  });
  it("is found from a place on the page", () => { const f = nearest(square, [50, 3], 0); expect(f.far).toBeCloseTo(3); expect(spot(square, square.tracks[0], f.t)[0]).toBeCloseTo(50, 0); });
  it("has a place on the line for every time", () => { for (const t of [0, 0.3, 0.9, 2.42, 3.99]) expect(fromLine(square, toLine(square, t))).toBeCloseTo(t, 6); });
  it("leaves a trail that is broken at the dashed side", () => { expect(trail(square, square.tracks[0], 1.95).match(/M/g)!.length).toBe(2); });
});
describe("the ways of the figures", () => {
  const folder = join(__dirname, "../../../edition/figures");
  for (const f of readdirSync(folder).filter((x) => x.endsWith(".live.json"))) it(f, () => {
    const l = JSON.parse(readFileSync(join(folder, f), "utf8")) as Live, svg = readFileSync(join(folder, f.replace(".live.json", ".svg")), "utf8").slice(0, 600), box = /viewBox="([^"]+)"/.exec(svg)![1].split(" ").map(Number);
    box.forEach((x, i) => expect(Math.abs(x - l.box[i]), "the drawing has another size: tools/live.py").toBeLessThan(0.6));
    expect(l.sides.length).toBe(l.stops.length - (l.closed ? 0 : 1));
    for (const t of l.tracks) for (let k = 0; k <= 400; k++) { const [x, y] = spot(l, t, (end(l) * k) / 400); expect(x > -4 && x < box[2] + 4 && y > -4 && y < box[3] + 4).toBe(true); }
  });
});
