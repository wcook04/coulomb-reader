import { readdirSync, readFileSync } from "node:fs";
import { describe, expect, it } from "vitest";
import type { Graph, Paper, Passage } from "../types";
import { around, bundles, forText, isBundle, keyOf, labelOf, namesOf, nearOf, nextToClose, nodeOf, passageOf, spineUses, targetOf, toSpine } from "./graph";
import { faults, placeAround, placeLine, rowsOf, shapeOf, shapeOfLine } from "./layout";

const read = (path: string) => JSON.parse(readFileSync(new URL(path, import.meta.url), "utf8"));
const graph: Graph = read("../../content/graph.json");
const words = (html: string) => html.replace(/<span class="katex">.*?<\/math><\/span><span class="katex-html".*?(?=<\/span><\/span>|$)/g, "M").replace(/<[^>]*>/g, "");
/** A height such as a browser gives: lines of so many letters at that width, and the edges of the card. */
const high = (letters: number, w: number) => 48 + 22 * Math.ceil(letters / ((w - 28) / 7.4));

describe("the data", () => {
  it("joins statements that it has, and says of each use what is used", () => {
    for (const e of graph.edges) { expect(nodeOf(graph, e.from), e.from).toBeDefined(); expect(nodeOf(graph, e.to), e.to).toBeDefined(); expect(e.why.length, `${e.from} in ${e.to}`).toBeGreaterThan(3); }
    for (const s of graph.spine) expect(s.says.length).toBeGreaterThan(20);
  });
  it("leads from every statement of the paper to a place", () => {
    expect(graph.nodes.filter((n) => !targetOf(n)).map((n) => n.name)).toEqual(["Contraction mapping theorem", "Argument principle"]);
    expect(targetOf(nodeOf(graph, "cite:BFN-4vi")!)).toBe("ref-10");
    expect(nodeOf(graph, "ref-11")!.name).toBe("[11]");
  });
  it("finds a passage by its label, its number or what it proves", () => {
    const p = (x: Partial<Passage>): Passage => ({ id: "x", kind: "text", html: "", ...x });
    expect(labelOf(graph, p({ kind: "statement", label: "thm:stage2" }))).toBe("thm:stage2");
    expect(labelOf(graph, p({ kind: "statement", what: "Definition", n: "8.5" }))).toBe("robust-diagram");
    expect(labelOf(graph, p({ kind: "proof", proves: "p: KLRW recog" }))).toBe("p: KLRW recog");
    expect(labelOf(graph, p({ id: "ref-20", kind: "ref" }))).toBe("cite:GPS2");
    expect(labelOf(graph, p({}))).toBeUndefined();
  });
});

describe("the way to a passage", () => {
  const paper: Paper = read("../../public/data/original.json"), all = paper.sections.flatMap((s) => s.passages);
  it("leads every card to a passage of the authors' text", () => {
    for (const n of forText(graph, paper).nodes) { const to = targetOf(n); if (to) expect(all.some((p) => p.id === passageOf(graph, paper, to)), n.name).toBe(true); }
    const at = (name: string) => all.find((p) => p.id === passageOf(graph, paper, graph.nodes.find((n) => n.name === name)!.id))!;
    expect(at("Equation (2)").html).toContain('class="eq-n">(2)<');
    expect(paper.sections.find((s) => s.passages.includes(at("Section 7.2")))!.number).toBe("7.2");
    expect(at("Lemma 1.3").n).toBe("1.3");
  }, 60_000);
  it("leads from a fact that the paper uses without stating it to the funnel edition only", () => {
    const parts = new URL("../../../edition/short/parts/", import.meta.url), tex = readdirSync(parts).filter((f) => f.endsWith(".tex")).map((f) => readFileSync(new URL(f, parts), "utf8")).join("\n").split("\\psg{");
    const at = (name: string) => tex.find((p) => { const to = graph.nodes.find((n) => n.name === name)!.at!; return p.startsWith(`${to}}`) || p.includes(`\\label{${to}}`); })!;
    expect(at("Linear independence")).toMatch(/basis/i);
    expect(at("Compactness")).toMatch(/compact/);
    expect(at("Transversality and gluing")).toMatch(/It is assumed that/);
    expect(forText(graph, paper).nodes.filter((n) => n.at)).toEqual([]);
  });
  it("finds the statement nearest to any other passage", () => {
    for (const p of all) if (p.kind !== "ref") expect(nodeOf(graph, nearOf(graph, paper, p.id)), p.id).toBeDefined();
    const i = all.findIndex((p) => p.label === "thm:stage2");
    expect(nearOf(graph, paper, all[i - 1].id)).toBe("thm:stage2");
  });
});

describe("the main line", () => {
  const uses = spineUses(graph), line = graph.spine.map((s) => s.id);
  it("joins all its statements, each use to a later one, without a use that follows from others", () => {
    for (const [a, b] of uses) expect(line.indexOf(a)).toBeLessThan(line.indexOf(b));
    for (const id of line) expect(uses.some((u) => u.includes(id))).toBe(true);
    expect(uses).toContainEqual(["p: KLRW recog", "main theorem"]);
    expect(uses).not.toContainEqual(["trivialization-intro", "main theorem"]);
    expect(uses).toHaveLength(19);
  });
  it("keeps the order, and no two statements of a row use each other", () => {
    for (const most of [1, 2, 3, 4]) {
      const rows = rowsOf(line, uses, most);
      expect(rows.flat()).toEqual(line);
      for (const r of rows) for (const [a, b] of uses) expect(r.includes(a) && r.includes(b)).toBe(false);
    }
  });
  it("is reached from every statement but those that serve only Theorem 5.12 or equation (2)", () => {
    expect(graph.nodes.filter((n) => !toSpine(graph, n.id)).map((n) => n.name)).toEqual(["Proposition 4.3", "Lemma 4.4", "[43], [44]", "[7], [24]"]);
    expect(toSpine(graph, "lm: bigon-and-diagonal")!.path.map((n) => n.name)).toEqual(["Lemma 5.7", "Proposition 5.11"]);
    expect(toSpine(graph, "HMS")!.way).toBe("uses");
  });
});

describe("sections behind one card", () => {
  it("keep every link once", () => {
    for (const n of graph.nodes) { const { uses } = around(graph, n.id); for (const closed of [[], ["8"], ["8 figures"], ["1", "4", "5-7", "8"], ["1", "4", "8", "cited"]]) expect(bundles(uses, closed).flatMap((e) => (isBundle(e) ? e.links : [e])).map(keyOf).sort()).toEqual(uses.map(keyOf).sort()); }
  });
  it("close no more than is needed", () => {
    const uses = around(graph, "s: klrw from disk 2").uses;
    expect(nextToClose(uses, [], () => 100, 200)!.section).toBe("8 figures");
    expect(nextToClose(uses, ["8 figures"], () => 100, 200)!.section).toBe("8");
    expect(nextToClose(uses, ["8"], () => 100, 1000)!.section).toBe("1");
    const [figures] = bundles(uses, ["8 figures"]).filter(isBundle);
    expect([figures.name, namesOf(figures.links)]).toEqual(["Figures of Section 8", "Figures\u00a010 to 18"]);
  });
  it("stand together where neighbouring sections have one card each, and only when nothing else is left", () => {
    const uses = around(graph, "main theorem").uses, closed = ["1", "4", "8"];
    expect(nextToClose(uses, closed, () => 95, 60)).toBeUndefined();
    expect(nextToClose(uses, closed, () => 95, 60, true)!.section).toBe("5-7");
    const b = bundles(uses, [...closed, "5-7"]).filter(isBundle).find((e) => e.key.endsWith("5-7"))!;
    expect([b.name, namesOf(b.links)]).toEqual(["Sections 5 to 7", "Lemma\u00a05.5, Sections\u00a06 and 7.2"]);
    expect(nextToClose(uses, [...closed, "5-7"], () => 95, 60, true)).toBeUndefined();
  });
  it("are named by what they hold", () => {
    const b = bundles(around(graph, "s: klrw from disk 2").uses, ["8"]).find(isBundle)!;
    expect(b.name).toBe("Section 8: Disk counts");
    expect(namesOf(b.links)).toBe("Propositions\u00a08.2 and 8.7, Figures\u00a010 to 18");
  });
});

describe("the passage graph", () => {
  const joined: Graph = read("../../content/joined.json").graph;
  it("keeps the proof spine unchanged when the notes refer backwards", () => {
    const named = (g: Graph) => spineUses(g).map(([a, b]) => [nodeOf(g, a)!.name, nodeOf(g, b)!.name]);
    expect(named(joined)).toEqual(named(graph));
    const [first, last] = [joined.spine[0].id, joined.spine.at(-1)!.id];
    const cyclic = { ...joined, edges: [...joined.edges, { from: last, to: first, why: "back reference" }] };
    expect(named(cyclic)).toEqual(named(graph));
  });
  it("preserves the reason on each end, including two uses in opposite directions", () => {
    const [a, b] = joined.nodes.slice(0, 2);
    const edges = [{ from: a.id, to: b.id, why: "first" }, { from: b.id, to: a.id, why: "second" }];
    const { uses, usedBy } = around({ ...joined, edges }, a.id);
    expect(uses[0].why).toBe("second");
    expect(usedBy[0].why).toBe("first");
    expect(keyOf(uses[0])).not.toBe(keyOf(usedBy[0]));
    expect(targetOf(uses[0].node)).toBe(targetOf(usedBy[0].node));
    const all = new Map(joined.nodes.map(({ id }) => [id, around(joined, id)]));
    for (const { from, to, why } of joined.edges) {
      expect(why.trim()).not.toBe("");
      expect(all.get(from)?.usedBy.find((l) => l.node.id === to)?.why).toBe(why);
      expect(all.get(to)?.uses.find((l) => l.node.id === from)?.why).toBe(why);
    }
  });
  it("always finishes grouping large lists, including links to the abstract and unnamed facts", () => {
    for (const n of joined.nodes) {
      const { uses, usedBy } = around(joined, n.id);
      for (const links of [uses, usedBy]) {
        const closed: string[] = [];
        for (;;) {
          const next = nextToClose(links, closed, () => 160, 300, true);
          if (!next) break;
          expect(closed, n.id).not.toContain(next.section);
          closed.push(next.section);
        }
        expect(bundles(links, closed).flatMap((e) => isBundle(e) ? e.links : [e]).map(keyOf).sort()).toEqual(links.map(keyOf).sort());
      }
    }
  });
});

describe("the layout", () => {
  const widths = [292, 364, 412, 520, 584, 700, 760, 844, 1000, 1096, 1300];
  it("has no line through a card and no card over another, for every statement", () => {
    for (const n of graph.nodes) for (const w of widths) for (const room of [380, 700, 1200]) for (const closed of [[], ["1", "4", "5", "8", "cited"]]) {
      const links = around(graph, n.id), shape = shapeOf(w, links.uses.length, links.usedBy.length);
      const side = (k: "uses" | "usedBy") => ({ head: { w: 80, h: 21 }, items: bundles(links[k], closed, k).map((e) => ({ key: keyOf(e), h: isBundle(e) ? 80 : high(words(e.node.title + e.why).length + 20, shape.card), dashed: !isBundle(e) && e.implicit })) });
      expect(faults(placeAround(shape, room, side("uses"), high(words(n.title).length, shape.subject), side("usedBy"))), `${n.name} at ${w} by ${room}`).toEqual([]);
    }
  }, 60_000);
  it("has none in the whole proof", () => {
    const uses = spineUses(graph), line = graph.spine.map((s) => s.id);
    for (const w of widths) for (const room of [380, 700, 1200, 1700]) {
      const shape = shapeOfLine(w, line, uses), at = new Map(shape.rows.flatMap((r, i) => r.map((id) => [id, shape.cards[i]] as const)));
      const l = placeLine(shape, room, uses, Object.fromEntries(graph.spine.map((s) => [s.id, high(words(s.says).length, at.get(s.id)!)])));
      expect(faults(l), `${w} by ${room}`).toEqual([]);
      expect(l.h).toBeGreaterThanOrEqual(room);
    }
  }, 60_000);
  it("reports a line through a card", () => {
    expect(faults({ w: 100, h: 100, boxes: { a: { x: 10, y: 10, w: 50, h: 50 } }, wires: [{ from: "p", to: "q", points: [[0, 30], [90, 30]] }] })).toEqual(["p to q crosses a"]);
  });
});
