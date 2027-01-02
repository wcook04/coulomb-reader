import { describe, expect, it } from "vitest";
import type { Paper, Passage } from "../types";
import { readFileSync } from "node:fs";
import { inside, proofEnds, seats } from "./paper";
import { exact, turned, twin } from "./twin";
import { original } from "./content";
const p = (id: string, more: Partial<Passage> = {}): Passage => ({ id, kind: "text", html: "", ...more });
const text = (version: Paper["version"], ids: Passage[]): Paper => ({ version, title: "", authors: [], date: "", sections: [{ id: "3.2", number: "3.2", title: "Disks", level: 3, passages: ids }] });
const ours = text("funnel", [p("3.2-1"), p("3.2-2", { kind: "statement", what: "Theorem", n: "3.4", label: "t" }), p("3.2-3", { kind: "proof", proves: "t" }), p("3.2-4", { kind: "proof", proves: "t" }), p("3.2-5")]);
const theirs = text("original", [p("o3.2-1"), p("o3.2-2", { label: "t" }), p("o3.2-3")]);
const c = (...from: string[]) => ({ from, kinds: ["reworded" as const], why: "" });
const changes = { "3.2-1": c("o3.2-1"), "3.2-2": c("o3.2-2"), "3.2-3": c("o3.2-3"), "3.2-4": c("o3.2-3"), "3.2-5": c() };
const file = (v: Paper["version"]): Paper => JSON.parse(readFileSync(new URL(`../../public/data/${v}.json`, import.meta.url), "utf8"));

describe("names", () => {
  const all = seats(ours);
  it("are the paper’s own", () => expect([...all.values()].map((s) => s.name)).toEqual(["Section 3.2, paragraph 1", "Theorem 3.4", "Proof of Theorem 3.4, 1 of 2", "Proof of Theorem 3.4, 2 of 2", "Section 3.2, paragraph 5"]));
  it("fit into a sentence", () => expect([inside("Proof of Theorem 3.4"), inside("Theorem 3.4"), inside("Abstract")]).toEqual(["proof of Theorem 3.4", "Theorem 3.4", "the abstract"]));
  it("know where a proof ends", () => expect([...proofEnds(ours.sections[0]).values()]).toEqual([{ first: true, last: false }, { first: false, last: true }]));
  it("do not end a proof at a figure that stands in it", () => {
    const proof = (id: string) => p(id, { kind: "proof", proves: "t" }), figure = p("3.2-3", { kind: "figure" });
    expect([...proofEnds(text("funnel", [proof("3.2-2"), figure, proof("3.2-4"), p("3.2-5")]).sections[0]).values()]).toEqual([{ first: true, last: false }, { first: false, last: true }]);
  });
});
describe("the abstract on the page", () => {
  it("keeps a selectable credit and names the abstract separately", () => {
    const after = file("funnel").sections[0];
    expect(after.passages[1].html).toMatch(/^<p>Quiver Hecke algebras and their generalizations, the KLRW algebras/);
    expect(seats(file("funnel")).get("abstract-1")?.name).toBe("About this edition");
    expect(file("original").sections[0].passages).toHaveLength(1);
  });
});
describe("the corresponding passage", () => {
  it("is the first that the entry names, and the first that names it", () => { expect(exact("3.2-4", ours, theirs, changes)).toBe("o3.2-3"); expect(exact("o3.2-3", theirs, ours, changes)).toBe("3.2-3"); });
  it("prefers the same kind and number in either direction when a statement shares its sources", () => {
    const theorem = { kind: "statement", what: "Theorem", n: "3.4" } as const;
    const funnel = text("funnel", [p("3.2-1"), p("3.2-2", theorem), p("3.2-3", { ...theorem, n: "3.5" })]);
    const original = text("original", [p("o3.2-1"), p("o3.2-2", { ...theorem, what: "Lemma" }), p("o3.2-3", { ...theorem, n: "3.5" }), p("o3.2-4", theorem)]);
    const changes = { "3.2-1": c("o3.2-4"), "3.2-2": c("o3.2-2", "o3.2-3", "o3.2-4"), "3.2-3": c("o3.2-2", "o3.2-4") };
    expect(exact("3.2-2", funnel, original, changes)).toBe("o3.2-4");
    expect(exact("o3.2-4", original, funnel, changes)).toBe("3.2-2");
    expect(exact("3.2-3", funnel, original, changes)).toBe("o3.2-2");
    expect(exact("o3.2-2", original, funnel, changes)).toBe("3.2-2");
  });
  it("switches to the authors’ Theorem 1.7 and treats Example 1.7b as added material", () => {
    const funnel = file("funnel"), original = file("original");
    const changes = JSON.parse(readFileSync(new URL("../../content/changes.json", import.meta.url), "utf8"));
    expect(exact("1.2-6", funnel, original, changes)).toBe("o1.2-6");
    expect(exact("o1.2-6", original, funnel, changes)).toBe("1.2-6");
    expect(exact("1.2-9", funnel, original, changes)).toBeUndefined();
    expect(turned("1.2-9", funnel, original, changes)).toBe("o1.2-6");
    expect(turned("o1.2-6", original, funnel, changes)).toBe("1.2-9");
  });
  it("is the passage whose note stands beside the authors’ passage", () => {
    const funnel = file("funnel"), theirs = file("original"), wrong: string[] = [];
    const changes = JSON.parse(readFileSync(new URL("../../content/changes.json", import.meta.url), "utf8"));
    for (const { id, kind } of theirs.sections.flatMap((s) => s.passages)) if (kind !== "ref") {
      const at = exact(id, theirs, funnel, changes, original);
      if (at !== original[id] || !changes[at]?.from.includes(id)) wrong.push(`${id}: ${at}, note of ${original[id]}`);
    }
    expect(wrong).toEqual([]);
  });
  it("is that of the passage before where a passage is new", () => { expect(exact("3.2-5", ours, theirs, changes)).toBeUndefined(); expect(twin("3.2-5", ours, theirs, changes)).toBe("o3.2-3"); });
  it("is found by the label or the place without an entry", () => { expect(exact("3.2-2", ours, theirs, {})).toBe("o3.2-2"); expect(exact("o3.2-1", theirs, ours, {})).toBe("3.2-1"); });
  it("is the one that was left when the reader turns back at once", () => { expect(turned("3.2-4", ours, theirs, changes)).toBe("o3.2-3"); expect(turned("o3.2-3", theirs, ours, changes)).toBe("3.2-4"); });
});
