import { readFileSync } from "node:fs";
import { describe, expect, it } from "vitest";
import type { Paper } from "../types";
import { kindOf, marks, partners, partOf, said } from "./changed";
import { sentences } from "./sentences";
import { TERMS, termed } from "./terms";

const paper = (v: string) => JSON.parse(readFileSync(new URL(`../../public/data/${v}.json`, import.meta.url), "utf8")) as Paper;
const ours = paper("funnel"), theirs = paper("original"), all = (p: Paper) => p.sections.flatMap((s) => s.passages).filter((p) => p.kind !== "ref");
const bare = (html: string) => html.replace(/<\/?mark[^>]*>/g, "");

describe("the changes, sentence by sentence", () => {
  const html = new Map([...all(ours), ...all(theirs)].map((p) => [p.id, p.html]));
  it("marks a passage without changing anything else in it", () => { for (const p of [...all(ours), ...all(theirs)]) expect(bare(marks(p.id, p.html))).toBe(p.html); });
  it("gives every sentence of the funnel edition a kind, and every reworded or corrected one the authors’ words", () => {
    for (const p of all(ours)) for (let n = 0; n < sentences(p.html).count; n++) {
      const key = `${p.id}/${n}`, kind = kindOf(key), from = partners(key);
      expect(from.length > 0, key).toBe(kind !== "added");
      for (const o of from) { expect(html.has(partOf(o).id), `${key} ${o}`).toBe(true); expect(said(o, html.get(partOf(o).id)!).length, `${key} ${o}`).toBeGreaterThan(0); expect(partners(o)).toContain(key); }
    }
  });
  it("calls a sentence of the authors that nothing takes up theirs only", () => { for (const p of all(theirs)) for (let n = 0; n < sentences(p.html).count; n++) expect(kindOf(`${p.id}/${n}`) === "dropped").toBe(!partners(`${p.id}/${n}`).length); });
  it("keeps the tags of a quoted sentence paired", () => { for (const p of all(theirs)) for (let n = 0; n < sentences(p.html).count; n++) { const s = said(`${p.id}/${n}`, p.html); expect((s.match(/<span\b/g) ?? []).length, `${p.id}/${n}`).toBe((s.match(/<\/span>/g) ?? []).length); } });
});

describe("the glossary in the text", () => {
  const t = TERMS.find((x) => x.id === "coulomb-branch")!, m = TERMS.find((x) => x.id === "multiplicative-coulomb-branch")!;
  it("marks a term once, the longest form first", () => {
    const out = termed("<p>A multiplicative Coulomb branch is a Coulomb branch, and a Coulomb branch is a variety.</p>");
    expect(out.match(new RegExp(`data-term="${m.id}"`, "g"))).toHaveLength(1); expect(out.match(new RegExp(`data-term="${t.id}"`, "g"))).toHaveLength(1);
  });
  it("marks nothing in a link, and nothing in the passage that defines the term", () => {
    expect(termed('<a class="ref" href="#/2.1-1">Coulomb branch</a>')).not.toContain("data-term");
    if (t.at) expect(termed("<p>Coulomb branch</p>", t.at)).not.toContain("data-term");
  });
  it("changes no word of the texts", () => { for (const p of [...all(ours), ...all(theirs)]) expect(termed(p.html, p.id).replace(/<span class="term"[^>]*>([^<]*)<\/span>/g, "$1")).toBe(p.html); });
});
