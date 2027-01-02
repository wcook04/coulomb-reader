import { describe, expect, it } from "vitest";
import type { Passage } from "../types";
import { CHANGED, tabsOf } from "./content";
import { stepsIn } from "./FullTab";
import { headed } from "./headed";

const passage = (x: Partial<Passage>): Passage => ({ id: "x", kind: "text", html: "<p>Let it be so.</p>", ...x });
describe("the tab of the detailed version", () => {
  it("stands second, for every passage that has steps there, beside both texts", () => {
    for (const [id, c] of Object.entries(CHANGED)) {
      expect(tabsOf(passage({ id }), "funnel").indexOf("full"), id).toBe(c.full?.length ? 1 : -1);
      expect(tabsOf(passage({ id: `o${id}` }), "original", id).indexOf("full"), id).toBe(c.full?.length ? 1 : -1);
    }
    expect(tabsOf(passage({ id: "o0" }), "original")).toEqual(["note"]);
  });
  it("finds the words that name a step, with the passage that carries it out", () => {
    expect(stepsIn('<p>It is <a class="full" href="#/3.5-2?t=full&amp;f=3.5-17">a <i>direct</i> computation</a>, <a class="full" href="#/3.5-2?t=full">or so</a>. See <a class="ref" href="#/1-4">Figure 1</a>.</p>')).toEqual([{ from: "3.5-17", html: "a <i>direct</i> computation" }]);
  });
  it("begins a statement with its name and a proof with the word", () => {
    expect(headed(passage({ kind: "statement", what: "Lemma", n: "3.2" }), "<p>Let it be so.</p>")).toBe('<p><b class="st-head">Lemma 3.2.</b> Let it be so.</p>');
    expect(headed(passage({ kind: "proof" }), "<p>It is so.</p>", { first: true, last: false })).toBe('<p><i class="st-proof">Proof.</i> It is so.</p>');
    expect(headed(passage({ kind: "proof" }), "<p>It is so.</p>", { first: false, last: false })).toBe("<p>It is so.</p>");
  });
});
