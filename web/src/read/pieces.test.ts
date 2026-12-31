import { describe, expect, it } from "vitest";
import type { Passage, Section } from "../types";
import { listed, topicsIn } from "./Contents";
import { captions } from "./Figure";
import { bare, opening } from "./pieces";
const math = (tex: string) => `<span class="katex" data-tex="${tex}"><span class="katex-html">${tex}</span></span>`;

describe("the first words of a passage", () => {
  it("have their formulas, and no links or marks", () => expect(opening(`<p><em class="proof-head">Proof.</em> By <a href="#/1-2">Theorem 1.2</a>, ${math("x")} is zero.<span class="qed">□</span></p>`)).toBe(`By Theorem 1.2, ${math("x")} is zero.`));
  it("stop after so many, without a comma at the end", () => expect(opening("<p>one two three, four five six</p>", 3)).toBe("one two three\u00a0…"));
  it("keep the dots on the line of a last formula", () => expect(opening(`<p>one ${math("x")}, four five</p>`, 3)).toBe(`one <span class="nb">${math("x")}\u00a0…</span>`));
  it("keep them there where the formula has a bracket beside it", () => expect(opening(`<p>one <span class="nb">${math("x")})</span>, four five</p>`, 3)).toBe(`one <span class="nb">${math("x")})\u00a0…</span>`));
  it("end with the first sentence that has six", () => expect(opening(`<p>The relations that involve ${math("x")} or zero. Here ${math("i")} is a label.</p>`)).toBe(`The relations that involve ${math("x")} or zero.`));
  it("go on after a short sentence, an initial and a shortened word", () => expect(opening("<p>Let it be. The paper of M. Aganagic, cf. Section 2, has it.</p>")).toBe("Let it be. The paper of M. Aganagic, cf. Section 2, has it."));
  it("stop before a display", () => expect(opening(`<p>The map is</p><div class="eq"><div class="eq-m">${math("f")}</div></div><p>as before.</p>`)).toBe("The map is\u00a0…"));
  it("lose a citation at the beginning and a small diagram, and keep a citation in a sentence", () => expect(opening('<p><span class="cites">[<a href="#/ref-6">6</a>]</span> <svg class="cd"><path/></svg>Let it be so, see <span class="cites">[<a href="#/ref-7">7</a>]</span>.</p>')).toBe('Let it be so, see [7].'));
  it("do not begin with the full stop after a citation", () => expect(opening('<p><span class="cites">[<a href="#/ref-10">10</a>, Lemma 5.3]</span>. Let it be so.</p>')).toBe("Let it be so."));
  it("stand in a link without a link of their own", () => expect(bare('Proof of <a class="ref" href="#/3-1">Theorem 3</a>')).toBe("Proof of Theorem 3"));
});
describe("the caption of a figure", () => {
  const figure = (html: string, n: number): Passage => ({ id: "1-4", kind: "figure", html, drawings: Array.from({ length: n }, (_, i) => ({ name: `d${i}` })) });
  it("is parted among the drawings", () => expect(captions(figure('<p>All.</p><span class="panel">(a) <span>left</span></span><span class="panel">(b) right</span>', 2))).toEqual({ all: "<p>All.</p>", each: ["(a) <span>left</span>", "(b) right"] }));
  it("stays whole where the parts and the drawings differ in number", () => { const html = 'All.<span class="panel">(a)</span>'; expect(captions(figure(html, 2))).toEqual({ all: html, each: [] }); });
});
describe("the left column", () => {
  const s = (id: string): Section => ({ id, number: id, title: id, level: (id.split(".").length + 1) as Section["level"], passages: [] });
  const all = ["1", "1.1", "2", "2.1", "2.1.1"].map(s);
  it("has every chapter, and the parts of the present one", () => { expect(listed(all, all[4]).map((x) => x.id)).toEqual(["1", "2", "2.1", "2.1.1"]); expect(listed(all, all[0]).map((x) => x.id)).toEqual(["1", "1.1", "2"]); });
  it("has the passages of a topic in the order of the text", () => expect(topicsIn(new Map([["1-1", "disks"], ["1-2", "space"], ["2-1", "disks"]] as const)).find((t) => t.id === "disks")?.at).toEqual(["1-1", "2-1"]));
});
