import { describe, expect, it } from "vitest";
import { macrosOf, MACROS, typeset } from "../../scripts/typeset";
import { headed, squared } from "./headed";

const math = '<span class="katex" data-tex="N=0"><span class="katex-html">N=0</span></span>';
describe("the head of a statement", () => {
  const head = (name: string) => headed({ kind: "statement", what: "Proposition", n: "2.5", name, html: "<p>Let it be so.</p>" }, "<p>Let it be so.</p>");
  it("keeps the bracket on the line of a last formula", () => expect(head(`Pure gauge theory, ${math}`)).toContain(`(Pure gauge theory, <span class="nb">${math})</span>`));
  it("leaves other names as they are", () => { expect(head("Hyperplanes")).toContain("(Hyperplanes)"); expect(head(`At ${math} only`)).toContain(`(At ${math} only)`); });
  it("draws the square of a proof without its sign", () => expect(squared('zero.<span class="qed">∎</span>')).toBe('zero.<span class="qed"></span>'));
});
describe("the mathematics of the notes", () => {
  it("has the macros of the paper", () => { expect(macrosOf("\\def\\CS{\\C^*}\n\\def\\wt#1{\\widetilde{#1}}\n\\DeclareMathOperator*{\\colim}{colim}")).toEqual({ "\\CS": "\\C^*", "\\wt": "\\widetilde{#1}", "\\colim": "\\operatorname*{colim}" }); expect(MACROS["\\pcal"]).toBe("{\\mathcal P}"); });
  it("has the apostrophe of the page in words, and not in formulas or links", () => { expect(typeset(`Webster's <a href="x's">one</a>`)).toBe(`Webster’s <a href="x's">one</a>`); expect(typeset("$f'g$")).not.toContain("’"); });
});
