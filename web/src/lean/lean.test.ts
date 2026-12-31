import { readFileSync } from "node:fs";
import { createElement } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import { describe, expect, it } from "vitest";
import type { LeanItem } from "../types";
import { commentOf } from "./Code";
import { LeanTab } from "./LeanTab";
import { linesOf, tokenize, type Kind } from "./tokenize";
import { STATUS } from "./words";
import { keptRanges, runsOf, turns } from "./wrap";

const read = (path: string) => JSON.parse(readFileSync(new URL(path, import.meta.url), "utf8"));
/** The declarations that the text itself links to. */
const sample = Object.values((read("../../content/lean.json") as { items: Record<string, LeanItem> }).items);
const whole = (ts: { text: string }[]) => ts.map((t) => t.text).join("");
const of = (source: string, kind: Kind) => tokenize(source).filter((t) => t.kind === kind).map((t) => t.text);

describe("the colours of Lean", () => {
  it("loses no sign of the declarations", () => {
    expect(sample.length).toBeGreaterThan(50);
    for (const { code } of sample) {
      expect(whole(tokenize(code))).toBe(code);
      const lines = linesOf(tokenize(code));
      expect(lines.map((l) => whole(l.tokens)).join("\n")).toBe(code);
      for (const l of lines) expect(whole(runsOf(l.tokens).flatMap((r) => r.tokens))).toBe(whole(l.tokens));
    }
  });
  it("finds the name that each of them declares", () => {
    for (const { code, name } of sample) expect(name.endsWith(of(code, "decl")[0]), name).toBe(true);
  });
  it("reads comments inside comments, and an open one to the end", () => {
    expect(of("/-- a /- b -/ c -/ def x := 1 -- end\n", "comment")).toEqual(["/-- a /- b -/ c -/", "-- end"]);
    expect(of("/- a /- b -/ def x", "comment")).toEqual(["/- a /- b -/ def x"]);
  });
  it("reads attributes with brackets, comments and strings in them", () => {
    expect(of("@[aesop (rule_sets := [finiteness]) safe apply, simp] theorem a : b", "attr")).toEqual(["@[aesop (rule_sets := [finiteness]) safe apply, simp]"]);
    const doc = "@[to_additive /-- a ] b -/]\nlemma mul' : x";
    expect(of(doc, "comment")).toEqual(["/-- a ] b -/"]);
    expect(of(doc, "decl")).toEqual(["mul'"]);
  });
  it("reads strings and numerals", () => {
    expect(of('f "a \\" b" r"\\d" r#"a"b"# s!"n = {n}" \'x\' \'\\n\'', "string")).toEqual(['"a \\" b"', 'r"\\d"', 'r#"a"b"#', 's!"n = {n}"', "'x'", "'\\n'"]);
    expect(of("1_000 0xFF 0b10 2.5e-3 0..5 x₁", "number")).toEqual(["1_000", "0xFF", "0b10", "2.5e-3", "0", "5"]);
  });
  it("keeps small letters with their operator", () => {
    expect(of("E →L[𝕜] F →ₗ[ℝ] G ≃ₘ⟮I, J⟯ M *ᵥ v ⬝ᵥ w f ⁻¹' s", "op")).toEqual(["→L", "→ₗ", "≃ₘ", ",", "*ᵥ", "⬝ᵥ", "⁻¹'"]);
    expect(of("(𝓡 n) ∂ «a b» x₀ hₘ f'", "name")).toEqual(["n", "«a b»", "x₀", "hₘ", "f'"]);
  });
  it("colours a local name wherever it is used", () => {
    expect(of("theorem a (hf : Continuous f) : ∀ x, P x := by\n  exact fun y ↦ hf.foo y", "local")).toEqual(["hf", "x", "x", "y", "hf", "y"]);
    expect(of("variable (A : Set M) in\ndef b : Prop := A = A", "local")).toEqual(["A", "A", "A"]);
  });
  it("colours what stands after a variable by its own name", () => {
    const said = (s: string) => tokenize(s).map((t) => [t.kind, t.text]);
    expect(said("σ.IsNondegenerate")).toEqual([["local", "σ"], ["type", ".IsNondegenerate"]]);
    expect(said("Set.range")).toEqual([["name", "Set.range"]]);
  });
  it("counts the brackets", () => { expect(tokenize("f (g [x] ⟨y⟩)").filter((t) => t.kind === "bracket").map((t) => t.depth)).toEqual([0, 1, 1, 1, 1, 0]); });
});

describe("long lines", () => {
  it("never leave := alone", () => {
    for (const line of ["  (reindexContinuousMulEquiv finSumFinEquiv).continuous) =", "    realizationPolyhedron K P ⊆"]) expect(line.slice(...keptRanges(line).at(-1)!)).toMatch(/^\S+ [=⊆]$/);
    const line = "    (h : hσ.IsLagrangianImmersionRange r A) : LagrangianStatement := by", r = keptRanges(line).at(-1)!;
    expect(line.slice(...r)).toBe("LagrangianStatement := by");
  });
});

describe("long names", () => {
  it("turn over at a full stop or a capital, and lose nothing", () => {
    expect(turns("SmoothAlmostComplexStructure.toEndomorphism")).toEqual(["Smooth", "Almost", "Complex", "Structure.", "toEndomorphism"]);
    expect(turns("see `TauCeti.SmoothTwoForm.floerOperator` and x")).toEqual(["see `TauCeti.", "SmoothTwoForm.", "floerOperator` and x"]);
    for (const { code } of sample) expect(turns(code).join("")).toBe(code);
  });
});

describe("the comment before a declaration", () => {
  it("is folded if it has more than two lines, also after open ... in", () => {
    expect(commentOf("/-- One.\n-/\ndef a := 1")).toBeUndefined();
    expect(commentOf("def a := 1")).toBeUndefined();
    expect(commentOf("/-- One.\ntwo\nthree -/\ndef a := 1")).toEqual([0, 2]);
    expect(commentOf("open Polynomial in\n/-- One.\ntwo\nthree -/\ndef a := 1")).toEqual([1, 3]);
    const html = renderToStaticMarkup(createElement(LeanTab, { items: [{ title: "T", name: "a", file: "A.lean", line: 7, to: "x#L7", code: "/-- One.\ntwo\nthree -/\ndef a := 1", from: "here", status: "definition", says: "s" }] }));
    expect(html).toContain('aria-expanded="false"');
    expect(html).not.toContain(">two<");
    expect(html).toContain('aria-hidden="true">10</span>');
  });
});

describe("the tab", () => {
  const one = (x: Partial<LeanItem>): LeanItem => ({ title: "T", name: "a.b", file: "A/B.lean", line: 7, to: "https://github.com/x#L7", code: "def b := 1", from: "here", status: "stated", says: "s", ...x });
  const draw = (items: LeanItem[]) => renderToStaticMarkup(createElement(LeanTab, { items }));
  it("follows the phrase, not just the declaration name", () => {
    const items = [one({ tie: "p~0", quote: "first", funnelAt: "p", says: "one" }), one({ tie: "p~1", quote: "second", funnelAt: "p", says: "two", differs: "under H" })];
    const html = renderToStaticMarkup(createElement(LeanTab, { items, selected: "p~1", onSelect: () => {} }));
    expect(html).toContain('data-note="p~1" type="button" aria-pressed="true"');
    expect(html).toContain('class="ln-current"');
    expect(html).toContain('aria-expanded="false"');
    expect(html).toContain('class="ln-position">2 / 2');
    expect(html).toContain(">second<");
    expect(html).toContain(">under H<");
    expect(html).not.toContain(">first<");
    expect(html).not.toContain(">one<");
  });
  it("repeats a quotation only if it stands in the other edition", () => {
    expect(draw([one({ tie: "p~0", quote: "first" })])).not.toContain("ln-quote");
    expect(draw([one({ tie: "p~0", quote: "first", funnelAt: "p" })])).toContain('class="ln-quote" data-note="p~0"');
  });
  it("links the name and the source line to the declaration even when the excerpt starts with a comment", () => {
    const to = "data/lean/B.lean.html#L9";
    const html = draw([one({ tie: "p~0", line: 7, to, code: `/-- The definition.
-/
def b := 1` })]);
    expect(html).toContain('<code>a.b</code></a>');
    expect(html.split(`href="${to}"`)).toHaveLength(3);
    expect(html).toContain("Line 9 in source");
    expect(html).not.toContain("Line 7 in source");
  });
  it("says what the code is and where it comes from", () => {
    for (const status of ["proved", "stated", "definition"] as const) expect(draw([one({ status })])).toContain(`</svg>${STATUS[status]}</span>`);
    expect(draw([one({ status: "proved", assumes: true })])).toContain("</svg>Proved in Lean, assuming the main theorem</span>");
    expect(draw([one({ from: "library" })])).toContain("FormalCommons/symplectic-geometry");
    expect(draw([one({})])).not.toContain("from the library");
    expect(draw([])).toBe("");
  });
  it("lets the reader choose between several, and only then", () => {
    expect(draw([one({})])).not.toContain("aria-pressed");
    expect(draw([one({}), one({ name: "c" })]).match(/aria-pressed/g)).toHaveLength(2);
  });
});

// The file must not call something proved that is not.
describe("content/lean.json", () => {
  it("is what it says it is", () => {
    for (const x of sample) {
      const said = tokenize(x.code), first = said.find((t) => t.kind === "keyword" && /^(theorem|lemma|def|abbrev|structure|class|instance|inductive|example)$/.test(t.text))?.text;
      expect(x.title.split(/\s+/).length, x.name).toBeLessThanOrEqual(8);
      expect(x.to, x.name).toContain(`#L${x.line}`);
      if (x.status === "proved") { expect(["theorem", "lemma", "instance"], x.name).toContain(first); expect(said.some((t) => t.text === "sorry" || t.text === "admit"), x.name).toBe(false); }
      const gap = said.some((t) => t.text === "sorry" || t.text === "admit");
      if (x.status === "definition") { expect(["theorem", "lemma"], x.name).not.toContain(first); expect(gap, x.name).toBe(false); }
      // A theorem is called a statement without a proof only if its proof is missing.
      if (x.status === "stated" && ["theorem", "lemma"].includes(first!)) expect(gap, x.name).toBe(true);
      if (x.from === "library") expect(x.to, x.name).toMatch(/^https:\/\/github\.com\/FormalCommons\/symplectic-geometry\/blob\/[0-9a-f]{7,40}\//);
    }
  });
});
