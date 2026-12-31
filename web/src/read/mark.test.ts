import katex from "katex";
import { describe, expect, it } from "vitest";
import { annotated, defined, excerpt, marked, runs } from "./mark";
import { pieces, plain } from "./pieces";
const m = (x: string) => katex.renderToString(x);

describe("the words of a point in the html of a passage", () => {
  it("are found across tags and entities", () => {
    expect(marked("<p>Take <i>black</i> points &amp; dots.</p>", [{ id: "a", words: "black points & dots" }])).toBe('<p>Take <i><span class="rd-words" data-note="a">black</span></i><span class="rd-words" data-note="a"> points &amp; dots</span>.</p>');
  });
  it("may have a whole formula in them, however its TeX is spaced", () => {
    const html = `<p>Let ${m("\\theta \\in S")} be a point.</p>`, out = marked(html, [{ id: "a", words: "Let $\\theta\\in S$ be" }]);
    expect(out).toBe(`<p><span class="rd-words" data-note="a">Let ${m("\\theta \\in S")} be</span> a point.</p>`);
    expect(runs(html, "Let $\\eta$ be")).toEqual([]);
  });
  it("keeps the measured display inside the quotation, without copying its number", () => {
    const display = `<span class="eq-m" style="--w:28.5;--b:23.1">${m("x=y")}</span>`;
    const html = `<p>So <span class="eq eq--n">${display}<span class="eq-n">(1)</span></span></p>`;
    expect(excerpt(html, "So $x=y$")).toBe(`So ${display}`);
    expect(excerpt(html, "$x=y$")).toBe(display);
    expect(excerpt(html, "the other edition")).toBeUndefined();
  });
  it("leave the html alone when they do not stand there", () => expect(marked("<p>One</p>", [{ id: "a", words: "two" }])).toBe("<p>One</p>"));
});
describe("pieces", () => {
  it("take a formula as one", () => expect(pieces(`a ${m("x^2")}, b`).map((p) => p.kind)).toEqual(["word", "space", "math", "word", "space", "word"]));
  it("decodes the inequality in a split phrase’s accessible name once", () => {
    const html = `For <i>all</i> ${m("i<j")}`;
    const out = marked(html, [{ id: "a", words: "For all $i<j$", interactive: true }]);
    expect(out).toContain('aria-label="For all i&lt;j"');
  });
  it("give the plain words", () => expect(plain(`<p>Maps to ${m("T")} &amp; back</p>`)).toBe("Maps to T & back"));
});

describe("definitions", () => {
  it("keeps a reference clickable and moves the keyboard action to the rest of the phrase", () => {
    const out = marked('<a href="#/1-1">Definition</a> of a dot', [{ id: "a", words: "Definition of a dot", interactive: true }]);
    expect(out.split("</a>")[0]).not.toContain('role="button"');
    expect(out.split("</a>")[1]).toContain('role="button" tabindex="0"');
    expect(out).toContain('aria-label="Definition of a dot"');
  });
  it("links a whole formula, preserves existing references and leaves complex formulas intact", () => {
    const s = [{ symbol: "x", id: "1-3" }], x = m("x");
    const tied = marked(x, [{ id: "a", words: "$x$", interactive: true }]);
    const other = `<a href="#/2-5">${x}</a>${m("x^2")}${tied}`;
    expect(defined(other, s)).toBe(other);
    expect(defined(other + x, s)).toBe(other + `<a class="ref rd-def" href="#/1-3" title="Go to the definition">${x}</a>`);
  });
});

describe("the definitions of a compound formula", () => {
  const symbol = (tex: string, id: string) => ({ symbol: tex, symbolHtml: m(tex), id });
  const symbols = [symbol("x", "1-3"), symbol("y", "2-4")];
  it("keeps the measured display intact with a single keyboard stop per distinct choice", () => {
    const xy = m("x+y"), yz = m("y=z");
    const out = annotated(`<span class="eq-m" style="--w:10;--b:4">${xy}</span> or ${yz} and ${m("y>w")}`, [], symbols);
    expect(out).toContain('data-defs="0,1" role="button" tabindex="0"');
    expect(out).toContain('data-defs="1" role="button" tabindex="0"');
    expect(out).toContain('data-defs="1" role="button" tabindex="-1"');
    expect(out).toContain('style="--w:10;--b:4"><span class="rd-symbols"');
    expect(out).toContain(`>${xy}</span></span>`);
    expect(out).toContain(`>${yz}</span>`);
  });
  it("never nests a second action in a Lean phrase or a reference", () => {
    const html = `<a href="#/2-3">${m("x+y")}</a> Then ${m("x=y")} and ${m("x")}`;
    const marks = [{ id: "a", words: "Then $x=y$", interactive: true }, { id: "b", words: "$x$", interactive: true }];
    expect(annotated(html, marks, symbols)).toBe(marked(html, marks));
  });
  it("distinguishes letter styles, tolerates TeX braces and offers both readings of a reused symbol", () => {
    const here = [symbol("\\mathcal T", "1-1"), symbol("q", "1-2"), symbol("q", "1-3")];
    expect(annotated(m("T"), [], here)).toBe(m("T"));
    expect(annotated(m("\\mathcal{T}"), [], here)).toContain('href="#/1-1"');
    expect(annotated(m("q"), [], here)).toContain('data-defs="1,2"');
    expect(defined(m("q"), here)).toBe(m("q"));
    expect(annotated(m("x"), [], symbols, "1-3")).toContain('data-defs="0"');
  });
});
