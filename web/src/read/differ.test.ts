import katex from "katex";
import { describe, expect, it } from "vitest";
import { differ } from "./differ";
const m = (x: string) => katex.renderToString(x), marks = (html: string) => [...html.matchAll(/<mark class="ch">([^]*?)<\/mark>/g)].map((x) => x[1]);

describe("what differs between two passages", () => {
  it("is marked word by word, and neighbours share a mark", () => {
    const d = differ("<p>Pick a natural number for each vertex.</p>", ["<p>Choose a number for each vertex.</p>"]);
    expect(marks(d.theirs)).toEqual(["Pick a natural"]); expect(marks(d.ours)).toEqual(["Choose"]);
  });
  it("leaves punctuation out of the comparison", () => expect(differ("<p>red, black</p>", ["<p>red black.</p>"]).same).toBe(true));
  it("takes a formula as one piece, by its TeX", () => {
    const d = differ(`<p>Let ${m("d_i \\ge 0")} be</p>`, [`<p>Let ${m("d_i>0")} be</p>`]);
    expect(marks(d.theirs)).toEqual([m("d_i \\ge 0")]); expect(marks(d.ours)).toEqual([m("d_i>0")]);
    expect(differ(m("a + b"), [m("a+b")]).same).toBe(true);
  });
  it("does not cross a tag", () => expect(differ("<p>one</p><p>two</p>", ["<p>six</p><p>ten</p>"]).ours).toBe('<p><mark class="ch">six</mark></p><p><mark class="ch">ten</mark></p>'));
  it("leaves the words that went into another passage unmarked, and fainter", () => {
    const d = differ("<p>One two. Three four.</p>", ["<p>One two.</p>", "<p>Three five.</p>"], 1);
    expect(d.theirs).toBe('<p><span class="ch-else">One two.</span> Three <mark class="ch">four.</mark></p>'); expect(marks(d.ours)).toEqual(["five."]);
  });
  it("marks nothing in a passage that was written again", () => {
    const d = differ("<p>We will be interested in what follows in a certain cylindrical variant of the category.</p>", ["<p>Replace the line by a circle and the strip by the product of a circle with an interval.</p>"]);
    expect(d.most).toBe(true); expect([...marks(d.theirs), ...marks(d.ours)]).toEqual([]); expect(d.same).toBe(false);
  });
  it("marks everything beside nothing", () => expect(marks(differ("", ["<p>new words</p>"]).ours)).toEqual(["new words"]));
});
