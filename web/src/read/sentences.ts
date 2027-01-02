// A passage in its sentences. Each has a number, by which content/aligned.json pairs the sentences of the two texts. A display belongs to
// the sentence that it stands in, and an item of a list begins a new one.
import { pieces, text, type Piece } from "./pieces.ts";

/** A word with a full stop that does not end a sentence. */
const SHORT = /^[([“‘]*(?:[A-Za-z]|e\.g|i\.e|cf|resp|Figs?|Secs?|Thm|Prop|Lem|Def|Cor|Ex|Eqs?|nos?|pp?|al|vs|etc)\.$/;
const BLOCK = /^<\/?(?:p|li|ol|ul|figcaption)\b/;
const ENDS = /[.?!][)\]”’]*$/;
/** What only names the part that follows belongs to the sentence after it. */
const HEAD = /^(?:Proof|Step\d+|Case\d+|Comparison)\.$/;
const said = (p: Piece) => p.kind === "math" || (p.kind === "word" && /[\p{L}\p{N}]/u.test(p.key));

export interface Cut { all: Piece[]; of: (number | undefined)[]; count: number }
/** The pieces of a passage, and for each of them the number of its sentence. Tags, and spaces between two sentences, have none. */
export function sentences(html: string): Cut {
  const all = pieces(html), of: (number | undefined)[] = all.map(() => undefined);
  let n = 0, some = false, mark = false, words = "";
  const next = () => { if (some) n++; some = false; words = ""; };
  for (const [i, p] of all.entries()) {
    if (p.kind === "tag") {
      if (BLOCK.test(p.key)) next();
      // The bullet or the number of an item says nothing.
      if (/^<span class="(?:mk|qed)"/.test(p.key)) mark = true; else if (p.key === "</span>") mark = false;
      continue;
    }
    if (mark) continue;
    if (p.kind === "space") { if (some) of[i] = n; continue; }
    of[i] = n; some ||= said(p); words += p.key;
    if (p.kind !== "word" || !some || !ENDS.test(p.key) || SHORT.test(p.key) || HEAD.test(words)) continue;
    // A full stop ends a sentence where a space and no small letter follows, or a new block, with closing tags between.
    let k = i + 1;
    while (all[k] && ((all[k].kind === "tag" && !BLOCK.test(all[k].key)) || all[k].kind === "space")) k++;
    const then = all[k], space = all.slice(i + 1, k).some((x) => x.kind === "space");
    if (!then || then.kind === "tag" || (space && (then.kind === "math" || /^[^a-z]/.test(then.key)))) next();
  }
  // A space at the end of a sentence belongs to neither.
  for (const [i, p] of all.entries()) if (p.kind === "space") { let k = i + 1; while (all[k]?.kind === "tag") k++; if (!all[k] || of[k] !== of[i]) of[i] = undefined; }
  return { all, of, count: n + (some ? 1 : 0) };
}

/** One sentence as html, without tags except those of its formulas. */
export function sentence(html: string, { all, of }: Cut, n: number): string {
  let out = "", row = "", deep = 0;
  for (const [i, p] of all.entries()) {
    // A display keeps a line of its own.
    if (p.kind === "tag" && (deep ? /^<\/?span/.test(p.key) : /^<span class="eq/.test(p.key))) {
      deep += p.key[1] === "/" ? -1 : 1;
      if (!deep) { if (row.trim()) out += `<span class="said-eq">${row.trim()}</span>`; row = ""; }
      continue;
    }
    const part = of[i] === n ? (p.kind === "space" ? " " : html.slice(p.from, p.to)) : p.kind === "tag" && /^<br/.test(p.key) ? " " : "";
    if (deep) row += part; else out += part;
  }
  return (out + row).replace(/ {2,}/g, " ").trim();
}

const tex = (html: string) => text(/<annotation[^>]*>([^]*?)<\/annotation>/.exec(html)?.[1] ?? /\bdata-tex="([^"]*)"/.exec(html)?.[1] ?? "").replace(/\s+/g, " ").trim();
/** One sentence as a line of text, with its formulas in TeX. */
export const line = (html: string, { all, of }: Cut, n: number): string => all.filter((_, i) => of[i] === n)
  .map((p) => (p.kind === "space" ? " " : p.kind === "math" ? ` $${tex(html.slice(p.from, p.to))}$ ` : p.key)).join("").replace(/\s+/g, " ").replace(/ ([,.;:)])/g, "$1").trim();
