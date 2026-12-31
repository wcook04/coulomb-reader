// The authors' passage and that of this edition, with what differs marked: word by word, and formula by formula.
import { pieces, type Piece } from "./pieces";

/** For each list, which of its members stand in the longest list that both contain in this order. */
function common(a: string[], b: string[]): [boolean[], boolean[]] {
  const w = b.length + 1, long = new Uint16Array((a.length + 1) * w);
  for (let i = a.length - 1; i >= 0; i--) for (let j = b.length - 1; j >= 0; j--) long[i * w + j] = a[i] === b[j] ? long[(i + 1) * w + j + 1] + 1 : Math.max(long[(i + 1) * w + j], long[i * w + j + 1]);
  const inA = a.map(() => false), inB = b.map(() => false);
  for (let i = 0, j = 0; i < a.length && j < b.length;) if (a[i] === b[j]) { inA[i++] = inB[j++] = true; } else if (long[(i + 1) * w + j] >= long[i * w + j + 1]) i++; else j++;
  return [inA, inB];
}
const bare = (p: Piece) => (p.kind === "word" ? p.key.replace(/^[(“‘'"[]+|[.,;:!?)”’'"\]]+$/g, "") || p.key : p.key);
const SMALL = /^(a|an|the|of|to|in|is|are|and|or|by|for|at|on|as|be|it|we|with|that|this)$/i;

type Look = "ch" | "ch-else" | undefined;
/** Puts a mark round the pieces that have a look. Neighbours share one mark, which never crosses a tag. */
function paint(html: string, all: Piece[], look: Map<Piece, Look>): string {
  let out = "", at = 0, open: Look;
  const shut = () => { if (open) out += open === "ch" ? "</mark>" : "</span>"; open = undefined; };
  for (const [i, p] of all.entries()) {
    const now = p.kind === "tag" ? undefined : p.kind === "space" ? (all[i + 1] && look.get(all[i + 1]) === open ? open : undefined) : look.get(p);
    out += html.slice(at, p.from);
    if (now !== open) { shut(); if (now) out += now === "ch" ? '<mark class="ch">' : '<span class="ch-else">'; open = now; }
    out += html.slice(p.from, p.to); at = p.to;
  }
  shut();
  return out + html.slice(at);
}
/** A small word that both texts have, with changed words on both sides, is counted as changed, so that the marks do not flicker. */
const calm = (list: Piece[], same: boolean[]): boolean[] => same.map((on, i) => on && !(SMALL.test(list[i].key) && same[i - 1] === false && same[i + 1] === false));
export interface Differ { theirs: string; ours: string; /** Nothing differs but tags and spaces. */ same: boolean; /** So much differs that marks would cover the passage. There are none then. */ most: boolean }
/** The part of this edition's words above which the differences are no longer marked, in a passage of a dozen words or more. */
const MOST = 0.8, FEW = 12;
/**
 * `ours` has every passage of this edition that came from the same words, and `which` is the one that is shown. Words of the authors that
 * went into another of them are not marked as changed. They have the class ch-else.
 */
export function differ(theirs: string, ours: string[], which = 0): Differ {
  const read = (html: string) => { const all = pieces(html); return { html, all, words: all.filter((p) => p.kind === "word" || p.kind === "math") }; };
  const a = read(theirs), b = ours.map(read), y = b.flatMap((x, k) => x.words.map((p) => ({ p, k }))), [inA, inB] = common(a.words.map(bare), y.map((x) => bare(x.p)));
  const okA = calm(a.words, inA), okB = calm(y.map((x) => x.p), inB), pairs = y.filter((_, j) => inB[j]);
  let next = 0; const home = inA.map((on) => (on ? pairs[next++].k : -1));
  const mine = y.map((x, j) => (x.k === which ? okB[j] : undefined)).filter((on) => on !== undefined), most = mine.length >= FEW && mine.filter((on) => !on).length > MOST * mine.length, ch: Look = most ? undefined : "ch";
  const looks = new Map<Piece, Look>([...a.words.map((p, i): [Piece, Look] => [p, !okA[i] ? ch : home[i] !== which ? "ch-else" : undefined]), ...y.map(({ p }, j): [Piece, Look] => [p, okB[j] ? undefined : ch])]);
  return { theirs: paint(a.html, a.all, looks), ours: paint(b[which].html, b[which].all, looks), same: inA.every(Boolean) && inB.every(Boolean), most };
}
