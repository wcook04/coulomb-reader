// The glossary (content/glossary.json), and the marking of its terms where they first occur in a piece of text. After the glossaries of
// the Constitution Reader and the Pairwise Accuracy Reader.
import glossary from "../../content/glossary.json";
import { pieces } from "./pieces";

export type Group = "space" | "floer" | "diagrams" | "covers";
export interface Term { id: string; term: string; group: Group; /** Every way in which the texts write it. */ forms: string[]; /** What it is. */ plain: string; /** A case from this paper. */ example?: string;
  /** The passage of the funnel edition that defines it. */ at?: string; sources: { cite: string; where: string; url?: string }[]; /** Passages where the word means something else. */ not?: string[] }
export const TERMS = glossary as Term[];
const byId = new Map(TERMS.map((t) => [t.id, t])), byForm = new Map(TERMS.flatMap((t) => t.forms.map((f) => [f.toLowerCase(), t.id] as const)));
export const termOf = (id?: string): Term | undefined => byId.get(id ?? "");
const quoted = (s: string) => s.replace(/[.*+?^${}()|[\]\\]/g, "\\$&").replace(/&/g, "&amp;").replace(/ /g, "[ \\u00a0]");
/** The longest form first, so that “multiplicative Coulomb branch” wins over “Coulomb branch”. */
const find = TERMS.length ? new RegExp(`(?<![\\p{L}\\p{N}\\-–])(?:${[...byForm.keys()].sort((a, b) => b.length - a.length).map(quoted).join("|")})(?![\\p{L}\\p{N}\\-–])`, "giu") : undefined;

/** No term is marked in a link, in the name of a statement, in code, or in the head of a proof. */
const CLOSED = /^<(a|code|b|h\d)\b|^<(em|i) class="(?:proof-head|st-proof)"/;
/** Marks each term once. `here` is the passage: one that defines a term does not explain it again, and `seen` is shared by pieces that are read together. */
export function termed(html: string, here?: string, seen = new Set<string>()): string {
  if (!find) return html;
  let out = "", at = 0, closed: string | undefined, deep = 0;
  const flush = (to: number) => {
    const part = html.slice(at, to); at = to;
    out += closed ? part : part.replace(find, (word) => {
      const id = byForm.get(word.toLowerCase().replace(/\u00a0/g, " ").replace(/&amp;/g, "&")), t = termOf(id);
      if (!t || seen.has(t.id) || (here && (t.at === here || t.not?.includes(here)))) return word;
      seen.add(t.id);
      return `<span class="term" data-term="${t.id}" tabindex="0">${word}</span>`;
    });
  };
  for (const p of pieces(html)) {
    if (p.kind === "word" || p.kind === "space") continue;
    flush(p.from); out += html.slice(p.from, p.to); at = p.to;
    if (p.kind !== "tag") continue;
    const name = /^<\/?(\w+)/.exec(p.key)?.[1];
    if (closed) { if (name === closed) deep += p.key[1] === "/" ? -1 : 1; if (!deep) closed = undefined; }
    else if (CLOSED.test(p.key)) { closed = name; deep = 1; }
  }
  flush(html.length);
  return out;
}
