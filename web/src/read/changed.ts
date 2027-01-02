// What the funnel edition changed, sentence by sentence: content/aligned.json pairs its sentences with those of the authors' paper. The
// marks in the text, the card that opens over them and the Changes tab all read it here.
import aligned from "../../content/aligned.json";
import { sentence, sentences, type Cut } from "./sentences";

/** "dropped" is a sentence of the authors that no sentence of the funnel edition takes up. */
export type Kind = "same" | "reworded" | "added" | "corrected" | "dropped";
interface Pair { kind: Exclude<Kind, "dropped">; from?: string[]; note?: string }
const PAIRS = aligned as Record<string, Pair[]>;
/** The sentences of the funnel edition that come from a sentence of the authors, in the order of the edition. */
const back = new Map<string, string[]>();
for (const [id, list] of Object.entries(PAIRS)) for (const [n, { from }] of list.entries()) for (const o of from ?? []) { if (!back.has(o)) back.set(o, []); back.get(o)!.push(`${id}/${n}`); }

/** A sentence is named by its passage and its number in it: "3.2-5/1", and "o3.2-4/0" in the authors' paper. */
export const partOf = (key: string): { id: string; n: number } => { const i = key.lastIndexOf("/"); return { id: key.slice(0, i), n: +key.slice(i + 1) }; };
const pair = (key: string): Pair | undefined => { const { id, n } = partOf(key); return PAIRS[id]?.[n]; };
const theirs = (key: string) => key.startsWith("o");
/** The sentences of the other text that say it. */
export const partners = (key: string): string[] => (theirs(key) ? back.get(key) : pair(key)?.from) ?? [];
export const noteOn = (key: string): string | undefined => pair(key)?.note;
export function kindOf(key: string): Kind {
  if (!theirs(key)) return pair(key)?.kind ?? "same";
  const all = partners(key).map((x) => pair(x)!.kind);
  return !all.length ? "dropped" : all.includes("corrected") ? "corrected" : all.includes("same") ? "same" : "reworded";
}

const cuts = new Map<string, Cut>();
/** Text is cut once. A passage has the same words for as long as the page is open. */
const cut = (id: string, html: string): Cut => { if (!cuts.has(id)) cuts.set(id, sentences(html)); return cuts.get(id)!; };
/** The words of one sentence as html. */
export const said = (key: string, html: string): string => { const { id, n } = partOf(key); return sentence(html, cut(id, html), n); };

/** A passage with a mark round each sentence that changed. Marks never cross a tag, so that one sentence can have several. */
export function marks(id: string, html: string): string {
  const { all, of, count } = cut(id, html), kinds = Array.from({ length: count }, (_, n) => kindOf(`${id}/${n}`));
  let out = "", at = 0, open: number | undefined;
  for (const [i, p] of all.entries()) {
    const n = of[i], now = p.kind !== "tag" && n !== undefined && kinds[n] && kinds[n] !== "same" ? n : undefined;
    out += html.slice(at, p.from);
    if (now !== open) { if (open !== undefined) out += "</mark>"; if (now !== undefined) out += `<mark class="sx" data-sx="${id}/${now}" data-kind="${kinds[now]}">`; open = now; }
    out += html.slice(p.from, p.to); at = p.to;
  }
  return out + (open !== undefined ? "</mark>" : "") + html.slice(at);
}
