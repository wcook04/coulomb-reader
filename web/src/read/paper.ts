// The two texts: loading them, and the name of every passage in them.
import { useEffect, useState } from "react";
import type { Paper, Passage, Section, Version } from "../types";
import { READ } from "../copy";

const asked: Partial<Record<Version, Promise<Paper>>> = {};
export const paper = (v: Version): Promise<Paper> => (asked[v] ??= fetch(`${import.meta.env.BASE_URL}data/${v}.json`).then((r) => { if (!r.ok) throw new Error(`${r.status} ${v}.json`); return r.json() as Promise<Paper>; }).catch((e: unknown) => { delete asked[v]; throw e; }));

export type Papers = Partial<Record<Version, Paper>>;
/** The text that is open, and after it the other one, so that the switch and the Changes tab have it at hand. */
export function usePapers(v: Version): { papers: Papers; failed: Partial<Record<Version, boolean>> } {
  const [papers, set] = useState<Papers>({}), [failed, fail] = useState<Partial<Record<Version, boolean>>>({});
  useEffect(() => {
    const load = (x: Version) => paper(x).then((p) => set((all) => (all[x] ? all : { ...all, [x]: p })), () => fail((all) => ({ ...all, [x]: true })));
    void load(v).then(() => { const late = () => void load(v === "funnel" ? "original" : "funnel"); if ("requestIdleCallback" in window) requestIdleCallback(late, { timeout: 1200 }); else setTimeout(late, 300); });
  }, [v]);
  return { papers, failed };
}

export interface Seat { passage: Passage; section: Section; /** Its place in the section. */ n?: string; /** “Theorem 3.11”, “Section 1.1, paragraph 4” */ name: string }
export const refNumber = (p: Passage): string => p.n ?? p.id.replace(/^o?ref-/, "");
/** What the bar and the way back call a section where there is little room. */
export const short = (s: Section): string => (s.number ? READ.section(s.number) : s.id === "abstract" ? READ.abstract : s.title);
/** A name inside a sentence: “the abstract”, “proof of Theorem 1.2”. */
export const inside = (name: string): string => (name === "Abstract" ? READ.abstract : name.replace(/^(Proof|Reference)/, (x) => x.toLowerCase()));

/** Every passage in its order. */
export function seats(p: Paper): Map<string, Seat> {
  const out = new Map<string, Seat>(), all = p.sections.flatMap((section) => section.passages.map((passage) => ({ section, passage })));
  const named = new Map(all.flatMap(({ passage: x }) => (x.label && x.what ? [[x.label, x.n ? `${x.what} ${x.n}` : x.what] as const] : []))), parts = new Map<string, number>(), so = new Map<string, number>();
  for (const { passage: x } of all) if (x.kind === "proof" && x.proves) parts.set(x.proves, (parts.get(x.proves) ?? 0) + 1);
  for (const { section, passage: x } of all) {
    const n = x.id.split("-").at(-1)!, many = section.id !== "abstract" && section.passages.length > 1, of = x.proves && named.get(x.proves);
    let name = section.number ? `${READ.section(section.number)}, paragraph ${n}` : `${section.title.replace(/<[^>]*>/g, "")}${many ? `, paragraph ${n}` : ""}`;
    if (x.id === "abstract-1") name = "About this edition";
    else if (x.kind === "ref") name = `Reference ${refNumber(x)}`;
    else if (x.what && x.kind !== "proof") name = x.n ? `${x.what} ${x.n}` : `${x.what} in ${short(section)}`;
    else if (x.kind === "figure") name = x.n ? `Figure ${x.n}` : `Figure in ${short(section)}`;
    else if (of) { const i = (so.get(x.proves!) ?? 0) + 1, k = parts.get(x.proves!)!; so.set(x.proves!, i); name = `Proof of ${of}${k > 1 ? `, ${i} of ${k}` : ""}`; }
    out.set(x.id, { passage: x, section, n: x.kind === "ref" || !many ? undefined : n, name });
  }
  return out;
}
/** Whether a paragraph of a proof is the first or the last one. A figure that stands inside a proof does not end it. */
export function proofEnds(s: Section): Map<string, { first: boolean; last: boolean }> {
  const all = s.passages.filter((x) => x.kind !== "figure"), is = (i: number, x: Passage) => all[i]?.kind === "proof" && all[i].proves === x.proves;
  return new Map(all.flatMap((x, i) => (x.kind === "proof" ? [[x.id, { first: !is(i - 1, x), last: !is(i + 1, x) }] as const] : [])));
}
