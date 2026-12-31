// One record per passage of the funnel edition. The two texts share a record, but can quote different words.
import joined from "../../content/joined.json";
import changes from "../../content/changes.json";
import type { Graph, LeanItem, Note, Paper, Passage, Point, Tab, Version } from "../types";
import { labelOf as known } from "../graph/graph";
import { excerpt } from "./mark";
import type { TopicId } from "./topics";
import type { Changes } from "./twin";

/** Expand the dictionary made by scripts/typeset.ts once, before indexing the notes. */
export function expandNotes({ tags, formulas, data }: { tags: string[]; formulas: string[]; data: unknown }): unknown {
  const math = formulas.map(f => f.replace(/~T(\d+);/g, (_, i) => tags[i]));
  const expand = (x: unknown): unknown => {
    if (typeof x === "string") return x.includes("~F") ? x.replace(/~F(\d+);/g, (_, i) => math[i]) : x;
    if (Array.isArray(x)) return x.map(expand);
    if (x && typeof x === "object") return Object.fromEntries(Object.entries(x).map(([key, value]) => [key, expand(value)]));
    return x;
  };
  return expand(data);
}
interface PassageRecord { note: Note; originals: string[]; lean: LeanItem[] }
export const { records, graph: GRAPH, original } = expandNotes(joined as unknown as Parameters<typeof expandNotes>[0]) as { records: Record<string, PassageRecord>; graph: Graph; original: Record<string, string> };
export const NOTES = Object.fromEntries(Object.entries(records).map(([id, r]) => [id, r.note]));
export const CHANGED = changes as Changes;
const inGraph = new Set(GRAPH.nodes.map((n) => n.id));
export function labelOf(p: Passage, ours = original[p.id] ?? p.id): string | undefined {
  return inGraph.has(ours) ? ours : p.kind === "ref" ? known(GRAPH, p) : undefined;
}

interface ReadingPoint extends Point { tie: string; point: string; owner: string; funnelAt?: string; sourceWords?: string }
export type Reading = Omit<Note, "points"> & { owner: string; points: ReadingPoint[] };

/** An author’s paragraph can supply words to several new paragraphs. Keep the point's identity
    when moving its own quotes to the front, so the paper, Explanation and Lean all select it together. */
const also = new Map<string, Set<string>>();
for (const [id, r] of Object.entries(records)) for (const p of r.note.points) {
  for (const o of Object.keys(p.originalWords ?? {})) if (original[o] !== id) {
    if (!also.has(o)) also.set(o, new Set());
    also.get(o)!.add(id);
  }
}
export function readingOf(here: string, ours = original[here] ?? here): Reading | undefined {
  const note = NOTES[ours];
  if (!note) return;
  const owners = [ours, ...(also.get(here) ?? [])];
  const points = owners.flatMap((owner) => NOTES[owner].points.flatMap((p, i) => {
    const point = `${owner}~${i}`, tie = owner === ours ? `${here}~${i}` : `${here}~${point}`;
    const words = here === owner ? p.words : p.originalWords?.[here];
    if (!words && owner !== ours) return [];
    const funnelAt = here !== owner && !words ? owner : undefined;
    return [{ ...p, tie, point, owner, words, funnelAt, sourceWords: words ?? p.words, quote: p.originalQuotes?.[here] ?? p.quote }];
  })).sort((a, b) => Number(!!a.funnelAt) - Number(!!b.funnelAt));
  const symbols = owners.flatMap((id) => NOTES[id].symbols ?? []).filter((s, i, all) => all.findIndex((x) => x.symbol === s.symbol && x.id === s.id) === i);
  return { ...note, owner: ours, points, symbols: here === ours ? symbols : symbols.map((s) => ({ ...s, id: destination(s.id, "original").at })) };
}

/** Resolve a shared source point against the readings actually offered in this passage. */
export const tieForPoint = (reading: Reading | undefined, point?: string): string | undefined =>
  reading?.points.find((p) => p.point === point && p.lean)?.tie;

/** Answers belong to the main note, even where several notes supply quoted phrases. */
export function rowForAnswer(reading: Reading | undefined, answer?: string): number | undefined {
  const row = reading?.rows?.findIndex((_, i) => `${reading.owner}~${i}` === answer);
  return row !== undefined && row >= 0 ? row : undefined;
}

/** Keep separate readings even if the same declaration occurs twice. Preserve additional code about this passage. */
export function leanOf(p: Passage, ours = original[p.id] ?? p.id, funnel?: { get(id: string): { passage: Passage } | undefined }): LeanItem[] {
  const reading = readingOf(p.id, ours);
  if (!reading) return [];
  const linked = new Set<string>();
  const points = reading.points.flatMap(({ lean, owner, lead, tie, sourceWords, quote, funnelAt }) => {
    const item = lean && records[owner].lean.find((x) => x.name === lean.name);
    if (!item) return [];
    linked.add(item.name);
    const source = funnelAt ? funnel?.get(funnelAt)?.passage : p;
    const exact = source && sourceWords ? excerpt(source.html, sourceWords) : undefined;
    return [{ ...item, ...lean, title: lead.replace(/\.$/, ""), tie, quote: exact ?? quote, funnelAt }];
  });
  return [...points, ...records[ours].lean.filter((x) => !linked.has(x.name))];
}
export function tabsOf(p: Passage, version: Paper["version"], ours = original[p.id] ?? p.id): Tab[] {
  const c = version === "funnel" ? CHANGED[p.id] : undefined;
  const out: Tab[] = ["note"];
  if (CHANGED[ours]?.full?.length) out.push("full");
  if (labelOf(p, ours)) out.push("graph");
  if (c && (c.why || c.kinds.some((k) => k !== "same"))) out.push("changes");
  if (records[ours]?.lean.length) out.push("lean");
  return out;
}
export function oursOf(open: Paper): Map<string, string> {
  return new Map(open.sections.flatMap((s) => s.passages.flatMap(({ id }) => {
    const ours = open.version === "funnel" ? id : original[id];
    return ours ? [[id, ours] as const] : [];
  })));
}
/** Notes, definitions and the proof map name funnel passages. Prefer the corresponding
    authors’ passage when reading their paper. Added material opens in the funnel edition. */
export function destination(to: string, v: Version): { at: string; v: Version } {
  if (v === "original" && records[to]) {
    const at = records[to].originals.find((id) => original[id] === to);
    return at ? { at, v } : { at: to, v: "funnel" };
  }
  return { at: to, v: original[to] ? "original" : v };
}

/** Keep the dependency identities and reasons, but print the paragraph number a click
    actually reaches. Only the edition has a paragraph for the credit above the abstract. */
export function graphFor(v: Version, here?: string): Graph {
  return { ...GRAPH, nodes: GRAPH.nodes.map((n) => {
    const target = n.at ?? n.id, place = destination(target, v);
    // A whole-section card belongs to the edition being read, even
    // when the funnel edition opens the section with an extra paragraph.
    if (v === "original" && place.v === "funnel" && n.name.startsWith("Section ")) {
      const first = `o${n.name.slice("Section ".length)}-1`;
      if (original[first]) return { ...n, at: first };
    }
    const at = here && original[here] === n.id ? here : place.at;
    const [section, number] = at.replace(/^o/, "").split("-");
    const name = n.id === "abstract-1" ? "About this edition" : n.id === "abstract-2" ? "Abstract"
      : n.name.startsWith("§") && section && number ? `§${section} ¶${number}` : n.name;
    const funnelOnly = v === "original" && place.v === "funnel";
    return name === n.name && !funnelOnly ? n : { ...n, name, funnelOnly };
  }) };
}

export const topicOf = (ours: Map<string, string>, id: string): TopicId | undefined => NOTES[ours.get(id) ?? ""]?.topic;

export interface Link { id: string; /** Other places in the paper that this passage names. */ to: string[]; /** Passages that name it. */ from: string[] }
/** Which passages name which. `#/3.2` is a section, and only passages are kept. */
export function linksIn(p: Paper): Map<string, Link> {
  const all = p.sections.flatMap((s) => s.passages), out = new Map(all.map((x): [string, Link] => [x.id, { id: x.id, to: [], from: [] }]));
  for (const x of all) for (const m of x.html.matchAll(/href="#\/([^"?]+)"/g)) { const to = out.get(m[1]), me = out.get(x.id)!; if (!to || to === me || me.to.includes(to.id)) continue; me.to.push(to.id); to.from.push(x.id); }
  return out;
}
