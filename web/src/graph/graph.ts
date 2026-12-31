// What the Graph tab reads out of the proof map: what one statement uses and what uses it, the main line, and the way from any statement to it.
import { topicName, type TopicId } from "../read/topics.ts";
import type { Graph, GraphNode, Paper, Passage } from "../types.ts";

export interface Link { /** Separate cards if two passages also refer back to one another. */ key?: string; node: GraphNode; why: string; /** The text does not cite it. */ implicit: boolean }
export interface Around { uses: Link[]; usedBy: Link[] }
/** Links of one section behind one card. */
export interface Bundle { key: string; name: string; links: Link[] }
export type Entry = Link | Bundle;
export const isBundle = (e: Entry): e is Bundle => "links" in e;
export const keyOf = (e: Entry): string => (isBundle(e) ? e.key : e.key ?? e.node.id);

/** Where a press on a card leads: the label of a statement, or the passage of a cited work. A theorem without a reference leads nowhere. */
export function targetOf(node: GraphNode): string | undefined {
  if (node.at) return node.at;
  if (!node.cited) return node.id;
  const n = /^\[(\d+)/.exec(node.name)?.[1];
  return n && `ref-${n}`;
}
/** The passages of the works that a card names: "[43], [44]" are two. */
const worksOf = (node: GraphNode): string[] => (node.cited ? [...node.name.matchAll(/\[(\d+)/g)].map((m) => `ref-${m[1]}`) : []);
export const nodeOf = (graph: Graph, label?: string): GraphNode | undefined => (label === undefined ? undefined : graph.nodes.find((n) => n.id === label) ?? graph.nodes.find((n) => worksOf(n).includes(label)));
/** The label by which the graph knows a passage. Sixteen statements have no label in the TeX: their number finds them. */
export function labelOf(graph: Graph, p: Passage): string | undefined {
  const name = p.what && p.n ? `${p.what} ${p.n}` : undefined;
  return nodeOf(graph, p.label)?.id ?? nodeOf(graph, p.proves)?.id ?? (name && graph.nodes.find((n) => n.name === name)?.id) ?? nodeOf(graph, p.id)?.id;
}
/** The passage that a card leads to. Some statements have no label in the TeX, and "Section 7.2" or "Equation (2)" is no statement there: their names find them. */
export function passageOf(graph: Graph, paper: Paper, to: string): string | undefined {
  const all = paper.sections.flatMap((s) => s.passages), name = nodeOf(graph, to)?.name ?? "";
  const labelled = all.find((p) => p.label === to || p.id === to) ?? all.find((p) => p.what && p.n && `${p.what} ${p.n}` === name);
  if (labelled) return labelled.id;
  const [, kind, n] = /^(Equation|Section) \(?([\d.]+)\)?$/.exec(name) ?? [];
  if (kind === "Equation") return all.find((p) => p.html.includes(`class="eq-n">(${n})<`))?.id;
  return paper.sections.find((s) => (s.number === n || s.id === n) && kind)?.passages[0]?.id;
}
/** The graph for one text. A fact that the paper uses without stating it leads somewhere only in the text that has a passage on it. */
export const forText = (graph: Graph, paper: Paper): Graph => ({ ...graph, nodes: graph.nodes.map(({ at, ...n }) => (at && passageOf(graph, paper, at) ? { ...n, at } : n)) });
/** For a passage that is no statement, the label of the one that is the fewest passages away, the earlier of two. */
export function nearOf(graph: Graph, paper: Paper, id: string): string | undefined {
  const all = paper.sections.flatMap((s) => s.passages).filter((p) => p.kind !== "ref"), at = all.findIndex((p) => p.id === id);
  if (at < 0) return;
  for (let d = 0; d < all.length; d++) for (const p of [all[at - d], all[at + d]]) { const label = p && labelOf(graph, p); if (label) return label; }
}

/** Both sides in the order of the paper. */
export function around(graph: Graph, id: string): Around {
  const at = new Map(graph.nodes.map((n, i) => [n.id, i]));
  const side = (from: "from" | "to", to: "from" | "to") => graph.edges.filter((e) => e[to] === id).sort((a, b) => at.get(a[from])! - at.get(b[from])!).map((e) => ({ node: graph.nodes[at.get(e[from])!], why: e.why, implicit: !!e.implicit }));
  const uses = side("from", "to"), earlier = new Set(uses.map((l) => l.node.id));
  const usedBy = side("to", "from").map((l) => earlier.has(l.node.id) ? { ...l, key: `used-by-${l.node.id}` } : l);
  return { uses, usedBy };
}

const sectionOf = (l: Link) => (l.node.kind === "unstated fact" ? "unstated" : l.node.cited ? "cited" : l.node.section.split(".")[0]);
/** The figures of a section can stand behind a card of their own: "8 figures". */
const figuresOf = (l: Link) => (l.node.kind === "figure" ? `${sectionOf(l)} figures` : undefined);
/** What `closed` puts this link behind: its section, the figures of its section, or a run of sections with one card each, "5-7". */
const behind = (l: Link, closed: readonly string[]): string | undefined => { const s = sectionOf(l), f = figuresOf(l); return closed.includes(s) ? s : f && closed.includes(f) ? f : closed.find((c) => { const run = /^(\d)-(\d)$/.exec(c); return run && s >= run[1] && s <= run[2]; }); };
/** What a closed section takes, with the space to the next card. */
const CLOSED = 80, SPACE = 12;
/**
 * What goes behind one card next: a section with two or more cards, or its figures alone. `need` is what the drawing is too high by. It is
 * the least that is enough, so that as many cards as possible stay open, or else the most that there is. With `runs`, neighbouring sections
 * of one card each go behind a card together when nothing else is left.
 */
export function nextToClose(links: Link[], closed: readonly string[], height: (l: Link) => number, need: number, runs = false): { section: string; saves: number } | undefined {
  const groups = new Map<string, Link[]>(), add = (k: string, l: Link) => groups.set(k, [...(groups.get(k) ?? []), l]);
  for (const l of links) { const f = figuresOf(l), now = behind(l, closed); if (!now || now === f) add(sectionOf(l), l); if (!now && f) add(f, l); }
  const all = [...groups].filter(([, ls]) => ls.length > 1).map(([section, ls]) => {
    // Figures that are closed already are one card.
    const shut = ls.filter((l) => closed.includes(figuresOf(l) ?? "")), open = ls.filter((l) => !shut.includes(l));
    return { section, saves: open.reduce((n, l) => n + height(l) + SPACE, 0) + (shut.length ? CLOSED + SPACE : 0) - CLOSED - SPACE };
  }).filter((g) => g.saves > 0).sort((x, y) => x.saves - y.saves);
  if (all.length || !runs) return all.find((g) => g.saves >= need) ?? all.at(-1);
  let run: Link[] = [], best: Link[] = [];
  for (const l of links) { run = !/^\d$/.test(sectionOf(l)) || behind(l, closed) ? [] : [...run, l]; if (run.length > best.length) best = run; }
  const saves = best.reduce((n, l) => n + height(l) + SPACE, 0) - CLOSED - SPACE;
  return best.length > 1 && saves > 0 ? { section: `${sectionOf(best[0])}-${sectionOf(best.at(-1)!)}`, saves } : undefined;
}
/** The cards of one side, with what is in `closed` as one card each, where their first link stood. `side` keeps the keys of the two sides apart. */
export function bundles(links: Link[], closed: readonly string[], side = ""): Entry[] {
  const out: Entry[] = [];
  for (const l of links) {
    const s = behind(l, closed), key = `${side}section-${s}`, own = out.find((e): e is Bundle => isBundle(e) && e.key === key);
    if (s === undefined) out.push(l); else if (own) own.links.push(l); else out.push({ key, name: "", links: [l] });
  }
  for (const e of out) if (isBundle(e)) {
    const topics = new Set<TopicId>(e.links.map((l) => l.node.topic)), s = sectionOf(e.links[0]);
    // Section 1 is the introduction, whatever its statements are about.
    const several = [...new Set(e.links.map(sectionOf))];
    e.name = several.length > 1 ? `Sections ${several.length > 2 && several.every((x, i) => Number(x) === Number(several[0]) + i) ? `${several[0]} to ${several.at(-1)}` : `${several.slice(0, -1).join(", ")} and ${several.at(-1)}`}` : e.key.endsWith("figures") ? `Figures of Section ${s}` : s === "abstract" ? "Title and abstract" : s === "cited" ? "Results from other works" : s === "unstated" ? "Not stated in the paper" : `Section ${s}${topics.size === 1 && s !== "1" ? `: ${topicName(e.links[0].node.topic)}` : ""}`;
  }
  return out;
}
/** The names in a closed bundle, short: "Lemmas 5.3 and 5.7, Proposition 5.10". */
export function namesOf(links: Link[]): string {
  const plural: Record<string, string> = { Corollary: "Corollaries" }, kinds = new Map<string, string[]>();
  for (const { node } of links) {
    const m = /^([A-Z][a-z]+) ([\d.]+)$/.exec(node.name);
    if (m) kinds.set(m[1], [...(kinds.get(m[1]) ?? []), m[2]]); else kinds.set(node.name, []);
  }
  // "Figures 10 to 18" where the numbers run on.
  const listed = (n: string[]) => (n.length > 2 && n.every((x, i) => /^\d+$/.test(x) && Number(x) === Number(n[0]) + i) ? `${n[0]} to ${n.at(-1)}` : `${n.slice(0, -1).join(", ")} and ${n.at(-1)}`);
  // A number never begins a line.
  return [...kinds].map(([kind, n]) => (n.length === 0 ? kind : n.length === 1 ? `${kind}\u00a0${n[0]}` : `${plural[kind] ?? `${kind}s`}\u00a0${listed(n)}`)).join(", ");
}

export type Pair = [from: string, to: string];
/**
 * The uses that join the statements of the main line, directly or through statements that are not on it. A use that follows from two
 * others is left out, so that the drawing has as few lines as the order needs.
 */
export function spineUses(graph: Graph): Pair[] {
  const line = graph.spine.map((s) => s.id), on = new Set(line), next = new Map<string, string[]>();
  for (const e of graph.proofEdges ?? graph.edges) next.set(e.from, [...(next.get(e.from) ?? []), e.to]);
  // A passage can point back to a prerequisite for context. The proof itself runs only forward in the spine order.
  const to = new Map(line.map((a) => {
    const found = new Set<string>(), seen = new Set<string>(), todo = [a];
    while (todo.length) for (const y of next.get(todo.pop()!) ?? []) if (!seen.has(y)) { seen.add(y); if (on.has(y)) { if (line.indexOf(y) > line.indexOf(a)) found.add(y); } else todo.push(y); }
    return [a, found];
  }));
  const reaches = (a: string, b: string): boolean => [...to.get(a)!].some((m) => m === b || reaches(m, b));
  return line.flatMap((a) => [...to.get(a)!].filter((b) => ![...to.get(a)!].some((m) => m !== b && reaches(m, b))).sort((x, y) => line.indexOf(x) - line.indexOf(y)).map((b): Pair => [a, b]));
}

/** The statement of the main line nearest to this one: the first that it is used for, or else the first that it uses. `path` runs from this statement to that one. */
export function toSpine(graph: Graph, id: string): { path: GraphNode[]; way: "on" | "usedFor" | "uses" | "related" } | undefined {
  const on = new Set(graph.spine.map((s) => s.id)), node = (x: string) => graph.nodes.find((n) => n.id === x)!;
  if (on.has(id)) return { path: [node(id)], way: "on" };
  // Prefer an actual proof dependency in either direction. A path using
  // explanation links can locate an example without turning it into a lemma.
  const routes = graph.proofEdges ? [graph.proofEdges, graph.edges] : [graph.edges];
  for (const edges of routes) for (const way of ["usedFor", "uses"] as const) {
    const [here, there] = way === "usedFor" ? (["from", "to"] as const) : (["to", "from"] as const), before = new Map<string, string>([[id, ""]]), todo = [id];
    for (let x = todo.shift(); x !== undefined; x = todo.shift()) {
      if (on.has(x)) { const path: GraphNode[] = []; for (let y = x; y; y = before.get(y)!) path.unshift(node(y)); return { path, way: graph.proofEdges && edges === graph.edges ? "related" : way }; }
      for (const e of edges) if (e[here] === x && !before.has(e[there])) { before.set(e[there], x); todo.push(e[there]); }
    }
  }
}
