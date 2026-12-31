// Run against the proposed join before writing any output. Use exactly the matcher's
// handling of inline TeX, line breaks and links that is used for the paper on screen.
import { readFileSync } from "node:fs";
import type { Note, Paper, Passage, Graph } from "../src/types.ts";
import { runs, annotated, defined, type Mark } from "../src/read/mark.ts";
import { typesetAll } from "./typeset.ts";

const data: { records: Record<string, { note: Note; originals: string[] }>; original: Record<string, string>; graph: Graph } = JSON.parse(readFileSync(0, "utf8"));
const errors: string[] = [];
// External links must have a checked destination. Normal builds also work offline.
// Use tools/links.py --verify-sources to recheck the public addresses themselves.
const sources: Record<string, string> = JSON.parse(readFileSync("content/sources.json", "utf8"));
const passages = new Map<string, Passage>();
for (const version of ["original", "funnel"]) {
  const paper: Paper = JSON.parse(readFileSync(`public/data/${version}.json`, "utf8"));
  for (const section of paper.sections) for (const p of section.passages) {
    if (passages.has(p.id) && p.kind !== "ref") errors.push(`Duplicate passage ${p.id}`);
    passages.set(p.id, p);
  }
}

let links = 0;
const marks = new Map<string, Mark[]>();
const symbols = new Map<string, NonNullable<Note["symbols"]>>();
function anchor(id: string, key: string, words: string | undefined) {
  const p = passages.get(id);
  const positions = p && words?.trim() ? runs(p.html, words) : [];
  if (!p || !words?.trim() || !positions.length) {
    errors.push(`${key}: phrase does not match ${id}: ${words}`);
    return;
  }
  if (runs(p.html.slice(positions.at(-1)![1]), words).length) {
    errors.push(`${key}: multiple matches in ${id}: ${words}`);
  }
  const list = marks.get(id) ?? [];
  list.push({ id: key, words, interactive: true });
  marks.set(id, list);
  links++;
}

function checkLinks(id: string, value: unknown, key = "") {
  if (typeof value === "string") {
    const urls = key === "to" ? [value] : [...value.matchAll(/\bhref\s*=\s*["']([^"']*)["']/gi)].map(m => m[1]);
    for (const url of urls) {
      if (url.startsWith("#/") && passages.has(url.slice(2))) continue;
      if (url.startsWith("https://") && sources[url]?.trim()) continue;
      if (url === "licences.txt") continue; // written by the build
      errors.push(`${id}: invalid link ${url}`);
    }
  } else if (typeof value === "object" && value) {
    for (const [name, v] of Object.entries(value)) checkLinks(id, v, name);
  }
}
for (const [id, record] of Object.entries(data.records)) {
  const n = record.note;
  checkLinks(id, n);
  symbols.set(id, n.symbols ?? []);
  for (const o of new Set(n.points.flatMap(p => Object.keys(p.originalWords ?? {})))) {
    symbols.set(o, [...symbols.get(o) ?? [], ...n.symbols ?? []]);
  }
  try { typesetAll(record); } catch (error) { errors.push(`${id}: ${error}`); }
  for (const [k, point] of n.points.entries()) {
    const key = `${id}~${k}`;
    anchor(id, key, point.words);
    for (const [o, words] of Object.entries(point.originalWords ?? {})) {
      anchor(o, key, words);
    }
  }
}
for (const [id, block] of passages) {
  if (block.kind === "ref") continue;
  const list = marks.get(id) ?? [];
  if (!list.length) { errors.push(`${id}: no highlights`); continue; }
  const entries = symbols.get(id) ?? [];
  const unique = entries.filter((s, i) => entries.findIndex(x => x.id === s.id && x.symbol === s.symbol) === i);
  const definitions = typesetAll(unique) as typeof unique;
  const linked = defined(block.html, definitions, id, list);
  const painted = annotated(block.html, list, definitions, id);
  for (const mark of list) {
    const marker = `data-note="${mark.id}"`;
    if (!painted.includes(`${marker} role="button" tabindex="0"`))
      errors.push(`${id}: no keyboard action for ${mark.id} (${mark.words})`);
    if (painted.split(marker).length - 1 !== runs(linked, mark.words).length)
      errors.push(`${id}: overlapping phrase hid part of ${mark.id} (${mark.words})`);
  }
}
try { typesetAll(data.graph); } catch (error) { errors.push(`graph: ${error}`); }
if (errors.length) {
  console.error(errors.join("\n"));
  process.exitCode = 1;
} else {
  console.log(`Matched ${links} phrases in ${marks.size} passages across both texts.`);
}
