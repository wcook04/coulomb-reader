// The sentences of the two texts side by side, and the check of their pairs (content/aligned.json):
//   node --experimental-strip-types tools/aligned.mjs list PART ...      writes research/aligned/PART.txt
//   node --experimental-strip-types tools/aligned.mjs check [FILE ...]   checks pairs; without a file, all parts in research/aligned
//   node --experimental-strip-types tools/aligned.mjs join               puts the parts together in content/aligned.json
import { readdirSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { line, sentences } from "../src/read/sentences.ts";

const WEB = join(import.meta.dirname, ".."), WORK = join(WEB, "../research/aligned"), J = (f) => JSON.parse(readFileSync(f, "utf8"));
const all = (v) => new Map(J(join(WEB, `public/data/${v}.json`)).sections.flatMap((s) => s.passages.filter((p) => p.kind !== "ref").map((p) => [p.id, p])));
const ours = all("funnel"), theirs = all("original"), changes = J(join(WEB, "content/changes.json")), cut = new Map([...ours, ...theirs].map(([id, p]) => [id, sentences(p.html)]));
const KINDS = ["same", "reworded", "added", "corrected"], [what, ...args] = process.argv.slice(2);

/** The part that a passage belongs to, as in edition/short/parts. */
function partOf(id) {
  const s = id.replace(/-\d+$/, ""), n = s.split(".")[0];
  if (s === "abstract") return "0";
  if (n === "5") return /^5\.[345]/.test(s) ? "5b" : "5a";
  if (n === "8") return /^8\.[34]/.test(s) ? "8b" : "8a";
  return n;
}
function show(id) {
  const p = ours.get(id) ?? theirs.get(id), s = cut.get(id), name = p.name ? ` (${p.name.replace(/<[^>]*>/g, "")})` : "";
  return [`[${id}] ${[p.what, p.n].filter(Boolean).join(" ")}${name}`.trim(), ...Array.from({ length: s.count }, (_, n) => `  ${id}/${n}  ${line(p.html, s, n)}`)].join("\n");
}
const count = (ids) => ids.reduce((n, id) => n + cut.get(id).count, 0);

function list(part) {
  const ids = [...ours.keys()].filter((id) => partOf(id) === part), from = new Set(ids.flatMap((id) => changes[id]?.from ?? []));
  const src = [...theirs.keys()].filter((o) => from.has(o)), near = [...theirs.keys()].filter((o) => !from.has(o) && partOf(o.slice(1)) === part);
  const mine = ids.map((id) => `${show(id)}\n  (kinds: ${(changes[id]?.kinds ?? []).join(", ")}; from: ${changes[id]?.from.join(" ") || "no passage of the paper"})`);
  const text = ["FUNNEL EDITION, part " + part, ...mine, "", "AUTHORS' PAPER, the passages that it comes from", ...src.map(show), "", "AUTHORS' PAPER, other passages of these sections", ...near.map(show)];
  writeFileSync(join(WORK, `${part}.txt`), text.join("\n\n") + "\n");
  console.log(`${part}: ${ids.length} passages, ${count(ids)} sentences; of the paper ${count([...src, ...near])}`);
}

function check(files, whole) {
  const pairs = {}, bad = [], tally = {};
  for (const f of files) for (const [id, entries] of Object.entries(J(f))) {
    if (pairs[id]) bad.push(`${id} stands in two files`);
    pairs[id] = entries;
    if (!ours.has(id)) { bad.push(`${id} is no passage of the funnel edition`); continue; }
    if (entries.length !== cut.get(id).count) bad.push(`${id} has ${cut.get(id).count} sentences and ${entries.length} entries`);
    for (const [n, x] of entries.entries()) {
      const say = (w) => bad.push(`${id}/${n}: ${w}`), note = x.note ?? "", words = note.replace(/\$[^$]*\$/g, "x").split(/\s+/).length;
      tally[x.kind] = (tally[x.kind] ?? 0) + 1;
      if (!KINDS.includes(x.kind)) say(`kind is none of ${KINDS}`);
      for (const k of Object.keys(x)) if (!["kind", "from", "note"].includes(k)) say(`unknown field ${k}`);
      if ((x.kind === "added") !== !x.from?.length) say("added has no from, and every other kind has one");
      for (const y of x.from ?? []) { const [o, m] = y.split("/"); if (!theirs.has(o) || !(+m < cut.get(o).count)) say(`${y} is no sentence of the paper`); }
      if ((x.from?.length ?? 0) > 5) say("has more than five sentences of the paper");
      if (x.kind === "corrected" && !note) say("a correction needs a note");
      if (words > 25) say(`the note has ${words} words`);
      if (/—|\bjust\b|\bsimply\b|, not /.test(note)) say("the words of the note");
    }
  }
  if (whole) for (const id of ours.keys()) if (!pairs[id]) bad.push(`${id} has no pairs`);
  const used = new Set(Object.values(pairs).flat().flatMap((x) => x.from ?? [])), every = [...theirs.keys()].flatMap((o) => Array.from({ length: cut.get(o).count }, (_, n) => `${o}/${n}`));
  console.log(`${Object.keys(pairs).length} passages, ${JSON.stringify(tally)}, ${bad.length} faults${whole ? `; of the ${every.length} sentences of the paper ${every.filter((x) => !used.has(x)).length} are in no pair` : ""}`);
  for (const b of bad.slice(0, 60)) console.log("  " + b);
  return bad.length ? undefined : pairs;
}

if (what === "list") for (const part of args) list(part);
else {
  const whole = !args.length, files = whole ? readdirSync(WORK).filter((f) => /^\d+[ab]?\.json$/.test(f)).map((f) => join(WORK, f)) : args, pairs = check(files, whole);
  if (!pairs) process.exitCode = 1;
  else if (what === "join") { writeFileSync(join(WEB, "content/aligned.json"), `{\n${[...ours.keys()].map((id) => `${JSON.stringify(id)}: ${JSON.stringify(pairs[id])}`).join(",\n")}\n}\n`); console.log("written: content/aligned.json"); }
}
