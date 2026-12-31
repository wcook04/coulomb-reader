// The passage of one text that corresponds to a passage of the other, by content/changes.json.
import type { Change, Paper, Passage, Version } from "../types";

const order = (p: Paper) => p.sections.flatMap((s) => s.passages);
export type Changes = Record<string, Change>;

/** Without an entry, the passage with the same label, or the one at the same place. */
function guess(id: string, from: Paper, to: Paper): string | undefined {
  const has = new Set(order(to).map((p) => p.id)), label = order(from).find((p) => p.id === id)?.label, plain = id.replace(/^o/, "");
  return (label && order(to).find((p) => p.label === label)?.id) || [id, plain, `o${plain}`].find((x) => has.has(x) && (x === id || to.version === (x[0] === "o" ? "original" : "funnel")));
}
const sectionOf = (id: string) => id.replace(/^o/, "").replace(/-\d+$/, "");
/** A numbered statement can share sources with its setup or proof. Keep the statement in view, and for a proof the proof of
    the same statement. Any other passage prefers its own section: a paragraph can be quoted far away. */
function firstMatch(passage: Passage | undefined, candidates: Passage[]): string | undefined {
  const same = passage?.kind === "statement" && passage.what && passage.n
    ? candidates.find((p) => p.kind === "statement" && p.what === passage.what && p.n === passage.n)
    : passage?.kind === "proof" && passage.proves ? candidates.find((p) => p.kind === "proof" && p.proves === passage.proves) : undefined;
  return (same ?? (passage && candidates.find((p) => sectionOf(p.id) === sectionOf(passage.id))) ?? candidates[0])?.id;
}

/** The passage that corresponds exactly, if there is one. `noteOf` names, for each authors’ passage, the passage whose note
    stands beside it: a reader who turns to the funnel edition arrives there. */
export function exact(id: string, from: Paper, to: Paper, changes: Changes, noteOf: Record<string, string> = {}): string | undefined {
  const passage = order(from).find((p) => p.id === id), targets = order(to);
  if (from.version === "original" && targets.some((p) => p.id === noteOf[id])) return noteOf[id];
  if (from.version === "funnel") {
    const c = changes[id];
    if (!c) return guess(id, from, to);
    const candidates = c.from.map((source) => targets.find((p) => p.id === source)).filter((p) => p !== undefined);
    return firstMatch(passage, candidates);
  }
  const found = firstMatch(passage, targets.filter((p) => changes[p.id]?.from.includes(id)));
  if (found) return found;
  const near = guess(id, from, to);
  return near && !changes[near] ? near : undefined;
}
/** The same, or else that of the nearest passage before it, or of the first one that has any. */
export function twin(id: string, from: Paper, to: Paper, changes: Changes, noteOf?: Record<string, string>): string | undefined {
  const all = order(from).map((p) => p.id), i = all.indexOf(id);
  if (i < 0) return;
  for (const x of [...all.slice(0, i + 1).reverse(), ...all.slice(i + 1)]) { const y = exact(x, from, to, changes, noteOf); if (y) return y; }
}
/** A reader who turns back without moving returns to the passage that they left, although several came from one. */
let last: { v: Version; from: string; to: string } | undefined;
export function turned(id: string, from: Paper, to: Paper, changes: Changes, noteOf?: Record<string, string>): string | undefined {
  const back = last && last.v === to.version && last.to === id ? last.from : undefined, y = back ?? twin(id, from, to, changes, noteOf);
  last = y ? { v: from.version, from: id, to: y } : undefined;
  return y;
}
