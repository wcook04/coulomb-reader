// Where a long line of code may turn over: before an operator or between arguments. A short argument in brackets stays whole, and so does a
// short end of the line, so that ":=" is never alone on a row. From the Navier-Stokes reader.
import type { Token } from "./tokenize";
const OPERATOR = /(?:^|\s)(?::=|=|≠|≤|≥|<|>|\+|-|•|\*|\/|∧|∨|→|↔|×ˢ|∘|∣)(?=\s)/gu;

/** Signs that end a line of code and never stand alone on a row. */
const LAST = /^(?::=|:|↦|=>|where|[=≠≤≥<>+•*∧∨→↔∘⊆∈≃≫∣-])$/u;
/** Where a long name, in code or in a comment, may turn over in a narrow column. */
export const turns = (text: string): string[] => text.split(/(\s+)/).flatMap((word) => (word.length <= 20 ? [word] : word.split(/(?<=.[._])(?=[^._])/).flatMap((x) => (x.length <= 20 ? [x] : x.split(/(?<=\p{Ll})(?=\p{Lu})/u)))))
  .reduce<string[]>((all, x) => { if (!all.length || /^\s/.test(x) || /\s$/.test(all.at(-1)!) || x.length === 0) all.push((all.pop() ?? "") + x); else all.push(x); return all; }, []);

/** The ranges of the characters of a line that stay together. */
export function keptRanges(line: string): [number, number][] {
  const body = line.trimEnd(), out: [number, number][] = [], open: number[] = [];
  if (body.trim().length < 12) return [];
  [...body].reduce((at, c) => {
    if ("([{⟨".includes(c)) open.push(at);
    else if (")]}⟩".includes(c) && open.length) { const from = open.pop()!; if (!open.length && at + 1 - from <= 40) out.push([from, at + 1]); }
    return at + c.length;
  }, 0);
  const said = [...body.matchAll(/\S+/g)], end = said.findLastIndex((w) => w[0] !== "by"), last = said[end];
  if (last && LAST.test(last[0]) && end > 0) { if (last.index - said[end - 1].index <= 40) out.push([said[end - 1].index, body.length]); }
  else {
    const tail = [...body.matchAll(OPERATOR)].map((m) => m.index + (/^\s/.test(m[0]) ? 1 : 0)).filter((at) => at > body.length * 0.3).at(-1);
    if (tail !== undefined && body.length - tail <= 28) out.push([tail, body.length]);
    else if (said.length >= 3 && said.at(-1)![0].length <= 3) out.push([said.at(-2)!.index, body.length]);
  }
  out.sort((a, b) => a[0] - b[0]);
  const one: [number, number][] = [];
  for (const r of out) { const l = one.at(-1); if (l && r[0] < l[1]) l[1] = Math.max(l[1], r[1]); else one.push([...r]); }
  return one;
}
export interface Run { keep: boolean; tokens: Token[] }
/** The tokens of a line, cut at the ranges that stay together. */
export function runsOf(tokens: Token[]): Run[] {
  const ranges = keptRanges(tokens.map((t) => t.text).join("")), cuts = [...new Set(ranges.flat())].sort((a, b) => a - b), runs: (Run & { r: number })[] = [];
  let at = 0;
  for (const t of tokens) {
    const end = at + t.text.length, stops = [at, ...cuts.filter((c) => c > at && c < end), end];
    for (let k = 1; k < stops.length; k++) {
      const [from, to] = [stops[k - 1], stops[k]], r = ranges.findIndex(([a, b]) => a <= from && from < b), piece = { ...t, text: t.text.slice(from - at, to - at) }, last = runs.at(-1);
      if (last && last.r === r) last.tokens.push(piece); else runs.push({ keep: r >= 0, tokens: [piece], r });
    }
    at = end;
  }
  return runs.map(({ keep, tokens: all }) => ({ keep, tokens: all }));
}
