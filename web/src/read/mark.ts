// Puts a mark round the words of a passage that a point of the pane is about. In those words a formula is written as in the notes: $\theta$.
import { pieces, plain, text } from "./pieces.ts";

interface Char { from: number; to: number; char: string }
/** Every character that the reader sees, with its place in the html. Spaces in a row count once, and a formula is one character. */
function characters(html: string): Char[] {
  const out: Char[] = [];
  for (const p of pieces(html)) {
    if (p.kind === "tag") continue;
    if (p.kind === "math") out.push({ from: p.from, to: p.to, char: p.key });
    else if (p.kind === "space") { const last = out.at(-1); if (last?.char === " ") last.to = p.to; else out.push({ from: p.from, to: p.to, char: " " }); }
    else for (const m of html.slice(p.from, p.to).matchAll(/&[#\w]+;|[^]/gu)) if (m[0] !== "\u2060") out.push({ from: p.from + m.index, to: p.from + m.index + m[0].length, char: /\s/.test(text(m[0])) ? " " : text(m[0]) });
  }
  return out;
}
const wantedOf = (words: string): string[] => [...words.replace(/\s+/g, " ").trim().matchAll(/\$[^$]+\$|[^]/gu)].map((m) => (m[0].length > 1 ? m[0].replace(/\s+/g, "") : m[0]));

/** Where the words stand in the html: a run for each stretch without a tag in it. */
export function runs(html: string, words: string): [from: number, to: number][] {
  return findRuns(html, characters(html), words);
}

function findRuns(html: string, all: Char[], words: string): [number, number][] {
  const wanted = wantedOf(words), chars = all.map((p) => p.char);
  let at = -1;
  for (let i = 0; i + wanted.length <= chars.length && at < 0; i++) if (wanted.every((c, k) => chars[i + k] === c)) at = i;
  if (at < 0) return [];
  const out: [number, number][] = [];
  for (const { from, to } of all.slice(at, at + wanted.length)) {
    const last = out.at(-1);
    if (last && !html.slice(last[1], from).includes("<")) last[1] = to; else out.push([from, to]);
  }
  return out;
}

/** Quote the actual passage. Reuse the measured display, including its breakpoints,
    where retypesetting the same TeX as an inline formula could overflow the Lean pane.
    Links and emphasis in the paper contribute their words, not a second set of controls. */
export function excerpt(html: string, words: string): string | undefined {
  const parts = runs(html, words);
  if (!parts.length) return;
  return parts.map(([from, to]) => {
    const content = html.slice(from, to);
    const display = /<span class="eq-m"[^>]*>$/.exec(html.slice(0, from));
    return display ? `${display[0]}${content}</span>` : content;
  }).join("");
}

export interface Mark { id: string; words: string; interactive?: boolean; /** What a press does. */ title?: string }
/** Puts a span round the words of each mark. Where two marks share words, the later one in the text has them. */
export function marked(html: string, marks: Mark[]): string {
  if (!marks.length) return html;
  const chars = characters(html);
  const all = marks.flatMap((m) => {
    let first = true;
    const parts = findRuns(html, chars, m.words);
    // The first focusable run may only say “a” before an italic word or link.
    const label = parts.length > 1 ? plain(parts.map(([from, to]) => html.slice(from, to)).join("")).replaceAll("&", "&amp;").replaceAll("<", "&lt;").replaceAll(">", "&gt;").replaceAll('"', "&quot;") : "";
    return parts.map(([from, to]) => {
      // A reference keeps its own action. The note also has the Lean button for this point.
      const interactive = m.interactive && !!html.slice(from, to).trim() && html.lastIndexOf("<a ", from) <= html.lastIndexOf("</a>", from);
      const run = { id: m.id, from, to, interactive, first, label, title: m.title ?? "Read in Lean" };
      if (interactive) first = false;
      return run;
    });
  }).sort((a, b) => b.from - a.from);
  let out = html, end = Infinity;
  for (const { id, from, to, interactive, first, label, title } of all) {
    if (to > end) continue;
    end = from;
    const action = interactive ? ` role="button" tabindex="${first ? 0 : -1}" title="${title}"${first && label ? ` aria-label="${label}"` : ""}` : "";
    out = `${out.slice(0, from)}<span class="rd-words" data-note="${id}"${action}>${out.slice(from, to)}</span>${out.slice(to)}`;
  }
  return out;
}

interface Definition { symbol: string; symbolHtml?: string; id: string }

/** The two editions sometimes write the same notation with different macros. Compare
    KaTeX's MathML, which distinguishes e.g. a script T from an ordinary T. */
function notation(html: string): string {
  return /<semantics>([^]*?)(?:<annotation\b|<\/semantics>)/.exec(html)?.[1]?.replace(/<\/?mrow>/g, "") ?? "";
}

/** Keep the entire KaTeX element, including its accessible representation. Never put
    an action inside a citation or Lean phrase. The second pass also admits displays. */
function formulas(html: string, displays: boolean, wrap: (key: string, formula: string) => string | undefined): string {
  let out = "", last = 0, inLink = false, protectedSpan = 0;
  for (const p of pieces(html)) {
    if (p.kind === "tag") {
      if (/^<a\b/.test(p.key)) inLink = true;
      else if (p.key === "</a>") inLink = false;
      if (protectedSpan && p.key === "</span>") protectedSpan--;
      else if (/^<span\b/.test(p.key) && (protectedSpan || p.key.includes('class="rd-words"') || (!displays && p.key.includes('class="eq-m"')))) protectedSpan++;
    }
    if (p.kind !== "math" || inLink || protectedSpan) continue;
    const action = wrap(p.key, html.slice(p.from, p.to));
    if (!action) continue;
    out += html.slice(last, p.from) + action;
    last = p.to;
  }
  return out + html.slice(last);
}

/** A whole unambiguous symbol leads directly to the definition. A letter with
    two meanings here (q and N in §1.6) must never silently select just one. */
export function defined(html: string, symbols: Definition[] = [], here?: string, marks: Mark[] = []): string {
  if (!symbols.length) return html;
  const links = symbols.map(({ symbol, symbolHtml, id }) => ({ key: `$${symbol.replace(/\s+/g, "")}$`, notation: notation(symbolHtml ?? ""), id }));
  const phrases = new Set(marks.map((m) => m.words.replace(/\s+/g, "")));
  return formulas(html, false, (key, formula) => {
    if (phrases.has(key)) return;
    const math = notation(formula);
    const matches = links.filter((s) => s.key === key || (math && s.notation === math));
    if (matches.length === 1 && matches[0].id !== here) return `<a class="ref rd-def" href="#/${matches[0].id}" title="Go to the definition">${formula}</a>`;
  });
}

/** A compound expression opens this passage's Definitions list. A contained
    symbol may be a subscript or part of another name. Show the candidates together,
    leaving the choice to the reader. Give each distinct choice a single tab stop. */
export function annotated(html: string, marks: Mark[], symbols: Definition[] = [], here?: string): string {
  const tied = marked(defined(html, symbols, here, marks), marks);
  if (!symbols.length) return tied;
  const terms = symbols.map((s) => notation(s.symbolHtml ?? ""));
  const seen = new Set<string>();
  return formulas(tied, true, (_, formula) => {
    const math = notation(formula);
    const matches = terms.flatMap((term, i) => term && math.includes(term) ? [i] : []);
    if (!matches.length) return;
    const group = matches.join(","), tab = seen.has(group) ? -1 : 0;
    seen.add(group);
    return `<span class="rd-symbols" data-defs="${group}" role="button" tabindex="${tab}" title="Show definitions for this passage">${formula}</span>`;
  });
}
