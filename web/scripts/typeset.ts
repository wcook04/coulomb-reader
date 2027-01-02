// Mathematics in the notes and in the sentences about the Lean code: every formula between $ signs becomes KaTeX when the site is built, so that
// the reader's browser is sent no TeX.
// The text of the two papers is typeset by ../tools/math.mjs, with the same macros.
import { readFileSync } from "node:fs";
import katex from "katex";
import { together } from "../../tools/breaks.mjs";

/** The macros that a file defines at the beginnings of its lines, for KaTeX: \def, \newcommand and \DeclareMathOperator, as `macros_of` in ../tools/text.py reads them. */
export function macrosOf(tex: string): Record<string, string> {
  const out: Record<string, string> = {};
  for (const m of tex.matchAll(/^\\(?:def\s*(\\[A-Za-z]+)(?:#\d)*|(?:re)?newcommand\*?\{?(\\[A-Za-z]+)\}?(?:\[\d\])?|DeclareMathOperator(\*?)\{(\\[A-Za-z]+)\})\s*(?=\{)/gm)) {
    const from = m.index + m[0].length; let to = from, deep = 0;
    do { if (tex[to] === "\\") to++; else if (tex[to] === "{") deep++; else if (tex[to] === "}") deep--; to++; } while (deep && to < tex.length);
    const body = tex.slice(from + 1, to - 1);
    out[m[1] ?? m[2] ?? m[4]] = m[4] ? `\\operatorname${m[3]}{${body}}` : body;
  }
  return out;
}
/** The authors' macros, which the text of the funnel edition has too. */
export const MACROS = macrosOf(readFileSync(new URL("../../edition/edition.sty", import.meta.url), "utf8").split("% ---- The authors' macros")[1]);
const math = (tex: string, displayMode: boolean) => (displayMode ? (x: string) => x : together)(katex.renderToString(tex.replace(/&lt;/g, "<").replace(/&gt;/g, ">").replace(/&amp;/g, "&"), { displayMode, throwOnError: true, strict: "ignore", macros: { ...MACROS } }));
/** The html of a text, with the apostrophe of the page and with `names` of Lean as code. The signs before and after a formula stay on its line. */
export const typeset = (s: string, render = math): string => s.replace(/\$[^$]*\$|<[^>]*>|`([^`\s]+)`|(?<=[A-Za-z])'(?=[a-z])/g, (x, name?: string) => (name ? `<code>${name}</code>` : x === "'" ? "’" : x)).replace(/\$\$([^$]+)\$\$/g, (_, x: string) => render(x, true)).replace(/([(“]?)\$([^$]+)\$([-–’”.,;:?!)]*(?:s\b)?)/g, (_, a: string, x: string, b: string) => (a || b ? `<span class="nb">${a}${render(x, false)}${b}</span>` : render(x, false)));
/** Fields that are compared or followed, and never shown as they stand. */
const PLAIN = new Set(["words", "originalWords", "symbol", "id", "to", "topic", "scene", "light", "from", "kinds", "code", "places", "forms", "kind", "url", "at", "not"]);
export const typesetAll = (x: unknown, key = "", render = math): unknown => (PLAIN.has(key) ? x : typeof x === "string" ? typeset(x, render) : Array.isArray(x) ? x.map((y) => typesetAll(y, key, render)) : x && typeof x === "object" ? Object.fromEntries(Object.entries(x).map(([k, y]) => [k, typesetAll(y, k, render)])) : x);

/** Keep each distinct formula and each repeated KaTeX tag once in the JavaScript bundle.
    The source JSON and the data available to the panes are unchanged. */
export function packNotes(input: unknown) {
  if (/~F\d+;/.test(JSON.stringify(input))) throw Error("Reserved formula reference in notes");
  const ids = new Map<string, number>(), tags = new Map<string, number>(), formulas: string[] = [];
  const data = typesetAll(input, "", (tex, display) => {
    const key = (display ? "display:" : "inline:") + tex;
    if (!ids.has(key)) {
      const html = math(tex, display);
      if (/~T\d+;/.test(html)) throw Error("Reserved tag reference in formula");
      ids.set(key, formulas.length);
      formulas.push(html.replace(/<[^>]{8,}>/g, tag => {
        if (!tags.has(tag)) tags.set(tag, tags.size);
        return "~T" + tags.get(tag) + ";";
      }));
    }
    return "~F" + ids.get(key) + ";";
  });
  return { tags: [...tags.keys()], formulas, data };
}
