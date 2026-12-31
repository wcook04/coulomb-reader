// Where a formula inside a sentence may go on in a new line. KaTeX allows a break after every relation and every operator. Here a short formula
// and a part in brackets stay on one line, and the last part never leaves the full stop after it. For the text (tools/math.mjs) and for the
// notes (web/scripts/typeset.ts). The rules for the class nb are in web/src/math.css.
const HTML = '<span class="katex-html" aria-hidden="true">';
const WHOLE = 12, BRACKETS = 26;

/** The elements that stand one after the other in a piece of KaTeX's HTML: [class, whole element]. */
export function children(html) {
  const out = [];
  let depth = 0, from = 0;
  for (const m of html.matchAll(/<(\/?)([\w-]+)\b[^>]*?(\/?)>/g)) {
    if (m[1]) depth--;
    else { if (depth === 0) from = m.index; if (!m[3]) depth++; }
    if (depth === 0) { const el = html.slice(from, m.index + m[0].length); out.push([el.match(/^<[^>]*?class="([^"]*)"/)?.[1] ?? "", el]); }
  }
  return out;
}
/** How many signs the reader sees. */
const signs = (html) => [...html.replace(/<[^>]*>/g, "").replace(/&[#\w]+;/g, "x").replace(/[\s\u200b\u2060]/g, "")].length;

/** The formula as KaTeX sets it, on one line except at each <wbr>. A break after the end of a part that may not break would otherwise be allowed
 *  in Chromium, before the full stop too. */
export function together(html) {
  const at = html.indexOf(HTML);
  if (at < 0) return html;
  const from = at + HTML.length, to = html.length - "</span></span>".length, bases = children(html.slice(from, to));
  if (bases.length < 2 || bases.some(([c]) => c !== "katex-base")) return html;
  const groups = [[]], whole = html.slice(from, to);
  let open = 0;
  bases.forEach(([, el], i) => {
    for (const [c] of children(el.replace(/^<[^>]*>/, "").replace(/<\/span>$/, ""))) { const k = c.split(" "); open = Math.max(0, open + k.includes("mopen") - k.includes("mclose")); }
    groups.at(-1).push(el);
    if (!open && i < bases.length - 1) groups.push([]);
  });
  const lines = signs(whole) <= WHOLE ? [whole] : groups.flatMap((g) => signs(g.join("")) <= BRACKETS ? [g.join("")] : g);
  return `${html.slice(0, from)}<span class="nb">${lines.join("<wbr>")}</span>${html.slice(to)}`;
}
