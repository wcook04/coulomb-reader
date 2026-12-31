// The html of a passage in pieces: tags, words, spaces, and whole formulas. A formula is one piece, because a mark inside one would break it.
const ENTITY: Record<string, string> = { "&amp;": "&", "&lt;": "<", "&gt;": ">", "&quot;": '"', "&#39;": "'", "&#x27;": "'", "&nbsp;": "\u00a0" };
export const text = (html: string): string => html.replace(/&[#\w]+;/g, (e) => ENTITY[e] ?? (/^&#x/i.test(e) ? String.fromCodePoint(parseInt(e.slice(3), 16)) : /^&#/.test(e) ? String.fromCodePoint(+e.slice(2, -1)) : e));

export interface Piece { from: number; to: number; kind: "tag" | "word" | "space" | "math"; /** What two pieces are compared by. Of a formula, its TeX without spaces. */ key: string }

/** Where an element ends that begins at `from`. */
function end(html: string, from: number): number {
  const name = /^<(\w+)/.exec(html.slice(from, from + 20))![1], tag = new RegExp(`<(/?)${name}\\b[^>]*>`, "g");
  tag.lastIndex = from;
  for (let deep = 0, m = tag.exec(html); m; m = tag.exec(html)) { deep += m[1] ? -1 : 1; if (!deep) return tag.lastIndex; }
  return html.length;
}
/** The TeX that a formula was typeset from, or else its letters. */
export function texOf(html: string): string {
  const own = /<annotation[^>]*application\/x-tex[^>]*>([^]*?)<\/annotation>/.exec(html)?.[1] ?? /\bdata-tex="([^"]*)"/.exec(html)?.[1];
  return text(own ?? html.replace(/<[^>]*>/g, "")).replace(/\s+/g, "");
}
const MATH = /^<\w+[^>]*\bclass="(?:katex|katex-display|math|tikzcd|cd)(?:[\s"-])/;

export function pieces(html: string): Piece[] {
  const out: Piece[] = [], re = /<[^>]*>|\s+|(?:&[#\w]+;|[^\s<&]|&)+/g;
  for (let m = re.exec(html); m; m = re.exec(html)) {
    const from = m.index;
    if (m[0][0] !== "<") { out.push(/^\s/.test(m[0]) ? { from, to: re.lastIndex, kind: "space", key: " " } : { from, to: re.lastIndex, kind: "word", key: text(m[0]) }); continue; }
    if (!MATH.test(m[0])) { out.push({ from, to: re.lastIndex, kind: "tag", key: m[0] }); continue; }
    re.lastIndex = end(html, from);
    out.push({ from, to: re.lastIndex, kind: "math", key: `$${texOf(html.slice(from, re.lastIndex))}$` });
  }
  return out;
}
/** The words of a passage, without its formulas' second copy for screen readers. */
export const plain = (html: string): string => pieces(html).map((p) => (p.kind === "tag" ? "" : p.kind === "math" ? text(html.slice(p.from, p.to).replace(/<annotation[^]*?<\/annotation>/g, "").replace(/<span class="katex-html"[^]*$/, "").replace(/<[^>]*>/g, "")) : text(html.slice(p.from, p.to)))).join("").replace(/\s+/g, " ").trim();

/** Words without their links, for a place that is itself a link. */
export const bare = (html: string): string => html.replace(/<\/?a\b[^>]*>/g, "");

/** A word with a full stop that does not end a sentence. */
const ABBREVIATED = /^[([“‘]*(?:[A-Za-z]|e\.g|i\.e|cf|resp|Figs?|Secs?|Thm|Prop|Def|Eqs?|nos?|pp?|al)\.$/;
/** The first words of a passage with its formulas, without links, marks, small diagrams and a citation at the beginning: about `most` words, a formula counting as two. They end with a sentence of at least six, and before a display. */
export function opening(html: string, most = 14): string {
  const source = html.replace(/<svg\b[^>]*class="cd\b[^]*?<\/svg>/g, "").replace(/<(em|span) class="(proof-head|mk|refno)"[^]*?<\/\1>/g, " ").replace(/^((?:\s|<(?:p|div)\b[^>]*>)*)<span class="cites"[^]*?<\/span>[.,;:]?/, "$1").replace(/<span class="qed"[^]*$/, ""), all = pieces(source);
  let out = "", n = 0, math = -1;
  /** A line could break between a formula and the dots after it, so the two are held together. */
  const cut = () => { const x = out.trim().replace(/[,;:.]$/, ""); return math < 0 ? `${x}\u00a0…` : `${x.slice(0, math)}<span class="nb">${x.slice(math)}\u00a0…</span>`; };
  for (let i = 0; i < all.length; i++) {
    const p = all[i];
    if (p.kind === "tag" && n && /class="eq[" ]/.test(p.key)) return cut();
    if (p.kind === "tag") { if (/^<(p|li|div|\/p|\/li|ol|ul)\b/.test(p.key)) out += " "; continue; }
    if (n >= most && (p.kind === "space" || all[i - 1]?.kind === "tag")) return cut();
    if (p.kind !== "space" && !/^[.,;:)\]]+$/.test(p.key)) math = p.kind === "math" ? out.length - (out.length - out.trimStart().length) : -1;
    out += p.kind === "space" ? " " : source.slice(p.from, p.to); n += p.kind === "math" ? 2 : p.kind === "word" ? 1 : 0;
    if (n >= 6 && p.kind === "word" && /[.?!][)\]”’]*$/.test(p.key) && !ABBREVIATED.test(p.key) && (all[i + 1]?.kind ?? "space") !== "word") return out.trim();
  }
  return out.trim();
}
