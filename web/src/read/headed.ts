import { READ } from "../copy";
import type { Passage } from "../types";
import { plain } from "./pieces";

/** The square at the end of a proof is drawn by its box, without the sign that the text has for it. */
export const squared = (html: string): string => html.replace(/(<span class="qed"[^>]*>)[^<]*/g, "$1");

/** The bracket after a name that ends with a formula stays on the line of the formula. */
function bracketed(name: string): string {
  const at = name.lastIndexOf('<span class="katex"'), last = name.slice(at);
  return at >= 0 && last.endsWith("</span>") && last.split("<span").length === last.split("</span").length ? `(${name.slice(0, at)}<span class="nb">${last})</span>` : `(${name})`;
}

/** “Theorem 1.2 (Name).” at the beginning of a statement, and “Proof.” at that of a proof, on the line of the first words. */
export function headed(p: Omit<Passage, "id">, html: string, ends?: { first: boolean; last: boolean }): string {
  const head = p.kind === "statement" ? `<b class="st-head">${p.what ?? ""}${p.n ? ` ${p.n}` : ""}${p.name ? ` <span class="st-name">${bracketed(p.name)}</span>` : ""}.</b> ` : ends?.first && !/^proof\b/i.test(plain(html).slice(0, 8)) ? `<i class="st-proof">${READ.proof}</i> ` : "";
  html = squared(html);
  const body = head && !(p.kind === "statement" && html.includes("st-head")) ? (/^\s*<p\b[^>]*>/.test(html) ? html.replace(/^\s*<p\b[^>]*>/, (x) => x + head) : `<p>${head}</p>${html}`) : html;
  return ends?.last && !/[□∎◻]|qed/.test(html.slice(-400)) ? (/<\/p>\s*$/.test(body) ? body.replace(/<\/p>\s*$/, ' <span class="qed" aria-hidden="true"></span></p>') : `${body}<p class="qed-line"><span class="qed" aria-hidden="true"></span></p>`) : body;
}
