// Lean code as VS Code shows it. A long line goes on under its own indent, and nothing scrolls sideways. The spaces at the start of a line are
// in the text, so that selected lines are copied with them.
import { Fragment, memo, useEffect, useMemo, useRef, useState, type CSSProperties } from "react";
import { linesOf, tokenize, type Token } from "./tokenize";
import { WORDS } from "./words";
import { runsOf, turns } from "./wrap";

/**
 * A name that is longer than a row turns over after a full stop or an underscore, and a long part of it before a capital. A shorter one goes to
 * the next row whole. Which names are longer than a row depends on the pane: lean.css has the widths for the three sizes of `data-size`.
 */
const parts = (text: string) => {
  const size = Math.max(...text.split(/\s+/).map((w) => w.length)), wbr = <wbr className="ln-turn" data-size={size > 44 ? 3 : size > 28 || text[0] === "." ? 2 : 1} />;
  return turns(text).map((x, i) => <Fragment key={i}>{(i > 0 || text[0] === ".") && wbr}{x}</Fragment>);
};
const piece = (t: Token, k: number) => (t.kind === "space" ? t.text : <span key={k} className={`ln-${t.kind}`} data-depth={t.depth === undefined ? undefined : t.depth % 3}>{parts(t.text)}</span>);
/** Words that stay together do so where a row has room for them: 26 signs on a telephone, 42 in the narrowest pane beside the text. */
const kept = (tokens: Token[], indent: number) => { const n = indent + 4 + tokens.reduce((sum, t) => sum + t.text.length, 0); return n <= 26 ? "ln-keep" : n <= 42 ? "ln-keep-wide" : undefined; };

/** The lines of the comment before a declaration, [first, last], if there are more than two. */
export function commentOf(code: string): [number, number] | undefined {
  const lines = code.split("\n"), from = lines.findIndex((x) => !/^(open|set_option|@\[|omit|include)\b|^@\[/.test(x));
  if (!lines[from]?.startsWith("/--")) return;
  const to = lines.findIndex((x, i) => i >= from && x.trimEnd().endsWith("-/"));
  return to - from > 1 ? [from, to] : undefined;
}

/** What the comment says stands in the note above the code. A long one is folded to its first line, as in VS Code, and a press opens it. */
const Lines = memo(function Lines({ code, line }: { code: string; line: number }) {
  const rows = useMemo(() => linesOf(tokenize(code)), [code]), note = useMemo(() => commentOf(code), [code]);
  const [open, set] = useState(false);
  return rows.map(({ indent, tokens }, i) => note && !open && i > note[0] && i <= note[1] ? null : note && !open && i === note[0] ? (
    <div key={i} className="ln-line ln-fold" data-comment onClick={() => set(true)}>
      <span className="ln-line__n" aria-hidden="true">{line + i}</span>
      <button type="button" className="ln-line__c" aria-expanded="false" title={WORDS.unfold}><span className="ln-comment">{code.split("\n")[i].trimEnd()}</span><i aria-hidden="true">···</i></button>
    </div>
  ) : (
    <div key={i} className="ln-line" data-comment={(tokens.length > 0 && tokens.every((t) => t.kind === "comment" || t.kind === "space")) || undefined}>
      <span className="ln-line__n" aria-hidden="true">{line + i}</span>
      <code className="ln-line__c" style={{ "--i": indent } as CSSProperties}>
        {tokens.length ? runsOf(tokens).map((r, k) => (r.keep ? <span key={k} className={kept(r.tokens, indent)}>{r.tokens.map(piece)}</span> : <Fragment key={k}>{r.tokens.map(piece)}</Fragment>)) : "\n"}
      </code>
    </div>
  ));
});

function Copy({ code, lines }: { code: string; lines: () => HTMLElement }) {
  const [said, say] = useState<string>();
  useEffect(() => { if (!said) return; const t = setTimeout(() => say(undefined), 1800); return () => clearTimeout(t); }, [said]);
  const press = async () => {
    try { await navigator.clipboard.writeText(code); say(WORDS.copied); }
    // Without the clipboard the code is selected, ready for the keys.
    catch { window.getSelection()?.selectAllChildren(lines()); say(WORDS.selected); }
  };
  return <button type="button" className="ln-copy" data-said={said && true} onClick={press}><span aria-live="polite">{said ?? WORDS.copy}</span></button>;
}

export function Code({ code, name, file, line, to }: { code: string; name: string; file: string; line: number; to: string }) {
  // A declaration's documentation can start several lines above its actual source link.
  const sourceLine = Number(/#L(\d+)/.exec(to)?.[1]) || line;
  const lines = useRef<HTMLDivElement>(null), text = code.replace(/\s+$/, ""), digits = String(line + text.split("\n").length - 1).length;
  return (
    <figure className="ln-cell" style={{ "--digits": digits } as CSSProperties}>
      <figcaption className="ln-head">
        <span className="ln-file">{file.split(/(?<=\/)/).map((x, i) => <Fragment key={i}>{i > 0 && <wbr />}{x}</Fragment>)}</span>
        <span className="ln-acts"><Copy code={text} lines={() => lines.current!} /><a href={to} target="_blank" rel="noreferrer">{WORDS.line(sourceLine)}</a></span>
      </figcaption>
      <div ref={lines} className="ln-code" role="group" aria-label={WORDS.code(name)}><Lines code={text} line={line} /></div>
    </figure>
  );
}
