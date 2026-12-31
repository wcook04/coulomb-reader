// The Lean tab: what the code is, what it states, how that compares with the paper, and the code. Several pieces of code for one statement
// are chosen by their titles. After the Lean tab of the Navier-Stokes reader.
import { useId, useLayoutEffect, useRef, useState } from "react";
import { CHANGES } from "../copy";
import { Html } from "../read/Html";
import { defined } from "../read/mark";
import type { LeanItem, Note } from "../types";
import { Code } from "./Code";
import { LIBRARY, statusOf, WORDS } from "./words";
import "./lean.css";

/** A tick for a proof that Lean has checked, an arrow for one that assumes the main theorem, a ring for a statement without a proof, and
    Lean's own sign := for a definition. */
const Mark = ({ item: { status, assumes } }: { item: LeanItem }) => (
  <svg className="ln-mark" viewBox="0 0 20 20" aria-hidden="true">
    {assumes ? <path d="M3.2 7.4h10.6M3.2 12.6h10.6M11.6 4.4l5.6 5.6-5.6 5.6" /> : status === "proved" ? <path d="M3.5 10.8 8 15.2 16.8 5" /> : status === "stated" ? <circle cx="10" cy="10" r="6.6" /> : <path d="M3.6 7.2v.01M3.6 12.8v.01M8.4 7.2h9M8.4 12.8h9" />}
  </svg>
);

function Item({ item: x, titled, symbols, here }: { item: LeanItem; titled: boolean; symbols?: Note["symbols"]; here?: string }) {
  const notes = [[WORDS.heading[x.status], x.says], [WORDS.compared, x.differs]].filter((n): n is [string, string] => !!n[1]);
  return (
    <>
      {titled && <h3 className="ln-title"><Html as="span" html={x.title} /></h3>}
      {/* The words are lit in the passage. They are repeated here only if they stand in the other edition. */}
      {x.quote && x.funnelAt && <p className="ln-quote" data-note={x.tie}><span className="ln-edition">{CHANGES.ours}</span>{x.quote.includes('class="eq-m"') ? <Html as="span" html={x.quote} /> : <>“<Html as="span" html={x.quote} />”</>}</p>}
      <p className="ln-status" data-status={x.status}>
        <span><Mark item={x} />{statusOf(x)}</span>
        <a className="ln-from" href={x.to} target="_blank" rel="noreferrer"><code>{x.name}</code></a>
        {x.from === "library" && <span className="ln-from">{WORDS.library} <a href={LIBRARY.to} target="_blank" rel="noreferrer">{LIBRARY.name}</a></span>}
      </p>
      <ul className="ln-notes">
        {notes.map(([lead, html]) => <li key={lead}><b>{lead}.</b> <Html as="span" html={defined(html, symbols, here)} /></li>)}
      </ul>
      <Code code={x.code} name={x.name} file={x.file} line={x.line} to={x.to} />
    </>
  );
}
interface LeanProps { items: LeanItem[]; symbols?: Note["symbols"]; here?: string; selected?: string; onSelect?(id: string): void }
function Items({ items, symbols, here, selected, onSelect }: LeanProps) {
  const [local, set] = useState(0), several = items.length > 1;
  const at = onSelect ? Math.max(0, items.findIndex((x) => (x.tie ?? x.name) === selected)) : local;
  const [open, expand] = useState(false), button = useRef<HTMLButtonElement>(null), list = useId();
  useLayoutEffect(() => { expand(false); }, [at]);
  // On a phone the list shares the small sheet with the reading. Return to the
  // selected title after choosing even the last item in a long list.
  const close = () => {
    expand(false);
    const top = button.current;
    if (!top?.offsetWidth) return;
    top.focus({ preventScroll: true });
    const pane = top.closest<HTMLElement>(".pane__body");
    if (pane) pane.scrollTop = 0;
  };
  return (
    <div className="ln" onKeyDown={(e) => { if (open && e.key === "Escape") { e.preventDefault(); close(); } }}>
      <div className="ln-in">
        {several && <>
          <button type="button" ref={button} className="ln-current" title={WORDS.choose} aria-expanded={open} aria-controls={list} onClick={() => expand(!open)}>
            <span className="ln-position">{at + 1} / {items.length}</span>
            <Html as="span" html={items[at].title} />
            <svg width="13" height="13" viewBox="0 0 12 12" aria-hidden="true"><path d="M2.5 4.5 6 8l3.5-3.5" fill="none" stroke="currentColor" strokeWidth="1.5" strokeLinecap="round" strokeLinejoin="round" /></svg>
          </button>
          <div className="ln-choose" id={list} role="group" aria-label={WORDS.choose}>
            {items.map((x, i) => (
              <button key={x.tie ?? x.name} data-note={x.tie} type="button" aria-pressed={i === at} onClick={() => { close(); if (onSelect) onSelect(x.tie ?? x.name); else set(i); }}><Mark item={x} /><Html as="span" html={x.title} /><span className="visually-hidden">. {statusOf(x)}</span></button>
            ))}
          </div>
        </>}
        <Item key={items[at].tie ?? items[at].name} item={items[at]} titled={!several} symbols={symbols} here={here} />
      </div>
    </div>
  );
}
/** Another statement starts at its first piece of code. */
export const LeanTab = (props: LeanProps) => (props.items.length ? <Items key={props.items.map((x) => x.tie ?? x.name).join(" ")} {...props} /> : null);
