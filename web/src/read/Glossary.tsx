// The glossary: every term with its definition, a case from the paper, and the place where the edition defines it. It opens over the page,
// so that closing it returns the reader to the same line.
import { Fragment, useEffect, useMemo, useRef, useState, useSyncExternalStore } from "react";
import { GLOSSARY, READ } from "../copy";
import { Html } from "./Html";
import { plain } from "./pieces";
import { TERMS, type Group, type Term } from "./terms";

let open: { id?: string } | undefined;
const told = new Set<() => void>(), tell = () => { for (const f of told) f(); };
/** Opens it, at a term or at the beginning. */
export const openGlossary = (id?: string): void => { open = { id }; tell(); };
const shut = () => { open = undefined; tell(); };
const GROUPS: Group[] = ["space", "floer", "diagrams", "covers"];

export function Glossary({ name, onGo }: { /** The name of a passage of the funnel edition. */ name(id: string): string | undefined; onGo(id: string): void }) {
  const on = useSyncExternalStore((f) => { told.add(f); return () => told.delete(f); }, () => open);
  return on ? <Book key={on.id ?? ""} at={on.id} name={name} onGo={onGo} /> : null;
}
function Book({ at, name, onGo }: { at?: string; name(id: string): string | undefined; onGo(id: string): void }) {
  const dialog = useRef<HTMLDialogElement>(null), body = useRef<HTMLDivElement>(null), [words, setWords] = useState("");
  useEffect(() => {
    dialog.current!.showModal();
    const el = at && body.current!.querySelector<HTMLElement>(`[data-entry="${at}"]`);
    if (el) { body.current!.scrollTop = el.offsetTop - body.current!.offsetTop + 1; el.focus({ preventScroll: true }); }
  }, [at]);
  const sorted = useMemo(() => [...TERMS].sort((a, b) => a.term.localeCompare(b.term)), []), text = useMemo(() => new Map(TERMS.map((t) => [t.id, `${t.term} ${t.forms.join(" ")} ${plain(t.plain)}`.toLowerCase()])), []);
  const asked = words.trim().toLowerCase(), found = asked ? sorted.filter((t) => text.get(t.id)!.includes(asked)).sort((a, b) => +!a.term.toLowerCase().includes(asked) - +!b.term.toLowerCase().includes(asked)) : sorted;
  const entry = (t: Term) => (
    <section key={t.id} className="gloss" data-entry={t.id} data-lit={t.id === at || undefined} tabIndex={-1} aria-labelledby={`g-${t.id}`}>
      <h4 id={`g-${t.id}`}>{t.term}</h4>
      <div>
        <Html as="p" html={t.plain} />
        {t.example && <p className="gloss__more"><b>{GLOSSARY.example}</b> <Html as="span" html={t.example} /></p>}
        <p className="gloss__foot">
          {t.at && name(t.at) && <button type="button" onClick={() => { const id = t.at!; dialog.current!.close(); onGo(id); }}>{GLOSSARY.at(name(t.at)!)}</button>}
          <span>{GLOSSARY.source(t.sources.length)} {t.sources.map((s, i) => <Fragment key={s.cite + s.where}>{i > 0 && "; "}{s.url ? <a href={s.url} target="_blank" rel="noopener">{s.cite}</a> : s.cite}, {s.where}</Fragment>)}</span>
        </p>
      </div>
    </section>
  );
  return (
    <dialog ref={dialog} className="book" aria-label={GLOSSARY.title} onClose={shut} onKeyDown={(e) => { if (e.key === "Escape") e.stopPropagation(); }} onClick={(e) => { if (e.target === dialog.current) dialog.current.close(); }}>
      <div className="book__top">
        <h2>{GLOSSARY.title}</h2>
        <input type="search" value={words} onChange={(e) => { setWords(e.target.value); body.current!.scrollTop = 0; }} placeholder={GLOSSARY.find(TERMS.length)} aria-label={GLOSSARY.find(TERMS.length)} autoFocus={!at} />
        <button type="button" className="control" onClick={() => dialog.current!.close()}>{READ.shut}</button>
      </div>
      <div ref={body} className="book__body">
        {!found.length ? <p className="book__none" role="status">{GLOSSARY.none}</p> : asked ? found.map(entry) : GROUPS.map((g) => <div key={g} className="book__group"><h3>{GLOSSARY.groups[g]}</h3>{found.filter((t) => t.group === g).map(entry)}</div>)}
      </div>
    </dialog>
  );
}
