// The Changes tab: what changed and why, then the authors' passage. Its sentences light together with those of the text that say the same.
import { useMemo } from "react";
import { CHANGES } from "../copy";
import type { Change, Paper } from "../types";
import { marks } from "./changed";
import { Drawings } from "./Figure";
import { squared } from "./headed";
import { Html } from "./Html";
import type { Seat } from "./paper";

export function ChangesTab({ change: c, theirs }: { change: Change; /** The authors' text, once it is there. */ theirs?: { paper: Paper; all: Map<string, Seat> } }) {
  const from = useMemo(() => c.from.flatMap((id) => theirs?.all.get(id) ?? []).map((s) => ({ ...s, html: squared(marks(s.passage.id, s.passage.html)) })), [c, theirs]);
  const dropped = from.some((s) => s.html.includes('data-kind="dropped"'));
  return (
    <div className="view changes">
      <p className="kinds">{c.kinds.map((k) => <span key={k} className="kinds__one">{CHANGES.kinds[k]}</span>)}</p>
      {c.why && <Html as="p" className="changes__why" html={c.why} />}
      {!theirs && c.from.length > 0 && <p className="changes__none" role="status">{CHANGES.loading}</p>}
      {!c.from.length && <p className="changes__most">{CHANGES.new}</p>}
      {from.map((s) => (
        <section key={s.passage.id}>
          <h3 className="view__label"><span>{CHANGES.theirs}</span><a href={`#/${s.passage.id}`}>{s.name}</a></h3>
          {s.passage.drawings?.length ? <Drawings passage={s.passage} name={s.name} /> : null}
          <Html className="changes__text psg" html={s.html} />
        </section>
      ))}
      {from.length > 0 && <p className="changes__most">{CHANGES.point}{dropped ? ` ${CHANGES.droppedNote}` : ""}</p>}
    </div>
  );
}
