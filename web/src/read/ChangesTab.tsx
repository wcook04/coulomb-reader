// The Changes tab: what changed and why, then the authors' passage and that of this edition, with the words that differ marked.
import { useMemo } from "react";
import { CHANGES } from "../copy";
import type { Change, Paper } from "../types";
import { CHANGED } from "./content";
import { differ } from "./differ";
import { Drawings } from "./Figure";
import { squared } from "./headed";
import { Html } from "./Html";
import type { Seat } from "./paper";

export function ChangesTab({ seat, change: c, theirs, ours }: { seat: Seat; change: Change; /** The authors' text, once it is there. */ theirs?: { paper: Paper; all: Map<string, Seat> }; ours: Map<string, Seat> }) {
  const from = useMemo(() => c.from.flatMap((id) => theirs?.all.get(id) ?? []), [c, theirs]), id = seat.passage.id;
  const d = useMemo(() => {
    if (!from.length) return;
    const family = [...ours.keys()].filter((x) => x === id || CHANGED[x]?.from.some((y) => c.from.includes(y)));
    return differ(squared(from.map((s) => s.passage.html).join("")), family.map((x) => squared(ours.get(x)!.passage.html)), family.indexOf(id));
  }, [from, ours, id, c]);
  const grey = d?.theirs.includes('class="ch-else"'), notes = d?.most ? (grey ? CHANGES.mostElsewhere : CHANGES.most) : grey && CHANGES.elsewhere;
  const drawn = from.filter((s) => s.passage.drawings?.length);
  return (
    <div className="view changes">
      <p className="kinds">{c.kinds.map((k) => <span key={k} className="kinds__one">{CHANGES.kinds[k]}</span>)}</p>
      {c.why && <Html as="p" className="changes__why" html={c.why} />}
      {notes && <p className="changes__most">{notes}</p>}
      <section>
        <h3 className="view__label"><span>{CHANGES.theirs}</span>{from.map((s) => <a key={s.passage.id} href={`#/${s.passage.id}`}>{s.name}</a>)}</h3>
        {!theirs ? <p className="changes__none" role="status">{CHANGES.loading}</p> : !d ? <p className="changes__none">{CHANGES.new}</p> : <>{drawn.map((s) => <Drawings key={s.passage.id} passage={s.passage} name={s.name} />)}<Html className="changes__text psg" html={d.theirs} /></>}
      </section>
      <section>
        <h3 className="view__label"><span>{CHANGES.ours}</span></h3>
        <Html className="changes__text psg" html={d?.ours ?? squared(seat.passage.html)} />
      </section>
    </div>
  );
}
