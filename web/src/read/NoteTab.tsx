// The Explanation tab: a moving picture, how to read a figure, explanations of quoted phrases, and questions with short answers.
import { useEffect, useLayoutEffect, useRef, useState } from "react";
import { CHANGES, PANE } from "../copy";
import { Model } from "../parts";
import { hold, showAnswer } from "../place";
import { reducedMotion } from "../theme";
import type { Note, Passage, Row, Source, Step } from "../types";
import type { Link, Reading } from "./content";
import { captions, Drawings } from "./Figure";
import { partsOf, pointAt } from "./guide";
import { Html } from "./Html";
import { defined } from "./mark";
import { bare, opening } from "./pieces";
import { termed } from "./terms";
import { short, type Seat } from "./paper";
import { barFoot } from "./useFollow";

const same = (a: Source, b: Source) => a.to === b.to && a.where === b.where;
/** The sources of a note in the order in which its points and answers cite them, each once. */
export function sourcesOf(n: Note): Source[] {
  const out: Source[] = [];
  for (const { source: s } of [...n.points, ...(n.rows ?? [])]) if (s && !out.some((x) => same(x, s))) out.push(s);
  return out;
}
type Cites = (s: Source) => { n: number; go(): void };
/** A sentence with its source number. The number stays on the line of the last word. */
const Said = ({ html, source, cites }: { html: string; source?: Source; cites: Cites }) => {
  const c = source && cites(source), cut = html.search(/\s[^\s<>]*$/);
  const cite = c && <sup className="cite-n"><button type="button" aria-label={PANE.source(c.n)} title={source!.title.replace(/<[^>]*>/g, "")} onClick={c.go}>{c.n}</button></sup>;
  return !c || cut < 0 ? <><Html as="span" html={html} />{cite}</> : <><Html as="span" html={html.slice(0, cut + 1)} /><span className="nb"><Html as="span" html={html.slice(cut + 1)} />{cite}</span></>;
};

/** In the authors’ text the guide works on the redrawing in the note. Bring its
    marks into the pane, leaving the original figure in its place on the page. */
function bringFigure(at: string, light: string[]): void {
  const body = document.getElementById("notes"), pane = body?.closest(".pane")?.getBoundingClientRect();
  if (!body || !pane || !light.length) return;
  const selector = `[data-figure="${at}"]`;
  const redrawn = body.querySelector(`.note__redrawn ${selector}`), drawing = redrawn ?? document.querySelector(`.paper ${selector}`);
  if (!drawing) return;
  const marks = [...drawing.querySelectorAll(partsOf(light))].map((x) => x.getBoundingClientRect()).filter((x) => x.width || x.height);
  // A press can arrive while the SVG is still loading, when its place is already reserved.
  if (!marks.length) marks.push(drawing.getBoundingClientRect());
  const top = Math.min(...marks.map((x) => x.top)), foot = Math.max(...marks.map((x) => x.bottom));
  const box = body.getBoundingClientRect();
  const high = (redrawn ? box.top : barFoot()) + 12;
  const low = (redrawn ? box.bottom : pane.left < 4 ? pane.top : window.innerHeight) - 12;
  const by = top < high ? top - high : foot > low ? Math.min(foot - low, top - high) : 0;
  if (by) (redrawn ? body : window).scrollBy({ top: by, behavior: reducedMotion() ? "instant" : "smooth" });
}
/** How to read a figure, step by step. A step that is pointed at lights its marks in the figure, and one that is pressed keeps them lit.
    A link in a step only goes to its place: the figure would otherwise move first, and the way back would lead to another height. */
function Guide({ steps, at, here }: { steps: Step[]; at: string; here: string }) {
  const [kept, keep] = useState<number>(), [over, setOver] = useState<number>(), on = over ?? kept, light = on === undefined ? undefined : steps[on].light;
  useEffect(() => { pointAt(light?.length ? { at, light } : undefined); return () => pointAt(undefined); }, [at, light]);
  useEffect(() => {
    if (kept === undefined) return;
    const key = (e: KeyboardEvent) => { if (e.key === "Escape" && !e.defaultPrevented && !document.querySelector("dialog[open]")) { e.preventDefault(); keep(undefined); } };
    window.addEventListener("keydown", key, true);
    return () => window.removeEventListener("keydown", key, true);
  }, [kept]);
  const press = (i: number) => {
    if (window.getSelection()?.isCollapsed === false) return;
    if (kept === i) { setOver(undefined); return keep(undefined); }
    keep(i); hold(here); bringFigure(at, steps[i].light);
  };
  return (
    <ol className="steps" onPointerLeave={() => setOver(undefined)}>
      {steps.map((s, i) => (
        <li key={s.text} className="step" data-on={on === i || undefined} onPointerEnter={(e) => { if (e.pointerType === "mouse") setOver(i); }} onClick={(e) => { if (!(e.target as Element).closest("a")) press(i); }}>
          <button type="button" className="step__n" aria-pressed={kept === i} aria-label={PANE.step(i + 1)}>{i + 1}</button>
          <Html as="p" html={s.text} />
        </li>
      ))}
    </ol>
  );
}

/** How the notes on a passage stood when a link in them was followed. The way back shows them so again. */
let left: { at: string; open: number[]; top: number } | undefined;
export const leave = (at: string, body: HTMLElement) => { left = { at, top: body.scrollTop, open: [...body.querySelectorAll(".ask__q")].flatMap((q, i) => (q.getAttribute("aria-expanded") === "true" ? [i] : [])) }; };
export const leftAt = (at: string) => (left?.at === at ? left : undefined);
export const forget = () => { left = undefined; };

const Out = () => <svg className="src__out" viewBox="0 0 10 10" aria-hidden="true"><path d="M2 8 8 2M3.4 2H8v4.6" fill="none" stroke="currentColor" strokeWidth="1.3" strokeLinecap="round" strokeLinejoin="round" /></svg>;

/** `at` is the passage of the funnel edition that the note is about, and `here` the lit one. `redrawn` is the figure of that edition, beside the authors' own. */
export function NoteTab({ note: n, at, here, redrawn, onLean, onLocate, selected, matches, addressedAnswer }: { matches?: number[]; onLocate(tie: string): void; selected?: string; addressedAnswer?: number; onLean(tie: string): void; note: Reading; at: string; here: string; redrawn?: { passage: Passage; name: string } }) {
  // Where the notes leave more than a quarter of the pane empty, one answer is open from the start: the questions are tried in turn, and
  // the first answer that fits whole stays. `tried` counts them, and `last` is the one that was just opened.
  const rows = n.rows ?? [], [{ open, tried, last }, set] = useState<{ open: number[]; tried: number; last?: number }>(() => {
    const was = leftAt(here);
    return { open: was?.open ?? [], tried: was || addressedAnswer !== undefined ? rows.length : 0 };
  });
  const expanded = addressedAnswer === undefined || open.includes(addressedAnswer) ? open : [...open, addressedAnswer];
  const root = useRef<HTMLDivElement>(null), all = rows.length, sources = sourcesOf(n), [lit, setLit] = useState<number>();
  useLayoutEffect(() => {
    if (addressedAnswer !== undefined) return;
    const room = root.current!.parentElement!.clientHeight, high = root.current!.offsetHeight;
    if (last !== undefined && high > room) set({ open: open.filter((i) => i !== last), tried });
    else if (tried < all && !open.length && high < room * 0.75) set({ open: [tried], tried: tried + 1, last: tried });
    else if (tried < all || last !== undefined) set({ open, tried: all });
  }, [open, tried, last, all, addressedAnswer]);
  const see = (el: Element | null | undefined, answer = false) => {
    const body = root.current?.parentElement;
    if (!el || !body) return;
    const a = el.getBoundingClientRect(), b = body.getBoundingClientRect(), over = a.bottom - b.bottom + 8;
    const top = a.top - b.top - 4;
    const by = answer && top < 0 ? top : over > 0 ? Math.min(over, top) : 0;
    if (by) body.scrollBy({ top: by, behavior: reducedMotion() ? "instant" : "smooth" });
  };
  useLayoutEffect(() => {
    if (addressedAnswer === undefined || leftAt(here)?.open.includes(addressedAnswer)) return;
    const frame = requestAnimationFrame(() => see(root.current?.querySelector(`[data-answer="${addressedAnswer}"]`), true));
    return () => cancelAnimationFrame(frame);
  }, [addressedAnswer, here]);
  /** Other answers stay open locally when another answer gets the address. */
  const press = (i: number) => {
    const opens = !expanded.includes(i);
    set({ open: opens ? [...expanded, i] : expanded.filter((x) => x !== i), tried: all });
    if (opens) showAnswer(here, `${at}~${i}`);
    else if (i === addressedAnswer) showAnswer(here);
  };
  const cites: Cites = (s) => { const i = sources.findIndex((x) => same(x, s)); return { n: i + 1, go: () => { hold(here); setLit(i); requestAnimationFrame(() => see(root.current?.querySelector(`[data-src="${i + 1}"]`))); } }; };
  /** A term is marked once in the whole note. */
  const seen = new Set<string>();
  const answer = (r: Row) => <div className="ask__a"><p><Said html={termed(defined(r.html, n.symbols, here), at, seen)} source={r.source} cites={cites} /></p></div>;
  return (
    <div className="view note" ref={root}>
      {n.scene && <div className="note__scene"><Model key={n.scene} scene={n.scene} /></div>}
      {redrawn && <figure className="note__redrawn"><figcaption className="view__label">{PANE.redrawn}</figcaption><Drawings passage={redrawn.passage} at={at} name={redrawn.name} /></figure>}
      {!!n.guide?.length && <Guide steps={n.guide} at={at} here={here} />}
      {!!n.points.length && <ul className="bullets" data-one={n.points.length === 1 || undefined}>
        {n.points.map((p) => {
          const { tie } = p;
          return <li key={tie} data-note={tie}>
            {p.funnelAt && <span className="view__label note__edition">{CHANGES.ours}</span>}
            {p.words && !/<a\b/.test(p.lead) ?
              /* A span and not a button, which would be a box of its own: a long heading runs on like the words after it. */
              <span role="button" tabIndex={0} className="note__locate" title="Show these words in the passage" aria-pressed={selected === tie} onClick={() => onLocate(tie)} onKeyDown={(e) => { if (e.key === "Enter" || e.key === " ") { e.preventDefault(); onLocate(tie); } }}>
                <Html as="b" html={p.lead} />
              </span> : <Html as="b" html={p.lead} />} <Said html={termed(defined(p.text, n.symbols, here), at, seen)} source={p.source} cites={cites} />
            {p.lean && <> <button type="button" className="note__lean" aria-label={`Read ${p.lean.name} in Lean`} onClick={() => onLean(tie)}>Lean</button></>}
          </li>;
        })}
      </ul>}
      {all > 0 && (
        <div className="asks">
          {rows.map((r, i) => (
            <div key={r.q} className="ask" data-answer={i} data-open={expanded.includes(i) || undefined}>
              <button type="button" className="ask__q" aria-expanded={expanded.includes(i)} onClick={() => press(i)}><span className="ask__mark" aria-hidden="true" /><Html as="span" className="ask__text" html={r.q} /></button>
              {expanded.includes(i) && answer(r)}
            </div>
          ))}
        </div>
      )}
      {!!n.symbols?.length && (
        <section className="note__symbols">
          <h3 className="view__label">Definitions</h3>
          <ul className="places">{n.symbols.map((s, i) => {
            const says = <><Html as="span" html={s.symbolHtml} /><Html as="span" html={bare(s.meaning)} /></>;
            // A symbol that this passage defines leads nowhere else.
            return <li key={i} data-match={matches?.includes(i) || undefined}>{s.id === here ? <p>{says}</p> : <a href={`#/${s.id}`}>{says}</a>}</li>;
          })}</ul>
        </section>
      )}
      {sources.length > 0 && (
        <section className="sources">
          <h3 className="view__label">{PANE.sources}</h3>
          <ol className="src">
            {sources.map((s, i) => (
              <li key={s.to + (s.where ?? "")} data-src={i + 1} data-lit={lit === i || undefined}>
                <span className="src__n">{i + 1}</span>
                <p><a href={s.to} {...(s.to.startsWith("#") ? {} : { target: "_blank", rel: "noopener" })}><Html as="span" html={s.title} />{!s.to.startsWith("#") && <Out />}</a> <span className="src__who"><Html as="span" html={[s.who, s.where].filter(Boolean).join(", ")} /></span></p>
              </li>
            ))}
          </ol>
        </section>
      )}
    </div>
  );
}

/** What stands in the pane for a passage without a note, such as a reference: the places that it names, and those that name it. */
export function Places({ seat, link, all }: { seat: Seat; link?: Link; all: Map<string, Seat> }) {
  const group = (name: string, ids: string[]) => ids.length > 0 && (
    <section>
      <Html as="h3" className="view__label" html={name} />
      <ul className="places">{ids.map((id) => { const { name, passage: p } = all.get(id)!; return <li key={id}><a href={`#/${id}`}><b>{name}</b><Html as="span" html={p.kind === "statement" && p.name && !p.name.includes("cites") ? bare(p.name) : opening(bare(p.kind === "figure" ? captions(p).all : p.html))} /></a></li>; })}</ul>
    </section>
  );
  const ref = seat.passage.kind === "ref", to = link?.to ?? [], from = link?.from ?? [], chapter = seat.section.id.split(".")[0];
  // The statements and figures of the same part of the paper, or of the whole section where that part has none.
  const stated = (part: string) => [...all.values()].filter((s) => (s.passage.kind === "statement" || s.passage.kind === "figure") && s.passage.id !== seat.passage.id && s.section.id.split(".")[0] === part), others = stated(chapter), here = others.filter((s) => s.section === seat.section), near = here.length ? here : others.length ? others : [...all.values()].filter((s) => s.section.id === seat.section.id && s !== seat);
  return (
    <div className="view note">
      {group(PANE.to, to)}{ref && !from.length ? <p className="changes__none">{PANE.uncited}</p> : group(ref ? PANE.cited : PANE.from, from)}
      {!ref && to.length + from.length < 4 && group(others.length ? PANE.near(here.length ? seat.section.number! : chapter) : PANE.beside(short(seat.section)), near.map((s) => s.passage.id).filter((x) => !to.includes(x) && !from.includes(x)).slice(0, 8))}
      {/* The abstract is alone in its section. */}
      {!ref && !to.length && !from.length && !near.length && group(PANE.near("1"), stated("1").map((s) => s.passage.id).slice(0, 8))}
    </div>
  );
}
