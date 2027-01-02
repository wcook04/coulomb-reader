// The Detailed version tab: the passages of the detailed text in which the steps of this passage are carried out.
import { useEffect, useLayoutEffect, useMemo, useRef, useState } from "react";
import { FULL } from "../copy";
import type { FullPart, Passage } from "../types";
import { captions, Drawings } from "./Figure";
import { headed } from "./headed";
import { Html } from "./Html";

const asked = new Map<string, Promise<FullPart>>();
/** Section 3 of the detailed version holds the passages 3.2-4 and 3.5-1, and 0 the title page. It is loaded when the tab first needs it. */
const partOf = (id: string) => (/^\d+/.exec(id)?.[0] ?? "0");
const load = (n: string) => {
  if (!asked.has(n)) asked.set(n, fetch(`${import.meta.env.BASE_URL}data/full/${n}.json`).then((r) => { if (!r.ok) throw new Error(`${r.status} full/${n}.json`); return r.json() as Promise<FullPart>; }).catch((e: unknown) => { asked.delete(n); throw e; }));
  return asked.get(n)!;
};

/** The words of a passage that name a step, and the passage of the detailed version that carries it out. */
export interface Step { from: string; html: string }
export const stepsIn = (html: string): Step[] => [...html.matchAll(/<a class="full" href="[^"]*[;?&]f=([^"&]+)"[^>]*>(.*?)<\/a>/gs)].map((m) => ({ from: m[1], html: m[2] }));

/** `from`: the passage at which the pressed words of the text are carried out. The tab opens there and marks it. Above it stand these words, and a press on them shows their place in the text. */
export function FullTab({ ids, from, steps, onStep }: { ids: string[]; from?: string; steps: Step[]; onStep: (from: string, nth: number) => void }) {
  const box = useRef<HTMLDivElement>(null), [parts, set] = useState<Record<string, FullPart>>({}), [failed, fail] = useState(false), need = useMemo(() => [...new Set(ids.map(partOf))], [ids]);
  useEffect(() => {
    let on = true;
    Promise.all(need.map(async (n) => [n, await load(n)] as const)).then((all) => on && set(Object.fromEntries(all)), () => on && fail(true));
    return () => { on = false; };
  }, [need]);
  const all = need.every((n) => parts[n]) ? ids.flatMap((id): Passage[] => { const p = parts[partOf(id)][id]; return p ? [{ ...p, id }] : []; }) : undefined;
  const ready = !!all;
  useLayoutEffect(() => {
    const el = from && ready ? box.current?.querySelector<HTMLElement>(`[data-full="${from}"]`) : undefined, pane = el?.closest<HTMLElement>(".pane__body");
    if (el && pane) pane.scrollTop += el.getBoundingClientRect().top - pane.getBoundingClientRect().top - parseFloat(getComputedStyle(pane).paddingTop);
  }, [from, ready]);
  if (!all) return <div className="view full"><p className="changes__none" role="status">{failed ? FULL.failed : FULL.loading}</p></div>;
  const proof = (i: number, x: Passage) => all[i]?.kind === "proof" && all[i].proves === x.proves, page = all.find((p) => p.page)?.page;
  return (
    <div ref={box} className="view full">
      {all.map((p, i) => <div key={p.id} className="full__one" data-full={p.id} data-lit={(p.id === from && all.length > 1) || undefined}>
        {steps.filter((s) => s.from === p.id).map((s, n) => <button key={n} type="button" className="full__step" title={FULL.words} onClick={() => onStep(s.from, n)} dangerouslySetInnerHTML={{ __html: s.html }} />)}
        {p.kind === "figure"
        ? <figure className="full__fig"><Drawings passage={p} name={`Figure ${p.n ?? ""}`.trim()} /><Html as="figcaption" html={`<b>${p.n ? `Figure ${p.n}.` : ""}</b> ${captions(p).all}`} /></figure>
        : <Html className={`full__psg psg psg--${p.kind}`} html={headed(p, p.html, p.kind === "proof" ? { first: !proof(i - 1, p), last: false } : undefined)} />}</div>)}
      {page && <p className="full__pdf"><a href={`${import.meta.env.BASE_URL}full.pdf#page=${page}`} target="_blank" rel="noopener">{FULL.pdf(page)}</a></p>}
    </div>
  );
}
