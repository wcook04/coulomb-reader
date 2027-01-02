import { useEffect, useMemo, useRef, useState } from "react";
import { READ, SHELL, SITE_NAME, VERSIONS } from "./copy";
import { goTo, marksOn, setMarks, usePlace } from "./place";
import { destination } from "./read/content";
import { Glossary, openGlossary } from "./read/Glossary";
import { seats, usePapers } from "./read/paper";
import { Read, type Turn } from "./read/Read";
import { spotNow } from "./read/spot";
import { Tip } from "./read/Tip";
import { TopBar } from "./TopBar";
import { Tour } from "./tour/Tour";
import { tour, useTour } from "./tourState";
import type { Version } from "./types";

export function App() {
  const v = usePlace().v ?? "funnel", { papers, failed } = usePapers(v), paper = papers[v], turn = useRef<Turn>(null), [wanted, want] = useState<Version>();
  // The switch can be pressed before the other text has arrived. The page turns when it has.
  // The turn draws the page at once, which React does not do inside an effect, so it waits for the end of this one.
  useEffect(() => { if (!wanted || (!papers[wanted] && !failed[wanted])) return; want(undefined); if (papers[wanted]) queueMicrotask(() => turn.current?.(wanted)); }, [wanted, papers, failed]);
  useEffect(() => { document.title = v === "funnel" ? SITE_NAME : `${SITE_NAME}: ${VERSIONS[v].toLowerCase()}`; }, [v]);
  const onTurn = (x: Version) => (papers[x] ? turn.current?.(x) : want(x));
  const touring = useTour().running;
  useEffect(() => {
    const key = (e: KeyboardEvent) => {
      if (e.defaultPrevented || e.metaKey || e.ctrlKey || e.altKey || document.querySelector("dialog[open]") || (e.target instanceof Element && e.target.closest("input, textarea, [role='menu']"))) return;
      const does = { "?": tour.start, e: () => onTurn(v === "funnel" ? "original" : "funnel"), c: () => setMarks(!marksOn()), g: () => openGlossary() }[e.key];
      if (does) { e.preventDefault(); does(); }
    };
    window.addEventListener("keydown", key);
    return () => window.removeEventListener("keydown", key);
  });
  const all = useMemo(() => ({ funnel: papers.funnel && seats(papers.funnel), original: papers.original && seats(papers.original) }), [papers]);
  return (
    <div className="app">
      <a className="skip-link" href="#main" onClick={(e) => { e.preventDefault(); document.getElementById("main")?.focus({ preventScroll: true }); }}>{SHELL.skip}</a>
      <TopBar paper={paper} v={v} wanted={wanted} failed={failed} onTurn={onTurn} />
      <main id="main" tabIndex={-1}>
        {paper ? <Read papers={papers} paper={paper} turn={turn} /> : <p className="app-state" role="status">{failed[v] ? READ.failed : READ.loading}</p>}
      </main>
      {paper && <Tip v={v} seats={all} />}
      {paper && <Glossary name={(id) => all.funnel?.get(id)?.name} onGo={(id) => { const to = destination(id, v); goTo(to.at, "", spotNow(document.querySelector<HTMLElement>(".paper")!), to.v); }} />}
      {touring && paper && <Tour />}
    </div>
  );
}
