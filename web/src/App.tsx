import { useEffect, useRef, useState } from "react";
import { READ, SHELL, SITE_NAME, VERSIONS } from "./copy";
import { usePlace } from "./place";
import { usePapers } from "./read/paper";
import { Read, type Turn } from "./read/Read";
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
  const touring = useTour().running;
  useEffect(() => {
    const key = (e: KeyboardEvent) => { if (e.key === "?" && !e.defaultPrevented && !e.metaKey && !e.ctrlKey && !e.altKey && !document.querySelector("dialog[open]")) { e.preventDefault(); tour.start(); } };
    window.addEventListener("keydown", key);
    return () => window.removeEventListener("keydown", key);
  }, []);
  return (
    <div className="app">
      <a className="skip-link" href="#main" onClick={(e) => { e.preventDefault(); document.getElementById("main")?.focus({ preventScroll: true }); }}>{SHELL.skip}</a>
      <TopBar paper={paper} v={v} wanted={wanted} failed={failed} onTurn={(x) => (papers[x] ? turn.current?.(x) : want(x))} />
      <main id="main" tabIndex={-1}>
        {paper ? <Read papers={papers} paper={paper} turn={turn} /> : <p className="app-state" role="status">{failed[v] ? READ.failed : READ.loading}</p>}
      </main>
      {touring && paper && <Tour />}
    </div>
  );
}
