// One line across the top: Will Cook's plait and name, the site's mark and name, the switch between the two texts, the section in sight,
// and the links to the PDF and to arXiv.
import { useEffect, useLayoutEffect, useRef, useState } from "react";
import { ADDRESS, CHANGES, EDITOR, GLOSSARY, READ, SHELL, SITE_NAME, SWITCH, TOUR, VERSIONS } from "./copy";
import { address, goTo, setMarks, useMarks, usePlace } from "./place";
import type { Kind } from "./read/changed";
import { openGlossary } from "./read/Glossary";
import { useNotice } from "./read/notice";
import { listed } from "./read/Contents";
import { short } from "./read/paper";
import { Html } from "./read/Html";
import { bare } from "./read/pieces";
import { spotNow } from "./read/spot";
import { litNow, sectionsOf } from "./read/useFollow";
import { SiteMark } from "./SiteMark";
import { setScheme, useScheme } from "./theme";
import { warmTour } from "./tour/preload";
import { tour, useTour } from "./tourState";
import type { Paper, Section, Version } from "./types";

const FILES = (v: Version): [words: string, to: string][] => [[READ.pdf, v === "funnel" ? `${import.meta.env.BASE_URL}funnel.pdf` : ADDRESS.arxivPdf], [READ.arxiv, ADDRESS.arxiv]];

/** Goes to a section from the bar. */
const leave = (at: string, now: Section) => goTo(at, short(now), spotNow(document.querySelector<HTMLElement>(".paper")!));

/** The section that the reader is in, once the title has scrolled away: that of the lit passage, or of the reading line while that passage is out of the window. */
function useSection(paper?: Paper): Section | undefined {
  const [id, set] = useState<string>();
  useEffect(() => {
    if (!paper) return;
    let asked = 0;
    const look = () => {
      asked = 0;
      const line = window.innerHeight * 0.3, title = document.getElementById("top");
      let now: string | undefined;
      if (title && title.getBoundingClientRect().bottom < 60) for (const el of sectionsOf(document.getElementsByClassName("paper")[0])) if (el.getBoundingClientRect().top <= line || !now) now = el.dataset.section;
      if (window.innerHeight + window.scrollY >= document.documentElement.scrollHeight - 4 && now) now = paper.sections.at(-1)!.id;
      const lit = litNow(), at = lit?.getBoundingClientRect();
      if (now && at && at.bottom > 60 && at.top < window.innerHeight) now = lit!.closest<HTMLElement>("[data-section]")?.dataset.section ?? now;
      set(now);
    };
    const ask = () => { asked ||= requestAnimationFrame(look); };
    look();
    const seen = new MutationObserver(ask); seen.observe(document.body, { subtree: true, attributeFilter: ["data-lit"] });
    window.addEventListener("scroll", ask, { passive: true }); window.addEventListener("resize", ask);
    return () => { cancelAnimationFrame(asked); seen.disconnect(); window.removeEventListener("scroll", ask); window.removeEventListener("resize", ask); };
  }, [paper]);
  return paper?.sections.find((s) => s.id === id);
}

function Sections({ paper, now, title }: { paper: Paper; now: Section; /** The title is in sight. */ title: boolean }) {
  const marked = useMarks(), [open, setOpen] = useState(false), button = useRef<HTMLButtonElement>(null), menu = useRef<HTMLDivElement>(null);
  // The list opens with the present section in sight. Only the list scrolls for it.
  useLayoutEffect(() => {
    const list = menu.current, at = open && list?.querySelector<HTMLElement>("[aria-current]");
    if (!list || !at) return;
    list.scrollTop = at.offsetTop - (list.clientHeight - at.offsetHeight) / 2;
    at.focus({ preventScroll: true });
  }, [open]);
  useEffect(() => {
    if (!open) return;
    const outside = (e: globalThis.PointerEvent) => { if (!menu.current?.contains(e.target as Node) && !button.current?.contains(e.target as Node)) setOpen(false); };
    const key = (e: KeyboardEvent) => {
      const items = [...menu.current!.querySelectorAll<HTMLElement>("a, button")].filter((a) => a.offsetParent), i = items.indexOf(document.activeElement as HTMLElement);
      if (e.key === "Escape") { setOpen(false); button.current?.focus({ preventScroll: true }); }
      else if (e.key === "ArrowDown") items[(i + 1) % items.length].focus();
      else if (e.key === "ArrowUp") items[(i - 1 + items.length) % items.length].focus();
      else if (e.key === "Tab") return setOpen(false);
      else return;
      e.preventDefault(); e.stopPropagation();
    };
    document.addEventListener("pointerdown", outside); window.addEventListener("keydown", key, true);
    return () => { document.removeEventListener("pointerdown", outside); window.removeEventListener("keydown", key, true); };
  }, [open]);
  const go = (s: Section) => (e: React.MouseEvent) => { e.preventDefault(); setOpen(false); leave(s.id, now); };
  return (
    <div className="where">
      <button ref={button} type="button" className="where__now" data-n={title ? undefined : now.number} aria-haspopup="menu" aria-expanded={open} aria-label={title ? READ.sections : `${READ.sections}: ${short(now)}`} onClick={() => setOpen(!open)}>
        <span>{title ? READ.sections : now.number ? short(now) : <Html as="span" html={bare(now.title)} />}</span>
        <svg viewBox="0 0 12 12" className="where__arrow" aria-hidden="true"><path d="M2.5 4.5 6 8l3.5-3.5" fill="none" stroke="currentColor" strokeWidth="1.5" strokeLinecap="round" strokeLinejoin="round" /></svg>
      </button>
      {open && (
        <div ref={menu} className="where__list" role="menu" aria-label={READ.sections}>
          {listed(paper.sections, now).map((s) => <a key={s.id} role="menuitem" href={address({ v: paper.version, at: s.id })} data-level={s.level} aria-current={s.id === now.id ? "location" : undefined} onClick={go(s)}><i>{s.number}</i><Html as="span" html={s.id === "abstract" ? READ.title : bare(s.title)} /></a>)}
          <div className="where__files"><button type="button" role="menuitem" onClick={() => { setOpen(false); openGlossary(); }}>{GLOSSARY.title}</button><button type="button" role="menuitem" onClick={() => { setOpen(false); setMarks(!marked); }}>{marked ? CHANGES.hide : CHANGES.show}</button>{FILES(paper.version).map(([words, to]) => <a key={to} role="menuitem" href={to}><i /><span>{words}</span></a>)}</div>
        </div>
      )}
    </div>
  );
}

/** Authors’ paper | Funnel edition. `wanted` is a text that has been asked for and is on its way. */
function Switch({ v, wanted, failed, onTurn }: { v: Version; wanted?: Version; failed: Partial<Record<Version, boolean>>; onTurn(v: Version): void }) {
  return (
    <div className="versions" role="group" aria-label={SWITCH.label} data-v={v}>
      {(["original", "funnel"] as const).map((x) => (
        <button key={x} type="button" className="versions__one" data-v={x} aria-label={VERSIONS[x]} aria-pressed={x === v} aria-busy={x === wanted || undefined} aria-keyshortcuts={x === v ? undefined : "E"} disabled={failed[x]}
          title={failed[x] ? SWITCH.failed : x === v ? undefined : SWITCH.tip[x]} onClick={() => { if (x !== v) onTurn(x); }}>
          <span className="versions__long" data-words={VERSIONS[x]}>{VERSIONS[x]}</span><span className="versions__short" data-words={SWITCH.short[x]}>{SWITCH.short[x]}</span>
        </button>
      ))}
    </div>
  );
}
const KEY: Record<Version, Kind[]> = { funnel: ["added", "reworded", "corrected"], original: ["reworded", "corrected", "dropped"] };
/** The button that marks the changes, and what their colours mean. For a few seconds after a turn to a text without the passage a sentence says so here. */
function Marks({ v }: { v: Version }) {
  const on = useMarks(), notice = useNotice();
  return (
    <>
      <button type="button" className="marks" role="switch" aria-checked={on} aria-keyshortcuts="C" title={CHANGES.tip} onClick={() => setMarks(!on)}><i aria-hidden="true" /><span>{CHANGES.show}</span></button>
      <p className="topbar__notice" role="status">{notice}</p>
      {on && !notice && <ul className="marks__key" aria-label={CHANGES.key}>{KEY[v].map((k) => <li key={k}><i className="swatch" data-kind={k} aria-hidden="true" />{k === "dropped" ? CHANGES.only : CHANGES.kind[k]}</li>)}</ul>}
    </>
  );
}

export function TopBar({ paper, v, wanted, failed, onTurn }: { paper?: Paper; v: Version; wanted?: Version; failed: Partial<Record<Version, boolean>>; onTurn(v: Version): void }) {
  const scheme = useScheme(), now = useSection(paper), taken = useTour().done;
  const place = usePlace(), left = (window.history.state as { from?: string } | null)?.from, [passed, setPassed] = useState(false);
  // The way back is there until the reader has read on for more than a window.
  useEffect(() => {
    setPassed(false);
    if (left === undefined) return;
    // On a turn between editions the sheet, fonts and figures can settle several
    // screens away. Count the distance only from the reader's first input there.
    let start: number | undefined;
    const begin = () => { start ??= window.scrollY; };
    const look = () => { if (start !== undefined && Math.abs(window.scrollY - start) > window.innerHeight * 1.2) setPassed(true); };
    const inputs = ["pointerdown", "touchstart", "wheel", "keydown"];
    for (const event of inputs) window.addEventListener(event, begin, { capture: true, passive: true });
    window.addEventListener("scroll", look, { passive: true });
    return () => {
      for (const event of inputs) window.removeEventListener(event, begin, { capture: true });
      window.removeEventListener("scroll", look);
    };
  }, [place, left]);
  const from = passed ? undefined : left;
  // Escape goes back too, unless the list of sections is open and takes it.
  useEffect(() => {
    if (from === undefined) return;
    const key = (e: KeyboardEvent) => { if (e.key === "Escape" && !e.defaultPrevented && !document.querySelector(".where__list")) { e.preventDefault(); window.history.back(); } };
    window.addEventListener("keydown", key);
    return () => window.removeEventListener("keydown", key);
  }, [from]);
  const base = import.meta.env.BASE_URL;
  return (
    <header className="topbar" data-back={from !== undefined ? "" : undefined}>
      {/* First in the order of the keyboard. It stands after the section. */}
      {from !== undefined && <button type="button" className="topbar__back" title={READ.back(from)} aria-keyshortcuts="Escape" onClick={() => window.history.back()}><svg viewBox="0 0 16 16" aria-hidden="true"><path d="M13 8H3.5M7.5 3.8 3.3 8l4.2 4.2" fill="none" stroke="currentColor" strokeWidth="1.5" strokeLinecap="round" strokeLinejoin="round" /></svg><span>{READ.back(from)}</span></button>}
      <span className="fam-lockup">
        <a className="fam-lockup__home topbar__owner" href={ADDRESS.home} rel="author" aria-label={SHELL.home} title={SHELL.homeSays}>
          <img src={`${base}plectis.svg`} alt="" width={24} height={24} />
          <span className="fam-lockup__owner" translate="no">{EDITOR}</span>
        </a>
        <span className="fam-lockup__rule topbar__rule" aria-hidden="true" />
        <a className="fam-lockup__site topbar__mark" href="#/" translate="no" aria-label={SITE_NAME} title={SITE_NAME} onClick={(e) => { if (e.metaKey || e.ctrlKey || e.shiftKey || !now) return; e.preventDefault(); leave("abstract", now); }}>
          <SiteMark />
          <span className="fam-lockup__name topbar__name">{SITE_NAME}</span>
        </a>
      </span>
      <Switch v={v} wanted={wanted} failed={failed} onTurn={onTurn} />
      <Marks v={v} />
      {paper && <Sections paper={paper} now={now ?? paper.sections[0]} title={!now} />}
      <nav className="topbar__views" aria-label={READ.files}>
        <button type="button" className="topbar__view topbar__book" aria-haspopup="dialog" aria-keyshortcuts="G" title={GLOSSARY.open} onClick={() => openGlossary()}>{GLOSSARY.title}</button>
        {FILES(v).map(([words, to]) => <a key={to} className="topbar__view" data-file={words.toLowerCase()} href={to}>{words}</a>)}
        {/* Until this browser has been through the tour its button has a gold edge. Afterwards it is one quiet mark. */}
        <button type="button" className="control control--plain topbar__tour" data-new={taken ? undefined : ""} onClick={tour.start} onPointerEnter={warmTour} onFocus={warmTour} aria-label={TOUR.open} title={TOUR.open} aria-keyshortcuts="?">
          <svg viewBox="0 0 16 16" aria-hidden="true">
            <g fill="none" stroke="currentColor" strokeWidth="1.35" strokeLinecap="round" strokeLinejoin="round">
              <circle cx="8" cy="8" r="6.6" />
              <path d="M6.2 6.4a1.85 1.85 0 1 1 2.75 1.6c-.6.36-.95.72-.95 1.35" />
            </g>
            <circle cx="8" cy="11.45" r="0.8" fill="currentColor" />
          </svg>
        </button>
        <button type="button" className="control control--plain topbar__scheme" onClick={() => setScheme(scheme === "dark" ? "light" : "dark")} aria-label={scheme === "dark" ? SHELL.toLight : SHELL.toDark} title={scheme === "dark" ? SHELL.light : SHELL.dark}>
          <svg viewBox="0 0 16 16" aria-hidden="true">
            {scheme === "dark" ? (
              <g fill="none" stroke="currentColor" strokeWidth="1.4" strokeLinecap="round">
                <circle cx="8" cy="8" r="3" />
                <path d="M8 1.5v1.6M8 12.9v1.6M1.5 8h1.6M12.9 8h1.6M3.4 3.4l1.1 1.1M11.5 11.5l1.1 1.1M3.4 12.6l1.1-1.1M11.5 4.5l1.1-1.1" />
              </g>
            ) : (
              <path d="M13 9.6A5.6 5.6 0 0 1 6.4 3a5.6 5.6 0 1 0 6.6 6.6z" fill="none" stroke="currentColor" strokeWidth="1.4" strokeLinejoin="round" />
            )}
          </svg>
        </button>
      </nav>
    </header>
  );
}
