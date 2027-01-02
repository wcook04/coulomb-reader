// A figure: its drawings, with the letters of the panels, and its caption. A drawing of the funnel edition is set into the page itself,
// so that its marks take their colours from the theme and a guide can light them. The authors' line drawings also follow the theme. Their
// pictures stand on a sheet of paper.
import { memo, useEffect, useId, useMemo, useRef, useState, type CSSProperties } from "react";
import drawings from "virtual:drawings";
import { READ } from "../copy";
import type { Passage } from "../types";
import { Html } from "./Html";
import { Follow } from "./Follow";
import { bare } from "./pieces";

const files = new Map<string, Promise<string>>();
const load = (file: string) => { if (!files.has(file)) files.set(file, fetch(`${import.meta.env.BASE_URL}figures/${file}`).then((r) => (r.ok ? r.text() : Promise.reject(new Error(`${r.status} ${file}`)))).catch((e: unknown) => { files.delete(file); throw e; })); return files.get(file)!; };
/** Names inside a drawing, such as those of its letters, are used again in the next one, so each drawing gets its own. */
const own = (svg: string, key: string) => svg.slice(Math.max(0, svg.indexOf("<svg"))).replace(/\bid="/g, `id="${key}`).replace(/href="#/g, `href="#${key}`).replace(/url\(#/g, `url(#${key}`).replace(/<svg\b/, '<svg aria-hidden="true" focusable="false"');
const find = (name: string) => drawings[name] ?? drawings[name.replace(/\.(svg|png)$/, "")] ?? Object.entries(drawings).find(([k]) => k.split("/").at(-1) === name.replace(/\.(svg|png)$/, ""))?.[1];

function Drawing({ name, says, follow }: { name: string; says: string; /** Show the point that moves through its panels. */ follow?: boolean }) {
  const box = useRef<HTMLDivElement>(null), d = find(name), key = `d${useId().replace(/\W/g, "")}-`, [svg, set] = useState<string>(), [failed, fail] = useState(false), is = d?.file.endsWith(".svg");
  useEffect(() => { let on = true; if (d && is) load(d.file).then((x) => on && set(own(x, key)), () => on && fail(true)); return () => { on = false; }; }, [d, is, key]);
  if (!d || failed) return <p className="drawing__none">{READ.noDrawing}</p>;
  // Letters in a drawing are 10 of its units high, and are shown at the size of the caption. The authors' drawings are pixels.
  const wide = is ? `${(d.w / 10).toFixed(2)}em` : `${Math.min(d.w / 26, 38).toFixed(2)}em`;
  return (
    <>
    <div ref={box} className="drawing" data-live={(follow && d.live) || undefined} role="img" aria-label={d.alt ?? says} data-sheet={!is || (svg && !/class="[fs]-|currentColor/.test(svg)) || undefined} data-waiting={(is && !svg) || undefined} style={{ width: wide, aspectRatio: `${d.w} / ${d.h}`, "--own": wide, "--ratio": d.w / d.h } as CSSProperties}>
      {is ? svg && <div className="drawing__svg" dangerouslySetInnerHTML={{ __html: svg }} /> : <img src={`${import.meta.env.BASE_URL}figures/${d.file}`} alt="" width={d.w} height={d.h} loading="lazy" onError={() => fail(true)} />}
    </div>
    {follow && d.live && svg && <Follow name={name} on={box} />}
    </>
  );
}

/** The caption of a figure, and those of its panels in their order. Each panel has its own under the drawing. */
export function captions(p: Passage): { all: string; each: string[] } {
  const each: string[] = [], open = '<span class="panel">';
  let all = "", i = 0;
  for (let j = p.html.indexOf(open); j >= 0; j = p.html.indexOf(open, i)) {
    all += p.html.slice(i, j);
    let depth = 1, k = j + open.length;
    const tag = /<(\/?)span\b[^>]*>/g;
    tag.lastIndex = k;
    for (let m = tag.exec(p.html); m && depth; m = depth ? tag.exec(p.html) : null) { depth += m[1] ? -1 : 1; k = m.index; i = tag.lastIndex; }
    each.push(p.html.slice(j + open.length, k));
  }
  all += p.html.slice(i);
  return each.length === (p.drawings ?? []).length ? { all: all.trim(), each } : { all: p.html, each: [] };
}

/** The drawings of a figure. `at` is the passage of the funnel edition whose guide lights them. `margin` puts the button that
    enlarges them beside the figure, in the margin of the text. */
export const Drawings = memo(function Drawings({ passage: p, panels, at, name, margin }: { passage: Passage; panels?: string[]; at?: string; name: string; margin?: boolean }) {
  const box = useRef<HTMLDivElement>(null), dialog = useRef<HTMLDialogElement>(null), [small, setSmall] = useState(false), [large, setLarge] = useState(false), all = p.drawings ?? [], { each, all: caption } = useMemo(() => captions(p), [p]);
  // A figure of the text can always be enlarged. Elsewhere, and on a phone, the button stands where a drawing has had to shrink until its
  // letters are hard to read.
  useEffect(() => {
    const el = box.current!, look = () => setSmall([...el.querySelectorAll<HTMLElement>(".drawing")].some((x) => x.offsetWidth < parseFloat(x.style.width) * parseFloat(getComputedStyle(x).fontSize) * 0.8)), sizes = new ResizeObserver(look);
    sizes.observe(el); return () => sizes.disconnect();
  }, []);
  useEffect(() => { if (large) dialog.current?.showModal(); }, [large]);
  // The enlarged figure is modal. Its captions show the authors’ words without
  // duplicating the controls that open the reading pane behind the dialog.
  const list = (labels: string[], follow?: boolean) => all.map((d, i) => (
    <div key={d.name} className="plate"><Drawing name={d.name} says={READ.drawing(d.letter ? `${name} (${d.letter})` : name)} follow={follow} />{labels[i] ? <Html as="p" className="plate__letter" html={labels[i]} /> : d.letter && <p className="plate__letter">({d.letter})</p>}</div>
  ));
  return (
    <>
      <div ref={box} className="drawings" data-figure={at}>{list(panels ?? each, margin && !large)}</div>
      {(small || margin) && (
        <button type="button" className="enlarge" data-margin={margin || undefined} data-small={small || undefined} title={margin ? READ.enlarge : undefined} onClick={(e) => { e.stopPropagation(); setLarge(true); }}>
          <svg width="15" height="15" viewBox="0 0 16 16" aria-hidden="true"><path d="M9.5 2.5h4v4M13.2 2.8 9 7M6.5 13.5h-4v-4M2.8 13.2 7 9" fill="none" stroke="currentColor" strokeWidth="1.5" strokeLinecap="round" strokeLinejoin="round" /></svg>
          <span>{READ.enlarge}</span>
        </button>
      )}
      {large && (
        <dialog ref={dialog} className="large" aria-label={name} onClose={() => setLarge(false)} onKeyDown={(e) => { if (e.key === "Escape") e.stopPropagation(); }} onClick={(e) => { e.stopPropagation(); if (e.target === dialog.current) dialog.current?.close(); }}>
          <div className="large__top"><b>{name}</b><button type="button" className="control" autoFocus onClick={() => dialog.current?.close()}>{READ.shut}</button></div>
          <div className="large__body">
            <div className="drawings" data-figure={at} data-one={all.length === 1 || undefined}>{list(each, true)}</div>
            <Html as="p" className="fig__caption" html={bare(caption)} />
          </div>
        </dialog>
      )}
    </>
  );
});
