// A figure: its drawings, with the letters of the panels, and its caption. A drawing of the funnel edition is set into the page itself,
// so that its marks take their colours from the theme and a guide can light them. The authors' line drawings also follow the theme. Their
// pictures stand on a sheet of paper.
import { memo, useEffect, useId, useMemo, useRef, useState } from "react";
import drawings from "virtual:drawings";
import { READ } from "../copy";
import type { Passage } from "../types";
import { Html } from "./Html";

const files = new Map<string, Promise<string>>();
const load = (file: string) => { if (!files.has(file)) files.set(file, fetch(`${import.meta.env.BASE_URL}figures/${file}`).then((r) => (r.ok ? r.text() : Promise.reject(new Error(`${r.status} ${file}`)))).catch((e: unknown) => { files.delete(file); throw e; })); return files.get(file)!; };
/** Names inside a drawing, such as those of its letters, are used again in the next one, so each drawing gets its own. */
const own = (svg: string, key: string) => svg.slice(Math.max(0, svg.indexOf("<svg"))).replace(/\bid="/g, `id="${key}`).replace(/href="#/g, `href="#${key}`).replace(/url\(#/g, `url(#${key}`).replace(/<svg\b/, '<svg aria-hidden="true" focusable="false"');
const find = (name: string) => drawings[name] ?? drawings[name.replace(/\.(svg|png)$/, "")] ?? Object.entries(drawings).find(([k]) => k.split("/").at(-1) === name.replace(/\.(svg|png)$/, ""))?.[1];

function Drawing({ name, says }: { name: string; says: string }) {
  const d = find(name), key = `d${useId().replace(/\W/g, "")}-`, [svg, set] = useState<string>(), [failed, fail] = useState(false), is = d?.file.endsWith(".svg");
  useEffect(() => { let on = true; if (d && is) load(d.file).then((x) => on && set(own(x, key)), () => on && fail(true)); return () => { on = false; }; }, [d, is, key]);
  if (!d || failed) return <p className="drawing__none">{READ.noDrawing}</p>;
  // Letters in a drawing are 10 of its units high, and are shown at the size of the caption. The authors' drawings are pixels.
  const wide = is ? `${(d.w / 10).toFixed(2)}em` : `${Math.min(d.w / 26, 38).toFixed(2)}em`;
  return (
    <div className="drawing" role="img" aria-label={d.alt ?? says} data-sheet={!is || (svg && !/class="[fs]-|currentColor/.test(svg)) || undefined} data-waiting={(is && !svg) || undefined} style={{ width: wide, aspectRatio: `${d.w} / ${d.h}` }}>
      {is ? svg && <div className="drawing__svg" dangerouslySetInnerHTML={{ __html: svg }} /> : <img src={`${import.meta.env.BASE_URL}figures/${d.file}`} alt="" width={d.w} height={d.h} loading="lazy" onError={() => fail(true)} />}
    </div>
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

/** The drawings of a figure. `at` is the passage of the funnel edition whose guide lights them. */
export const Drawings = memo(function Drawings({ passage: p, panels, at, name }: { passage: Passage; panels?: string[]; at?: string; name: string }) {
  const box = useRef<HTMLDivElement>(null), dialog = useRef<HTMLDialogElement>(null), [small, setSmall] = useState(false), [large, setLarge] = useState(false), all = p.drawings ?? [], each = useMemo(() => captions(p).each, [p]);
  // Where a drawing has had to shrink until its letters are hard to read, it can be opened at its own size.
  useEffect(() => {
    const el = box.current!, look = () => setSmall([...el.querySelectorAll<HTMLElement>(".drawing")].some((x) => x.offsetWidth < parseFloat(x.style.width) * parseFloat(getComputedStyle(x).fontSize) * 0.8)), sizes = new ResizeObserver(look);
    sizes.observe(el); return () => sizes.disconnect();
  }, []);
  useEffect(() => { if (large) dialog.current?.showModal(); }, [large]);
  // The enlarged figure is modal. Its captions show the authors’ words without
  // duplicating the controls that open the reading pane behind the dialog.
  const list = (labels: string[]) => all.map((d, i) => (
    <div key={d.name} className="plate"><Drawing name={d.name} says={READ.drawing(d.letter ? `${name} (${d.letter})` : name)} />{labels[i] ? <Html as="p" className="plate__letter" html={labels[i]} /> : d.letter && <p className="plate__letter">({d.letter})</p>}</div>
  ));
  return (
    <>
      <div ref={box} className="drawings" data-figure={at}>{list(panels ?? each)}</div>
      {small && <button type="button" className="enlarge" onClick={() => setLarge(true)}>{READ.enlarge}</button>}
      {large && (
        <dialog ref={dialog} className="large" aria-label={name} onClose={() => setLarge(false)} onKeyDown={(e) => { if (e.key === "Escape") e.stopPropagation(); }} onClick={(e) => { e.stopPropagation(); if (e.target === dialog.current) dialog.current?.close(); }}>
          <div className="large__top"><b>{name}</b><button type="button" className="control" autoFocus onClick={() => dialog.current?.close()}>{READ.shut}</button></div>
          <div className="large__body"><div className="drawings" data-figure={at}>{list(each)}</div></div>
        </dialog>
      )}
    </>
  );
});
