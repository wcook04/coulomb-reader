// The Graph tab. “This passage” has the passage in the middle, on its left what it uses and on its right what uses it, each card with the
// reason. “Whole proof” has the statements through which the main theorem is proved. The look is that of the graphs of the Frontier Essay
// Reader and the Navier-Stokes reader. The browser sets the cards, layout.ts decides where they and the lines go, and a drawing that is
// taller than the pane scrolls with it.
import { useCallback, useEffect, useLayoutEffect, useMemo, useRef, useState, type ReactNode } from "react";
import { CHANGES } from "../copy";
import { Html } from "../read/Html";
import type { Graph, GraphNode } from "../types";
import { around, bundles, isBundle, keyOf, namesOf, nextToClose, nodeOf, spineUses, targetOf, toSpine, type Entry, type Link } from "./graph";
import { placeAround, placeLine, rounded, shapeOf, shapeOfLine, type Layout, type Wire } from "./layout";
import { GRAPH } from "./words";
import "./graph.css";

export interface GraphTabProps {
  /** The statement that the passage is, or whose proof it belongs to. */ label?: string;
  /** For any other passage, the statement nearest to it in the text. */ near?: string;
  graph: Graph;
  /** The label of a statement, or "ref-11" for a cited work. */ onGo(label: string): void;
}
/** “Whole proof” stays chosen from passage to passage until the reader presses the other word. */
let whole = false;

export function GraphTab({ label, near, graph, onGo }: GraphTabProps) {
  const [chosen, choose] = useState(whole), node = nodeOf(graph, label), beside = node ?? nodeOf(graph, near), all = chosen || !node;
  const set = (v: boolean) => { whole = v; choose(v); };
  return (
    <div className="gr">
      <div className="gr__in">
        <div className="gr__views" role="group" aria-label={GRAPH.views}>
          <button type="button" aria-pressed={!all} aria-disabled={!node} title={node ? undefined : GRAPH.none} onClick={() => node && set(false)}>{GRAPH.one}</button>
          <button type="button" aria-pressed={all} onClick={() => set(true)}>{GRAPH.all}</button>
        </div>
        {all ? <WholeProof graph={graph} node={beside} nearest={!node} onGo={onGo} /> : <OneStatement graph={graph} node={node} onGo={onGo} />}
      </div>
    </div>
  );
}

/** The width of the drawing, and the height that the pane has for it. */
interface Room { w: number; h: number }
/** The part of the page that scrolls round an element. */
const scrollerOf = (el: HTMLElement): HTMLElement => { for (let e = el.parentElement; e; e = e.parentElement) if (/auto|scroll/.test(getComputedStyle(e).overflowY)) return e; return document.documentElement; };

function useRoom() {
  const stage = useRef<HTMLDivElement>(null), [room, setRoom] = useState<Room>();
  useLayoutEffect(() => {
    const el = stage.current!, box = scrollerOf(el), root = el.closest<HTMLElement>(".gr")!;
    const read = () => {
      // The sheet of a narrow window is as high as its contents, so its height says nothing about the room.
      const free = getComputedStyle(box).flexGrow === "0" ? 480 : box.clientHeight, w = Math.floor(el.clientWidth), h = Math.max(320, Math.floor(free - (root.offsetHeight - el.offsetHeight)));
      setRoom((was) => (was && was.w === w && Math.abs(was.h - h) < 2 ? was : { w, h }));
    };
    read();
    const sizes = new ResizeObserver(read);
    for (const e of [box, root]) sizes.observe(e);
    return () => sizes.disconnect();
  }, []);
  return { stage, room };
}

/** Reads the heights of the cards again when one of them changes, for example when the typefaces arrive. */
function useHeights(stage: { current: HTMLElement | null }, after: (heights: Record<string, { w: number; h: number }>) => void) {
  const run = useCallback(() => {
    const all: Record<string, { w: number; h: number }> = {};
    for (const el of stage.current!.querySelectorAll<HTMLElement>("[data-box]")) {
      // Cards of one row are drawn equally high. What counts here is the height of the words.
      const fit = el.querySelector<HTMLElement>(".gr__fit"), was = fit?.style.minHeight ?? "";
      if (fit) fit.style.minHeight = "";
      all[el.dataset.box!] = { w: el.offsetWidth, h: el.offsetHeight };
      if (fit) fit.style.minHeight = was;
    }
    after(all);
  }, [stage, after]);
  useLayoutEffect(() => {
    run();
    const sizes = new ResizeObserver(run);
    for (const el of stage.current!.querySelectorAll("[data-measure]")) sizes.observe(el);
    return () => sizes.disconnect();
  }, [run, stage]);
}

const stageTop = (el: HTMLElement, s: HTMLElement) => el.getBoundingClientRect().top - s.getBoundingClientRect().top + s.scrollTop;
/** Brings a card into the middle of a pane that is too low for the drawing, or with `least` only just into sight. The pane itself starts each passage at its top, so this comes after. */
function useCentre(stage: { current: HTMLElement | null }, layout: Layout | undefined, box: string | undefined, about: string, least = false) {
  const done = useRef("");
  useEffect(() => {
    const b = box === undefined ? undefined : layout?.boxes[box];
    if (!layout || !b || done.current === about) return;
    const id = requestAnimationFrame(() => {
      // Only now: the first layout after a change is still the one of the statement before, and its frame is cancelled.
      done.current = about;
      const el = stage.current, s = el && scrollerOf(el);
      if (!s || s.scrollHeight <= s.clientHeight + 1) return;
      const top = el.getBoundingClientRect().top - s.getBoundingClientRect().top + s.scrollTop + b.y;
      // A short way down would cut the two words at the top in half, so the card stays where it is if its name and the start of its title are in sight.
      if (s.scrollTop === 0 && top + b.h + 40 - s.clientHeight < stageTop(el!, s) && top + 64 <= s.clientHeight) return;
      if (top + b.h > s.scrollTop + s.clientHeight - 24 || top < s.scrollTop) s.scrollTop = least ? top + b.h + 40 - s.clientHeight : top - Math.max(16, (s.clientHeight - b.h) / 2);
    });
    return () => cancelAnimationFrame(id);
  }, [stage, layout, box, about, least]);
}

/** The words of a card. `strong` is its main line, in the typeface of the paper, and `why` the reason under it. */
const Words = ({ node, strong, why }: { node: GraphNode; strong: string; why?: string }) => (
  <>
    <span className="gr__name">{node.name}{node.funnelOnly && ` · ${CHANGES.ours}`}</span>
    <Html as="span" className="gr__title" html={strong} />
    {why && <Html as="span" className="gr__why" html={why} />}
  </>
);

/** A card that leads to its passage. A theorem that the paper names without a reference has none. */
function Card({ node, children, className = "", onGo, onHot, ...rest }: { node: GraphNode; children: ReactNode; className?: string; onGo(label: string): void; onHot(id?: string): void } & Record<`data-${string}`, string | undefined>) {
  const to = targetOf(node), shared = { ...rest, className: `gr__card ${className}`, "data-topic": node.topic, onPointerEnter: () => onHot(node.id), onPointerLeave: () => onHot(), children };
  return to === undefined ? <div {...shared} /> : <button type="button" data-destination={to} {...shared} onFocus={() => onHot(node.id)} onBlur={() => onHot()} onClick={() => onGo(to)} />;
}

/** `rim` is the card with the violet line round it. Lines begin and end outside that line. */
function Lines({ layout, hot, rim }: { layout: Layout; hot: (w: Wire) => boolean; rim?: string }) {
  const RIM = 3, off = ([x, y]: Wire["points"][number], [tx, ty]: Wire["points"][number]): Wire["points"][number] => { const d = Math.hypot(tx - x, ty - y) || 1; return [x + ((tx - x) / d) * RIM, y + ((ty - y) / d) * RIM]; };
  const clear = (w: Wire): Wire => { const p = [...w.points], b = rim === undefined ? undefined : layout.boxes[rim], at = ([x, y]: Wire["points"][number]) => b && x >= b.x - 1 && x <= b.x + b.w + 1 && y >= b.y - 1 && y <= b.y + b.h + 1; if (at(p[0])) p[0] = off(p[0], p[1]); if (at(p.at(-1)!)) p[p.length - 1] = off(p.at(-1)!, p.at(-2)!); return { ...w, points: p }; };
  // An arrowhead has its tip at the card, and the line stops inside it.
  const ends = (w: Wire) => { const [x, y] = w.points.at(-1)!, [px, py] = w.points.at(-2)!, d = Math.hypot(x - px, y - py) || 1, ux = (x - px) / d, uy = (y - py) / d; return { stop: [x - ux * 6, y - uy * 6] as [number, number], tip: `M${x - ux} ${y - uy}l${-8 * ux - 4 * uy} ${-8 * uy + 4 * ux}l${8 * uy} ${-8 * ux}z` }; };
  return (
    <svg className="gr__lines" width={layout.w} height={layout.h} aria-hidden="true">
      {layout.wires.map(clear).sort((a, b) => Number(hot(a)) - Number(hot(b))).map((w, i) => {
        const e = w.head ? ends(w) : undefined;
        const line = e ? [...w.points.slice(0, -1), e.stop] : w.points;
        // Dashes count from the statement in the middle, so that those of several lines fall together where the lines do.
        return <g key={i} data-lit={hot(w) ? "" : undefined}><path className="gr__line" data-dashed={w.dashed ? "" : undefined} d={rounded(w.dashed && w.to === rim ? [...line].reverse() : line)} />{e && <path className="gr__tip" d={e.tip} />}</g>;
      })}
    </svg>
  );
}

/** The cards that were on the screen a moment ago. Only they move to a new place; a new one is there at once. */
function useDrawn(stage: { current: HTMLElement | null }) {
  const drawn = useRef(new Set<string>());
  useEffect(() => { const id = requestAnimationFrame(() => { drawn.current = new Set([...stage.current!.querySelectorAll<HTMLElement>("[data-card]")].map((e) => e.dataset.card!)); }); return () => cancelAnimationFrame(id); });
  return (key: string) => ({ "data-card": key, "data-moves": drawn.current.has(key) ? "" : undefined });
}

const placed = (layout: Layout | undefined, key: string, w?: number) => { const b = layout?.boxes[key]; return { width: w, ...(b ? { translate: `${b.x}px ${b.y}px` } : { visibility: "hidden" as const }) }; };

function OneStatement({ graph, node, onGo }: { graph: Graph; node: GraphNode; onGo(label: string): void }) {
  const { stage, room } = useRoom(), links = useMemo(() => around(graph, node.id), [graph, node]);
  // Which sections stand behind one card, and which of them is open. Both belong to one statement at one size, and start again with another.
  const about = `${node.id} ${room?.w} ${room?.h}`, [grouped, setGrouped] = useState({ about, uses: [] as string[], usedBy: [] as string[] }), [open, setOpen] = useState({ id: node.id, key: "" });
  const now = grouped.about === about ? grouped : { about, uses: [], usedBy: [] }, opened = open.id === node.id ? open.key : "";
  const entries: { uses: Entry[]; usedBy: Entry[] } = { uses: bundles(links.uses, now.uses, "a-"), usedBy: bundles(links.usedBy, now.usedBy, "b-") };
  const [layout, setLayout] = useState<Layout>(), [hot, setHot] = useState<string>(), shape = room && shapeOf(room.w, links.uses.length, links.usedBy.length), pressed = useRef<{ key: string; y: number } | null>(null), refocus = useRef(false);
  const read = (heights: Record<string, { w: number; h: number }>) => {
    if (!room || !shape) return;
    const side = (list: Entry[], head: string) => ({ head: heights[head] ?? { w: 0, h: 0 }, items: list.map((e) => ({ key: keyOf(e), h: heights[keyOf(e)].h, at: keyOf(e) === opened ? 30 : undefined, dashed: isBundle(e) ? e.links.every((l) => l.implicit) : e.implicit })) });
    const next = placeAround(shape, room.h, side(entries.uses, "head-uses"), heights.subject.h, side(entries.usedBy, "head-used"));
    if (next.h > room.h + 1 && !opened) {
      // Too high for the pane: one section after another goes behind a card, the highest first. In three columns only the column that is too high counts.
      const high = (k: "uses" | "usedBy") => entries[k].reduce((n, e) => n + heights[keyOf(e)].h + 12, 40);
      // Two cards in a row: what is closed in one column lowers the drawing by about half.
      const needOf = (k: "uses" | "usedBy") => (shape.kind === "wide" ? high(k) - room.h : (next.h - room.h) * (shape.kind === "pairs" ? 2 : 1));
      const can = (["uses", "usedBy"] as const).filter((k) => shape.kind !== "wide" || high(k) > room.h).flatMap((k) => { const c = nextToClose(links[k], now[k], (l) => heights[keyOf(l)]?.h ?? 0, needOf(k), k === "uses" || shape.kind === "wide"); return c ? [{ k, ...c }] : []; }).sort((a, b) => Number(b.saves >= needOf(b.k)) - Number(a.saves >= needOf(a.k)) || (a.saves >= needOf(a.k) ? a.saves - b.saves : b.saves - a.saves))[0];
      if (can) return void setGrouped({ ...now, [can.k]: [...now[can.k], can.section] });
    }
    setLayout((was) => (JSON.stringify(was) === JSON.stringify(next) ? was : next));
  };
  const last = useRef(read); last.current = read;
  useHeights(stage, useCallback((h) => last.current(h), [about, now.uses.join(), now.usedBy.join(), opened])); // eslint-disable-line
  useCentre(stage, layout, "subject", about, true);
  // What was pressed stays where it is while the cards round it make room.
  useLayoutEffect(() => {
    const p = pressed.current, b = p && layout?.boxes[p.key];
    pressed.current = null;
    if (p && b) scrollerOf(stage.current!).scrollTop += b.y - p.y;
  }, [layout, stage]);
  useLayoutEffect(() => { setHot(undefined); if (refocus.current) stage.current!.querySelector<HTMLElement>("[data-box=subject]")?.focus({ preventScroll: true }); refocus.current = false; }, [node, stage]);

  const moves = useDrawn(stage);
  const go = (label: string) => { refocus.current = true; onGo(label); }, toggle = (key: string) => { const b = layout?.boxes[key]; pressed.current = b ? { key, y: b.y } : null; setOpen({ id: node.id, key: opened === key ? "" : key }); };
  const card = (l: Link, own: boolean) => {
    const key = keyOf(l), light = (id?: string) => setHot(id ? key : undefined);
    const words = <Words node={l.node} strong={l.node.title} why={l.why} />;
    return own ? <Card key={key} node={l.node} onGo={go} onHot={light}>{words}</Card>
      : <div key={key} {...moves(key)} data-box={key} data-measure="" className="gr__box" style={placed(layout, key, shape!.card)}><Card node={l.node} onGo={go} onHot={light}>{words}</Card></div>;
  };
  const entry = (e: Entry) => {
    if (!isBundle(e)) return card(e, false);
    const is = opened === e.key, topics = new Set(e.links.map((l) => l.node.topic));
    return (
      <div key={e.key} {...moves(e.key)} data-box={e.key} data-measure="" className="gr__box gr__bundle" data-open={is ? "" : undefined} style={placed(layout, e.key, shape!.card)} onPointerEnter={() => setHot(e.key)} onPointerLeave={() => setHot(undefined)}>
        <button type="button" className="gr__card gr__open" data-topic={topics.size === 1 ? e.links[0].node.topic : undefined} aria-expanded={is} onClick={() => toggle(e.key)}>
          <span className="gr__name">{e.name}</span>
          <span className="gr__names">{namesOf(e.links)}</span>
          <svg className="gr__sign" viewBox="0 0 12 12" width="12" height="12" aria-hidden="true"><path d={is ? "M1.5 6h9" : "M1.5 6h9M6 1.5v9"} fill="none" stroke="currentColor" strokeWidth="1.6" strokeLinecap="round" /></svg>
        </button>
        {is && <div className="gr__members">{e.links.map((l) => card(l, true))}</div>}
      </div>
    );
  };
  const head = (key: string, words: string, n: number) => (n === 0 ? [] : [<p key={key} data-box={key} className="gr__box gr__head" style={placed(layout, key)}>{words}<span>{n}</span></p>]);
  const mixed = [...links.uses, ...links.usedBy].some((l) => l.implicit);
  return (
    <>
      <div className="gr__stage" ref={stage} style={{ height: layout?.h ?? room?.h }}>
        {shape && <>
          {/* One list, so that a card that is pressed stays the same card when it becomes the statement in the middle. */}
          {[
            ...head("head-uses", GRAPH.uses, links.uses.length), ...entries.uses.map(entry),
            <div key={node.id} {...moves(node.id)} data-box="subject" data-measure="" className="gr__box" tabIndex={-1} style={placed(layout, "subject", shape.subject)}>
              <div className="gr__card gr__subject" data-topic={node.topic} aria-current="true"><Words node={node} strong={node.title} /></div>
            </div>,
            ...head("head-used", GRAPH.used, links.usedBy.length), ...entries.usedBy.map(entry),
          ]}
          {layout && <Lines key={about} layout={layout} rim="subject" hot={(w) => hot !== undefined && (w.from === hot || w.to === hot)} />}
        </>}
      </div>
      {/* It keeps its place where no dashed line is drawn, so that the height of the drawing does not depend on it. */}
      {mixed && <p className="gr__key" style={layout?.wires.some((w) => w.dashed) ? undefined : { visibility: "hidden" }}><span><Sample />{GRAPH.cited}</span><span><Sample dashed />{GRAPH.uncited}</span></p>}
    </>
  );
}
const Sample = ({ dashed }: { dashed?: boolean }) => <svg width="30" height="8" viewBox="0 0 30 8" aria-hidden="true"><path className="gr__line" data-dashed={dashed ? "" : undefined} d="M1 4h28" /></svg>;

function WholeProof({ graph, node, nearest, onGo }: { graph: Graph; node?: GraphNode; nearest: boolean; onGo(label: string): void }) {
  const { stage, room } = useRoom(), uses = useMemo(() => spineUses(graph), [graph]), way = useMemo(() => node && toSpine(graph, node.id), [graph, node]), marked = way?.path.at(-1)?.id;
  const shape = useMemo(() => room && shapeOfLine(room.w, graph.spine.map((s) => s.id), uses), [graph, room, uses]);
  const [layout, setLayout] = useState<Layout>(), [hot, setHot] = useState<string>(), lit = hot ?? marked;
  useHeights(stage, useCallback((heights) => {
    if (!shape || !room) return;
    const next = placeLine(shape, room.h, uses, Object.fromEntries(Object.entries(heights).map(([k, b]) => [k, b.h])));
    setLayout((was) => (JSON.stringify(was) === JSON.stringify(next) ? was : next));
  }, [shape, room, uses]));
  useCentre(stage, layout, marked, `${marked} ${room?.w}`);
  return (
    <>
      {node && (nearest || way?.way !== "on") && <p className="gr__note">{way ? GRAPH.place(way.path.map((n) => n.name), way.way, nearest) : GRAPH.apart(node.name, nearest)}</p>}
      <div className="gr__stage" ref={stage} data-whole={shape?.lanes ? "one" : "rows"} style={{ height: layout?.h ?? room?.h }}>
        {shape?.rows.map((row, i) => row.map((id) => {
          const n = nodeOf(graph, id)!, b = layout?.boxes[id];
          return (
            <div key={id} data-box={id} className="gr__box" style={placed(layout, id, shape.cards[i])}>
              <div data-measure="" className="gr__fit" style={{ minHeight: b && shape.rows.length < graph.spine.length ? b.h : undefined }}>
                <Card node={n} className={id === marked ? "gr__subject" : ""} data-current={id === marked ? "" : undefined} onGo={onGo} onHot={setHot}><Words node={n} strong={graph.spine.find((s) => s.id === id)!.says} /></Card>
              </div>
            </div>
          );
        }))}
        {layout && <Lines layout={layout} rim={marked} hot={(w) => lit !== undefined && (w.from === lit || w.to === lit)} />}
      </div>
      <p className="gr__key"><span><Sample />{GRAPH.line}</span></p>
    </>
  );
}
