// What the models share: the width of the pane, a movement that can be stopped, a point that is dragged or moved by keys, the button,
// the sentence under the picture, and letters set as mathematics inside an SVG.
import { useCallback, useEffect, useLayoutEffect, useRef, useState, type KeyboardEvent, type PointerEvent, type ReactNode, type RefObject } from "react";
import { reducedMotion } from "../theme";
import "katex/dist/katex.min.css";
import "./models.css";

/** The width of the element and the height of the window, as they change. */
export function useBox<T extends HTMLElement>(): [RefObject<T | null>, { w: number; tall: number }] {
  const ref = useRef<T>(null), [box, set] = useState({ w: 0, tall: 800 });
  useLayoutEffect(() => {
    const el = ref.current!, read = () => set((was) => { const w = el.clientWidth, tall = window.innerHeight; return was.w === w && was.tall === tall ? was : { w, tall }; });
    read();
    const see = new ResizeObserver(read);
    see.observe(el); window.addEventListener("resize", read);
    return () => { see.disconnect(); window.removeEventListener("resize", read); };
  }, []);
  return [ref, box];
}

const ease = (u: number) => u * u * (3 - 2 * u);
/** A movement in legs. `frame(leg, t)` draws the place t in [0,1] of a leg. With reduced motion only the end of each leg is shown, one after the other. */
export function usePlay(ms: number[], frame: (leg: number, t: number) => void): { playing: boolean; play(): void; stop(): void } {
  const [playing, set] = useState(false), halt = useRef(() => {}), draw = useRef(frame);
  useLayoutEffect(() => { draw.current = frame; });
  const stop = useCallback(() => { halt.current(); halt.current = () => {}; set(false); }, []);
  useEffect(() => stop, [stop]);
  const play = () => {
    if (playing) return stop();
    halt.current(); set(true);
    if (reducedMotion()) {
      const step = (i: number) => { draw.current(i, 1); const id = window.setTimeout(() => (i + 1 < ms.length ? step(i + 1) : set(false)), 1600); halt.current = () => clearTimeout(id); };
      return step(0);
    }
    let leg = 0, start = performance.now();
    const next = () => { const id = requestAnimationFrame(run); halt.current = () => cancelAnimationFrame(id); }, run = (now: number) => {
      while (leg < ms.length && now - start >= ms[leg]) { draw.current(leg, 1); start += ms[leg++]; }
      if (leg === ms.length) return set(false);
      draw.current(leg, ease(Math.max(0, (now - start) / ms[leg])));
      next();
    };
    next();
  };
  return { playing, play, stop };
}

export const Play = ({ playing, onClick, children = "Play" }: { playing: boolean; onClick(): void; children?: ReactNode }) => (
  <button type="button" className="control mo-play" onClick={onClick}><svg width="11" height="12" viewBox="0 0 11 12" aria-hidden="true">{playing ? <path d="M1 1h9v10H1z" /> : <path d="M1 0.5v11L10.5 6z" />}</svg>{playing ? "Stop" : children}</button>
);
/** The sentence that says what the picture shows now. Its height is kept, so that nothing below it moves. */
export const Says = ({ children, quiet, lines = 2 }: { children: ReactNode; quiet?: boolean; lines?: number }) => <p className="mo-says" style={{ minHeight: `${lines * 1.45}em` }} aria-live={quiet ? "off" : "polite"}>{children}</p>;

/** Letters as mathematics, for a sentence. */
export const It = ({ children }: { children: ReactNode }) => <i className="mo-it">{children}</i>;
/** A letter with an index inside an SVG text: <text><Sub of="c" i="1" /></text>. */
export const Sub = ({ of, i }: { of: ReactNode; i: ReactNode }) => <><tspan className="mo-it">{of}</tspan><tspan className="mo-sub" dy="3">{i}</tspan><tspan dy="-3">{"\u200b"}</tspan></>;

/** The place of a pointer in the units of the SVG. */
export function place(e: PointerEvent<SVGElement>): [number, number] {
  const svg = (e.currentTarget.ownerSVGElement ?? e.currentTarget) as SVGSVGElement, b = svg.getBoundingClientRect(), v = svg.viewBox.baseVal;
  return [v.x + ((e.clientX - b.left) * v.width) / b.width, v.y + ((e.clientY - b.top) * v.height) / b.height];
}
/** A press that holds on to the pointer. The drawn pointer of the tour is no pointer that the browser knows, so it is not captured. */
export const capture = (e: PointerEvent<SVGElement>): void => { if (e.nativeEvent.isTrusted) e.currentTarget.setPointerCapture(e.pointerId); };
/** The arrow keys as a step [dx, dy] in the units of the picture. The page does not see a key that is used here. */
export function arrows(e: KeyboardEvent, by: number): [number, number] | undefined {
  const k = e.shiftKey ? 5 * by : by, to = ({ ArrowRight: [k, 0], ArrowLeft: [-k, 0], ArrowUp: [0, -k], ArrowDown: [0, k] } as Record<string, [number, number]>)[e.key];
  if (to) { e.preventDefault(); e.stopPropagation(); }
  return to;
}
