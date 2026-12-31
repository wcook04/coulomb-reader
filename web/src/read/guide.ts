// The step of a guide that the reader points at or has pressed. While there is one, the marks of the figure that it does not light are
// faint. A mark has the class of its role, f-ROLE where it is filled and s-ROLE where it is a line (edition/figures/figstyle.sty).
import { useSyncExternalStore } from "react";

export interface Pointed { /** The passage of the funnel edition. */ at: string; light: string[] }
let now: Pointed | undefined;
const all = new Set<() => void>();
export function pointAt(x: Pointed | undefined): void { if (x?.at === now?.at && x?.light.join() === now?.light.join()) return; now = x; for (const f of all) f(); }
export const usePointed = (): Pointed | undefined => useSyncExternalStore((f) => { all.add(f); return () => all.delete(f); }, () => now);

/** The marks of the roles that a step lights. */
export const partsOf = (light: string[]): string => light.flatMap((r) => [`.f-${r}`, `.s-${r}`]).join(", ");
/** The rule that makes the others faint. The gaps where one strand passes behind another keep the colour of the ground. */
export function fades({ at, light }: Pointed): string {
  // In the disk drawings, point labels share the ink colour with the surrounding lines.
  // Keep the glyphs legible while the guide dims unrelated linework.
  const labels = light.includes("disk") ? ", g.f-ink:has(> use)" : "";
  const on = partsOf(light);
  return `[data-figure="${at}"] :is([class^="f-"], [class^="s-"]):not(${on}, .f-paper, .s-paper${labels}):not(:has(${on})) { opacity: 0.16; }`;
}
