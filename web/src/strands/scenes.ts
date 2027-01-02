// The three scenes: where the strands start and end, how far their middle points go, and the words under each result.
import type { StrandScene as Scene } from "../types";
import { common, lifts, type Strand } from "./model";

export interface SceneData {
  strands: Strand[];
  /** The vertex of each strand, as in Figure 1. */ names: string[];
  /** The lifts of the red point in the window. */ red: number[];
  /** The part of the universal cover that is drawn, in turns. The larger angle is on the left. */ window: [number, number];
  /** The parts that the small pictures of the equation show: of the product, and of the straight strands. */ small: [number, number]; part: [number, number];
  /** How far a middle point can go. */ range: [number, number];
  /** Where the button takes the middle points, one after the other, before it brings them back. */ tour: number[][];
}
export const SCENES: Record<Scene, SceneData> = {
  red: { strands: [[-0.8, 0.2, -0.92]], names: ["(i)"], red: [-0.12, 0.88], window: [-1.1, 1.12], small: [-1.04, 1], part: [-0.98, -0.06], range: [-1.02, 1.02], tour: [[-0.86], [0.98]] },
  // Relation (b) of Figure 1, main.tex 356-379: (j) on the left, (i) on the right, with an arrow (j) → (i).
  adjacent: { strands: [[0.66, 0.26, 0.62], [0.38, 0.76, 0.34]], names: ["(j)", "(i)"], red: [], window: [-0.04, 1.04], small: [0.06, 0.94], part: [0.27, 0.73], range: [0.13, 0.87], tour: [[0.73, 0.27]] },
  same: { strands: [[0.66, 0.26, 0.62], [0.38, 0.76, 0.34]], names: ["(i)", "(i)"], red: [], window: [-0.04, 1.04], small: [0.06, 0.94], part: [0.27, 0.73], range: [0.13, 0.87], tour: [[0.73, 0.27]] },
};
const GAP = 0.006;
/** The place nearest to x where the middle point of strand k may stand: in the range, and off the red strands and the other strand. */
export function keep(s: SceneData, now: readonly Strand[], k: number, x: number): number {
  let m = Math.min(s.range[1], Math.max(s.range[0], x));
  for (const a of [...s.red, ...now.filter((_, j) => j !== k).map((h) => h[1])]) if (Math.abs(m - a) < GAP) m = m < a ? a - GAP : a + GAP;
  return m;
}
/** How many times the red point is covered, or how many common points the two disks have. */
export const count = (s: SceneData, now: readonly Strand[]): number => (s.red.length ? lifts(now[0], s.red[0]).length : common(now[0], now[1]));

const RED = ["The triangle does not cover the red point, so the product is the straight strand.", "The triangle covers the red point once, so the product has one factor η and one dot.", "The triangle covers the red point twice, so there are two factors η and two dots."];
export const sentence = (scene: Scene, k: number): string =>
  scene === "red" ? RED[k]
  : !k ? "The two maps from the disk agree at no point, so the product is the pair of straight strands."
  : scene === "adjacent" ? "The two maps from the disk agree at one point, so the product is η times a difference of dots."
  : "The disk meets the diagonal, which is removed when ħ = 0, so the product is zero.";
/** The slider in words. */
export const spoken = (scene: Scene, k: number, x: number): string => `arg y is ${x.toFixed(2)} of a turn. ${sentence(scene, k)}`;
