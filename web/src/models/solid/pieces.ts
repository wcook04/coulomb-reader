// What can be lit in the two scenes, and the sentence for each.
import { CORNERS, CURVE, DIAGONALS, EDGES, SECTION, isSquare, key, mid, middle, splitting, type Diagonal, type P3, type Surface } from "./model";

export interface Piece { id: string; kind: "face" | "edge" | "corner" | "surface" | "side" | "tip" | "curve"; /** The faces that contain it. */ on: readonly Diagonal[]; of?: Surface; at: readonly P3[] }
const list = (xs: readonly (string | number)[], and = " and ") => (xs.length < 2 ? `${xs[0]}` : `${xs.slice(0, -1).join(", ")}${and}${xs[xs.length - 1]}`);
const names = (on: readonly Diagonal[]) => on.map(splitting);
/** The name of a side of the hexagon on an edge: (14), (25) or (36). */
export const pair = (on: readonly Diagonal[]) => `(${middle(on).join("")})`;

export const FACES: Piece[] = [
  ...DIAGONALS.map((f): Piece => ({ id: f, kind: "face", on: [f], at: [] })),
  ...EDGES.map((e): Piece => ({ id: key(e), kind: "edge", on: e, at: [] })),
  ...CORNERS.map((c): Piece => ({ id: key(c), kind: "corner", on: c, at: [] })),
];
const surface = (of: Surface): Piece[] => [
  { id: of, kind: "surface", on: [], of, at: [] },
  ...SECTION[of].sides.map((s): Piece => ({ id: `${of} side ${key(s.on)}`, kind: "side", on: s.on, of, at: s.at })),
  ...SECTION[of].corners.map((s): Piece => ({ id: `${of} tip ${key(s.on)}`, kind: "tip", on: s.on, of, at: s.at })),
];
export const SURFACES: Piece[] = [{ id: "curve", kind: "curve", on: [], at: CURVE }, ...surface("hexagon"), ...surface("pentagon")];
export const find = (all: readonly Piece[], id: string) => all.find((p) => p.id === id)!;
export const sideOf = (of: Surface, on: string) => `${of} side ${on}`;
export const centreOf = (p: Piece): P3 => mid(p.at);

export function sentence(p: Piece, both = true): string {
  const on = names(p.on);
  switch (p.kind) {
    case "face": { const [a, b] = on[0].split("|").map((s) => list([...s])); return `On the ${isSquare(p.on[0]) ? "square" : "pentagon"} ${on[0]} the disk has split at one node, with ${a} on one disk and ${b} on the other.`; }
    case "edge": { const m = middle(p.on); return `On the edge of ${list(on)} the disk has split at two nodes, with ${list(m)} on the middle disk.`; }
    case "corner": return `At the corner of ${list(on)} the disk has split at three nodes, into four disks.`;
    case "surface": return p.of === "hexagon" ? "The hexagon, drawn schematically, is the space of double covers 𝒮 → 𝒟. Three of its sides are edges of the solid." : "The pentagon, drawn schematically, is the space of maps y for t₁∘s. Each side lies in one pentagonal face.";
    case "curve": return both ? "The hexagon and the pentagon, drawn schematically, meet in the curve for y. Its ends lie on the sides (14) and (36)." : "The curve for y, drawn schematically, runs from the side (14) of the hexagon to the side (36).";
    case "side": if (p.of === "pentagon") return `This side of the pentagon lies in the face ${on[0]}. There ${list([...p.on[0]])} split off from the other four marked points.`;
      return p.on.length === 2 ? `The side ${pair(p.on)} of the hexagon lies on the edge ${on.join(", ")}. There ${list(middle(p.on))} stay on the middle disk.` : `This side of the hexagon lies in the square ${on[0]}. There the disk splits at the branch point.`;
    case "tip": if (p.of === "hexagon") return `This corner of the hexagon is the corner of ${list(on)}. The disk has split at three nodes.`;
      return Math.abs(p.at[0][2]) < 1e-7 ? `The curve for y ends on the side ${pair(p.on)} of the hexagon, which is the edge ${on.join(", ")}. This is a corner of the pentagon.` : `This corner of the pentagon lies on the edge ${on.join(", ")}. The disk has split at two nodes.`;
  }
}
