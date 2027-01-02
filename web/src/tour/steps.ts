// Every step of the guided tour, in order. A step finds what it describes through its `target`
// selectors, tried in order. Its words are in copy.ts (TOUR), a title and a caption of a few words:
// what a control does is shown on the page by the step's `demo`, never described at length.

import { TOUR } from "../copy";

export type Side = "below" | "above" | "left" | "right";

/** Takes hold of a strand of the moving picture and carries it by so many turns round the cylinder from where it stands, one leg after another. */
export interface Drag {
  strand: string[];
  turns: readonly number[];
}

/** One act in a step's demo, and how long the result is held before the next (milliseconds, default 1000). */
export interface Act {
  /** The drawn pointer presses this control. */
  press?: string[];
  drag?: Drag;
  /** A pause before the act, for a step that opens on something to look at first. */
  wait?: number;
  hold?: number;
}

export interface TourStep {
  id: string;
  title: string;
  body: string;
  /** The address the step is shown at. */
  at: string;
  /** Selectors tried in order; the first match on screen wins, else the first match. */
  target: string[];
  /** Where the card goes, in order of preference: the first side with room. */
  sides: Side[];
  /** Further things lit with the step's own, each found like `target`: what the step's thing changes. */
  also?: string[][];
  /** Draw a line from the step's thing to the first `also` thing, to show that one opens in the other. */
  link?: boolean;
  /** Words printed in a bordered label on that line, where the line is long enough to hold them. */
  linkWords?: string;
  /** What the tour does on the page while the step shows: each act uses the first thing its selectors find. */
  demo?: Act[];
  /** Pressed when the step is left, to put back what its demo chose. */
  leave?: string[];
  /** The card stands at this edge of a small screen: right under the bar, clear of the pane however tall that gets, or at the foot, where what is lit ends above it. */
  edge?: "top" | "foot";
}

/** The main theorem. Its formal statement, what its proof uses and what was reworded are all in the pane. */
const THEOREM = "#/1.2-6";
const PASSAGE = "#p-1\\.2-6";
/** The passage in hand, in whichever text it is. */
const LIT = [".blk[data-lit]", "#p-o1\\.2-6", PASSAGE];

export const STEPS: TourStep[] = [
  {
    id: "strand",
    ...TOUR.strand,
    at: "#/abstract-2",
    target: [".st"],
    sides: ["left", "below", "above"],
    demo: [{ drag: { strand: [".st-knob"], turns: [0.75, -0.5, 0] }, wait: 400, hold: 500 }],
  },
  {
    id: "longer",
    ...TOUR.longer,
    at: "#/1.1.2-2",
    target: ["#p-1\\.1\\.2-2 a.full"],
    sides: ["below", "above", "left"],
    also: [[".pane"]],
    link: true,
    linkWords: TOUR.longer.line,
    demo: [{ press: ["#p-1\\.1\\.2-2 a.full"], wait: 500, hold: 2300 }],
  },
  {
    id: "phrase",
    ...TOUR.phrase,
    at: THEOREM,
    target: [`${PASSAGE} .rd-words[data-note="1.2-6~1"]`],
    sides: ["below", "above", "left"],
    also: [[".pane"]],
    link: true,
    linkWords: TOUR.phrase.line,
    demo: [{ press: [`${PASSAGE} .rd-words[data-note="1.2-6~1"]`], wait: 500, hold: 2100 }],
  },
  {
    id: "term",
    ...TOUR.term,
    at: THEOREM,
    target: [`${PASSAGE} .term`],
    sides: ["above", "left", "right"],
    demo: [{ press: [`${PASSAGE} .term`], wait: 500, hold: 3000 }],
  },
  {
    id: "graph",
    ...TOUR.graph,
    at: THEOREM,
    target: [".pane"],
    sides: ["left", "above", "below"],
    also: [LIT],
    demo: [{ press: ["#tab-graph"], wait: 300, hold: 1500 }, { press: [".gr__views button:nth-child(2)"], hold: 1900 }],
    leave: [".gr__views button:nth-child(1)"],
  },
  {
    id: "changes",
    ...TOUR.changes,
    at: THEOREM,
    target: [".marks"],
    sides: ["below", "right"],
    also: [LIT],
    demo: [{ press: ['.marks[aria-checked="false"]'], wait: 400, hold: 1100 }, { press: [`${PASSAGE} .sx[data-kind="reworded"]`], hold: 3000 }],
    leave: ['.marks[aria-checked="true"]'],
  },
  {
    id: "authors",
    ...TOUR.authors,
    at: THEOREM,
    target: [".versions"],
    sides: ["below"],
    also: [LIT],
    demo: [{ press: ['.versions__one[data-v="original"]'], wait: 600, hold: 1900 }, { press: ['.versions__one[data-v="funnel"]'], hold: 1100 }],
  },
  {
    id: "figure",
    ...TOUR.figure,
    at: "#/1.2-11",
    target: [".steps"],
    sides: ["left", "above", "below"],
    also: [["#p-1\\.2-11 .drawings"]],
    demo: [{ press: [".step:nth-child(2) .step__n"], wait: 500, hold: 1300 }, { press: [".step:nth-child(3) .step__n"], hold: 1700 }],
    leave: ['.step__n[aria-pressed="true"]'],
  },
  {
    id: "point",
    ...TOUR.point,
    at: "#/1.2-11",
    target: ["#p-1\\.2-11 .live__row"],
    sides: ["below", "left", "above"],
    also: [["#p-1\\.2-11 .drawings"]],
    demo: [{ press: ["#p-1\\.2-11 .live__play"], wait: 500, hold: 4200 }],
    leave: ["#p-1\\.2-11 .live__play[data-playing]"],
  },
];

const fingers = TOUR.touch as Partial<Record<string, { title: string; body: string }>>;

/** The steps for a touch screen: the same ones in a finger's words. */
export const TOUCH_STEPS: TourStep[] = STEPS.map((step) => ({ ...step, ...fingers[step.id] }));

/** In one column the pane is a sheet over the lower part of the text. There is no room between them for a line. Where the pane is the
    subject, the card covers the text above it, which is then not lit. A figure and its steps leave no room for the card but the foot. */
export const NARROW_STEPS: TourStep[] = TOUCH_STEPS.map((all) => {
  // A phone has the switch for the changes in its list of sections. The tour shows the tab.
  const step: TourStep = all.id === "changes" ? { ...all, ...TOUR.tab, target: [".pane"], sides: ["above"], demo: [{ press: ["#tab-changes"], wait: 300, hold: 2300 }], leave: undefined } : all;
  const sheet = step.target[0] === ".pane";
  return { ...step, link: undefined, linkWords: undefined, also: sheet ? undefined : step.also, edge: sheet ? "top" : step.id === "figure" || step.id === "point" ? "foot" : undefined };
});
