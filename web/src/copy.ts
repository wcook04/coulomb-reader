// The words of the page and of index.html. The two texts are in public/data, the notes in content/notes.
import type { ChangeKind, Tab, Version } from "./types.ts";

// ---- Names and addresses --------------------------------------------------------------------------------------------
export const TITLE = "Quiver Hecke Algebras from Floer Homology in Coulomb Branches";
export const SITE_NAME = "Quiver Hecke Algebras from Floer Homology";
export const AUTHORS = "Mina Aganagic, Ivan Danilenko, Yixuan Li, Vivek Shende and Peng Zhou";
export const EDITOR = "Will Cook";
export const ADDRESS = { site: "https://wcook04.github.io/coulomb-reader/", home: "https://wcook04.github.io/", arxiv: "https://arxiv.org/abs/2406.04258", arxivPdf: "https://arxiv.org/pdf/2406.04258v1", licence: "https://creativecommons.org/licenses/by/4.0/" } as const;
export const DESCRIPTION = `The funnel edition of the paper by ${AUTHORS} (arXiv:2406.04258), beside the authors’ own text, with explanations, a graph of the proof and Lean statements.`;

// ---- The page -------------------------------------------------------------------------------------------------------
export const SHELL = {
  skip: "Skip to the paper",
  home: `${EDITOR}, home page`, homeSays: `All of ${EDITOR}’s projects and videos`,
  light: "Light mode", dark: "Dark mode", toLight: "Switch to light mode", toDark: "Switch to dark mode",
} as const;
/** The tour: a title of four words at most and a caption of five at most for each step (tour/logic.test.ts). */
export const TOUR = {
  strand: { title: "Drag a strand", body: "The triangle and formula follow." },
  longer: { title: "Press dashed words", body: "The step opens in full.", line: "opens the full step" },
  phrase: { title: "Press a marked phrase", body: "Its Lean statement opens.", line: "opens its Lean" },
  graph: { title: "Open the graph", body: "See what the proof uses." },
  term: { title: "Point at dotted words", body: "Their definitions open." },
  changes: { title: "Show the changes", body: "Point at any marked sentence." },
  /** Where the bar has no room for that switch. */
  tab: { title: "See what changed", body: "Both versions, with the reason." },
  authors: { title: "Read the authors’ paper", body: "The switch keeps your place." },
  figure: { title: "Read a figure", body: "Each step lights its marks." },
  point: { title: "Follow the boundary", body: "One point in every panel." },
  /** The same steps for a finger. */
  touch: { term: { title: "Tap dotted words", body: "Their definitions open." }, changes: { title: "Show the changes", body: "Tap any marked sentence." }, longer: { title: "Tap dashed words", body: "The step opens in full." }, phrase: { title: "Tap a marked phrase", body: "Its Lean statement opens." } },
  open: "How to use this page: a short tour",
  next: "Next", back: "Back", done: "Done", close: "Close the tour",
  count: (step: number, of: number) => `Step ${step} of ${of}`,
} as const;
export const VERSIONS: Record<Version, string> = { original: "Authors’ paper", funnel: "Funnel edition" };
export const SWITCH = { label: "Which text to read", short: { original: "Authors’", funnel: "Funnel" }, tip: { original: "Read this passage as the authors wrote it (E)", funnel: "Read this passage in the funnel edition (E)" }, only: (name: string, v: "original" | "funnel") => `${name} is only in the ${v === "original" ? "authors’ paper" : "funnel edition"}. You are at the nearest passage.`, failed: "This text did not load. Reload the page to try again." } as const;
const link = (to: string, words: string) => `<a href="${to}">${words}</a>`;
/** The line under the authors in their own text. The funnel edition has the paragraph `abstract-1` there (edition/short/parts/0.tex). The
    licence asks for the source, the licence itself and a statement of what was changed. */
export const CREDIT: Partial<Record<Version, string>> = {
  original: `${link(ADDRESS.arxiv, "arXiv:2406.04258v1")}, 6 June 2024 (${link(ADDRESS.licence, "CC BY 4.0")}). The text is the authors’ own, set for this page from their TeX source. The explanations beside it are by ${EDITOR}, written with AI assistance. The authors have not reviewed or endorsed them.`,
};
export const READ = {
  pdf: "PDF", arxiv: "arXiv", files: "The paper elsewhere",
  sections: "Sections", section: (n: string) => `Section ${n}`, tap: "Tap a paragraph for its explanation.",
  back: (place: string) => (place ? `Back to ${place}` : "Back"), abstract: "the abstract", title: "Title and abstract",
  proof: "Proof.", noDrawing: "This drawing is in the PDF.", drawing: (n: string) => `Drawing of ${n}`, enlarge: "Enlarge the drawing", shut: "Close",
  loading: "Loading the paper", failed: "The text of the paper did not load. The PDF has the whole paper.",
  /** In place of the page after an error. */
  stopped: "This page has stopped working.", reload: "Reload it", instead: "or read the", stoppedPdf: "PDF",
} as const;
/** The point that moves along a boundary in all panels of a figure. */
export const LIVE = { play: (what: string) => `Go round ${what}`, stop: "Stop", place: (what: string) => `Place on ${what}` } as const;
/** The left column. */
export const CONTENTS = { label: "Sections and topics", topics: "Topics", tip: "Sections and topics", keep: "Keep the list open", shut: "Keep the list closed", topicTip: "Go to the next passage on this topic", count: (i: number, n: number) => (i ? `${i} of ${n}` : String(n)) } as const;
/** The pane beside the text. */
export const PANE = {
  label: "About the selected passage", tabs: "What to show for this passage", tab: { note: "Explanation", full: "Detailed version", graph: "Graph", changes: "Changes", lean: "Lean" } satisfies Record<Tab, string>, /** Its name where the pane is narrow. */ short: { full: "Detailed" } as Partial<Record<Tab, string>>,
  open: (place: string) => `Select ${place}`, step: (n: number) => `Show step ${n} in the figure`, source: (n: number) => `Source ${n}`, sources: "Sources",
  redrawn: "The figure in the funnel edition",
  back: (place: string) => `Go to ${place}`, mode: "What the pane follows", auto: "Auto select", manual: "Manual",
  autoTip: "The pane follows the text as you scroll", manualTip: "The pane stays on this passage", close: "Close the pane", notes: "Explanation",
  to: "Refers to", from: "Referred to in", cited: "Cited in", uncited: "No passage of this text cites this work.", beside: (section: string) => `Other passages in ${section}`, near: (section: string) => `Statements and figures in Section ${section}`,
} as const;
/** The Detailed version tab. */
export const FULL = { pdf: (page: number) => `Detailed version (PDF), page ${page}`, loading: "Loading the detailed version", failed: "The detailed version did not load. The PDF has it.", words: "Show these words in the passage", open: "Show this in the detailed version" } as const;
/** The Changes tab. */
export const CHANGES = {
  show: "Show changes", hide: "Hide changes", tip: "Mark what the funnel edition changed, and point at a sentence for the other text's words (C)", key: "What the colours mean",
  theirs: "Authors’ paper", ours: "Funnel edition", loading: "Loading the other text", new: "The authors’ paper has no passage like this one.",
  point: "Point at a sentence to see the two versions of it.", droppedNote: "A sentence with a dashed line is only in the authors’ paper.",
  kind: { same: "Unchanged", reworded: "Reworded", added: "Added", corrected: "Corrected", dropped: "Only in the authors’ paper" }, /** In the bar over the authors’ paper. */ only: "Only here",
  noneTheirs: "The authors’ paper does not say this.", noneOurs: "The funnel edition does not say this.",
  saysIn: { original: "In the authors’ paper:", funnel: "In the funnel edition:" }, see: { original: "Show it in the authors’ paper", funnel: "Show it in the funnel edition" },
  kinds: { same: "Unchanged", reworded: "Reworded", correction: "Correction", "added step": "Added step", "definition added": "Added definition", "example added": "Added example", "figure redrawn": "Figure redrawn", moved: "Moved", "reference made exact": "Exact reference" } satisfies Record<ChangeKind, string>,
} as const;
export const GLOSSARY = {
  title: "Glossary", open: "Every term with its definition (G)", find: (n: number) => `Search ${n} terms`, none: "No term has these words.", example: "Example.", all: "All terms", source: (n: number) => (n > 1 ? "Sources:" : "Source:"),
  at: (name: string) => `Defined in ${name.replace(/^Proof/, "proof")}`,
  groups: { space: "The Coulomb branch", floer: "Lagrangians and Floer theory", diagrams: "Strand diagrams and categories", covers: "Curves and coverings" },
} as const;
/** For a page without JavaScript, and for a link to the site. */
export const PLAIN = {
  image: "The first page of the funnel edition: its title and abstract, and beside them the explanation of the abstract.",
  without: "This page needs JavaScript. You can read", pdf: "the funnel edition as a PDF", arxiv: "the authors’ paper on arXiv",
} as const;
