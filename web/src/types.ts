// What the parts of the page give each other. Every builder relies on this file, so a change here is a change for all of them.
import type { TopicId } from "./read/topics";

/** The two texts: the funnel edition, and the paper as its authors wrote it. */
export type Version = "funnel" | "original";

/** One text as tools/text.py writes it from the TeX: public/data/funnel.json and public/data/original.json. */
export interface Paper { version: Version; title: string; authors: string[]; date: string; sections: Section[] }
export interface Section { /** "abstract", "1", "1.1", "1.1.2" or "ref" */ id: string; number?: string; /** HTML, with typeset mathematics */ title: string; level: 2 | 3 | 4; passages: Passage[] }
/**
 * What the reader can select: a paragraph with the displays that belong to it, a whole statement, one paragraph of a proof, a figure or a
 * reference. In `html` mathematics is KaTeX, typeset when the text is built. A reference to a place in the paper is
 * `<a class="ref" href="#/3.5-2">Theorem 3.11</a>`, one to a work `<a class="ref" href="#/ref-10">10</a>`.
 */
export interface Passage {
  /** The section and the place in it: "3.2-4". In the original text "o3.2-4". A work: "ref-10". */ id: string;
  kind: "text" | "statement" | "proof" | "figure" | "ref";
  /** Of a statement: "Theorem", its number "3.11", and the name in brackets after it. A paragraph of a proof has the label of what it proves in `proves`. */
  what?: string; n?: string; name?: string; proves?: string;
  /** The TeX label, by which the graph, the Lean code and the other text find it. */ label?: string;
  html: string;
  /** Of a figure: the names of its drawings, public/figures/NAME.svg, with their panel letters. `html` is then the caption. */ drawings?: { name: string; letter?: string }[];
  /** The page of the PDF. */ page?: number;
  /** Of the original text: the lines of main.tex. */ lines?: [number, number];
}

/** What the pane says about a passage of the funnel edition: content/notes/*.json, by the id of the passage. */
export interface Note {
  topic: TopicId;
  /** A moving picture at the top of the pane, by its scene in src/strands. */ scene?: Scene;
  /** How to read a figure, step by step. */ guide?: Step[];
  /** Where a symbol acquires its meaning in this passage. */
  symbols?: { symbol: string; symbolHtml: string; id: string; meaning: string }[];
  /** Points about the text, each with a bold opening. */ points: Point[];
  /** Up to three questions with short answers, closed at first. */ rows?: Row[];
}
/** Three scenes of src/strands, and the models of src/models: the branch point of a double cover, the pentagon of maps, the associahedron with its
    faces or with two surfaces in it, and the wrapping of a Lagrangian with its turns or with its intersection points. */
export type StrandScene = "red" | "adjacent" | "same";
export type Scene = StrandScene | "cover" | "pentagon" | "faces" | "surfaces" | "turns" | "points";
export interface Point { lead: string; text: string; /** Words of the passage, exactly as they stand there. */ words?: string; quote?: string; originalWords?: Record<string, string>; originalQuotes?: Record<string, string>; source?: Source; lean?: Pick<LeanItem, "name" | "says" | "differs"> }
/** One step in reading a figure. `light` names the roles of edition/figures/figstyle.sty that stay clear while it is pointed at. */
export interface Step { text: string; light: string[] }
export interface Row { q: string; html: string; source?: Source }
export interface Source { title: string; who: string; where?: string; to: string }

/** How a passage of the funnel edition came from the paper: content/changes.json, by the id of the passage. */
export interface Change { /** Passages of the original text, in order. */ from: string[]; kinds: ChangeKind[]; /** One or two sentences of HTML. */ why: string; /** Passages of the detailed version that carry this one out, in order. */ full?: string[] }
export type ChangeKind = "same" | "reworded" | "correction" | "added step" | "definition added" | "example added" | "figure redrawn" | "moved" | "reference made exact";

/** The proof map: content/graph.json. */
export interface Graph { nodes: GraphNode[]; edges: GraphEdge[]; /** The dependencies of the proof itself, before adding explanatory cross-references. */ proofEdges?: GraphEdge[]; /** The statements through which the main theorem is proved, in order. */ spine: { id: string; says: string }[] }
export interface GraphNode { id: string; name: string; title: string; section: string; kind: string; topic: TopicId; cited?: boolean; /** A card in the authors’ view that leads to the funnel edition. */ funnelOnly?: boolean; /** Where the funnel edition treats a fact that the paper uses without stating it: a label or the id of a passage. */ at?: string }
/** `from` is used in the proof of `to`. */
export interface GraphEdge { from: string; to: string; why: string; implicit?: boolean }

/** Lean code beside a statement: content/lean.json, by TeX label. */
export interface LeanItem {
  /** What the code is, in at most eight words. */ title: string;
  /** The declaration, its file, first line and link to its source. */ name: string; file: string; line: number; to: string; code: string;
  /** "library": from FormalCommons/symplectic-geometry. "here": written for this edition. */ from: "library" | "here";
  /** "proved", "stated" (a proposition without a proof), or "definition". */ status: "proved" | "stated" | "definition";
  /** The proof takes the main theorem as a hypothesis. */ assumes?: boolean;
  says: string; differs?: string;
  /** Identity of the point, even if two phrases concern the same declaration. */ tie?: string; quote?: string; /** The quotation belongs to the other edition. */ funnelAt?: string;
}

/** The passages of one section of the detailed version by their ids: public/data/full/N.json. Their links lead to places of the funnel edition. */
export type FullPart = Record<string, Omit<Passage, "id">>;

export type Tab = "note" | "full" | "graph" | "changes" | "lean";
/** The text, the passage that is held, the tab and its selected phrase, answer or step. */
export interface Place { v?: Version; at?: string; t?: Tab; point?: string; answer?: string; /** The passage of the detailed version at which that tab opens. */ from?: string; /** The passage that the reader is at, while none is held. */ near?: string }
