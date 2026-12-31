import { readFileSync } from "node:fs";
import { createElement } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import { describe, expect, it } from "vitest";
import type { Passage } from "../types";
import { address, read } from "../place";
import { CHANGES } from "../copy";
import { packNotes, typeset, typesetAll } from "../../scripts/typeset";
import { LeanTab } from "../lean/LeanTab";
import { expandNotes, CHANGED, GRAPH, records, original, destination, labelOf, leanOf, readingOf, rowForAnswer, NOTES, tieForPoint } from "./content";
import { forget, leave, NoteTab } from "./NoteTab";

describe("the Lean code of a passage", () => {
  const p = (x: Partial<Passage> = {}) => ({ id: "o9", kind: "text", html: "", ...x }) as Passage;
  it("keeps every phrase and its own comparison, including repeated declarations in both editions", () => {
    for (const [id, row] of Object.entries(records)) {
      const ids = [id, ...row.originals.filter((x) => original[x] === id)];
      for (const passage of ids) {
        const items = leanOf(p({ id: passage }));
        for (const [i, point] of row.note.points.entries()) if (point.lean) {
          const item = items.find((x) => x.tie === `${passage}~${i}`);
          expect(item, `${passage}~${i}`).toMatchObject(point.lean);
          expect(item?.quote).toBe(point.originalQuotes?.[passage] ?? point.quote);
        }
        const reading = readingOf(passage)!;
        expect(items.filter((x) => x.tie).map((x) => x.tie)).toEqual(reading.points.filter((x) => x.lean).map((x) => x.tie));
        const others = reading.points.flatMap((x) => x.owner !== id && x.lean ? [x.lean.name] : []);
        expect(new Set(items.map((x) => x.name))).toEqual(new Set([...row.lean.map((x) => x.name), ...others]));
      }
    }
    expect(leanOf(p())).toEqual([]);
  });
  it("starts with the authors’ own words and keeps every source phrase when a paragraph is split", () => {
    for (const [id, row] of Object.entries(records)) {
      for (const [i, point] of row.note.points.entries()) {
        for (const [o, words] of Object.entries(point.originalWords ?? {})) {
          const reading = readingOf(o)!, items = leanOf(p({ id: o }));
          const tie = original[o] === id ? `${o}~${i}` : `${o}~${id}~${i}`;
          expect(reading.points[0].funnelAt).toBeUndefined();
          expect(reading.points.find((x) => x.tie === tie)?.words, tie).toBe(words);
          if (point.lean) expect(items.find((x) => x.tie === tie)?.quote, tie).toBe(point.originalQuotes?.[o]);
        }
      }
    }
  });
  it.each([
    ["o5.2-2", "5.2-4", "5.2-3", "statement"],
    ["o8.1-6", "8.1-10", "8.1-6", "proof"],
    ["o8.1-8", "8.1-15", "8.1-12", "proof"],
  ] as const)("uses the exact matching passage as the main note for %s", (here, main, earlier, kind) => {
    const passage = p({ id: here, kind });
    const reading = readingOf(here)!;
    expect(original[here]).toBe(main);
    expect(reading.rows).toEqual(records[main].note.rows);
    expect(labelOf(passage)).toBe(main);
    expect(destination(main, "original")).toEqual({ at: here, v: "original" });
    expect(reading.points[0].owner).toBe(main);
    const otherPoints = reading.points.filter((point) => point.owner === earlier);
    expect(otherPoints.length).toBeGreaterThan(0);
    const items = leanOf(passage);
    for (const point of otherPoints) {
      expect(point.words).toBeTruthy();
      expect(items.find((item) => item.tie === point.tie)).toMatchObject(point.lean!);
    }
  });
  it("keeps the main theorem as a statement without a proof", () => {
    expect(leanOf(p({ id: "1.2-6" })).find((x) => x.name === "Coulomb.MainTheorem")?.status).toBe("stated");
  });
  it("is the code of the joined record, letter by letter", () => {
    const file = JSON.parse(readFileSync(new URL("../../content/joined.json", import.meta.url), "utf8")) as { records: typeof records };
    for (const [at, row] of Object.entries(file.records)) expect(records[at].lean.map((x) => x.code), at).toEqual(row.lean.map((x) => x.code));
  });
});

/** The title that is pressed in the list of the pieces of code. */
const pressed = (html: string) => /data-note="([^"]+)" type="button" aria-pressed="true"/.exec(html)?.[1];

it.each(["abstract-2", "oabstract-1", "1.2-6", "o1.2-6", "1.2-9", "o2.4-6", "8.3-12"])("opens the comparison of every note in %s", (at) => {
  const items = leanOf({ id: at, kind: "text", html: "" });
  const linked = readingOf(at)!.points.filter((x) => x.lean);
  expect(linked.length).toBeGreaterThan(0);
  for (const { point, tie } of linked) {
    const place = read(address({ at, t: "lean", point }));
    const selected = tieForPoint(readingOf(place.at!), place.point);
    expect(selected).toBe(tie);
    const html = renderToStaticMarkup(createElement(LeanTab, { items, selected, onSelect: () => {} }));
    expect(pressed(html)).toBe(items.length > 1 ? tie : undefined);
    expect(html).toContain(items.find((x) => x.tie === tie)!.says);
  }
});

it("does not use a point from a different passage and falls back to the first comparison", () => {
  const place = read("#/o1.2-6?t=lean&p=1.2-9~0");
  const reading = readingOf(place.at!)!;
  const items = leanOf({ id: place.at!, kind: "statement", html: "" });
  const selected = tieForPoint(reading, place.point);
  expect(selected).toBeUndefined();
  const html = renderToStaticMarkup(createElement(LeanTab, { items, selected, onSelect: () => {} }));
  expect(pressed(html)).toBe(items[0].tie);
});

it.each([
  ["abstract-2", "abstract-2"],
  ["oabstract-1", "abstract-2"],
  ["3.5-2", "3.5-2"],
  ["o3.5-2", "3.5-2"],
  ["1.2-9", "1.2-9"],
] as const)("reopens each linked question in %s", (here, owner) => {
  const rows = NOTES[owner].rows ?? [];
  expect(rows.length).toBeGreaterThan(0);
  for (const index of rows.keys()) {
    const place = read(address({ at: here, answer: `${owner}~${index}` }));
    const note = readingOf(place.at!)!;
    const addressedAnswer = rowForAnswer(note, place.answer);
    expect(addressedAnswer).toBe(index);
    const html = renderToStaticMarkup(createElement(NoteTab, {
      note, addressedAnswer, here, at: owner, onLean: () => {}, onLocate: () => {},
    }));
    expect([...html.matchAll(/class="ask" data-answer="(\d+)" data-open="true"/g)].map((m) => Number(m[1]))).toEqual([index]);
    expect(html).toContain('class="ask__a"');
  }
});

it("ignores an answer from another note or a row that is no longer available", () => {
  expect(rowForAnswer(readingOf("o1.2-6"), "1.2-9~1")).toBeUndefined();
  expect(rowForAnswer(readingOf("o1.2-6"), "1.2-6~40")).toBeUndefined();
  expect(rowForAnswer(undefined, "abstract-2~1")).toBeUndefined();
});

it("labels explanations without an authors’ quotation as coming from the funnel edition", () => {
  const markup = (here: string) => renderToStaticMarkup(createElement(NoteTab, {
    note: readingOf(here)!, at: "1.2-6", here, onLean: () => {}, onLocate: () => {},
  }));
  const ours = 'class="view__label note__edition"';
  const item = (doc: string, tie: string) => doc.split(`data-note="${tie}">`)[1].split("</li>")[0];
  const theirs = markup("o1.2-6");
  const points = readingOf("o1.2-6")!.points;
  expect(new Set(points.map((x) => !!x.funnelAt))).toEqual(new Set([false, true]));
  for (const { tie, funnelAt } of points) {
    if (funnelAt) expect(item(theirs, tie)).toContain(`<span ${ours}>${CHANGES.ours}</span>`);
    else expect(item(theirs, tie)).not.toContain(ours);
  }
  expect(markup("1.2-6")).not.toContain(ours);
});

/** The potential, defined in one passage of each text. */
const potential = (definition: string) => ({ symbol: "\\mathcal W", symbolHtml: typeset("$\\mathcal W$"), id: definition, meaning: "The superpotential." });
it("sends a definition to the passage of the text that is open", () => expect(destination("1.1.1-4", "original").at).toBe("o1.1.1-5"));

it.each([
  ["abstract-2", "1.1.1-4"],
  ["oabstract-1", "o1.1.1-5"],
])("links symbols in an open answer in %s", (here, definition) => {
  const rows = [
    { q: typeset("What is $\\mathcal W$?"), html: "A function." },
    { q: "Is there another one?", html: typeset('Besides $\\mathcal W$ there is <a class="ref" href="#/1.4-3">an equivariant one</a>.') },
  ];
  const note = { ...readingOf(here)!, rows, symbols: [potential(definition)] };
  const question = 1;
  const body = {
    scrollTop: 0,
    querySelectorAll: () => rows.map((_, i) => ({ getAttribute: () => String(i === question) })),
  } as unknown as HTMLElement;
  try {
    leave(here, body);
    const html = renderToStaticMarkup(createElement(NoteTab, {
      note, at: "abstract-2", here, onLean: () => {}, onLocate: () => {},
    }));
    const answer = /<div class="ask__a"><p>(.*?)<\/p><\/div>/s.exec(html)?.[1];
    expect(answer).toContain(`class="ref rd-def" href="#/${definition}"`);
    expect(answer).toContain('href="#/1.4-3"');
    for (const heading of html.matchAll(/<button[^>]*class="ask__q"[^>]*>(.*?)<\/button>/gs)) {
      expect(heading[1]).not.toMatch(/<a\b/);
    }
  } finally {
    forget();
  }
});

it.each([
  ["abstract-2", "1.1.1-4"],
  ["oabstract-1", "o1.1.1-5"],
])("links only unambiguous symbols in the Lean comparison in %s", (here, definition) => {
  const math = typeset("$\\mathcal W$");
  const q = typeset("$q$");
  const symbols = [
    potential(definition),
    { symbol: "q", symbolHtml: q, id: "1.3-2", meaning: "The diagram degree." },
    { symbol: "q", symbolHtml: q, id: "8.3-7", meaning: "The ramification point." },
  ];
  const [item, ...others] = leanOf({ id: here, kind: "text", html: "" });
  const selected = {
    ...item, title: math, quote: math,
    says: `${math} and ${q}. See <a class="ref" href="#/1.4-3">${math}</a>.`,
    differs: `This comparison uses ${math}.`,
  };
  const html = renderToStaticMarkup(createElement(LeanTab, { here, symbols, items: [selected, ...others] }));
  const comparison = /<ul class="ln-notes"[^>]*>(.*?)<\/ul>/s.exec(html)?.[1];
  const links = [...(comparison?.matchAll(/<a\b[^>]*\bhref="([^"]+)"/g) ?? [])].map(([, href]) => href);
  expect(links).toEqual([`#/${definition}`, "#/1.4-3", `#/${definition}`]);
  expect(html.match(/class="ref rd-def"/g)).toHaveLength(2);
});

/** What a reader sees of an html text: without its tags, and without the second copy that KaTeX keeps of a formula. A quotient, as in G\\St, has a sign \\ too. */
const seen = (html: string) => html.replace(/<math.*?<\/math>/gs, "").replace(/<[^>]*>/g, "");
describe("the sentences beside the text", () => {
  it("hold no TeX that was left as it is, and no sign of code", () => {
    const wrong: string[] = [];
    const walk = (x: unknown, at: string): void => {
      if (typeof x === "string") { if (/[$`]|\\[a-zA-Z]{3}/.test(seen(x))) wrong.push(`${at}: ${seen(x).slice(0, 90)}`); }
      else if (x && typeof x === "object") for (const [k, y] of Object.entries(x)) if (!["words", "originalWords", "symbol", "code", "to", "light", "scene", "places"].includes(k)) walk(y, `${at}.${k}`);
    };
    walk(GRAPH, "graph");
    for (const [id, row] of Object.entries(records)) walk(row.lean, id);
    walk(NOTES, "notes"); walk(CHANGED, "changes");
    expect(wrong).toEqual([]);
  });
});

it("restores typeset text, unchanged Lean code and raw phrases after packing", () => {
  const data = { code: "def a := 3", words: "$y$ and $x$", paragraphs: ["$y=x$.", "$y=x$, for $x>0$.", "$$y=x$$"] };
  const packed = packNotes(data);
  expect(packed.formulas).toHaveLength(3);
  expect(expandNotes(packed)).toEqual(typesetAll(data));
  expect(() => packNotes({ text: "~F1;" })).toThrow(/Reserved/);
});
