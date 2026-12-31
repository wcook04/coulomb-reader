import { existsSync, readFileSync } from "node:fs";
import { expect, it } from "vitest";
import type { Paper } from "../types";
import { captions } from "./Figure";
import { destination, GRAPH, graphFor, readingOf, records, original } from "./content";
import { targetOf, toSpine } from "../graph/graph";
import { annotated } from "./mark";

for (const version of ["funnel", "original"]) {
  const data = new URL(`../../public/data/${version}.json`, import.meta.url);
  it.runIf(existsSync(data))(`marks every quotation on the ${version} page, including captions, without changing formulas or references`, () => {
    const paper = JSON.parse(readFileSync(data, "utf8")) as Paper, wrong: string[] = [];
    for (const p of paper.sections.flatMap((s) => s.passages)) {
      const note = readingOf(p.id);
      if (!note) continue;
      const marks = note.points.flatMap(({ words, tie, lean }) => words ? [{ id: tie, words, interactive: true, title: lean ? "Read in Lean" : "Read the explanation" }] : []);
      const html = annotated(p.html, marks, note.symbols, p.id);
      const { all, each } = p.kind === "figure" ? captions({ ...p, html }) : { all: html, each: [] };
      const shown = [all, ...each].join(" ");
      for (const { id, words } of marks) if (!shown.includes(`data-note="${id}" role="button" tabindex="0"`)) wrong.push(`${id}: ${words}`);
      for (const point of note.points) if (point.funnelAt && shown.includes(`data-note="${point.tie}"`)) wrong.push(`${point.tie}: quotation from the other text`);
      const original = p.html.match(/<semantics>[^]*?<\/semantics>|<a\b[^>]*>/g) ?? [];
      expect(html.match(/<semantics>[^]*?<\/semantics>|<a\b(?! class="ref rd-def")[^>]*>/g) ?? [], p.id).toEqual(original);
      const seen = new Set<string>();
      for (const [, group, tab] of html.matchAll(/data-defs="([\d,]+)" role="button" tabindex="(-?\d+)"/g)) {
        if (tab !== (seen.has(group) ? "-1" : "0")) wrong.push(`${p.id}: keyboard choice for ${group}`);
        seen.add(group);
        if (group.split(",").some((i) => !note.symbols?.[Number(i)])) wrong.push(`${p.id}: undefined symbol in ${group}`);
      }
    }
    expect(wrong).toEqual([]);
  });
}


it("leads every symbol and every graph card to an existing passage in the right edition", () => {
  const passages = (v: string) => new Set((JSON.parse(readFileSync(new URL(`../../public/data/${v}.json`, import.meta.url), "utf8")) as Paper).sections.flatMap((s) => s.passages.map((p) => p.id)));
  const ids = { funnel: passages("funnel"), original: passages("original") };
  const targets = [...GRAPH.nodes.map(targetOf), ...Object.values(records).flatMap((r) => r.note.symbols?.map((s) => s.id) ?? [])];
  for (const to of new Set(targets)) if (to) {
    for (const v of ["funnel", "original"] as const) {
      const place = destination(to, v);
      expect(ids[place.v].has(place.at), `${v} to ${to}`).toBe(true);
      if (v === "original" && records[to]) {
        expect(place.v).toBe(Object.values(original).includes(to) ? "original" : "funnel");
        expect(original[place.at] ?? place.at).toBe(to);
      }
    }
  }
});


it("keeps section links in the authors’ edition and distinguishes examples from prerequisites", () => {
  const sections = graphFor("original").nodes.filter((node) => node.name.startsWith("Section "));
  expect(sections.length).toBeGreaterThan(0);
  for (const node of sections) expect(destination(targetOf(node)!, "original"), node.name).toEqual({ at: `o${node.name.slice("Section ".length)}-1`, v: "original" });
  expect(toSpine(GRAPH, "1.2-9")?.way).toBe("related");
});

it("prints the paragraph of the edition that a graph card actually opens", () => {
  expect(graphFor("funnel").nodes.find((n) => n.id === "abstract-1")?.name).toBe("About this edition");
  const view = graphFor("original");
  for (const node of view.nodes) if (records[node.id]) {
    const { at, v } = destination(targetOf(node)!, "original");
    expect(!!node.funnelOnly, node.id).toBe(v === "funnel");
    if (node.name.startsWith("§")) {
      const [s, i] = at.replace(/^o/, "").split("-");
      expect(node.name).toBe(`§${s} ¶${i}`);
    }
  }
});
