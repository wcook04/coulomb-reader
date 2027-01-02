import { afterEach, expect, it, vi } from "vitest";
import { address, goTo, hold, read, release, show, showAnswer, showLean, turnTo } from "./place";

afterEach(() => vi.unstubAllGlobals());

it("round-trips a phrase address and accepts the old passage-only address", () => {
  const selected = { v: "original", at: "o1.2-6", t: "lean", point: "1.2-6~2" } as const;
  const hash = address(selected);
  expect(read(hash)).toEqual(selected);
  expect(new URLSearchParams(hash.split("?")[1]).get("p")).toBe("1.2-6~2");
  expect(read("#/o1.2-6?t=lean").point).toBeUndefined();
  expect(read("#/o1.2-6?t=lean&p=broken").point).toBeUndefined();
  expect(read("#/?t=lean&p=1.2-6~2").point).toBeUndefined();
});

it("round-trips an answer with a Lean phrase and rejects malformed answer addresses", () => {
  const selected = { v: "original", at: "o1.2-6", t: "lean", point: "1.2-6~2", answer: "1.2-6~0" } as const;
  expect(read(address(selected))).toEqual(selected);
  expect(read("#/o1.2-6?a=1.2-6~0").answer).toBe("1.2-6~0");
  expect(read("#/o1.2-6?a=1.2-6~02").answer).toBeUndefined();
  expect(read("#/o1.2-6?a=1.2-6~-1").answer).toBeUndefined();
  expect(read("#/?a=1.2-6~0").answer).toBeUndefined();
});

it("keeps the step of the detailed version in the address of that tab only", () => {
  const step = { v: "funnel", at: "3.5-2", t: "full", from: "3.5-17" } as const;
  expect(address(step)).toBe("#/3.5-2?t=full&f=3.5-17");
  expect(read(address(step))).toMatchObject(step);
  expect(read("#/3.5-2?t=full&f=broken").from).toBeUndefined();
  expect(read("#/3.5-2?t=lean&f=3.5-17").from).toBeUndefined();
  expect(address({ ...step, t: "graph" })).toBe("#/3.5-2?t=graph");
});

it("opens a phone sheet once and keeps the saved comparison when following a link", () => {
  const location = { hash: "#/" }, history = {
    state: {},
    pushState: vi.fn((_state: unknown, _title: string, href: string) => { location.hash = href; }),
    replaceState: vi.fn((_state: unknown, _title: string, href?: string) => { if (href) location.hash = href; }),
  };
  vi.stubGlobal("window", Object.assign(new EventTarget(), { location, history, scrollY: 42, matchMedia: () => ({ matches: true }) }));
  showLean("abstract-2", "abstract-2~2");
  expect(history.pushState).toHaveBeenCalledTimes(1);
  expect(history.pushState.mock.calls[0][0]).toEqual({ sheet: true });
  expect(history.replaceState).not.toHaveBeenCalled();
  hold("abstract-2", "abstract-2~1");
  expect(history.pushState).toHaveBeenCalledTimes(1);
  show("note");
  show("lean");
  const before = location.hash;
  expect(read(before)).toMatchObject({ at: "abstract-2", t: "lean", point: "abstract-2~1" });
  goTo("1.2-9", "Abstract");
  expect(history.replaceState).toHaveBeenLastCalledWith({ y: 42, spot: undefined }, "");
  expect(read(location.hash)).toMatchObject({ at: "1.2-9", t: "lean", point: undefined });
  expect(read(before).point).toBe("abstract-2~1");
});

it("retains a chosen answer across tabs, an edition switch and a return from a link", () => {
  const entries: { href: string; state: unknown }[] = [{ href: "#/", state: undefined }];
  let index = 0;
  const location = { get hash() { return entries[index].href; } };
  const history = {
    get state() { return entries[index].state; },
    pushState(state: unknown, _title: string, href: string) { entries.splice(++index, entries.length, { state, href }); },
    replaceState(state: unknown, _title: string, href = location.hash) { entries[index] = { state, href }; },
    back() { index--; },
    forward() { index++; },
  };
  vi.stubGlobal("window", Object.assign(new EventTarget(), { location, history, scrollY: 42, matchMedia: () => ({ matches: false }) }));
  showAnswer("abstract-2", "abstract-2~1");
  showLean("abstract-2", "abstract-2~2");
  expect(read(location.hash)).toMatchObject({ t: "lean", point: "abstract-2~2", answer: "abstract-2~1" });
  show("note");
  turnTo("original", "oabstract-1", undefined, undefined, { point: "abstract-2~2", answer: "abstract-2~1" });
  expect(read(location.hash)).toMatchObject({ at: "oabstract-1", t: undefined, answer: "abstract-2~1" });
  goTo("o1.2-6", "Abstract");
  expect(read(location.hash)).toMatchObject({ at: "o1.2-6", point: undefined, answer: undefined });
  history.back();
  expect(read(location.hash)).toMatchObject({ at: "oabstract-1", point: "abstract-2~2", answer: "abstract-2~1" });
  history.forward();
  expect(read(location.hash).answer).toBeUndefined();
  history.back();
  showAnswer("oabstract-1");
  expect(read(location.hash)).toMatchObject({ at: "oabstract-1", point: "abstract-2~2", answer: undefined });
  showAnswer("oabstract-1", "abstract-2~1");
  release();
  expect(read(location.hash)).toMatchObject({ at: undefined, answer: undefined });
});

it("adds one entry for a turn to the other text, and none in the guided tour, which steps back once at its end", () => {
  const entries: { state: unknown; href: string }[] = [{ state: null, href: "#/1.2-6" }];
  let index = 0;
  const location = { get hash() { return entries[index].href; } };
  const history = {
    get state() { return entries[index].state; },
    pushState(state: unknown, _title: string, href = location.hash) { entries.splice(++index, entries.length, { state, href }); },
    replaceState(state: unknown, _title: string, href = location.hash) { entries[index] = { state, href }; },
  };
  vi.stubGlobal("window", Object.assign(new EventTarget(), { location, history, scrollY: 42, matchMedia: () => ({ matches: false }) }));
  turnTo("original", "o1.2-6", undefined, undefined);
  turnTo("funnel", "1.2-6", undefined, undefined);
  expect(entries).toHaveLength(2);
  history.pushState({ tour: true }, "");
  turnTo("original", "o1.2-6", undefined, undefined);
  turnTo("funnel", "1.2-6", undefined, undefined);
  expect(entries).toHaveLength(3);
  expect(history.state).toMatchObject({ tour: true });
});
