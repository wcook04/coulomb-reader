// The address says which text is open, which passage is held and what the pane shows of it:  #/3.5-2?t=changes  and  #/o3.5-2
// The passages of the authors' text begin with "o". Every other address of that text has v=original. A path without a hyphen is a section.
// Without a passage the pane follows the text, and `s` says which passage the reader is at, so that a copied address opens there. `c=1`
// shows the changes. Holding a passage changes the entry in the browser's history. A link inside the page
// adds one, and so does the sheet of a narrow window, so that Back closes it.
import { useSyncExternalStore } from "react";
import type { Place, Tab, Version } from "./types";

export const ONE_COLUMN = "print, (max-width: 56em)";
const CHANGED = "place", TABS = new Set(["full", "graph", "changes", "lean"]);
const NOTE_ITEM = /^(?:abstract|\d+(?:\.\d+)*)-[1-9]\d*~(?:0|[1-9]\d*)$/;
const NEAR = /^o?(?:abstract|ref|\d+(?:\.\d+)*)-[1-9]\d*$/;
const FULL_PASSAGE = /^\d+(?:\.\d+)*-[1-9]\d*$/;
const theirs = (at?: string) => /^o(\d|abstract|ref)/.test(at ?? "");
/** An address that somebody cut short or mistyped, such as “#/%”, is no place, and the paper opens at its beginning. */
const decoded = (path: string): string | undefined => { try { return decodeURIComponent(path) || undefined; } catch { return undefined; } };
export function read(hash: string): Place {
  const [path, query = ""] = hash.replace(/^#\/?/, "").split("?"), q = new URLSearchParams(query), t = q.get("t") ?? "", at = decoded(path);
  const item = (key: string) => { const value = q.get(key); return at && value && NOTE_ITEM.test(value) ? value : undefined; };
  return {
    v: theirs(at) || q.get("v") === "original" ? "original" : "funnel",
    at, t: TABS.has(t) ? (t as Tab) : undefined,
    point: item("p"), answer: item("a"), ...(at && t === "full" && FULL_PASSAGE.test(q.get("f") ?? "") ? { from: q.get("f")! } : {}), ...(!at && NEAR.test(q.get("s") ?? "") ? { near: q.get("s")! } : {}),
  };
}
let marked = typeof window !== "undefined" && /[?&]c=1\b/.test(window.location.hash);
export function address({ v, at, t, point, answer, from, near }: Place): string {
  const q = new URLSearchParams();
  if (v === "original" && !theirs(at)) q.set("v", v);
  if (t && t !== "note") q.set("t", t);
  if (at && point && NOTE_ITEM.test(point)) q.set("p", point);
  if (at && answer && NOTE_ITEM.test(answer)) q.set("a", answer);
  if (at && t === "full" && from) q.set("f", from);
  if (!at && near) q.set("s", near);
  if (marked) q.set("c", "1");
  return `#/${at ?? ""}${q.size ? `?${q}` : ""}`;
}
export const tabOf = ({ t }: Place): Tab => t ?? "note";
const other = (t: Tab): Tab | undefined => (t === "note" ? undefined : t);

let hash: string | undefined, now: Place = {};
export const current = (): Place => { if (window.location.hash !== hash) { hash = window.location.hash; now = read(hash); } return now; };
const tell = (what = CHANGED) => window.dispatchEvent(new Event(what));
const listen = (f: () => void) => { for (const e of [CHANGED, "popstate", "hashchange"]) window.addEventListener(e, f); return () => { for (const e of [CHANGED, "popstate", "hashchange"]) window.removeEventListener(e, f); }; };
export const usePlace = (): Place => useSyncExternalStore(listen, current);

/** Whether the text shows what was changed. */
export const useMarks = (): boolean => useSyncExternalStore(listen, () => marked);
export const marksOn = (): boolean => marked;
export function setMarks(on: boolean): void { marked = on; window.history.replaceState(window.history.state, "", address(current())); tell(); }
/** Writes the passage that the reader is at into the address. Nothing on the page depends on it. */
export function keepNear(near: string | undefined, state: unknown): void { const now = current(); window.history.replaceState(state, "", now.at ? undefined : address({ ...now, near })); }

export interface Left { /** This entry was made by turning to the other text. */ turned?: boolean; /** The guided tour made this entry, and steps back from it at its end. */ tour?: boolean; /** This entry opened the sheet. */ sheet?: boolean; /** The name of the place that a link was in. */ from?: string; y?: number; spot?: unknown }
export const left = (): Left => (window.history.state ?? {}) as Left;

/** What the pane shows changes, and the page stays where it is. */
function set(next: Place): void {
  const opens = next.at && !current().at && window.matchMedia(ONE_COLUMN).matches;
  if (opens) window.history.pushState({ sheet: true }, "", address(next));
  else window.history.replaceState(window.history.state, "", address(next));
  tell();
}
/** The tab that the reader chose last. The address of a phone loses it when the sheet closes. */
let chosen: Tab = "note";
/** Remembers that choice. What this returns puts it back (the tour opens tabs of its own). */
export const keepTab = (): (() => void) => { const was = chosen; return () => { chosen = was; }; };
/** Holds a passage. Keep its selected phrase unless the reader chooses another one or clears it. */
export function hold(at: string, point?: string | null): void {
  const was = current();
  const tab = !was.at && window.matchMedia(ONE_COLUMN).matches ? chosen : tabOf(was);
  const same = was.at === at;
  set({ v: was.v, at, t: other(tab), point: point === undefined && same ? was.point : point ?? undefined, answer: same ? was.answer : undefined });
}
/** Lets go of it: the pane follows the text again, or the sheet closes. */
export function release(): void {
  const was = current();
  if (!was.at) return;
  if (left().sheet) return window.history.back();
  // On a phone the way back stays when the sheet closes.
  window.history.replaceState(window.matchMedia(ONE_COLUMN).matches ? left() : { ...left(), from: undefined }, "", address({ v: was.v, t: was.t }));
  tell();
}
export const show = (t: Tab): void => { chosen = t; set({ ...current(), t: other(t) }); };
/** Open the sheet, the tab and the comparison in one history update. */
export function showLean(at: string, point?: string): void {
  const was = current();
  chosen = "lean";
  set({ v: was.v, at, t: "lean", point, answer: was.at === at ? was.answer : undefined });
}
/** The detailed version, at the passage that carries out the pressed words. */
export function showFull(at: string, from?: string): void {
  const was = current(), same = was.at === at;
  chosen = "full";
  set({ v: was.v, at, t: "full", from, point: same ? was.point : undefined, answer: same ? was.answer : undefined });
}
/** Only a question opened by the reader enters the address. */
export function showAnswer(at: string, answer?: string): void {
  const was = current();
  chosen = "note";
  set({ v: was.v, at, point: was.at === at ? was.point : undefined, answer });
}
/** The other text, at the passage that corresponds to the held one. The way back from a link belongs to the text that is left. */
export function turnTo(v: Version, at: string | undefined, near: string | undefined, spot: unknown, selection?: Pick<Place, "point" | "answer">): void {
  const was = left(), to = address({ v, at, near, t: current().t, ...selection });
  // The first turn adds an entry, so that Back returns to the text that was left. Further turns there and back do not pile up.
  if (was.sheet || was.turned || was.tour) window.history.replaceState({ ...was, from: undefined, y: undefined, spot: undefined }, "", to);
  else { window.history.replaceState({ ...was, y: window.scrollY, spot }, ""); window.history.pushState({ turned: true }, "", to); }
  tell();
}

/** Goes to a passage by a link inside the page. The entry that is left keeps its scroll position and the line that was at the top
    (`spot`, read/spot.ts), and the new one the name of the place left. */
export function goTo(at: string, from: string, spot?: unknown, v = current().v): void {
  const { t } = current();
  window.history.replaceState({ ...window.history.state, y: window.scrollY, spot }, "");
  window.history.pushState({ from }, "", address({ v, at, t }));
  tell(); tell("go");
}
