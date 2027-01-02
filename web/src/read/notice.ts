// A sentence in the top bar for a few seconds, for a turn to the other text where it has no such passage.
import { useSyncExternalStore } from "react";
let now: string | undefined, timer = 0;
const told = new Set<() => void>();
export function say(words: string | undefined): void {
  clearTimeout(timer); now = words; for (const f of told) f();
  if (words) timer = window.setTimeout(() => say(undefined), 9000);
}
export const useNotice = (): string | undefined => useSyncExternalStore((f) => { told.add(f); return () => told.delete(f); }, () => now);
