// The words of the Lean tab.
import type { LeanItem } from "../types";
export const LIBRARY = { name: "FormalCommons/symplectic-geometry", to: "https://github.com/FormalCommons/symplectic-geometry" };
/** What the code is, and what Lean has checked about it. */
export const STATUS: Record<LeanItem["status"], string> = { definition: "Definition in Lean", proved: "Proved in Lean", stated: "Stated in Lean, not proved" };
/** The line above the code. A result that assumes the main theorem says so. */
export const statusOf = (x: Pick<LeanItem, "status" | "assumes">): string => (x.assumes ? "Proved in Lean, assuming the main theorem" : STATUS[x.status]);
export const WORDS = {
  choose: "Lean code for this passage",
  heading: { proved: "What Lean proves", stated: "What Lean states", definition: "What Lean defines" },
  compared: "Compared with the paper",
  library: "from the library",
  unfold: "Show the whole comment",
  copy: "Copy", copied: "Copied", selected: "Selected", code: (name: string) => `Lean code of ${name}`,
  line: (n: number) => `Line ${n} in source`,
};
