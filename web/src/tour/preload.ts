// The two texts that the guided tour shows, fetched before it starts, so that no step waits for a text to
// load in. The "?" button calls this when the pointer rests on it or it takes focus, and the tour calls it
// again as it opens. Each download is the one the page itself would make, so nothing is fetched twice.

import { paper } from "../read/paper";

let warmed = false;

/** Start every download the whole tour needs. Safe to call often; it runs once. */
export function warmTour(): void {
  if (warmed) return;
  warmed = true;
  for (const v of ["funnel", "original"] as const) void paper(v).catch(() => undefined);
}
