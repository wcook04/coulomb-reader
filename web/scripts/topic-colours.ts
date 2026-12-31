// The colours of the seven topics, written to src/styles/topics.css:  node scripts/topic-colours.ts   (--check fails when the file differs)
// The colour space, the simulation of colour blindness, the distances and the floors are those of the readers that share palette.ts.
// Red stands for the framing points and the red strands in every figure, so the hues are spaced evenly round the rest of the circle and
// red counts as one more colour to keep away from. Topics that follow one another in the paper have hues that are far apart.
import { readFileSync, writeFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { TOPICS, type TopicId } from "../src/read/topics.ts";
import { deltaE2000, FAMILY_FLOOR, groundContrast, hexToLinear, linearToOklab, MIN_CONTRAST, oklabToLinear, oklch, seen, VISION_NAMES, type ThemeName, type Vec } from "./palette.ts";

const FILE = fileURLToPath(new URL("../src/styles/topics.css", import.meta.url));
/** Red points, as src/styles/figures.css draws them. */
const RED: Record<ThemeName, string> = { light: "#cf1f2c", dark: "#ff6f69" };
/** The first hue, the step between two, and how far the search may move one. */
const FIRST = 58, STEP = 49, REACH = 9, CHROMA = 0.14;
const PLACE: Record<TopicId, number> = { space: 0, counts: 1, mirror: 2, disks: 3, strands: 4, floer: 5, gradings: 6 };
const NEAR = TOPICS.map((t) => FIRST + STEP * PLACE[t.id]);
const inside = (c: Vec) => oklabToLinear(c).every((x) => x >= -1e-4 && x <= 1.0001);
const full = (L: number, h: number): Vec => { let c = CHROMA; while (c > 0.02 && !inside(oklch(L, c, h))) c -= 0.004; return oklch(L, c, h); };

interface One { hue: number; L: number }
/** Every distance between two topics, or a topic and red, over its floor, in ordinary sight and in each kind of colour blindness. */
function distances(all: One[], theme: ThemeName): { v: string; a: string; b: string; ratio: number }[] {
  const red = linearToOklab(hexToLinear(RED[theme])), out: { v: string; a: string; b: string; ratio: number }[] = [];
  for (const v of VISION_NAMES) {
    const eyes = [...all.map((f) => full(f.L, f.hue)), red].map((c) => seen(c, theme, v)), names = [...TOPICS.map((t) => t.id as string), "red"], floor = v === "normal" ? FAMILY_FLOOR.normal : FAMILY_FLOOR.dichromat;
    for (let i = 0; i < eyes.length; i++) for (let j = i + 1; j < eyes.length; j++) out.push({ v, a: names[i], b: names[j], ratio: deltaE2000(eyes[i], eyes[j]) / floor });
  }
  return out;
}
/** The least room above the floors, and a little for the room elsewhere. */
function score(all: One[], theme: ThemeName): number {
  if (all.some((f) => groundContrast(full(f.L, f.hue), theme) < (theme === "light" ? 3.6 : MIN_CONTRAST + 1))) return -1e6;
  const d = distances(all, theme).map((x) => x.ratio);
  return Math.min(...d) * 100 + d.reduce((s, x) => s + Math.min(3, x), 0) / 100;
}
let seed = 7;
const random = () => ((seed = (seed * 1103515245 + 12345) % 2147483648) / 2147483648);
const LIGHT: Record<ThemeName, [number, number]> = { light: [0.4, 0.62], dark: [0.66, 0.84] };
function fit(theme: ThemeName, hues: number[] = NEAR): { all: One[]; score: number } {
  const [a, b] = LIGHT[theme];
  let best = { all: [] as One[], score: -Infinity };
  for (let start = 0; start < 16; start++) {
    let now = hues.map((hue): One => ({ hue, L: a + (b - a) * random() })), at = score(now, theme);
    for (let step = 0, size = 1; step < 1200; step++, size = 1 - step / 1300) {
      const i = Math.floor(random() * now.length), next = now.map((f) => ({ ...f }));
      next[i].hue = Math.min(NEAR[i] + REACH, Math.max(NEAR[i] - REACH, next[i].hue + (random() - 0.5) * 16 * size));
      next[i].L = Math.min(b, Math.max(a, next[i].L + (random() - 0.5) * 0.16 * size));
      const s = score(next, theme);
      if (s > at) { now = next; at = s; }
    }
    if (at > best.score) best = { all: now, score: at };
  }
  return best;
}
const hex = (c: Vec) => `#${oklabToLinear(c).map((x) => { const v = Math.min(1, Math.max(0, x)), s = v <= 0.0031308 ? 12.92 * v : 1.055 * v ** (1 / 2.4) - 0.055; return Math.round(s * 255).toString(16).padStart(2, "0"); }).join("")}`;
const light = fit("light"), dark = fit("dark", light.all.map((f) => f.hue));
const list = (all: One[]) => TOPICS.map((t, i) => `--topic-${t.id}: ${hex(full(all[i].L, all[i].hue))};`).join(" ");
const css = `/* Written by scripts/topic-colours.ts. */
:root { ${list(light.all)} }
:root[data-theme="dark"] { ${list(dark.all)} }
@media (prefers-color-scheme: dark) { :root:not([data-theme="light"]) { ${list(dark.all)} } }
${TOPICS.map((t) => `[data-topic="${t.id}"] { --topic: var(--topic-${t.id}); }`).join("\n")}
`;
console.log(css);
for (const [theme, { all }] of [["light", light], ["dark", dark]] as const) { const d = distances(all, theme).sort((x, y) => x.ratio - y.ratio)[0]; console.log(`${theme}: hues ${all.map((f) => Math.round(f.hue)).join(", ")}. The closest pair is ${d.a} and ${d.b} in ${d.v} sight, at ${d.ratio.toFixed(2)} of the floor.`); if (d.ratio < 1) process.exitCode = 1; }
if (process.argv[2] === "--check") { if (readFileSync(FILE, "utf8") !== css) { console.error("src/styles/topics.css is not what the script writes"); process.exit(1); } } else writeFileSync(FILE, css);
