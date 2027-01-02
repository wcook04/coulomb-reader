// Plays the guided tour of the running site from beginning to end, and checks it.
//   node tools/tour.mjs [size ...]     sizes such as 1440x900 (default: five of them); a width under 600 is a phone
//   OUT=folder    keeps a picture of the page every EVERY milliseconds (default 800)
//   AT=address    where the reader is when the tour starts (default #/3.5-1)
//   DARK=1        by night
//   ONLY=film     only the film, or leave (ends it half way, from several places), still (with less movement) or places (goes through the
//                 steps with the arrow key and looks where the card stands, at many window sizes). They can run side by side.
// Every step must show, with nothing lit under the card and the card inside the window. At the end the address, the line at the top, the
// pane and the focus must be as they were, also when the reader leaves the tour with Back or Escape, began it from another place, or
// asked for less movement.
import { mkdirSync } from "node:fs";
import { join } from "node:path";
import { open, SITE } from "./browser.mjs";

const sizes = process.argv.slice(2).length ? process.argv.slice(2) : ["2560x1440", "2000x1040", "1440x900", "1440x790", "390x844"];
const { OUT, AT = "#/3.5-1", DARK, EVERY = 800, ONLY } = process.env;
const STEPS = 8;   // as many as src/tour/steps.ts has
const browser = await open(), faults = [];

/** On a busy computer the page can still be moving to its place: until it stood still for half a second there is nothing to compare. */
const rest = async (page) => {
  for (let n = 0, was = "", same = 0; n < 40 && same < 4; n++) {
    const is = await page.evaluate(() => [...document.querySelectorAll(".blk")].slice(0, 400).find((b) => b.getBoundingClientRect().top > 60)?.getBoundingClientRect().top + "|" + scrollY);
    same = is === was ? same + 1 : 0; was = is;
    await page.waitForTimeout(125);
  }
};
/** The page as a reader finds it. The sections above can have taken other heights meanwhile, so the place is the first passage that begins in the window. */
const found = async (page) => (await rest(page), page.evaluate(() => {
  const pane = document.querySelector(".pane"), bar = document.querySelector(".topbar").getBoundingClientRect().bottom;
  const first = [...document.querySelectorAll(".blk")].find((b) => b.getBoundingClientRect().top > bar);
  return { hash: location.hash, first: first.id, top: Math.round(first.getBoundingClientRect().top), from: history.state?.from, pane: pane && `${pane.dataset.at} ${pane.dataset.tab}`, focus: document.activeElement?.className };
}));
const compare = (says, what, was, is) => {
  for (const k of ["hash", "from", "pane", "first"]) if (was[k] !== is[k]) says(`${what}: ${k} was ${was[k]} and is ${is[k]}`);
  if (Math.abs(was.top - is.top) > 3) says(`${what}: ${was.first} stood at ${was.top} and stands at ${is.top}`);
  if (!String(is.focus).includes("topbar__tour")) says(`${what}: the focus is on “${is.focus}”`);
};
const stage = (page) => page.evaluate(() => {
  const card = document.querySelector(".tour");
  if (!card) return null;
  const box = (e) => { const b = e.getBoundingClientRect(); return [b.left, b.top, b.width, b.height].map(Math.round); };
  return { title: card.querySelector("h2").textContent, up: !card.hasAttribute("data-waiting"), side: card.dataset.side, card: box(card), rings: [...document.querySelectorAll(".tour-ring")].filter((e) => !e.hidden).map(box), line: document.querySelector(".tour-edge").style.display !== "none", hash: location.hash, tab: document.querySelector(".pane")?.dataset.tab };
});

async function fresh(size) {
  const [width, height] = size.split("x").map(Number), phone = width < 600, says = (what) => faults.push(`${size}: ${what}`);
  const context = await browser.newContext({ viewport: { width, height }, colorScheme: DARK ? "dark" : "light", hasTouch: phone, isMobile: phone }), page = await context.newPage();
  page.on("pageerror", (e) => says(`error ${e}`));
  return { page, context, says, width, height };
}
async function film(size) {
  const { page, context, says, width, height } = await fresh(size), out = OUT && join(OUT, `${size}${DARK ? "-dark" : ""}`);
  if (out) mkdirSync(out, { recursive: true });
  await page.goto(`${SITE}${AT}`); await page.waitForSelector(".blk"); await page.waitForTimeout(2500);
  const before = await found(page), began = Date.now(), steps = [];
  if (out) await page.screenshot({ path: join(out, "00-before.png") });
  await page.click(".topbar__tour");
  let shot = 0, seen = false;
  while (Date.now() - began < 90000) {
    const now = await stage(page);
    if (!now) { if (seen) break; await page.waitForTimeout(60); continue; }
    seen = true;
    if (now.up) {
      if (steps.at(-1)?.title !== now.title) { steps.push({ ...now, at: Date.now() - began, n: 0 }); shot = 0; }
      const step = steps.at(-1), [x, y, w, h] = now.card, since = Date.now() - began - step.at;
      // The card and the rings move to their places in the first moment of a step.
      if (since > 900) {
        if (x < 0 || y < 0 || x + w > width + 1 || y + h > height + 1) step.outside = now.card;
        for (const [a, b, c, d] of now.rings) if (x < a + c - 7 && a + 7 < x + w && y < b + d - 7 && b + 7 < y + h) step.covers = [now.card, [a, b, c, d]];
      }
      if (out && since >= shot * EVERY) { shot = Math.floor(since / EVERY) + 1; await page.screenshot({ path: join(out, `${String(steps.length).padStart(2, "0")}-${String.fromCharCode(97 + step.n++)}.png`) }); }
      if (await page.evaluate(() => document.querySelector(".tour__next")?.textContent === "Done") && since > 6500) { await page.click(".tour__next"); }
    }
    await page.waitForTimeout(50);
  }
  await page.waitForTimeout(1500);
  const after = await found(page);
  if (out) await page.screenshot({ path: join(out, "99-after.png") });
  for (const s of steps) {
    if (s.outside) says(`“${s.title}”: the card is outside the window at ${s.outside}`);
    if (s.covers) says(`“${s.title}”: the card ${s.covers[0]} covers the lit ${s.covers[1]}`);
    console.log(`${size}  ${(s.at / 1000).toFixed(1).padStart(5)} s  ${s.title.padEnd(26)} card ${s.card} ${s.side}  lit ${s.rings.map((r) => r.join()).join(" | ")}${s.line ? "  line" : ""}  ${s.hash}`);
  }
  if (steps.length !== STEPS) says(`${steps.length} steps were shown`);
  compare(says, "after the tour", before, after);
  await context.close();
}
/** Back leaves the tour from the middle, and so does Escape, from wherever the reader began. */
async function leaves(size) {
  const { page, context, says, width } = await fresh(size);
  const starts = [["a held passage", AT, () => page.goBack()], ["the top of the page", "#/", () => page.keyboard.press("Escape")], ["the authors’ text", "#/o5.3-9?t=graph", () => page.goBack()], ["a closed pane", "#/", () => page.keyboard.press("Escape"), true]];
  for (const [name, at, leave, shut] of starts) {
    if (shut && width <= 896) continue;
    await page.goto("about:blank"); await page.goto(`${SITE}${at}`); await page.waitForSelector(".blk"); await page.waitForTimeout(1200);
    if (shut) { await page.evaluate(() => scrollTo(0, 5000)); await page.waitForTimeout(500); await page.click(".pane__close"); await page.waitForTimeout(700); }
    const was = await found(page);
    await page.click(".topbar__tour"); await page.waitForSelector(".tour:not([data-waiting])"); await page.waitForTimeout(700);
    for (let n = 0; n < 3; n++) { await page.keyboard.press("ArrowRight"); await page.waitForTimeout(700); }
    await leave(); await page.waitForTimeout(1300);
    if (await page.$(".tour")) says(`from ${name}: the tour is still there`);
    compare(says, `from ${name}`, was, await found(page));
  }
  await context.close();
}
/** With less movement the reader goes on by hand, and each step stands at once. */
async function still() {
  const says = (what) => faults.push(`less movement: ${what}`), context = await browser.newContext({ viewport: { width: 1280, height: 800 }, reducedMotion: "reduce" }), page = await context.newPage(), titles = [];
  page.on("pageerror", (e) => says(`error ${e}`));
  await page.goto(`${SITE}${AT}`); await page.waitForSelector(".blk"); await page.waitForTimeout(1500);
  const before = await found(page);
  await page.keyboard.press("?");
  for (let n = 0; n < STEPS; n++) {
    await page.waitForSelector(".tour:not([data-waiting])", { timeout: 5000 }); await page.waitForTimeout(1500);
    titles.push(await page.evaluate(() => document.querySelector(".tour h2").textContent));
    const last = await page.evaluate(() => document.querySelector(".tour__next").textContent === "Done");
    await page.keyboard.press("Enter"); await page.waitForTimeout(500);
    if (last) break;
  }
  await page.waitForTimeout(1200);
  if (new Set(titles).size !== STEPS) says(`the steps were ${titles.join(", ")}`);
  compare(says, "after the tour", before, await found(page));
  await context.close();
}
/** Where the card stands at every step, at the window sizes of common screens: it must cover nothing lit. */
const WINDOWS = ["1000x700", "1050x800", "1100x640", "1180x820", "1280x600", "1280x720", "1280x800", "1366x650", "1366x768", "1440x700", "1440x790", "1440x900", "1512x860", "1536x730", "1600x900", "1680x930", "1728x990", "1920x950", "1920x1080", "2000x1040", "2560x1313", "360x640", "390x844", "412x915", "768x1024", "820x1180"];
async function places(size) {
  const { page, context, says, width, height } = await fresh(size), sides = [];
  await page.goto(`${SITE}#/`); await page.waitForSelector(".blk"); await page.waitForTimeout(900);
  await page.click(".topbar__tour");
  for (let n = 0; n < STEPS; n++) {
    await page.waitForFunction((n) => { const card = document.querySelector(".tour"); return card && !card.hasAttribute("data-waiting") && card.querySelectorAll(".tour__dots [data-done]").length === n; }, n, { timeout: 8000 });
    let now = await stage(page);
    for (let same = 0, tries = 0; same < 3 && tries < 20; tries++) {
      await page.waitForTimeout(150);
      const next = await stage(page);
      same = JSON.stringify([next?.card, next?.rings]) === JSON.stringify([now?.card, now?.rings]) ? same + 1 : 0; now = next;
    }
    if (!now) { says(`the tour ended before step ${n + 1}`); break; }
    const [x, y, w, h] = now.card; sides.push(now.side);
    if (x < 0 || y < 0 || x + w > width + 1 || y + h > height + 1) says(`“${now.title}”: the card is outside the window at ${now.card}`);
    for (const [a, b, c, d] of now.rings) {
      const over = Math.min(x + w, a + c - 7) - Math.max(x, a + 7), down = Math.min(y + h, b + d - 7) - Math.max(y, b + 7);
      if (over > 0 && down > 0) says(`“${now.title}”: the card ${now.card} covers ${over} by ${down} of the lit ${[a, b, c, d]}`);
    }
    if (n < STEPS - 1) await page.keyboard.press("ArrowRight");
  }
  console.log(`${size.padStart(9)}  ${sides.join(", ")}`);
  await context.close();
}
const job = (name, run) => run().catch((e) => faults.push(`${name}: ${e.message.split("\n")[0]}`)), jobs = [];
if (!ONLY || ONLY === "film") jobs.push(...sizes.map((x) => job(x, () => film(x))));
if (!ONLY || ONLY === "leave") jobs.push(...sizes.map((x) => job(x, () => leaves(x))));
if (!ONLY || ONLY === "still") jobs.push(job("less movement", still));
if (ONLY === "places") {
  const queue = process.argv.slice(2).length ? [...sizes] : [...WINDOWS];
  jobs.push(...Array.from({ length: 4 }, async () => { while (queue.length) { const x = queue.shift(); await job(x, () => places(x)); } }));
}
await Promise.all(jobs);
await browser.close();
console.log(faults.length ? `${faults.length} faults\n${faults.join("\n")}` : `${ONLY ?? "tour"}: no faults at ${ONLY === "still" ? "1280x800" : ONLY === "places" && !process.argv[2] ? `${WINDOWS.length} window sizes` : sizes.join(", ")}.`);
process.exit(faults.length ? 1 : 0);
