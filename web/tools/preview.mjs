// The picture that a link to the site shows, 1200 × 630: the first screen without the bar, with the title, the abstract and its explanation on it.
//   node tools/preview.mjs     (with the site running)
import { fileURLToPath } from "node:url";
import { open, SITE } from "./browser.mjs";
// The page is laid out 1320 pixels wide and drawn at 1200.
const b = await open(), page = await b.newPage({ viewport: { width: 1320, height: 693 }, deviceScaleFactor: 1200 / 1320, colorScheme: "light", reducedMotion: "reduce" });
await page.goto(SITE, { waitUntil: "networkidle" }); await page.waitForSelector(".pane .note");
await page.addStyleTag({ content: `:root { --bar-over: 0px !important; } .topbar, .sec:not([data-section="abstract"]), .pane__close, .pane__bar { display: none !important; }
  .paper { padding-top: 1.6rem !important; } .top h1 { font-size: 2.3rem !important; }` });
await page.evaluate(() => scrollTo(0, 0)); await page.waitForTimeout(700);
await page.screenshot({ path: process.argv[2] ?? fileURLToPath(new URL("../public/link-preview.png", import.meta.url)) });
await b.close();
