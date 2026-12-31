// The browser that the tools here drive, and the address of the running site.
import { existsSync, readdirSync } from "node:fs";
import { homedir } from "node:os";
import { join } from "node:path";
import { chromium } from "playwright-core";

export const SITE = process.env.SITE ?? "http://127.0.0.1:5302/";
const ROOT = join(homedir(), "Library/Caches/ms-playwright");
/** The folder of the newest installed browser whose name begins like this. Without one, Playwright looks for its own. */
const newest = (name) => join(ROOT, existsSync(ROOT) ? readdirSync(ROOT).filter((f) => f.startsWith(name)).sort((a, b) => a.length - b.length || a.localeCompare(b)).at(-1) ?? "none" : "none");
/** The first file under a folder whose path fits. */
function find(folder, fits, deep = 5) {
  if (!existsSync(folder)) return;
  const all = readdirSync(folder, { withFileTypes: true });
  for (const f of all) if (f.isFile() && fits(join(folder, f.name))) return join(folder, f.name);
  for (const f of all) if (f.isDirectory() && deep > 0 && f.name !== "Frameworks") { const x = find(join(folder, f.name), fits, deep - 1); if (x) return x; }
}
/** Whether a page is drawn at all. After a change of the displays, macOS can leave the small browser without a single frame. */
async function draws(browser) {
  const page = await browser.newPage(), late = new Promise((r) => setTimeout(() => r(false), 2000));
  const yes = await Promise.race([page.evaluate(() => new Promise((r) => requestAnimationFrame(() => r(true)))), late]);
  await Promise.race([page.close(), new Promise((r) => setTimeout(r, 500))]);
  return yes;
}
export async function open() {
  // Drawn without the graphics processor, so that the pictures do not wait when another program is using it.
  const args = ["--disable-gpu"];
  // BARS=1 shows the scroll bars, which Playwright hides. macOS always shows them while a mouse is attached.
  const ignoreDefaultArgs = process.env.BARS ? ["--hide-scrollbars"] : [];
  // BROWSER is the path of another Chromium, for when the folder above is on a slow or missing disk.
  if (process.env.BROWSER) return chromium.launch({ ignoreDefaultArgs, args: [...args, "--headless=new"], executablePath: process.env.BROWSER });
  const small = await chromium.launch({ ignoreDefaultArgs, args, executablePath: find(newest("chromium_headless_shell-"), (f) => f.endsWith("headless-shell")) });
  if (await draws(small)) return small;
  void small.close().catch(() => undefined);
  return chromium.launch({ ignoreDefaultArgs, args: [...args, "--headless=new"], executablePath: find(newest("chromium-"), (f) => f.includes("/Contents/MacOS/")) });
}
