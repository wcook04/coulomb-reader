// A picture that shows the way of the moving point: node --experimental-strip-types tools/live_look.mjs NAME OUT.png [FOLDER]
// For each row of the figure the drawing once more, with the place of the point in every panel in the middle of each stop (1, 2, ...) and of each side (1+, 2+, ...).
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { open } from "./browser.mjs";
import { rest, row, rows, spot } from "../src/read/live.ts";
const [name, out, folder = join(import.meta.dirname, "../../edition/figures")] = process.argv.slice(2), l = JSON.parse(readFileSync(join(folder, `${name}.live.json`), "utf8"));
const svg = readFileSync(join(folder, `${name}.svg`), "utf8"), r = rest(l), b = await open(), wide = Math.min(1500, l.box[2] * 3);
const over = (of) => l.tracks.filter((t) => row(t) === of).map((t, j) => [...l.stops.map((s, k) => [`${s.n.replace(/\$/g, "")}`, k + r / 2, true]), ...l.sides.map((_, k) => [`${l.stops[k].n.replace(/\$/g, "")}+`, k + (1 + r) / 2, false])].map(([n, t0, stop]) => { const [x, y] = spot(l, t, t0); return `<circle cx="${x}" cy="${y}" r="5.2" fill="${stop ? "#fff" : ["#ffd0ef", "#cfe3ff", "#d8f5d0"][j % 3]}" stroke="#c0107e" stroke-width=".8"/><text x="${x}" y="${y + 2}" font-size="5.6" text-anchor="middle" font-family="Arial">${n}</text>`; }).join("")).join("");
const p = await b.newPage({ viewport: { width: Math.round(wide), height: 400 } }), id = (s, k) => s.replace(/\bid="/g, `id="k${k}`).replace(/href="#/g, `href="#k${k}`).replace(/url\(#/g, `url(#k${k}`);
await p.setContent(`<style>body{margin:0;background:#fff} .s-ink{stroke:#1b1b1f}.f-ink{fill:#1b1b1f}.s-lagone{stroke:#7e4408}.f-lagone{fill:#7e4408}.s-lagtwo{stroke:#2fa57a}.f-lagtwo{fill:#2fa57a}.s-lagthree{stroke:#1c40a6}.f-lagthree{fill:#1c40a6}[class^=f-disk]{fill:#fcf0b4}[class^=s-disk]{stroke:#f0c63a}[class^=f-faint]{fill:#9a9aa2}[class^=s-faint]{stroke:#9a9aa2}[class^=s-red]{stroke:#e02331}[class^=s-mark]{stroke:#a8107e}[class^=f-mark]{fill:#a8107e}[class^=s-node]{stroke:#8a63c4}svg{display:block;width:100%}</style>` + rows(l).map((of, k) => `<div>${id(svg.slice(svg.indexOf("<svg")), k).replace("</svg>", `<g>${over(of)}</g></svg>`)}</div>`).join(""));
await p.screenshot({ path: out, fullPage: true }); await b.close(); console.log(out);
