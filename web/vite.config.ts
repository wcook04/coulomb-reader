import { existsSync, readdirSync, readFileSync } from "node:fs";
import { extname, join, relative } from "node:path";
import { fileURLToPath } from "node:url";
import { defineConfig, type Plugin } from "vite";
import react from "@vitejs/plugin-react";
import { packNotes, typesetAll } from "./scripts/typeset.ts";
import { ADDRESS, AUTHORS, DESCRIPTION, PLAIN, SITE_NAME, TITLE } from "./src/copy.ts";

const HERE = fileURLToPath(new URL(".", import.meta.url));
/** The words of index.html come from src/copy.ts. */
const words = (): Plugin => ({
  name: "words",
  transformIndexHtml: (html) => {
    const text: Record<string, string> = { TITLE, SITE_NAME, DESCRIPTION, AUTHORS, IMAGE: PLAIN.image, WITHOUT: PLAIN.without, PDF: PLAIN.pdf, ON_ARXIV: PLAIN.arxiv, SITE: ADDRESS.site, ARXIV: ADDRESS.arxiv };
    return html.replace(/\{\{(\w+)\}\}/g, (_, k: string) => text[k].replace(/&/g, "&amp;").replace(/"/g, "&quot;").replace(/</g, "&lt;"));
  },
});
/** Formulas in notes, graph explanations and descriptions of the Lean code are typeset here, so that KaTeX itself is not sent to the reader. */
const notes = (): Plugin => ({
  name: "notes", enforce: "pre",
  transform(code, id) {
    if (id.endsWith("/content/joined.json")) return { code: JSON.stringify(packNotes(JSON.parse(code))), map: null };
    if (/\/content\/(notes\/[^/]+|changes|lean|graph|aligned|glossary)\.json$/.test(id)) return { code: JSON.stringify(typesetAll(JSON.parse(code))), map: null };
  },
});
/** `virtual:drawings` has the file and the size of every drawing in public/figures, so that a figure keeps its place before it arrives. */
const drawings = (): Plugin => {
  const ID = "\0virtual:drawings", folder = join(HERE, "public/figures");
  const size = (file: string): [number, number] => {
    if (extname(file) === ".png") { const b = readFileSync(file); return [b.readUInt32BE(16), b.readUInt32BE(20)]; }
    const box = /viewBox="([^"]+)"/.exec(readFileSync(file, "utf8").slice(0, 2000))?.[1].trim().split(/[\s,]+/).map(Number);
    return box ? [box[2], box[3]] : [4, 3];
  };
  const all = () => !existsSync(folder) ? {} : Object.fromEntries(
    (readdirSync(folder, { recursive: true }) as string[]).filter((f) => /\.(svg|png)$/.test(f)).sort().map((f) => {
      const file = join(folder, f), [w, h] = size(file);
      const name = relative(folder, file).replace(/\.(svg|png)$/, "");
      // Descriptions of a redrawn panel can mention edits absent in the authors' version.
      const description = join(HERE, "../edition/figures", name + ".json");
      const alt: string | undefined = !name.includes("/") && existsSync(description)
        ? JSON.parse(readFileSync(description, "utf8")).alt : undefined;
      const live = (!name.includes("/") && existsSync(join(LIVE, name + ".live.json"))) || undefined;
      return [name, { file: relative(folder, file), w, h, alt, live }];
    }));
  return {
    name: "drawings", resolveId: (id) => (id === "virtual:drawings" ? ID : undefined), load: (id) => (id === ID ? `export default ${JSON.stringify(all())}` : undefined),
    configureServer(server) { server.watcher.add(folder); const again = (f: string) => { if (!f.startsWith(folder)) return; const m = server.moduleGraph.getModuleById(ID); if (m) server.moduleGraph.invalidateModule(m); }; for (const e of ["add", "change", "unlink"] as const) server.watcher.on(e, again); },
  };
};
/** `virtual:live` has the ways of the moving points, from edition/figures/NAME.live.json (tools/live.py), with their words typeset. */
const LIVE = process.env.LIVE ?? join(HERE, "../edition/figures");
const live = (): Plugin => ({
  name: "live", resolveId: (id) => (id === "virtual:live" ? "\0virtual:live" : undefined),
  load: (id) => (id === "\0virtual:live" ? `export default ${JSON.stringify(Object.fromEntries(readdirSync(LIVE).filter((f) => f.endsWith(".live.json")).sort().map((f) => [f.slice(0, -10), typesetAll(JSON.parse(readFileSync(join(LIVE, f), "utf8")))])))}` : undefined),
});
/** `licences.txt`: the notice of this edition, and the licence of every library and typeface that the page sends to its readers. */
const licences = (): Plugin => ({
  name: "licences", apply: "build",
  generateBundle(_, bundle) {
    const read = (file: string) => readFileSync(file, "utf8").trim(), modules = join(HERE, "node_modules"), names = new Set(Object.keys(JSON.parse(read(join(HERE, "package.json"))).dependencies));
    for (const chunk of Object.values(bundle)) if (chunk.type === "chunk") for (const id of chunk.moduleIds) { const name = /.*\/node_modules\/((?:@[^/]+\/)?[^/]+)\//.exec(id)?.[1]; if (name) names.add(name); }
    const texts = [...names].sort().map((name) => {
      const folder = join(modules, name), { version, license } = JSON.parse(read(join(folder, "package.json"))), file = readdirSync(folder).find((f) => /^licen[cs]e/i.test(f));
      if (!file) this.error(`The package ${name} has no licence file for licences.txt`);
      // The package of Source Sans 3 has the licence with Google's name only. The font itself names its owner.
      const owner = name.endsWith("/source-sans-3") ? "© 2023 Adobe (http://www.adobe.com/), with Reserved Font Name 'Source'.\n\n" : "";
      return `${name} ${version} (${license})\n\n${owner}${read(join(folder, file!))}`;
    });
    const mono = read(join(HERE, "src/lean/fonts/OFL.txt")), ofl = mono.slice(mono.indexOf("This Font Software is licensed")), vite = join(modules, "vite");
    // The copyright lines are those in the font files of KaTeX.
    const katex = "Copyright (c) 2009-2010, Design Science, Inc. (<www.mathjax.org>)\nCopyright (c) 2014-2018 Khan Academy (<www.khanacademy.org>),\nwith Reserved Font Names KaTeX_AMS, KaTeX_Caligraphic, KaTeX_Fraktur, KaTeX_Main, KaTeX_Math, KaTeX_SansSerif,\nKaTeX_Script, KaTeX_Size1, KaTeX_Size2, KaTeX_Size3, KaTeX_Size4 and KaTeX_Typewriter.";
    const source = [
      read(join(HERE, "../NOTICE")), ...texts, `The fonts of KaTeX (OFL-1.1)\n\n${katex}\n\n${ofl}`, `Lean Reader Mono (OFL-1.1)\n\n${mono}`,
      `The loader of scripts from vite ${JSON.parse(read(join(vite, "package.json"))).version} (MIT)\n\n${read(join(vite, "LICENSE.md")).split("# Licenses of bundled dependencies")[0].replace(/^[\s\S]*?(?=MIT License)/, "").trim()}`,
      `The code of this website and the schema of Literature Links (Apache-2.0)\n\n${read(join(HERE, "../LICENSE"))}`,
    ].join(`\n\n${"-".repeat(72)}\n\n`) + "\n";
    this.emitFile({ type: "asset", fileName: "licences.txt", source });
  },
});
export default defineConfig({
  base: "./",
  plugins: [notes(), react(), words(), drawings(), live(), licences()],
  build: { outDir: "dist", emptyOutDir: true, target: "es2022" },
  server: { host: "127.0.0.1", port: Number(process.env.PORT ?? 5302), strictPort: true },
});
