# The reader

Open a passage in the funnel edition or the authors’ paper. Select a marked phrase to see the corresponding Lean declaration and how it compares with that passage. The pane also shows the explanation, definitions, dependencies and, where available, the detailed version and the changes to the paper. The `?` at the top right starts a tour of about 40 seconds.

## Run it

Use Node.js 22.12 or later, npm and Python 3. Python 3.12 works with these scripts. For a fresh checkout, start with [Build it](../README.md#build-it) in the repository root. The first four commands fetch the pinned paper, install the web dependencies and Playwright Chromium, and build the texts and PDFs with Pandoc, Tectonic and Poppler. The phrase checker needs both texts.

Once the texts exist, start the server from `web/`.

```sh
npm run dev
```

Open `http://127.0.0.1:5302/#/1.1.2-2` for the lemma on branched covers. Switch to the authors’ paper to see the corresponding paragraph, `o1.1.2-3`. Set `PORT` to use another local port. The server binds to the loopback address. The site includes copies of the Lean files in this checkout.

To share a particular comparison locally, select a marked phrase and copy the address. For example, [the last comparison in Theorem 1.7](http://127.0.0.1:5302/#/1.2-6?t=lean&p=1.2-6~2) opens at the hypothesis that the Coulomb branch is smooth. The address keeps the selected phrase even when the authors discuss several claims in one paragraph.

Open a follow-up question to give that answer its own address. Try [why there is a stop only at u = ∞](http://127.0.0.1:5302/#/1.2-9?a=1.2-9~1) or [the authors’ abstract](http://127.0.0.1:5302/#/oabstract-1?a=abstract-2~0). After following a definition, use Back to return to the open answer.

## Edit a passage note

1. Find the passage ID of the funnel edition in [content/notes](content/notes). The part names follow [the TeX files](../edition/short/parts). For example, `1.1.2-2` is in `1.json`. The two opening entries in `0.json` are `abstract-1` and `abstract-2`.
2. For each point, quote a short, distinct phrase in `words` and explain the step it leaves to the reader. Use `content/changes.json` to find the corresponding authors’ passages in `public/data/original.json`. Quote their exact wording in `originalWords` where it applies.
3. Read the declaration in [the Lean sources](../lean/CoulombFloer). Give its full name in `lean.name`, its mathematical content in `lean.says` and the precise comparison in `lean.differs`. Add definition links in `symbols` and give a reason for each dependency in `uses` or `usedBy`.
4. Run the checks below. Inspect the highlighted words in both texts and follow the definition and graph links. Have a second reader compare the explanation with the paper and the Lean source.

## Check the result

```sh
python3 ../tools/notes.py 1
npm run records
npm run build
```

The first command checks one part. Replace `1` with another part such as `8b` or use `all`. The second checks all notes and rebuilds the reader data and [Literature Links](../literature-links/README.md). Run it after editing a note while the server is running. The page reads the generated `content/joined.json`.

`npm run dev`, `npm test` and `npm run build` each run `records` first. The build then checks TypeScript, runs Vitest and writes the site to `dist/`. The web checks read Lean source as text. See [the Lean guide](../lean/README.md) for proof checking.

With the local server running, use a second terminal in `web/` for the browser checks. The tools launch isolated Playwright Chromium. For a different port, set `SITE` to the local base address including the final slash. The test browser hides scroll bars. `BARS=1` shows them, as macOS does with a mouse attached.

```sh
node tools/passages.mjs 1.1.2-2
node tools/passages.mjs
node --experimental-strip-types tools/check.mjs
```

The first command exercises the example in both texts. The passage check opens each follow-up answer and checks that the maths renders and fits the pane. Without IDs the passage check covers every passage on a laptop and a sample on a phone. The last command checks layout, navigation, keyboard controls and both colour schemes at eight window sizes.

`node tools/tour.mjs` plays the tour at five sizes. It checks that every step shows, that the card covers nothing lit, and that the reader is back in the same place afterwards. Add `OUT=folder` for pictures of it. `ONLY=places node tools/tour.mjs` goes through the steps at 26 window sizes and checks only where the card stands.

To check every passage in both texts on both laptop and phone, pass all the IDs from the joined records. Each browser check runs in turn.

```sh
node tools/passages.mjs $(node -p "Object.keys(require('./content/joined.json').records).join(' ')")
```
