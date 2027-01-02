# How the reader is put together

[Run the reader](README.md) from `web/`. The generated files are not in the repository. The build copies the full text of the linked Lean files into the site. Use public mathematical sources in notes.

## The screen

The funnel edition opens first. The switch to the authors’ paper keeps the corresponding passage in view, or a nearby passage for added material. When several passages correspond to a numbered statement, the switch prefers the same kind and number. From an authors’ passage it leads to the passage whose note stands beside it. For example, Theorem 1.7 at `1.2-6` opens at `o1.2-6` even though its introductory paragraph comes first in the source list. Switching straight back returns to the starting point. The address includes the passage and, when needed, the tab. Try `#/1.1.2-2?t=lean` and `#/o1.1.2-3`.

Selecting a phrase gives it a shareable address. For example, `#/o1.2-6?t=lean&p=1.2-6~2` opens the comparison for the smoothness hypothesis in the authors’ theorem. The `p` value uses the passage ID of the note in the funnel edition and the point's zero-based position in that note. The position stays the same when the authors’ quotations appear first. An absent or unrecognized point opens the first comparison. On a wide screen, switching editions keeps the point if the destination passage includes it. On a narrow screen, the switch closes the sheet so the reader can see the corresponding text.

Opening a follow-up question holds the passage and updates the address. Copy `#/oabstract-1?a=abstract-2~1` to reopen the abstract’s second answer in the authors’ edition. The `a` value uses the passage ID of the note in the funnel edition and the answer’s zero-based position. Other open answers stay in the pane. Both selections can be kept in the address while changing tabs. An unavailable answer leaves the note to open as usual. On a wide screen, switching editions keeps the answer when the destination has the same note.

The pane follows the reading line in **Auto select** and stays with a held passage in **Manual**. On narrow screens it opens as a sheet. Tabs appear in this order when they have content.

- **Explanation** gives one to four points, each for a marked phrase. Select the bold opening to locate the phrase. Select the phrase in the text or the point’s **Lean** button to read the comparison. A phrase whose point has no Lean opens this tab. Existing references keep their own destinations.
- **Detailed version** shows the passages in which the steps of this one are written out. Words with a dashed line in the text name such a step. Press them to open the tab at the passage that carries it out, for example `#/3.5-2?t=full&f=3.5-17`. The same words stand above that passage, and a press on them shows their place in the text. The links of the detailed version lead back to the funnel edition.
- **Graph** shows what this passage uses, what uses it and why. **Whole proof** follows the principal statements of the argument.
- **Changes** appears in the funnel edition for a recorded change or explanation. It has the kinds of change, the reason and the authors’ passage. Its sentences light together with those of the text that say the same.
- **Lean** keeps a separate comparison for each point that has one, even if two points use the same declaration. One line says whether the code is a proof, a statement without a proof or a definition. A long comment in the code is folded to its first line. The source link opens the local file at the declaration.

**Show changes**, or the key `c`, marks every sentence that was added, reworded or corrected. `content/aligned.json` pairs the sentences of the two texts, and [changed.ts](src/read/changed.ts) reads it. The pairs were made by reading, since most sentences were rewritten. `node --experimental-strip-types tools/aligned.mjs list PART` numbers the sentences of a part. A change in the text that adds or removes a sentence needs its entry there, and a unit test fails without it. `c=1` in an address shows the changes.

**The glossary** is `content/glossary.json`. `python3 tools/glossary.py` checks it. [terms.ts](src/read/terms.ts) marks the first use of a term in each passage and note, and [Tip.tsx](src/read/Tip.tsx) draws the card. The key `g` opens the whole glossary.

**The address** names the passage that is held, or after `s=` the one that the reader is at. The switch between the texts, or the key `e`, adds one entry to the history, so that Back returns to the text that was left.

**The tour** starts from the `?` at the top right or with the key `?`. Its nine steps run by themselves on the real page: a drawn pointer drags a strand, presses dashed words and a marked phrase, opens a definition, opens the graph and the changes, switches the text and reads a figure. A click or an arrow key goes on, and Escape ends it. The page then returns to the line, the tab and the text where the reader was.

## Who owns what

| Change | Edit here | How the reader uses it |
| --- | --- | --- |
| Authors’ paper | The pinned inputs come from [fetch.sh](../tools/fetch.sh). | [text.py](../tools/text.py) reads the TeX and maps the passages to the PDF. |
| Funnel edition, detailed version and correspondence | [Short parts](../edition/short/parts), [short changes](../edition/short/changes), [detailed parts](../edition/sections/parts) and [figures](../edition/figures) | [layers.py](../tools/layers.py) builds the PDFs, `public/data/{funnel,original}.json`, `public/data/full/`, `public/figures/` and `content/changes.json`. In the short parts `\full[ID]{words}` marks the words that name a step. ID is a passage of the detailed text and must stand in the `full` list of this passage in the changes. |
| Explanations, local dependencies and notation | [content/notes](content/notes) and [content/sources.json](content/sources.json) | [reader.py](../tools/reader.py) combines these with the texts, changes, graph and Lean sources. |
| Main argument, stated dependencies and citations | [content/graph.json](content/graph.json) | The graph supplies the principal statements and proof dependencies. Notes can explain these dependencies and add links between passages. |
| Lean declarations and existing links by label | [Lean sources](../lean/CoulombFloer), [declarations.json](../literature-links/declarations.json) and [library.json](../literature-links/library.json) | [links.py](../tools/links.py) builds `content/joined.json`, local source pages in `public/data/lean/`, the label index `content/lean.json` and `../literature-links/coulomb.jsonl`. |
| Selection, navigation and tabs | [Read.tsx](src/read/Read.tsx), [content.ts](src/read/content.ts), [twin.ts](src/read/twin.ts) and [place.ts](src/place.ts) | [Pane.tsx](src/read/Pane.tsx) hosts the tabs. [NoteTab.tsx](src/read/NoteTab.tsx), [GraphTab.tsx](src/graph/GraphTab.tsx) and [LeanTab.tsx](src/lean/LeanTab.tsx) share the selected passage. |
| Detailed text, changes and figures | [FullTab.tsx](src/read/FullTab.tsx), [ChangesTab.tsx](src/read/ChangesTab.tsx) and [Figure.tsx](src/read/Figure.tsx) | [pieces.ts](src/read/pieces.ts) recognises whole formulas. [guide.ts](src/read/guide.ts) selects parts of a drawing. |
| The tour | [steps.ts](src/tour/steps.ts) | Each step has an address, what it lights and what the pointer presses there. Its words are under `TOUR` in [copy.ts](src/copy.ts). [Tour.tsx](src/tour/Tour.tsx) plays the steps, and [tour.mjs](tools/tour.mjs) checks them. |
| Display and wording | [copy.ts](src/copy.ts), [styles](src/styles), [topics.ts](src/read/topics.ts) and [strands](src/strands) | [Vite](vite.config.ts) supplies page text and drawing sizes. [typeset.ts](scripts/typeset.ts) renders the note formulas with macros from [edition.sty](../edition/edition.sty). |

Edit the source files. Running `npm run records` joins the texts, notes, graph and Lean declarations by passage ID and replaces the generated files. [types.ts](src/types.ts) describes the data the page receives. The source notes have additional requirements enforced by the join.

## Write a note

Keep one entry per passage of the funnel edition in the order of its TeX part, excluding bibliography entries. Use the part’s filename, including the suffixes in `5a`, `5b`, `8a` and `8b`. In `0.json` use `abstract-1` for the credit and `abstract-2` for the abstract. The join ignores `sample.json`.

The reader of a note is a mathematician from another subject who has understood the words of the passage. Every sentence should be clear at the first reading and tell this reader something that the passage does not say.

1. Say first what the phrase means, then why it is true or what it is for. A small example comes last, and only where it makes the statement easier.
2. Keep one idea in each point, under a heading that names its subject as a paper would: a noun phrase or a plain statement, never a question.
3. Give every step of a reason. Before “so” or “hence” check that the sentence before it is enough. Say in which direction something turns, which curve is meant and which hypothesis is used.
4. Explain a term where it first occurs, unless the passage does. Name things where “it”, “this” or “the first” could mean two of them.
5. Write connected sentences of about 12 to 28 words with at most three formulas. Avoid chains of commands and strings of very short sentences.
6. Ask a question only if readers would, and let the first sentence of the answer answer it.
7. Give a link the name of its place, such as Theorem 1.5 or Section 1.2. The same note is shown beside both texts, where “above” and “next paragraph” would differ.
8. State an assumption wherever a conclusion needs it. With Remark 1.7a, keep apart transversality and gluing for the disk counts, which the theorem uses for $\hbar\ne0$, and the comparison with the partially wrapped Fukaya category, which it does not use.
9. Have a second person compare every sentence with the passage, the detailed version and the code, and a third read the notes without the sources and mark what they had to read twice.

### Fields in a source note

| Field | Contents |
| --- | --- |
| `topic` | One of `strands`, `space`, `disks`, `floer`, `counts`, `gradings` or `mirror`. |
| `points` | One to three objects, four at most, the most important first. Each has `lead`, `text` and `words`. Add `lean`, `originalWords` and `source` where they apply. At least one point of every passage has `lean`. The heading ends in a full stop and has at most nine words. The explanation has 12 to 80 words, best 35 to 75. No sentence has more than 42. |
| `symbols` | For each relevant symbol, supply `{symbol, id, meaning}`. Write TeX without dollar signs, the passage ID of the definition in the funnel edition and its meaning here. Include notation introduced by the explanation itself. The join rejects a missing or empty list when a point’s text uses inline mathematics. When a letter has several meanings, give one entry per definition link. If two meanings share the same destination, explain both in that entry. |
| `uses`, `usedBy` | Lists of `{id, why}`. Give the ID of a passage of the funnel edition or the ID of an existing graph node marked `cited: true`. Say in one plain sentence what the prerequisite supplies. The join rejects self-links, missing reasons and isolated passages. |
| `graphTitle` | Optional plain text for the graph card. Use it to retain a hypothesis or a restriction on the domain when the card appears on its own. |
| `spine` | Optional summary for a passage on the main line of the proof. Mention assumptions the reader needs when the card appears by itself. |
| `rows` | Up to three optional questions, best none to two, with `q`, `html` and optional `source`. A question ends with `?` and has at most 16 words. Its answer has at most 90. |
| `guide` | For a figure only, three to six steps of `{text, light}`. Give at most 45 words per step. The `light` array lists colour roles used by the drawing. Selecting `disk` keeps the black point labels legible. Include `ink` to highlight the black lines too. In a figure with several drawings a role with the suffix `-b` or `-c`, such as `disk-b`, lights the second or third drawing alone. |
| `scene` | Optional strand example, one of `red`, `adjacent` or `same`. |

For mathematics in prose use `$...$` and double each TeX backslash in JSON. Use `<a class="ref" href="#/1.1.2-2">Lemma 1.3</a>` for a passage. A source has `title`, `who`, `where` and `to`. For an external source give the exact theorem, page or equation in `where`. Check the work itself and add its HTTPS address and title to `content/sources.json`. The ordinary check looks up the address locally.

### Link a symbol

If a letter has two meanings near a passage, give two entries with the same symbol. The reader then shows both and lets one choose. At present every letter has one meaning in each note.

[The formula matcher](src/read/mark.ts) compares the TeX and the rendered MathML. An unambiguous inline symbol links directly to its definition in another passage, including in explanation paragraphs, open follow-up answers and the comparison prose in the Lean tab. These links use the current edition’s destination when it has one. Existing references keep their destinations. A formula that forms the entire quotation for a point opens Lean.

For an unmarked formula outside a link, the reader can open **Definitions** in **Explanation**. This happens for a symbol defined in the current passage, a symbol with several meanings, or a longer expression or display containing matching notation. The reader highlights the possible definitions together because a letter can occur in a subscript or as part of a longer name.

Click or tap an expression to see its matches. Within each passage, formulas with the same set of matches share one Tab stop. Pressing Enter or Space there opens the list and focuses the first matching link.

### Link a dependency

If A uses B, put B in `uses` on A, or put A in `usedBy` on B. The edge runs from B to A. Give the reason once. For example, `4.4-10` uses `unstated:klrw-independence` in [4.json](content/notes/4.json), because its map is well defined only if the diagrams are linearly independent.

Copy the ID of a cited result or an unstated fact from [graph.json](content/graph.json). Check the node’s `cited` flag. For example, `cite:BFN-slice-smooth` identifies the smoothness result for ADE quivers. The bibliography entry `ref-11` is a destination for an ordinary text link. Only passage IDs of the funnel edition belong in `symbols[].id`.

The builder keeps one edge for each ordered pair. If an older graph card links to a special case, set `replaces` to that card’s ID on the more precise link. For example, Theorem 1.7 uses §8, paragraph 5 for compactness. The separate link from Theorem 7.1 still leads to §7, paragraph 4. When a note explains an existing proof edge, the builder uses the new `why` and keeps the `implicit` flag. In the generated graph, `edges` includes all passage links. The **Whole proof** view uses `proofEdges` for its lines. That list retains the original proof dependencies with the updated reasons. If an older link explains a limitation of the result rather than a premise of the proof, set `contextOnly: true` on the link in the note. It then appears in `edges` alone. A new link supplied only by a note also appears in `edges` alone.

When locating a passage in **Whole proof**, the reader first follows proof dependencies in either direction. If the path also needs an explanatory link, the caption says the passages are linked. For example, Example 5.9c counts the intersection points of the smallest case. It is not a hypothesis of the general calculation. In the authors’ edition, a section card opens that edition’s first paragraph even when the funnel edition adds an introduction.

### Match the two texts

For example, in [1.json](content/notes/1.json) the first point of `1.1.1-2` explains “complement of the following loci”. The authors’ passage `o1.1.1-2` has “complement of the following hyperplanes”, and the same note opens there.

1. Take `words` from the rendered passage in `public/data/funnel.json`. Choose a contiguous phrase that occurs only once, including its punctuation. [The matcher](src/read/mark.ts) ignores tags and treats a formula as one unit. Whitespace between words is normalised. To quote mathematics, copy the whole TeX annotation between dollar signs. Avoid overlaps. If the phrase falls entirely inside an existing reference, extend it to include meaningful unlinked words. Each phrase needs its own keyboard action.
2. Look up `from` in `content/changes.json`. For each corresponding phrase, put the authors’ passage ID and exact wording in the point’s `originalWords` object. A passage added by the editor has no original quotation. Every non-reference passage of the authors’ paper needs at least one matching phrase across the notes.
3. One passage in the authors’ paper may contribute to several passages of the funnel edition. Among the notes that quote it, the join prefers a numbered statement of the same kind and number or a proof of the same labelled result. Without either match it uses the first note that quotes the passage. This main note supplies the questions and proof links. The page shows all points that quote the passage, including any from other notes. The remaining points from the main note follow under the label “Funnel edition”. Each point keeps its identity when the list changes order.
4. Check both versions at reading size. Formula quotations reuse the typeset text and its line breaks. When a definition or graph link leads to a passage added in the funnel edition, the reader switches editions.

### Compare a declaration

Give the fully qualified declaration in `lean.name`. In `lean.says` state its mathematical content in one or two sentences, with the hypotheses. In `lean.differs` say how it compares with the passage: a special case, a further hypothesis, a step that is assumed or a different description of the same object. Each has at most 55 words. The page shows the status, so neither repeats it. For instance, `Coulomb.SpectralCurveCriterion` states a local condition on a polynomial family. The passage also gives a global correspondence for curves on a Riemann surface.

Read the source before assigning the comparison. A definition introduces an object or condition. A declaration marked `stated` gives a proposition without a proof. A theorem marked `proved` may still require hypotheses that the passage leaves open. The join reads catalogue statuses or classifies the declaration in [reader.py](../tools/reader.py). Check this distinction when introducing a new predicate. The web build does not run Lean.

In `content/joined.json`, `records` maps the passage IDs of the funnel edition to the notes, original IDs, source lines and linked declarations. The top-level `original` maps each ID in the authors’ paper to its main passage in the funnel edition. The top-level `graph` holds nodes, edges, proof edges and the sequence of principal statements. The join adds the display fields `quote`, `originalQuotes` and `symbolHtml`. The page supplies each point’s selection key. Keep these derived fields out of the source notes.

Two passages can use the same declaration for different reasons. Each record keeps the local comparison in its declaration list. When two points in one passage use that declaration, the list takes the first comparison. The pane and Literature Links use the separate text of each point.

## Check a change

From `web/`, run `python3 ../tools/notes.py 1` for a single part and `npm run records` for all parts and the join. [check-passages.ts](scripts/check-passages.ts) uses the page’s matcher and typesetter. It checks links and matches quotations in both texts. If a phrase occurs twice, extend it to distinguish the intended occurrence. After applying the definition links, each quotation must retain every matched segment and a keyboard focus target. If an overlap hides even part of a phrase, shorten one quotation or choose a different one. For a missing keyboard action, check for a link covering the entire phrase. The diagnostic `1.1.2-2~0` identifies the first point of `1.1.2-2`.

Use `python3 ../tools/links.py --check` to validate the proposed join without writing files. It compares `content/joined.json`, every linked source page under `public/data/lean/`, `content/lean.json` and `../literature-links/coulomb.jsonl` against freshly computed content. If an output is missing or stale, run `npm run records` and check again. To recheck the registered HTTPS addresses over the network, add `--verify-sources`. A successful request verifies reachability. Read the cited passage to verify the claim.

For TeX changes run `python3 ../tools/layers.py` before rebuilding the records. For note or Lean comparison changes the existing text layers suffice. After a change to a control or a passage that the tour uses, run `node tools/tour.mjs`. Finish with the build and the focused and full browser checks in [the guide](README.md#check-the-result). Ask another reader to check the wording, mathematical scope, citations and choice of Lean declaration.


### Check a change to the data format

When building the site, Vite stores each distinct formula and its recurring KaTeX tags once. The reader expands them before indexing the points. The source file `joined.json` holds the records with TeX in their prose and references to the two texts. Packaging leaves that file untouched.

The regression tests in [test_reader.py](../tools/test_reader.py) run before the web tests. They deliberately change a copy of the notes in memory. A missing abstract, an unknown Lean name, a bad symbol or graph target, an invisible quotation or a broken citation should stop the build. Run `SAMPLE=1 ONLY=page,passages,dark,keyboard,sheet node --experimental-strip-types tools/check.mjs phone` for a shorter check of the phone layout.
