# Links between the paper and the Lean declarations

Each line of [coulomb.jsonl](coulomb.jsonl) is a [Literature Links](https://github.com/mathlib-initiative/literature-links) record
(schema 1.1.1). Look for an ID beginning with `passage-` to find the links you can follow beside the text.

For instance, `passage-1-2-6-1` is the first point beside Theorem 1.7. Its subject quotes words from the funnel edition and gives
the line range of their passage. Each quotation from the authors has a further subject with their wording and lines in
[arXiv:2406.04258v1](https://arxiv.org/abs/2406.04258v1). The object gives the Lean module, declaration and line.
The note explains what that declaration says and how far it takes the argument.

When displaying a formula in a note or quotation, use the paper’s macros from
[edition.sty](../edition/edition.sty). The reader loads these into the `MACROS` object in
[typeset.ts](../web/scripts/typeset.ts) before calling KaTeX. For example, `\C` denotes the complex numbers.

These phrase links use `relatedMatch`. A proof of a special case may explain a step without proving the whole claim.
A definition or proved lemma has status `formalized`. A proposition stated without proof has status `partial`.
In particular, `Coulomb.MainTheorem` states Theorem 1.7. Its proof remains open in this development.

The original catalogue remains in the same file. It links places in the authors’ paper to the project's
[declarations](declarations.json) and to [other libraries](library.json). Its relations also include `exactMatch`,
`closeMatch`, `narrowMatch` and `broadMatch` where the scope is known more precisely.

The records that quote the authors give line numbers in `paper/original/main.tex`. That file is not part of this repository, and
`./tools/fetch.sh` downloads it from arXiv.

From the repository root, follow the [build steps](../README.md#build-it). After the papers have been built, run
`npm run records --prefix web` to regenerate the records, the local Lean source pages and the links from the
[passage notes](../web/CONTRACT.md). Run `python3 tools/links.py --check` to validate the links and compare tracked outputs
without writing files. Add `--verify-sources` to check the addresses in `web/content/sources.json` online.

The records are under [CC BY 4.0](../edition/LICENSE), like the texts that they quote.
