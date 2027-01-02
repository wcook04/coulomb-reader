# The edition

| Folder | Content |
| --- | --- |
| `short/parts/` | the funnel edition, one TeX file for each part |
| `short/changes/` | for each of its passages, the passage of the paper it comes from, the kind of change and the reason |
| `sections/parts/` | the detailed version, which carries out the steps that the funnel edition names |
| `changes/parts/` | the same list for the detailed version |
| `figures/` | the drawings: TikZ source, SVG for the website, and the description and reading steps of each |
| `computed/` | the program that checks the hexagon of Section 8.3 on numerical examples, and its output |

`\psg{3.2-4}` before a passage is its identifier: Section 3.2, fourth passage. Identifiers that begin with `o` belong to the paper.
`\full[3.5-17]{these words}` in the funnel edition names a step that passage 3.5-17 of the detailed version carries out.
Every numbered statement has the number that it has in the paper. A statement without a number in the paper has the number of the one before it with a letter, or 0 and a letter if it stands before the first one of its section, as in Definition 8.0a.

`python3 ../tools/layers.py` builds both PDFs and the data of the website. It needs the programs that [the first README](../README.md#build-it)
names, and the authors' source, which `../tools/fetch.sh` gets from arXiv.
