# Quiver Hecke Algebras from Floer Homology in Coulomb Branches

The funnel edition of the paper by Mina Aganagic, Ivan Danilenko, Yixuan Li, Vivek Shende and Peng Zhou
([arXiv:2406.04258](https://arxiv.org/abs/2406.04258), [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)),
edited by Will Cook with AI assistance · December 2026

[Read it beside the authors’ paper](https://wcook04.github.io/coulomb-reader/) · [PDF](https://wcook04.github.io/coulomb-reader/funnel.pdf) · [Lean](lean/README.md) · [Literature Links](literature-links/README.md)

[![A strand that crosses a red strand and comes back, above the holomorphic triangle that it corresponds to. The triangle covers the red point once, so the product has one factor η and one dot.](web/public/link-preview.png)](https://wcook04.github.io/coulomb-reader/)

**The main theorem (Theorem 1.7).** Let Γ be a quiver without loops and with at most one edge between two vertices, *d* a dimension
vector and *F* a finite set of labeled points on a circle. The cylindrical KLRW category of these data has strand diagrams on a cylinder as
morphisms. It embeds in the Fukaya–Seidel category of the multiplicative Coulomb branch of (Γ, *d*), with a superpotential that depends on
*F*, if this Coulomb branch is smooth, which is known for Γ of type ADE. With enough wrapping, a taut diagram labels an intersection
point of two explicit Lagrangians. The correspondence can include correction terms with fewer crossings between strands of the same label.
The argument computes compositions by counting holomorphic disks, weighted by their intersection numbers with two divisors.

Remark 1.7a names two points. For disks that meet the root divisor, the counts use transversality and gluing, which the paper does not list
among its assumptions and this edition assumes. The theorem is proved here for the category that these counts define. The paper compares it with
the partially wrapped category in Sections 5.3 and 5.5, and this edition does not complete that comparison.

## The texts

| Text | Pages | What it is |
| --- | --- | --- |
| [Authors’ paper](https://arxiv.org/abs/2406.04258v1) | 53 | Version 1, the only one on arXiv |
| [Funnel edition](https://wcook04.github.io/coulomb-reader/funnel.pdf) | 53 | The results of the paper, some of them corrected, in the same order and with the same numbers, with small examples before the general case and redrawn figures |

The [funnel](https://www.youtube.com/watch?v=QIMDizV8u_I) is a process in which the steps of a paper are first written out in full and then
condensed. The full text is the detailed version ([PDF](https://wcook04.github.io/coulomb-reader/full.pdf)). Words with a dashed line in the funnel edition name a step whose details
stand only there. Press them on the website, and the **Detailed version** tab opens beside the text at the passage that carries the step out.

Every passage that differs from the paper has an entry with the passage it comes from, the kind of change and the reason. The website shows
the entries under *Changes*. **Show changes** in the top bar marks every sentence that was added, reworded or corrected, and a card over it has the authors’ words, and the numbers in the margin of the PDF lead to them. The results are the authors’. The rewording, the added
steps and any mistakes in them are this edition’s. The authors have not reviewed or endorsed it. The rewording, the added steps, the
explanations and the Lean files were written with AI assistance, and no mathematician has reviewed them yet.

## Reading a passage

Press **?** at the top right for a short tour. Select a paragraph, statement, proof step or figure. The **Explanation** tab works through a calculation, an example or the reason
for a hypothesis. Select the heading of a point to find the words it explains. The **Lean** button beside it opens the corresponding
declaration and tells you which assumptions or conclusions differ. **Graph** shows what the passage relies on, where it is used
and why. You can do this in either text. The switch at the top, or the key **E**, turns to the same passage in the other text, and Back returns.

Words with a dotted line are in the glossary. Point at one, or tap it, for its definition and an example from the paper. **Glossary** in the top bar has all 200 terms with their sources.

Under fourteen of the drawings is a line with the corners of a triangle, or the two ends of a strand. Press the play button, or move the pointer along a curve of the drawing, and a point
runs through all its panels at once. Beside Figures 6, 7 and 10 to 13 there is a model to work with: choose how far a Lagrangian is wrapped, pick an intersection point and see its strand, move the
branch point of a double cover, or turn the associahedron.

An example from the notes: Example 5.9c lists the intersection points of 𝒯<sub>*c*</sub> with its own *N*-th wrapped copy for one black and one red
point. The *y* curves meet where the wrapped one has been turned by 2π*k*, with |*k*| ≤ *N*. The *u* curves meet where it has been turned
by −2π*n*, with 0 ≤ *n* ≤ *N*, because the stop allows no positive turn. The note counts (2*N* + 1)(*N* + 1) points, six for *N* = 1 and fifteen for *N* = 2, and reads each of them as a strand
with *k* turns and *n* dots.

## In Lean

[`Coulomb.MainTheorem`](lean/CoulombFloer/Statement.lean) states Theorem 1.7 in Lean 4. The theorem is stated and not proved there. The
libraries have no partially wrapped Fukaya category, so the statement says that the KLRW category is computed by intersection points and by
weighted counts of holomorphic triangles, for suitable signs. The files define the KLRW category by generators and relations, the Lagrangians 𝒯<sub>*c*</sub>
with their wrapped copies, the triangles, and their intersection numbers with the two divisors.

About 800 theorems are proved. Most concern these definitions, and some check one algebraic or arithmetic step of the paper. Two examples: if the
main theorem holds, there is a full and faithful functor from the KLRW category to every category that the same counts compute with the same signs,
and the taut strand diagrams are linearly independent over ℂ[η, ħ] (Proposition
4.9a of the funnel edition). The files use [FormalCommons/symplectic-geometry](https://github.com/FormalCommons/symplectic-geometry) and
[Tau Ceti](https://github.com/TauCetiProject/TauCeti). [lean/README.md](lean/README.md) lists what is stated, what is proved and what is said
in words only. [formalization.yaml](formalization.yaml) is a summary in the
[format of the Mathlib Initiative](https://github.com/mathlib-initiative/formalization.yaml).

## Build it

```bash
./tools/fetch.sh            # the authors’ source and PDF, from arXiv
npm ci --prefix web
npm exec --prefix web -- playwright-core install chromium   # it measures the formulas
python3 tools/layers.py     # both PDFs and the data of the website
npm run build --prefix web  # the website, in web/dist
```

This needs Python 3.12, Node.js 22.12 or later, [Pandoc](https://pandoc.org/), [Tectonic](https://tectonic-typesetting.github.io/) and Poppler.
[lean/README.md](lean/README.md) says how to check the Lean files.

| Folder | Content |
| --- | --- |
| [`edition/`](edition/) | The TeX source of the funnel edition and of the detailed version, the list of changes and the figures |
| [`web/`](web/) | The reader and its [passage notes](web/CONTRACT.md) |
| [`lean/`](lean/) | Definitions, proofs and unproved statements in Lean |
| [`literature-links/`](literature-links/) | [Connections between quoted phrases and Lean declarations](literature-links/README.md) |
| [`tools/`](tools/) | The PDF and text builders, the [passage checks](tools/reader.py) and the [Literature Links exporter](tools/links.py) |

## Licence

The edition, its figures and the notes are under [CC BY 4.0](edition/LICENSE), like the paper. The code is under the
[Apache License 2.0](LICENSE). [NOTICE](NOTICE) lists the sources, and the site has the licences of its libraries
and typefaces in [licences.txt](https://wcook04.github.io/coulomb-reader/licences.txt).
