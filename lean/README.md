# The main theorem in Lean

These files state Theorem 1.7 of [arXiv:2406.04258](https://arxiv.org/abs/2406.04258) in Lean 4, with
[Mathlib](https://github.com/leanprover-community/mathlib4), [Tau Ceti](https://github.com/TauCetiProject/TauCeti) and
[FormalCommons/symplectic-geometry](https://github.com/FormalCommons/symplectic-geometry). The theorem is stated and not proved. About
800 theorems are proved, without `sorry` and without an axiom of their own. Most concern the definitions in the statement, and some check one
algebraic or arithmetic step of the paper.

## The statement

[`Coulomb.MainTheorem`](CoulombFloer/Statement.lean): if the unframed multiplicative Coulomb branch of the quiver is smooth, the cylindrical KLRW
category over ℂ[η, ħ] is the category in which

- the objects are the Lagrangians 𝒯<sub>*c*</sub>, one for each configuration *c* of black points on the circle,
- the morphisms are the combinations of intersection points of wrapped copies of two of them, up to further wrapping,
- the composition counts holomorphic triangles, each with a sign and with the weight η<sup>*m*</sup> ħ<sup>*r*</sup>, where *m* and *r* are its intersection
  numbers with the matter divisors and with the root divisor. The statement says that suitable signs exist for the triangles that meet the
  root divisor. A triangle that misses the root divisor has the sign (−1)<sup>*t*</sup>, where *t* is the number of its meetings with the matter divisors
  of arrows at which the coordinate *u* of the strand at the tail is zero.

The class of an intersection point is its strand diagram, up to diagrams with fewer crossings of equal labels, and for each fixed pair of wrapped
copies the classes of different intersection points are linearly independent.

The libraries do not have partially wrapped Fukaya categories. The files therefore define the counts themselves, by formulas that can be
compared with the paper.

| File | Defines | Paper |
| --- | --- | --- |
| [Quiver](CoulombFloer/Quiver.lean) | framed quivers, configurations of points on the circle | Section 1 |
| [Diagram](CoulombFloer/Diagram.lean), [Concat](CoulombFloer/Concat.lean) | taut strand diagrams, their crossings and their product for ħ = 0 | Sections 4.1 and 4.2 |
| [KLRW](CoulombFloer/KLRW.lean) | the KLRW category, by elementary diagrams and relations | Figure 1, Definitions 4.6 and 4.7 |
| [CoulombRing](CoulombFloer/CoulombRing.lean) | the functions on the Coulomb branch, the coordinates *u* and the superpotential | Sections 2 and 3 |
| [Wrapped](CoulombFloer/Wrapped.lean) | 𝒯<sub>*c*</sub>, its wrapped copies and their intersection points | Definition 5.1, Section 5.3 |
| [Disk](CoulombFloer/Disk.lean), [Regular](CoulombFloer/Regular.lean) | holomorphic triangles, their intersection numbers with the divisors, and general position | Theorem 3.11, Section 8.3 |
| [Model](CoulombFloer/Model.lean) | the category that the counts define | Sections 5.3, 7 and 8 |
| [Statement](CoulombFloer/Statement.lean) | the main theorem with its variants, and the counts `Stage1` (ħ = η = 0) and `Stage2` (ħ = 0, η = 1), which the paper uses for Theorems 5.12 and 7.1. None of them is proved | Theorem 1.7, Proposition 5.11, Section 7.2 |

## The passages in the reader

The Lean tab links a phrase to a declaration and says which part of the passage it covers.
For example, [Proposition 3.10](CoulombFloer/ReaderEarly.lean) gives two descriptions of the functions over the open torus.
The theorem `openChart_eq` proves that the Laurent coordinates *x* and *u* generate the same ring there.
Start with the image of the unfolded framed ring in abelianized coordinates. The statement `OpenChartPresentation` says that inverting the wall equations gives this Laurent ring and makes the product of the fibre coordinates invertible.
Lean checks that the statement makes sense. Proving it would also require the comparison with equivariant K-theory.

| File | What to look for | Paper |
| --- | --- | --- |
| [ReaderEarly](CoulombFloer/ReaderEarly.lean) | The one-red-point critical equations, fixed-point coefficients, the projective line, monopole formulas, localization at walls, Weyl stabilizers, orders of zeros on two sheets and the KLRW filtration | Sections 1–4 |
| [ReaderCalculus](CoulombFloer/ReaderCalculus.lean) | Lifted curves, winding numbers and the two diagram gradings | Sections 5–6 |
| [ReaderCylinder](CoulombFloer/ReaderCylinder.lean) | Exchanges of two black points, opposite turns around a red point, counts at finite wrapping stages, continuation, triangle products and the embeddings at ħ = 0 | Sections 1, 4, 5 and 7 |
| [ReaderTurns](CoulombFloer/ReaderTurns.lean) | The one-strand polynomial quotient, bounds on winding at a fixed pair of wrappings, triangle outputs and leading coefficients under continuation | Sections 1, 4.4, 5.3 and 8.1 |
| [ReaderLate](CoulombFloer/ReaderLate.lean) | Uniqueness of the product at ħ = 0 under the two local tests, triangle counts, interpolation between wrappings, the crossing filtration and the mean slope along a strip | Sections 4–8 |
| [ReaderHexagon](CoulombFloer/ReaderHexagon.lean) | The Euler characteristic of the branched double cover, the nine splittings of the hexagon, their cyclic order and the boundary arc lengths | Section 8.3 |

A declaration of the form `def … : Prop` gives a condition or states a claim. A `theorem` supplies a proof under its listed hypotheses.
For instance, `RootCount.filtered` assumes the identity `RootCount` relating a triangle’s intersection number with the root divisor
to the crossings at its three corners. For a positive triple, each output with nonzero coefficient then has at most as many
equal-label crossings as the two inputs together.

In Section 4, `TestedComposition.unique` compares two associative bilinear products on weighted diagrams.
If both pass the local tests for taut stacks and pairs of elementary diagrams, the products agree on all pairs of basis diagrams.
To apply this to a formula for a product, one still has to show that it is associative and passes both tests.

## What is proved

The first two results assume `MainTheorem`, smoothness of the Coulomb branch and a stop angle strictly between 0 and 2π.
The signs in both target categories must agree with the choice supplied by `MainTheorem`.

Sections 4.1 to 4.5, Proposition 4.9a and Example 5.9c are those of the funnel edition. The paper does not divide its Section 4.

| Result | Place | Declaration |
| --- | --- | --- |
| The KLRW category embeds fully and faithfully in any linear category whose chosen objects and morphisms form a wrapped model with these signs | Theorem 1.7 | [`mainTheorem_embeds`](CoulombFloer/Embedding.lean) |
| The target can be the homotopy category of a cohomologically unital A∞-category in Tau Ceti if the classes of the chosen degree-zero cycles form such a wrapped model | Theorem 1.7 | [`mainTheorem_embeds_homotopyCategory`](CoulombFloer/LibraryTarget.lean) |
| Choose one representative chain for each weighted taut diagram. Their classes are linearly independent over ℂ[η, ħ] | Proposition 4.9a, Lemma 4.10 | [`linearIndependent_taut`](CoulombFloer/Basis.lean) |
| Every taut diagram is drawn by a chain of elementary diagrams | Section 4.3 | [`exists_represents`](CoulombFloer/Basis.lean) |
| A functor on elementary diagrams that respects the relations extends in one way to the KLRW category | Section 4.3 | [`KLRW.existsUnique_lift`](CoulombFloer/KLRWLift.lean) |
| The product with integer coefficients at ħ = 0 and η = 1 is associative | Section 4.2 | [`stage2_assoc`](CoulombFloer/ConcatAssoc.lean) |
| Stacking two diagrams adds their bounds on the number of crossings of equal labels | Lemma 4.9 | [`crossLT_comp`](CoulombFloer/ReaderEarly.lean) |
| A linear functor surjective on objects is an equivalence if the maps on morphisms are bijective on successive quotients of the exhaustive filtrations | Lemma 4.11 | [`filtered_equivalence`](CoulombFloer/ReaderEarly.lean) |
| A positively ordered pair of wrapped Lagrangians has at most one intersection point for each weighted taut diagram | Proposition 5.10 | [`isInter_unique`](CoulombFloer/Intersections.lean) |
| For any two configurations, any stop angle strictly between 0 and 2π and any weighted taut diagram, some positively ordered pair of wrappings has that diagram as a generator | Proposition 5.10 | [`exists_isGenerator`](CoulombFloer/Generators.lean) |
| Along a given `CofinalWrapping` positively ordered at each stage against a fixed straight target, every weighted taut diagram eventually occurs as an intersection and persists | Proposition 5.10 | [`CofinalWrapping.exhausts`](CoulombFloer/ReaderCylinder.lean) |
| For one vertex, one black point and one red point, a wrapping with the prescribed end angles and positive order against the straight rays gives (2N + 1)(N + 1) intersection labels and (N + 1)² generators at stage N | Example 5.9c | [`CofinalWrapping.stage_counts` and `CofinalWrapping.six_to_fifteen`](CoulombFloer/ReaderCylinder.lean) |
| For two black points of one label and no red points, the crossing-free exchange ρ through the cut is invertible and swaps the dots. The crossing s inside the interval satisfies s² = 0 and s t₁ − t₂ s = ħ id, where t₁ is the left dot and t₂ the right | Figure 1(a), (g), Section 4.1 | [`two_black_exchanges`](CoulombFloer/ReaderCylinder.lean) |
| Assume `MainTheoremFor` and at most one black point per vertex. For a suitable choice of signs, two cochains with the same endpoints on regular pairs of wrappings are connected by continuation steps in either direction exactly when their diagram coefficients agree | Sections 1.2 and 7.1 | [`MainTheoremFor.continuation_iff_of_le_one`](CoulombFloer/ReaderCylinder.lean) |
| For one black point and a matching red point at 1, a turn in each direction gives η times a dot in either order, for any ħ | Example 1.7b | [`cls_oppositeRedTurns`](CoulombFloer/ReaderCylinder.lean) |
| In the polynomial presentation with v₊v₋ = ηδ, a monomial with p positive turns, q negative turns and n dots reduces to winding p − q and n + min(p,q) dots with coefficient η<sup>min(p,q)</sup>. Every polynomial has a unique finite expansion in these labels over any commutative ring | Introduction, Example 1.7b | [`reduceTurns_monomial` and `reduced_turn_basis`](CoulombFloer/ReaderTurns.lean) |
| With at least one black strand, sufficiently high simultaneous windings are absent for each fixed pair. Over a domain with η and ħ nonzero the corresponding classes lie outside the span of the intersection classes even after adding terms with fewer crossings of equally labeled black strands | Proposition 5.10 | [`highWindings_miss` and `highWindings_outside_span`](CoulombFloer/ReaderTurns.lean) |
| Assume `MainTheoremFor`, a black strand and a nonzero ring. For suitable signs, in any target satisfying the wrapped model, each regular pair can be replaced by another with the same endpoints whose generators span strictly more maps | Theorem 1.7 | [`MainTheoremFor.exists_larger_stage`](CoulombFloer/ReaderTurns.lean) |
| In a given lifted transverse triangle, the two input windings add at any vertex with one black point. For a single vertex with one black point, each meeting with the matter divisor adds one dot. | Example 1.7b | [`IsTriangle.wind_add_of_single` and `IsTriangle.oneStrand_output`](CoulombFloer/ReaderTurns.lean) |
| Over an integral domain with η and ħ nonzero, lower crossing terms leave the highest coefficients unchanged. Assuming `MainTheoremFor`, one choice of signs makes these coefficients agree for sums connected by continuation in either direction. | Sections 4.4 and 8.1 | [`topCoeff_eq_zero_of_mem_crossLT` and `MainTheoremFor.continuation_topCoeff`](CoulombFloer/ReaderTurns.lean) |
| With one black point and one red point at angle zero, k forward turns followed by ℓ backward turns add min(k, ℓ) dots and multiply the diagram by η raised to that power, at ħ = 0 | Section 1.2 | [`hbarZeroCoeff_oppositeTurns`](CoulombFloer/ReaderCylinder.lean) |
| For three fixed boundary graphs with the first and third positively ordered at their intersections, the two input corners and the interior zeros with multiplicities determine a holomorphic triangle in ℂ | Lemma 5.3 | [`unique_of_zeros`](CoulombFloer/Uniqueness.lean) |
| For one vertex and one black point a triangle adds one dot for each point where it meets the matter divisor | Figure 1 (c) | [`wt_eq_add_matterNo`](CoulombFloer/Winding.lean) |
| The logarithmic lift of each wrapped copy of 𝒯<sub>*c*</sub> is a Lagrangian embedding for the product form | Section 1.2 | [`Wrapped.isLagrangianEmbedding_lift`](CoulombFloer/LibraryLagrangians.lean) |
| Near every interior point away from the matter and root divisors, a weak disk admits a logarithmic lift | Theorem 3.11 | [`IsWeakDisk.exists_isLogLift`](CoulombFloer/LibraryCoordinates.lean) |
| On each such lift the map is pseudoholomorphic and the pullback of the product Kähler form is nonnegative on pairs (*v*, *iv*) | Theorem 3.11 | [`IsLogLift.isPseudoholomorphicOn`](CoulombFloer/LibraryDisks.lean), [`IsLogLift.eval₂_mpullback_logForm_nonneg`](CoulombFloer/LibraryDisks.lean) |
| The superpotential is a regular function on the Coulomb branch | Theorem 1.2 | [`superW_mem`](CoulombFloer/OneVertex.lean) |
| For one vertex and one black point the Coulomb branch is smooth, so the hypothesis of the main theorem can be satisfied | Section 3.2 | [`coulombRing_smooth_of_one`](CoulombFloer/OneVertex.lean) |

Why are there two counts in the row on Example 5.9c? With winding *k* and *n* dots, an intersection requires |*k*| ≤ *N* and *n* ≤ *N*.
The cochain model also requires room near the lower end of the fibre for one more dot per red crossing, so *n* + |*k*| ≤ *N*.
At the first stage six labels meet the first two bounds. Four meet the third as well. At the second stage all six old labels
meet the third bound, and three new labels do too. This proves persistence of the labels. To compute the continuation map in this model,
one also needs the triangle product with the undotted vertical strand on a regular triple.

The rows on Lagrangians and on the symplectic form use the definitions of Lagrangian embeddings and pseudoholomorphic maps of Tau Ceti.
That the pullback is nonnegative follows from a lemma of FormalCommons/symplectic-geometry, `Tames.eval₂_mpullback_nonneg`. With the
`ImmersionRange` of that library, `Wrapped.isInjectiveLagrangianImmersionRange_lift` also shows that the image of each lift is the range of an
injective Lagrangian immersion.

## What remains unproved

The main theorem itself. Its conclusion is proved only for a quiver without black points
([`mainTheoremFor_of_d_eq_zero`](CoulombFloer/Tests.lean)), and one black point is the first open case here.

Remark 1.7a of the funnel edition names an assumption of the proof and a comparison that the proof does not use.

1. For disks meeting the root divisor, one needs transversality, orientations and gluing. In particular, each isolated broken disk must
   occur at the end of exactly one branch of the family. The proof of the relations with ħ uses this assertion.
2. Identifying the category defined by the counts with a full subcategory of the partially wrapped Fukaya category also requires
   comparing the stops and proving that the chosen wrappings are cofinal. The theorem about the category defined by counts is independent
   of this comparison.

The files leave the following open.

- **Signs.** The paper takes the signs of triangles that meet the root divisor from a choice of orientations. The statement says that suitable signs
  exist. With coefficients modulo 2 no choice of signs is left, and `Coulomb.MainTheoremMod2` states that case for type ADE.
- **The Fukaya category.** That the partially wrapped Fukaya category of the Coulomb branch has these morphisms and this composition is not
  stated in Lean.
- **The Coulomb branch.** Its ring of functions is defined by abelianization. The definition in the paper is by equivariant K-theory. That the
  two agree is not proved here.
- **Disks.** A pair of polynomial families describes a disk. For transverse data satisfying the boundary conditions,
  [`Coulomb.DiskTheorem`](CoulombFloer/Disk.lean) states when the data give a holomorphic map to the Coulomb branch.
  This disk case of Theorem 3.11 remains unproved.

## Check it

With [elan](https://github.com/leanprover/elan) installed, run these commands from the repository root.
The build compiles every file in `CoulombFloer` and treats warnings as errors.

```bash
cd lean
lake exe cache get
lake build --wfail
```

To check one file and its imports, use its module name in the `lean` directory, for example
`lake build --wfail CoulombFloer.ReaderEarly`.

The [toolchain](lean-toolchain) and [library versions](lake-manifest.json) are pinned.
[The check on GitHub](../.github/workflows/lean.yml) runs the full build, then [checks the axioms](../tools/axioms.lean)
of every declaration. It fails if a declaration depends on an axiom other than `propext`, `Classical.choice` or `Quot.sound`.
