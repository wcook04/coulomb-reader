/-
Copyright (c) 2026 Will Cook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Cook
-/
module

public import CoulombFloer.Quiver
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Taut strand diagrams on the cylinder

Section 4 of the paper: a taut strand diagram, up to isotopy and braid moves, is a permutation of
the strands that preserves labels, together with winding numbers. Two strands of a taut diagram
cross as often as their endpoints force them to, so all crossing numbers are computed from the
endpoints.

Diagrams are read from the bottom to the top. The argument on the circle increases to the left.

## Main definitions

* `Coulomb.Diag`, `Coulomb.WDiag`: taut strand diagrams and weighted taut strand diagrams.
* `Coulomb.Diag.comp`: concatenation followed by straightening.
* `Coulomb.Diag.cross`, `Coulomb.Diag.crossRed`: the crossing number of two strands.
* `Coulomb.Diag.sameCross`, `Coulomb.Diag.totalCross`: the crossings of strands with equal labels,
  and all crossings.
* `Coulomb.Diag.resolve`: the diagram in which one crossing of two strands of equal label is
  resolved.
* `Coulomb.bigon`, `Coulomb.bigonRed`: the number of bigons in a concatenation.
-/

@[expose] public noncomputable section

open Set
open scoped Real

namespace Coulomb

variable (G : FramedQuiver)

/-- A taut strand diagram up to isotopy and braid moves (Definition 4.2). Such a class is
determined by where each strand ends and how often it winds, so it is recorded as an element of
`W ⋉ ℤ^Strand`. From a configuration `c` to a configuration `c'`, the strand `p = (i, α)` runs from
`c.ang p` to `c'.ang (i, perm i α) + 2π wind p`. -/
@[ext] structure Diag where
  /-- For each vertex, the permutation of the strands with this label. -/
  perm : ∀ i, Equiv.Perm (Fin (G.d i))
  /-- The winding number of a strand, indexed by its lower end. -/
  wind : Strand G → ℤ

/-- A weighted taut strand diagram, an element of `P(c₁, c₂)` in Definition 4.2. This set does not
depend on `c₁` and `c₂`. -/
@[ext] structure WDiag extends Diag G where
  /-- The weight of a strand, indexed by its lower end. -/
  wt : Strand G → ℕ

variable {G}

/-- The upper end of the strand that starts at `p`. -/
def Diag.act (D : Diag G) (p : Strand G) : Strand G := ⟨p.1, D.perm p.1 p.2⟩

/-- The identity permutation with winding numbers `0`. From `c` to `c` it is the diagram of
vertical strands. -/
def Diag.one : Diag G := ⟨fun _ ↦ 1, 0⟩

/-- The concatenation of `D` below and `E` above, straightened: the diagram `D₁₃` of Lemma 4.4 for
`D = D₁₂` and `E = D₂₃`. -/
def Diag.comp (D E : Diag G) : Diag G :=
  ⟨fun i ↦ E.perm i * D.perm i, fun p ↦ D.wind p + E.wind (D.act p)⟩

/-- The number `k` of the interval `[2πk, 2π(k+1))` that contains `x`. -/
def level (x : ℝ) : ℤ := ⌊x / (2 * π)⌋

/-- The argument at the upper end of the strand `p`, lifted to `ℝ` along the strand from
`c.ang p`. -/
def Diag.top (D : Diag G) (c' : Config G) (p : Strand G) : ℝ :=
  c'.ang (D.act p) + 2 * π * D.wind p

/-- The number of crossings of two different black strands: the number of multiples of `2π` that
separate the differences of their arguments at the bottom and at the top. Neither difference is a
multiple of `2π`, since the points of a configuration are distinct. For `p = q` the value is
`0`. -/
def Diag.cross (D : Diag G) (c c' : Config G) (p q : Strand G) : ℕ :=
  (level (D.top c' p - D.top c' q) - level (c.ang p - c.ang q)).natAbs

/-- The number of crossings of a black strand with the red strand `r`, which is vertical. -/
def Diag.crossRed (D : Diag G) (c c' : Config G) (p : Strand G) (r : G.Red) : ℕ :=
  (level (D.top c' p - G.redAng r) - level (c.ang p - G.redAng r)).natAbs

/-- Each unordered pair of distinct strands once. -/
def strandPairs (G : FramedQuiver) : Finset (Strand G × Strand G) :=
  Finset.univ.filter fun x ↦ x.1.1 < x.2.1 ∨ (x.1.1 = x.2.1 ∧ x.1.2.val < x.2.2.val)

/-- The number `cross(D)` of crossings of black strands with equal labels, which defines the
crossing number filtration of Section 4 and Section 8.1. -/
def Diag.sameCross (D : Diag G) (c c' : Config G) : ℕ :=
  ∑ x ∈ (strandPairs G).filter (fun x ↦ x.1.1 = x.2.1), D.cross c c' x.1 x.2

/-- The number of all crossings, of black strands with each other and with red strands: the length
of a diagram in the proof of Proposition 4.8. -/
def Diag.totalCross (D : Diag G) (c c' : Config G) : ℕ :=
  (∑ x ∈ strandPairs G, D.cross c c' x.1 x.2) + ∑ p : Strand G, ∑ r : G.Red, D.crossRed c c' p r

/-- The strand `p` starts to the left of a lift of `q`, ends to the right of it, and crosses no
other lift of `q`. The argument increases to the left, as in the rules for the gradings in
Section 6. The other choice replaces `ħ` by `-ħ` in the relations of Figure 1. -/
def Diag.CrossesRight (D : Diag G) (c c' : Config G) (p q : Strand G) : Prop :=
  level (D.top c' p - D.top c' q) = level (c.ang p - c.ang q) - 1

/-- Resolve the crossing of `(i, α)` with the lift `(i, β) + 2πk`: each of the two strands takes the
upper end of the other. It is used for `α ≠ β`. -/
def Diag.uncross (D : Diag G) (i : Fin G.n) (α β : Fin (G.d i)) (k : ℤ) : Diag G where
  perm := Function.update D.perm i (D.perm i * Equiv.swap α β)
  wind := Function.update (Function.update D.wind ⟨i, α⟩ (D.wind ⟨i, β⟩ + k)) ⟨i, β⟩
    (D.wind ⟨i, α⟩ - k)

/-- Resolve the crossing of `(i, α)` with the lift of `(i, β)` that starts next to it on the right.
If `D.CrossesRight c c' ⟨i, α⟩ ⟨i, β⟩`, this is the only lift that `(i, α)` crosses. -/
def Diag.resolve (D : Diag G) (c : Config G) (i : Fin G.n) (α β : Fin (G.d i)) : Diag G :=
  D.uncross i α β (level (c.ang ⟨i, α⟩ - c.ang ⟨i, β⟩))

/-- The number of bigons between two black strands that are removed when the concatenation of `D`
and `E` is straightened (Lemma 4.4): half of the number of crossings that are lost. The subtraction
and the division are exact, because the signed crossing numbers are additive. -/
def bigon (D E : Diag G) (c₁ c₂ c₃ : Config G) (p q : Strand G) : ℕ :=
  (D.cross c₁ c₂ p q + E.cross c₂ c₃ (D.act p) (D.act q) - (D.comp E).cross c₁ c₃ p q) / 2

/-- The number of bigons between a black strand and a red strand that are removed when the
concatenation of `D` and `E` is straightened (Lemma 4.4). -/
def bigonRed (D E : Diag G) (c₁ c₂ c₃ : Config G) (p : Strand G) (r : G.Red) : ℕ :=
  (D.crossRed c₁ c₂ p r + E.crossRed c₂ c₃ (D.act p) r - (D.comp E).crossRed c₁ c₃ p r) / 2

end Coulomb

end
