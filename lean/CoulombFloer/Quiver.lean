/-
Copyright (c) 2026 Will Cook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Cook
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Framed quivers and configurations of points

The data of the main theorem of M. Aganagic, I. Danilenko, Y. Li, V. Shende and P. Zhou, *Quiver
Hecke algebras from Floer homology in Coulomb branches* (arXiv:2406.04258): a quiver `Γ`, a
dimension vector `d`, the red points on the circle with their labels, and the point `a` of the
flavor torus.

## Main definitions

* `Coulomb.FramedQuiver`: the quiver, the dimension vector and the red points.
* `Coulomb.Strand`: the pairs `(i, α)` that index the coordinates `y_{i,α}`.
* `Coulomb.Config`: a configuration of labeled black points on the circle.
* `Coulomb.FramedQuiver.IsADE`: the quiver is a disjoint union of Dynkin diagrams of type A, D, E.
-/

@[expose] public noncomputable section

open Set
open scoped Real

namespace Coulomb

/-- The data `(Γ, d, F, a)` of Section 1 and Section 4 of the paper. `arr i j` is an arrow
`(i) → (j)`. The paper asks for no loops and no multiple edges; here a pair of opposite arrows is
excluded too, since the sign in Figure 1(b) needs one direction. A red point `r` has the label
`redLab r` and the position `a_r = exp (redRad r + i redAng r)`; the arguments are distinct. -/
structure FramedQuiver where
  /-- The number of vertices. -/
  n : ℕ
  /-- The arrows. -/
  arr : Fin n → Fin n → Prop
  [decArr : DecidableRel arr]
  irrefl : ∀ i, ¬ arr i i
  asymm : ∀ i j, arr i j → ¬ arr j i
  /-- The dimension vector. -/
  d : Fin n → ℕ
  /-- The red points. -/
  Red : Type
  [fintypeRed : Fintype Red]
  /-- The vertex that labels a red point. -/
  redLab : Red → Fin n
  /-- The argument of `a_r`, which is the place of the red point on the circle. -/
  redAng : Red → ℝ
  /-- The logarithm of the absolute value of `a_r`. -/
  redRad : Red → ℝ
  redAng_mem : ∀ r, redAng r ∈ Ico 0 (2 * π)
  redAng_inj : Function.Injective redAng

attribute [instance] FramedQuiver.decArr FramedQuiver.fintypeRed

variable (G : FramedQuiver)

/-- The index set of the coordinates `y_{i,α}`: a vertex `i` and a number below `d i`. -/
abbrev Strand := Σ i : Fin G.n, Fin (G.d i)

/-- The point `a_r` of `ℂ*`. -/
def FramedQuiver.a (r : G.Red) : ℂ := Complex.exp (G.redRad r + G.redAng r * Complex.I)

/-- Twice the identity minus the adjacency matrix of the underlying graph. -/
def FramedQuiver.cartan : Matrix (Fin G.n) (Fin G.n) ℝ :=
  fun i j ↦ if i = j then 2 else if G.arr i j ∨ G.arr j i then -1 else 0

/-- `Γ` is a disjoint union of Dynkin diagrams of type A, D, E. In this case the multiplicative
Coulomb branch is known to be smooth, as the paper records in Theorem 1.7. -/
def FramedQuiver.IsADE : Prop := G.cartan.PosDef

/-- A configuration of black points (Section 4), with a numbering of the points of each label. All
points are distinct, and none lies at a red point. Another numbering gives an isomorphic object of
the category. -/
@[ext] structure Config where
  /-- The argument of the point. -/
  ang : Strand G → ℝ
  ang_mem : ∀ p, ang p ∈ Ico 0 (2 * π)
  ang_inj : Function.Injective ang
  ang_ne_red : ∀ p r, ang p ≠ G.redAng r

theorem FramedQuiver.a_ne_zero (r : G.Red) : G.a r ≠ 0 := Complex.exp_ne_zero _

end Coulomb

end
