/-
Copyright (c) 2026 Will Cook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Cook
-/
module

public import CoulombFloer.Diagram
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# The Lagrangians and their wrapped versions

Section 5 of the paper: the Lagrangian `T_c` of a configuration `c` (Definition 5.1), its wrapped
versions, the relation `T_c^w > T_{c'}^w`, and the intersection points as weighted taut strand
diagrams (Section 5.3, Proposition 5.10).

A wrapped version is a product of curves, one in `ℂ*_y` and one in `ℂ*_u` for each strand, modulo
the Weyl group. Every curve is a section of `log|·|`, so it is given by its argument as a function
of `log|·|`. The arguments are functions to `ℝ` and not to the circle: the lift records the isotopy
from `T_c`, which is what the diagram of an intersection point depends on.

## Main definitions

* `Coulomb.Wrapped`: a wrapped version of `T_c`.
* `Coulomb.Positive`: the relation `T_c^w > T_{c'}^w`.
* `Coulomb.MeetsAt`, `Coulomb.IsInter`: the intersection points and their diagrams.
* `Coulomb.Wrapped.y`, `Coulomb.Wrapped.u`: the coordinates of a point of a wrapped version.
-/

@[expose] public noncomputable section

open Set
open scoped ContDiff Real

namespace Coulomb

variable {G : FramedQuiver}

/-- The vertices are equal or joined by an arrow. For two different strands whose labels are linked,
the set `T_O` of Section 5.1 excludes `y_p = y_q`. -/
def Linked (i j : Fin G.n) : Prop := i = j ∨ G.arr i j ∨ G.arr j i

/-- `x` is not a multiple of `2π`, and no multiple of `2π` separates it from `x₀`. It is used for
`x₀` that is not a multiple of `2π`; then the segment from `x₀` to `x` contains none. -/
def SameSide (x x₀ : ℝ) : Prop := (∀ m : ℤ, x ≠ 2 * π * m) ∧ level x = level x₀

/-- A wrapped version `T_c^w` of the Lagrangian `T_c` of Definition 5.1 (Section 5.3). The factor of
the strand `p` in `ℂ*_y` is the curve `{exp (ρ + i g p ρ)}`, and in `ℂ*_u` it is
`{exp (r + i h p r)}`; for `T_c` itself `g p = c.ang p` and `h p = 0`. Both curves are sections of
`log|·|` with conical ends, that is, the arguments are constant near the ends.

The superpotential puts a stop at `u = ∞` in the direction `stop`, the small positive angle `ε` of
Section 5.3. The wrapping does not cross it, so the value of `h p` near `+∞` stays in the interval
`(stop - 2π, stop)`, which contains the value `0` of `T_c` for `0 < stop < 2π`. There is no stop at
`u = 0` or at the ends of `ℂ*_y`.

By `avoids_strand` and `avoids_red` the straight isotopy of the arguments from `T_c` stays in the
complement of the divisors, so `T_c^w` lies in `(T^∨ × T_O)/W` in the isotopy class of `T_c`. -/
structure Wrapped (stop : ℝ) (c : Config G) where
  /-- The argument of `y_p` as a function of `log|y_p|`. -/
  g : Strand G → ℝ → ℝ
  /-- The argument of `u_p` as a function of `log|u_p|`. -/
  h : Strand G → ℝ → ℝ
  contDiff_g : ∀ p, ContDiff ℝ ∞ (g p)
  contDiff_h : ∀ p, ContDiff ℝ ∞ (h p)
  conical : ∀ p, ∃ R g₀ g₁ h₀ h₁ : ℝ, h₁ ∈ Ioo (stop - 2 * π) stop ∧
    (∀ ρ ≤ -R, g p ρ = g₀ ∧ h p ρ = h₀) ∧ (∀ ρ ≥ R, g p ρ = g₁ ∧ h p ρ = h₁)
  avoids_strand : ∀ p q, p ≠ q → Linked p.1 q.1 → ∀ ρ,
    SameSide (g p ρ - g q ρ) (c.ang p - c.ang q)
  avoids_red : ∀ p r, G.redLab r = p.1 →
    SameSide (g p (G.redRad r) - G.redAng r) (c.ang p - G.redAng r)

variable {stop : ℝ} {c c' : Config G}

/-- The relation `T_c^w > T_{c'}^w` of Section 5.3: for any two strands of equal label the curves
satisfy the relation of Definition 5.2, in `ℂ*_y` and in `ℂ*_u`. All intersections are transverse
and of degree `0`, that is, at each of them the argument has the larger slope on the first curve.
Near `u = ∞` the first curve is ahead of the second, which is the inequality `R₁ > R₂` in the proof
of Lemma 5.3. -/
structure Positive (L : Wrapped stop c) (L' : Wrapped stop c') : Prop where
  base : ∀ p q, p.1 = q.1 → ∀ ρ, ∀ m : ℤ, L.g p ρ - L'.g q ρ = 2 * π * m →
    deriv (L'.g q) ρ < deriv (L.g p) ρ
  fibre : ∀ p q, p.1 = q.1 → ∀ r, ∀ m : ℤ, L.h p r - L'.h q r = 2 * π * m →
    deriv (L'.h q) r < deriv (L.h p) r
  fibre_end : ∀ p q, p.1 = q.1 → ∀ᶠ r in Filter.atTop, L'.h q r < L.h p r

/-- The point of `L` with `log|y_p| = ρ p` and `log|u_p| = r p` lies on `L'`, and `D` is its
weighted taut strand diagram (Section 5.3). The strand `p` of `L` meets the strand `D.act p` of
`L'`. Its winding number is read off in `ℂ*_y`: along `L` to the point and back along `L'` the
argument goes from `c.ang p` to `c'.ang (D.act p) + 2π wind p`. Its weight is the number of
clockwise turns around `u = 0` of the path in `ℂ*_u` that is formed in the same way. With clockwise
turns the weight is nonnegative for `L > L'`, since the first curve is ahead near `u = ∞`; the
description of the diagram in Section 5.3 has the word "counter-clockwise" here. -/
structure MeetsAt (L : Wrapped stop c) (L' : Wrapped stop c') (D : WDiag G)
    (ρ r : Strand G → ℝ) : Prop where
  base : ∀ p, L.g p (ρ p) = L'.g (D.act p) (ρ p) + 2 * π * D.wind p
  fibre : ∀ p, L.h p (r p) = L'.h (D.act p) (r p) - 2 * π * D.wt p

/-- `L` and `L'` have an intersection point with the diagram `D`: `D` lies in the image of the map
of Proposition 5.10. -/
def IsInter (L : Wrapped stop c) (L' : Wrapped stop c') (D : WDiag G) : Prop :=
  ∃ ρ r, MeetsAt L L' D ρ r

/-- The coordinates `y_p` of the point of `L` with `log|y_p| = ρ p`. -/
def Wrapped.y (L : Wrapped stop c) (ρ : Strand G → ℝ) (p : Strand G) : ℂ :=
  Complex.exp (ρ p + L.g p (ρ p) * Complex.I)

/-- The coordinates `u_p` of the point of `L` with `log|u_p| = r p`. -/
def Wrapped.u (L : Wrapped stop c) (r : Strand G → ℝ) (p : Strand G) : ℂ :=
  Complex.exp (r p + L.h p (r p) * Complex.I)

end Coulomb

end
