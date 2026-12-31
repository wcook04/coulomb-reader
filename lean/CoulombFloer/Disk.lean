/-
Copyright (c) 2026 Will Cook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Cook
-/
module

public import CoulombFloer.CoulombRing
public import CoulombFloer.Wrapped
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Analysis.Calculus.DiffContOnCl

/-!
# Holomorphic triangles as families of polynomials

Theorem 3.11 of the paper (Theorem 1.5 in the introduction) describes a holomorphic map from a disk
to the Coulomb branch by its projection to `T/W = ∏ Sym^{d_i} ℂ*` and a function `u` on the
associated branched cover of the disk. Here the projection is a family of monic polynomials `P i`
whose roots are the `y_{i,α}`, and `u` is recorded by a second family `Q i` of smaller degree, with
`u = Q i / (P i)'` at a root of `P i`. The conditions of the theorem become conditions on the zeros
of holomorphic functions of one variable.

For `d i = 0` the only values are `P i = 1` and `Q i = 0`, and all functions below have the value
`1` there. For `d i = 1` one has `P i = t - y` and `Q i = u`.

## Main definitions

* `Coulomb.DiskData`, `Coulomb.DiskData.AtPoint`: the pairs of families, and their coordinates.
* `Coulomb.matterFn`, `Coulomb.rootFn`: the equations of the matter and the root divisors on a disk.
* `Coulomb.IsWeakDisk`, `Coulomb.IsTransverse`, `Coulomb.Lifts`: the conditions of Theorem 3.11.
* `Coulomb.Triangles`: the holomorphic triangles with given corners.
* `Coulomb.DiskTheorem`: Theorem 3.11 for these pairs, as a statement.
-/

@[expose] public noncomputable section

open Polynomial Set
open scoped Real

namespace Coulomb

variable {G : FramedQuiver} {stop : ℝ} {c c₁ c₂ c₃ : Config G}

/-- A family of pairs of polynomials over the disk, for each vertex `i`. The polynomial
`P i z = ∏ (t - y_{i,α}(z))` describes the map to `Sym^{d_i} ℂ*`, and `u = Q i z (y) / (P i z)'(y)`
at a root `y` of `P i z` is the function `Φ_u` of Theorem 3.11. -/
@[ext] structure DiskData (G : FramedQuiver) where
  /-- The monic polynomial with the roots `y_{i,α}`. -/
  P : Fin G.n → ℂ → ℂ[X]
  /-- The polynomial that interpolates the values `u_{i,α} (P i)'(y_{i,α})`. -/
  Q : Fin G.n → ℂ → ℂ[X]

/-- The open unit disk, the interior of the source of the holomorphic maps. -/
def 𝔻 : Set ℂ := Metric.ball 0 1

/-- The closed unit disk, the source of the holomorphic maps. -/
def 𝔻c : Set ℂ := Metric.closedBall 0 1

/-- At `z` the family is the point with the coordinates `(u, y)` of Theorem 1.2: the roots of
`P i z` are the `y_{i,α}`, and `Q i z` takes the value `u_{i,α} (P i z)'(y_{i,α})` at `y_{i,α}`. It
is used where the `y_{i,α}` with the same `i` are distinct; then `(P i z)'(y_{i,α}) ≠ 0`, and by
Lagrange interpolation `u` and the polynomial `Q i z` of degree less than `d i` determine each
other. -/
structure DiskData.AtPoint (T : DiskData G) (z : ℂ) (u y : Strand G → ℂ) : Prop where
  base : ∀ i, T.P i z = ∏ α, (X - C (y ⟨i, α⟩))
  fibre : ∀ p, (T.Q p.1 z).eval (y p) = u p * (T.P p.1 z).derivative.eval (y p)

/-- At `z` the family is the point of `L` with `log|y_p| = ρ p` and `log|u_p| = r p`. -/
abbrev DiskData.On (T : DiskData G) (z : ℂ) (L : Wrapped stop c) (ρ r : Strand G → ℝ) : Prop :=
  T.AtPoint z (L.u r) (L.y ρ)

/-- The product of the pull-backs of `Δ_F` and `Δ_I` of Section 3.4 (up to sign), for a family with
`P i z` monic of degree `d i`. It is zero exactly where the disk meets a framing or an internal
matter divisor: `P i` has the root `a_r` for a red point `r` with label `i`, or `P i` and `P j` have
a common root for an arrow `(i) → (j)`. The resultant is taken at the degrees of `P i z` and
`P j z`. -/
def matterFn (T : DiskData G) (z : ℂ) : ℂ :=
  (∏ r : G.Red, (T.P (G.redLab r) z).eval (G.a r)) *
    ∏ x : Fin G.n × Fin G.n, if G.arr x.1 x.2 then (T.P x.1 z).resultant (T.P x.2 z) else 1

/-- The pull-back of the equation of the root divisor in `T/W` (Section 3.4), for a family with
`P i z` monic of degree `d i`. The discriminant of `P i z` is the product of the
`(y_{i,α} - y_{i,β})²` over `α < β`. It is a reduced equation of the image of the root hyperplanes
in `Sym^{d_i} ℂ*`, and it is `1` for `d i ≤ 1`. -/
def rootFn (T : DiskData G) (z : ℂ) : ℂ := ∏ i, (T.P i z).discr

/-- A family of pairs that is holomorphic in the open disk and continuous on the closed disk, for
which `u` has no pole except from `P'` and, in the open disk, no zero away from the matter divisors
(condition (0) of Theorem 3.11). The coefficients of `Q i` are the functions
`∑ u_{i,α} e_k(y_{i,β} : β ≠ α)` up to sign. They are regular on `M^×(Γ, d)`, as dressed forms of
the monopole operator of Proposition 3.7, so that a holomorphic disk in `M^×(Γ, d)` gives such a
family; this is not proved here. The field `off` fixes the values outside the closed disk, so that
equal disks are equal data. -/
structure IsWeakDisk (T : DiskData G) : Prop where
  off : ∀ i, ∀ z ∉ 𝔻c, T.P i z = 0 ∧ T.Q i z = 0
  monic : ∀ i, ∀ z ∈ 𝔻c, (T.P i z).Monic ∧ (T.P i z).natDegree = G.d i
  eval_zero : ∀ i, ∀ z ∈ 𝔻c, (T.P i z).eval 0 ≠ 0
  degree_lt : ∀ i z, (T.Q i z).degree < G.d i
  holo : ∀ i k, DiffContOnCl ℂ (fun z ↦ (T.P i z).coeff k) 𝔻 ∧
    DiffContOnCl ℂ (fun z ↦ (T.Q i z).coeff k) 𝔻
  zeros : ∀ i, ∀ z ∈ 𝔻, ∀ y, (T.P i z).IsRoot y → (T.Q i z).IsRoot y →
    (∃ r, G.redLab r = i ∧ y = G.a r) ∨ ∃ j, (G.arr i j ∨ G.arr j i) ∧ (T.P j z).IsRoot y

/-- The disk meets the image of `T \ T_O` in `T/W` transversely, the hypothesis of Theorem 3.11: it
meets the divisors with multiplicity one and at different points of the disk. In terms of
equations, the product of all of them has only simple zeros in the open disk. For a weak disk this
product is holomorphic there, so that `deriv` is its derivative. -/
def IsTransverse (T : DiskData G) : Prop :=
  ∀ z ∈ 𝔻, matterFn T z * rootFn T z = 0 → deriv (fun w ↦ matterFn T w * rootFn T w) z ≠ 0

/-- Conditions (2) and (3) of Theorem 3.11, for a transverse weak disk. `red`: `u` is zero over a
framing divisor. `internal`: over the divisor of an arrow `(i) → (j)`, exactly one of the values of
`u` at the two points of the cover is zero. `simple`: these zeros are simple. The function in
`simple` is, up to sign, the product of the values of `Q i z` at the roots of `P i z`; the second
degree is `d i - 1`, the bound for `Q i z`, and for `d i = 0` the function is `1`. Condition (1), a
simple pole of `u` over a root point, follows from `IsWeakDisk.zeros` and `IsTransverse`: `Q i z` is
not zero at the double root, and `(P i z)'` has a simple zero there on the cover. -/
structure Lifts (T : DiskData G) : Prop where
  red : ∀ r, ∀ z ∈ 𝔻, (T.P (G.redLab r) z).IsRoot (G.a r) → (T.Q (G.redLab r) z).IsRoot (G.a r)
  internal : ∀ i j, G.arr i j → ∀ z ∈ 𝔻, ∀ y, (T.P i z).IsRoot y → (T.P j z).IsRoot y →
    ((T.Q i z).IsRoot y ↔ ¬ (T.Q j z).IsRoot y)
  simple : ∀ i, ∀ z ∈ 𝔻, (T.P i z).resultant (T.Q i z) (G.d i) (G.d i - 1) = 0 →
    deriv (fun w ↦ (T.P i w).resultant (T.Q i w) (G.d i) (G.d i - 1)) z ≠ 0

/-- The closed arc `{exp (i t) : a ≤ t ≤ b}` of the unit circle, with its end points. -/
def arc (a b : ℝ) : Set ℂ := (fun t : ℝ ↦ Complex.exp (t * Complex.I)) '' Icc a b

/-- A weak disk with boundary on `L₁`, `L₂`, `L₃`, in this order counterclockwise. The corners
`p₁₃`, `p₁₂`, `p₂₃` are at `1`, `e^{2πi/3}`, `e^{4πi/3}`. A disk with three marked points on the
boundary has no automorphisms and no moduli, so different families are different disks. -/
structure IsWeakTriangle (L₁ : Wrapped stop c₁) (L₂ : Wrapped stop c₂) (L₃ : Wrapped stop c₃)
    (T : DiskData G) : Prop extends IsWeakDisk T where
  arc₁ : ∀ z ∈ arc 0 (2 * π / 3), ∃ ρ r, T.On z L₁ ρ r
  arc₂ : ∀ z ∈ arc (2 * π / 3) (4 * π / 3), ∃ ρ r, T.On z L₂ ρ r
  arc₃ : ∀ z ∈ arc (4 * π / 3) (2 * π), ∃ ρ r, T.On z L₃ ρ r

/-- A holomorphic triangle in `M^×(Γ, d)`, transverse to the divisors, that contributes to the
composition of Section 5.4 with the inputs `D₁₂`, `D₂₃` and the output `D₁₃`. -/
structure IsTriangle (L₁ : Wrapped stop c₁) (L₂ : Wrapped stop c₂) (L₃ : Wrapped stop c₃)
    (D₁₂ D₂₃ D₁₃ : WDiag G) (T : DiskData G) : Prop
    extends IsWeakTriangle L₁ L₂ L₃ T, Lifts T where
  transverse : IsTransverse T
  corner₁₃ : ∃ ρ r, T.On 1 L₁ ρ r ∧ MeetsAt L₁ L₃ D₁₃ ρ r
  corner₁₂ : ∃ ρ r, T.On (Complex.exp (2 * π / 3 * Complex.I)) L₁ ρ r ∧ MeetsAt L₁ L₂ D₁₂ ρ r
  corner₂₃ : ∃ ρ r, T.On (Complex.exp (4 * π / 3 * Complex.I)) L₂ ρ r ∧ MeetsAt L₂ L₃ D₂₃ ρ r

/-- The set of holomorphic triangles with the inputs `D₁₂`, `D₂₃` and the output `D₁₃`
(Section 5.4). -/
def Triangles (L₁ : Wrapped stop c₁) (L₂ : Wrapped stop c₂) (L₃ : Wrapped stop c₃)
    (D₁₂ D₂₃ D₁₃ : WDiag G) : Set (DiskData G) :=
  {T | IsTriangle L₁ L₂ L₃ D₁₂ D₂₃ D₁₃ T}

/-- **Theorem 3.11** (Theorem 1.5) for the pairs `(P, Q)`: a transverse weak disk whose boundary
lies over `T_O`, with `u` finite and not zero there, satisfies the lifting conditions exactly when
it comes from a map to `M^×(Γ, d)` that is holomorphic in the open disk and continuous on the closed
disk. A map to an affine variety is holomorphic when its composite with every regular function is.
The remaining part of the bijection of Theorem 3.11, that every map to `M^×(Γ, d)` with a transverse
projection comes from a weak disk, is not included in this statement. It is a `Prop`; it is not
proved here. -/
def DiskTheorem (G : FramedQuiver) : Prop :=
  ∀ T : DiskData G, IsWeakDisk T → IsTransverse T →
    (∀ z ∈ Metric.sphere (0 : ℂ) 1, matterFn T z * rootFn T z ≠ 0 ∧
      ∀ i, (T.P i z).resultant (T.Q i z) (G.d i) (G.d i - 1) ≠ 0) →
    (Lifts T ↔ ∃ φ : ℂ → Point G, (∀ f, DiffContOnCl ℂ (fun z ↦ φ z f) 𝔻) ∧
      ∀ z ∈ 𝔻c, matterFn T z * rootFn T z ≠ 0 → ∃ u y, IsAt G (φ z) u y ∧ T.AtPoint z u y)

end Coulomb

end
