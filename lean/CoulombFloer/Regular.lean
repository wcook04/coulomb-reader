/-
Copyright (c) 2026 Will Cook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Cook
-/
module

public import CoulombFloer.Disk
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Regular triples of Lagrangians

The counts of triangles are taken for a generic choice of the wrapped Lagrangians, with the given
complex structure (Section 8.3 of the paper). This file says what generic means: there are no
holomorphic bigons except the constant ones, all triangles are transverse to the divisors, and no
triangle has a first-order deformation. The first two conditions are asked for weak disks, which
include the holomorphic disks in `M^×(Γ, d)` and also families that violate `Lifts`.

A first-order deformation of `(P, Q)` is a pair `(A, B)` of families of polynomials, the derivatives
of `P` and `Q`. A root `y` of `P` moves with the velocity `-A(y) / P'(y)`. Over a matter point the
zero of `Q` has to move with the intersection point. Over a root point there is no condition. At a
corner the conditions on the two boundary arcs together force the velocities of `y` and `u` to be
zero, because the two Lagrangians are transverse there.

## Main definitions

* `Coulomb.IsWeakBigon`, `Coulomb.RegularPair`: bigons, and pairs without nonconstant bigons.
* `Coulomb.IsDeformation`: the first-order deformations of a triangle.
* `Coulomb.RegularTriple`: the triples of Lagrangians for which triangles are counted.
-/

@[expose] public noncomputable section

open Polynomial Set
open scoped Real

namespace Coulomb

variable {G : FramedQuiver} {stop : ℝ} {c c' c₁ c₂ c₃ : Config G}

/-- A weak disk with the upper half of the boundary on `L` and the lower half on `L'`: a bigon with
corners at `1` and `-1`, which may be any two intersection points. -/
def IsWeakBigon (L : Wrapped stop c) (L' : Wrapped stop c') (T : DiskData G) : Prop :=
  IsWeakDisk T ∧ (∀ z ∈ arc 0 π, ∃ ρ r, T.On z L ρ r) ∧
    ∀ z ∈ arc π (2 * π), ∃ ρ r, T.On z L' ρ r

/-- The family does not depend on the point of the closed disk. -/
def IsConstantDisk (T : DiskData G) : Prop :=
  ∀ i, ∀ z ∈ 𝔻c, T.P i z = T.P i 0 ∧ T.Q i z = T.Q i 0

/-- The velocity of the simple root `y` of `P` when `P` moves with the velocity `A`. -/
def rootVel (P A : ℂ[X]) (y : ℂ) : ℂ := -A.eval y / P.derivative.eval y

/-- The velocity of `log u`, where `u = Q(y) / P'(y)` at the simple root `y` of `P`, when `P` and
`Q` move with the velocities `A` and `B`. It is used where `u ≠ 0`, so that no denominator is
zero. -/
def fibreVel (P Q A B : ℂ[X]) (y : ℂ) : ℂ :=
  (B.eval y + Q.derivative.eval y * rootVel P A y) / Q.eval y -
    (A.derivative.eval y + P.derivative.derivative.eval y * rootVel P A y) / P.derivative.eval y

/-- The deformation `V` of `T` is tangent to `L` at the boundary point `z`, where `T` is the point
of `L` with the coordinates `(ρ, r)`. With `y = exp (ρ + i g(ρ))` the velocity `v` of `log y` has to
satisfy `Im v = g'(ρ) Re v`, and in the same way for `u` and `h`. On `L` the `y_p` of equal label
are distinct and `u_p ≠ 0`, so the velocities are defined. -/
def TangentOn (T V : DiskData G) (z : ℂ) (L : Wrapped stop c) (ρ r : Strand G → ℝ) : Prop :=
  ∀ p : Strand G,
    let v := rootVel (T.P p.1 z) (V.P p.1 z) (L.y ρ p) / L.y ρ p
    let w := fibreVel (T.P p.1 z) (T.Q p.1 z) (V.P p.1 z) (V.Q p.1 z) (L.y ρ p)
    v.im = deriv (L.g p) (ρ p) * v.re ∧ w.im = deriv (L.h p) (r p) * w.re

/-- The derivative in `z` of the value of a family of polynomials at the fixed point `y`. -/
def dz (F : ℂ → ℂ[X]) (z y : ℂ) : ℂ := deriv (fun w ↦ (F w).eval y) z

/-- `V` is a first-order deformation of the triangle `T`: its components `V.P`, `V.Q` are the
velocities of `T.P`, `T.Q`. They have degree less than `d i`, since `P i` stays monic. On the
boundary `V` is tangent to the Lagrangians. By `red` and `internal` the conditions (2) and (3) of
Theorem 3.11 are preserved: the equation in `red` says that the zeros in `z` of `P(a_r)` and
`Q(a_r)` move together, and the determinant in `internal` is zero exactly when the three equations
`P i = P j = Q k = 0` in `(z, y)` have a common solution to first order, where the gradients of the
first two are linearly independent by transversality. -/
structure IsDeformation (L₁ : Wrapped stop c₁) (L₂ : Wrapped stop c₂) (L₃ : Wrapped stop c₃)
    (T V : DiskData G) : Prop where
  off : ∀ i, ∀ z ∉ 𝔻c, V.P i z = 0 ∧ V.Q i z = 0
  degree_lt : ∀ i z, (V.P i z).degree < G.d i ∧ (V.Q i z).degree < G.d i
  holo : ∀ i k, DiffContOnCl ℂ (fun z ↦ (V.P i z).coeff k) 𝔻 ∧
    DiffContOnCl ℂ (fun z ↦ (V.Q i z).coeff k) 𝔻
  arc₁ : ∀ z ∈ arc 0 (2 * π / 3), ∀ ρ r, T.On z L₁ ρ r → TangentOn T V z L₁ ρ r
  arc₂ : ∀ z ∈ arc (2 * π / 3) (4 * π / 3), ∀ ρ r, T.On z L₂ ρ r → TangentOn T V z L₂ ρ r
  arc₃ : ∀ z ∈ arc (4 * π / 3) (2 * π), ∀ ρ r, T.On z L₃ ρ r → TangentOn T V z L₃ ρ r
  red : ∀ r, ∀ z ∈ 𝔻, (T.P (G.redLab r) z).IsRoot (G.a r) →
    dz (T.P (G.redLab r)) z (G.a r) * (V.Q (G.redLab r) z).eval (G.a r) =
      dz (T.Q (G.redLab r)) z (G.a r) * (V.P (G.redLab r) z).eval (G.a r)
  internal : ∀ i j k, G.arr i j → (k = i ∨ k = j) → ∀ z ∈ 𝔻, ∀ y,
    (T.P i z).IsRoot y → (T.P j z).IsRoot y → (T.Q k z).IsRoot y →
    Matrix.det !![dz (T.P i) z y, (T.P i z).derivative.eval y, (V.P i z).eval y;
                  dz (T.P j) z y, (T.P j z).derivative.eval y, (V.P j z).eval y;
                  dz (T.Q k) z y, (T.Q k z).derivative.eval y, (V.Q k z).eval y] = 0

/-- `L > L'` in the sense of Section 5.3, and every weak bigon between them is constant. Weak bigons
include all holomorphic bigons in `M^×(Γ, d)`, and also families that violate the lifting conditions
of Theorem 3.11, so this asks for more than the absence of holomorphic bigons. Nonconstant bigons
occur in one-parameter families of Lagrangians; there the basis of intersection points changes
(Section 8.2). -/
structure RegularPair (L : Wrapped stop c) (L' : Wrapped stop c') : Prop where
  pos : Positive L L'
  bigon : ∀ T, IsWeakBigon L L' T → IsConstantDisk T

/-- The three Lagrangians are in general position, as in the "generic choice of base and fiber
Lagrangian positions" of Section 8.3. Every morphism has degree `0`, so a triangle has index `0`,
and it is regular when it has no first-order deformation except zero. The field `transverse` is
asked for all weak triangles, also for those that do not satisfy `Lifts`. -/
structure RegularTriple (L₁ : Wrapped stop c₁) (L₂ : Wrapped stop c₂) (L₃ : Wrapped stop c₃) :
    Prop where
  pair₁₂ : RegularPair L₁ L₂
  pair₂₃ : RegularPair L₂ L₃
  pair₁₃ : RegularPair L₁ L₃
  transverse : ∀ T, IsWeakTriangle L₁ L₂ L₃ T → IsTransverse T
  rigid : ∀ D₁₂ D₂₃ D₁₃, ∀ T ∈ Triangles L₁ L₂ L₃ D₁₂ D₂₃ D₁₃, ∀ V,
    IsDeformation L₁ L₂ L₃ T V → V = ⟨fun _ _ ↦ 0, fun _ _ ↦ 0⟩

end Coulomb

end
