/-
Copyright (c) 2026 Will Cook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Cook
-/
module

public import CoulombFloer.Quiver
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# The multiplicative Coulomb branch by abelianization

Sections 2 and 3 of the paper: the ring of functions of the multiplicative Coulomb branch
`M^×(Γ, d)`, written as a ring of rational functions in the abelianized coordinates `x`, `y`, and
the coordinates `u` over the open set `T_O`. The paper defines the ring by equivariant K-theory
(Definition 2.1). Here it is described by its behavior at each wall (Proposition 2.15). That the
two rings agree is an identification in prose, which is not proved here.

## Main definitions

* `Coulomb.RatFun`: rational functions in `x`, `y`, with the action `Coulomb.weylAct` of `W`.
* `Coulomb.Wall`: the root hyperplanes and the internal matter hyperplanes.
* `Coulomb.coulombRing`: the ring of functions of `M^×(Γ, d)`.
* `Coulomb.Point`, `Coulomb.IsAt`: its complex points, and the coordinates `(u, y)` of a point.
* `Coulomb.superW`: the potential `W`.
-/

@[expose] public noncomputable section

namespace Coulomb

variable (G : FramedQuiver)

/-- The Weyl group `W` of `∏ GL(d_i)`, a product of symmetric groups. -/
abbrev Weyl := ∀ i : Fin G.n, Equiv.Perm (Fin (G.d i))

variable {G} in
/-- `W` permutes the strands. -/
def Weyl.act (σ : Weyl G) : Equiv.Perm (Strand G) := Equiv.sigmaCongrRight σ

/-- Rational functions in the abelianized coordinates `x` (`Sum.inl`) and `y` (`Sum.inr`) of
Definition 2.7: the field of fractions of the ring of functions of `T^∨ × T`. -/
abbrev RatFun := FractionRing (MvPolynomial (Strand G ⊕ Strand G) ℂ)

/-- The coordinate `x_p` on `T^∨` (Definition 2.7). -/
def xVar (p : Strand G) : RatFun G :=
  algebraMap (MvPolynomial (Strand G ⊕ Strand G) ℂ) _ (MvPolynomial.X (Sum.inl p))

/-- The coordinate `y_p` on `T` (Definition 2.7). -/
def yVar (p : Strand G) : RatFun G :=
  algebraMap (MvPolynomial (Strand G ⊕ Strand G) ℂ) _ (MvPolynomial.X (Sum.inr p))

/-- `W` permutes the `x` and the `y` simultaneously. -/
def weylAct (σ : Weyl G) : RatFun G ≃ₐ[ℂ] RatFun G :=
  IsFractionRing.algEquivOfAlgEquiv
    (MvPolynomial.renameEquiv ℂ (Equiv.sumCongr (Weyl.act σ) (Weyl.act σ)))

/-- The hyperplanes of `T` over which the unframed Coulomb branch degenerates (Section 3.4). The
framing hyperplanes `y_p = a_r` are not among them, since `M^×(Γ, d)` does not depend on `a`. A root
hyperplane occurs twice, as `(p, q)` and as `(q, p)`. -/
inductive Wall
  /-- The root hyperplane `y_p = y_q`, for two strands of equal label. -/
  | root (p q : Strand G) (ne : p ≠ q) (same : p.1 = q.1)
  /-- The internal matter hyperplane `y_tail = y_head`, for an arrow of the quiver. -/
  | matter (tail head : Strand G) (h : G.arr tail.1 head.1)

variable {G} in
/-- The equation of a wall. It is not zero, because the two strands are distinct. -/
def Wall.eqn : Wall G → RatFun G
  | .root p q _ _ => yVar G p - yVar G q
  | .matter t h _ => yVar G t - yVar G h

/-- Functions on `T^∨ ×` (`T` minus all walls), as in Proposition 2.15(1). -/
def openRing : Subalgebra ℂ (RatFun G) :=
  Algebra.adjoin ℂ
    ({f | ∃ p, f = xVar G p ∨ f = (xVar G p)⁻¹ ∨ f = yVar G p ∨ f = (yVar G p)⁻¹} ∪
      {f | ∃ H : Wall G, f = H.eqn⁻¹})

variable {G} in
/-- Generators at one wall, besides the functions of `y`. At a root wall they are those of
Proposition 2.5. At the wall of an arrow `t → h` they are those of Proposition 2.4 in the
coordinates of Example 3.2: with `e = 1 - y_t / y_h` they are `x_h`, `x_h⁻¹ e`, `x_t e`, `x_t⁻¹`,
`(x_t x_h)^{±1}`, and `x_s^{±1}` for the other strands `s`. -/
def Wall.gens : Wall G → Set (RatFun G)
  | .root p q _ _ => {f | (∃ s, f = xVar G s ∨ f = (xVar G s)⁻¹) ∨
      f = (xVar G p / xVar G q - 1) / (yVar G p / yVar G q - 1)}
  | .matter t h _ => {f | (∃ s, s ≠ t ∧ s ≠ h ∧ (f = xVar G s ∨ f = (xVar G s)⁻¹)) ∨
      f = xVar G h ∨ f = (xVar G h)⁻¹ * (1 - yVar G t / yVar G h) ∨
      f = xVar G t * (1 - yVar G t / yVar G h) ∨ f = (xVar G t)⁻¹ ∨
      f = xVar G t * xVar G h ∨ f = (xVar G t * xVar G h)⁻¹}

variable {G} in
/-- Functions on the part of the unfolded Coulomb branch that lies over the complement of all walls
other than `H` (Proposition 2.15(2) and (3)). -/
def Wall.localRing (H : Wall G) : Subalgebra ℂ (RatFun G) :=
  Algebra.adjoin ℂ (H.gens ∪ {f | ∃ p, f = yVar G p ∨ f = (yVar G p)⁻¹} ∪
    {f | ∃ H' : Wall G, H'.eqn ≠ H.eqn ∧ H'.eqn ≠ -H.eqn ∧ f = H'.eqn⁻¹})

/-- The ring of functions of `M^×(Γ, d)`, by abelianization: the rational functions that are
invariant under `W`, regular away from the walls, and in the local ring of each wall. It is
identified with the ring of Definition 2.1 only in prose: that needs the K-theoretic ring to be the
intersection of its localizations in codimension 1, which is not proved here. Without walls the
last condition is empty and the ring consists of the invariant Laurent polynomials (Example 3.1).
-/
def coulombRing : Subalgebra ℂ (RatFun G) :=
  (⨅ σ : Weyl G, AlgHom.equalizer (weylAct G σ : RatFun G →ₐ[ℂ] RatFun G) (AlgHom.id ℂ _)) ⊓
    openRing G ⊓ ⨅ H : Wall G, H.localRing

/-- The complex points of `M^×(Γ, d) = Spec` of its ring of functions (Definition 2.1). -/
abbrev Point := coulombRing G →ₐ[ℂ] ℂ

/-- The set `T_O` of Definition 1.1: the points of `T` that lie on no root hyperplane, no internal
matter hyperplane and no framing hyperplane. -/
def TO : Set (Strand G → ℂ) :=
  {y | (∀ p, y p ≠ 0) ∧ (∀ p q, p ≠ q → p.1 = q.1 → y p ≠ y q) ∧
    (∀ p q, G.arr p.1 q.1 → y p ≠ y q) ∧ ∀ p r, G.redLab r = p.1 → y p ≠ G.a r}

/-- The product `x_p u_p` of Definition 3.8 at the point `y`. For `y ∈ T_O` no
denominator is zero and the value is not zero. The `y_{i,α}` in the framing factor of the
definition is read as `y_p`. -/
def uFactor (y : Strand G → ℂ) (p : Strand G) : ℂ :=
  (∏ q : Strand G, if G.arr q.1 p.1 then 1 - y q / y p else 1) *
    (∏ r : G.Red, if G.redLab r = p.1 then 1 - G.a r / y p else 1) /
    ∏ q : Strand G, if q.1 = p.1 ∧ q ≠ p then 1 - y p / y q else 1

/-- The point `φ` lies over `T_O` and has the coordinates `(u, y)` of Theorem 1.2: every function
`f = N / Q` takes at `φ` the value `N / Q` at `x_p = uFactor y p / u_p`, `y`, whenever `Q` does not
vanish there. Permuting `u` and `y` by the same element of `W` gives coordinates of the same
point. -/
def IsAt (φ : Point G) (u y : Strand G → ℂ) : Prop :=
  y ∈ TO G ∧ (∀ p, u p ≠ 0) ∧
    ∀ (f : coulombRing G) (N Q : MvPolynomial (Strand G ⊕ Strand G) ℂ),
      MvPolynomial.eval (Sum.elim (fun p ↦ uFactor G y p / u p) y) Q ≠ 0 →
      (f : RatFun G) * algebraMap _ _ Q = algebraMap _ _ N →
      φ f * MvPolynomial.eval (Sum.elim (fun p ↦ uFactor G y p / u p) y) Q =
        MvPolynomial.eval (Sum.elim (fun p ↦ uFactor G y p / u p) y) N

/-- The coordinate `u_p` of Definition 3.8 as a rational function. -/
def uRat (p : Strand G) : RatFun G :=
  (xVar G p)⁻¹ * ((∏ q : Strand G, if G.arr q.1 p.1 then 1 - yVar G q / yVar G p else 1) *
    (∏ r : G.Red, if G.redLab r = p.1 then 1 - algebraMap ℂ (RatFun G) (G.a r) / yVar G p else 1) /
    ∏ q : Strand G, if q.1 = p.1 ∧ q ≠ p then 1 - yVar G p / yVar G q else 1)

/-- The potential `W = ∑ u_p` of Theorem 1.2, as a rational function. -/
def superW : RatFun G := ∑ p, uRat G p

end Coulomb

end
