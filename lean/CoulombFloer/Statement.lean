/-
Copyright (c) 2026 Will Cook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Cook
-/
module

public import CoulombFloer.Concat
public import CoulombFloer.KLRW
public import CoulombFloer.Model
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Smooth.Basic

/-!
# The main theorem

Theorem 1.7 of M. Aganagic, I. Danilenko, Y. Li, V. Shende and P. Zhou, *Quiver Hecke algebras from
Floer homology in Coulomb branches* (arXiv:2406.04258): if the multiplicative Coulomb branch
`M^×(Γ, d)` is smooth, the cylindrical KLRW category embeds in its Fukaya category with the
potential `W`, and a configuration `c` goes to the Lagrangian `T_c`. The two counts of triangles
that the paper proves first, in the complement of all divisors (Section 5) and in the complement of
the root divisor (Section 7), are stated separately.

## Main definitions

* `Coulomb.Stage1`: the triangles that miss all divisors.
* `Coulomb.Stage2`: the triangles that miss the root divisor.
* `Coulomb.MainTheoremFor`: the main theorem for one quiver, one stop and one choice of
  coefficients.
* `Coulomb.MainTheorem`: Theorem 1.7 over `ℂ[η, ħ]`.
* `Coulomb.MainTheoremAtOne`, `Coulomb.MainTheoremADE`, `Coulomb.MainTheoremMod2`: the theorem at
  `η = ħ = 1`, for quivers of type A, D, E, and modulo 2.

## What is stated, what is proved, and what is not

*Stated.* The statement is about explicit Lagrangians, their intersection points, explicit
holomorphic triangles in the cylindrical model of `M^×(Γ, d)`, and the intersection numbers of these
triangles with the matter and the root divisors. It says that these data, in the limit of wrapping,
define the KLRW category of Figure 1. Each definition is a formula that can be compared with the
paper. The definitions use Mathlib only.

*Proved.* The statements of this file are definitions of type `Prop`, and none of them is proved
here. What is proved about them and about the definitions stands in other files of this folder.
* `CoulombFloer.Embedding` derives the embedding from the main theorem: a full and faithful linear
  functor from the KLRW category to every linear category whose morphisms and products are computed
  by the same counts, that is, which satisfies `Coulomb.IsWrappedModel` with the same signs.
  `CoulombFloer.LibraryTarget` does this for the homotopy category of an `A∞` category.
* `CoulombFloer.Tests` proves the conclusion of the main theorem if all `d i` are `0`, where the
  only triangle is constant.
* `CoulombFloer.Basis` proves that every weighted taut diagram is represented by a chain of
  elementary diagrams, and that the taut diagrams are linearly independent over a domain with `η`
  and `ħ` different from `0`. Over such a domain clause (3) of `Coulomb.MainTheoremFor` follows from
  clause (2).
* `CoulombFloer.ConcatAssoc` proves that the product with the coefficients of `Coulomb.Stage2` is
  associative.
* `CoulombFloer.OneVertex` proves that `W` is a regular function on `M^×(Γ, d)`, and that
  `M^×(Γ, d)` is smooth for one vertex with `d = 1`, so that the hypothesis of the main theorem can
  be satisfied.
* `CoulombFloer.Intersections` proves Proposition 5.10. `CoulombFloer.Generators` proves that every
  weighted diagram is a generator for some wrapping.
* `CoulombFloer.Uniqueness` proves the uniqueness in Lemma 5.3. `CoulombFloer.Winding` computes the
  weight of the output of a triangle for one vertex with `d = 1`.
* `CoulombFloer.LibraryLagrangians` proves that the wrapped versions of the `T_c` are Lagrangian,
  and `CoulombFloer.LibraryDisks` proves that the disks are pseudoholomorphic away from the
  divisors, both in logarithmic coordinates.

*Not proved.* The main theorem, the two counts and Theorem 3.11 (`Coulomb.DiskTheorem`) are stated
and not proved. In particular the existence of the triangles, compactness, and the existence of
enough regular triples of Lagrangians are not proved; the last is a part of the conclusion of the
main theorem.

*Identified in prose only.*
* The signs of the triangles that meet the root divisor. The paper takes them from a choice of
  orientations, which it does not write down. The main theorem says that suitable signs exist, and
  the embedding applies to a category whose products are counted with the same signs. Modulo 2 there
  are no signs (`Coulomb.MainTheoremMod2`).
* No Fukaya category, no Liouville structure and no almost complex structure at infinity is
  constructed. That the full subcategory of the partially wrapped Fukaya category of
  `(M^×(Γ, d), W)` on the `T_c` satisfies `Coulomb.IsWrappedModel` is not a statement of this
  development.
* The ring `Coulomb.coulombRing` is defined by abelianization. That it is the ring of
  Definition 2.1, which is defined by equivariant K-theory, is not proved.
  `Coulomb.MainTheoremADE` does not use this ring.
* Triangles are given by pairs of families of polynomials. That these are the holomorphic maps to
  `M^×(Γ, d)` is the content of Theorem 3.11.
* The complex structure is fixed, and only the Lagrangians are moved into general position. That
  this gives enough regular triples is a part of what is stated.

*Left out.* Higher products are not mentioned; on these objects they vanish for reasons of degree.
The gradings of Section 6 and Conjecture 1.8 on generation are not included.
-/

@[expose] public noncomputable section

open Set
open scoped Real

namespace Coulomb

open Classical in
/-- **The triangles that miss all divisors**, the count of Proposition 5.11, which is used for
Theorem 5.12. There is exactly one such triangle if `D₁₃` is the concatenation of `D₁₂` and `D₂₃`
with the weights added, and no bigon is removed between strands of equal or adjacent labels or
between a strand and a red strand of its label. Otherwise there is none. No general position is
assumed: these triangles are unique for every positive triple. It is a `Prop`; it is not proved
here. -/
def Stage1 (G : FramedQuiver) (stop : ℝ) : Prop :=
  ∀ (c₁ c₂ c₃ : Config G) (L₁ : Wrapped stop c₁) (L₂ : Wrapped stop c₂) (L₃ : Wrapped stop c₃),
    Positive L₁ L₂ → Positive L₂ L₃ → Positive L₁ L₃ →
    ∀ D₁₂ D₂₃ D₁₃, IsInter L₁ L₂ D₁₂ → IsInter L₂ L₃ D₂₃ →
      {T ∈ Triangles L₁ L₂ L₃ D₁₂ D₂₃ D₁₃ | matterNo T = 0 ∧ rootNo T = 0}.encard =
        if D₁₃.toDiag = D₁₂.toDiag.comp D₂₃.toDiag ∧
            (∀ p, D₁₃.wt p = D₁₂.wt p + D₂₃.wt (D₁₂.toDiag.act p)) ∧
            NoRootBigon D₁₂.toDiag D₂₃.toDiag c₁ c₂ c₃ ∧
            (∀ p q, G.arr q.1 p.1 → bigon D₁₂.toDiag D₂₃.toDiag c₁ c₂ c₃ p q = 0) ∧
            (∀ p r, G.redLab r = p.1 → bigonRed D₁₂.toDiag D₂₃.toDiag c₁ c₂ c₃ p r = 0)
        then 1 else 0

/-- **The triangles that miss the root divisor**, the counts of Section 7.2, which are used for
Theorem 7.1. If these triangles are transverse to the matter divisors, there are finitely many with
given corners. If `D₁₃` is an intersection point of `L₁` and `L₃`, their number with signs is the
coefficient of the product in the KLRW category at `ħ = 0`. Both sides are taken at `η = 1`; the
power of `η` is the number of bigons that are removed between strands of adjacent labels and between
a strand and a red strand of its label. The hypothesis on `D₁₃` is needed, because each of these
bigons adds a dot, and a diagram with more dots than its inputs is an intersection point only after
sufficient wrapping (Proposition 5.10). It is a `Prop`; it is not proved here. -/
def Stage2 (G : FramedQuiver) (stop : ℝ) : Prop :=
  ∀ (c₁ c₂ c₃ : Config G) (L₁ : Wrapped stop c₁) (L₂ : Wrapped stop c₂) (L₃ : Wrapped stop c₃),
    Positive L₁ L₂ → Positive L₂ L₃ → Positive L₁ L₃ →
    (∀ T, IsWeakTriangle L₁ L₂ L₃ T → rootNo T = 0 → IsTransverse T) →
    ∀ D₁₂ D₂₃ D₁₃, IsInter L₁ L₂ D₁₂ → IsInter L₂ L₃ D₂₃ → IsInter L₁ L₃ D₁₃ →
      {T ∈ Triangles L₁ L₂ L₃ D₁₂ D₂₃ D₁₃ | rootNo T = 0}.Finite ∧
      ∑ᶠ T ∈ {T ∈ Triangles L₁ L₂ L₃ D₁₂ D₂₃ D₁₃ | rootNo T = 0}, (-1 : ℤ) ^ tailNo T =
        stage2Coeff c₁ c₂ c₃ D₁₂ D₂₃ D₁₃

variable (R : Type) [CommRing R] (η ħ : R)

/-- **The main theorem for one quiver, one stop and one choice of coefficients** (Theorem 1.7; its
proof is in Section 8.4). There are signs `ε` for the disks that meet the root divisor, and classes
`Φ L L' D` in the KLRW category for all weighted taut strand diagrams `D`, such that
1. the KLRW category with these classes is the wrapped Floer category of the `T_c`, with composition
   given by the weighted counts of holomorphic triangles;
2. `Φ L L' D` is the diagram `D` modulo diagrams with fewer crossings of equal label;
3. the classes `Φ L L' D` for different `D` are linearly independent.

For `ħ ≠ 0` the correction in (2) cannot be left out, since continuation maps do not preserve the
basis of intersection points (Section 8.2). The signs `ε` are not derived from orientations of the
moduli spaces: the statement says that signs with these properties exist. The functor of Section 8.4
sends a diagram to its class times a sign for each crossing of equal labels. Here these signs are
part of `Φ` and `ε`, so the sign in (2) is `+`. It is a `Prop`; it is not proved here. -/
def MainTheoremFor (G : FramedQuiver) (stop : ℝ) : Prop :=
  ∃ (ε : RootSign G stop)
    (Φ : ∀ {c c' : Config G}, Wrapped stop c → Wrapped stop c' → WDiag G →
      (klrwObj R η ħ c ⟶ klrwObj R η ħ c')),
    IsWrappedModel η ħ ε (klrwObj R η ħ) Φ ∧
    (∀ {c c' : Config G} (L : Wrapped stop c) (L' : Wrapped stop c') (D : WDiag G)
      (w : Word c c'), w.Represents D →
        Φ L L' D - cls R η ħ w ∈ crossLT R η ħ c c' (D.toDiag.sameCross c c')) ∧
    ∀ {c c' : Config G} (L : Wrapped stop c) (L' : Wrapped stop c'),
      LinearIndependent R (Φ L L')

/-- **Theorem 1.7** over `ℂ[η, ħ]`, as treated in Section 8. For a smooth multiplicative
Coulomb branch, the diagram category should realize the wrapped model defined by disk counts.
The root-divisor counts require the regularity and gluing in Remark 1.7a(1). Comparison with
the partially wrapped category is a separate question, Remark 1.7a(2).
The variable `X 0` is `η` and `X 1` is `ħ`. The stop may be anywhere strictly between `0` and
`2π`. The paper takes a small positive angle. This proposition is unproved in Lean. -/
def MainTheorem : Prop :=
  ∀ G : FramedQuiver, Algebra.Smooth ℂ (coulombRing G) → ∀ stop ∈ Ioo 0 (2 * π),
    MainTheoremFor (Coef ℂ) (MvPolynomial.X 0) (MvPolynomial.X 1) G stop

/-- Theorem 1.7 without parameters, as it is worded in the introduction of the paper: `η = ħ = 1`,
which is the count of disks without weights. It is a `Prop`; it is not proved here. -/
def MainTheoremAtOne : Prop :=
  ∀ G : FramedQuiver, Algebra.Smooth ℂ (coulombRing G) → ∀ stop ∈ Ioo 0 (2 * π),
    MainTheoremFor ℂ 1 1 G stop

/-- Theorem 1.7 for quivers of type A, D, E. Here `M^×(Γ, d)` is known to be smooth, as the paper
records in Theorem 1.7, and the statement does not use `coulombRing`. It is a `Prop`; it is not
proved here. -/
def MainTheoremADE : Prop :=
  ∀ G : FramedQuiver, G.IsADE → ∀ stop ∈ Ioo 0 (2 * π),
    MainTheoremFor (Coef ℂ) (MvPolynomial.X 0) (MvPolynomial.X 1) G stop

/-- The statement for type A, D, E with coefficients modulo 2, where all signs are `1` and no choice
of signs is left. It is an addition of this development and does not occur in the paper. It is a
`Prop`; it is not proved here. -/
def MainTheoremMod2 : Prop :=
  ∀ G : FramedQuiver, G.IsADE → ∀ stop ∈ Ioo 0 (2 * π),
    MainTheoremFor (Coef (ZMod 2)) (MvPolynomial.X 0) (MvPolynomial.X 1) G stop

end Coulomb

end
