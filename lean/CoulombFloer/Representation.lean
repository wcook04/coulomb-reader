/-
Copyright (c) 2026 Will Cook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Cook
-/
module

public import CoulombFloer.LeadingTerms
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# The relations do not make the KLRW category collapse

The representation of the KLRW category by the operators of `CoulombFloer.CrossingOperators`, over
the field of rational functions in one variable for each strand. Over a domain with `η` and `ħ`
different from `0`, a chain that draws a taut diagram is not zero in the KLRW category. In
particular the identities and the crossings are not zero.

## Main definitions

* `Coulomb.rep`: the representation over the field of rational functions.

## Main statements

* `Coulomb.cls_ne_zero`: a chain that draws a taut diagram is not zero.
* `Coulomb.id_ne_zero`, `Coulomb.crossing_ne_zero`: identities, and diagrams with one crossing.
* `Coulomb.dot_ne_smul_id`: a dot is not a multiple of the identity.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Coulomb

section Field

variable {R : Type} [CommRing R] {G : FramedQuiver} {K : Type} [Field K] [Algebra R K]
  {y : Strand G → K} {η ħ : R} {c c' : Config G}

/-- A chain that draws a taut diagram is not zero, if there is a field with suitable elements. -/
theorem cls_ne_zero_of_field (hy : Function.Injective y) (hy0 : ∀ p, y p ≠ 0)
    (hη : algebraMap R K η ≠ 0) (hħ : algebraMap R K ħ ≠ 0) {w : Word c c'} {D : Diag G} {k : ℕ}
    (h : w.IsTaut D k) : cls R η ħ w ≠ 0 := by
  intro h₀
  obtain ⟨l, h₁, h₂⟩ := h.exists_lead y (algebraMap R K η) (algebraMap R K ħ)
  have h₃ := leadProd_ne_zero hy hy0 hη hħ h₁
  rw [← repHom_cls y hy, h₀, map_zero, LinearMap.zero_apply, zero_sub] at h₂
  have h₄ := apply_eq_zero_of_mem_low h₂ le_rfl
  rw [neg_apply, smul_apply, vec, Finsupp.single_eq_same, smul_eq_mul, mul_one,
    neg_eq_zero] at h₄
  exact h₃ h₄

theorem eq_algebraMap_of_dot (hy : Function.Injective y) {p : Strand G} {r : R}
    (h : cls R η ħ (dotW c p) = r • 𝟙 (klrwObj R η ħ c)) : y p = algebraMap R K r := by
  have h₁ := congrArg (fun f ↦ repHom y hy η ħ c c f (vec Diag.one) Diag.one) h
  simp only [← cls_nil, map_smul, repHom_cls] at h₁
  have h₂ : pathOp y (algebraMap R K η) (algebraMap R K ħ)
      (𝟙 ((Paths.of (Config G)).obj c)) (vec Diag.one) = vec Diag.one := rfl
  rw [LinearMap.smul_apply, h₂, pathOp_dotW, mulOp_vec, Diag.val_one, smul_apply,
    smul_apply, vec, Finsupp.single_eq_same, smul_eq_mul, mul_one, Algebra.smul_def,
    mul_one] at h₁
  exact h₁

end Field

variable (R : Type) [CommRing R] (G : FramedQuiver)

/-- The rational functions over `R` in one variable for each strand. -/
abbrev StrandField := FractionRing (MvPolynomial (Strand G) R)

variable {G}

/-- The variable of a strand. -/
def strandVar (p : Strand G) : StrandField R G := algebraMap (MvPolynomial (Strand G) R) _ (.X p)

theorem algebraMap_polynomial_injective :
    Function.Injective (algebraMap (MvPolynomial (Strand G) R) (StrandField R G)) :=
  IsFractionRing.injective _ _

theorem algebraMap_strandField (r : R) :
    algebraMap R (StrandField R G) r = algebraMap (MvPolynomial (Strand G) R) _ (.C r) :=
  IsScalarTower.algebraMap_apply R (MvPolynomial (Strand G) R) _ r

theorem algebraMap_strandField_ne_zero {r : R} (h : r ≠ 0) :
    algebraMap R (StrandField R G) r ≠ 0 := by
  rw [algebraMap_strandField, map_ne_zero_iff _ (algebraMap_polynomial_injective R)]
  exact (map_ne_zero_iff _ (MvPolynomial.C_injective _ _)).2 h

theorem strandVar_injective [Nontrivial R] : Function.Injective (strandVar R (G := G)) :=
  (algebraMap_polynomial_injective R).comp MvPolynomial.X_injective

theorem strandVar_ne_zero [Nontrivial R] (p : Strand G) : strandVar R p ≠ 0 :=
  (map_ne_zero_iff _ (algebraMap_polynomial_injective R)).2 (MvPolynomial.X_ne_zero p)

variable [IsDomain R] (η ħ : R)

/-- The representation of the KLRW category over the field of rational functions in one variable for
each strand. -/
def rep : KLRW R η ħ G ⥤ DiagCat G (StrandField R G) :=
  repOver (strandVar R) (strandVar_injective R) η ħ

variable {c c' : Config G} {R η ħ}

/-- A chain that draws a taut diagram is not zero in the KLRW category. -/
theorem cls_ne_zero (hη : η ≠ 0) (hħ : ħ ≠ 0) {w : Word c c'} {D : Diag G} {k : ℕ}
    (h : w.IsTaut D k) : cls R η ħ w ≠ 0 :=
  cls_ne_zero_of_field (strandVar_injective R) (strandVar_ne_zero R)
    (algebraMap_strandField_ne_zero R hη) (algebraMap_strandField_ne_zero R hħ) h

/-- The objects of the KLRW category are not zero. -/
theorem id_ne_zero (hη : η ≠ 0) (hħ : ħ ≠ 0) (c : Config G) : 𝟙 (klrwObj R η ħ c) ≠ 0 := by
  rw [← cls_nil]
  exact cls_ne_zero hη hħ (.nil c)

/-- A diagram with at most one crossing is not zero, also if the two strands have equal labels. -/
theorem crossing_ne_zero (hη : η ≠ 0) (hħ : ħ ≠ 0) (D : Diag G) (h : D.totalCross c c' ≤ 1) :
    cls R η ħ (moveW D h) ≠ 0 := by
  have h₁ := Word.IsTaut.cons _ _ D 0 h (.nil c) (by
    rw [Diag.one_comp, Diag.totalCross_one, zero_add])
  rw [Category.id_comp] at h₁
  exact cls_ne_zero hη hħ h₁

/-- A dot is not a multiple of the identity. -/
theorem dot_ne_smul_id (c : Config G) (p : Strand G) (r : R) :
    cls R η ħ (dotW c p) ≠ r • 𝟙 (klrwObj R η ħ c) := by
  intro h
  have h₁ := eq_algebraMap_of_dot (strandVar_injective R) h
  rw [algebraMap_strandField] at h₁
  have h₃ := congrArg (MvPolynomial.eval fun _ ↦ r + 1) (algebraMap_polynomial_injective R h₁)
  simp at h₃

end Coulomb

end
