/-
Copyright (c) 2026 Will Cook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Cook
-/
module

public import CoulombFloer.Concat
public import CoulombFloer.DiagramLaws
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Tactic

/-!
# The product at `ħ = 0` is associative

The product of weighted taut diagrams with the coefficients `stage2Coeff`, which Theorem 7.1 of the
paper compares with counts of disks away from the root divisor, is associative.

The two ways to straighten a concatenation of three diagrams remove the same number of bigons
between every two strands (`Coulomb.bigon_cocycle`), because the signed number of crossings is
additive under concatenation. The factors of Figure 1(b), (c) then agree, and so do the conditions
of Figure 1(a).

## Main statements

* `Coulomb.noRootBigon_assoc`: the condition of Figure 1(a) for three diagrams.
* `Coulomb.bigonPoly_assoc`: the factors of Figure 1(b), (c) for three diagrams.
* `Coulomb.finite_stage2Coeff_ne_zero`: a product has finitely many nonzero coefficients.
* `Coulomb.stage2_assoc`: associativity of the product.
-/

@[expose] public noncomputable section

namespace Coulomb

variable {G : FramedQuiver}

/-! ### Bigons in a concatenation of three diagrams -/

variable (D₁ D₂ D₃ : Diag G) (c₁ c₂ c₃ c₄ : Config G)

/-- The map from the lower to the upper ends of the strands, as a permutation. -/
private def actEquiv (D : Diag G) : Equiv.Perm (Strand G) := Equiv.sigmaCongrRight D.perm

private theorem actEquiv_apply (D : Diag G) (p : Strand G) : actEquiv D p = D.act p := rfl

/-- The condition that no bigon between strands of equal label is removed does not depend on the
order in which a concatenation of three diagrams is straightened. -/
theorem noRootBigon_assoc :
    NoRootBigon D₁ D₂ c₁ c₂ c₃ ∧ NoRootBigon (D₁.comp D₂) D₃ c₁ c₃ c₄ ↔
      NoRootBigon D₂ D₃ c₂ c₃ c₄ ∧ NoRootBigon D₁ (D₂.comp D₃) c₁ c₂ c₄ := by
  constructor
  · rintro ⟨h, h'⟩
    refine ⟨fun p q hpq hl ↦ ?_, fun p q hpq hl ↦ ?_⟩
    · obtain ⟨p, rfl⟩ := (actEquiv D₁).surjective p
      obtain ⟨q, rfl⟩ := (actEquiv D₁).surjective q
      have hne : p ≠ q := fun e ↦ hpq (congrArg _ e)
      have := bigon_cocycle D₁ D₂ D₃ c₁ c₂ c₃ c₄ p q
      rw [h p q hne hl, h' p q hne hl] at this
      simp only [actEquiv_apply]
      omega
    · have := bigon_cocycle D₁ D₂ D₃ c₁ c₂ c₃ c₄ p q
      rw [h p q hpq hl, h' p q hpq hl] at this
      omega
  · rintro ⟨h, h'⟩
    have key : ∀ p q, p ≠ q → p.1 = q.1 →
        bigon D₁ D₂ c₁ c₂ c₃ p q + bigon (D₁.comp D₂) D₃ c₁ c₃ c₄ p q = 0 := by
      intro p q hpq hl
      rw [bigon_cocycle, h' p q hpq hl,
        h (D₁.act p) (D₁.act q) (fun e ↦ hpq ((actEquiv D₁).injective e)) hl]
    exact ⟨fun p q hpq hl ↦ by have := key p q hpq hl; omega,
      fun p q hpq hl ↦ by have := key p q hpq hl; omega⟩

/-- The factors of Figure 1(b), (c) for a concatenation of three diagrams do not depend on the
order in which it is straightened. Here `e` is the inverse of `D₁.act`: it moves a dot on the
strand of `D₂` that starts at `D₁.act p` down to the strand of `D₁` that starts at `p`. -/
theorem bigonPoly_assoc (e : Strand G → Strand G) (he : ∀ p, e (D₁.act p) = p) :
    bigonPoly D₁ D₂ c₁ c₂ c₃ * bigonPoly (D₁.comp D₂) D₃ c₁ c₃ c₄ =
      MvPolynomial.rename e (bigonPoly D₂ D₃ c₂ c₃ c₄) *
        bigonPoly D₁ (D₂.comp D₃) c₁ c₂ c₄ := by
  have h : MvPolynomial.rename e (bigonPoly D₂ D₃ c₂ c₃ c₄) =
      (∏ p : Strand G, ∏ r : G.Red, if G.redLab r = p.1 then
        (MvPolynomial.X p : MvPolynomial (Strand G) ℤ) ^
          bigonRed D₂ D₃ c₂ c₃ c₄ (D₁.act p) r else 1) *
      ∏ p : Strand G, ∏ q : Strand G, if G.arr q.1 p.1 then
        (MvPolynomial.X p - MvPolynomial.X q) ^
          bigon D₂ D₃ c₂ c₃ c₄ (D₁.act p) (D₁.act q) else 1 := by
    rw [bigonPoly, map_mul, map_prod, map_prod]
    congr 1
    · rw [← Equiv.prod_comp (actEquiv D₁)]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [map_prod]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [apply_ite (MvPolynomial.rename e), map_pow, map_one, MvPolynomial.rename_X,
        actEquiv_apply, he]
      rfl
    · rw [← Equiv.prod_comp (actEquiv D₁)]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [map_prod, ← Equiv.prod_comp (actEquiv D₁)]
      refine Finset.prod_congr rfl fun q _ ↦ ?_
      rw [apply_ite (MvPolynomial.rename e), map_pow, map_one, map_sub, MvPolynomial.rename_X,
        MvPolynomial.rename_X, actEquiv_apply, actEquiv_apply, he, he]
      rfl
  rw [h, bigonPoly, bigonPoly, bigonPoly]
  refine (mul_mul_mul_comm _ _ _ _).trans
    ((congrArg₂ (· * ·) ?_ ?_).trans (mul_mul_mul_comm _ _ _ _))
  · simp only [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ ↦ Finset.prod_congr rfl fun r _ ↦ ?_
    split_ifs
    · rw [← pow_add, ← pow_add, bigonRed_cocycle]
    · rfl
  · simp only [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ ↦ Finset.prod_congr rfl fun q _ ↦ ?_
    split_ifs
    · rw [← pow_add, ← pow_add, bigon_cocycle]
    · rfl

/-! ### Associativity -/

/-- A sum over the weighted diagrams with a given diagram, for weights in the support of a
polynomial. -/
private theorem finsum_wdiag (X : Diag G) (P : MvPolynomial (Strand G) ℤ) (f : WDiag G → ℤ)
    (hf : ∀ E, f E ≠ 0 →
      E.toDiag = X ∧ P.coeff (Finsupp.equivFunOnFinite.symm E.wt) ≠ 0) :
    ∑ᶠ E, f E = ∑ s ∈ P.support, f ⟨X, s⟩ := by
  classical
  let g : (Strand G →₀ ℕ) ↪ WDiag G :=
    ⟨fun s ↦ ⟨X, s⟩, fun s t h ↦ DFunLike.coe_injective (congrArg WDiag.wt h)⟩
  rw [finsum_eq_sum_of_support_subset (s := P.support.map g) f, Finset.sum_map]
  · rfl
  · intro E hE
    obtain ⟨h₁, h₂⟩ := hf E hE
    rw [Finset.mem_coe, Finset.mem_map]
    refine ⟨_, MvPolynomial.mem_support_iff.2 h₂, ?_⟩
    cases E
    cases h₁
    rfl

/-- The product of two weighted diagrams at `ħ = 0` has finitely many nonzero coefficients. -/
theorem finite_stage2Coeff_ne_zero (D₁ D₂ : WDiag G) :
    {E | stage2Coeff c₁ c₂ c₃ D₁ D₂ E ≠ 0}.Finite := by
  classical
  let P := MvPolynomial.monomial
    (Finsupp.equivFunOnFinite.symm fun p ↦ D₁.wt p + D₂.wt (D₁.toDiag.act p)) 1 *
      bigonPoly D₁.toDiag D₂.toDiag c₁ c₂ c₃
  refine (P.support.finite_toSet.image
    fun s : Strand G →₀ ℕ ↦ (⟨D₁.toDiag.comp D₂.toDiag, s⟩ : WDiag G)).subset fun E hE ↦ ?_
  rw [Set.mem_ofPred_eq, stage2Coeff] at hE
  split_ifs at hE with h
  · refine ⟨Finsupp.equivFunOnFinite.symm E.wt, MvPolynomial.mem_support_iff.2 hE, ?_⟩
    exact WDiag.ext (congrArg Diag.perm h.1.symm) (congrArg Diag.wind h.1.symm) rfl
  · exact absurd rfl hE

private theorem sum_coeff {σ : Type} (P Q : MvPolynomial σ ℤ) (e : σ → σ) (a t : σ →₀ ℕ) :
    ∑ s ∈ P.support, P.coeff s * (MvPolynomial.monomial (a + s.mapDomain e) 1 * Q).coeff t =
      (MvPolynomial.monomial a 1 * MvPolynomial.rename e P * Q).coeff t := by
  conv_rhs => rw [P.as_sum]
  rw [map_sum, Finset.mul_sum, Finset.sum_mul, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [MvPolynomial.rename_monomial, MvPolynomial.monomial_mul_monomial, one_mul,
    ← MvPolynomial.coeff_C_mul, ← mul_assoc, MvPolynomial.C_mul_monomial, mul_one]

/-- **The product of Section 7 is associative.** The left-hand side is the coefficient of `F` in
`D₃ ∘ (D₂ ∘ D₁)`, and the right-hand side is its coefficient in `(D₃ ∘ D₂) ∘ D₁`, at `ħ = 0` and
`η = 1`. Both sums are finite, by `finite_stage2Coeff_ne_zero`. -/
theorem stage2_assoc (D₁ D₂ D₃ F : WDiag G) :
    ∑ᶠ E, stage2Coeff c₁ c₂ c₃ D₁ D₂ E * stage2Coeff c₁ c₃ c₄ E D₃ F =
      ∑ᶠ E, stage2Coeff c₂ c₃ c₄ D₂ D₃ E * stage2Coeff c₁ c₂ c₄ D₁ E F := by
  classical
  let w (v : Strand G → ℕ) : Strand G →₀ ℕ := Finsupp.equivFunOnFinite.symm v
  let e := (actEquiv D₁.toDiag).symm
  have he (p) : e (D₁.toDiag.act p) = p := (actEquiv D₁.toDiag).symm_apply_apply p
  let A := D₁.toDiag.comp D₂.toDiag
  let B := D₂.toDiag.comp D₃.toDiag
  let P := MvPolynomial.monomial (w fun p ↦ D₁.wt p + D₂.wt (D₁.toDiag.act p)) 1 *
    bigonPoly D₁.toDiag D₂.toDiag c₁ c₂ c₃
  let Q := MvPolynomial.monomial (w fun p ↦ D₂.wt p + D₃.wt (D₂.toDiag.act p)) 1 *
    bigonPoly D₂.toDiag D₃.toDiag c₂ c₃ c₄
  have hl : ∑ᶠ E, stage2Coeff c₁ c₂ c₃ D₁ D₂ E * stage2Coeff c₁ c₃ c₄ E D₃ F =
      if F.toDiag = A.comp D₃.toDiag ∧ NoRootBigon D₁.toDiag D₂.toDiag c₁ c₂ c₃ ∧
        NoRootBigon A D₃.toDiag c₁ c₃ c₄ then
      (MvPolynomial.monomial (w fun p ↦ D₃.wt (A.act p)) 1 * MvPolynomial.rename id P *
        bigonPoly A D₃.toDiag c₁ c₃ c₄).coeff (w F.wt) else 0 := by
    rw [finsum_wdiag A P]
    · split_ifs with h
      · rw [← sum_coeff]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hs : (w fun p ↦ s p + D₃.wt (A.act p)) =
            (w fun p ↦ D₃.wt (A.act p)) + s.mapDomain id := by
          ext p
          rw [Finsupp.mapDomain_id, add_comm]
          rfl
        rw [stage2Coeff, ite_eq_left ⟨rfl, h.2.1⟩, stage2Coeff, ite_eq_left ⟨h.1, h.2.2⟩, ← hs]
        exact congrArg (fun t ↦ P.coeff t * _) (Finsupp.ext fun _ ↦ rfl :
          Finsupp.equivFunOnFinite.symm ⇑s = s)
      · refine Finset.sum_eq_zero fun s _ ↦ ?_
        by_cases h₁ : NoRootBigon D₁.toDiag D₂.toDiag c₁ c₂ c₃
        · rw [mul_eq_zero]
          exact Or.inr (ite_eq_right fun h' ↦ h ⟨h'.1, h₁, h'.2⟩)
        · rw [mul_eq_zero]
          exact Or.inl (ite_eq_right fun h' ↦ h₁ h'.2)
    · intro E hE
      have h := left_ne_zero_of_mul hE
      rw [stage2Coeff] at h
      split_ifs at h with h'
      · exact ⟨h'.1, h⟩
      · exact absurd rfl h
  have hr : ∑ᶠ E, stage2Coeff c₂ c₃ c₄ D₂ D₃ E * stage2Coeff c₁ c₂ c₄ D₁ E F =
      if F.toDiag = D₁.toDiag.comp B ∧ NoRootBigon D₂.toDiag D₃.toDiag c₂ c₃ c₄ ∧
        NoRootBigon D₁.toDiag B c₁ c₂ c₄ then
      (MvPolynomial.monomial (w D₁.wt) 1 * MvPolynomial.rename e Q *
        bigonPoly D₁.toDiag B c₁ c₂ c₄).coeff (w F.wt) else 0 := by
    rw [finsum_wdiag B Q]
    · split_ifs with h
      · rw [← sum_coeff]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hs : (w fun p ↦ D₁.wt p + s (D₁.toDiag.act p)) =
            w D₁.wt + s.mapDomain e := by
          ext p
          have := Finsupp.mapDomain_apply_of_injective e.injective s (D₁.toDiag.act p)
          rw [he] at this
          rw [add_apply, this]
          rfl
        rw [stage2Coeff, ite_eq_left ⟨rfl, h.2.1⟩, stage2Coeff, ite_eq_left ⟨h.1, h.2.2⟩, ← hs]
        exact congrArg (fun t ↦ Q.coeff t * _) (Finsupp.ext fun _ ↦ rfl :
          Finsupp.equivFunOnFinite.symm ⇑s = s)
      · refine Finset.sum_eq_zero fun s _ ↦ ?_
        by_cases h₁ : NoRootBigon D₂.toDiag D₃.toDiag c₂ c₃ c₄
        · rw [mul_eq_zero]
          exact Or.inr (ite_eq_right fun h' ↦ h ⟨h'.1, h₁, h'.2⟩)
        · rw [mul_eq_zero]
          exact Or.inl (ite_eq_right fun h' ↦ h₁ h'.2)
    · intro E hE
      have h := left_ne_zero_of_mul hE
      rw [stage2Coeff] at h
      split_ifs at h with h'
      · exact ⟨h'.1, h⟩
      · exact absurd rfl h
  rw [hl, hr]
  refine if_congr (and_congr (by rw [Diag.comp_assoc]) (noRootBigon_assoc ..)) ?_ rfl
  congr 1
  have hw : (w fun p ↦ D₃.wt (A.act p)) + (w fun p ↦ D₁.wt p + D₂.wt (D₁.toDiag.act p)) =
      w D₁.wt + (w fun p ↦ D₂.wt p + D₃.wt (D₂.toDiag.act p)).mapDomain e := by
    ext p
    have := Finsupp.mapDomain_apply_of_injective e.injective
      (w fun p ↦ D₂.wt p + D₃.wt (D₂.toDiag.act p)) (D₁.toDiag.act p)
    rw [he] at this
    rw [add_apply, add_apply, this]
    change D₃.wt (D₂.toDiag.act (D₁.toDiag.act p)) + (D₁.wt p + D₂.wt (D₁.toDiag.act p)) =
      D₁.wt p + (D₂.wt (D₁.toDiag.act p) + D₃.wt (D₂.toDiag.act (D₁.toDiag.act p)))
    ring
  have hP := bigonPoly_assoc D₁.toDiag D₂.toDiag D₃.toDiag c₁ c₂ c₃ c₄ e he
  rw [MvPolynomial.rename_id_apply, map_mul, MvPolynomial.rename_monomial, ← mul_assoc,
    ← mul_assoc, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
    mul_assoc, mul_assoc, hP, hw]

end Coulomb

end
