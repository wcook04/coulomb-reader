/-
Copyright (c) 2026 Will Cook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Cook
-/
module

public import CoulombFloer.LastCrossing
public import CoulombFloer.Representation

/-!
# The taut diagrams are linearly independent

By Lemma 4.10 the weighted taut diagrams with `k` crossings of equal label form a basis of the
`k`-th graded piece of the morphisms of the KLRW category over `ℂ[η, ħ]`. So all weighted taut
diagrams together form a basis of the morphisms. This file proves that every weighted taut diagram
is drawn by a chain of elementary diagrams, and that the classes of such chains are linearly
independent over a domain with `η` and `ħ` different from `0`. It does not prove that they span the
morphisms.

## Main statements

* `Coulomb.exists_represents`: every weighted taut diagram is represented by a chain.
* `Coulomb.linearIndependent_taut`: the classes of the taut diagrams are linearly independent.
* `Coulomb.linearIndependent_of_sub_mem`: the same for morphisms that agree with the taut diagrams
  up to diagrams with fewer crossings of equal label.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Coulomb

variable {G : FramedQuiver}

/-- Every weighted taut diagram of Definition 4.2 is represented by a chain of elementary
diagrams. -/
theorem exists_represents (c c' : Config G) (D : WDiag G) : ∃ w : Word c c', w.Represents D := by
  obtain ⟨v, hv⟩ := D.toDiag.exists_isTaut c c'
  exact ⟨_, v, hv, rfl⟩

/-- The monomial of the dots of a weighted diagram. -/
def dotMonomial {K : Type} [CommRing K] (y : Strand G → K) (wt : Strand G → ℕ) : K :=
  ∏ p, y p ^ wt p

section Field

variable {K : Type} [Field K] (y : Strand G → K) (η ħ : K) {c c' : Config G}

theorem pathOp_dots (l : List (Strand G)) :
    pathOp y η ħ (l.foldr (fun p (w : Word c c) ↦ dotW c p ≫ w)
      (𝟙 ((Paths.of (Config G)).obj c))) (vec Diag.one) =
      (l.map y).prod • vec Diag.one := by
  induction l with
  | nil => exact (one_smul K _).symm
  | cons p l ih =>
    rw [List.foldr_cons, pathOp_word_comp, LinearMap.comp_apply, pathOp_dotW, mulOp_vec,
      Diag.val_one, map_smul, ih, smul_smul, List.map_cons, List.prod_cons]

theorem pathOp_dotsW (wt : Strand G → ℕ) :
    pathOp y η ħ (dotsW c wt) (vec Diag.one) = dotMonomial y wt • vec Diag.one := by
  have h : (((Finset.univ : Finset (Strand G)).toList.flatMap
      fun p ↦ List.replicate (wt p) p).map y).prod = dotMonomial y wt := by
    unfold dotMonomial
    rw [← Finset.prod_map_toList]
    induction (Finset.univ : Finset (Strand G)).toList with
    | nil => rfl
    | cons p l ih => simp [ih]
  rw [← h]
  exact pathOp_dots y η ħ _

/-- The leading term of the operator of a chain that represents a weighted taut diagram. -/
theorem Word.Represents.exists_lead {w : Word c c'} {D : WDiag G} (h : w.Represents D) :
    ∃ l, Chain c.lev l (D.toDiag.lev c') ∧
      pathOp y η ħ w (vec Diag.one) - (dotMonomial y D.wt * leadProd y η ħ l) • vec D.toDiag ∈
        low K c c' (D.toDiag.sameCross c c') := by
  obtain ⟨v, hv, rfl⟩ := h
  obtain ⟨l, h₁, h₂⟩ := hv.exists_lead y η ħ
  refine ⟨l, h₁, ?_⟩
  have h₃ := Submodule.smul_mem _ (dotMonomial y D.wt) h₂
  rwa [smul_sub, smul_smul, ← map_smul, ← pathOp_dotsW y η ħ (c := c), ← LinearMap.comp_apply,
    ← pathOp_word_comp] at h₃

/-- The coefficient of a diagram `X` in the operator of a chain that represents `D`, if `D` has at
most as many crossings of equal label as `X`. -/
theorem Word.Represents.apply_eq {w : Word c c'} {D : WDiag G} (h : w.Represents D) {X : Diag G}
    (hX : D.toDiag.sameCross c c' ≤ X.sameCross c c') {l : List (Crossing (Pt G))}
    (hl : Chain c.lev l (X.lev c')) [Decidable (D.toDiag = X)] :
    pathOp y η ħ w (vec Diag.one) X =
      if D.toDiag = X then dotMonomial y D.wt * leadProd y η ħ l else 0 := by
  obtain ⟨l', h₁, h₂⟩ := h.exists_lead y η ħ
  have h₃ := apply_eq_zero_of_mem_low h₂ hX
  rw [sub_apply, smul_apply, sub_eq_zero] at h₃
  rw [h₃]
  split_ifs with e
  · subst e
    rw [lead_prod_eq y η ħ hl h₁, vec, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · rw [vec, Finsupp.single_eq_of_ne (Ne.symm e), smul_zero]

variable {R : Type} [CommRing R] [Algebra R K] {a b : R}

theorem Word.CrossLE.pathOp_mem_low {w : Word c c'} {k : ℕ} (h : w.CrossLE k) :
    pathOp y η ħ w (vec Diag.one) ∈ low K c c' (k + 1) := by
  induction h with
  | nil k =>
    exact vec_mem_low (by rw [Diag.sameCross_one]; exact Nat.succ_pos _)
  | dot w p k _ ih =>
    refine map_low_le (f := mulOp fun X ↦ X.val y (.inl p)) (fun X hX ↦ ?_) ih
    rw [mulOp_vec]
    exact Submodule.smul_mem _ _ (vec_mem_low hX)
  | move w E h k _ ih =>
    have := moveOp_mem_low y η ħ h ih
    rwa [Nat.add_right_comm] at this

/-- The representation respects the crossing number filtration. -/
theorem repHom_mem_low (hy : Function.Injective y) {n : ℕ}
    {f : klrwObj R a b c ⟶ klrwObj R a b c'} (hf : f ∈ crossLT R a b c c' n) :
    repHom y hy a b c c' f (vec Diag.one) ∈ low K c c' n := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨w, j, hj, hw, rfl⟩ := hf
    rw [repHom_cls]
    exact low_mono hj (hw.pathOp_mem_low y _ _)
  | zero =>
    rw [map_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  | add f g _ _ hf hg =>
    rw [map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ hf hg
  | smul r f _ hf =>
    rw [map_smul, LinearMap.smul_apply, ← algebraMap_smul K]
    exact Submodule.smul_mem _ _ hf

end Field

theorem dotMonomial_strandVar (R : Type) [CommRing R] (wt : Strand G → ℕ) :
    dotMonomial (strandVar R) wt = algebraMap (MvPolynomial (Strand G) R) (StrandField R G)
      (.monomial (Finsupp.equivFunOnFinite.symm wt) 1) := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _,
    map_prod]
  simp [dotMonomial, strandVar]

variable {R : Type} [CommRing R] [IsDomain R] {η ħ : R} {c c' : Config G}

/-- Clause (3) of `MainTheoremFor` follows from clause (2): if morphisms `Φ D` agree with the
classes of the taut diagrams up to diagrams with fewer crossings of equal label, then they are
linearly independent, over a domain with `η` and `ħ` different from `0`. The chains that clause (2)
needs exist by `exists_represents`. -/
theorem linearIndependent_of_sub_mem (hη : η ≠ 0) (hħ : ħ ≠ 0)
    (Φ : WDiag G → (klrwObj R η ħ c ⟶ klrwObj R η ħ c'))
    (h : ∀ D : WDiag G, ∃ w : Word c c', w.Represents D ∧
      Φ D - cls R η ħ w ∈ crossLT R η ħ c c' (D.toDiag.sameCross c c')) :
    LinearIndependent R Φ := by
  choose w hw h using h
  classical
  rw [linearIndependent_iff']
  intro s a h₀
  by_contra! hne
  obtain ⟨D₁, hD₁, ha₁⟩ := hne
  obtain ⟨D₀, hD₀, hmax⟩ := (s.filter fun D ↦ a D ≠ 0).exists_max_image
    (fun D ↦ D.toDiag.sameCross c c') ⟨D₁, Finset.mem_filter.2 ⟨hD₁, ha₁⟩⟩
  obtain ⟨hs₀, ha₀⟩ := Finset.mem_filter.1 hD₀
  obtain ⟨l, hl, -⟩ := (hw D₀).exists_lead (strandVar R) (algebraMap R _ η) (algebraMap R _ ħ)
  have hu := leadProd_ne_zero (strandVar_injective R) (strandVar_ne_zero R)
    (algebraMap_strandField_ne_zero R hη) (algebraMap_strandField_ne_zero R hħ) hl
  have h₁ := congrArg (fun f ↦ repHom (strandVar R) (strandVar_injective R) η ħ c c' f
    (vec Diag.one) D₀.toDiag) h₀
  simp only [map_sum, map_smul, map_zero, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.zero_apply, sum_apply, smul_apply, zero_apply] at h₁
  have h₂ : ∀ D ∈ s, a D • repHom (strandVar R) (strandVar_injective R) η ħ c c' (Φ D)
      (vec Diag.one) D₀.toDiag = algebraMap (MvPolynomial (Strand G) R) (StrandField R G)
        (if D.toDiag = D₀.toDiag then
          .monomial (Finsupp.equivFunOnFinite.symm D.wt) (a D) else 0) *
        leadProd (strandVar R) (algebraMap R _ η) (algebraMap R _ ħ) l := by
    intro D hD
    by_cases ha : a D = 0
    · simp [ha]
    · have h₃ := hmax D (Finset.mem_filter.2 ⟨hD, ha⟩)
      have h₄ := apply_eq_zero_of_mem_low
        (repHom_mem_low (strandVar R) (strandVar_injective R) (h D)) h₃
      rw [map_sub, LinearMap.sub_apply, sub_apply, sub_eq_zero, repHom_cls] at h₄
      rw [h₄, (hw D).apply_eq _ _ _ h₃ hl]
      split_ifs
      · rw [dotMonomial_strandVar, Algebra.smul_def, algebraMap_strandField, ← mul_assoc, ← map_mul,
          MvPolynomial.C_mul_monomial, mul_one]
      · rw [smul_zero, map_zero, zero_mul]
  rw [Finset.sum_congr rfl h₂, ← Finset.sum_mul, ← map_sum] at h₁
  have h₃ := (map_eq_zero_iff _ (algebraMap_polynomial_injective R)).1
    ((mul_eq_zero.1 h₁).resolve_right hu)
  have h₄ := congrArg (MvPolynomial.lcoeff (R := R) (Finsupp.equivFunOnFinite.symm D₀.wt)) h₃
  rw [map_sum, map_zero, Finset.sum_eq_single_of_mem D₀ hs₀] at h₄
  · refine ha₀ ?_
    simpa [MvPolynomial.lcoeff, MvPolynomial.coeff_monomial] using h₄
  · intro D _ hD
    split_ifs with e
    · have : Finsupp.equivFunOnFinite.symm D₀.wt ≠ Finsupp.equivFunOnFinite.symm D.wt := by
        intro e'
        have e'' := Finsupp.equivFunOnFinite.symm.injective e'
        rcases D with ⟨D, k⟩
        rcases D₀ with ⟨D₀, k₀⟩
        simp only at e e''
        exact hD (by rw [e, e''])
      simp [MvPolynomial.lcoeff, MvPolynomial.coeff_monomial, this]
    · exact map_zero _

/-- The linear independence in Lemma 4.10: over a domain with `η` and `ħ` different from `0`, the
classes of the weighted taut diagrams are linearly independent, for every choice of chains that
represent them. -/
theorem linearIndependent_taut (hη : η ≠ 0) (hħ : ħ ≠ 0) (w : WDiag G → Word c c')
    (hw : ∀ D, (w D).Represents D) : LinearIndependent R fun D ↦ cls R η ħ (w D) := by
  refine linearIndependent_of_sub_mem hη hħ _ fun D ↦ ⟨w D, hw D, ?_⟩
  rw [sub_self]
  exact Submodule.zero_mem _

end Coulomb

end
