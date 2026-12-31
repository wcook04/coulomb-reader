/-
Copyright (c) 2026 Will Cook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Cook
-/
module

public import CoulombFloer.Relations

/-!
# Leading terms

The last step before the linear independence of the taut diagrams (Lemma 4.10). The operator of a
chain that draws a taut diagram `D` sends the diagram of vertical strands to a non-zero multiple of
`D`, plus a combination of diagrams with fewer crossings of equal label. The multiple depends on `D`
only.

## Main definitions

* `Coulomb.low`: the combinations of diagrams with fewer than `n` crossings of equal label.
* `Coulomb.leadCoef`: the factor of a crossing in the leading coefficient.

## Main statements

* `Coulomb.Word.IsTaut.exists_lead`: the leading term of the operator of a taut chain.
* `Coulomb.lead_prod_eq`: the leading coefficient depends on the diagram only.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Coulomb

variable {G : FramedQuiver} {K : Type} [Field K] (y : Strand G → K) (η ħ : K)
  {c c' c'' : Config G}

/-- The combinations of diagrams with fewer than `n` crossings of equal label. -/
def low (K : Type) [Field K] (c c' : Config G) (n : ℕ) : Submodule K (DiagSpace G K) :=
  Finsupp.supported K K {X | X.sameCross c c' < n}

theorem vec_mem_low {X : Diag G} {n : ℕ} (h : X.sameCross c c' < n) : vec X ∈ low K c c' n :=
  Finsupp.single_mem_supported K 1 h

theorem low_mono {m n : ℕ} (h : m ≤ n) : low K c c' m ≤ low K c c' n :=
  Finsupp.supported_mono fun _ hX ↦ lt_of_lt_of_le hX h

theorem apply_eq_zero_of_mem_low {x : DiagSpace G K} {n : ℕ} (hx : x ∈ low K c c' n) {X : Diag G}
    (h : n ≤ X.sameCross c c') : x X = 0 := by
  by_contra hne
  exact absurd ((Finsupp.mem_supported K x).1 hx (Finsupp.mem_support_iff.2 hne)) (not_lt.2 h)

theorem map_low_le {f : DiagSpace G K →ₗ[K] DiagSpace G K} {n : ℕ} {N : Submodule K (DiagSpace G K)}
    (h : ∀ X, X.sameCross c c' < n → f (vec X) ∈ N) {x : DiagSpace G K} (hx : x ∈ low K c c' n) :
    f x ∈ N := by
  have : low K c c' n ≤ N.comap f := by
    unfold low
    rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨X, hX, rfl⟩
    exact h X hX
  exact this hx

open Classical in
/-- The factor of a crossing of the strands that end at `u` and `v` in the leading coefficient. -/
def leadCoef (X : Diag G) (u v : Pt G) : K :=
  if Pt.Same u v then ħ * (X.val y u - X.val y v)⁻¹ else crossCoef y η ⟨u, v, 0⟩ X

variable {y η ħ} in
theorem leadCoef_ne_zero (hy : Function.Injective y) (hy0 : ∀ p, y p ≠ 0) (hη : η ≠ 0) (hħ : ħ ≠ 0)
    (X : Diag G) {u v : Pt G} (huv : u ≠ v) : leadCoef y η ħ X u v ≠ 0 := by
  have hv : X.val y u - X.val y v ≠ 0 ∨ ¬ Pt.Same u v ∧ ¬ Pt.Arrow u v := by
    rcases u with p | r <;> rcases v with q | s
    · exact .inl (X.val_ne hy fun e ↦ huv (congrArg _ e))
    · exact .inr ⟨fun e ↦ e, fun e ↦ e⟩
    · refine .inl ?_
      change 0 - X.val y (.inl q) ≠ 0
      rw [zero_sub]
      exact neg_ne_zero.2 (hy0 _)
    · exact .inr ⟨fun e ↦ e, fun e ↦ e⟩
  unfold leadCoef crossCoef
  rcases hv with hv | ⟨h₁, h₂⟩
  · split_ifs
    · exact mul_ne_zero hħ (inv_ne_zero hv)
    · refine mul_ne_zero hη ?_
      rw [← neg_sub]
      exact neg_ne_zero.2 hv
    · exact one_ne_zero
  · simp only [h₁, h₂, ite_false]
    exact one_ne_zero

theorem leadCoef_actPt (P : Diag G) (u v : Pt G) :
    leadCoef y η ħ P (P.actPt u) (P.actPt v) = leadCoef y η ħ Diag.one u v := by
  have h₁ := Diag.one.val_comp y P u
  have h₂ := Diag.one.val_comp y P v
  rw [Diag.one_comp] at h₁ h₂
  have h : Pt.Same (P.actPt u) (P.actPt v) ↔ Pt.Same u v := by
    rcases u with p | r <;> rcases v with q | s <;> exact Iff.rfl
  have ha : Pt.Arrow (P.actPt u) (P.actPt v) ↔ Pt.Arrow u v := by
    rcases u with p | r <;> rcases v with q | s <;> exact Iff.rfl
  unfold leadCoef crossCoef
  simp only [h₁, h₂]
  by_cases h₃ : Pt.Same u v <;> by_cases h₄ : Pt.Arrow u v <;>
    simp only [h₃, h₄, h.2, ha.2, mt h.1, mt ha.1, ite_true, ite_false, not_false_eq_true]

/-- The leading term of an elementary diagram with one crossing. -/
theorem moveOp_vec_sub_mem {E : Diag G} (h : E.totalCross c' c'' ≤ 1) {u v : Pt G} (huv : u ≠ v)
    (h' : E.lev c'' u v = c'.lev u v - 1) (X : Diag G) :
    moveOp y η ħ c' c'' E (vec X) - leadCoef y η ħ X u v • vec (X.comp E) ∈
      low K c c'' (X.sameCross c c' + E.sameCross c' c'') := by
  rw [moveOp_of_lev y η ħ h huv h', LinearMap.comp_apply]
  by_cases hs : Pt.Same u v
  · have e₁ : leadCoef y η ħ X u v = ħ * (X.val y u - X.val y v)⁻¹ := ite_eq_left hs
    rw [e₁]
    obtain ⟨⟨i, α⟩, ⟨j, β⟩, rfl, rfl, hij⟩ := hs.exists_eq
    obtain rfl : j = i := hij
    have hαβ : α ≠ β := fun e ↦ huv (by rw [e])
    have hc := crossesRight_iff_lev.2 h'
    have h₁ := Diag.resolve_sameCross_add_one_le hαβ hc
    have h₂ := X.sameCross_comp_le (E.resolve c' j α β) c c' c''
    rw [crossOp_same y η ħ (p := ⟨j, α⟩) (q := ⟨j, β⟩) rfl, reflectOp_vec, map_smul, map_add,
      transl_vec, transl_vec, Diag.comp_assoc, smul_add, add_sub_cancel_left]
    refine Submodule.smul_mem _ _ (vec_mem_low ?_)
    have h₃ : (Diag.reflect ⟨j, α⟩ ⟨j, β⟩ (c'.lev (.inl ⟨j, α⟩) (.inl ⟨j, β⟩))).comp E =
      E.resolve c' j α β := E.reflect_comp c' j α β
    rw [h₃]
    omega
  · have e₁ : leadCoef y η ħ X u v = crossCoef y η ⟨u, v, 0⟩ X := ite_eq_right hs
    rw [e₁, crossOp_of_not_same y η ħ (e := ⟨u, v, _⟩) hs, mulOp_vec, map_smul, transl_vec]
    have e₂ : crossCoef y η ⟨u, v, c'.lev u v⟩ X = crossCoef y η ⟨u, v, 0⟩ X := rfl
    rw [e₂, sub_self]
    exact Submodule.zero_mem _

theorem moveOp_mem_low {E : Diag G} (h : E.totalCross c' c'' ≤ 1) {n : ℕ} {x : DiagSpace G K}
    (hx : x ∈ low K c c' n) :
    moveOp y η ħ c' c'' E x ∈ low K c c'' (n + E.sameCross c' c'') := by
  refine map_low_le (fun X hX ↦ ?_) hx
  have h₁ := X.sameCross_comp_le E c c' c''
  have h₂ : vec (X.comp E) ∈ low K c c'' (n + E.sameCross c' c'') := vec_mem_low (by omega)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h₀ | h₀
  · rw [moveOp_of_totalCross y η ħ h₀, transl_vec]
    exact h₂
  · obtain ⟨u, v, huv, h'⟩ := Diag.exists_of_totalCross h₀
    have h₃ := low_mono (n := n + E.sameCross c' c'') (Nat.add_le_add_right hX.le _)
      (moveOp_vec_sub_mem (c := c) y η ħ h huv h' X)
    exact (Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ _ h₂)).1 h₃

/-- In a taut concatenation the numbers of crossings of equal label add up. -/
theorem Diag.sameCross_comp_of_taut {D E : Diag G} {c₁ c₂ c₃ : Config G}
    (h : (D.comp E).totalCross c₁ c₃ = D.totalCross c₁ c₂ + E.totalCross c₂ c₃) :
    (D.comp E).sameCross c₁ c₃ = D.sameCross c₁ c₂ + E.sameCross c₂ c₃ := by
  have h₁ := D.sameCross_comp E c₁ c₂ c₃
  have h₂ := ((D.totalCross_comp_eq_iff E c₁ c₂ c₃).1 h).1
  rw [Finset.sum_eq_zero, mul_zero, add_zero] at h₁
  · exact h₁
  · intro x _
    by_cases hx : x.1 = x.2
    · simp [bigon, hx]
    · rw [h₂ _ _ hx, ite_self]

/-- The leading coefficient of a list of crossings. -/
def leadProd (l : List (Crossing (Pt G))) : K :=
  (l.map fun e ↦ leadCoef y η ħ Diag.one e.fst e.snd).prod

/-- The operator of a taut chain has the leading term `D`. -/
theorem Word.IsTaut.exists_lead {w : Word c c'} {D : Diag G} {k : ℕ} (h : w.IsTaut D k) :
    ∃ l, Chain c.lev l (D.lev c') ∧
      pathOp y η ħ w (vec Diag.one) - leadProd y η ħ l • vec D ∈
        low K c c' (D.sameCross c c') := by
  induction h with
  | nil =>
    refine ⟨[], chain_nil _, ?_⟩
    have : pathOp y η ħ (𝟙 ((Paths.of (Config G)).obj c)) (vec Diag.one) = vec Diag.one := rfl
    simp only [leadProd, List.map_nil, List.prod_nil, one_smul]
    exact (sub_self (vec (Diag.one : Diag G) : DiagSpace G K)).symm ▸ Submodule.zero_mem _
  | @cons c₁ c₂ w D E _ h _ ht ih =>
    obtain ⟨l, h₁, h₂⟩ := ih
    have e₁ : pathOp y η ħ (w ≫ moveW E h) (vec Diag.one) =
      moveOp y η ħ c₁ c₂ E (pathOp y η ħ w (vec Diag.one)) := rfl
    have h₃ := moveOp_mem_low y η ħ h h₂
    rw [map_sub, map_smul, ← Diag.sameCross_comp_of_taut ht, ← e₁] at h₃
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h₀ | h₀
    · refine ⟨l, ?_, ?_⟩
      · have : (D.comp E).lev c₂ = D.lev c₁ := by
          ext u v
          refine D.lev_comp_of_crossPt E c₁ c₂ ?_
          have := E.crossPt_le c₁ c₂ (D.actPt u) (D.actPt v)
          omega
        rwa [this]
      · rwa [moveOp_of_totalCross y η ħ h₀, transl_vec] at h₃
    · obtain ⟨u, v, huv, h₄⟩ := Diag.exists_of_totalCross h₀
      obtain ⟨u, rfl⟩ := D.actPt_bijective.2 u
      obtain ⟨v, rfl⟩ := D.actPt_bijective.2 v
      have h₅ := D.isStep_comp E h (fun e ↦ huv (congrArg _ e)) h₄
      refine ⟨l ++ [⟨u, v, D.lev c₁ u v⟩],
        .snoc _ h₁ ((D.comp E).isLevel c₂) h₅ (Diag.lev_le_of_taut ht h₅.after), ?_⟩
      have h₆ := moveOp_vec_sub_mem (c := c) y η ħ h huv h₄ D
      rw [← Diag.sameCross_comp_of_taut ht, leadCoef_actPt] at h₆
      have h₇ := Submodule.add_mem _ h₃ (Submodule.smul_mem _ (leadProd y η ħ l) h₆)
      rw [smul_sub, sub_add_sub_cancel, smul_smul] at h₇
      simpa [leadProd] using h₇

/-- The leading coefficient depends on the diagram only. -/
theorem lead_prod_eq {l l' : List (Crossing (Pt G))} {L : Pt G → Pt G → ℤ}
    (h : Chain c.lev l L) (h' : Chain c.lev l' L) : leadProd y η ħ l = leadProd y η ħ l' := by
  refine List.Perm.prod_eq (List.Perm.map _ ?_)
  rw [List.perm_ext_iff_of_nodup (h.nodup c.isLevel) (h'.nodup c.isLevel)]
  exact fun e ↦
    ⟨fun he ↦ (h'.mem_iff c.isLevel e (h.ne e he)).2 ((h.mem_iff c.isLevel e (h.ne e he)).1 he),
      fun he ↦ (h.mem_iff c.isLevel e (h'.ne e he)).2
        ((h'.mem_iff c.isLevel e (h'.ne e he)).1 he)⟩

variable {y η ħ} in
theorem leadProd_ne_zero (hy : Function.Injective y) (hy0 : ∀ p, y p ≠ 0) (hη : η ≠ 0)
    (hħ : ħ ≠ 0) {l : List (Crossing (Pt G))} {L : Pt G → Pt G → ℤ} (h : Chain c.lev l L) :
    leadProd y η ħ l ≠ 0 := by
  refine List.prod_ne_zero fun h₀ ↦ ?_
  obtain ⟨e, he, h₁⟩ := List.mem_map.1 h₀
  exact leadCoef_ne_zero hy hy0 hη hħ _ (h.ne e he) h₁

end Coulomb

end
