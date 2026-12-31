/-
Copyright (c) 2026 Will Cook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Cook
-/
module

public import CoulombFloer.DiagramCrossings
public import Mathlib.Tactic

/-!
# Laws for taut strand diagrams

What happens to the number of crossings when a crossing of two strands of equal label is resolved,
as in the relations of Figure 1(d)-(g). The laws of concatenation and the crossing numbers are in
`CoulombFloer.DiagramCrossings`, which this file exports.

## Main statements

* `Coulomb.Diag.resolve_totalCross_add_one_le`, `Coulomb.Diag.resolve_sameCross_add_one_le`: a
  resolved diagram has fewer crossings.
* `Coulomb.Diag.resolve_totalCross`: the resolved diagrams in Figure 1(f) and (g) have no crossings.
* `Coulomb.Diag.resolve_totalCross_triple`, `Coulomb.Diag.resolve_totalCross_triple_red`: the
  resolved diagrams in Figure 1(d) and (e) have no crossings.
-/

@[expose] public noncomputable section

open Set
open scoped Real

namespace Coulomb

variable {G : FramedQuiver}

namespace Diag

/-! ### Resolving a crossing -/

theorem uncross_top_left (D : Diag G) (c' : Config G) (i : Fin G.n) {α β : Fin (G.d i)}
    (h : α ≠ β) (k : ℤ) :
    (D.uncross i α β k).top c' ⟨i, α⟩ = D.top c' ⟨i, β⟩ + 2 * π * k := by
  have h' : (⟨i, α⟩ : Strand G) ≠ ⟨i, β⟩ := fun e ↦ h (eq_of_heq (Sigma.mk.inj e).2)
  simp only [top, act, uncross, Function.update_self, Function.update_of_ne h',
    Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  push_cast
  ring

theorem uncross_top_right (D : Diag G) (c' : Config G) (i : Fin G.n) (α β : Fin (G.d i)) (k : ℤ) :
    (D.uncross i α β k).top c' ⟨i, β⟩ = D.top c' ⟨i, α⟩ - 2 * π * k := by
  simp only [top, act, uncross, Function.update_self, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  push_cast
  ring

theorem uncross_top_of_ne (D : Diag G) (c' : Config G) (i : Fin G.n) (α β : Fin (G.d i)) (k : ℤ)
    {s : Strand G} (hα : s ≠ ⟨i, α⟩) (hβ : s ≠ ⟨i, β⟩) :
    (D.uncross i α β k).top c' s = D.top c' s := by
  obtain ⟨j, γ⟩ := s
  have hp : (D.uncross i α β k).perm j γ = D.perm j γ := by
    by_cases hj : j = i
    · subst hj
      have h₁ : γ ≠ α := fun e ↦ hα (by rw [e])
      have h₂ : γ ≠ β := fun e ↦ hβ (by rw [e])
      simp only [uncross, Function.update_self, Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne h₁ h₂]
    · simp only [uncross, Function.update_of_ne hj]
  have hw : (D.uncross i α β k).wind ⟨j, γ⟩ = D.wind ⟨j, γ⟩ := by
    simp only [uncross, Function.update_of_ne hα, Function.update_of_ne hβ]
  simp only [top, act, hp, hw]

section Resolve

variable {D : Diag G} {c c' : Config G} {i : Fin G.n} {α β : Fin (G.d i)}

/-- The resolved strands do not cross each other. -/
theorem resolve_cross_self (h : α ≠ β) (hc : D.CrossesRight c c' ⟨i, α⟩ ⟨i, β⟩) :
    (D.resolve c i α β).cross c c' ⟨i, α⟩ ⟨i, β⟩ = 0 := by
  have h' : (⟨i, α⟩ : Strand G) ≠ ⟨i, β⟩ := fun e ↦ h (eq_of_heq (Sigma.mk.inj e).2)
  unfold CrossesRight at hc
  unfold cross resolve
  rw [uncross_top_left D c' i h, uncross_top_right]
  generalize level (c.ang ⟨i, α⟩ - c.ang ⟨i, β⟩) = k at *
  have e : D.top c' ⟨i, β⟩ + 2 * π * k - (D.top c' ⟨i, α⟩ - 2 * π * k) =
      -(D.top c' ⟨i, α⟩ - D.top c' ⟨i, β⟩) + 2 * π * (2 * k : ℤ) := by
    push_cast
    ring
  rw [e, level_add_int, level_neg (D.top_sub_ne c' h'), hc]
  omega

/-- The levels of two strands that cross, relative to a third strand, which is at `x` at the bottom
and at `x'` at the top. -/
private theorem levels (hc : D.CrossesRight c c' ⟨i, α⟩ ⟨i, β⟩) (x x' : ℝ) :
    let k := level (c.ang ⟨i, α⟩ - c.ang ⟨i, β⟩)
    (k + level (c.ang ⟨i, β⟩ - x) ≤ level (c.ang ⟨i, α⟩ - x) ∧
      level (c.ang ⟨i, α⟩ - x) ≤ k + level (c.ang ⟨i, β⟩ - x) + 1) ∧
    k - 1 + level (D.top c' ⟨i, β⟩ - x') ≤ level (D.top c' ⟨i, α⟩ - x') ∧
      level (D.top c' ⟨i, α⟩ - x') ≤ k + level (D.top c' ⟨i, β⟩ - x') := by
  unfold CrossesRight at hc
  have h₁ := level_add_le (c.ang ⟨i, α⟩ - c.ang ⟨i, β⟩) (c.ang ⟨i, β⟩ - x)
  have h₂ := level_add_le_add_one (c.ang ⟨i, α⟩ - c.ang ⟨i, β⟩) (c.ang ⟨i, β⟩ - x)
  have h₃ := level_add_le (D.top c' ⟨i, α⟩ - D.top c' ⟨i, β⟩) (D.top c' ⟨i, β⟩ - x')
  have h₄ := level_add_le_add_one (D.top c' ⟨i, α⟩ - D.top c' ⟨i, β⟩) (D.top c' ⟨i, β⟩ - x')
  rw [sub_add_sub_cancel] at h₁ h₂ h₃ h₄
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega

/-- The two resolved strands cross a third strand at most as often as the two strands before. If
these cross the third strand in opposite directions, two crossings are lost. -/
theorem resolve_cross_add_le (h : α ≠ β) (hc : D.CrossesRight c c' ⟨i, α⟩ ⟨i, β⟩) {s : Strand G}
    (hα : s ≠ ⟨i, α⟩) (hβ : s ≠ ⟨i, β⟩) :
    (D.resolve c i α β).cross c c' ⟨i, α⟩ s + (D.resolve c i α β).cross c c' ⟨i, β⟩ s +
        (if D.signed c c' ⟨i, α⟩ s < 0 ∧ 0 < D.signed c c' ⟨i, β⟩ s then 2 else 0) ≤
      D.cross c c' ⟨i, α⟩ s + D.cross c c' ⟨i, β⟩ s := by
  have hl := levels hc (c.ang s) (D.top c' s)
  unfold cross signed resolve
  rw [uncross_top_left D c' i h, uncross_top_right, uncross_top_of_ne D c' i α β _ hα hβ,
    add_sub_right_comm, sub_right_comm, level_add_int]
  have e : ∀ k : ℤ, level (D.top c' ⟨i, α⟩ - D.top c' s - 2 * π * k) =
      level (D.top c' ⟨i, α⟩ - D.top c' s) - k := fun k ↦ by
    have := level_add_int (D.top c' ⟨i, α⟩ - D.top c' s) (-k)
    push_cast at this
    rw [sub_eq_add_neg _ (2 * π * (k : ℝ)), ← mul_neg, this, ← sub_eq_add_neg]
  rw [e]
  simp only at hl
  split_ifs <;> omega

/-- The analogue of `Coulomb.Diag.resolve_cross_add_le` for a red strand. -/
theorem resolve_crossRed_add_le (h : α ≠ β) (hc : D.CrossesRight c c' ⟨i, α⟩ ⟨i, β⟩) (r : G.Red) :
    (D.resolve c i α β).crossRed c c' ⟨i, α⟩ r + (D.resolve c i α β).crossRed c c' ⟨i, β⟩ r +
        (if D.signedRed c c' ⟨i, α⟩ r < 0 ∧ 0 < D.signedRed c c' ⟨i, β⟩ r then 2 else 0) ≤
      D.crossRed c c' ⟨i, α⟩ r + D.crossRed c c' ⟨i, β⟩ r := by
  have hl := levels hc (G.redAng r) (G.redAng r)
  unfold crossRed signedRed resolve
  rw [uncross_top_left D c' i h, uncross_top_right, add_sub_right_comm, sub_right_comm,
    level_add_int]
  have e : ∀ k : ℤ, level (D.top c' ⟨i, α⟩ - G.redAng r - 2 * π * k) =
      level (D.top c' ⟨i, α⟩ - G.redAng r) - k := fun k ↦ by
    have := level_add_int (D.top c' ⟨i, α⟩ - G.redAng r) (-k)
    push_cast at this
    rw [sub_eq_add_neg _ (2 * π * (k : ℝ)), ← mul_neg, this, ← sub_eq_add_neg]
  rw [e]
  simp only at hl
  split_ifs <;> omega

theorem resolve_cross_of_ne {a b : Strand G} (haα : a ≠ ⟨i, α⟩) (haβ : a ≠ ⟨i, β⟩)
    (hbα : b ≠ ⟨i, α⟩) (hbβ : b ≠ ⟨i, β⟩) :
    (D.resolve c i α β).cross c c' a b = D.cross c c' a b := by
  unfold cross resolve
  rw [uncross_top_of_ne D c' i α β _ haα haβ, uncross_top_of_ne D c' i α β _ hbα hbβ]

theorem resolve_crossRed_of_ne {a : Strand G} (haα : a ≠ ⟨i, α⟩) (haβ : a ≠ ⟨i, β⟩) (r : G.Red) :
    (D.resolve c i α β).crossRed c c' a r = D.crossRed c c' a r := by
  unfold crossRed resolve
  rw [uncross_top_of_ne D c' i α β _ haα haβ]

/-- The number of crossings that are lost when a crossing is resolved is at least 1, and 2 more for
every strand that the two resolved strands cross in opposite directions. -/
theorem resolve_totalCross_add_le (h : α ≠ β) (hc : D.CrossesRight c c' ⟨i, α⟩ ⟨i, β⟩) :
    (D.resolve c i α β).totalCross c c' + 1 +
        (∑ s ∈ others (⟨i, α⟩ : Strand G) ⟨i, β⟩,
          if D.signed c c' ⟨i, α⟩ s < 0 ∧ 0 < D.signed c c' ⟨i, β⟩ s then 2 else 0) +
        (∑ r : G.Red,
          if D.signedRed c c' ⟨i, α⟩ r < 0 ∧ 0 < D.signedRed c c' ⟨i, β⟩ r then 2 else 0) ≤
      D.totalCross c c' := by
  have h' : (⟨i, α⟩ : Strand G) ≠ ⟨i, β⟩ := fun e ↦ h (eq_of_heq (Sigma.mk.inj e).2)
  have key := sum_eq_add_others h'
  have h₁ := sum_strandPairs_split (D.cross c c') (D.cross_comm' c c') (D.cross_self c c') h'
  have h₂ := sum_strandPairs_split ((D.resolve c i α β).cross c c')
    ((D.resolve c i α β).cross_comm' c c') ((D.resolve c i α β).cross_self c c') h'
  rw [resolve_cross_self h hc] at h₂
  rw [hc.cross_eq_one] at h₁
  have h₃ := Finset.sum_le_sum fun s (hs : s ∈ others (⟨i, α⟩ : Strand G) ⟨i, β⟩) ↦
    resolve_cross_add_le h hc (mem_others.1 hs).1 (mem_others.1 hs).2
  rw [Finset.sum_add_distrib] at h₃
  have h₄ : ∑ a ∈ others (⟨i, α⟩ : Strand G) ⟨i, β⟩,
      ∑ b ∈ others (⟨i, α⟩ : Strand G) ⟨i, β⟩,
        (D.resolve c i α β).cross c c' a b =
      ∑ a ∈ others (⟨i, α⟩ : Strand G) ⟨i, β⟩,
      ∑ b ∈ others (⟨i, α⟩ : Strand G) ⟨i, β⟩, D.cross c c' a b :=
    Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦
      resolve_cross_of_ne (mem_others.1 ha).1 (mem_others.1 ha).2 (mem_others.1 hb).1
        (mem_others.1 hb).2
  have h₅ := key fun a ↦ ∑ r, D.crossRed c c' a r
  have h₆ := key fun a ↦ ∑ r, (D.resolve c i α β).crossRed c c' a r
  have h₇ : ∑ a ∈ others (⟨i, α⟩ : Strand G) ⟨i, β⟩,
      ∑ r, (D.resolve c i α β).crossRed c c' a r =
      ∑ a ∈ others (⟨i, α⟩ : Strand G) ⟨i, β⟩, ∑ r, D.crossRed c c' a r :=
    Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun r _ ↦
      resolve_crossRed_of_ne (mem_others.1 ha).1 (mem_others.1 ha).2 r
  have h₈ := Finset.sum_le_sum fun r (_ : r ∈ (Finset.univ : Finset G.Red)) ↦
    resolve_crossRed_add_le h hc r
  simp only [Finset.sum_add_distrib] at h₈
  unfold totalCross
  omega

/-- Resolving a crossing lowers the number of all crossings. -/
theorem resolve_totalCross_add_one_le (h : α ≠ β) (hc : D.CrossesRight c c' ⟨i, α⟩ ⟨i, β⟩) :
    (D.resolve c i α β).totalCross c c' + 1 ≤ D.totalCross c c' := by
  have := resolve_totalCross_add_le h hc
  omega

/-- If a diagram has one crossing, and it is between two strands of equal label, then the resolved
diagram has no crossing. So the last terms of Figure 1(f) and (g) are elementary diagrams. -/
theorem resolve_totalCross (hD : D.totalCross c c' = 1) (h : α ≠ β)
    (hc : D.CrossesRight c c' ⟨i, α⟩ ⟨i, β⟩) : (D.resolve c i α β).totalCross c c' = 0 := by
  have := resolve_totalCross_add_one_le h hc
  omega

/-- Resolving a crossing lowers the number of crossings of equal label. -/
theorem resolve_sameCross_add_one_le (h : α ≠ β) (hc : D.CrossesRight c c' ⟨i, α⟩ ⟨i, β⟩) :
    (D.resolve c i α β).sameCross c c' + 1 ≤ D.sameCross c c' := by
  have h' : (⟨i, α⟩ : Strand G) ≠ ⟨i, β⟩ := fun e ↦ h (eq_of_heq (Sigma.mk.inj e).2)
  have split := fun F : Diag G ↦
    sum_strandPairs_split (fun p q ↦ if p.1 = q.1 then F.cross c c' p q else 0)
      (fun p q ↦ by simp only [eq_comm (a := p.1), F.cross_comm' c c' p q]) (fun p ↦ by simp) h'
  have h₁ := split D
  have h₂ := split (D.resolve c i α β)
  simp only [ite_true, resolve_cross_self h hc] at h₂
  simp only [ite_true, hc.cross_eq_one] at h₁
  have h₃ : ∑ s ∈ others (⟨i, α⟩ : Strand G) ⟨i, β⟩,
      ((if i = s.1 then (D.resolve c i α β).cross c c' ⟨i, α⟩ s else 0) +
        if i = s.1 then (D.resolve c i α β).cross c c' ⟨i, β⟩ s else 0) ≤
      ∑ s ∈ others (⟨i, α⟩ : Strand G) ⟨i, β⟩,
      ((if i = s.1 then D.cross c c' ⟨i, α⟩ s else 0) +
        if i = s.1 then D.cross c c' ⟨i, β⟩ s else 0) := by
    refine Finset.sum_le_sum fun s hs ↦ ?_
    have := resolve_cross_add_le h hc (mem_others.1 hs).1 (mem_others.1 hs).2
    by_cases his : i = s.1
    · simp only [ite_eq_left his]
      omega
    · simp only [ite_eq_right his, le_refl]
  have h₄ : ∑ a ∈ others (⟨i, α⟩ : Strand G) ⟨i, β⟩,
      ∑ b ∈ others (⟨i, α⟩ : Strand G) ⟨i, β⟩,
        (if a.1 = b.1 then (D.resolve c i α β).cross c c' a b else 0) =
      ∑ a ∈ others (⟨i, α⟩ : Strand G) ⟨i, β⟩,
      ∑ b ∈ others (⟨i, α⟩ : Strand G) ⟨i, β⟩,
        (if a.1 = b.1 then D.cross c c' a b else 0) :=
    Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ by
      rw [resolve_cross_of_ne (mem_others.1 ha).1 (mem_others.1 ha).2 (mem_others.1 hb).1
        (mem_others.1 hb).2]
  rw [sameCross_eq, sameCross_eq]
  omega

end Resolve

/-! ### The triple crossings of Figure 1(d) and (e) -/

theorem cross_comp_of_totalCross {D E : Diag G} {c₁ c₂ c₃ : Config G}
    (h : (D.comp E).totalCross c₁ c₃ = D.totalCross c₁ c₂ + E.totalCross c₂ c₃)
    (p q : Strand G) : (D.comp E).cross c₁ c₃ p q =
      D.cross c₁ c₂ p q + E.cross c₂ c₃ (D.act p) (D.act q) := by
  by_cases hpq : p = q
  · simp [hpq]
  · have h₁ := two_mul_bigon D E c₁ c₂ c₃ p q
    rw [((totalCross_comp_eq_iff D E c₁ c₂ c₃).1 h).1 p q hpq] at h₁
    omega

theorem crossRed_comp_of_totalCross {D E : Diag G} {c₁ c₂ c₃ : Config G}
    (h : (D.comp E).totalCross c₁ c₃ = D.totalCross c₁ c₂ + E.totalCross c₂ c₃)
    (p : Strand G) (r : G.Red) : (D.comp E).crossRed c₁ c₃ p r =
      D.crossRed c₁ c₂ p r + E.crossRed c₂ c₃ (D.act p) r := by
  have h₁ := two_mul_bigonRed D E c₁ c₂ c₃ p r
  rw [((totalCross_comp_eq_iff D E c₁ c₂ c₃).1 h).2 p r] at h₁
  omega

/-- The case of Figure 1(d). A taut diagram `F` with three crossings begins with the crossing of
`(i, α)` and `s` in one word, and with the crossing of `(i, β)` and `s` in another. If `(i, α)`
crosses `(i, β)` from left to right, then the diagram in which this crossing is resolved has no
crossings. -/
theorem resolve_totalCross_triple {D D' E E' F : Diag G} {c c₁ c₂ c' : Config G}
    (hF : D.comp D' = F) (hF' : E.comp E' = F)
    (hT : F.totalCross c c' = D.totalCross c c₁ + D'.totalCross c₁ c')
    (hT' : F.totalCross c c' = E.totalCross c c₂ + E'.totalCross c₂ c')
    (h3 : F.totalCross c c' = 3) (h : D.totalCross c c₁ ≤ 1) (h' : E.totalCross c c₂ ≤ 1)
    {i : Fin G.n} {α β : Fin (G.d i)} (hαβ : α ≠ β) {s : Strand G} (hs : s.1 ≠ i)
    (hc : F.CrossesRight c c' ⟨i, α⟩ ⟨i, β⟩) (hD : D.cross c c₁ ⟨i, α⟩ s = 1)
    (hE : E.cross c c₂ ⟨i, β⟩ s = 1) : (F.resolve c i α β).totalCross c c' = 0 := by
  have hne : (⟨i, α⟩ : Strand G) ≠ ⟨i, β⟩ := fun e ↦ hαβ (eq_of_heq (Sigma.mk.inj e).2)
  have hsα : s ≠ ⟨i, α⟩ := fun e ↦ hs (by rw [e])
  have hsβ : s ≠ ⟨i, β⟩ := fun e ↦ hs (by rw [e])
  have a₁ := D.cross_add_cross_le_totalCross c c₁ hne hsα hsβ
  have a₂ := E.cross_add_cross_le_totalCross c c₂ hne hsα hsβ
  have b₁ := cross_comp_of_totalCross (hF.symm ▸ hT) ⟨i, α⟩ s
  have b₂ := cross_comp_of_totalCross (hF'.symm ▸ hT') ⟨i, β⟩ s
  have s₁ := signed_comp D D' c c₁ c' ⟨i, α⟩ s
  have s₂ := signed_comp E E' c c₂ c' ⟨i, β⟩ s
  rw [hF] at b₁ s₁
  rw [hF'] at b₂ s₂
  have hopp : F.signed c c' ⟨i, α⟩ s < 0 ∧ 0 < F.signed c c' ⟨i, β⟩ s := by
    have l₁ := level_add_le (c.ang ⟨i, α⟩ - c.ang ⟨i, β⟩) (c.ang ⟨i, β⟩ - c.ang s)
    have l₂ := level_add_le_add_one (c.ang ⟨i, α⟩ - c.ang ⟨i, β⟩) (c.ang ⟨i, β⟩ - c.ang s)
    have l₃ := (levels hc (c.ang s) (F.top c' s)).2
    have l₄ := level_add_le (D.top c₁ ⟨i, α⟩ - D.top c₁ ⟨i, β⟩) (D.top c₁ ⟨i, β⟩ - D.top c₁ s)
    have l₅ := level_add_le_add_one (D.top c₁ ⟨i, α⟩ - D.top c₁ ⟨i, β⟩)
      (D.top c₁ ⟨i, β⟩ - D.top c₁ s)
    have l₆ := level_add_le (E.top c₂ ⟨i, α⟩ - E.top c₂ ⟨i, β⟩) (E.top c₂ ⟨i, β⟩ - E.top c₂ s)
    have l₇ := level_add_le_add_one (E.top c₂ ⟨i, α⟩ - E.top c₂ ⟨i, β⟩)
      (E.top c₂ ⟨i, β⟩ - E.top c₂ s)
    rw [sub_add_sub_cancel] at l₁ l₂ l₄ l₅ l₆ l₇
    simp only [← natAbs_signed] at *
    unfold signed at *
    omega
  have := Finset.single_le_sum (f := fun s ↦
    if F.signed c c' ⟨i, α⟩ s < 0 ∧ 0 < F.signed c c' ⟨i, β⟩ s then 2 else 0)
    (fun _ _ ↦ Nat.zero_le _)
    (mem_others.2 ⟨hsα, hsβ⟩)
  simp only [hopp, and_self, ite_true] at this
  have t := resolve_totalCross_add_le hαβ hc
  omega

/-- The case of Figure 1(e): the analogue of `Coulomb.Diag.resolve_totalCross_triple` for a red
strand. -/
theorem resolve_totalCross_triple_red {D D' E E' F : Diag G} {c c₁ c₂ c' : Config G}
    (hF : D.comp D' = F) (hF' : E.comp E' = F)
    (hT : F.totalCross c c' = D.totalCross c c₁ + D'.totalCross c₁ c')
    (hT' : F.totalCross c c' = E.totalCross c c₂ + E'.totalCross c₂ c')
    (h3 : F.totalCross c c' = 3) (h : D.totalCross c c₁ ≤ 1) (h' : E.totalCross c c₂ ≤ 1)
    {i : Fin G.n} {α β : Fin (G.d i)} (hαβ : α ≠ β) {r : G.Red}
    (hc : F.CrossesRight c c' ⟨i, α⟩ ⟨i, β⟩) (hD : D.crossRed c c₁ ⟨i, α⟩ r = 1)
    (hE : E.crossRed c c₂ ⟨i, β⟩ r = 1) : (F.resolve c i α β).totalCross c c' = 0 := by
  have hne : (⟨i, α⟩ : Strand G) ≠ ⟨i, β⟩ := fun e ↦ hαβ (eq_of_heq (Sigma.mk.inj e).2)
  have a₁ := D.cross_add_crossRed_le_totalCross c c₁ r hne
  have a₂ := E.cross_add_crossRed_le_totalCross c c₂ r hne
  have b₁ := crossRed_comp_of_totalCross (hF.symm ▸ hT) ⟨i, α⟩ r
  have b₂ := crossRed_comp_of_totalCross (hF'.symm ▸ hT') ⟨i, β⟩ r
  have s₁ := signedRed_comp D D' c c₁ c' ⟨i, α⟩ r
  have s₂ := signedRed_comp E E' c c₂ c' ⟨i, β⟩ r
  rw [hF] at b₁ s₁
  rw [hF'] at b₂ s₂
  have hopp : F.signedRed c c' ⟨i, α⟩ r < 0 ∧ 0 < F.signedRed c c' ⟨i, β⟩ r := by
    have l₁ := level_add_le (c.ang ⟨i, α⟩ - c.ang ⟨i, β⟩) (c.ang ⟨i, β⟩ - G.redAng r)
    have l₂ := level_add_le_add_one (c.ang ⟨i, α⟩ - c.ang ⟨i, β⟩) (c.ang ⟨i, β⟩ - G.redAng r)
    have l₃ := (levels hc (G.redAng r) (G.redAng r)).2
    have l₄ := level_add_le (D.top c₁ ⟨i, α⟩ - D.top c₁ ⟨i, β⟩) (D.top c₁ ⟨i, β⟩ - G.redAng r)
    have l₅ := level_add_le_add_one (D.top c₁ ⟨i, α⟩ - D.top c₁ ⟨i, β⟩)
      (D.top c₁ ⟨i, β⟩ - G.redAng r)
    have l₆ := level_add_le (E.top c₂ ⟨i, α⟩ - E.top c₂ ⟨i, β⟩) (E.top c₂ ⟨i, β⟩ - G.redAng r)
    have l₇ := level_add_le_add_one (E.top c₂ ⟨i, α⟩ - E.top c₂ ⟨i, β⟩)
      (E.top c₂ ⟨i, β⟩ - G.redAng r)
    rw [sub_add_sub_cancel] at l₁ l₂ l₄ l₅ l₆ l₇
    simp only [← natAbs_signed, ← natAbs_signedRed] at *
    unfold signedRed signed at *
    omega
  have := Finset.single_le_sum (f := fun r ↦
    if F.signedRed c c' ⟨i, α⟩ r < 0 ∧ 0 < F.signedRed c c' ⟨i, β⟩ r then 2 else 0)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
  simp only [hopp, and_self, ite_true] at this
  have t := resolve_totalCross_add_le hαβ hc
  omega

end Diag

end Coulomb

end
