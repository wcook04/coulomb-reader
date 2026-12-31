/-
Copyright (c) 2026 Will Cook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Cook
-/
module

public import CoulombFloer.DiagramCrossings
public import Mathlib.Tactic

/-!
# Reflections of strand diagrams

Resolving a crossing of two strands of equal label is the same as putting a reflection below the
diagram. The reflection exchanges a strand `p` with a lift `q + 2πk` of a strand `q`. The braid
relations for reflections are used for the operators of `CoulombFloer.CrossingOperators`.

## Main definitions

* `Coulomb.Diag.reflect`: the reflection that exchanges `p` and `q + 2πk`.

## Main statements

* `Coulomb.Diag.reflect_comp`: a resolved diagram is the product of a reflection and the diagram.
* `Coulomb.Diag.comp_reflect`: a reflection moves through a diagram.
* `Coulomb.Diag.reflect_triangle₁`, `Coulomb.Diag.reflect_triangle₂`: the products of two of the
  three reflections that belong to three strands.
-/

@[expose] public noncomputable section

namespace Coulomb

variable {G : FramedQuiver}

namespace Diag

theorem ext_act {D E : Diag G} (h : ∀ p, D.act p = E.act p) (h' : ∀ p, D.wind p = E.wind p) :
    D = E := by
  refine Diag.ext (funext fun i ↦ Equiv.ext fun α ↦ ?_) (funext h')
  exact eq_of_heq (Sigma.mk.inj (h ⟨i, α⟩)).2

theorem uncross_act (D : Diag G) (i : Fin G.n) (α β : Fin (G.d i)) (k : ℤ) (s : Strand G) :
    (D.uncross i α β k).act s = D.act (Equiv.swap ⟨i, α⟩ ⟨i, β⟩ s) := by
  by_cases h₁ : s = ⟨i, α⟩
  · subst h₁
    rw [Equiv.swap_apply_left]
    simp [uncross, act]
  by_cases h₂ : s = ⟨i, β⟩
  · subst h₂
    rw [Equiv.swap_apply_right]
    simp [uncross, act]
  rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  obtain ⟨l, γ⟩ := s
  by_cases hl : l = i
  · subst hl
    have h₃ : γ ≠ α := fun h ↦ h₁ (by rw [h])
    have h₄ : γ ≠ β := fun h ↦ h₂ (by rw [h])
    simp [uncross, act, Equiv.swap_apply_of_ne_of_ne h₃ h₄]
  · simp [uncross, act, Function.update_of_ne hl]

/-- The reflection that exchanges the strand `p` and the lift `q + 2πk`, for two strands of equal
label. -/
def reflect (p q : Strand G) (k : ℤ) : Diag G :=
  if h : q.1 = p.1 then one.uncross p.1 p.2 (h ▸ q.2) k else one

theorem reflect_act {p q : Strand G} (h : q.1 = p.1) (k : ℤ) (s : Strand G) :
    (reflect p q k).act s = Equiv.swap p q s := by
  obtain ⟨i, α⟩ := p
  obtain ⟨j, β⟩ := q
  obtain rfl : j = i := h
  simp only [reflect, dite_true]
  exact uncross_act _ _ _ _ _ _

theorem reflect_wind {p q : Strand G} (h : q.1 = p.1) (k : ℤ) (s : Strand G) :
    (reflect p q k).wind s = if s = q then -k else if s = p then k else 0 := by
  obtain ⟨i, α⟩ := p
  obtain ⟨j, β⟩ := q
  obtain rfl : j = i := h
  simp only [reflect, dite_true, uncross, one, Function.update_apply]
  simp

/-- The resolved diagram is the diagram with a reflection below it. -/
theorem reflect_comp (D : Diag G) (c : Config G) (i : Fin G.n) (α β : Fin (G.d i)) :
    (reflect ⟨i, α⟩ ⟨i, β⟩ (level (c.ang ⟨i, α⟩ - c.ang ⟨i, β⟩))).comp D =
      D.resolve c i α β := by
  refine ext_act (fun s ↦ ?_) fun s ↦ ?_
  · rw [act_comp, reflect_act (p := ⟨i, α⟩) (q := ⟨i, β⟩) rfl]
    exact (uncross_act _ _ _ _ _ _).symm
  · change (reflect _ _ _).wind s + D.wind ((reflect _ _ _).act s) = _
    rw [reflect_act (p := ⟨i, α⟩) (q := ⟨i, β⟩) rfl,
      reflect_wind (p := ⟨i, α⟩) (q := ⟨i, β⟩) rfl]
    simp only [resolve, uncross, Function.update_apply]
    by_cases h₂ : s = ⟨i, β⟩
    · subst h₂
      simp
      ring
    · by_cases h₁ : s = ⟨i, α⟩
      · subst h₁
        simp [h₂]
        ring
      · simp [h₁, h₂, Equiv.swap_apply_of_ne_of_ne h₁ h₂]

/-- A reflection moves through a diagram. -/
theorem comp_reflect (D : Diag G) {p q : Strand G} (h : q.1 = p.1) (hpq : p ≠ q) (k : ℤ) :
    D.comp (reflect (D.act p) (D.act q) k) =
      (reflect p q (k + D.wind p - D.wind q)).comp D := by
  refine ext_act (fun s ↦ ?_) fun s ↦ ?_
  · rw [act_comp, act_comp, reflect_act (by exact h), reflect_act h,
      D.act_injective.map_swap]
  · change D.wind s + (reflect _ _ _).wind (D.act s) =
      (reflect _ _ _).wind s + D.wind ((reflect _ _ _).act s)
    rw [reflect_act h, reflect_wind h, reflect_wind (by exact h)]
    simp only [D.act_injective.eq_iff]
    by_cases h₂ : s = q
    · subst h₂
      simp
      ring
    · by_cases h₁ : s = p
      · subst h₁
        simp [h₂, add_comm]
      · simp [h₁, h₂, Equiv.swap_apply_of_ne_of_ne h₁ h₂]

theorem reflect_reflect {p q : Strand G} (h : q.1 = p.1) (hpq : p ≠ q) (k : ℤ) :
    (reflect p q k).comp (reflect p q k) = one := by
  refine ext_act (fun s ↦ ?_) fun s ↦ ?_
  · rw [act_comp, reflect_act h, reflect_act h, Equiv.swap_apply_self]
    rfl
  · change (reflect _ _ _).wind s + (reflect _ _ _).wind ((reflect _ _ _).act s) = 0
    rw [reflect_act h, reflect_wind h, reflect_wind h]
    by_cases h₂ : s = q
    · subst h₂
      simp [hpq]
    · by_cases h₁ : s = p
      · subst h₁
        simp [h₂]
      · simp [h₁, h₂, Equiv.swap_apply_of_ne_of_ne h₁ h₂]

theorem reflect_symm {p q : Strand G} (h : q.1 = p.1) (hpq : p ≠ q) (k : ℤ) :
    reflect q p (-k) = reflect p q k := by
  refine ext_act (fun s ↦ ?_) fun s ↦ ?_
  · rw [reflect_act h, reflect_act h.symm, Equiv.swap_comm]
  · rw [reflect_wind h, reflect_wind h.symm]
    by_cases h₂ : s = q
    · subst h₂
      simp [hpq.symm]
    · simp [h₂]

/-- The winding number of a strand in a product of two reflections. -/
theorem reflect_comp_reflect_wind {p q p' q' : Strand G} (h : q.1 = p.1) (h' : q'.1 = p'.1)
    (k k' : ℤ) (s : Strand G) : ((reflect p q k).comp (reflect p' q' k')).wind s =
      (if s = q then -k else if s = p then k else 0) +
        if Equiv.swap p q s = q' then -k' else if Equiv.swap p q s = p' then k' else 0 := by
  rw [← reflect_wind h, ← reflect_wind h', ← reflect_act h]
  rfl

theorem reflect_comm {p q p' q' : Strand G} (h : q.1 = p.1) (h' : q'.1 = p'.1) (h₁ : p ≠ p')
    (h₂ : p ≠ q') (h₃ : q ≠ p') (h₄ : q ≠ q') (k k' : ℤ) :
    (reflect p q k).comp (reflect p' q' k') = (reflect p' q' k').comp (reflect p q k) := by
  have key : ∀ s, (s = p ∨ s = q) ∨ (s = p' ∨ s = q') ∨ (s ≠ p ∧ s ≠ q ∧ s ≠ p' ∧ s ≠ q') := by
    tauto
  refine ext_act (fun s ↦ ?_) fun s ↦ ?_
  · simp only [act_comp, reflect_act h, reflect_act h']
    rcases key s with (rfl | rfl) | (rfl | rfl) | ⟨a, b, c, d⟩ <;>
      simp [Equiv.swap_apply_of_ne_of_ne, *, Ne.symm]
  · rw [reflect_comp_reflect_wind h h', reflect_comp_reflect_wind h' h]
    rcases key s with (rfl | rfl) | (rfl | rfl) | ⟨a, b, c, d⟩ <;>
      simp [Equiv.swap_apply_of_ne_of_ne, *, Ne.symm]

section Triangle

variable {a b c : Strand G} (hab : b.1 = a.1) (hac : c.1 = a.1) (h₁ : a ≠ b) (h₂ : b ≠ c)
  (h₃ : a ≠ c) (m n : ℤ)

include hab hac h₁ h₂ h₃

theorem reflect_triangle₁ : (reflect a b m).comp (reflect a c (m + n)) =
    (reflect b c n).comp (reflect a b m) := by
  have hbc := hac.trans hab.symm
  refine ext_act (fun s ↦ ?_) fun s ↦ ?_
  · simp only [act_comp, reflect_act hab, reflect_act hac, reflect_act hbc]
    by_cases ha : s = a
    · subst ha
      simp [Equiv.swap_apply_of_ne_of_ne, *, Ne.symm]
    by_cases hb : s = b
    · subst hb
      simp [Equiv.swap_apply_of_ne_of_ne, *, Ne.symm]
    by_cases hc : s = c
    · subst hc
      simp [Equiv.swap_apply_of_ne_of_ne, *, Ne.symm]
    simp [Equiv.swap_apply_of_ne_of_ne, *]
  · rw [reflect_comp_reflect_wind hab hac, reflect_comp_reflect_wind hbc hab]
    by_cases ha : s = a
    · subst ha
      simp [Equiv.swap_apply_of_ne_of_ne, *, Ne.symm]
    by_cases hb : s = b
    · subst hb
      simp [*, Ne.symm]
    by_cases hc : s = c
    · subst hc
      simp [Equiv.swap_apply_of_ne_of_ne, *, Ne.symm]
    simp [Equiv.swap_apply_of_ne_of_ne, *]

theorem reflect_triangle₂ : (reflect a c (m + n)).comp (reflect b c n) =
    (reflect b c n).comp (reflect a b m) := by
  have hbc := hac.trans hab.symm
  refine ext_act (fun s ↦ ?_) fun s ↦ ?_
  · simp only [act_comp, reflect_act hab, reflect_act hac, reflect_act hbc]
    by_cases ha : s = a
    · subst ha
      simp [Equiv.swap_apply_of_ne_of_ne, *]
    by_cases hb : s = b
    · subst hb
      simp [Equiv.swap_apply_of_ne_of_ne, *, Ne.symm]
    by_cases hc : s = c
    · subst hc
      simp [Equiv.swap_apply_of_ne_of_ne, *, Ne.symm]
    simp [Equiv.swap_apply_of_ne_of_ne, *]
  · rw [reflect_comp_reflect_wind hac hbc, reflect_comp_reflect_wind hbc hab]
    by_cases ha : s = a
    · subst ha
      simp [Equiv.swap_apply_of_ne_of_ne, *, Ne.symm]
    by_cases hb : s = b
    · subst hb
      simp [Equiv.swap_apply_of_ne_of_ne, *, Ne.symm]
    by_cases hc : s = c
    · subst hc
      simp [*, Ne.symm]
    simp [Equiv.swap_apply_of_ne_of_ne, *]

end Triangle

end Diag
end Coulomb

end
