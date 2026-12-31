/-
Copyright (c) 2026 Will Cook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Cook
-/
module

public import CoulombFloer.DiagramCrossings
public import CoulombFloer.CrossingChains
public import Mathlib.Tactic

/-!
# Levels of the strands of a diagram

Black and red strands are treated together: the level of two strands is the number of the interval
`[2πk, 2π(k+1))` that contains the difference of their arguments. A crossing of the two strands
changes the level by one. In a taut diagram the levels of two strands change in one direction.

## Main definitions

* `Coulomb.Pt`: the black and the red points.
* `Coulomb.Config.lev`, `Coulomb.Diag.lev`: the levels at the bottom and at the top of a diagram.
* `Coulomb.Diag.crossPt`: the number of crossings of two strands, black or red.

## Main statements

* `Coulomb.Diag.two_mul_totalCross`: the number of all crossings as a sum over pairs of points.
* `Coulomb.Diag.isStep_comp`: an elementary diagram with a crossing is one step of the levels.
* `Coulomb.Diag.lev_le_of_taut`: the direction of the crossings in a taut diagram.
-/

@[expose] public noncomputable section

open Set
open scoped Real

namespace Coulomb

variable {G : FramedQuiver}

/-- The points on the circle: the black points, which are indexed by the strands, and the red
points. -/
abbrev Pt (G : FramedQuiver) := Strand G ⊕ G.Red

/-- The argument of a black or red point. -/
def Config.pos (c : Config G) : Pt G → ℝ := Sum.elim c.ang G.redAng

/-- The level of the difference of the arguments of two points. -/
def Config.lev (c : Config G) (u v : Pt G) : ℤ := level (c.pos u - c.pos v)

namespace Diag

/-- The upper end of a strand. A red strand is vertical. -/
def actPt (D : Diag G) : Pt G → Pt G := Sum.map D.act id

/-- The winding number of a strand. It is `0` for a red strand. -/
def windPt (D : Diag G) : Pt G → ℤ := Sum.elim D.wind fun _ ↦ 0

/-- The level of the difference of the arguments at the upper ends of two strands, lifted to `ℝ`
along the strands. -/
def lev (D : Diag G) (c' : Config G) (u v : Pt G) : ℤ :=
  c'.lev (D.actPt u) (D.actPt v) + D.windPt u - D.windPt v

@[simp] theorem actPt_inl (D : Diag G) (p : Strand G) : D.actPt (.inl p) = .inl (D.act p) := rfl
@[simp] theorem actPt_inr (D : Diag G) (r : G.Red) : D.actPt (.inr r) = .inr r := rfl
@[simp] theorem windPt_inl (D : Diag G) (p : Strand G) : D.windPt (.inl p) = D.wind p := rfl
@[simp] theorem windPt_inr (D : Diag G) (r : G.Red) : D.windPt (.inr r) = 0 := rfl

theorem actPt_injective (D : Diag G) : Function.Injective D.actPt :=
  D.act_injective.sumMap Function.injective_id

theorem actPt_bijective (D : Diag G) : Function.Bijective D.actPt :=
  Finite.injective_iff_bijective.1 D.actPt_injective

theorem actPt_comp (D E : Diag G) (u : Pt G) : (D.comp E).actPt u = E.actPt (D.actPt u) := by
  cases u <;> rfl

theorem windPt_comp (D E : Diag G) (u : Pt G) :
    (D.comp E).windPt u = D.windPt u + E.windPt (D.actPt u) := by
  cases u <;> rfl

theorem lev_one (c : Config G) : (one : Diag G).lev c = c.lev := by
  have h : ∀ u : Pt G, (one : Diag G).actPt u = u ∧ (one : Diag G).windPt u = 0 := by
    rintro (p | r) <;> exact ⟨rfl, rfl⟩
  ext u v
  simp [lev, h]

theorem lev_comp (D E : Diag G) (c₃ : Config G) (u v : Pt G) :
    (D.comp E).lev c₃ u v = E.lev c₃ (D.actPt u) (D.actPt v) + D.windPt u - D.windPt v := by
  simp only [lev, actPt_comp, windPt_comp]
  ring

theorem lev_inl_inl (D : Diag G) (c' : Config G) (p q : Strand G) :
    D.lev c' (.inl p) (.inl q) = level (D.top c' p - D.top c' q) := by
  have h : D.top c' p - D.top c' q =
      (c'.ang (D.act p) - c'.ang (D.act q)) + 2 * π * (D.wind p - D.wind q : ℤ) := by
    simp only [top]
    push_cast
    ring
  rw [h, level_add_int, ← add_sub_assoc]
  rfl

theorem lev_inl_inr (D : Diag G) (c' : Config G) (p : Strand G) (r : G.Red) :
    D.lev c' (.inl p) (.inr r) = level (D.top c' p - G.redAng r) := by
  have h : D.top c' p - G.redAng r =
      (c'.ang (D.act p) - G.redAng r) + 2 * π * (D.wind p : ℤ) := by
    simp only [top]
    ring
  rw [h, level_add_int]
  simp [lev, Config.lev, Config.pos]

end Diag

theorem Config.pos_mem (c : Config G) (u : Pt G) : c.pos u ∈ Ico 0 (2 * π) := by
  cases u with
  | inl p => exact c.ang_mem p
  | inr r => exact G.redAng_mem r

theorem Config.pos_injective (c : Config G) : Function.Injective c.pos := by
  rintro (p | r) (q | s) h
  · exact congrArg _ (c.ang_inj h)
  · exact absurd h (c.ang_ne_red p s)
  · exact absurd h.symm (c.ang_ne_red q r)
  · exact congrArg _ (G.redAng_inj h)

theorem Config.pos_sub_ne (c : Config G) {u v : Pt G} (h : u ≠ v) (m : ℤ) :
    c.pos u - c.pos v ≠ 2 * π * m := by
  intro hm
  have hp := c.pos_mem u
  have hq := c.pos_mem v
  have h2 := Real.two_pi_pos
  have h₁ : (m : ℝ) < 1 := by
    by_contra hc
    have := mul_le_mul_of_nonneg_left (not_lt.1 hc) h2.le
    linarith [hp.2, hq.1]
  have h₃ : (-1 : ℝ) < m := by
    by_contra hc
    have := mul_le_mul_of_nonneg_left (not_lt.1 hc) h2.le
    linarith [hp.1, hq.2]
  obtain rfl : m = 0 := by
    have a : m < 1 := by exact_mod_cast h₁
    have b : -1 < m := by exact_mod_cast h₃
    omega
  exact h (c.pos_injective (by simpa [sub_eq_zero] using hm))

theorem Config.isLevel (c : Config G) : IsLevel c.lev where
  swap u v h := by
    unfold Config.lev
    rw [← neg_sub (c.pos u), level_neg (c.pos_sub_ne h)]
  add_le u v w := by
    have := level_add_le (c.pos u - c.pos v) (c.pos v - c.pos w)
    rwa [sub_add_sub_cancel] at this
  le_add u v w := by
    have := level_add_le_add_one (c.pos u - c.pos v) (c.pos v - c.pos w)
    rwa [sub_add_sub_cancel] at this

namespace Diag

theorem isLevel (D : Diag G) (c' : Config G) : IsLevel (D.lev c') where
  swap u v h := by
    have := c'.isLevel.swap _ _ (D.actPt_injective.ne h)
    simp only [lev]
    omega
  add_le u v w := by
    have := c'.isLevel.add_le (D.actPt u) (D.actPt v) (D.actPt w)
    simp only [lev]
    omega
  le_add u v w := by
    have := c'.isLevel.le_add (D.actPt u) (D.actPt v) (D.actPt w)
    simp only [lev]
    omega

/-- The number of crossings of two strands, black or red. -/
def crossPt (D : Diag G) (c c' : Config G) (u v : Pt G) : ℕ := (D.lev c' u v - c.lev u v).natAbs

theorem crossPt_inl_inl (D : Diag G) (c c' : Config G) (p q : Strand G) :
    D.crossPt c c' (.inl p) (.inl q) = D.cross c c' p q := by
  rw [crossPt, lev_inl_inl]
  rfl

theorem crossPt_inl_inr (D : Diag G) (c c' : Config G) (p : Strand G) (r : G.Red) :
    D.crossPt c c' (.inl p) (.inr r) = D.crossRed c c' p r := by
  rw [crossPt, lev_inl_inr]
  rfl

theorem crossPt_inr_inr (D : Diag G) (c c' : Config G) (r s : G.Red) :
    D.crossPt c c' (.inr r) (.inr s) = 0 := by
  simp [crossPt, lev, Config.lev, Config.pos]

theorem crossPt_comm (D : Diag G) (c c' : Config G) (u v : Pt G) :
    D.crossPt c c' u v = D.crossPt c c' v u := by
  by_cases h : u = v
  · rw [h]
  · have := c.isLevel.swap u v h
    have := (D.isLevel c').swap u v h
    unfold crossPt
    omega

theorem two_mul_totalCross (D : Diag G) (c c' : Config G) :
    2 * D.totalCross c c' = ∑ x : Pt G × Pt G, D.crossPt c c' x.1 x.2 := by
  have h := two_mul_sum_strandPairs (D.cross c c') (D.cross_comm' c c') (D.cross_self c c')
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type, crossPt_inl_inl, crossPt_inl_inr, crossPt_inr_inr,
    fun r p ↦ (D.crossPt_comm c c' (.inr r) (.inl p)), Finset.sum_add_distrib,
    Finset.sum_const_zero, add_zero]
  rw [Finset.sum_comm (s := (Finset.univ : Finset G.Red)), ← h, totalCross]
  ring

theorem crossPt_comp_le (D E : Diag G) (c₁ c₂ c₃ : Config G) (u v : Pt G) :
    (D.comp E).crossPt c₁ c₃ u v ≤
      D.crossPt c₁ c₂ u v + E.crossPt c₂ c₃ (D.actPt u) (D.actPt v) := by
  have : D.lev c₂ u v = c₂.lev (D.actPt u) (D.actPt v) + D.windPt u - D.windPt v := rfl
  simp only [crossPt, lev_comp]
  omega

/-- If no crossing is lost in a concatenation, then none is lost between any two strands. -/
theorem crossPt_comp_eq {D E : Diag G} {c₁ c₂ c₃ : Config G}
    (h : (D.comp E).totalCross c₁ c₃ = D.totalCross c₁ c₂ + E.totalCross c₂ c₃) (u v : Pt G) :
    (D.comp E).crossPt c₁ c₃ u v =
      D.crossPt c₁ c₂ u v + E.crossPt c₂ c₃ (D.actPt u) (D.actPt v) := by
  have h₁ : ∑ x : Pt G × Pt G, E.crossPt c₂ c₃ (D.actPt x.1) (D.actPt x.2) =
      2 * E.totalCross c₂ c₃ := by
    rw [two_mul_totalCross]
    exact Fintype.sum_bijective (Prod.map D.actPt D.actPt)
      (D.actPt_bijective.prodMap D.actPt_bijective) _ _ fun _ ↦ rfl
  have h₂ := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    fun (x : Pt G × Pt G) _ ↦ D.crossPt_comp_le E c₁ c₂ c₃ x.1 x.2).1 (by
      rw [Finset.sum_add_distrib, h₁, ← two_mul_totalCross, ← two_mul_totalCross]
      omega)
  exact h₂ (u, v) (Finset.mem_univ _)

/-- Two different pairs of strands cross at most as often as all strands together. -/
theorem crossPt_add_crossPt_le (D : Diag G) (c c' : Config G) {u v u' v' : Pt G}
    (h : ¬ (u' = u ∧ v' = v)) (h' : ¬ (u' = v ∧ v' = u)) (huv : u ≠ v) (huv' : u' ≠ v') :
    D.crossPt c c' u v + D.crossPt c c' u' v' ≤ D.totalCross c c' := by
  classical
  have h₁ := Finset.sum_le_sum_of_subset (f := fun x : Pt G × Pt G ↦ D.crossPt c c' x.1 x.2)
    (Finset.subset_univ {(u, v), (v, u), (u', v'), (v', u')})
  rw [← two_mul_totalCross, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
    Finset.sum_singleton] at h₁
  · have h₂ := D.crossPt_comm c c' v u
    have h₃ := D.crossPt_comm c c' v' u'
    simp only at h₁
    omega
  all_goals simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; tauto

theorem crossPt_le (D : Diag G) (c c' : Config G) (u v : Pt G) :
    D.crossPt c c' u v ≤ D.totalCross c c' := by
  classical
  by_cases huv : u = v
  · subst huv
    simp [crossPt, lev, Config.lev, level_zero]
  have h₁ := Finset.sum_le_sum_of_subset (f := fun x : Pt G × Pt G ↦ D.crossPt c c' x.1 x.2)
    (Finset.subset_univ {(u, v), (v, u)})
  rw [← two_mul_totalCross, Finset.sum_insert,
    Finset.sum_singleton] at h₁
  · have h₂ := D.crossPt_comm c c' v u
    simp only at h₁
    omega
  · simp only [Finset.mem_singleton, Prod.mk.injEq]
    tauto

theorem lev_comp_of_crossPt (D E : Diag G) (c₂ c₃ : Config G) {u v : Pt G}
    (h : E.crossPt c₂ c₃ (D.actPt u) (D.actPt v) = 0) : (D.comp E).lev c₃ u v = D.lev c₂ u v := by
  have : D.lev c₂ u v = c₂.lev (D.actPt u) (D.actPt v) + D.windPt u - D.windPt v := rfl
  rw [lev_comp]
  unfold crossPt at h
  omega

/-- If the strands that start at `u` and `v` cross in `E`, and `E` has no other crossing, the levels
change by one step. -/
theorem isStep_comp (D E : Diag G) {c₂ c₃ : Config G} (hE : E.totalCross c₂ c₃ ≤ 1) {u v : Pt G}
    (huv : u ≠ v) (h : E.lev c₃ (D.actPt u) (D.actPt v) = c₂.lev (D.actPt u) (D.actPt v) - 1) :
    IsStep (D.lev c₂) ((D.comp E).lev c₃) ⟨u, v, D.lev c₂ u v⟩ where
  ne := huv
  before := rfl
  after := by
    rw [lev_comp, h]
    simp only [lev]
    omega
  other u' v' h' h₁ h₂ := by
    refine D.lev_comp_of_crossPt E c₂ c₃ ?_
    have h₃ : E.crossPt c₂ c₃ (D.actPt u) (D.actPt v) = 1 := by
      rw [crossPt, h]
      omega
    have := E.crossPt_add_crossPt_le c₂ c₃ (u := D.actPt u) (v := D.actPt v) (u' := D.actPt u')
      (v' := D.actPt v') (by simpa only [D.actPt_injective.eq_iff] using h₁)
      (by simpa only [D.actPt_injective.eq_iff] using h₂) (D.actPt_injective.ne huv)
      (D.actPt_injective.ne h')
    omega

theorem exists_of_totalCross {E : Diag G} {c₂ c₃ : Config G} (hE : E.totalCross c₂ c₃ = 1) :
    ∃ u v, u ≠ v ∧ E.lev c₃ u v = c₂.lev u v - 1 := by
  have h := E.two_mul_totalCross c₂ c₃
  obtain ⟨⟨u, v⟩, -, h₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.symm.trans_ne (by omega))
  have h₂ := E.crossPt_le c₂ c₃ u v
  have huv : u ≠ v := by
    rintro rfl
    simp [crossPt, lev, Config.lev, level_zero] at h₁
  have h₃ := c₂.isLevel.swap u v huv
  have h₄ := (E.isLevel c₃).swap u v huv
  simp only [crossPt] at h₁ h₂
  by_cases h₅ : E.lev c₃ u v < c₂.lev u v
  · exact ⟨u, v, huv, by omega⟩
  · exact ⟨v, u, huv.symm, by omega⟩

/-- In a taut concatenation the crossings of two strands go in one direction. -/
theorem lev_le_of_taut {D E : Diag G} {c₁ c₂ c₃ : Config G}
    (h : (D.comp E).totalCross c₁ c₃ = D.totalCross c₁ c₂ + E.totalCross c₂ c₃) {u v : Pt G}
    (h' : (D.comp E).lev c₃ u v = D.lev c₂ u v - 1) : D.lev c₂ u v ≤ c₁.lev u v := by
  have h₁ := crossPt_comp_eq h u v
  have h₂ : D.lev c₂ u v = c₂.lev (D.actPt u) (D.actPt v) + D.windPt u - D.windPt v := rfl
  have h₃ := lev_comp D E c₃ u v
  simp only [crossPt] at h₁
  omega

end Diag
end Coulomb

end
