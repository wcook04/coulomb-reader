/-
Copyright (c) 2026 Will Cook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Cook
-/
module

public import CoulombFloer.KLRW
public import CoulombFloer.StrandLevels
public import Mathlib.Tactic

/-!
# Every taut diagram is drawn by a chain of elementary diagrams

The paper uses that a strand diagram can be cut into elementary diagrams (Definition 4.6). Here this
is proved for the combinatorial description of taut diagrams, by induction on the number of
crossings. If a diagram has a crossing, take two strands that cross and whose upper ends are as
close to each other as possible. No other strand ends between them. So one of the two ends can be
moved past the other one, and this removes one crossing.

## Main definitions

* `Coulomb.Config.gap`: the distance from a point to the next lift of another point on its left.
* `Coulomb.Config.move`: the configuration with one point moved.

## Main statements

* `Coulomb.Diag.exists_last_crossing`: a taut diagram with a crossing has a last crossing.
* `Coulomb.Diag.exists_isTaut`: every taut diagram is drawn by a chain.
-/

@[expose] public noncomputable section

open Set CategoryTheory
open scoped Real

namespace Coulomb

variable {G : FramedQuiver}

theorem level_eq {x : ℝ} {k : ℤ} (h : 2 * π * k < x) (h' : x < 2 * π * (k + 1)) :
    level x = k ∧ ∀ m : ℤ, x ≠ 2 * π * m := by
  have h2 := Real.two_pi_pos
  constructor
  · unfold level
    rw [Int.floor_eq_iff, le_div_iff₀ h2, div_lt_iff₀ h2]
    constructor <;> linarith
  · rintro m rfl
    have h₁ : (k : ℝ) < m := lt_of_mul_lt_mul_left h h2.le
    have h₂ : (m : ℝ) < k + 1 := lt_of_mul_lt_mul_left h' h2.le
    have h₃ : k < m := by exact_mod_cast h₁
    have h₄ : m < k + 1 := by exact_mod_cast h₂
    omega

/-- The distance from the point `u` to the next lift of the point `v` on the left of `u`. -/
def Config.gap (c : Config G) (u v : Pt G) : ℝ := 2 * π * (c.lev u v + 1) - (c.pos u - c.pos v)

theorem Config.gap_pos (c : Config G) (u v : Pt G) : 0 < c.gap u v := by
  have h2 := Real.two_pi_pos
  have h := Int.lt_floor_add_one ((c.pos u - c.pos v) / (2 * π))
  rw [div_lt_iff₀ h2] at h
  unfold gap lev level
  linarith

theorem Config.gap_lt (c : Config G) {u v : Pt G} (h : u ≠ v) : c.gap u v < 2 * π := by
  have h2 := Real.two_pi_pos
  have h₁ := Int.floor_le ((c.pos u - c.pos v) / (2 * π))
  rw [le_div_iff₀ h2] at h₁
  have h₃ := lt_of_le_of_ne h₁ fun e ↦ c.pos_sub_ne h _ (e.symm.trans (mul_comm _ _))
  unfold gap lev level
  linarith

/-- If `w` lies between `u` and the next lift of `v`, then the distances add up. -/
theorem Config.gap_add (c : Config G) {u v w : Pt G} (hv : w ≠ v)
    (h : c.gap u w ≤ c.gap u v ∨ c.gap w v ≤ c.gap u v) (hu : u ≠ w) :
    c.lev u v = c.lev u w + c.lev w v + 1 ∧ c.gap u v = c.gap u w + c.gap w v := by
  have h₁ := c.isLevel.add_le u w v
  have h₂ := c.isLevel.le_add u w v
  have key : c.lev u v = c.lev u w + c.lev w v + 1 := by
    by_contra hne
    have h₃ : c.lev u v = c.lev u w + c.lev w v := by omega
    have h₄ := c.gap_lt hv
    have h₅ := c.gap_lt hu
    have h₆ : (c.lev u v : ℝ) = c.lev u w + c.lev w v := by exact_mod_cast h₃
    have h₇ : c.gap u v = c.gap u w + c.gap w v - 2 * π := by
      unfold gap
      rw [h₆]
      ring
    rcases h with h | h <;> linarith
  refine ⟨key, ?_⟩
  have h₆ : (c.lev u v : ℝ) = c.lev u w + c.lev w v + 1 := by exact_mod_cast key
  unfold gap
  rw [h₆]
  ring

/-- Two strands that cross and end as close to each other as possible: no strand ends between
them. -/
theorem Diag.exists_adjacent {D : Diag G} {c c' : Config G} (h : D.totalCross c c' ≠ 0) :
    ∃ u v, u ≠ v ∧ D.lev c' u v < c.lev u v ∧ ∀ w, w ≠ u → w ≠ v →
      c'.gap (D.actPt u) (D.actPt v) < c'.gap (D.actPt u) (D.actPt w) ∧
      c'.gap (D.actPt u) (D.actPt v) < c'.gap (D.actPt w) (D.actPt v) := by
  classical
  have hne : ∃ x : Pt G × Pt G, x.1 ≠ x.2 ∧ D.lev c' x.1 x.2 < c.lev x.1 x.2 := by
    have h₁ := D.two_mul_totalCross c c'
    obtain ⟨⟨u, v⟩, -, h₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h₁.symm.trans_ne (by omega))
    have huv : u ≠ v := by
      rintro rfl
      simp [crossPt, lev, Config.lev, level_zero] at h₂
    have h₃ := c.isLevel.swap u v huv
    have h₄ := (D.isLevel c').swap u v huv
    simp only [crossPt] at h₂
    by_cases h₅ : D.lev c' u v < c.lev u v
    · exact ⟨(u, v), huv, h₅⟩
    · exact ⟨(v, u), huv.symm, by simp only; omega⟩
  let s : Finset (Pt G × Pt G) :=
    Finset.univ.filter fun x ↦ x.1 ≠ x.2 ∧ D.lev c' x.1 x.2 < c.lev x.1 x.2
  obtain ⟨⟨u, v⟩, hm, hmin⟩ := s.exists_min_image
    (fun x ↦ c'.gap (D.actPt x.1) (D.actPt x.2)) (by
      obtain ⟨x, hx⟩ := hne
      exact ⟨x, by simpa [s] using hx⟩)
  obtain ⟨huv, hlt⟩ : u ≠ v ∧ D.lev c' u v < c.lev u v := by simpa [s] using hm
  refine ⟨u, v, huv, hlt, fun w hu hv ↦ ?_⟩
  by_contra hc
  have hc' : c'.gap (D.actPt u) (D.actPt w) ≤ c'.gap (D.actPt u) (D.actPt v) ∨
      c'.gap (D.actPt w) (D.actPt v) ≤ c'.gap (D.actPt u) (D.actPt v) := by
    by_contra hc'
    exact hc ⟨not_le.1 fun h ↦ hc' (.inl h), not_le.1 fun h ↦ hc' (.inr h)⟩
  obtain ⟨h₁, h₂⟩ := c'.gap_add (D.actPt_injective.ne hv) hc' (D.actPt_injective.ne hu.symm)
  have h₃ := c'.gap_pos (D.actPt u) (D.actPt w)
  have h₄ := c'.gap_pos (D.actPt w) (D.actPt v)
  have h₅ : ¬ D.lev c' u w < c.lev u w := fun h ↦ by
    have := hmin (u, w) (by simpa [s] using ⟨hu.symm, h⟩)
    simp only at this
    linarith
  have h₆ : ¬ D.lev c' w v < c.lev w v := fun h ↦ by
    have := hmin (w, v) (by simpa [s] using ⟨hv, h⟩)
    simp only at this
    linarith
  have h₇ := c.isLevel.le_add u w v
  simp only [lev] at h₅ h₆ hlt
  omega

/-- The configuration in which the point `p` is moved to the argument `r`. -/
def Config.move (c : Config G) (p : Strand G) (r : ℝ)
    (h : ∀ z, z ≠ .inl p → ∀ m : ℤ, r - c.pos z ≠ 2 * π * m) : Config G where
  ang := Function.update c.ang p (r - 2 * π * level r)
  ang_mem q := by
    by_cases hq : q = p
    · subst hq
      rw [Function.update_self]
      have h2 := Real.two_pi_pos
      have h₁ := Int.floor_le (r / (2 * π))
      have h₃ := Int.lt_floor_add_one (r / (2 * π))
      rw [le_div_iff₀ h2] at h₁
      rw [div_lt_iff₀ h2] at h₃
      unfold level
      constructor <;> linarith
    · rw [Function.update_of_ne hq]
      exact c.ang_mem q
  ang_inj q q' e := by
    by_cases hq : q = p <;> by_cases hq' : q' = p
    · rw [hq, hq']
    · subst hq
      rw [Function.update_self, Function.update_of_ne hq'] at e
      refine absurd ?_ (h (.inl q') (fun e ↦ hq' (Sum.inl.inj e)) (level r))
      change r - c.ang q' = _
      linarith
    · subst hq'
      rw [Function.update_self, Function.update_of_ne hq] at e
      refine absurd ?_ (h (.inl q) (fun e ↦ hq (Sum.inl.inj e)) (level r))
      change r - c.ang q = _
      linarith
    · rw [Function.update_of_ne hq, Function.update_of_ne hq'] at e
      exact c.ang_inj e
  ang_ne_red q s e := by
    by_cases hq : q = p
    · subst hq
      rw [Function.update_self] at e
      refine absurd ?_ (h (.inr s) (fun e ↦ by cases e) (level r))
      change r - G.redAng s = _
      linarith
    · rw [Function.update_of_ne hq] at e
      exact c.ang_ne_red q s e

theorem Diag.totalCross_comp_of_crossPt {D E : Diag G} {c₁ c₂ c₃ : Config G}
    (h : ∀ u v, (D.comp E).crossPt c₁ c₃ u v =
      D.crossPt c₁ c₂ u v + E.crossPt c₂ c₃ (D.actPt u) (D.actPt v)) :
    (D.comp E).totalCross c₁ c₃ = D.totalCross c₁ c₂ + E.totalCross c₂ c₃ := by
  have h₁ : ∑ x : Pt G × Pt G, E.crossPt c₂ c₃ (D.actPt x.1) (D.actPt x.2) =
      2 * E.totalCross c₂ c₃ := by
    rw [two_mul_totalCross]
    exact Fintype.sum_bijective (Prod.map D.actPt D.actPt)
      (D.actPt_bijective.prodMap D.actPt_bijective) _ _ fun _ ↦ rfl
  have h₂ := (D.comp E).two_mul_totalCross c₁ c₃
  have h₃ := D.two_mul_totalCross c₁ c₂
  simp only [h, Finset.sum_add_distrib, h₁] at h₂
  omega

/-- Moving the upper end `p` of a strand past the point `q`, and past no other point, removes a
crossing, if it is moved in the right direction. -/
theorem Diag.exists_of_move {D : Diag G} {c c' : Config G} {p : Strand G} {q : Pt G}
    (hpq : q ≠ .inl p) {r : ℝ} {s : ℤ} (hs : s.natAbs = 1)
    (h : ∀ z, z ≠ .inl p → ∀ m : ℤ, r - c'.pos z ≠ 2 * π * m)
    (hz : ∀ z, z ≠ .inl p → z ≠ q → level (r - c'.pos z) = c'.lev (.inl p) z)
    (hq : level (r - c'.pos q) = c'.lev (.inl p) q + s)
    (hD : ∀ a b, D.actPt a = .inl p → D.actPt b = q →
      (D.lev c' a b - c.lev a b).natAbs = (D.lev c' a b + s - c.lev a b).natAbs + 1) :
    ∃ (c₁ : Config G) (D' E : Diag G), D'.comp E = D ∧ E.totalCross c₁ c' = 1 ∧
      D.totalCross c c' = D'.totalCross c c₁ + E.totalCross c₁ c' := by
  classical
  set j := level r
  let c₁ := c'.move p r h
  let E : Diag G := ⟨fun _ ↦ 1, Function.update 0 p (-j)⟩
  let D' : Diag G := ⟨D.perm, fun u ↦ D.wind u + if D.act u = p then j else 0⟩
  have hDE : D'.comp E = D := by
    refine Diag.ext rfl (funext fun u ↦ ?_)
    change D.wind u + (if D.act u = p then j else 0) +
      Function.update (0 : Strand G → ℤ) p (-j) (D.act u) =
      D.wind u
    by_cases hu : D.act u = p
    · simp [hu]
    · simp [hu]
  have hEa : ∀ u, E.actPt u = u := by rintro (u | u) <;> rfl
  have hDa : ∀ u, D'.actPt u = D.actPt u := by rintro (u | u) <;> rfl
  have hEp : E.windPt (.inl p) = -j := Function.update_self _ _ _
  have hEz : ∀ z, z ≠ .inl p → E.windPt z = 0 := by
    rintro (z | z) hz
    · exact Function.update_of_ne (fun e ↦ hz (congrArg _ e)) _ _
    · rfl
  have hcp : c₁.pos (.inl p) = r - 2 * π * j := Function.update_self _ _ _
  have hcz : ∀ z, z ≠ .inl p → c₁.pos z = c'.pos z := by
    rintro (z | z) hz
    · exact Function.update_of_ne (fun e ↦ hz (congrArg _ e)) _ _
    · rfl
  have hl : ∀ z, z ≠ .inl p → c₁.lev (.inl p) z = level (r - c'.pos z) - j := by
    intro z hz
    unfold Config.lev
    rw [hcp, hcz z hz]
    have : r - 2 * π * j - c'.pos z = (r - c'.pos z) + 2 * π * (-j : ℤ) := by
      push_cast
      ring
    rw [this, level_add_int]
    rfl
  have hE : ∀ z, E.lev c' (.inl p) z = c'.lev (.inl p) z - j - E.windPt z := by
    intro z
    simp only [lev, hEa, hEp]
    ring
  -- the crossings of `E`
  have k₁ : E.crossPt c₁ c' (.inl p) q = 1 := by
    rw [crossPt, hE, hEz q hpq, hl q hpq, hq]
    omega
  have k₂ : ∀ z, z ≠ q → E.crossPt c₁ c' (.inl p) z = 0 := by
    intro z hzq
    by_cases hzp : z = .inl p
    · rw [hzp]
      simp [crossPt, lev, Config.lev, level_zero]
    · rw [crossPt, hE, hEz z hzp, hl z hzp, hz z hzp hzq]
      omega
  have k₃ : ∀ u v, u ≠ .inl p → v ≠ .inl p → E.crossPt c₁ c' u v = 0 := by
    intro u v hu hv
    have : c₁.lev u v = c'.lev u v := by
      unfold Config.lev
      rw [hcz u hu, hcz v hv]
    simp only [crossPt, lev, hEa, hEz u hu, hEz v hv, this]
    omega
  have k₄ : ∀ x : Pt G × Pt G, E.crossPt c₁ c' x.1 x.2 =
      (if x = (.inl p, q) then 1 else 0) + if x = (q, .inl p) then 1 else 0 := by
    rintro ⟨u, v⟩
    simp only [Prod.mk.injEq]
    by_cases hu : u = .inl p
    · subst hu
      by_cases hv : v = q
      · subst hv
        simp [k₁, hpq]
      · simp [k₂ v hv, hv, hpq.symm]
    · by_cases hv : v = .inl p
      · subst hv
        rw [E.crossPt_comm]
        by_cases hu' : u = q
        · subst hu'
          simp [k₁, hpq]
        · simp [k₂ u hu', hu', hu]
      · simp [k₃ u v hu hv, hu, hv]
  have k₅ : E.totalCross c₁ c' = 1 := by
    have := E.two_mul_totalCross c₁ c'
    simp only [k₄, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
    omega
  refine ⟨c₁, D', E, hDE, k₅, ?_⟩
  have key : ∀ a b, D.actPt a = .inl p → D.actPt b = q → D.crossPt c c' a b =
      D'.crossPt c c₁ a b + E.crossPt c₁ c' (D'.actPt a) (D'.actPt b) := by
    intro a b ha hb
    have h₁ := D'.lev_comp E c' a b
    have h₂ : D'.lev c₁ a b = c₁.lev (D'.actPt a) (D'.actPt b) + D'.windPt a - D'.windPt b := rfl
    rw [hDE] at h₁
    rw [hDa, hDa, ha, hb] at h₁ h₂ ⊢
    rw [hE, hEz q hpq] at h₁
    rw [hl q hpq, hq] at h₂
    have h₃ : D'.lev c₁ a b = D.lev c' a b + s := by omega
    rw [k₁, crossPt, crossPt, h₃]
    exact hD a b ha hb
  refine (congrArg (fun F : Diag G ↦ F.totalCross c c') hDE).symm.trans
    (totalCross_comp_of_crossPt fun a b ↦ ?_)
  by_cases h₁ : D.actPt a = .inl p ∧ D.actPt b = q
  · rw [hDE]
    exact key a b h₁.1 h₁.2
  by_cases h₂ : D.actPt b = .inl p ∧ D.actPt a = q
  · rw [hDE, D.crossPt_comm, D'.crossPt_comm, E.crossPt_comm]
    exact key b a h₂.1 h₂.2
  have h₃ : E.crossPt c₁ c' (D'.actPt a) (D'.actPt b) = 0 := by
    rw [hDa, hDa, k₄ (D.actPt a, D.actPt b)]
    simp only [Prod.mk.injEq]
    rw [ite_eq_right h₁, ite_eq_right fun e ↦ h₂ ⟨e.2, e.1⟩]
  rw [h₃, add_zero, crossPt, crossPt, D'.lev_comp_of_crossPt E c₁ c' h₃]

theorem exists_between_finite {ι : Type*} [Finite ι] (a : ℝ) (b : ι → ℝ) (h : ∀ i, a < b i) :
    ∃ t, a < t ∧ ∀ i, t < b i := by
  have h₁ : ∀ᶠ t in nhdsWithin a (Ioi a), ∀ i, t < b i :=
    Filter.eventually_all.2 fun i ↦
      Filter.mem_of_superset (Ioo_mem_nhdsGT (h i)) fun _ ht ↦ ht.2
  obtain ⟨t, h₂, h₃⟩ := (h₁.and self_mem_nhdsWithin).exists
  exact ⟨t, h₃, h₂⟩

/-- A taut diagram with a crossing is the concatenation of a taut diagram with one crossing less and
a diagram with one crossing. -/
theorem Diag.exists_last_crossing {D : Diag G} {c c' : Config G} (h : D.totalCross c c' ≠ 0) :
    ∃ (c₁ : Config G) (D' E : Diag G), D'.comp E = D ∧ E.totalCross c₁ c' = 1 ∧
      D.totalCross c c' = D'.totalCross c c₁ + E.totalCross c₁ c' := by
  classical
  obtain ⟨u, v, huv, hlt, hadj⟩ := exists_adjacent h
  have h2 := Real.two_pi_pos
  have hne := D.actPt_injective.ne huv
  have hx : ∀ z, ∃ w, D.actPt w = z := D.actPt_bijective.2
  rcases hu : D.actPt u with p | r
  · -- the end of `u` moves to the left, past the end of `v`
    obtain ⟨t, ht, ht'⟩ := exists_between_finite (c'.gap (D.actPt u) (D.actPt v))
      (fun w : {w // w ≠ u} ↦ if w.val = v then c'.gap (D.actPt u) (D.actPt v) + 2 * π else
        c'.gap (D.actPt u) (D.actPt w.val)) (by
        rintro ⟨w, hw⟩
        by_cases hwv : w = v
        · simp only [hwv, ite_true]
          linarith
        · simp only [hwv, ite_false]
          exact (hadj w hw hwv).1)
    have hv' : ∀ w, w ≠ u → w ≠ v → t < c'.gap (D.actPt u) (D.actPt w) := fun w hw hwv ↦ by
      simpa [hwv] using ht' ⟨w, hw⟩
    have hv'' : t < c'.gap (D.actPt u) (D.actPt v) + 2 * π := by
      simpa using ht' ⟨v, huv.symm⟩
    have hpos := c'.gap_pos (D.actPt u) (D.actPt v)
    have a₁ : ∀ w, w ≠ u → w ≠ v → level (c'.pos (D.actPt u) + t - c'.pos (D.actPt w)) =
        c'.lev (D.actPt u) (D.actPt w) ∧
        ∀ m : ℤ, c'.pos (D.actPt u) + t - c'.pos (D.actPt w) ≠ 2 * π * m := fun w hw hwv ↦ by
      have b₁ := hv' w hw hwv
      have b₂ := c'.gap_lt (D.actPt_injective.ne hw.symm)
      unfold Config.gap at b₁ b₂
      refine level_eq ?_ ?_ <;> linarith
    have a₂ : level (c'.pos (D.actPt u) + t - c'.pos (D.actPt v)) =
        c'.lev (D.actPt u) (D.actPt v) + 1 ∧
        ∀ m : ℤ, c'.pos (D.actPt u) + t - c'.pos (D.actPt v) ≠ 2 * π * m := by
      unfold Config.gap at ht hv''
      refine level_eq ?_ ?_ <;> push_cast <;> linarith
    rw [hu] at a₁ a₂ hne
    refine D.exists_of_move (p := p) (q := D.actPt v) hne.symm (r := c'.pos (.inl p) + t) (s := 1)
      rfl ?_ ?_ a₂.1 ?_
    · intro z hz
      obtain ⟨w, rfl⟩ := hx z
      have hw : w ≠ u := fun e ↦ hz (by rw [e, hu])
      by_cases hwv : w = v
      · rw [hwv]
        exact a₂.2
      · exact (a₁ w hw hwv).2
    · intro z hz hzv
      obtain ⟨w, rfl⟩ := hx z
      exact (a₁ w (fun e ↦ hz (by rw [e, hu])) fun e ↦ hzv (by rw [e])).1
    · intro a b ha hb
      obtain rfl := D.actPt_injective (ha.trans hu.symm)
      obtain rfl := D.actPt_injective hb
      omega
  · rcases hv : D.actPt v with p | r'
    · -- the end of `v` moves to the right, past the end of `u`
      obtain ⟨t, ht, ht'⟩ := exists_between_finite (c'.gap (D.actPt u) (D.actPt v))
        (fun w : {w // w ≠ v} ↦ if w.val = u then c'.gap (D.actPt u) (D.actPt v) + 2 * π else
          c'.gap (D.actPt w.val) (D.actPt v)) (by
          rintro ⟨w, hw⟩
          by_cases hwu : w = u
          · simp only [hwu, ite_true]
            linarith
          · simp only [hwu, ite_false]
            exact (hadj w hwu hw).2)
      have hv' : ∀ w, w ≠ v → w ≠ u → t < c'.gap (D.actPt w) (D.actPt v) := fun w hw hwv ↦ by
        simpa [hwv] using ht' ⟨w, hw⟩
      have hv'' : t < c'.gap (D.actPt u) (D.actPt v) + 2 * π := by
        simpa using ht' ⟨u, huv⟩
      have hpos := c'.gap_pos (D.actPt u) (D.actPt v)
      have hsw : ∀ w, w ≠ v → (c'.lev (D.actPt w) (D.actPt v) : ℝ) =
          -c'.lev (D.actPt v) (D.actPt w) - 1 := fun w hw ↦ by
        exact_mod_cast c'.isLevel.swap _ _ (D.actPt_injective.ne hw.symm)
      have a₁ : ∀ w, w ≠ v → w ≠ u → level (c'.pos (D.actPt v) - t - c'.pos (D.actPt w)) =
          c'.lev (D.actPt v) (D.actPt w) ∧
          ∀ m : ℤ, c'.pos (D.actPt v) - t - c'.pos (D.actPt w) ≠ 2 * π * m := fun w hw hwv ↦ by
        have b₁ := hv' w hw hwv
        have b₂ := c'.gap_lt (D.actPt_injective.ne hw)
        unfold Config.gap at b₁ b₂
        rw [hsw w hw] at b₁ b₂
        refine level_eq ?_ ?_ <;> linarith
      have a₂ : level (c'.pos (D.actPt v) - t - c'.pos (D.actPt u)) =
          c'.lev (D.actPt v) (D.actPt u) + -1 ∧
          ∀ m : ℤ, c'.pos (D.actPt v) - t - c'.pos (D.actPt u) ≠ 2 * π * m := by
        unfold Config.gap at ht hv''
        rw [hsw u huv] at ht hv''
        refine level_eq ?_ ?_ <;> push_cast <;> linarith
      rw [hv] at a₁ a₂ hne
      refine D.exists_of_move (p := p) (q := D.actPt u) hne (r := c'.pos (.inl p) - t) (s := -1)
        rfl ?_ ?_ a₂.1 ?_
      · intro z hz
        obtain ⟨w, rfl⟩ := hx z
        have hw : w ≠ v := fun e ↦ hz (by rw [e, hv])
        by_cases hwv : w = u
        · rw [hwv]
          exact a₂.2
        · exact (a₁ w hw hwv).2
      · intro z hz hzv
        obtain ⟨w, rfl⟩ := hx z
        exact (a₁ w (fun e ↦ hz (by rw [e, hv])) fun e ↦ hzv (by rw [e])).1
      · intro a b ha hb
        obtain rfl := D.actPt_injective (ha.trans hv.symm)
        obtain rfl := D.actPt_injective hb
        have := c.isLevel.swap _ _ huv
        have := (D.isLevel c').swap _ _ huv
        omega
    · -- two red strands do not cross
      exfalso
      obtain ⟨r₁, rfl⟩ : ∃ r₁, u = .inr r₁ := by
        rcases u with u | u
        · cases hu
        · exact ⟨u, rfl⟩
      obtain ⟨r₂, rfl⟩ : ∃ r₂, v = .inr r₂ := by
        rcases v with v | v
        · cases hv
        · exact ⟨v, rfl⟩
      have := D.crossPt_inr_inr c c' r₁ r₂
      unfold crossPt at this
      omega

theorem Word.IsTaut.of_eq {c c' : Config G} {v : Word c c'} {D D' : Diag G} {k k' : ℕ}
    (h : v.IsTaut D k) (e : D = D') (e' : k = k') : v.IsTaut D' k' := by
  subst e e'
  exact h

/-- Every taut diagram is drawn by a chain of elementary diagrams without dots and bigons. -/
theorem Diag.exists_isTaut (D : Diag G) (c c' : Config G) :
    ∃ v : Word c c', v.IsTaut D (D.totalCross c c') := by
  induction hn : D.totalCross c c' generalizing D c' with
  | zero =>
    refine ⟨𝟙 _ ≫ moveW D (by omega), ?_⟩
    have := Word.IsTaut.cons (𝟙 ((Paths.of (Config G)).obj c)) Diag.one D 0
      (c'' := c') (by omega) (.nil c) (by rw [one_comp, totalCross_one, zero_add])
    exact this.of_eq (one_comp D) (by omega)
  | succ n ih =>
    obtain ⟨c₁, D', E, rfl, h₁, h₂⟩ := exists_last_crossing (D := D) (c := c) (c' := c') (by omega)
    obtain ⟨v, hv⟩ := ih D' c₁ (by omega)
    have := Word.IsTaut.cons v D' E n (c'' := c') h₁.le hv h₂
    exact ⟨_, this.of_eq rfl (by omega)⟩

end Coulomb

end
