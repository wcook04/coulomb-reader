/-
Copyright (c) 2026 Will Cook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Cook
-/
module

public import CoulombFloer.Diagram
public import Mathlib.Tactic

/-!
# Crossing numbers of taut strand diagrams

Concatenation of taut strand diagrams is associative and has units, and the signed crossing numbers
of two strands are additive under concatenation. So a concatenation loses an even number of
crossings, and the bigon numbers of Lemma 4.4 are exact divisions.

## Main statements

* `Coulomb.Diag.comp_assoc`, `Coulomb.Diag.one_comp`, `Coulomb.Diag.comp_one`.
* `Coulomb.Diag.signed_comp`: signed crossing numbers are additive.
* `Coulomb.Diag.cross_comm`, `Coulomb.Diag.cross_one`, `Coulomb.Diag.cross_comp`, and
  `Coulomb.Diag.crossRed_one`, `Coulomb.Diag.crossRed_comp` for red strands.
* `Coulomb.two_mul_bigon`, `Coulomb.bigon_cocycle`, and the same for red strands.
* `Coulomb.Diag.totalCross_comp`, `Coulomb.Diag.sameCross_comp`: a concatenation loses two
  crossings for each bigon.
-/

@[expose] public noncomputable section

open Set
open scoped Real

namespace Coulomb

variable {G : FramedQuiver}

/-! ### Concatenation -/

namespace Diag

@[simp] theorem act_fst (D : Diag G) (p : Strand G) : (D.act p).1 = p.1 := rfl

@[simp] theorem act_one (p : Strand G) : (one : Diag G).act p = p := rfl

@[simp] theorem act_comp (D E : Diag G) (p : Strand G) :
    (D.comp E).act p = E.act (D.act p) := rfl

theorem act_injective (D : Diag G) : Function.Injective D.act := by
  rintro ⟨i, α⟩ ⟨j, β⟩ h
  obtain rfl : i = j := congrArg Sigma.fst h
  have h' : D.perm i α = D.perm i β := eq_of_heq (Sigma.mk.inj h).2
  rw [(D.perm i).injective h']

/-- Concatenation of taut diagrams, followed by straightening, is associative. -/
theorem comp_assoc (D E F : Diag G) : (D.comp E).comp F = D.comp (E.comp F) := by
  ext p
  · rfl
  · exact add_assoc _ _ _

@[simp] theorem one_comp (D : Diag G) : one.comp D = D := by
  ext p
  · rfl
  · exact zero_add _

@[simp] theorem comp_one (D : Diag G) : D.comp one = D := by
  ext p
  · rfl
  · exact add_zero _

end Diag

/-! ### The level of a real number -/

theorem level_add_int (x : ℝ) (k : ℤ) : level (x + 2 * π * k) = level x + k := by
  unfold level
  rw [add_div, mul_div_cancel_left₀ _ Real.two_pi_pos.ne', Int.floor_add_intCast]

theorem level_zero : level 0 = 0 := by simp [level]

theorem level_neg {x : ℝ} (hx : ∀ m : ℤ, x ≠ 2 * π * m) : level (-x) = -level x - 1 := by
  have h2 := Real.two_pi_pos
  unfold level
  rw [Int.floor_eq_iff]
  have h₁ := Int.floor_le (x / (2 * π))
  have h₃ := Int.lt_floor_add_one (x / (2 * π))
  have h₄ : (⌊x / (2 * π)⌋ : ℝ) ≠ x / (2 * π) := fun h ↦ hx ⌊x / (2 * π)⌋ (by
    rw [h, mul_div_cancel₀ _ h2.ne'])
  have h₅ := lt_of_le_of_ne h₁ h₄
  rw [neg_div]
  push_cast
  constructor <;> linarith

theorem level_add_le (x y : ℝ) : level x + level y ≤ level (x + y) := by
  unfold level
  rw [add_div]
  exact Int.le_floor_add _ _

theorem level_add_le_add_one (x y : ℝ) : level (x + y) ≤ level x + level y + 1 := by
  unfold level
  rw [add_div]
  have := Int.le_floor_add_floor (x / (2 * π)) (y / (2 * π))
  omega

/-- The difference of the arguments of two points of a configuration is not a multiple of `2π`. -/
theorem Config.ang_sub_ne (c : Config G) {p q : Strand G} (h : p ≠ q) (m : ℤ) :
    c.ang p - c.ang q ≠ 2 * π * m := by
  intro hm
  have hp := c.ang_mem p
  have hq := c.ang_mem q
  have h2 := Real.two_pi_pos
  have h₁ : (m : ℝ) < 1 := by
    by_contra hc
    have := mul_le_mul_of_nonneg_left (not_lt.1 hc) h2.le
    linarith [hp.2, hq.1]
  have h₃ : (-1 : ℝ) < m := by
    by_contra hc
    have := mul_le_mul_of_nonneg_left (not_lt.1 hc) h2.le
    linarith [hp.1, hq.2]
  have h₄ : m = 0 := by
    have a : m < 1 := by exact_mod_cast h₁
    have b : -1 < m := by exact_mod_cast h₃
    omega
  subst h₄
  exact h (c.ang_inj (by simpa [sub_eq_zero] using hm))

namespace Diag

/-! ### Signed crossing numbers -/

/-- The signed number of crossings of two black strands. It is `-1` if `p` crosses one lift of `q`
from left to right. -/
def signed (D : Diag G) (c c' : Config G) (p q : Strand G) : ℤ :=
  level (D.top c' p - D.top c' q) - level (c.ang p - c.ang q)

/-- The signed number of crossings of a black strand with a red strand. -/
def signedRed (D : Diag G) (c c' : Config G) (p : Strand G) (r : G.Red) : ℤ :=
  level (D.top c' p - G.redAng r) - level (c.ang p - G.redAng r)

theorem natAbs_signed (D : Diag G) (c c' : Config G) (p q : Strand G) :
    (D.signed c c' p q).natAbs = D.cross c c' p q := rfl

theorem natAbs_signedRed (D : Diag G) (c c' : Config G) (p : Strand G) (r : G.Red) :
    (D.signedRed c c' p r).natAbs = D.crossRed c c' p r := rfl

theorem crossesRight_iff {D : Diag G} {c c' : Config G} {p q : Strand G} :
    D.CrossesRight c c' p q ↔ D.signed c c' p q = -1 := by
  unfold CrossesRight signed
  omega

theorem CrossesRight.cross_eq_one {D : Diag G} {c c' : Config G} {p q : Strand G}
    (h : D.CrossesRight c c' p q) : D.cross c c' p q = 1 := by
  rw [← natAbs_signed, crossesRight_iff.1 h]
  rfl

theorem top_comp (D E : Diag G) (c₃ : Config G) (p : Strand G) :
    (D.comp E).top c₃ p = E.top c₃ (D.act p) + 2 * π * D.wind p := by
  have h : (D.comp E).wind p = D.wind p + E.wind (D.act p) := rfl
  simp only [top, act_comp, h]
  push_cast
  ring

theorem top_sub_ne (D : Diag G) (c' : Config G) {p q : Strand G} (h : p ≠ q) (m : ℤ) :
    D.top c' p - D.top c' q ≠ 2 * π * m := by
  intro hm
  refine c'.ang_sub_ne (D.act_injective.ne h) (m - D.wind p + D.wind q) ?_
  simp only [top] at hm
  push_cast
  linarith

/-- Signed crossing numbers are additive under concatenation. -/
theorem signed_comp (D E : Diag G) (c₁ c₂ c₃ : Config G) (p q : Strand G) :
    (D.comp E).signed c₁ c₃ p q =
      D.signed c₁ c₂ p q + E.signed c₂ c₃ (D.act p) (D.act q) := by
  unfold signed
  have h₁ : (D.comp E).top c₃ p - (D.comp E).top c₃ q =
      (E.top c₃ (D.act p) - E.top c₃ (D.act q)) + 2 * π * (D.wind p - D.wind q : ℤ) := by
    rw [top_comp, top_comp]
    push_cast
    ring
  have h₂ : D.top c₂ p - D.top c₂ q =
      (c₂.ang (D.act p) - c₂.ang (D.act q)) + 2 * π * (D.wind p - D.wind q : ℤ) := by
    simp only [top]
    push_cast
    ring
  rw [h₁, h₂, level_add_int, level_add_int]
  ring

theorem signedRed_comp (D E : Diag G) (c₁ c₂ c₃ : Config G) (p : Strand G) (r : G.Red) :
    (D.comp E).signedRed c₁ c₃ p r = D.signedRed c₁ c₂ p r + E.signedRed c₂ c₃ (D.act p) r := by
  unfold signedRed
  have h₁ : (D.comp E).top c₃ p - G.redAng r =
      (E.top c₃ (D.act p) - G.redAng r) + 2 * π * (D.wind p : ℤ) := by
    rw [top_comp]
    ring
  have h₂ : D.top c₂ p - G.redAng r =
      (c₂.ang (D.act p) - G.redAng r) + 2 * π * (D.wind p : ℤ) := by
    simp only [top]
    ring
  rw [h₁, h₂, level_add_int, level_add_int]
  ring

theorem signed_comm (D : Diag G) (c c' : Config G) {p q : Strand G} (h : p ≠ q) :
    D.signed c c' q p = -D.signed c c' p q := by
  unfold signed
  rw [← neg_sub (D.top c' p), ← neg_sub (c.ang p), level_neg (D.top_sub_ne c' h),
    level_neg (c.ang_sub_ne h)]
  ring

@[simp] theorem signed_self (D : Diag G) (c c' : Config G) (p : Strand G) :
    D.signed c c' p p = 0 := by
  simp [signed]

@[simp] theorem signed_one (c : Config G) (p q : Strand G) :
    (one : Diag G).signed c c p q = 0 := by
  simp [signed, top, one, act]

@[simp] theorem signedRed_one (c : Config G) (p : Strand G) (r : G.Red) :
    (one : Diag G).signedRed c c p r = 0 := by
  simp [signedRed, top, one, act]

/-! ### Crossing numbers -/

theorem cross_comm (D : Diag G) (c c' : Config G) {p q : Strand G} (h : p ≠ q) :
    D.cross c c' p q = D.cross c c' q p := by
  rw [← natAbs_signed, ← natAbs_signed, D.signed_comm c c' h, Int.natAbs_neg]

@[simp] theorem cross_self (D : Diag G) (c c' : Config G) (p : Strand G) :
    D.cross c c' p p = 0 := by
  rw [← natAbs_signed, signed_self, Int.natAbs_zero]

@[simp] theorem cross_one (c : Config G) (p q : Strand G) :
    (one : Diag G).cross c c p q = 0 := by
  rw [← natAbs_signed, signed_one, Int.natAbs_zero]

@[simp] theorem crossRed_one (c : Config G) (p : Strand G) (r : G.Red) :
    (one : Diag G).crossRed c c p r = 0 := by
  rw [← natAbs_signedRed, signedRed_one, Int.natAbs_zero]

@[simp] theorem totalCross_one (c : Config G) : (one : Diag G).totalCross c c = 0 := by
  simp [totalCross]

@[simp] theorem sameCross_one (c : Config G) : (one : Diag G).sameCross c c = 0 := by
  simp [sameCross]

/-- Straightening a concatenation does not create crossings, and it removes them in pairs
(Lemma 4.4). -/
theorem cross_comp (D E : Diag G) (c₁ c₂ c₃ : Config G) (p q : Strand G) :
    (D.comp E).cross c₁ c₃ p q ≤ D.cross c₁ c₂ p q + E.cross c₂ c₃ (D.act p) (D.act q) ∧
      Even (D.cross c₁ c₂ p q + E.cross c₂ c₃ (D.act p) (D.act q) -
        (D.comp E).cross c₁ c₃ p q) := by
  simp only [← natAbs_signed, signed_comp D E c₁ c₂ c₃, Nat.even_iff]
  omega

/-- The analogue of `Coulomb.Diag.cross_comp` for a red strand. -/
theorem crossRed_comp (D E : Diag G) (c₁ c₂ c₃ : Config G) (p : Strand G) (r : G.Red) :
    (D.comp E).crossRed c₁ c₃ p r ≤ D.crossRed c₁ c₂ p r + E.crossRed c₂ c₃ (D.act p) r ∧
      Even (D.crossRed c₁ c₂ p r + E.crossRed c₂ c₃ (D.act p) r -
        (D.comp E).crossRed c₁ c₃ p r) := by
  simp only [← natAbs_signedRed, signedRed_comp D E c₁ c₂ c₃, Nat.even_iff]
  omega

end Diag

/-! ### Bigons -/

/-- The division in the definition of `bigon` is exact. -/
theorem two_mul_bigon (D E : Diag G) (c₁ c₂ c₃ : Config G) (p q : Strand G) :
    2 * bigon D E c₁ c₂ c₃ p q + (D.comp E).cross c₁ c₃ p q =
      D.cross c₁ c₂ p q + E.cross c₂ c₃ (D.act p) (D.act q) := by
  obtain ⟨h, h'⟩ := D.cross_comp E c₁ c₂ c₃ p q
  rw [Nat.even_iff] at h'
  unfold bigon
  omega

/-- The division in the definition of `bigonRed` is exact. -/
theorem two_mul_bigonRed (D E : Diag G) (c₁ c₂ c₃ : Config G) (p : Strand G) (r : G.Red) :
    2 * bigonRed D E c₁ c₂ c₃ p r + (D.comp E).crossRed c₁ c₃ p r =
      D.crossRed c₁ c₂ p r + E.crossRed c₂ c₃ (D.act p) r := by
  obtain ⟨h, h'⟩ := D.crossRed_comp E c₁ c₂ c₃ p r
  rw [Nat.even_iff] at h'
  unfold bigonRed
  omega

theorem bigon_comm (D E : Diag G) (c₁ c₂ c₃ : Config G) {p q : Strand G} (h : p ≠ q) :
    bigon D E c₁ c₂ c₃ p q = bigon D E c₁ c₂ c₃ q p := by
  unfold bigon
  rw [D.cross_comm c₁ c₂ h, E.cross_comm c₂ c₃ (D.act_injective.ne h),
    (D.comp E).cross_comm c₁ c₃ h]

/-- The two ways to straighten a concatenation of three diagrams remove the same number of bigons
between two black strands. -/
theorem bigon_cocycle (D E F : Diag G) (c₁ c₂ c₃ c₄ : Config G) (p q : Strand G) :
    bigon D E c₁ c₂ c₃ p q + bigon (D.comp E) F c₁ c₃ c₄ p q =
      bigon E F c₂ c₃ c₄ (D.act p) (D.act q) + bigon D (E.comp F) c₁ c₂ c₄ p q := by
  have h₁ := two_mul_bigon D E c₁ c₂ c₃ p q
  have h₂ := two_mul_bigon (D.comp E) F c₁ c₃ c₄ p q
  have h₃ := two_mul_bigon E F c₂ c₃ c₄ (D.act p) (D.act q)
  have h₄ := two_mul_bigon D (E.comp F) c₁ c₂ c₄ p q
  rw [Diag.comp_assoc] at h₂
  simp only [Diag.act_comp] at h₂
  omega

/-- The analogue of `Coulomb.bigon_cocycle` for a red strand. -/
theorem bigonRed_cocycle (D E F : Diag G) (c₁ c₂ c₃ c₄ : Config G) (p : Strand G) (r : G.Red) :
    bigonRed D E c₁ c₂ c₃ p r + bigonRed (D.comp E) F c₁ c₃ c₄ p r =
      bigonRed E F c₂ c₃ c₄ (D.act p) r + bigonRed D (E.comp F) c₁ c₂ c₄ p r := by
  have h₁ := two_mul_bigonRed D E c₁ c₂ c₃ p r
  have h₂ := two_mul_bigonRed (D.comp E) F c₁ c₃ c₄ p r
  have h₃ := two_mul_bigonRed E F c₂ c₃ c₄ (D.act p) r
  have h₄ := two_mul_bigonRed D (E.comp F) c₁ c₂ c₄ p r
  rw [Diag.comp_assoc] at h₂
  simp only [Diag.act_comp] at h₂
  omega

/-! ### Sums over pairs of strands -/

theorem two_mul_sum_strandPairs (f : Strand G → Strand G → ℕ) (hs : ∀ p q, f p q = f q p)
    (h0 : ∀ p, f p p = 0) :
    2 * ∑ x ∈ strandPairs G, f x.1 x.2 = ∑ p, ∑ q, f p q := by
  let P : Strand G × Strand G → Prop :=
    fun x ↦ x.1.1 < x.2.1 ∨ (x.1.1 = x.2.1 ∧ x.1.2.val < x.2.2.val)
  have h₁ : ∑ x ∈ strandPairs G, f x.1 x.2 = ∑ x : Strand G × Strand G,
      if P x then f x.1 x.2 else 0 := Finset.sum_filter _ _
  have h₂ : ∑ x : Strand G × Strand G, (if P x then f x.1 x.2 else 0) =
      ∑ x : Strand G × Strand G, if P x.swap then f x.1 x.2 else 0 := by
    refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun x ↦ ?_
    simp only [Equiv.prodComm_apply, Prod.swap_swap, Prod.fst_swap, Prod.snd_swap, hs x.2 x.1]
  rw [← Fintype.sum_prod_type', two_mul, h₁]
  nth_rw 2 [h₂]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  obtain ⟨⟨i, α⟩, ⟨j, β⟩⟩ := x
  simp only [P, Prod.swap]
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.not_gt, h.ne']
  · subst h
    rcases lt_trichotomy α.val β.val with h | h | h
    · simp [h, show ¬β < α from h.not_gt]
    · obtain rfl : α = β := Fin.ext h
      simp [h0]
    · simp [h, show ¬α < β from h.not_gt]
  · simp [h, h.not_gt, h.ne']

/-- The strands different from `p` and `q`. -/
def others (p q : Strand G) : Finset (Strand G) := (Finset.univ.erase p).erase q

theorem mem_others {p q s : Strand G} : s ∈ others p q ↔ s ≠ p ∧ s ≠ q := by
  simp [others, and_comm]

theorem sum_eq_add_others {p q : Strand G} (h : p ≠ q) (g : Strand G → ℕ) :
    ∑ a, g a = g p + (g q + ∑ a ∈ others p q, g a) := by
  unfold others
  rw [Finset.add_sum_erase _ g (Finset.mem_erase.2 ⟨h.symm, Finset.mem_univ q⟩),
    Finset.add_sum_erase _ g (Finset.mem_univ p)]

/-- A sum over pairs of strands, sorted by the number of members in `{p, q}`. -/
theorem sum_strandPairs_split (f : Strand G → Strand G → ℕ) (hs : ∀ p q, f p q = f q p)
    (h0 : ∀ p, f p p = 0) {p q : Strand G} (h : p ≠ q) :
    2 * ∑ x ∈ strandPairs G, f x.1 x.2 =
      2 * f p q + 2 * ∑ s ∈ others p q, (f p s + f q s) +
        ∑ a ∈ others p q, ∑ b ∈ others p q, f a b := by
  have key := sum_eq_add_others h
  rw [two_mul_sum_strandPairs f hs h0, key]
  have e : ∀ t, ∑ a ∈ others p q, f a t =
      ∑ a ∈ others p q, f t a := fun t ↦
    Finset.sum_congr rfl fun a _ ↦ hs a t
  have e' : ∑ a ∈ others p q, ∑ b, f a b =
      ∑ a ∈ others p q, f p a + (∑ a ∈ others p q, f q a +
        ∑ a ∈ others p q, ∑ b ∈ others p q, f a b) := by
    rw [← e p, ← e q, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ key (f a)
  rw [e', key (f p), key (f q), Finset.sum_add_distrib, h0, h0, hs q p]
  ring

/-- A concatenation permutes the pairs of strands. -/
theorem sum_strandPairs_act (D : Diag G) (f : Strand G → Strand G → ℕ)
    (hs : ∀ p q, f p q = f q p) (h0 : ∀ p, f p p = 0) :
    ∑ x ∈ strandPairs G, f (D.act x.1) (D.act x.2) = ∑ x ∈ strandPairs G, f x.1 x.2 := by
  have hb : Function.Bijective D.act := Finite.injective_iff_bijective.1 D.act_injective
  have h₁ := two_mul_sum_strandPairs (fun p q ↦ f (D.act p) (D.act q)) (fun _ _ ↦ hs _ _)
    fun _ ↦ h0 _
  have h₂ := two_mul_sum_strandPairs f hs h0
  have h₃ : ∑ p, ∑ q, f (D.act p) (D.act q) = ∑ p, ∑ q, f p q := by
    refine Fintype.sum_bijective D.act hb _ _ fun p ↦ ?_
    exact Fintype.sum_bijective D.act hb _ _ fun q ↦ rfl
  omega

namespace Diag

theorem cross_comm' (D : Diag G) (c c' : Config G) (p q : Strand G) :
    D.cross c c' p q = D.cross c c' q p := by
  by_cases h : p = q
  · rw [h]
  · exact D.cross_comm c c' h

theorem sameCross_eq (D : Diag G) (c c' : Config G) :
    D.sameCross c c' =
      ∑ x ∈ strandPairs G, if x.1.1 = x.2.1 then D.cross c c' x.1 x.2 else 0 :=
  Finset.sum_filter _ _

theorem sameCross_le_totalCross (D : Diag G) (c c' : Config G) :
    D.sameCross c c' ≤ D.totalCross c c' :=
  (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans (Nat.le_add_right _ _)

/-- A concatenation loses two crossings for each bigon (Lemma 4.4). -/
theorem totalCross_comp (D E : Diag G) (c₁ c₂ c₃ : Config G) :
    (D.comp E).totalCross c₁ c₃ + 2 * ((∑ x ∈ strandPairs G, bigon D E c₁ c₂ c₃ x.1 x.2) +
        ∑ p : Strand G, ∑ r : G.Red, bigonRed D E c₁ c₂ c₃ p r) =
      D.totalCross c₁ c₂ + E.totalCross c₂ c₃ := by
  have hb : Function.Bijective D.act := Finite.injective_iff_bijective.1 D.act_injective
  have h₁ : (∑ x ∈ strandPairs G, 2 * bigon D E c₁ c₂ c₃ x.1 x.2) +
      ∑ x ∈ strandPairs G, (D.comp E).cross c₁ c₃ x.1 x.2 =
      ∑ x ∈ strandPairs G, D.cross c₁ c₂ x.1 x.2 + ∑ x ∈ strandPairs G, E.cross c₂ c₃ x.1 x.2 := by
    rw [← sum_strandPairs_act D (E.cross c₂ c₃) (E.cross_comm' c₂ c₃) (E.cross_self c₂ c₃),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ two_mul_bigon D E c₁ c₂ c₃ x.1 x.2
  have h₂ : (∑ p : Strand G, ∑ r : G.Red, 2 * bigonRed D E c₁ c₂ c₃ p r) +
      ∑ p : Strand G, ∑ r : G.Red, (D.comp E).crossRed c₁ c₃ p r =
      ∑ p : Strand G, ∑ r : G.Red, D.crossRed c₁ c₂ p r +
        ∑ p : Strand G, ∑ r : G.Red, E.crossRed c₂ c₃ p r := by
    rw [← Fintype.sum_bijective D.act hb (fun p ↦ ∑ r, E.crossRed c₂ c₃ (D.act p) r)
      (fun p ↦ ∑ r, E.crossRed c₂ c₃ p r)
      fun _ ↦ rfl]
    simp only [← Finset.sum_add_distrib, two_mul_bigonRed]
  simp only [← Finset.mul_sum] at h₁ h₂
  unfold totalCross
  omega

/-- The analogue of `Coulomb.Diag.totalCross_comp` for crossings of equal label. -/
theorem sameCross_comp (D E : Diag G) (c₁ c₂ c₃ : Config G) :
    (D.comp E).sameCross c₁ c₃ +
        2 * (∑ x ∈ strandPairs G, if x.1.1 = x.2.1 then bigon D E c₁ c₂ c₃ x.1 x.2 else 0) =
      D.sameCross c₁ c₂ + E.sameCross c₂ c₃ := by
  have h : (∑ x ∈ strandPairs G,
      if x.1.1 = x.2.1 then E.cross c₂ c₃ (D.act x.1) (D.act x.2) else 0) =
        ∑ x ∈ strandPairs G, if x.1.1 = x.2.1 then E.cross c₂ c₃ x.1 x.2 else 0 :=
    sum_strandPairs_act D (fun p q ↦ if p.1 = q.1 then E.cross c₂ c₃ p q else 0)
      (fun p q ↦ by simp only [eq_comm (a := p.1), E.cross_comm' c₂ c₃ p q]) fun p ↦ by simp
  rw [sameCross_eq, sameCross_eq, sameCross_eq, ← h, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have := two_mul_bigon D E c₁ c₂ c₃ x.1 x.2
  by_cases hx : x.1.1 = x.2.1
  · simp only [ite_eq_left hx]
    omega
  · simp only [ite_eq_right hx, mul_zero, add_zero]

theorem totalCross_comp_le (D E : Diag G) (c₁ c₂ c₃ : Config G) :
    (D.comp E).totalCross c₁ c₃ ≤ D.totalCross c₁ c₂ + E.totalCross c₂ c₃ := by
  have := totalCross_comp D E c₁ c₂ c₃
  omega

theorem sameCross_comp_le (D E : Diag G) (c₁ c₂ c₃ : Config G) :
    (D.comp E).sameCross c₁ c₃ ≤ D.sameCross c₁ c₂ + E.sameCross c₂ c₃ := by
  have := sameCross_comp D E c₁ c₂ c₃
  omega

/-- A concatenation is taut exactly when it has no bigons (Lemma 4.4). -/
theorem totalCross_comp_eq_iff (D E : Diag G) (c₁ c₂ c₃ : Config G) :
    (D.comp E).totalCross c₁ c₃ = D.totalCross c₁ c₂ + E.totalCross c₂ c₃ ↔
      (∀ p q, p ≠ q → bigon D E c₁ c₂ c₃ p q = 0) ∧ ∀ p r, bigonRed D E c₁ c₂ c₃ p r = 0 := by
  have h := totalCross_comp D E c₁ c₂ c₃
  have h0 : ∀ p, bigon D E c₁ c₂ c₃ p p = 0 := fun p ↦ by simp [bigon]
  have hs : ∀ p q, bigon D E c₁ c₂ c₃ p q = bigon D E c₁ c₂ c₃ q p := fun p q ↦ by
    by_cases hpq : p = q
    · rw [hpq]
    · exact bigon_comm D E c₁ c₂ c₃ hpq
  have h₁ := two_mul_sum_strandPairs (bigon D E c₁ c₂ c₃) hs h0
  constructor
  · intro ht
    have h₂ : ∑ p, ∑ q, bigon D E c₁ c₂ c₃ p q = 0 := by omega
    have h₃ : ∑ p : Strand G, ∑ r : G.Red, bigonRed D E c₁ c₂ c₃ p r = 0 := by omega
    simp only [Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies] at h₂ h₃
    exact ⟨fun p q _ ↦ h₂ p q, h₃⟩
  · rintro ⟨h₂, h₃⟩
    have h₄ : ∑ p, ∑ q, bigon D E c₁ c₂ c₃ p q = 0 :=
      Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ by
        by_cases hpq : p = q
        · rw [hpq, h0]
        · exact h₂ p q hpq
    have h₅ : ∑ p : Strand G, ∑ r : G.Red, bigonRed D E c₁ c₂ c₃ p r = 0 :=
      Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun r _ ↦ h₃ p r
    omega

theorem cross_add_cross_le_totalCross (D : Diag G) (c c' : Config G) {p q s : Strand G}
    (h : p ≠ q) (hp : s ≠ p) (hq : s ≠ q) :
    D.cross c c' p q + (D.cross c c' p s + D.cross c c' q s) ≤ D.totalCross c c' := by
  have h₁ := sum_strandPairs_split (D.cross c c') (D.cross_comm' c c') (D.cross_self c c') h
  have h₂ := Finset.single_le_sum (f := fun s ↦ D.cross c c' p s + D.cross c c' q s)
    (fun _ _ ↦ Nat.zero_le _)
    (mem_others.2 ⟨hp, hq⟩)
  unfold totalCross
  omega

theorem cross_add_crossRed_le_totalCross (D : Diag G) (c c' : Config G) {p q : Strand G}
    (r : G.Red) (h : p ≠ q) :
    D.cross c c' p q + (D.crossRed c c' p r + D.crossRed c c' q r) ≤ D.totalCross c c' := by
  have h₁ := sum_strandPairs_split (D.cross c c') (D.cross_comm' c c') (D.cross_self c c') h
  have h₂ := Finset.sum_le_sum_of_subset (f := fun p ↦ ∑ r, D.crossRed c c' p r)
    (Finset.subset_univ {p, q})
  rw [Finset.sum_pair h] at h₂
  have h₃ : ∀ p, D.crossRed c c' p r ≤ ∑ r, D.crossRed c c' p r := fun p ↦
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
  have h₄ := h₃ p
  have h₅ := h₃ q
  unfold totalCross
  omega

theorem cross_le_totalCross (D : Diag G) (c c' : Config G) (p q : Strand G) :
    D.cross c c' p q ≤ D.totalCross c c' := by
  by_cases h : p = q
  · rw [h, cross_self]
    exact Nat.zero_le _
  · have h₁ := sum_strandPairs_split (D.cross c c') (D.cross_comm' c c') (D.cross_self c c') h
    unfold totalCross
    omega

theorem crossRed_le_totalCross (D : Diag G) (c c' : Config G) (p : Strand G) (r : G.Red) :
    D.crossRed c c' p r ≤ D.totalCross c c' := by
  have h₂ := Finset.single_le_sum (f := fun p ↦ ∑ r, D.crossRed c c' p r)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p)
  have h₃ : D.crossRed c c' p r ≤ ∑ r, D.crossRed c c' p r :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
  unfold totalCross
  omega

end Diag

end Coulomb

end
