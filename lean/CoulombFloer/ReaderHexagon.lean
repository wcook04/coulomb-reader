/-
Copyright (c) 2026 Will Cook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Cook
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Tactic

/-!
# Local calculations for the branched triangles of Section 8.3

The arc lengths are fractions of a full turn. The numerical constraints on a limiting
configuration are separate from the existence and the count of holomorphic maps.
-/

@[expose] public noncomputable section

open scoped Real

namespace Coulomb

/-- The double cover of the unit disk in the coordinates of Section 8.3. -/
def branchedDisk (z₀ : ℂ) : Set (ℂ × ℂ) :=
  {x | ‖x.1‖ ≤ 1 ∧ x.2 ^ 2 = (x.1 - z₀) / (1 - star z₀ * x.1)}

/-- The involution on the fibre over the base point `z`. -/
theorem sheet_exchange (z₀ z w : ℂ) :
    (z, -w) ∈ branchedDisk z₀ ↔ (z, w) ∈ branchedDisk z₀ := by
  simp [branchedDisk]

/-- The only point over the branch value has second coordinate zero. -/
theorem branch_fibre {z₀ : ℂ} (hz : ‖z₀‖ ≤ 1) (w : ℂ) :
    (z₀, w) ∈ branchedDisk z₀ ↔ w = 0 := by
  simp [branchedDisk, hz]

/-- Three consecutive arcs make a semicircle starting at every mark exactly when
opposite arcs have the same lengths. -/
theorem halfArcs_iff {a b c d e f : ℝ} (h : a + b + c + d + e + f = 1) :
    (a + b + c = 1 / 2 ∧ b + c + d = 1 / 2 ∧ c + d + e = 1 / 2 ∧
      d + e + f = 1 / 2 ∧ e + f + a = 1 / 2 ∧ f + a + b = 1 / 2) ↔
      a = d ∧ b = e ∧ c = f := by
  constructor
  · rintro ⟨_, _, _, _, _, _⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨_, _, _⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- In a disk with six cyclically ordered marks, a stable split cuts off two consecutive
marks or three. For three, take just one of the complementary triples. -/
def hexagonSplits : Finset (Fin 6 × Fin 6) :=
  Finset.univ.filter fun ij ↦ ij.2 = ij.1 + 2 ∨ (ij.1.val < 3 ∧ ij.2 = ij.1 + 3)

theorem hexagonSplits_card : hexagonSplits.card = 9 := by decide

/-- Matching two maps to a common moduli space of marked domains. -/
def matchingDomains {Y U M : Type*} (y : Y → M) (u : U → M) : Set (Y × U) :=
  {x | y x.1 = u x.2}

/-- Oriented area from two adjacent edges, in the coordinates `(φ,ρ)`. -/
def edgeArea (a b : ℝ × ℝ) : ℝ := a.1 * b.2 - a.2 * b.1

/-- For (36), take edges from 3 to a and b. For (14) and (25) use the vertical
edge and a transverse edge of horizontal displacement `±e`. Swapping which line carries
the first corner reverses the last two signs. -/
theorem parallelogram_signs {e M N : ℝ} (he : 0 < e) (hM : 0 < M) (hN : 0 < N) :
    0 < edgeArea (-M * (e / (M + N)), e / (M + N)) (-N * (e / (M + N)), -(e / (M + N))) ∧
    0 < edgeArea (0, e / M) (-e, 0) ∧ edgeArea (0, e / M) (e, 0) < 0 ∧
    edgeArea (0, -(e / N)) (-e, 0) < 0 ∧ 0 < edgeArea (0, -(e / N)) (e, 0) := by
  simp only [edgeArea, zero_mul, zero_sub, neg_mul, mul_neg, neg_neg, sub_neg_eq_add]
  constructor
  · positivity
  · exact ⟨by positivity, neg_neg_of_pos (by positivity), neg_neg_of_pos (by positivity),
      by positivity⟩

/-- The slope jump at the pole and the error in the sum of the two slopes. -/
theorem pole_slope {p q ε : ℝ} (h : p - q = 2 * π) (hs : |p + q| ≤ ε) :
    |p - π| ≤ ε / 2 := by
  rw [abs_le] at hs ⊢
  constructor <;> linarith

/-- An outer triangle cannot have output weight zero and input weight one at 5
on (14), or at 4 on (25). -/
theorem excluded_nodes {wa wb w₃ w₄ w₅ w₆ : ℕ} (h₃ : w₃ = 0) (h₆ : w₆ = 0) :
    (w₅ = 1 → w₆ ≠ wb + w₅) ∧ (w₄ = 1 → w₃ ≠ w₄ + wa) := by omega

/-- The four measures in the order 3a, a6, 6b, b3. -/
def harmonicBalance (a b c d : ℝ) : ℝ × ℝ := (a - c, d - b)

/-- The zero condition and the parameter on side (36). -/
theorem harmonicBalance_iff {a b c d : ℝ} (hs : a + b + c + d = 1) :
    harmonicBalance a b c d = 0 ↔ a = c ∧ b = d ∧ 2 * a = 1 - 2 * b := by
  change (a - c, d - b) = ((0 : ℝ), (0 : ℝ)) ↔ _
  rw [Prod.mk.injEq]
  constructor
  · rintro ⟨_, _⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨_, _, _⟩
    exact ⟨by linarith, by linarith⟩

/-- The two possible relative positions of the ends give the same absolute difference. -/
theorem sign_difference {A B : ℤ}
    (h : (A = 0 ∧ (B = 1 ∨ B = -1)) ∨ (B = 0 ∧ (A = 1 ∨ A = -1))) :
    A - B = 1 ∨ A - B = -1 := by omega

/-- Multiply the first dot relation on the right and the second on the left by the
crossing. The square vanishes, leaving the two signs times the same crossing. -/
theorem nilpotent_signs {R : Type*} [Ring R] {s t₁ t₂ β ε : R}
    (hs : s * s = 0) (hβ : s * t₁ - t₂ * s = β) (hε : t₁ * s - s * t₂ = ε)
    (hc : Commute s ε) : β * s = ε * s := by
  rw [← hc.eq, ← hβ, ← hε, sub_mul, mul_sub, mul_assoc t₂, ← mul_assoc s s, hs,
    zero_mul, mul_zero, mul_assoc]

/-- The two turning points in the real cubic model of a folded boundary. -/
theorem cubic_derivative (c x : ℝ) :
    deriv (fun t : ℝ ↦ t ^ 3 - 3 * c * t) x = 3 * (x ^ 2 - c) := by
  rw [deriv_fun_sub (by fun_prop) (by fun_prop), deriv_pow_field, deriv_const_mul_id]
  norm_num
  ring

theorem cubic_critical {c : ℝ} (hc : 0 < c) (x : ℝ) :
    deriv (fun t : ℝ ↦ t ^ 3 - 3 * c * t) x = 0 ↔
      x = Real.sqrt c ∨ x = -Real.sqrt c := by
  rw [cubic_derivative, mul_eq_zero, or_iff_right (by norm_num : (3 : ℝ) ≠ 0), sub_eq_zero,
    ← sq_eq_sq_iff_eq_or_eq_neg, Real.sq_sqrt hc.le]

/-- The four successive changes of argument, in the order of the boundary table.
The orientation of that traversal gives a clockwise turn. -/
theorem boundary_turns {a b c d : ℝ}
    (ha : a = -π) (hb : b = -π / 2) (hc : c = -π) (hd : d = π / 2) :
    (a + b + c + d) / (2 * π) = -1 := by
  rw [div_eq_iff Real.two_pi_pos.ne']
  linarith

/-- Equal measures across the first pair of opposite edges put F on the vertical axis.
The sign there is determined by the other pair. The second equality tests the horizontal axis. -/
theorem balance_axes (a b c d : ℝ) :
    (a = c → harmonicBalance a b c d = (0, d - b)) ∧
    (b = d → harmonicBalance a b c d = (a - c, 0)) := by
  constructor <;> rintro rfl <;> simp [harmonicBalance]

/-- Cancellation in the commutation argument of Section 8.4. Both the nonzero crossing
and the absence of scalar torsion matter. -/
theorem opposite_scalar_zero {R M : Type*} [CommRing R] [IsDomain R] [CharZero R]
    [AddCommGroup M] [Module R M] [Module.IsTorsionFree R M] {β : R} {s : M}
    (hs : s ≠ 0) (h : β • s = -(β • s)) : β = 0 := by
  have hz : (2 * β) • s = 0 := by
    rw [two_mul, add_smul]
    exact eq_neg_iff_add_eq_zero.mp h
  exact (mul_eq_zero.mp ((smul_eq_zero_iff_left hs).mp hz)).resolve_left two_ne_zero

/-- Section 8.3. In a triangulated disk, let `V` be the ordinary vertices and `B` the
simple branch values. The two sheets give two copies of each open cell except those in `B`.
For a connected orientable cover with boundary, one branch value forces disk topology. -/
theorem double_cover_disk_count {V B E F : Type} [Fintype V] [Fintype B] [Fintype E] [Fintype F]
    {χ : ℤ} {g b : ℕ} (hb : 0 < b) (hsurface : χ = 2 - 2 * (g : ℤ) - b)
    (hbase : (Fintype.card (V ⊕ B) : ℤ) - Fintype.card E + Fintype.card F = 1)
    (hcover : (Fintype.card ((V × Bool) ⊕ B) : ℤ) - Fintype.card (E × Bool) +
      Fintype.card (F × Bool) = χ) :
    χ = (2 : ℤ) - Fintype.card B ∧ (Fintype.card B = 1 → χ = 1 ∧ g = 0 ∧ b = 1) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool] at hbase hcover
  omega

/-- Index the pair of consecutive marks by its first mark, with `0` denoting mark six.
At a corner the two disks split off disjoint pairs. -/
abbrev disjointSplitPairs (i j : Fin 6) : Prop :=
  i ≠ j ∧ i ≠ j + 1 ∧ i + 1 ≠ j ∧ i + 1 ≠ j + 1

/-- Omit the pair 34 and start at 61. Each new side differs from the previous sides
and cuts off a pair disjoint from its neighbour. Closing the cycle leaves two orientations. -/
theorem pentagon_split_order :
    ∀ a : Fin 6, a ≠ 3 → disjointSplitPairs 0 a →
    ∀ b : Fin 6, b ≠ 3 → b ≠ 0 → disjointSplitPairs a b →
    ∀ c : Fin 6, c ≠ 3 → c ≠ 0 → c ≠ a → disjointSplitPairs b c →
    ∀ d : Fin 6, d ≠ 3 → d ≠ a → d ≠ b → disjointSplitPairs c d → disjointSplitPairs d 0 →
      (a = 4 ∧ b = 1 ∧ c = 5 ∧ d = 2) ∨ (a = 2 ∧ b = 5 ∧ c = 1 ∧ d = 4) := by
  intro a ha h₀a b hb hb₀ hab
  have hstart : ∀ i j : Fin 6, i ≠ 3 → disjointSplitPairs 0 i →
      j ≠ 3 → j ≠ 0 → disjointSplitPairs i j →
      (i = 4 ∧ (j = 1 ∨ j = 2)) ∨ (i = 2 ∧ (j = 4 ∨ j = 5)) := by
    unfold disjointSplitPairs
    decide
  rcases hstart a b ha h₀a hb hb₀ hab with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
    unfold disjointSplitPairs <;> decide

/-- Among the five surviving sides, exactly two unordered pairs are exchanged by a half-turn. -/
theorem opposite_pentagon_splits :
    ∀ i j : Fin 6, i ≠ 3 → j ≠ 3 →
      (j = i + 3 ↔ (i = 4 ∧ j = 1) ∨ (i = 1 ∧ j = 4) ∨
        (i = 5 ∧ j = 2) ∨ (i = 2 ∧ j = 5)) := by
  decide

end Coulomb

end
