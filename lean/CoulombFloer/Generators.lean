/-
Copyright (c) 2026 Will Cook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Cook
-/
module

public import CoulombFloer.DiagramCrossings
public import CoulombFloer.Intersections
public import CoulombFloer.Model
public import Mathlib.Tactic

/-!
# Generators of the Floer cochains

The cochains of `Coulomb.IsWrappedModel` are spanned by the intersection points whose Lagrangians
are wrapped far enough for the dots and the crossings of the point (`Coulomb.IsGenerator`). This
file proves that the condition leaves out no diagram in the limit of wrapping, and that it passes to
the outputs of triangles as soon as their size is bounded by that of the inputs.

## Main results

* `Coulomb.exists_isGenerator`: every weighted diagram is a generator for some wrapping.
* `Coulomb.IsGenerator.of_size_le`: an intersection point of `L₁` and `L₃` is a generator if its
  size is at most the sum of the sizes of a generator for `L₁`, `L₂` and one for `L₂`, `L₃`.
* `Coulomb.Positive.room`: if one strand of `L` and one of `L'` meet with weight `n`, all smaller
  weights occur as well near `u = 0`.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Real Topology

namespace Coulomb

variable {G : FramedQuiver} {stop : ℝ} {c c' c₁ c₂ c₃ : Config G}

/-- A differentiable function that has a positive derivative at each of its zeros is negative on the
left of a zero. -/
theorem neg_of_zero_of_deriv_pos {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (h : ∀ x, f x = 0 → 0 < deriv f x) {a x : ℝ} (ha : f a = 0) (hx : x < a) : f x < 0 := by
  by_contra hc
  have hpos : ∀ y ∈ Icc x (a + 1), 0 ≤ f y := by
    intro y hy
    have := image_le_of_deriv_right_lt_deriv_boundary (f := fun x ↦ - f x)
      (f' := fun x ↦ - deriv f x) (a := x) (b := a + 1) (B := fun _ ↦ 0) (B' := fun _ ↦ 0)
      hf.continuous.neg.continuousOn (fun x _ ↦ (hf x).hasDerivAt.neg.hasDerivWithinAt)
      (by simpa using hc) (fun x ↦ hasDerivAt_const x 0)
      (fun x _ hx ↦ by simpa using h x (by simpa using hx)) hy
    simpa using this
  have hmin : IsLocalMin f a := by
    filter_upwards [Icc_mem_nhds hx (lt_add_one a)] with y hy
    rw [ha]
    exact hpos y hy
  exact (h a ha).ne' hmin.deriv_eq_zero

/-- If the strand `p` of `L` meets the strand `q` of `L'` with the weight `n`, then near `u = 0` the
strand `p` is behind `q` by more than `n` turns. -/
theorem Positive.room {L : Wrapped stop c} {L' : Wrapped stop c'} (hL : Positive L L')
    {p q : Strand G} (hpq : p.1 = q.1) {n : ℕ} {r₀ : ℝ}
    (h : L.h p r₀ = L'.h q r₀ - 2 * π * n) :
    ∀ᶠ r in atBot, L.h p r - L'.h q r < -(2 * π * n) := by
  have hd : ∀ x, deriv (fun r ↦ L.h p r - L'.h q r + 2 * π * n) x =
      deriv (L.h p) x - deriv (L'.h q) x := fun x ↦ by
    rw [deriv_add_const, deriv_fun_sub (L.differentiable_h p x) (L'.differentiable_h q x)]
  filter_upwards [eventually_lt_atBot r₀] with r hr
  have := neg_of_zero_of_deriv_pos (f := fun r ↦ L.h p r - L'.h q r + 2 * π * n)
    (((L.differentiable_h p).sub (L'.differentiable_h q)).add_const _)
    (fun x hx ↦ by
      rw [hd]
      have := hL.fibre p q hpq x (-n) (by push_cast; linarith)
      linarith) (a := r₀) (by linarith) hr
  linarith

/-- The strand diagram without winding in which the strand `⟨i, α⟩` ends at `⟨i, β⟩`, with the
weight `n` on every strand. -/
def WDiag.swap (i : Fin G.n) (α β : Fin (G.d i)) (n : ℕ) : WDiag G :=
  ⟨⟨Function.update (fun _ ↦ 1) i (Equiv.swap α β), 0⟩, fun _ ↦ n⟩

theorem WDiag.act_swap (i : Fin G.n) (α β : Fin (G.d i)) (n : ℕ) :
    (WDiag.swap i α β n).act ⟨i, α⟩ = ⟨i, β⟩ := by
  simp [WDiag.swap, Diag.act]

/-- **The condition on generators leaves out no diagram.** Every weighted taut strand diagram is a
generator of the Floer cochains of `T_c` and `T_{c'}` for some wrapping. -/
theorem exists_isGenerator (h : stop ∈ Ioo 0 (2 * π)) (c c' : Config G) (D : WDiag G) :
    ∃ (L : Wrapped stop c) (L' : Wrapped stop c'), Positive L L' ∧ IsGenerator L L' D := by
  obtain ⟨N, hN⟩ := (Set.finite_range fun p ↦ max (D.wind p).natAbs (D.wt p)).bddAbove
  obtain ⟨L, hL, hD⟩ := exists_positive_straight h c c' (max N (D.size c c'))
  refine ⟨L, _, hL, hD D fun p ↦ ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := max_le_iff.1 (hN ⟨p, rfl⟩)
    refine ⟨?_, h2.trans (le_max_left _ _)⟩
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h1.trans (le_max_left _ _)
  · rintro ⟨i, α⟩ ⟨j, β⟩ hpq
    obtain rfl : i = j := hpq
    obtain ⟨ρ, r, hm⟩ := hD (WDiag.swap i α β (D.size c c')) fun p ↦
      ⟨by simp [WDiag.swap], le_max_right _ _⟩
    have := hm.fibre ⟨i, α⟩
    rw [WDiag.act_swap] at this
    exact hL.room rfl this

/-- The conditions on two generators add up: an intersection point of `L₁` and `L₃` is a generator
if its size is at most the sum of the sizes of a generator `D₁₂` for `L₁`, `L₂` and a generator
`D₂₃` for `L₂`, `L₃`. So the clause on outputs in `IsWrappedModel.mul` says that a triangle does not
increase the size. -/
theorem IsGenerator.of_size_le {L₁ : Wrapped stop c₁} {L₂ : Wrapped stop c₂} {L₃ : Wrapped stop c₃}
    {D₁₂ D₂₃ D₁₃ : WDiag G} (h₁₂ : IsGenerator L₁ L₂ D₁₂) (h₂₃ : IsGenerator L₂ L₃ D₂₃)
    (h : IsInter L₁ L₃ D₁₃) (hs : D₁₃.size c₁ c₃ ≤ D₁₂.size c₁ c₂ + D₂₃.size c₂ c₃) :
    IsGenerator L₁ L₃ D₁₃ := by
  refine ⟨h, fun p q hpq ↦ ?_⟩
  filter_upwards [h₁₂.room p p rfl, h₂₃.room p q hpq] with r h1 h2
  have hs' : (D₁₃.size c₁ c₃ : ℝ) ≤ D₁₂.size c₁ c₂ + D₂₃.size c₂ c₃ := by exact_mod_cast hs
  nlinarith [Real.pi_pos]

@[simp] theorem WDiag.size_one (c : Config G) : (WDiag.one : WDiag G).size c c = 0 := by
  simp [WDiag.size, WDiag.one]

end Coulomb

end
