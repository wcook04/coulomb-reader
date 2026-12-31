/-
Copyright (c) 2026 Will Cook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Cook
-/
module

public import CoulombFloer.DiskLemmas

/-!
# Disks that satisfy the lifting conditions, and disks that do not

For a quiver with `d i = 1` at each vertex a family of pairs of polynomials is given by its
coordinates `y i` and `u i`, and the conditions of Theorem 3.11 are conditions on these functions.
The examples are transverse weak disks for one vertex with one red point, and for the quiver
`(0) → (1)`. Each meets a matter divisor at `z = 0`. Conditions (2) and (3) of Theorem 3.11 decide
which functions `u` are allowed there.

## Main statements

* `Coulomb.lineDisk`, `Coulomb.isWeakDisk_lineDisk`, `Coulomb.lifts_lineDisk_iff`: families with
  `d i = 1`.
* `Coulomb.not_lifts_redDisk`, `Coulomb.lifts_redDisk`: condition (2) for one red point.
* `Coulomb.not_lifts_arrowDisk`, `Coulomb.lifts_arrowDisk`: condition (3) for one arrow.
-/

@[expose] public noncomputable section

open Polynomial Set

namespace Coulomb

variable {G : FramedQuiver}

/-! ### Disks for dimension vectors with all entries one -/

open Classical in
/-- The family with the coordinates `y i` and `u i`, for a quiver with `d i = 1` at each vertex:
`P i = t - y i` and `Q i = u i` on the closed disk. -/
def lineDisk (G : FramedQuiver) (y u : Fin G.n → ℂ → ℂ) : DiskData G where
  P i z := if z ∈ 𝔻c then X - C (y i z) else 0
  Q i z := if z ∈ 𝔻c then C (u i z) else 0

section LineDisk

variable {y u : Fin G.n → ℂ → ℂ} {z : ℂ}

theorem lineDisk_P (hz : z ∈ 𝔻c) (i : Fin G.n) : (lineDisk G y u).P i z = X - C (y i z) :=
  ite_eq_left hz

theorem lineDisk_Q (hz : z ∈ 𝔻c) (i : Fin G.n) : (lineDisk G y u).Q i z = C (u i z) :=
  ite_eq_left hz

theorem isRoot_lineDisk_P (hz : z ∈ 𝔻c) (i : Fin G.n) (x : ℂ) :
    ((lineDisk G y u).P i z).IsRoot x ↔ x = y i z := by
  rw [lineDisk_P hz, root_X_sub_C, eq_comm]

theorem isRoot_lineDisk_Q (hz : z ∈ 𝔻c) (i : Fin G.n) (x : ℂ) :
    ((lineDisk G y u).Q i z).IsRoot x ↔ u i z = 0 := by
  rw [lineDisk_Q hz, IsRoot.def, eval_C]

/-- A family with nonzero holomorphic coordinates `y i` is a weak disk if the holomorphic functions
`u i` are zero only over matter divisors. -/
theorem isWeakDisk_lineDisk (hd : ∀ i, G.d i = 1) (hy : ∀ i, Differentiable ℂ (y i))
    (hu : ∀ i, Differentiable ℂ (u i)) (h0 : ∀ i, ∀ z ∈ 𝔻c, y i z ≠ 0)
    (hz : ∀ i, ∀ z ∈ 𝔻, u i z = 0 → (∃ r, G.redLab r = i ∧ y i z = G.a r) ∨
      ∃ j, (G.arr i j ∨ G.arr j i) ∧ y i z = y j z) :
    IsWeakDisk (lineDisk G y u) where
  off i z hz' := ⟨ite_eq_right hz', ite_eq_right hz'⟩
  monic i z hz' := by
    rw [lineDisk_P hz', hd]
    exact ⟨monic_X_sub_C _, natDegree_X_sub_C _⟩
  eval_zero i z hz' := by
    rw [lineDisk_P hz']
    simpa using h0 i z hz'
  degree_lt i z := by
    rw [hd]
    by_cases hz' : z ∈ 𝔻c
    · rw [lineDisk_Q hz']
      exact degree_C_lt
    · rw [show (lineDisk G y u).Q i z = 0 from ite_eq_right hz', degree_zero]
      exact WithBot.bot_lt_coe 1
  holo i k := by
    constructor
    · refine diffContOnCl_congr (f := fun z ↦ (X : ℂ[X]).coeff k - if k = 0 then y i z else 0)
        (Differentiable.diffContOnCl ?_) fun z hz' ↦ ?_
      · split_ifs
        exacts [(hy i).const_sub _, differentiable_const _]
      · rw [closure_𝔻] at hz'
        simp only [lineDisk_P hz', coeff_sub, coeff_C]
    · refine diffContOnCl_congr (f := fun z ↦ if k = 0 then u i z else 0)
        (Differentiable.diffContOnCl ?_) fun z hz' ↦ ?_
      · split_ifs
        exacts [hu i, differentiable_const _]
      · rw [closure_𝔻] at hz'
        simp only [lineDisk_Q hz', coeff_C]
  zeros i z hz' x hx hx' := by
    have hc := 𝔻_subset_𝔻c hz'
    obtain rfl := (isRoot_lineDisk_P hc i x).1 hx
    simpa only [isRoot_lineDisk_P hc] using hz i z hz' ((isRoot_lineDisk_Q hc i _).1 hx')

theorem matterFn_lineDisk (hz : z ∈ 𝔻c) :
    matterFn (lineDisk G y u) z = (∏ r : G.Red, (G.a r - y (G.redLab r) z)) *
      ∏ x : Fin G.n × Fin G.n, if G.arr x.1 x.2 then y x.1 z - y x.2 z else 1 := by
  have h : ∀ i j, ((lineDisk G y u).P i z).resultant ((lineDisk G y u).P j z) = y i z - y j z :=
    fun i j ↦ by
      rw [lineDisk_P hz, lineDisk_P hz, natDegree_X_sub_C, natDegree_X_sub_C,
        resultant_X_sub_C_left _ _ _ (natDegree_X_sub_C_le _), eval_sub, eval_X, eval_C]
  simp only [matterFn, h]
  simp only [lineDisk_P hz, eval_sub, eval_X, eval_C]

theorem rootFn_lineDisk (hz : z ∈ 𝔻c) : rootFn (lineDisk G y u) z = 1 :=
  Finset.prod_eq_one fun i _ ↦ by rw [lineDisk_P hz, discr_of_degree_eq_one (degree_X_sub_C _)]

/-- The hypothesis of Theorem 3.11 for a family with `d i = 1`: the product of the equations of the
matter divisors has simple zeros. -/
theorem isTransverse_lineDisk {F : ℂ → ℂ} (hF : ∀ z ∈ 𝔻, matterFn (lineDisk G y u) z = F z)
    (h : ∀ z ∈ 𝔻, F z = 0 → deriv F z ≠ 0) : IsTransverse (lineDisk G y u) := by
  have he : EqOn (fun w ↦ matterFn (lineDisk G y u) w * rootFn (lineDisk G y u) w) F 𝔻 :=
    fun w hw ↦ by simp only [rootFn_lineDisk (𝔻_subset_𝔻c hw), mul_one, hF w hw]
  intro z hz h0
  rw [(he.eventuallyEq_of_mem (isOpen_𝔻.mem_nhds hz)).deriv_eq]
  exact h z hz ((he hz).symm.trans h0)

/-- The lifting conditions for a family with `d i = 1`, in terms of the coordinates. -/
theorem lifts_lineDisk_iff (hd : ∀ i, G.d i = 1) :
    Lifts (lineDisk G y u) ↔
      (∀ r, ∀ z ∈ 𝔻, y (G.redLab r) z = G.a r → u (G.redLab r) z = 0) ∧
      (∀ i j, G.arr i j → ∀ z ∈ 𝔻, y i z = y j z → (u i z = 0 ↔ u j z ≠ 0)) ∧
      ∀ i, ∀ z ∈ 𝔻, u i z = 0 → deriv (u i) z ≠ 0 := by
  have hs : ∀ i, EqOn (fun w ↦ ((lineDisk G y u).P i w).resultant ((lineDisk G y u).Q i w)
      (G.d i) (G.d i - 1)) (u i) 𝔻 := fun i w hw ↦ by
    beta_reduce
    rw [lineDisk_P (𝔻_subset_𝔻c hw), lineDisk_Q (𝔻_subset_𝔻c hw), hd,
      resultant_X_sub_C_left _ _ _ (natDegree_C _).le, eval_C]
  have hs' : ∀ i, ∀ z ∈ 𝔻, _ = deriv (u i) z := fun i z hz ↦
    ((hs i).eventuallyEq_of_mem (isOpen_𝔻.mem_nhds hz)).deriv_eq
  constructor
  · refine fun h ↦ ⟨fun r z hz e ↦ ?_, fun i j ha z hz e ↦ ?_, fun i z hz e ↦ ?_⟩
    · have hc := 𝔻_subset_𝔻c hz
      exact (isRoot_lineDisk_Q hc _ _).1 (h.red r z hz ((isRoot_lineDisk_P hc _ _).2 e.symm))
    · have hc := 𝔻_subset_𝔻c hz
      have := h.internal i j ha z hz (y i z) ((isRoot_lineDisk_P hc _ _).2 rfl)
        ((isRoot_lineDisk_P hc _ _).2 e)
      simpa only [isRoot_lineDisk_Q hc] using this
    · rw [← hs' i z hz]
      exact h.simple i z hz ((hs i hz).trans e)
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨fun r z hz e ↦ ?_, fun i j ha z hz x hi hj ↦ ?_, fun i z hz e ↦ ?_⟩
    · have hc := 𝔻_subset_𝔻c hz
      exact (isRoot_lineDisk_Q hc _ _).2 (h₁ r z hz ((isRoot_lineDisk_P hc _ _).1 e).symm)
    · have hc := 𝔻_subset_𝔻c hz
      rw [isRoot_lineDisk_P hc] at hi hj
      simpa only [isRoot_lineDisk_Q hc] using h₂ i j ha z hz (hi.symm.trans hj)
    · rw [hs' i z hz]
      exact h₃ i z hz ((hs i hz).symm.trans e)

end LineDisk

/-- The point `1 + z / 2` moves through the red point `1` at `z = 0` and stays away from `0`. -/
theorem one_add_half_ne_zero {z : ℂ} (hz : z ∈ 𝔻c) : 1 + z / 2 ≠ 0 := by
  intro h
  have h' : z = -2 := by linear_combination 2 * h
  have : ‖z‖ ≤ 1 := by simpa [𝔻c] using hz
  rw [h'] at this
  norm_num at this

/-! #### One vertex and one red point -/

/-- One vertex with `d = 1` and one red point at `1`. -/
abbrev oneRed : FramedQuiver where
  n := 1
  arr _ _ := False
  irrefl _ h := h
  asymm _ _ h := h.elim
  d _ := 1
  Red := Unit
  redLab _ := 0
  redAng _ := 0
  redRad _ := 0
  redAng_mem _ := ⟨le_rfl, by positivity⟩
  redAng_inj _ _ _ := rfl

theorem oneRed_a (r : oneRed.Red) : oneRed.a r = 1 := by simp [FramedQuiver.a]

/-- The disk `y = 1 + z / 2`, which meets the framing divisor at `z = 0`, with a function `u`. -/
def redDisk (u : ℂ → ℂ) : DiskData oneRed := lineDisk oneRed (fun _ z ↦ 1 + z / 2) fun _ ↦ u

theorem isWeakDisk_redDisk {u : ℂ → ℂ} (hu : Differentiable ℂ u) (h : ∀ z, u z = 0 → z = 0) :
    IsWeakDisk (redDisk u) :=
  isWeakDisk_lineDisk (fun _ ↦ rfl) (fun _ ↦ by fun_prop) (fun _ ↦ hu)
    (fun _ _ ↦ one_add_half_ne_zero) fun _ z _ e ↦
      Or.inl ⟨(), Subsingleton.elim (α := Fin 1) _ _, by rw [oneRed_a, h z e]; simp⟩

theorem isTransverse_redDisk (u : ℂ → ℂ) : IsTransverse (redDisk u) := by
  refine isTransverse_lineDisk (F := fun z ↦ -(z / 2)) (fun z hz ↦ ?_) fun z _ _ ↦ ?_
  · rw [matterFn_lineDisk (𝔻_subset_𝔻c hz)]
    simp [oneRed_a, Finset.prod_const, oneRed]
  · simp

/-- **A disk that does not lift.** With `u = 1` the disk is a transverse weak disk over the framing
divisor, and condition (2) of Theorem 3.11 fails, since `u` is not zero there. -/
theorem not_lifts_redDisk : IsWeakDisk (redDisk fun _ ↦ 1) ∧ IsTransverse (redDisk fun _ ↦ 1) ∧
    ¬ Lifts (redDisk fun _ ↦ 1) := by
  refine ⟨isWeakDisk_redDisk (by fun_prop) (by simp), isTransverse_redDisk _, fun h ↦ ?_⟩
  exact one_ne_zero (((lifts_lineDisk_iff fun _ ↦ rfl).1 h).1 () 0 (by simp [𝔻])
    (by simp [oneRed_a]))

/-- With `u = z` the same disk satisfies the lifting conditions. -/
theorem lifts_redDisk : IsWeakDisk (redDisk id) ∧ IsTransverse (redDisk id) ∧
    Lifts (redDisk id) := by
  refine ⟨isWeakDisk_redDisk differentiable_id (by simp), isTransverse_redDisk _,
    (lifts_lineDisk_iff fun _ ↦ rfl).2 ⟨fun r z _ e ↦ ?_, fun _ _ h ↦ h.elim, fun _ z _ _ ↦ ?_⟩⟩
  · simpa [oneRed_a] using e
  · simp

/-! #### Two vertices and one arrow -/

/-- The quiver `(0) → (1)` of type `A₂` with `d = (1, 1)` and no red points. -/
abbrev oneArrow : FramedQuiver where
  n := 2
  arr i j := i = 0 ∧ j = 1
  irrefl i h := by simp [h.1] at h
  asymm i j h h' := by simp [h.1] at h'
  d _ := 1
  Red := Empty
  redLab r := r.elim
  redAng r := r.elim
  redRad r := r.elim
  redAng_mem r := r.elim
  redAng_inj r := r.elim

/-- The disk `y₀ = 1 + z / 2`, `y₁ = 1`, which meets the divisor of the arrow at `z = 0`, with
functions `u₀`, `u₁`. -/
def arrowDisk (u : Fin 2 → ℂ → ℂ) : DiskData oneArrow :=
  lineDisk oneArrow (![fun z ↦ 1 + z / 2, fun _ ↦ 1] : Fin 2 → ℂ → ℂ) u

theorem isWeakDisk_arrowDisk {u : Fin 2 → ℂ → ℂ} (hu : ∀ i, Differentiable ℂ (u i))
    (h : ∀ i z, u i z = 0 → z = 0) : IsWeakDisk (arrowDisk u) := by
  refine isWeakDisk_lineDisk (fun _ ↦ rfl) (Fin.forall_fin_two.2 ⟨?_, ?_⟩) hu
    (Fin.forall_fin_two.2 ⟨fun _ ↦ one_add_half_ne_zero, fun _ _ ↦ one_ne_zero⟩)
    (Fin.forall_fin_two.2 ⟨fun z _ e ↦ Or.inr ⟨(1 : Fin 2), Or.inl ⟨rfl, rfl⟩, ?_⟩,
      fun z _ e ↦ Or.inr ⟨(0 : Fin 2), Or.inr ⟨rfl, rfl⟩, ?_⟩⟩)
  · exact (differentiable_id.div_const 2).const_add 1
  · exact differentiable_const 1
  · simp [h _ z e]
  · simp [h _ z e]

theorem isTransverse_arrowDisk (u : Fin 2 → ℂ → ℂ) : IsTransverse (arrowDisk u) := by
  refine isTransverse_lineDisk (F := fun z ↦ z / 2) (fun z hz ↦ ?_) fun z _ _ ↦ ?_
  · rw [matterFn_lineDisk (𝔻_subset_𝔻c hz), Fintype.prod_eq_single ((0, 1) : Fin 2 × Fin 2)]
    · simp [oneArrow]
    · exact fun x hx ↦ ite_eq_right fun h ↦ hx (Prod.ext h.1 h.2)
  · simp

theorem lifts_arrowDisk_iff {u : Fin 2 → ℂ → ℂ} : Lifts (arrowDisk u) ↔
    (u 0 0 = 0 ↔ u 1 0 ≠ 0) ∧ ∀ i, ∀ z ∈ 𝔻, u i z = 0 → deriv (u i) z ≠ 0 := by
  refine (lifts_lineDisk_iff fun _ ↦ rfl).trans ⟨fun h ↦ ⟨?_, h.2.2⟩, fun h ↦
    ⟨fun r ↦ r.elim, ?_, h.2⟩⟩
  · exact h.2.1 (0 : Fin 2) (1 : Fin 2) ⟨rfl, rfl⟩ 0 (by simp [𝔻]) (by simp)
  · rintro _ _ ⟨rfl, rfl⟩ z _ e
    obtain rfl : z = 0 := by simpa using e
    exact h.1

/-- **Two disks that do not lift.** Over the divisor of the arrow, `u₀` and `u₁` are both different
from zero, or both zero. The disks are transverse weak disks, the zeros of `u₀` and `u₁` are simple,
and condition (3) of Theorem 3.11 fails, since exactly one of the two values has to be zero. -/
theorem not_lifts_arrowDisk :
    (IsWeakDisk (arrowDisk fun _ _ ↦ 1) ∧ IsTransverse (arrowDisk fun _ _ ↦ 1) ∧
      ¬ Lifts (arrowDisk fun _ _ ↦ 1)) ∧
    IsWeakDisk (arrowDisk fun _ ↦ id) ∧ IsTransverse (arrowDisk fun _ ↦ id) ∧
      ¬ Lifts (arrowDisk fun _ ↦ id) := by
  refine ⟨⟨isWeakDisk_arrowDisk (by fun_prop) (by simp), isTransverse_arrowDisk _, ?_⟩,
    isWeakDisk_arrowDisk (fun _ ↦ differentiable_id) (by simp), isTransverse_arrowDisk _, ?_⟩
  · simp [lifts_arrowDisk_iff]
  · simp [lifts_arrowDisk_iff]

/-- If exactly one of `u₀`, `u₁` is zero over the divisor of the arrow, and the zero is simple, the
disk satisfies the lifting conditions. These are the two terms of Figure 1(b). -/
theorem lifts_arrowDisk (k : Fin 2) :
    IsWeakDisk (arrowDisk fun i z ↦ if i = k then z else 1) ∧
      IsTransverse (arrowDisk fun i z ↦ if i = k then z else 1) ∧
      Lifts (arrowDisk fun i z ↦ if i = k then z else 1) := by
  refine ⟨isWeakDisk_arrowDisk (fun i ↦ ?_) fun i z ↦ ?_, isTransverse_arrowDisk _,
    lifts_arrowDisk_iff.2 ⟨?_, fun i z _ ↦ ?_⟩⟩
  · split_ifs <;> fun_prop
  · split_ifs <;> simp
  · fin_cases k <;> simp
  · split_ifs <;> simp

end Coulomb

end
