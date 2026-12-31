/-
Copyright (c) 2026 Will Cook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Cook
-/
module

public import CoulombFloer.Wrapped
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.Tactic

/-!
# Intersection points of wrapped Lagrangians

Proposition 5.10 of the paper: if `T_c^w > T_{c'}^w`, the map from intersection points to weighted
taut strand diagrams is injective, and every diagram is realized for some wrapping. The proof of
injectivity uses one fact on real functions. In `ℂ*_y` and in `ℂ*_u` the difference of the two
arguments crosses each multiple of `2π` only upwards, so it does so at most once.

For the existence of wrappings a single function is added to all the arguments in `ℂ*_y`. The
differences between the strands do not change then, so the curves stay in the complement of the root
divisors and of the divisors of the arrows for every quiver and every dimension vector. The function
is small at the red points and winds many times near the two ends of `ℂ*_y`. In `ℂ*_u` one steep
curve is used for all strands.

## Main results

* `Coulomb.Wrapped.straight`: the Lagrangian `T_c` itself is a wrapped version of `T_c`.
* `Coulomb.isInter_unique`: for `L > L'` a diagram belongs to at most one intersection point.
* `Coulomb.isInter_finite`, `Coulomb.finite_meetsAt`: there are finitely many intersection points.
* `Coulomb.exists_positive`: every wrapped version of `T_c` has a further wrapping that is ahead of
  it and meets it in all diagrams with bounded winding numbers and weights.
* `Coulomb.exists_isInter`: every weighted taut strand diagram is realized.
* `Coulomb.not_positive_self`: no wrapped version is ahead of itself if there is a strand.
-/

@[expose] public noncomputable section

open Set Filter
open scoped ContDiff Real Topology

namespace Coulomb

/-! ### Lemmas on functions of one real variable -/

/-- A differentiable function that has a positive derivative at each of its zeros has at most one
zero. -/
theorem eq_of_zero_of_deriv_pos {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (h : ∀ x, f x = 0 → 0 < deriv f x) {a b : ℝ} (ha : f a = 0) (hb : f b = 0) : a = b := by
  have key : ∀ a b : ℝ, f a = 0 → f b = 0 → ¬ a < b := by
    intro a b ha hb hab
    have hpos : ∀ x ∈ Icc a (b + 1), 0 ≤ f x := by
      intro x hx
      have := image_le_of_deriv_right_lt_deriv_boundary (f := fun x ↦ - f x)
        (f' := fun x ↦ - deriv f x) (a := a) (b := b + 1) (B := fun _ ↦ 0) (B' := fun _ ↦ 0)
        hf.continuous.neg.continuousOn (fun x _ ↦ (hf x).hasDerivAt.neg.hasDerivWithinAt)
        (by simp [ha]) (fun x ↦ hasDerivAt_const x 0)
        (fun x _ hx ↦ by simpa using h x (by simpa using hx)) hx
      simpa using this
    have hmin : IsLocalMin f b := by
      filter_upwards [Icc_mem_nhds hab (lt_add_one b)] with x hx
      rw [hb]
      exact hpos x hx
    exact (h b hb).ne' hmin.deriv_eq_zero
  exact le_antisymm (not_lt.1 (key b a hb ha)) (not_lt.1 (key a b ha hb))

/-- A continuous function that is constant near both ends is bounded. -/
theorem exists_abs_le_of_ends {f : ℝ → ℝ} (hf : Continuous f) {R a b : ℝ}
    (ha : ∀ x ≤ -R, f x = a) (hb : ∀ x ≥ R, f x = b) : ∃ B, ∀ x, |f x| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max B (max |a| |b|), fun x ↦ ?_⟩
  rcases le_total x (-R) with h | h
  · rw [ha x h]; exact (le_max_left _ _).trans (le_max_right _ _)
  rcases le_total R x with h' | h'
  · rw [hb x h']; exact (le_max_right _ _).trans (le_max_right _ _)
  · exact (hB x ⟨h, h'⟩).trans (le_max_left _ _)

theorem deriv_smoothTransition_pos {x : ℝ} (h₀ : 0 < x) (h₁ : x < 1) :
    0 < deriv Real.smoothTransition x := by
  have key : ∀ y : ℝ, 0 < y → ∃ e > 0, HasDerivAt expNegInvGlue e y := by
    intro y hy
    refine ⟨Real.exp (-y⁻¹) * (y ^ 2)⁻¹, by positivity, ?_⟩
    have h := ((hasDerivAt_inv hy.ne').neg).exp
    refine (h.congr_of_eventuallyEq ?_).congr_deriv (by simp)
    filter_upwards [Ioi_mem_nhds hy] with z hz
    simp [expNegInvGlue, not_le.2 (mem_Ioi.1 hz)]
  obtain ⟨e, he, hd⟩ := key x h₀
  obtain ⟨e', he', hd'⟩ := key (1 - x) (by linarith)
  have hd'' : HasDerivAt (fun y ↦ expNegInvGlue (1 - y)) (-e') x := by
    simpa using hd'.comp_const_sub 1 x
  have h := hd.div (hd.add hd'') (Real.smoothTransition.pos_denom x).ne'
  have h2 : HasDerivAt Real.smoothTransition _ x := h
  rw [h2.deriv]
  have p := expNegInvGlue.pos_of_pos h₀
  have p' := expNegInvGlue.pos_of_pos (sub_pos.2 h₁)
  refine div_pos ?_ (pow_pos (Real.smoothTransition.pos_denom x) 2)
  have : 0 < e * expNegInvGlue (1 - x) + expNegInvGlue x * e' := by positivity
  simp only [Pi.add_apply]
  linarith

/-- The smooth step from `0` to `1` on the interval `[u, v]`. -/
def step (u v x : ℝ) : ℝ := Real.smoothTransition ((x - u) / (v - u))

section step
variable {u v x : ℝ}

theorem contDiff_step (u v : ℝ) : ContDiff ℝ ∞ (step u v) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem differentiable_step (u v : ℝ) : Differentiable ℝ (step u v) :=
  (contDiff_step u v).differentiable (by simp)

theorem step_eq_zero (h : u < v) (hx : x ≤ u) : step u v x = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem step_eq_one (h : u < v) (hx : v ≤ x) : step u v x = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

theorem step_nonneg (u v x : ℝ) : 0 ≤ step u v x := Real.smoothTransition.nonneg _

theorem step_le_one (u v x : ℝ) : step u v x ≤ 1 := Real.smoothTransition.le_one _

theorem monotone_step (h : u < v) : Monotone (step u v) := fun x y hxy ↦
  Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by linarith))

theorem deriv_step_nonneg (h : u < v) (x : ℝ) : 0 ≤ deriv (step u v) x :=
  (monotone_step h).deriv_nonneg

theorem deriv_step_pos (h : u < v) (hx : x ∈ Ioo u v) : 0 < deriv (step u v) x := by
  have h' : 0 < v - u := by linarith
  have hp : 0 < deriv Real.smoothTransition ((x - u) / (v - u)) :=
    deriv_smoothTransition_pos (div_pos (by linarith [hx.1]) h')
      ((div_lt_one h').2 (by linarith [hx.2]))
  have hs : HasDerivAt Real.smoothTransition _ ((x - u) / (v - u)) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
  have hc := hs.comp x (((hasDerivAt_id x).sub_const u).div_const (v - u))
  have hc' : HasDerivAt (step u v) _ x := hc
  rw [hc'.deriv]
  positivity

end step

variable {G : FramedQuiver} {stop : ℝ} {c c' : Config G}

/-! ### The Lagrangian of a configuration -/

theorem sameSide_iff {x x₀ : ℝ} :
    SameSide x x₀ ↔ 2 * π * level x₀ < x ∧ x < 2 * π * (level x₀ + 1) := by
  have hπ : 0 < 2 * π := by positivity
  constructor
  · rintro ⟨h, h'⟩
    obtain ⟨h1, h2⟩ := Int.floor_eq_iff.1 h'
    rw [le_div_iff₀ hπ] at h1
    rw [div_lt_iff₀ hπ] at h2
    exact ⟨lt_of_le_of_ne (by linarith) (h _).symm, by linarith⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun m hm ↦ ?_, Int.floor_eq_iff.2 ⟨?_, ?_⟩⟩
    · rw [hm] at h1 h2
      have h1' : level x₀ < m := by exact_mod_cast lt_of_mul_lt_mul_left h1 hπ.le
      have h2' : m < level x₀ + 1 := by exact_mod_cast lt_of_mul_lt_mul_left h2 hπ.le
      omega
    · rw [le_div_iff₀ hπ]; linarith
    · rw [div_lt_iff₀ hπ]; linarith

/-- The relation `SameSide` holds on an open set, so small changes preserve it. -/
theorem SameSide.eventually_add {x x₀ : ℝ} (h : SameSide x x₀) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ t, |t| ≤ e → SameSide (x + t) x₀ := by
  obtain ⟨h1, h2⟩ := sameSide_iff.1 h
  have hm : 0 < min (x - 2 * π * level x₀) (2 * π * (level x₀ + 1) - x) :=
    lt_min (by linarith) (by linarith)
  filter_upwards [Ioo_mem_nhdsGT hm] with e he t ht
  obtain ⟨h3, h4⟩ := lt_min_iff.1 he.2
  obtain ⟨h5, h6⟩ := abs_le.1 ht
  exact sameSide_iff.2 ⟨by linarith, by linarith⟩

/-- Two different points of `[0, 2π)` do not differ by a multiple of `2π`. -/
theorem sameSide_sub_self {x y : ℝ} (hx : x ∈ Ico 0 (2 * π)) (hy : y ∈ Ico 0 (2 * π))
    (hxy : x ≠ y) : SameSide (x - y) (x - y) := by
  have hπ : 0 < 2 * π := by positivity
  refine ⟨fun m hm ↦ hxy ?_, rfl⟩
  have h1 : 2 * π * (m : ℝ) < 2 * π * (1 : ℤ) := by push_cast; linarith [hx.2, hy.1]
  have h2 : 2 * π * ((-1 : ℤ) : ℝ) < 2 * π * m := by push_cast; linarith [hx.1, hy.2]
  have h1' : m < 1 := by exact_mod_cast lt_of_mul_lt_mul_left h1 hπ.le
  have h2' : -1 < m := by exact_mod_cast lt_of_mul_lt_mul_left h2 hπ.le
  obtain rfl : m = 0 := by omega
  simp only [Int.cast_zero, mul_zero] at hm
  linarith

/-- The Lagrangian `T_c` of Definition 5.1 itself, as a wrapped version of `T_c` without any
wrapping. The arguments of `y_p` and `u_p` are the constants `c.ang p` and `0`. -/
def Wrapped.straight (h : stop ∈ Ioo 0 (2 * π)) (c : Config G) : Wrapped stop c where
  g p _ := c.ang p
  h _ _ := 0
  contDiff_g _ := contDiff_const
  contDiff_h _ := contDiff_const
  conical p := ⟨0, c.ang p, c.ang p, 0, 0, ⟨by linarith [h.2], h.1⟩, fun _ _ ↦ ⟨rfl, rfl⟩,
    fun _ _ ↦ ⟨rfl, rfl⟩⟩
  avoids_strand p q hpq _ _ :=
    sameSide_sub_self (c.ang_mem p) (c.ang_mem q) (c.ang_inj.ne hpq)
  avoids_red p r _ := sameSide_sub_self (c.ang_mem p) (G.redAng_mem r) (c.ang_ne_red p r)

/-! ### Intersection points and their diagrams -/

theorem Wrapped.differentiable_g (L : Wrapped stop c) (p : Strand G) : Differentiable ℝ (L.g p) :=
  (L.contDiff_g p).differentiable (by simp)

theorem Wrapped.differentiable_h (L : Wrapped stop c) (p : Strand G) : Differentiable ℝ (L.h p) :=
  (L.contDiff_h p).differentiable (by simp)

/-- **Proposition 5.10**, injectivity: if `T_c^w > T_{c'}^w`, then an intersection point is
determined by its weighted taut strand diagram. -/
theorem isInter_unique {L : Wrapped stop c} {L' : Wrapped stop c'} (hL : Positive L L')
    {D : WDiag G} {ρ r ρ' r' : Strand G → ℝ} (h : MeetsAt L L' D ρ r)
    (h' : MeetsAt L L' D ρ' r') : ρ = ρ' ∧ r = r' := by
  constructor <;> funext p
  · refine eq_of_zero_of_deriv_pos
      (f := fun x ↦ L.g p x - L'.g (D.act p) x - 2 * π * D.wind p)
      (((L.differentiable_g p).sub (L'.differentiable_g _)).sub_const _) (fun x hx ↦ ?_)
      (by linarith [h.base p]) (by linarith [h'.base p])
    have := hL.base p (D.act p) rfl x (D.wind p) (by linarith)
    rw [deriv_sub_const, deriv_fun_sub (L.differentiable_g p x) (L'.differentiable_g _ x)]
    linarith
  · refine eq_of_zero_of_deriv_pos
      (f := fun x ↦ L.h p x - L'.h (D.act p) x + 2 * π * D.wt p)
      (((L.differentiable_h p).sub (L'.differentiable_h _)).add_const _) (fun x hx ↦ ?_)
      (by linarith [h.fibre p]) (by linarith [h'.fibre p])
    have := hL.fibre p (D.act p) rfl x (-D.wt p) (by push_cast; linarith)
    rw [deriv_add_const, deriv_fun_sub (L.differentiable_h p x) (L'.differentiable_h _ x)]
    linarith

theorem Wrapped.exists_bound (L : Wrapped stop c) :
    ∃ B, ∀ p x, |L.g p x| ≤ B ∧ |L.h p x| ≤ B := by
  have key : ∀ p, ∃ B, ∀ x, |L.g p x| ≤ B ∧ |L.h p x| ≤ B := by
    intro p
    obtain ⟨R, g₀, g₁, h₀, h₁, -, h, h'⟩ := L.conical p
    obtain ⟨B, hB⟩ := exists_abs_le_of_ends (L.contDiff_g p).continuous
      (fun x hx ↦ (h x hx).1) (fun x hx ↦ (h' x hx).1)
    obtain ⟨B', hB'⟩ := exists_abs_le_of_ends (L.contDiff_h p).continuous
      (fun x hx ↦ (h x hx).2) (fun x hx ↦ (h' x hx).2)
    exact ⟨max B B', fun x ↦ ⟨(hB x).trans (le_max_left _ _), (hB' x).trans (le_max_right _ _)⟩⟩
  choose B hB using key
  obtain ⟨M, hM⟩ := (Set.finite_range B).bddAbove
  exact ⟨M, fun p x ↦ ⟨(hB p x).1.trans (hM ⟨p, rfl⟩), (hB p x).2.trans (hM ⟨p, rfl⟩)⟩⟩

/-- There are finitely many weighted diagrams with bounded winding numbers and weights. -/
theorem finite_setOf_wDiag_le (G : FramedQuiver) (N : ℕ) :
    {D : WDiag G | ∀ p, |D.wind p| ≤ N ∧ D.wt p ≤ N}.Finite := by
  have h : ((univ : Set (∀ i, Equiv.Perm (Fin (G.d i)))) ×ˢ
      ((Set.pi univ fun _ : Strand G ↦ Icc (-(N : ℤ)) N) ×ˢ
        (Set.pi univ fun _ : Strand G ↦ Iic N))).Finite :=
    finite_univ.prod ((Set.Finite.pi fun _ ↦ finite_Icc _ _).prod
      (Set.Finite.pi fun _ ↦ finite_Iic _))
  refine (h.preimage (f := fun D : WDiag G ↦ (D.perm, D.wind, D.wt)) ?_).subset ?_
  · intro D _ E _ hDE
    simp only [Prod.mk.injEq] at hDE
    exact WDiag.ext hDE.1 hDE.2.1 hDE.2.2
  · intro D hD
    exact ⟨trivial, fun p _ ↦ abs_le.1 (hD p).1, fun p _ ↦ (hD p).2⟩

/-- Two wrapped Lagrangians meet in finitely many diagrams. The relation `L > L'` is not needed for
this. Together with `isInter_unique` it says that `T_c^w` and `T_{c'}^w` have finitely many
intersection points if `T_c^w > T_{c'}^w`. -/
theorem isInter_finite (L : Wrapped stop c) (L' : Wrapped stop c') :
    {D | IsInter L L' D}.Finite := by
  obtain ⟨B, hB⟩ := L.exists_bound
  obtain ⟨B', hB'⟩ := L'.exists_bound
  obtain ⟨N, hN⟩ := exists_nat_ge (B + B')
  have hπ : (1 : ℝ) ≤ 2 * π := by linarith [Real.two_le_pi]
  refine (finite_setOf_wDiag_le G N).subset ?_
  rintro D ⟨ρ, r, h⟩ p
  have h1 := abs_le.1 (hB p (ρ p)).1
  have h2 := abs_le.1 (hB' (D.act p) (ρ p)).1
  have h3 := abs_le.1 (hB p (r p)).2
  have h4 := abs_le.1 (hB' (D.act p) (r p)).2
  constructor
  · have h5 : |2 * π * (D.wind p : ℝ)| ≤ N := by
      have := h.base p
      exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)] at h5
    have h6 : |(D.wind p : ℝ)| ≤ N :=
      (le_mul_of_one_le_left (abs_nonneg _) hπ).trans h5
    exact_mod_cast h6
  · have h5 : 2 * π * (D.wt p : ℝ) ≤ N := by
      have := h.fibre p
      linarith
    have h6 : (D.wt p : ℝ) ≤ N := (le_mul_of_one_le_left (Nat.cast_nonneg _) hπ).trans h5
    exact_mod_cast h6

/-- The set of intersection points of `T_c^w > T_{c'}^w`, each with its diagram, is finite. -/
theorem finite_meetsAt {L : Wrapped stop c} {L' : Wrapped stop c'} (hL : Positive L L') :
    {x : WDiag G × (Strand G → ℝ) × (Strand G → ℝ) | MeetsAt L L' x.1 x.2.1 x.2.2}.Finite := by
  refine Set.Finite.of_finite_image (f := Prod.fst) ((isInter_finite L L').subset ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, _, hx⟩
  · rintro ⟨D, ρ, r⟩ hx ⟨E, ρ', r'⟩ hy (rfl : D = E)
    obtain ⟨rfl, rfl⟩ := isInter_unique hL hx hy
    rfl

/-- If there is a strand, no wrapped version is ahead of itself. -/
theorem not_positive_self [Nonempty (Strand G)] (L : Wrapped stop c) : ¬ Positive L L := by
  intro h
  obtain ⟨p⟩ := ‹Nonempty (Strand G)›
  exact lt_irrefl _ (h.base p p rfl 0 0 (by simp))

/-! ### Existence of wrappings -/

/-- A family of strands has common ends: outside `[-R, R]` all arguments are constant. -/
theorem Wrapped.exists_ends (L : Wrapped stop c) :
    ∃ g₀ g₁ h₀ h₁ : Strand G → ℝ, (∀ p, h₁ p ∈ Ioo (stop - 2 * π) stop) ∧
      ∀ᶠ R in atTop, ∀ p, (∀ x ≤ -R, L.g p x = g₀ p ∧ L.h p x = h₀ p) ∧
        ∀ x ≥ R, L.g p x = g₁ p ∧ L.h p x = h₁ p := by
  choose R g₀ g₁ h₀ h₁ hs h h' using L.conical
  refine ⟨g₀, g₁, h₀, h₁, hs, eventually_all.2 fun p ↦ ?_⟩
  filter_upwards [eventually_ge_atTop (R p)] with S hS
  exact ⟨fun x hx ↦ h p x (by linarith), fun x hx ↦ h' p x (by linarith)⟩

/-- There are arbitrarily large real numbers outside a countable set. -/
theorem exists_gt_notMem_of_countable {C : Set ℝ} (hC : C.Countable) (K : ℝ) :
    ∃ M > K, M ∉ C := by
  obtain ⟨M, h, h'⟩ := (hC.dense_compl ℝ).exists_gt K
  exact ⟨M, h', h⟩

theorem deriv_eq_zero_of_const_left {f : ℝ → ℝ} {R a x : ℝ} (h : ∀ x ≤ -R, f x = a)
    (hx : x < -R) : deriv f x = 0 := by
  have : f =ᶠ[𝓝 x] fun _ ↦ a := by
    filter_upwards [Iio_mem_nhds hx] with y hy using h y (le_of_lt hy)
  rw [this.deriv_eq, deriv_const]

theorem deriv_eq_zero_of_const_right {f : ℝ → ℝ} {R a x : ℝ} (h : ∀ x ≥ R, f x = a)
    (hx : R < x) : deriv f x = 0 := by
  have : f =ᶠ[𝓝 x] fun _ ↦ a := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using h y (le_of_lt hy)
  rw [this.deriv_eq, deriv_const]

/-- The argument in `ℂ*_u` of a curve that is ahead of all the curves `L'.h q`: it increases
steeply from a very negative value to a value below the stop. -/
theorem Wrapped.exists_fibre (L' : Wrapped stop c') (N : ℕ) :
    ∃ H : ℝ → ℝ, ContDiff ℝ ∞ H ∧
      (∃ S H₀ H₁, H₁ ∈ Ioo (stop - 2 * π) stop ∧ (∀ x ≤ -S, H x = H₀) ∧ ∀ x ≥ S, H x = H₁) ∧
      (∀ q x, ∀ m : ℤ, H x - L'.h q x = 2 * π * m → deriv (L'.h q) x < deriv H x) ∧
      (∀ q, ∀ᶠ x in atTop, L'.h q x < H x) ∧
      ∀ q, ∀ n ≤ N, ∃ x, H x = L'.h q x - 2 * π * n := by
  have hπ : 0 < 2 * π := by positivity
  obtain ⟨_, _, h₀, h₁, hs, hR⟩ := L'.exists_ends
  obtain ⟨R, hR, hR0⟩ := (hR.and (eventually_gt_atTop 0)).exists
  -- the value near `u = ∞`
  obtain ⟨H₁, hH₁, hH₁'⟩ : ∃ H₁ ∈ Ioo (stop - 2 * π) stop, ∀ q, h₁ q < H₁ := by
    have h1 : ∀ᶠ y in 𝓝[<] stop, y ∈ Ioo (stop - 2 * π) stop := Ioo_mem_nhdsLT (by linarith)
    have h2 : ∀ᶠ y in 𝓝[<] stop, ∀ q, h₁ q < y := eventually_all.2 fun q ↦ by
      filter_upwards [Ioo_mem_nhdsLT (hs q).2] with y hy using hy.1
    exact (h1.and h2).exists
  have hS : -(R + 1) < R + 1 := by linarith
  set σ := step (-(R + 1)) (R + 1) with hσ
  -- bounds for the slopes on `[-R, R]`
  obtain ⟨κ, hκ, hκ'⟩ : ∃ κ, 0 < κ ∧ ∀ x ∈ Icc (-R) R, κ ≤ deriv σ x :=
    isCompact_Icc.exists_forall_le'
      ((contDiff_step _ _).continuous_deriv (by simp)).continuousOn
      fun x hx ↦ deriv_step_pos hS ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨K, hK⟩ : ∃ K, ∀ q, ∀ x ∈ Icc (-R) R, deriv (L'.h q) x ≤ K := by
    have : ∀ q, ∃ K, ∀ x ∈ Icc (-R) R, ‖deriv (L'.h q) x‖ ≤ K := fun q ↦
      isCompact_Icc.exists_bound_of_continuousOn
        ((L'.contDiff_h q).continuous_deriv (by simp)).continuousOn
    choose K hK using this
    obtain ⟨M, hM⟩ := (Set.finite_range K).bddAbove
    exact ⟨M, fun q x hx ↦ (le_abs_self _).trans ((hK q x hx).trans (hM ⟨q, rfl⟩))⟩
  obtain ⟨B, hB⟩ := (Set.finite_range fun q ↦ H₁ - h₀ q + 2 * π * N).bddAbove
  -- the total increase
  obtain ⟨M, hM, hMC⟩ := exists_gt_notMem_of_countable
    (C := range fun x : Strand G × ℤ ↦ H₁ - h₀ x.1 - 2 * π * x.2) (countable_range _)
    (max 0 (max B (K / κ)))
  obtain ⟨hM0, hM'⟩ := max_lt_iff.1 hM
  obtain ⟨hMB, hMK⟩ := max_lt_iff.1 hM'
  rw [div_lt_iff₀ hκ] at hMK
  have hd : ∀ x, deriv (fun x ↦ H₁ - M * (1 - σ x)) x = M * deriv σ x := fun x ↦ by
    have := (((differentiable_step (-(R + 1)) (R + 1) x).hasDerivAt.const_sub 1).const_mul
      M).const_sub H₁
    rw [this.deriv]; ring
  have hl : ∀ x ≤ -(R + 1), H₁ - M * (1 - σ x) = H₁ - M := fun x hx ↦ by
    rw [hσ, step_eq_zero hS hx]; ring
  have hr : ∀ x ≥ R + 1, H₁ - M * (1 - σ x) = H₁ := fun x hx ↦ by
    rw [hσ, step_eq_one hS hx]; ring
  refine ⟨fun x ↦ H₁ - M * (1 - σ x),
    contDiff_const.sub (contDiff_const.mul (contDiff_const.sub (contDiff_step _ _))),
    ⟨R + 1, H₁ - M, H₁, hH₁, hl, hr⟩, ?_, ?_, ?_⟩
  · intro q x m hm
    beta_reduce at hm
    rw [hd]
    rcases le_or_gt x (-(R + 1)) with h | h
    · rw [hl x h, ((hR q).1 x (by linarith)).2] at hm
      exact absurd ⟨(q, m), by simp only; linarith⟩ hMC
    rcases le_or_gt (R + 1) x with h' | h'
    · rw [hr x h', ((hR q).2 x (by linarith)).2] at hm
      have h1 := hH₁' q
      have h2 : 2 * π * (0 : ℤ) < 2 * π * m := by push_cast; linarith
      have h3 : 2 * π * (m : ℝ) < 2 * π * (1 : ℤ) := by
        push_cast; linarith [hH₁.2, (hs q).1]
      have h2' : 0 < m := by exact_mod_cast lt_of_mul_lt_mul_left h2 hπ.le
      have h3' : m < 1 := by exact_mod_cast lt_of_mul_lt_mul_left h3 hπ.le
      omega
    have hpos : 0 < M * deriv σ x := mul_pos hM0 (deriv_step_pos hS ⟨h, h'⟩)
    rcases lt_or_ge x (-R) with h1 | h1
    · rwa [deriv_eq_zero_of_const_left (fun x hx ↦ ((hR q).1 x hx).2) h1]
    rcases lt_or_ge R x with h2 | h2
    · rwa [deriv_eq_zero_of_const_right (fun x hx ↦ ((hR q).2 x hx).2) h2]
    · exact (hK q x ⟨h1, h2⟩).trans_lt
        (hMK.trans_le (mul_le_mul_of_nonneg_left (hκ' x ⟨h1, h2⟩) hM0.le))
  · intro q
    filter_upwards [eventually_ge_atTop (R + 1)] with x hx
    rw [hr x hx, ((hR q).2 x (by linarith)).2]
    exact hH₁' q
  · intro q n hn
    have hc : Continuous fun x ↦ H₁ - M * (1 - σ x) - L'.h q x :=
      (continuous_const.sub (continuous_const.mul
        (continuous_const.sub (contDiff_step _ _).continuous))).sub (L'.contDiff_h q).continuous
    have hB' := hB ⟨q, rfl⟩
    have hn' : 2 * π * (n : ℝ) ≤ 2 * π * N :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hn) hπ.le
    have hn0 : 0 ≤ 2 * π * (n : ℝ) := by positivity
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc hS.le hc.continuousOn
      (show -(2 * π * (n : ℝ)) ∈ Icc _ _ by
        simp only at hB' ⊢
        rw [hl _ le_rfl, hr _ le_rfl, ((hR q).1 _ (by linarith)).2,
          ((hR q).2 _ (by linarith)).2]
        exact ⟨by linarith, by linarith [hH₁' q]⟩)
    exact ⟨x, by simp only at hx; linarith⟩

/-- A function that does not take a value in `2πℤ` keeps this property on a bounded interval when a
small constant is added. -/
theorem eventually_add_ne {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ x, ∀ m : ℤ, f x ≠ 2 * π * m)
    (R : ℝ) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ t, |t| ≤ e → ∀ x ∈ Icc (-R) R, ∀ m : ℤ, f x + t ≠ 2 * π * m := by
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ, 0 < δ ∧ ∀ x ∈ Icc (-R) R, δ ≤ 1 - Real.cos (f x) := by
    refine isCompact_Icc.exists_forall_le' (by fun_prop) fun x _ ↦ ?_
    refine sub_pos.2 (lt_of_le_of_ne (Real.cos_le_one _) fun hc ↦ ?_)
    obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).1 hc
    exact h x m (by linarith)
  filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos hδ)] with e he t ht x hx m hm
  obtain ⟨h1, h2⟩ := lt_min_iff.1 he.2
  have h3 : Real.cos (f x) = Real.cos t := by
    rw [show f x = m * (2 * π) - t by linarith, Real.cos_int_mul_two_pi_sub]
  have h4 := hδ' x hx
  have h5 := Real.one_sub_sq_div_two_le_cos (x := t)
  have h6 : t ^ 2 ≤ e ^ 2 := sq_le_sq' (abs_le.1 ht).1 (abs_le.1 ht).2
  nlinarith [he.1]

/-- A function `φ` that is added to all the arguments `L.g p` at once. It is small where these
arguments vary and at the red points, and it winds around `ℂ*_y` many times near the two ends. The
hypothesis `hL` says that for strands of equal label the curves of `L` and `L'` are disjoint, or
else parallel. -/
theorem Wrapped.exists_base (L : Wrapped stop c) (L' : Wrapped stop c')
    (hL : ∀ p q, p.1 = q.1 → (∀ x, ∀ m : ℤ, L.g p x - L'.g q x ≠ 2 * π * m) ∨
      ∀ x, deriv (L.g p) x = deriv (L'.g q) x) (N : ℕ) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧
      (∃ S φ₀ φ₁, (∀ x ≤ -S, φ x = φ₀) ∧ ∀ x ≥ S, φ x = φ₁) ∧
      (∀ p r, G.redLab r = p.1 → SameSide (L.g p (G.redRad r) + φ (G.redRad r) - G.redAng r)
        (c.ang p - G.redAng r)) ∧
      (∀ p q, p.1 = q.1 → ∀ x, ∀ m : ℤ, L.g p x + φ x - L'.g q x = 2 * π * m →
        deriv (L'.g q) x < deriv (L.g p) x + deriv φ x) ∧
      ∀ p q, ∀ n : ℤ, |n| ≤ N → ∃ x, L.g p x + φ x = L'.g q x + 2 * π * n := by
  have hπ : 0 < 2 * π := by positivity
  obtain ⟨a₀, a₁, _, _, _, ha⟩ := L.exists_ends
  obtain ⟨b₀, b₁, _, _, _, hb⟩ := L'.exists_ends
  have hred : ∀ᶠ R in atTop, ∀ r, |G.redRad r| ≤ R :=
    eventually_all.2 fun r ↦ eventually_ge_atTop _
  obtain ⟨R, ⟨⟨ha, hb⟩, hred⟩, hR0⟩ :=
    (((ha.and hb).and hred).and (eventually_gt_atTop 0)).exists
  -- the size of `φ` on `[-R, R]`
  obtain ⟨e, ⟨he1, he2⟩, he0⟩ : ∃ e : ℝ, ((∀ p r, G.redLab r = p.1 → ∀ t, |t| ≤ e →
      SameSide (L.g p (G.redRad r) - G.redAng r + t) (c.ang p - G.redAng r)) ∧
      ∀ p q, (∀ x, ∀ m : ℤ, L.g p x - L'.g q x ≠ 2 * π * m) →
        ∀ t, |t| ≤ e → ∀ x ∈ Icc (-R) R, ∀ m : ℤ, L.g p x - L'.g q x + t ≠ 2 * π * m) ∧
      0 < e := by
    refine Eventually.exists (f := 𝓝[>] (0 : ℝ)) (.and (.and ?_ ?_) self_mem_nhdsWithin)
    · refine eventually_all.2 fun p ↦ eventually_all.2 fun r ↦ ?_
      by_cases h : G.redLab r = p.1
      · filter_upwards [(L.avoids_red p r h).eventually_add] with e he _ using he
      · exact .of_forall fun _ h' ↦ absurd h' h
    · refine eventually_all.2 fun p ↦ eventually_all.2 fun q ↦ ?_
      by_cases h : ∀ x, ∀ m : ℤ, L.g p x - L'.g q x ≠ 2 * π * m
      · filter_upwards [eventually_add_ne
          ((L.contDiff_g p).continuous.sub (L'.contDiff_g q).continuous) h R] with e he _ using he
      · exact .of_forall fun _ h' ↦ absurd h' h
  -- the size of `φ` near the ends
  obtain ⟨B, hB⟩ := (Set.finite_range fun x : Strand G × Strand G ↦
    max |a₀ x.1 - b₀ x.2| |a₁ x.1 - b₁ x.2| + 2 * π * N).bddAbove
  obtain ⟨M, hM, hMC⟩ := exists_gt_notMem_of_countable
    (C := (range fun x : (Strand G × Strand G) × ℤ ↦ a₀ x.1.1 - b₀ x.1.2 - e - 2 * π * x.2) ∪
      range fun x : (Strand G × Strand G) × ℤ ↦ 2 * π * x.2 - (a₁ x.1.1 - b₁ x.1.2 + e))
    ((countable_range _).union (countable_range _)) (max 0 B)
  obtain ⟨hM0, hMB⟩ := max_lt_iff.1 hM
  have h0 : -(R + 1) < R + 1 := by linarith
  have h1 : -(R + 1) < -R := by linarith
  have h2 : R < R + 1 := by linarith
  set φ : ℝ → ℝ := fun x ↦ e * (2 * step (-(R + 1)) (R + 1) x - 1) +
    M * (step (-(R + 1)) (-R) x + step R (R + 1) x - 1) with hφ
  have hd : ∀ x, deriv φ x = e * (2 * deriv (step (-(R + 1)) (R + 1)) x) +
      M * (deriv (step (-(R + 1)) (-R)) x + deriv (step R (R + 1)) x) := fun x ↦ by
    have hs := fun u v ↦ (differentiable_step u v x).hasDerivAt
    exact ((((hs _ _).const_mul 2).sub_const 1).const_mul e |>.add
      ((((hs _ _).add (hs _ _)).sub_const 1).const_mul M)).deriv
  have hl : ∀ x ≤ -(R + 1), φ x = -e - M := fun x hx ↦ by
    simp only [hφ]
    rw [step_eq_zero h0 hx, step_eq_zero h1 hx, step_eq_zero h2 (by linarith)]; ring
  have hr : ∀ x ≥ R + 1, φ x = e + M := fun x hx ↦ by
    simp only [hφ]
    rw [step_eq_one h0 hx, step_eq_one h1 (by linarith), step_eq_one h2 hx]; ring
  have hm : ∀ x ∈ Icc (-R) R, |φ x| ≤ e := fun x hx ↦ by
    simp only [hφ]
    rw [step_eq_one h1 hx.1, step_eq_zero h2 hx.2]
    have h3 := step_nonneg (-(R + 1)) (R + 1) x
    have h4 := step_le_one (-(R + 1)) (R + 1) x
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have hpos : ∀ x ∈ Ioo (-(R + 1)) (R + 1), 0 < deriv φ x := fun x hx ↦ by
    rw [hd]
    have h3 := deriv_step_pos h0 hx
    have h4 := deriv_step_nonneg h1 x
    have h5 := deriv_step_nonneg h2 x
    positivity
  have hφc : ContDiff ℝ ∞ φ :=
    (contDiff_const.mul ((contDiff_const.mul (contDiff_step _ _)).sub contDiff_const)).add
      (contDiff_const.mul (((contDiff_step _ _).add (contDiff_step _ _)).sub contDiff_const))
  refine ⟨φ, hφc, ⟨R + 1, -e - M, e + M, hl, hr⟩, ?_, ?_, ?_⟩
  · intro p r hpr
    have := he1 p r hpr (φ (G.redRad r)) (hm _ (abs_le.1 (hred r)))
    rwa [show L.g p (G.redRad r) + φ (G.redRad r) - G.redAng r =
      L.g p (G.redRad r) - G.redAng r + φ (G.redRad r) by ring]
  · intro p q hpq x m hx
    rcases le_or_gt x (-(R + 1)) with h | h
    · rw [hl x h, ((ha p).1 x (by linarith)).1, ((hb q).1 x (by linarith)).1] at hx
      exact absurd (.inl ⟨((p, q), m), by simp only; linarith⟩) hMC
    rcases le_or_gt (R + 1) x with h' | h'
    · rw [hr x h', ((ha p).2 x (by linarith)).1, ((hb q).2 x (by linarith)).1] at hx
      exact absurd (.inr ⟨((p, q), m), by simp only; linarith⟩) hMC
    have hp := hpos x ⟨h, h'⟩
    rcases lt_or_ge x (-R) with h3 | h3
    · rw [deriv_eq_zero_of_const_left (fun x hx ↦ ((ha p).1 x hx).1) h3,
        deriv_eq_zero_of_const_left (fun x hx ↦ ((hb q).1 x hx).1) h3]
      linarith
    rcases lt_or_ge R x with h4 | h4
    · rw [deriv_eq_zero_of_const_right (fun x hx ↦ ((ha p).2 x hx).1) h4,
        deriv_eq_zero_of_const_right (fun x hx ↦ ((hb q).2 x hx).1) h4]
      linarith
    rcases hL p q hpq with h5 | h5
    · exact absurd (by linarith) (he2 p q h5 (φ x) (hm x ⟨h3, h4⟩) x ⟨h3, h4⟩ m)
    · rw [h5 x]
      linarith
  · intro p q n hn
    have hc : Continuous fun x ↦ L.g p x + φ x - L'.g q x :=
      ((L.contDiff_g p).continuous.add hφc.continuous).sub (L'.contDiff_g q).continuous
    have hB' : max |a₀ p - b₀ q| |a₁ p - b₁ q| + 2 * π * N ≤ B := hB ⟨(p, q), rfl⟩
    have h3 := abs_le.1 (le_max_left |a₀ p - b₀ q| |a₁ p - b₁ q|)
    have h4 := abs_le.1 (le_max_right |a₀ p - b₀ q| |a₁ p - b₁ q|)
    have h5 : |(n : ℝ)| ≤ N := by exact_mod_cast hn
    have h6 := mul_le_mul_of_nonneg_left (abs_le.1 h5).1 hπ.le
    have h7 := mul_le_mul_of_nonneg_left (abs_le.1 h5).2 hπ.le
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc h0.le hc.continuousOn
      (show 2 * π * (n : ℝ) ∈ Icc _ _ by
        rw [hl _ le_rfl, hr _ le_rfl, ((ha p).1 _ (by linarith)).1,
          ((hb q).1 _ (by linarith)).1, ((ha p).2 _ (by linarith)).1,
          ((hb q).2 _ (by linarith)).1]
        exact ⟨by linarith, by linarith⟩)
    exact ⟨x, by beta_reduce at hx; linarith⟩

/-- The common construction of the existence theorems below. Under the hypothesis `hL` of
`Wrapped.exists_base` a further wrapping of `L` is ahead of `L'`, and it meets `L'` in all diagrams
whose winding numbers and weights are at most `N`. -/
theorem Wrapped.exists_positive_of (L : Wrapped stop c) (L' : Wrapped stop c')
    (hL : ∀ p q, p.1 = q.1 → (∀ x, ∀ m : ℤ, L.g p x - L'.g q x ≠ 2 * π * m) ∨
      ∀ x, deriv (L.g p) x = deriv (L'.g q) x) (N : ℕ) :
    ∃ L₁ : Wrapped stop c, Positive L₁ L' ∧
      ∀ D : WDiag G, (∀ p, |D.wind p| ≤ N ∧ D.wt p ≤ N) → IsInter L₁ L' D := by
  obtain ⟨φ, hφ, ⟨S, φ₀, φ₁, hφ₀, hφ₁⟩, hred, hpos, hφN⟩ := L.exists_base L' hL N
  obtain ⟨H, hH, ⟨T, H₀, H₁, hs, hH₀, hH₁⟩, hpos', hend, hHN⟩ := L'.exists_fibre N
  refine ⟨
    { g := fun p x ↦ L.g p x + φ x
      h := fun _ ↦ H
      contDiff_g := fun p ↦ (L.contDiff_g p).add hφ
      contDiff_h := fun _ ↦ hH
      conical := fun p ↦ ?_
      avoids_strand := fun p q hpq hl x ↦ by
        rw [add_sub_add_right_eq_sub]
        exact L.avoids_strand p q hpq hl x
      avoids_red := hred }, ⟨?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨R, a₀, a₁, _, _, _, h, h'⟩ := L.conical p
    refine ⟨max R (max S T), a₀ + φ₀, a₁ + φ₁, H₀, H₁, hs, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have h1 := le_max_left R (max S T)
      have h2 := (le_max_left S T).trans (le_max_right R _)
      have h3 := (le_max_right S T).trans (le_max_right R _)
      exact ⟨by rw [(h x (by linarith)).1, hφ₀ x (by linarith)], hH₀ x (by linarith)⟩
    · obtain ⟨h1, h2⟩ := max_le_iff.1 hx
      obtain ⟨h3, h4⟩ := max_le_iff.1 h2
      exact ⟨by rw [(h' x h1).1, hφ₁ x h3], hH₁ x h4⟩
  · intro p q hpq x m hx
    have : deriv (fun x ↦ L.g p x + φ x) x = deriv (L.g p) x + deriv φ x :=
      deriv_fun_add (L.differentiable_g p x) (hφ.differentiable (by simp) x)
    exact (hpos p q hpq x m hx).trans_eq this.symm
  · exact fun _ q _ x m hx ↦ hpos' q x m hx
  · exact fun _ q _ ↦ hend q
  · intro D hD
    choose ρ hρ using fun p ↦ hφN p (D.act p) (D.wind p) (hD p).1
    choose r hr using fun p ↦ hHN (D.act p) (D.wt p) (hD p).2
    exact ⟨ρ, r, hρ, hr⟩

/-- Every wrapped version `L'` of `T_c` has a further wrapping `L` with `L > L'` that meets `L'` in
all diagrams whose winding numbers and weights are at most `N`, for every quiver and every
dimension vector. For `N = 0` the identity diagram with weights `0` is among them. -/
theorem exists_positive (L' : Wrapped stop c) (N : ℕ) :
    ∃ L : Wrapped stop c, Positive L L' ∧
      ∀ D : WDiag G, (∀ p, |D.wind p| ≤ N ∧ D.wt p ≤ N) → IsInter L L' D := by
  refine L'.exists_positive_of L' (fun p q hpq ↦ ?_) N
  by_cases h : p = q
  · exact .inr fun x ↦ by rw [h]
  · exact .inl fun x ↦ (L'.avoids_strand p q h (.inl hpq) x).1

/-- For one strand and no red points the curves in `ℂ*_y` are not constrained, and the wrapped
version `L` of `T_c` can be chosen for a given wrapped version `L'` of another Lagrangian
`T_{c'}`. -/
theorem exists_positive_of_subsingleton [Subsingleton (Strand G)] [IsEmpty G.Red] (c : Config G)
    (L' : Wrapped stop c') (N : ℕ) :
    ∃ L : Wrapped stop c, Positive L L' ∧
      ∀ D : WDiag G, (∀ p, |D.wind p| ≤ N ∧ D.wt p ≤ N) → IsInter L L' D :=
  Wrapped.exists_positive_of
    { g := L'.g
      h := L'.h
      contDiff_g := L'.contDiff_g
      contDiff_h := L'.contDiff_h
      conical := L'.conical
      avoids_strand := fun p q h ↦ absurd (Subsingleton.elim p q) h
      avoids_red := fun _ r ↦ isEmptyElim r } L'
    (fun p q _ ↦ .inr fun x ↦ by rw [Subsingleton.elim p q]) N

/-- Any two configurations have wrapped versions `L > L'` that meet in all diagrams whose winding
numbers and weights are at most `N`. Here `L'` is `T_{c'}` itself. -/
theorem exists_positive_straight (h : stop ∈ Ioo 0 (2 * π)) (c c' : Config G) (N : ℕ) :
    ∃ L : Wrapped stop c, Positive L (Wrapped.straight h c') ∧
      ∀ D : WDiag G, (∀ p, |D.wind p| ≤ N ∧ D.wt p ≤ N) →
        IsInter L (Wrapped.straight h c') D :=
  (Wrapped.straight h c).exists_positive_of _
    (fun _ _ _ ↦ .inr fun _ ↦ by simp [Wrapped.straight]) N

/-- **Proposition 5.10**, second sentence: every weighted taut strand diagram is realized by an
intersection point for some wrapping. -/
theorem exists_isInter (h : stop ∈ Ioo 0 (2 * π)) (c c' : Config G) (D : WDiag G) :
    ∃ (L : Wrapped stop c) (L' : Wrapped stop c'), Positive L L' ∧ IsInter L L' D := by
  obtain ⟨N, hN⟩ := (Set.finite_range fun p ↦ max (D.wind p).natAbs (D.wt p)).bddAbove
  obtain ⟨L, hL, hD⟩ := exists_positive_straight h c c' N
  refine ⟨L, _, hL, hD D fun p ↦ ?_⟩
  obtain ⟨h1, h2⟩ := max_le_iff.1 (hN ⟨p, rfl⟩)
  exact ⟨by rw [Int.abs_eq_natAbs]; exact_mod_cast h1, h2⟩

end Coulomb

end
