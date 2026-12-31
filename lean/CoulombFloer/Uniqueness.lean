/-
Copyright (c) 2026 Will Cook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Cook
-/
module

public import CoulombFloer.CornerGrowth
public import CoulombFloer.Intersections
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Tactic

/-!
# Uniqueness of triangles in `ℂ*` with given zeros

Lemma 5.3 of the paper: for `T₁ > T₂ > T₃` in `ℂ*`, two intersection points `p₁₂` and `p₂₃` have one
output `p₁₃`, and one holomorphic triangle realizes it. This file proves that there is at most one
triangle and at most one output, and it proves the same for triangles that pass through `0` when
the zeros and their orders are prescribed. The existence of a triangle is not proved here.

Let `f₁`, `f₂` be two triangles with the same zeros and the same corners `p₁₂`, `p₂₃`. The quotient
has a logarithm `v` that is continuous on the closed disk. On each side of the triangle `v` is
`(ρ₁ - ρ₂) + i (h ρ₁ - h ρ₂)`, where `ρ₁`, `ρ₂` are the logarithms of the absolute values and `h` is
the argument along the curve. So `v` is `0` at each point of the circle where its real part is `0`,
and by the open mapping theorem either `v = 0` or the real part has no zero in the open disk. In the
second case the slopes of the curves at the corner `p₁₃` and the Phragmén-Lindelöf principle bound
`|v|` from below near that corner, but `v` is `0` there.

## Main statements

* `Coulomb.unique_of_zeros`: a triangle in `ℂ` with sides on three curves in `ℂ*` is determined by
  its zeros and by the corners `p₁₂`, `p₂₃`.
* `Coulomb.unique_of_ne_zero`: the case without zeros, which is the uniqueness in Lemma 5.3.
* `Coulomb.Positive.unique_fibre`, `Coulomb.Positive.unique_base`: the same for the factors in
  `ℂ*_u` and in `ℂ*_y` of wrapped Lagrangians.
-/

@[expose] public noncomputable section

open Complex Filter Set Topology
open scoped ComplexConjugate Real

namespace Coulomb

/-! ### A function that vanishes where its real part does -/

/-- Let `v` be holomorphic in the disk and zero at each point of the circle where its real part is
zero. Then `v` is constant, or its real part has no zero in the open disk. -/
theorem const_or_re_ne_zero {v : ℂ → ℂ} (hv : DiffContOnCl ℂ v 𝔻)
    (h : ∀ z ∈ Metric.sphere (0 : ℂ) 1, (v z).re = 0 → v z = 0) :
    (∃ c, ∀ z ∈ 𝔻, v z = c) ∨ ∀ z ∈ 𝔻, (v z).re ≠ 0 := by
  refine ((hv.differentiableOn.analyticOnNhd isOpen_𝔻).is_constant_or_isOpen
    (convex_ball (0 : ℂ) 1).isPreconnected).imp_right fun hopen z₀ hz₀ hre ↦ ?_
  have hc : ContinuousOn v 𝔻c := closure_𝔻 ▸ hv.continuousOn
  -- a point of the open disk does not maximize `|im v|` among the zeros of `re v`
  have hstep : ∀ z ∈ 𝔻, (v z).re = 0 → ∃ z' ∈ 𝔻, (v z').re = 0 ∧ |(v z).im| < |(v z').im| := by
    intro z hz hz0
    have hn := (hopen 𝔻 Subset.rfl isOpen_𝔻).mem_nhds (mem_image_of_mem v hz)
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hn
    have hmem : ∀ s : ℝ, |s| < ε → ∃ z' ∈ 𝔻, v z' = v z + s * I := by
      intro s hs
      refine hb ?_
      simpa [Metric.mem_ball, dist_eq_norm] using hs
    rcases le_total 0 (v z).im with him | him
    · obtain ⟨z', hz', e⟩ := hmem (ε / 2) (by rw [abs_of_pos (by linarith)]; linarith)
      refine ⟨z', hz', by simp [e, hz0], ?_⟩
      have : (v z').im = (v z).im + ε / 2 := by simp [e]
      rw [this, abs_of_nonneg him, abs_of_nonneg (by linarith)]
      linarith
    · obtain ⟨z', hz', e⟩ := hmem (-(ε / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
      refine ⟨z', hz', by simp [e, hz0], ?_⟩
      have : (v z').im = (v z).im + -(ε / 2) := by simp [e]
      rw [this, abs_of_nonpos him, abs_of_nonpos (by linarith)]
      linarith
  have hS : IsCompact (𝔻c ∩ (fun z ↦ (v z).re) ⁻¹' {0}) :=
    (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      ((continuous_re.comp_continuousOn hc).preimage_isClosed_of_isClosed
        Metric.isClosed_closedBall isClosed_singleton) inter_subset_left
  obtain ⟨z₁, ⟨hz₁, hz₁0⟩, hmax⟩ := hS.exists_isMaxOn ⟨z₀, 𝔻_subset_𝔻c hz₀, hre⟩
    ((continuous_abs.comp continuous_im).comp_continuousOn (hc.mono inter_subset_left))
  by_cases hz₁' : z₁ ∈ 𝔻
  · obtain ⟨z', hz', h0, hlt⟩ := hstep z₁ hz₁' hz₁0
    exact absurd (hmax ⟨𝔻_subset_𝔻c hz', h0⟩) (not_le.2 hlt)
  · obtain ⟨z', hz', h0, hlt⟩ := hstep z₀ hz₀ hre
    have hsph : z₁ ∈ Metric.sphere (0 : ℂ) 1 := by
      have h1 : ‖z₁‖ ≤ 1 := by simpa [𝔻c] using hz₁
      have h2 : 1 ≤ ‖z₁‖ := by simpa [𝔻] using hz₁'
      simpa using le_antisymm h1 h2
    have hle : |(v z').im| ≤ |(v z₁).im| := hmax ⟨𝔻_subset_𝔻c hz', h0⟩
    rw [h z₁ hsph hz₁0] at hle
    simp only [zero_im, abs_zero] at hle
    linarith [abs_nonneg (v z₀).im]

/-- The map `x ↦ (1 - x) / (1 + x)` from the right half-plane to the disk. -/
def cayley (x : ℂ) : ℂ := (1 - x) / (1 + x)

theorem one_add_ne_zero_of_re {x : ℂ} (hx : 0 ≤ x.re) : 1 + x ≠ 0 := by
  intro h
  have := congrArg re h
  simp only [add_re, one_re, zero_re] at this
  linarith

theorem norm_cayley_le {x : ℂ} (hx : 0 ≤ x.re) : ‖cayley x‖ ≤ 1 := by
  rw [cayley, norm_div, div_le_one (norm_pos_iff.2 (one_add_ne_zero_of_re hx)),
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
    normSq_apply, normSq_apply]
  simp only [sub_re, sub_im, add_re, add_im, one_re, one_im]
  nlinarith

theorem norm_cayley_lt {x : ℂ} (hx : 0 < x.re) : ‖cayley x‖ < 1 := by
  rw [cayley, norm_div, div_lt_one (norm_pos_iff.2 (one_add_ne_zero_of_re hx.le)),
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
    normSq_apply, normSq_apply]
  simp only [sub_re, sub_im, add_re, add_im, one_re, one_im]
  nlinarith

theorem cayley_mul_I (τ : ℝ) :
    cayley (τ * I) = ((1 - τ ^ 2) / (1 + τ ^ 2) : ℝ) + ((-(2 * τ) / (1 + τ ^ 2) : ℝ) : ℂ) * I := by
  have h1 : (1 : ℂ) + τ * I ≠ 0 := one_add_ne_zero_of_re (by simp)
  have h2 : (1 : ℂ) + (τ : ℂ) ^ 2 ≠ 0 := by
    have : (1 : ℝ) + τ ^ 2 ≠ 0 := by positivity
    exact_mod_cast this
  rw [cayley, div_eq_iff h1]
  push_cast
  field_simp
  linear_combination (2 * (τ : ℂ) ^ 2) * I_sq

theorem im_cayley_mul_I (τ : ℝ) : (cayley (τ * I)).im = -(2 * τ) / (1 + τ ^ 2) := by
  rw [cayley_mul_I]; simp only [add_im, ofReal_im, im_ofReal_mul, I_im]; ring

theorem cayley_mul_I_mem_sphere (τ : ℝ) : cayley (τ * I) ∈ Metric.sphere (0 : ℂ) 1 := by
  have h : ‖(1 : ℂ) - τ * I‖ = ‖(1 : ℂ) + τ * I‖ := by
    rw [← norm_conj]; simp
  rw [mem_sphere_zero_iff_norm, cayley, norm_div, h,
    div_self (norm_ne_zero_iff.2 (one_add_ne_zero_of_re (by simp)))]

/-- Let `v` be holomorphic with positive real part. If the argument of `v` jumps upwards at the
point `1` of the circle, then `v 1 ≠ 0`. -/
theorem false_of_re_pos {v : ℂ → ℂ} (hv : DiffContOnCl ℂ v 𝔻) (hpos : ∀ z ∈ 𝔻, 0 < (v z).re)
    (h1 : v 1 = 0) {m : ℝ}
    (hup : ∀ᶠ z in 𝓝 (1 : ℂ), z ∈ Metric.sphere (0 : ℂ) 1 → 0 < z.im → m * (v z).re ≤ (v z).im)
    (hdown : ∀ᶠ z in 𝓝 (1 : ℂ), z ∈ Metric.sphere (0 : ℂ) 1 → z.im < 0 →
      (v z).im ≤ m * (v z).re) : False := by
  have hnn : ∀ z ∈ 𝔻c, 0 ≤ (v z).re := by
    intro z hz
    rw [← closure_𝔻] at hz
    exact le_on_closure (f := fun _ ↦ (0 : ℝ)) (g := fun z ↦ (v z).re) (fun z hz ↦ (hpos z hz).le)
      continuousOn_const (continuous_re.comp_continuousOn hv.continuousOn) hz
  have hcl : closure {x : ℂ | 0 < x.re} = {x | 0 ≤ x.re} := closure_setOfPred_lt_re 0
  have hmaps : MapsTo cayley {x | 0 < x.re} 𝔻 := fun x hx ↦ by
    simpa [𝔻] using norm_cayley_lt hx
  have hcay : DiffContOnCl ℂ cayley {x | 0 < x.re} := by
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · exact (DifferentiableAt.div (by fun_prop) (by fun_prop)
        (one_add_ne_zero_of_re (le_of_lt hx))).differentiableWithinAt
    · rw [hcl]
      exact ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ one_add_ne_zero_of_re hx
  have him : ∀ z, ((1 - m * I) * v z).im = (v z).im - m * (v z).re := by
    intro z; simp [mul_im]; ring
  have hre : ∀ z, ((1 - m * I) * v z).re = (v z).re + m * (v z).im := by
    intro z; simp [mul_re]
  have hlim : Tendsto (fun τ : ℝ ↦ cayley (τ * I)) (𝓝 0) (𝓝 1) := by
    have : ContinuousAt (fun τ : ℝ ↦ cayley (τ * I)) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
    simpa [ContinuousAt, cayley] using this
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hlim.eventually (hup.and hdown))
  have key := eq_zero_of_sector (w := fun x ↦ (1 - m * I) * v (cayley x)) (m := m) hδ
    ((hv.comp hcay hmaps).const_smul (1 - m * I)) ?_ ?_ ?_ (by simp [cayley, h1])
    (x₀ := 1) one_pos
  · have h0 : cayley ((1 : ℝ) : ℂ) = 0 := by simp [cayley]
    have hr := congrArg re key
    have hi := congrArg im key
    simp only [h0, hre, him, zero_re, zero_im] at hr hi
    have h2 := hpos 0 (by simp [𝔻])
    have h3 : (v 0).re * (1 + m ^ 2) = 0 := by linear_combination hr - m * hi
    have h4 : 0 < (v 0).re * (1 + m ^ 2) := by positivity
    exact h4.ne' h3
  · intro x hx
    simp only [hre, him]
    have := hnn (cayley x) (by simpa [𝔻c] using norm_cayley_le hx)
    nlinarith [mul_nonneg (sq_nonneg m) this]
  · intro τ hτ hτδ
    have e : -((τ : ℂ) * I) = ((-τ : ℝ) : ℂ) * I := by push_cast; ring
    have h := (hball (y := -τ) (by simpa [abs_of_pos hτ] using hτδ)).1
      (cayley_mul_I_mem_sphere _) (by rw [im_cayley_mul_I]; apply div_pos <;> nlinarith)
    simp only [him, e]
    linarith
  · intro τ hτ hτδ
    have h := (hball (y := τ) (by simpa [abs_of_pos hτ] using hτδ)).2
      (cayley_mul_I_mem_sphere _) (by
        rw [im_cayley_mul_I]; exact div_neg_of_neg_of_pos (by linarith) (by positivity))
    simp only [him]
    linarith

/-- The boundary conditions of `false_of_re_pos`, in a form that does not change when `v` is
replaced by `-v`, force `v = 0`. -/
theorem eq_zero_of_boundary {v : ℂ → ℂ} (hv : DiffContOnCl ℂ v 𝔻) (h1 : v 1 = 0)
    (h : ∀ z ∈ Metric.sphere (0 : ℂ) 1, (v z).re = 0 → v z = 0) {m : ℝ}
    (hup : ∀ᶠ z in 𝓝 (1 : ℂ), z ∈ Metric.sphere (0 : ℂ) 1 → 0 < z.im →
      0 ≤ ((v z).im - m * (v z).re) * (v z).re)
    (hdown : ∀ᶠ z in 𝓝 (1 : ℂ), z ∈ Metric.sphere (0 : ℂ) 1 → z.im < 0 →
      ((v z).im - m * (v z).re) * (v z).re ≤ 0) : ∀ z ∈ 𝔻c, v z = 0 := by
  have hcv : ContinuousOn v 𝔻c := closure_𝔻 ▸ hv.continuousOn
  -- the case of a positive real part, for `v` and for `-v`
  have hcase : ∀ u : ℂ → ℂ, DiffContOnCl ℂ u 𝔻 → (∀ z ∈ 𝔻, 0 < (u z).re) → u 1 = 0 →
      (∀ z ∈ Metric.sphere (0 : ℂ) 1, (u z).re = 0 → u z = 0) →
      (∀ᶠ z in 𝓝 (1 : ℂ), z ∈ Metric.sphere (0 : ℂ) 1 → 0 < z.im →
        0 ≤ ((u z).im - m * (u z).re) * (u z).re) →
      (∀ᶠ z in 𝓝 (1 : ℂ), z ∈ Metric.sphere (0 : ℂ) 1 → z.im < 0 →
        ((u z).im - m * (u z).re) * (u z).re ≤ 0) → False := by
    intro u hu hpos hu1 hz hup hdown
    have hnn : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 ≤ (u z).re := by
      intro z hz
      have hz' : z ∈ closure 𝔻 := closure_𝔻 ▸ Metric.sphere_subset_closedBall hz
      exact le_on_closure (f := fun _ ↦ (0 : ℝ)) (g := fun z ↦ (u z).re)
        (fun z hz ↦ (hpos z hz).le)
        continuousOn_const (continuous_re.comp_continuousOn hu.continuousOn) hz'
    refine false_of_re_pos hu hpos hu1 (m := m) ?_ ?_
    · filter_upwards [hup] with z hzu hzs hzi
      rcases (hnn z hzs).eq_or_lt with h0 | h0
      · simp [hz z hzs h0.symm]
      · linarith [nonneg_of_mul_nonneg_left (hzu hzs hzi) h0]
    · filter_upwards [hdown] with z hzu hzs hzi
      rcases (hnn z hzs).eq_or_lt with h0 | h0
      · simp [hz z hzs h0.symm]
      · have := hzu hzs hzi
        by_contra! hcon
        nlinarith
  rcases const_or_re_ne_zero hv h with ⟨c, hc⟩ | hne
  · have he : EqOn v (fun _ ↦ c) 𝔻c :=
      EqOn.of_subset_closure (s := 𝔻) hc hcv continuousOn_const 𝔻_subset_𝔻c closure_𝔻.ge
    have hc0 : c = 0 := by rw [← h1]; exact (he (by simp [𝔻c])).symm
    exact fun z hz ↦ (he hz).trans hc0
  · exfalso
    have hsign : (∀ z ∈ 𝔻, 0 < (v z).re) ∨ ∀ z ∈ 𝔻, (v z).re < 0 := by
      by_contra! hcon
      obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := hcon
      obtain ⟨z, hz, hz'⟩ := (convex_ball (0 : ℂ) 1).isPreconnected.intermediate_value ha hb
        (continuous_re.comp_continuousOn (hcv.mono 𝔻_subset_𝔻c)) ⟨ha', hb'⟩
      exact hne z hz hz'
    rcases hsign with hs | hs
    · exact hcase v hv hs h1 h hup hdown
    · refine hcase (fun z ↦ -v z) hv.neg (fun z hz ↦ by simpa using hs z hz) (by simp [h1])
        (fun z hz hz' ↦ by simpa using h z hz (by simpa using hz')) ?_ ?_
      · filter_upwards [hup] with z h h' h''
        have := h h' h''
        simp only [neg_re, neg_im]
        linarith
      · filter_upwards [hdown] with z h h' h''
        have := h h' h''
        simp only [neg_re, neg_im]
        linarith

/-! ### Curves in `ℂ*` -/

/-- The curve `{exp (ρ + i h ρ)}` in `ℂ*`: a section of `log|·|` with the argument `h`. -/
def argCurve (h : ℝ → ℝ) : Set ℂ := range fun ρ : ℝ ↦ exp (ρ + h ρ * I)

theorem eq_exp_of_mem_argCurve {h : ℝ → ℝ} {u : ℂ} (hu : u ∈ argCurve h) :
    u = exp ((Real.log ‖u‖ : ℝ) + (h (Real.log ‖u‖) : ℝ) * I) := by
  obtain ⟨ρ, rfl⟩ := hu
  simp [norm_exp]

theorem ne_zero_of_mem_argCurve {h : ℝ → ℝ} {u : ℂ} (hu : u ∈ argCurve h) : u ≠ 0 := by
  obtain ⟨ρ, rfl⟩ := hu
  exact exp_ne_zero _

/-- On one side of a triangle the logarithm `v` of the quotient is
`(ρ₁ - ρ₂) + i (h ρ₁ - h ρ₂)`. -/
theorem log_quotient_eq {h : ℝ → ℝ} (hh : Continuous h) {S : Set ℂ} (hS : IsPreconnected S)
    {f₁ f₂ v : ℂ → ℂ} (hf₁ : ContinuousOn f₁ S) (hf₂ : ContinuousOn f₂ S) (hv : ContinuousOn v S)
    (he : ∀ z ∈ S, f₁ z = exp (v z) * f₂ z) (h₁ : ∀ z ∈ S, f₁ z ∈ argCurve h)
    (h₂ : ∀ z ∈ S, f₂ z ∈ argCurve h) {a : ℂ} (ha : a ∈ S) (hfa : f₁ a = f₂ a) (hva : v a = 0) :
    ∀ z ∈ S, (v z).re = Real.log ‖f₁ z‖ - Real.log ‖f₂ z‖ ∧
      (v z).im = h (Real.log ‖f₁ z‖) - h (Real.log ‖f₂ z‖) := by
  have hl₁ : ContinuousOn (fun z ↦ Real.log ‖f₁ z‖) S :=
    hf₁.norm.log fun z hz ↦ norm_ne_zero_iff.2 (ne_zero_of_mem_argCurve (h₁ z hz))
  have hl₂ : ContinuousOn (fun z ↦ Real.log ‖f₂ z‖) S :=
    hf₂.norm.log fun z hz ↦ norm_ne_zero_iff.2 (ne_zero_of_mem_argCurve (h₂ z hz))
  have hn : ∀ z ∈ S, (v z).re = Real.log ‖f₁ z‖ - Real.log ‖f₂ z‖ ∧ ∃ n : ℤ,
      (v z).im - (h (Real.log ‖f₁ z‖) - h (Real.log ‖f₂ z‖)) = 2 * π * n := by
    intro z hz
    have e : exp ((Real.log ‖f₁ z‖ : ℝ) + (h (Real.log ‖f₁ z‖) : ℝ) * I) =
        exp (((v z).re + Real.log ‖f₂ z‖ : ℝ) + ((v z).im + h (Real.log ‖f₂ z‖) : ℝ) * I) := by
      calc _ = f₁ z := (eq_exp_of_mem_argCurve (h₁ z hz)).symm
        _ = exp (v z) * f₂ z := he z hz
        _ = exp ((v z).re + (v z).im * I) *
            exp ((Real.log ‖f₂ z‖ : ℝ) + (h (Real.log ‖f₂ z‖) : ℝ) * I) := by
          rw [re_add_im, ← eq_exp_of_mem_argCurve (h₂ z hz)]
        _ = _ := by rw [← exp_add]; congr 1; push_cast; ring
    obtain ⟨h1, n, hn⟩ := exp_add_mul_I_inj e
    exact ⟨by linarith, -n, by push_cast; linarith⟩
  have hdisc : IsDiscrete (range ((↑) : ℤ → ℝ)) :=
    Int.isClosedEmbedding_coe_real.isInducing.isDiscrete_range
  intro z hz
  refine ⟨(hn z hz).1, ?_⟩
  have hc := hS.constant_of_mapsTo hdisc
    (f := fun z ↦ ((v z).im - (h (Real.log ‖f₁ z‖) - h (Real.log ‖f₂ z‖))) / (2 * π))
    (((continuous_im.comp_continuousOn hv).sub
      ((hh.comp_continuousOn hl₁).sub (hh.comp_continuousOn hl₂))).div_const _)
    (fun z hz ↦ by
      obtain ⟨-, n, hn⟩ := hn z hz
      refine ⟨n, ?_⟩
      simp only [hn]
      field_simp) hz ha
  simp only [hfa, hva, sub_self, zero_im, zero_div] at hc
  have := (div_eq_zero_iff.1 hc).resolve_right (by positivity)
  linarith

/-- Near a point where the derivative of `h` is larger than `m`, the difference quotients of `h` are
at least `m`. -/
theorem eventually_slope_ge {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) {r m : ℝ} (hm : m < deriv h r) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (r, r), 0 ≤ (h p.1 - h p.2 - m * (p.1 - p.2)) * (p.1 - p.2) := by
  have hs := (hh.hasStrictDerivAt (x := r) one_ne_zero).isLittleO
  filter_upwards [hs.def (sub_pos.2 hm)] with p hp
  set d := p.1 - p.2
  set e := h p.1 - h p.2
  have hp' : |e - d * deriv h r| ≤ (deriv h r - m) * |d| := by
    simpa [e, d, Real.norm_eq_abs, mul_comm] using hp
  have h1 : -((deriv h r - m) * |d| * |d|) ≤ (e - d * deriv h r) * d := by
    have := neg_abs_le ((e - d * deriv h r) * d)
    rw [abs_mul] at this
    nlinarith [mul_le_mul_of_nonneg_right hp' (abs_nonneg d)]
  have h2 : |d| * |d| = d * d := abs_mul_abs_self d
  nlinarith

/-! ### The arcs of the circle -/

theorem isPreconnected_arc (a b : ℝ) : IsPreconnected (arc a b) :=
  isPreconnected_Icc.image _ (by fun_prop)

theorem arc_subset_sphere (a b : ℝ) : arc a b ⊆ Metric.sphere (0 : ℂ) 1 := by
  rintro _ ⟨t, -, rfl⟩
  simp [norm_exp_ofReal_mul_I]

/-- Near `1` the points of the circle above the real axis lie on the first side, and those below it
on the third side. -/
theorem eventually_mem_arc : ∀ᶠ z in 𝓝 (1 : ℂ), z ∈ Metric.sphere (0 : ℂ) 1 →
    (0 < z.im → z ∈ arc 0 (2 * π / 3)) ∧ (z.im < 0 → z ∈ arc (4 * π / 3) (2 * π)) := by
  have hc : ContinuousAt arg 1 := continuousAt_arg (by simp)
  have hpi := Real.pi_pos
  have hn : Ioo (-(2 * π / 3)) (2 * π / 3) ∈ 𝓝 (arg 1) := by
    rw [arg_one]; exact Ioo_mem_nhds (by linarith) (by linarith)
  filter_upwards [hc hn] with z hz hs
  have hz : arg z ∈ Ioo (-(2 * π / 3)) (2 * π / 3) := hz
  have e : exp (arg z * I) = z := by
    have := norm_mul_exp_arg_mul_I z
    rwa [mem_sphere_zero_iff_norm.1 hs, ofReal_one, one_mul] at this
  refine ⟨fun h ↦ ⟨arg z, ⟨arg_nonneg_iff.2 h.le, hz.2.le⟩, e⟩,
    fun h ↦ ⟨arg z + 2 * π, ⟨by linarith [hz.1], by linarith [arg_neg_iff.2 h]⟩, ?_⟩⟩
  dsimp only
  push_cast
  rw [add_mul, exp_add, exp_two_pi_mul_I, mul_one, e]

/-! ### Uniqueness -/

/-- **Uniqueness of triangles with given zeros.** Let `f₁` and `f₂` be continuous on the closed disk
and holomorphic inside, and let both send the three sides of the disk to the curves with the
arguments `h₁`, `h₂`, `h₃`. Let every intersection of the first and the third curve have degree `0`,
which is part of the relation `T₁ > T₃` of Definition 5.2. If `f₁` and `f₂` have the same zeros,
with the same orders, and the same corners `p₁₂` and `p₂₃`, then they are equal. In particular the
corner `p₁₃` is the same. For functions without zeros this is the uniqueness in Lemma 5.3; the zeros
are needed for triangles that meet the divisors of Section 3.4. -/
theorem unique_of_zeros {h₁ h₂ h₃ : ℝ → ℝ} (hh₁ : ContDiff ℝ 1 h₁) (hh₂ : Continuous h₂)
    (hh₃ : ContDiff ℝ 1 h₃)
    (hpos : ∀ ρ, ∀ m : ℤ, h₁ ρ - h₃ ρ = 2 * π * m → deriv h₃ ρ < deriv h₁ ρ)
    {f₁ f₂ : ℂ → ℂ} (hf₁ : DiffContOnCl ℂ f₁ 𝔻) (hf₂ : DiffContOnCl ℂ f₂ 𝔻)
    (hzeros : ∀ z ∈ 𝔻, analyticOrderAt f₁ z = analyticOrderAt f₂ z)
    (hs₁ : ∀ z ∈ arc 0 (2 * π / 3), f₁ z ∈ argCurve h₁ ∧ f₂ z ∈ argCurve h₁)
    (hs₂ : ∀ z ∈ arc (2 * π / 3) (4 * π / 3), f₁ z ∈ argCurve h₂ ∧ f₂ z ∈ argCurve h₂)
    (hs₃ : ∀ z ∈ arc (4 * π / 3) (2 * π), f₁ z ∈ argCurve h₃ ∧ f₂ z ∈ argCurve h₃)
    (h₁₂ : f₁ (exp (2 * π / 3 * I)) = f₂ (exp (2 * π / 3 * I)))
    (h₂₃ : f₁ (exp (4 * π / 3 * I)) = f₂ (exp (4 * π / 3 * I))) : EqOn f₁ f₂ 𝔻c := by
  have hpi := Real.pi_pos
  have hsub : ∀ a b, arc a b ⊆ 𝔻c := fun a b ↦
    (arc_subset_sphere a b).trans Metric.sphere_subset_closedBall
  have hc₁ : ContinuousOn f₁ 𝔻c := closure_𝔻 ▸ hf₁.continuousOn
  have hc₂ : ContinuousOn f₂ 𝔻c := closure_𝔻 ▸ hf₂.continuousOn
  have hne₁ : ∀ z ∈ Metric.sphere (0 : ℂ) 1, f₁ z ≠ 0 := by
    intro z hz
    rcases mem_arc_of_mem_sphere hz with h | h | h
    exacts [ne_zero_of_mem_argCurve (hs₁ z h).1, ne_zero_of_mem_argCurve (hs₂ z h).1,
      ne_zero_of_mem_argCurve (hs₃ z h).1]
  have hne₂ : ∀ z ∈ Metric.sphere (0 : ℂ) 1, f₂ z ≠ 0 := by
    intro z hz
    rcases mem_arc_of_mem_sphere hz with h | h | h
    exacts [ne_zero_of_mem_argCurve (hs₁ z h).2, ne_zero_of_mem_argCurve (hs₂ z h).2,
      ne_zero_of_mem_argCurve (hs₃ z h).2]
  -- the corners
  set a : ℂ := exp (2 * π / 3 * I) with ha
  set b : ℂ := exp (4 * π / 3 * I) with hb
  have ha₁ : a ∈ arc 0 (2 * π / 3) := ⟨2 * π / 3, ⟨by positivity, le_rfl⟩, by simp [ha]⟩
  have ha₂ : a ∈ arc (2 * π / 3) (4 * π / 3) := ⟨2 * π / 3, ⟨le_rfl, by linarith⟩, by simp [ha]⟩
  have hb₂ : b ∈ arc (2 * π / 3) (4 * π / 3) := ⟨4 * π / 3, ⟨by linarith, le_rfl⟩, by simp [hb]⟩
  have hb₃ : b ∈ arc (4 * π / 3) (2 * π) := ⟨4 * π / 3, ⟨le_rfl, by linarith⟩, by simp [hb]⟩
  have h1₁ : (1 : ℂ) ∈ arc 0 (2 * π / 3) := ⟨0, ⟨le_rfl, by positivity⟩, by simp⟩
  have h1₃ : (1 : ℂ) ∈ arc (4 * π / 3) (2 * π) :=
    ⟨2 * π, ⟨by linarith, le_rfl⟩, by simp [exp_two_pi_mul_I]⟩
  -- the logarithm of the quotient
  obtain ⟨q, hq, hq0, hqf⟩ := exists_quotient hf₁ hf₂ hne₁ hne₂ hzeros
  obtain ⟨v₀, hv₀, hev₀⟩ := exists_log hq hq0
  have hqa : exp (v₀ a) = 1 := by
    have h := hqf a (hsub _ _ ha₁)
    rw [h₁₂] at h
    rw [hev₀ a (hsub _ _ ha₁)]
    exact (mul_eq_right₀ (ne_zero_of_mem_argCurve (hs₁ a ha₁).2)).1 h.symm
  let v : ℂ → ℂ := fun z ↦ v₀ z - v₀ a
  have hv : DiffContOnCl ℂ v 𝔻 := hv₀.sub_const _
  have hcv : ContinuousOn v 𝔻c := closure_𝔻 ▸ hv.continuousOn
  have hev : ∀ z ∈ 𝔻c, f₁ z = exp (v z) * f₂ z := by
    intro z hz
    simp only [v]
    rw [exp_sub, hqa, div_one, hev₀ z hz, hqf z hz]
  have hva : v a = 0 := sub_self _
  -- `v` on the three sides
  have side : ∀ {h : ℝ → ℝ} (_ : Continuous h) {s t : ℝ}
      (_ : ∀ z ∈ arc s t, f₁ z ∈ argCurve h ∧ f₂ z ∈ argCurve h) {p : ℂ} (_ : p ∈ arc s t)
      (_ : f₁ p = f₂ p) (_ : v p = 0), ∀ z ∈ arc s t,
      (v z).re = Real.log ‖f₁ z‖ - Real.log ‖f₂ z‖ ∧
      (v z).im = h (Real.log ‖f₁ z‖) - h (Real.log ‖f₂ z‖) := by
    intro h hh s t hs p hp hfp hvp
    exact log_quotient_eq hh (isPreconnected_arc s t) (hc₁.mono (hsub s t)) (hc₂.mono (hsub s t))
      (hcv.mono (hsub s t)) (fun z hz ↦ hev z (hsub s t hz)) (fun z hz ↦ (hs z hz).1)
      (fun z hz ↦ (hs z hz).2) hp hfp hvp
  have hv₁ := side hh₁.continuous hs₁ ha₁ h₁₂ hva
  have hv₂ := side hh₂ hs₂ ha₂ h₁₂ hva
  have hvb : v b = 0 := by
    have h := hv₂ b hb₂
    rw [h₂₃] at h
    exact Complex.ext (by simpa using h.1) (by simpa using h.2)
  have hv₃ := side hh₃.continuous hs₃ hb₃ h₂₃ hvb
  -- the corner `p₁₃`
  have hcorner : ∀ u : ℂ, u ∈ argCurve h₁ → u ∈ argCurve h₃ →
      ∃ m : ℤ, h₁ (Real.log ‖u‖) - h₃ (Real.log ‖u‖) = 2 * π * m := by
    intro u hu hu'
    exact (exp_add_mul_I_inj
      ((eq_exp_of_mem_argCurve hu).symm.trans (eq_exp_of_mem_argCurve hu'))).2
  have hr : Real.log ‖f₁ 1‖ = Real.log ‖f₂ 1‖ := by
    obtain ⟨m, hm⟩ := hcorner (f₁ 1) (hs₁ 1 h1₁).1 (hs₃ 1 h1₃).1
    have e₁ := (hv₁ 1 h1₁).2
    have e₃ := (hv₃ 1 h1₃).2
    have hd₁ : Differentiable ℝ h₁ := hh₁.differentiable one_ne_zero
    have hd₃ : Differentiable ℝ h₃ := hh₃.differentiable one_ne_zero
    refine eq_of_zero_of_deriv_pos (f := fun ρ ↦ h₁ ρ - h₃ ρ - 2 * π * m)
      ((hd₁.sub hd₃).sub_const _) (fun ρ hρ ↦ ?_) (by linarith) (by linarith)
    have hρ' : deriv (fun ρ ↦ h₁ ρ - h₃ ρ - 2 * π * m) ρ = deriv h₁ ρ - deriv h₃ ρ :=
      (((hd₁ ρ).hasDerivAt.sub (hd₃ ρ).hasDerivAt).sub_const _).deriv
    rw [hρ']
    exact sub_pos.2 (hpos ρ m (by linarith))
  have hv1 : v 1 = 0 := by
    have h := hv₁ 1 h1₁
    rw [hr] at h
    exact Complex.ext (by simpa using h.1) (by simpa using h.2)
  -- the slopes at the corner `p₁₃`
  obtain ⟨m, hm⟩ := hcorner (f₂ 1) (hs₁ 1 h1₁).2 (hs₃ 1 h1₃).2
  obtain ⟨μ, hμ₃, hμ₁⟩ := exists_between (hpos _ m hm)
  have hlim : Tendsto (fun z ↦ (Real.log ‖f₁ z‖, Real.log ‖f₂ z‖))
      (𝓝[Metric.sphere (0 : ℂ) 1] 1) (𝓝 (Real.log ‖f₂ 1‖, Real.log ‖f₂ 1‖)) := by
    have hw : ∀ {f : ℂ → ℂ}, ContinuousOn f 𝔻c → f 1 ≠ 0 → Tendsto (fun z ↦ Real.log ‖f z‖)
        (𝓝[Metric.sphere (0 : ℂ) 1] 1) (𝓝 (Real.log ‖f 1‖)) := by
      intro f hf hf1
      exact (((hf 1 (hsub _ _ h1₁)).mono Metric.sphere_subset_closedBall).norm.log
        (norm_ne_zero_iff.2 hf1))
    refine Tendsto.prodMk_nhds ?_ (hw hc₂ (hne₂ 1 (by simp)))
    rw [← hr]
    exact hw hc₁ (hne₁ 1 (by simp))
  have hge := eventually_nhdsWithin_iff.1 (hlim.eventually (eventually_slope_ge hh₁ hμ₁))
  have hle := eventually_nhdsWithin_iff.1 (hlim.eventually
    (eventually_slope_ge (h := fun ρ ↦ -h₃ ρ) (m := -μ) hh₃.neg (by simpa using hμ₃)))
  have hv0 := eq_zero_of_boundary hv hv1 (m := μ) ?_ ?_ ?_
  · intro z hz
    rw [hev z hz, hv0 z hz, exp_zero, one_mul]
  · -- on the circle `v` is zero where its real part is
    intro z hz h0
    have : ∀ {h : ℝ → ℝ}, (v z).re = Real.log ‖f₁ z‖ - Real.log ‖f₂ z‖ ∧
        (v z).im = h (Real.log ‖f₁ z‖) - h (Real.log ‖f₂ z‖) → v z = 0 := by
      intro h ⟨h1, h2⟩
      refine Complex.ext h0 ?_
      rw [h2, sub_eq_zero.1 (h1.symm.trans h0), sub_self, zero_im]
    rcases mem_arc_of_mem_sphere hz with h | h | h
    exacts [this (hv₁ z h), this (hv₂ z h), this (hv₃ z h)]
  · filter_upwards [hge, eventually_mem_arc] with z h harc hz him
    obtain ⟨e1, e2⟩ := hv₁ z ((harc hz).1 him)
    rw [e1, e2]
    exact h hz
  · filter_upwards [hle, eventually_mem_arc] with z h harc hz him
    obtain ⟨e1, e2⟩ := hv₃ z ((harc hz).2 him)
    rw [e1, e2]
    have := h hz
    linarith

/-- **The uniqueness in Lemma 5.3.** For three curves in `ℂ*` and given corners `p₁₂`, `p₂₃` there
is at most one holomorphic triangle in `ℂ*`, hence at most one output `p₁₃`. -/
theorem unique_of_ne_zero {h₁ h₂ h₃ : ℝ → ℝ} (hh₁ : ContDiff ℝ 1 h₁) (hh₂ : Continuous h₂)
    (hh₃ : ContDiff ℝ 1 h₃)
    (hpos : ∀ ρ, ∀ m : ℤ, h₁ ρ - h₃ ρ = 2 * π * m → deriv h₃ ρ < deriv h₁ ρ)
    {f₁ f₂ : ℂ → ℂ} (hf₁ : DiffContOnCl ℂ f₁ 𝔻) (hf₂ : DiffContOnCl ℂ f₂ 𝔻)
    (h0₁ : ∀ z ∈ 𝔻, f₁ z ≠ 0) (h0₂ : ∀ z ∈ 𝔻, f₂ z ≠ 0)
    (hs₁ : ∀ z ∈ arc 0 (2 * π / 3), f₁ z ∈ argCurve h₁ ∧ f₂ z ∈ argCurve h₁)
    (hs₂ : ∀ z ∈ arc (2 * π / 3) (4 * π / 3), f₁ z ∈ argCurve h₂ ∧ f₂ z ∈ argCurve h₂)
    (hs₃ : ∀ z ∈ arc (4 * π / 3) (2 * π), f₁ z ∈ argCurve h₃ ∧ f₂ z ∈ argCurve h₃)
    (h₁₂ : f₁ (exp (2 * π / 3 * I)) = f₂ (exp (2 * π / 3 * I)))
    (h₂₃ : f₁ (exp (4 * π / 3 * I)) = f₂ (exp (4 * π / 3 * I))) : EqOn f₁ f₂ 𝔻c := by
  refine unique_of_zeros hh₁ hh₂ hh₃ hpos hf₁ hf₂ (fun z hz ↦ ?_) hs₁ hs₂ hs₃ h₁₂ h₂₃
  rw [(hf₁.differentiableOn.analyticOnNhd isOpen_𝔻 z hz).analyticOrderAt_eq_zero.2 (h0₁ z hz),
    (hf₂.differentiableOn.analyticOnNhd isOpen_𝔻 z hz).analyticOrderAt_eq_zero.2 (h0₂ z hz)]

variable {G : FramedQuiver} {stop : ℝ} {c₁ c₂ c₃ : Config G}

/-- `unique_of_zeros` in the factor `ℂ*_u`, for strands `p`, `q`, `s` of wrapped Lagrangians
`L₁`, `L₂`, `L₃` with `L₁ > L₃`. -/
theorem Positive.unique_fibre {L₁ : Wrapped stop c₁} {L₃ : Wrapped stop c₃} (hL : Positive L₁ L₃)
    (L₂ : Wrapped stop c₂) {p q s : Strand G} (hps : p.1 = s.1) {f₁ f₂ : ℂ → ℂ}
    (hf₁ : DiffContOnCl ℂ f₁ 𝔻) (hf₂ : DiffContOnCl ℂ f₂ 𝔻)
    (hzeros : ∀ z ∈ 𝔻, analyticOrderAt f₁ z = analyticOrderAt f₂ z)
    (hs₁ : ∀ z ∈ arc 0 (2 * π / 3), f₁ z ∈ argCurve (L₁.h p) ∧ f₂ z ∈ argCurve (L₁.h p))
    (hs₂ : ∀ z ∈ arc (2 * π / 3) (4 * π / 3), f₁ z ∈ argCurve (L₂.h q) ∧ f₂ z ∈ argCurve (L₂.h q))
    (hs₃ : ∀ z ∈ arc (4 * π / 3) (2 * π), f₁ z ∈ argCurve (L₃.h s) ∧ f₂ z ∈ argCurve (L₃.h s))
    (h₁₂ : f₁ (exp (2 * π / 3 * I)) = f₂ (exp (2 * π / 3 * I)))
    (h₂₃ : f₁ (exp (4 * π / 3 * I)) = f₂ (exp (4 * π / 3 * I))) : EqOn f₁ f₂ 𝔻c :=
  unique_of_zeros ((L₁.contDiff_h p).of_le (by simp)) (L₂.contDiff_h q).continuous
    ((L₃.contDiff_h s).of_le (by simp)) (hL.fibre p s hps) hf₁ hf₂ hzeros hs₁ hs₂ hs₃ h₁₂ h₂₃

/-- `unique_of_zeros` in the factor `ℂ*_y`, for strands `p`, `q`, `s` of wrapped Lagrangians
`L₁`, `L₂`, `L₃` with `L₁ > L₃`. -/
theorem Positive.unique_base {L₁ : Wrapped stop c₁} {L₃ : Wrapped stop c₃} (hL : Positive L₁ L₃)
    (L₂ : Wrapped stop c₂) {p q s : Strand G} (hps : p.1 = s.1) {f₁ f₂ : ℂ → ℂ}
    (hf₁ : DiffContOnCl ℂ f₁ 𝔻) (hf₂ : DiffContOnCl ℂ f₂ 𝔻)
    (hzeros : ∀ z ∈ 𝔻, analyticOrderAt f₁ z = analyticOrderAt f₂ z)
    (hs₁ : ∀ z ∈ arc 0 (2 * π / 3), f₁ z ∈ argCurve (L₁.g p) ∧ f₂ z ∈ argCurve (L₁.g p))
    (hs₂ : ∀ z ∈ arc (2 * π / 3) (4 * π / 3), f₁ z ∈ argCurve (L₂.g q) ∧ f₂ z ∈ argCurve (L₂.g q))
    (hs₃ : ∀ z ∈ arc (4 * π / 3) (2 * π), f₁ z ∈ argCurve (L₃.g s) ∧ f₂ z ∈ argCurve (L₃.g s))
    (h₁₂ : f₁ (exp (2 * π / 3 * I)) = f₂ (exp (2 * π / 3 * I)))
    (h₂₃ : f₁ (exp (4 * π / 3 * I)) = f₂ (exp (4 * π / 3 * I))) : EqOn f₁ f₂ 𝔻c :=
  unique_of_zeros ((L₁.contDiff_g p).of_le (by simp)) (L₂.contDiff_g q).continuous
    ((L₃.contDiff_g s).of_le (by simp)) (hL.base p s hps) hf₁ hf₂ hzeros hs₁ hs₂ hs₃ h₁₂ h₂₃

end Coulomb

end
