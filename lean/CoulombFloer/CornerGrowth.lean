/-
Copyright (c) 2026 Will Cook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Cook
-/
module

public import CoulombFloer.DiskLemmas
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Tactic

/-!
# Quotients, logarithms and growth at a corner of a triangle

Three facts on holomorphic functions of one variable for the uniqueness in Lemma 5.3 of the paper.
Two functions on the closed disk with the same zeros in the open disk have a quotient without zeros.
A function without zeros has a logarithm that is continuous on the closed disk. A holomorphic
function whose argument jumps upwards at a boundary point does not tend to `0` there; this is proved
on the right half-plane with the Phragmén-Lindelöf principle.

## Main statements

* `Coulomb.exists_quotient`, `Coulomb.exists_log`: the quotient and the logarithm.
* `Coulomb.log_norm_le_of_sector`, `Coulomb.eq_zero_of_sector`: the growth at a boundary point.
-/

@[expose] public noncomputable section

open Complex Filter Set Topology
open scoped ComplexConjugate Real

namespace Coulomb

/-! ### Logarithms and quotients on the closed disk -/

theorem zero_mem_𝔻c : (0 : ℂ) ∈ 𝔻c := by simp [𝔻c]

/-- A function without zeros on the closed disk has a logarithm that is continuous on the closed
disk and holomorphic inside. -/
theorem exists_log {q : ℂ → ℂ} (hq : DiffContOnCl ℂ q 𝔻) (h0 : ∀ z ∈ 𝔻c, q z ≠ 0) :
    ∃ v : ℂ → ℂ, DiffContOnCl ℂ v 𝔻 ∧ ∀ z ∈ 𝔻c, exp (v z) = q z := by
  have hc : ContinuousOn q 𝔻c := closure_𝔻 ▸ hq.continuousOn
  have hK : IsCompact 𝔻c := isCompact_closedBall _ _
  obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn ⟨0, zero_mem_𝔻c⟩ hc.norm
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hc) _ (norm_pos_iff.2 (h0 z₀ hz₀))
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  let s : ℕ → ℂ := fun k ↦ ((k / (n + 1) : ℝ) : ℂ)
  have hn' : (0 : ℝ) < n + 1 := by positivity
  have hs : ∀ k ≤ n + 1, ‖s k‖ ≤ 1 := by
    intro k hk
    have hk' : (k : ℝ) ≤ n + 1 := by exact_mod_cast hk
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (div_le_one hn').2 hk'
  have hsc : ∀ k ≤ n + 1, MapsTo (fun z ↦ s k * z) 𝔻c 𝔻c := by
    intro k hk z hz
    have hz' : ‖z‖ ≤ 1 := by simpa [𝔻c] using hz
    have : ‖s k * z‖ ≤ 1 := by
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hs k hk)).trans hz'
    simpa [𝔻c] using this
  have hso : ∀ k ≤ n + 1, MapsTo (fun z ↦ s k * z) 𝔻 𝔻 := by
    intro k hk z hz
    have hz' : ‖z‖ < 1 := by simpa [𝔻] using hz
    have : ‖s k * z‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hs k hk)).trans_lt hz'
    simpa [𝔻] using this
  have hslit : ∀ k < n + 1, ∀ z ∈ 𝔻c, q (s (k + 1) * z) / q (s k * z) ∈ slitPlane := by
    intro k hk z hz
    have hz' : ‖z‖ ≤ 1 := by simpa [𝔻c] using hz
    have ha := hsc (k + 1) hk hz
    have hb := hsc k hk.le hz
    have hd : dist (s (k + 1) * z) (s k * z) < δ := by
      rw [dist_eq_norm, ← sub_mul, norm_mul]
      have : s (k + 1) - s k = ((1 / (n + 1) : ℝ) : ℂ) := by
        simp only [s]; rw [← ofReal_sub]; congr 1; push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_right (by positivity) hz').trans_lt hn
    have h1 := (hu _ ha _ hb hd).trans_le (hmin hb)
    have hne := h0 _ hb
    have : q (s (k + 1) * z) / q (s k * z)
        = 1 + (q (s (k + 1) * z) - q (s k * z)) / q (s k * z) := by
      rw [sub_div, div_self hne]; ring
    rw [this]
    refine mem_slitPlane_of_norm_lt_one ?_
    rw [norm_div, div_lt_one (norm_pos_iff.2 hne), ← dist_eq_norm]
    exact h1
  refine ⟨fun z ↦ log (q 0) + ∑ k ∈ Finset.range (n + 1),
    log (q (s (k + 1) * z) / q (s k * z)), ⟨?_, ?_⟩, ?_⟩
  · refine (differentiableOn_const _).add (DifferentiableOn.fun_sum fun k hk ↦ ?_)
    have hk' : k < n + 1 := Finset.mem_range.1 hk
    refine DifferentiableOn.clog (DifferentiableOn.div ?_ ?_ ?_) ?_
    · exact hq.differentiableOn.comp (by fun_prop) (hso (k + 1) hk')
    · exact hq.differentiableOn.comp (by fun_prop) (hso k hk'.le)
    · exact fun z hz ↦ h0 _ (hsc k hk'.le (𝔻_subset_𝔻c hz))
    · exact fun z hz ↦ hslit k hk' z (𝔻_subset_𝔻c hz)
  · rw [closure_𝔻]
    refine continuousOn_const.add (continuousOn_finsetSum _ fun k hk ↦ ?_)
    have hk' : k < n + 1 := Finset.mem_range.1 hk
    refine ContinuousOn.clog (ContinuousOn.div ?_ ?_ ?_) ?_
    · exact hc.comp (by fun_prop) (hsc (k + 1) hk')
    · exact hc.comp (by fun_prop) (hsc k hk'.le)
    · exact fun z hz ↦ h0 _ (hsc k hk'.le hz)
    · exact fun z hz ↦ hslit k hk' z hz
  · intro z hz
    have key : ∀ j ≤ n + 1, exp (log (q 0) + ∑ k ∈ Finset.range j,
        log (q (s (k + 1) * z) / q (s k * z))) = q (s j * z) := by
      intro j
      induction j with
      | zero => intro _; simp [s, exp_log (h0 0 zero_mem_𝔻c)]
      | succ j ih =>
        intro hj
        rw [Finset.sum_range_succ, ← add_assoc, exp_add, ih (by lia),
          exp_log (slitPlane_ne_zero (hslit j hj z hz)),
          mul_div_cancel₀ _ (h0 _ (hsc j (by lia) hz))]
    have := key (n + 1) le_rfl
    have h1 : s (n + 1) = 1 := by
      simp only [s]; push_cast; exact div_self (by exact_mod_cast hn'.ne')
    rwa [h1, one_mul] at this

/-- Two functions with the same zeros in the open disk, counted with multiplicity, and without
zeros on the circle have a quotient without zeros. -/
theorem exists_quotient {f₁ f₂ : ℂ → ℂ} (hf₁ : DiffContOnCl ℂ f₁ 𝔻) (hf₂ : DiffContOnCl ℂ f₂ 𝔻)
    (h₁ : ∀ z ∈ Metric.sphere (0 : ℂ) 1, f₁ z ≠ 0) (h₂ : ∀ z ∈ Metric.sphere (0 : ℂ) 1, f₂ z ≠ 0)
    (ho : ∀ z ∈ 𝔻, analyticOrderAt f₁ z = analyticOrderAt f₂ z) :
    ∃ q : ℂ → ℂ, DiffContOnCl ℂ q 𝔻 ∧ (∀ z ∈ 𝔻c, q z ≠ 0) ∧ ∀ z ∈ 𝔻c, f₁ z = q z * f₂ z := by
  have hloc : ∀ a ∈ 𝔻, ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ g a ≠ 0 ∧
      (∀ᶠ z in 𝓝 a, f₁ z = g z * f₂ z) ∧ ∀ᶠ z in 𝓝 a, z ≠ a → f₂ z ≠ 0 := by
    intro a ha
    have ha₁ := hf₁.differentiableOn.analyticOnNhd isOpen_𝔻 a ha
    have ha₂ := hf₂.differentiableOn.analyticOnNhd isOpen_𝔻 a ha
    have htop : analyticOrderAt f₂ a ≠ ⊤ := by
      intro h
      rw [analyticOrderAt_eq_top] at h
      have hfin := finite_zeros_of_diffContOnCl hf₂ h₂
      have hn : {z ∈ 𝔻 | f₂ z = 0} ∈ 𝓝 a := by
        filter_upwards [h, isOpen_𝔻.mem_nhds ha] with z hz hz' using ⟨hz', hz⟩
      exact infinite_of_mem_nhds a hn hfin
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 htop
    obtain ⟨g₁, hg₁, hg₁0, he₁⟩ := ha₁.analyticOrderAt_eq_natCast.1 ((ho a ha).trans hn.symm)
    obtain ⟨g₂, hg₂, hg₂0, he₂⟩ := ha₂.analyticOrderAt_eq_natCast.1 hn.symm
    have hne : ∀ᶠ z in 𝓝 a, g₂ z ≠ 0 := hg₂.continuousAt.eventually_ne hg₂0
    refine ⟨fun z ↦ g₁ z / g₂ z, hg₁.div hg₂ hg₂0, div_ne_zero hg₁0 hg₂0, ?_, ?_⟩
    · filter_upwards [he₁, he₂, hne] with z h₁ h₂ h₃
      rw [h₁, h₂, smul_eq_mul, smul_eq_mul]
      field_simp
    · filter_upwards [he₂, hne] with z h₂ h₃ hz
      rw [h₂, smul_eq_mul]
      exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.2 hz)) h₃
  choose! g hg hg0 hge hgne using hloc
  classical
  let q : ℂ → ℂ := fun z ↦ if f₂ z = 0 then g z z else f₁ z / f₂ z
  have hq : ∀ a ∈ 𝔻, q =ᶠ[𝓝 a] g a := by
    intro a ha
    filter_upwards [hge a ha, hgne a ha] with z h h'
    by_cases hz : f₂ z = 0
    · have : z = a := by by_contra hza; exact h' hza hz
      subst this
      simp [q, hz]
    · simp [q, hz, h]
  have hcirc : ∀ z ∈ 𝔻c, z ∉ 𝔻 → z ∈ Metric.sphere (0 : ℂ) 1 := by
    intro z hz hz'
    have h1 : ‖z‖ ≤ 1 := by simpa [𝔻c] using hz
    have h2 : 1 ≤ ‖z‖ := by simpa [𝔻] using hz'
    simpa using le_antisymm h1 h2
  refine ⟨q, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro a ha
    exact ((hg a ha).differentiableAt.congr_of_eventuallyEq (hq a ha)).differentiableWithinAt
  · rw [closure_𝔻]
    intro z hz
    by_cases hz' : z ∈ 𝔻
    · exact ((hg z hz').continuousAt.congr (hq z hz').symm).continuousWithinAt
    · have hs := h₂ z (hcirc z hz hz')
      have hc₁ : ContinuousWithinAt f₁ 𝔻c z := (closure_𝔻 ▸ hf₁.continuousOn) z hz
      have hc₂ : ContinuousWithinAt f₂ 𝔻c z := (closure_𝔻 ▸ hf₂.continuousOn) z hz
      refine (hc₁.div hc₂ hs).congr_of_eventuallyEq ?_ (by simp [q, hs])
      filter_upwards [hc₂.eventually_ne hs] with x hx
      simp [q, hx]
  · intro z hz
    by_cases hz' : z ∈ 𝔻
    · rw [(hq z hz').self_of_nhds]; exact hg0 z hz'
    · have hs := hcirc z hz hz'
      simp [q, h₁ z hs, h₂ z hs]
  · intro z hz
    by_cases hz' : z ∈ 𝔻
    · rw [(hq z hz').self_of_nhds]; exact (hge z hz').self_of_nhds
    · have hs := hcirc z hz hz'
      simp [q, h₂ z hs]

/-! ### Growth at a corner -/

/-- If `f` is holomorphic at `conj x`, then `conj ∘ f ∘ conj` is holomorphic at `x`. -/
theorem differentiableAt_conj_conj {f : ℂ → ℂ} {x : ℂ} (hf : DifferentiableAt ℂ f (conj x)) :
    DifferentiableAt ℂ (fun x ↦ conj (f (conj x))) x := by
  have h := hasDerivAt_iff_isLittleO.1 hf.hasDerivAt
  have h2 : HasDerivAt (fun x ↦ conj (f (conj x))) (conj (deriv f (conj x))) x := by
    rw [hasDerivAt_iff_isLittleO]
    refine ((h.comp_tendsto (continuous_conj.tendsto x)).norm_left.norm_right.congr
      (fun y ↦ ?_) fun y ↦ ?_).of_norm_left.of_norm_right
    · rw [← norm_conj]; simp
    · rw [← norm_conj]; simp
  exact h2.differentiableAt

theorem arg_nonpos_of_im_nonpos {z : ℂ} (hz : z ∈ slitPlane) (h : z.im ≤ 0) : arg z ≤ 0 := by
  rcases h.lt_or_eq with h | h
  · exact (arg_neg_iff.2 h).le
  · rcases mem_slitPlane_iff.1 hz with h' | h'
    · exact (arg_eq_zero_iff.2 ⟨h'.le, h⟩).le
    · exact absurd h h'

/-- Let `W` be holomorphic on the right half-plane with values in an open half-plane that contains
the positive real numbers. If near `0` the argument of `W` is at least `0` on the lower half of the
imaginary axis and at most `0` on the upper half, then `|W|` is bounded from below near `0`, with a
constant that depends on `δ` only. -/
theorem log_norm_le_of_sector {W : ℂ → ℂ} {m δ : ℝ} (hδ : 0 < δ)
    (hW : DiffContOnCl ℂ W {x | 0 < x.re})
    (hre : ∀ x : ℂ, 0 ≤ x.re → 0 < (W x).re - m * (W x).im)
    (h₁ : ∀ τ : ℝ, 0 < τ → τ < δ → 0 ≤ (W (-(τ * I))).im)
    (h₃ : ∀ τ : ℝ, 0 < τ → τ < δ → (W (τ * I)).im ≤ 0)
    {x x₀ : ℝ} (hx : 0 < x) (hxx : x ≤ x₀) :
    2 * Real.log ‖W x₀‖ - 2 * π / Real.arctan δ * Real.log (1 + x₀) ≤ 2 * Real.log ‖W x‖ := by
  set K : ℝ := 2 * π / Real.arctan δ with hK
  have _hat : 0 < Real.arctan δ := Real.arctan_pos.2 hδ
  have hK0 : 0 < K := by positivity
  have hcl : closure {x : ℂ | 0 < x.re} = {x | 0 ≤ x.re} := closure_setOfPred_lt_re 0
  have hslit : ∀ x : ℂ, 0 ≤ x.re → W x ∈ slitPlane := by
    intro x hx
    rw [mem_slitPlane_iff]
    by_contra! hcon
    have := hre x hx
    rw [hcon.2] at this
    linarith [hcon.1]
  have hslit' : ∀ x : ℂ, 0 ≤ x.re → 1 + x ∈ slitPlane := by
    intro x hx
    exact mem_slitPlane_iff.2 (Or.inl (by simp; linarith))
  have hWc : ContinuousOn W {x | 0 ≤ x.re} := hcl ▸ hW.continuousOn
  have hopen : IsOpen {x : ℂ | 0 < x.re} := isOpen_lt continuous_const continuous_re
  let M : ℂ → ℂ := fun x ↦ log (W x) + conj (log (W (conj x))) - K * log (1 + x)
  have hMd : ∀ x : ℂ, 0 < x.re → DifferentiableAt ℂ M x := by
    intro x hx
    have hx' : 0 < (conj x).re := by simpa using hx
    have hd : ∀ y : ℂ, 0 < y.re → DifferentiableAt ℂ (fun y ↦ log (W y)) y := fun y hy ↦
      (hW.differentiableOn.differentiableAt (hopen.mem_nhds hy)).clog (hslit y hy.le)
    have h2 : DifferentiableAt ℂ (fun x ↦ conj (log (W (conj x)))) x := by
      exact differentiableAt_conj_conj (hd (conj x) hx')
    have h3 : DifferentiableAt ℂ (fun x : ℂ ↦ log (1 + x)) x :=
      DifferentiableAt.clog (by fun_prop) (hslit' x hx.le)
    exact ((hd x hx).add h2).sub (h3.const_mul _)
  have hMc : ContinuousOn M {x | 0 ≤ x.re} := by
    have h1 : ContinuousOn (fun x ↦ log (W x)) {x : ℂ | 0 ≤ x.re} := hWc.clog hslit
    have h2 : ContinuousOn (fun x ↦ conj (log (W (conj x)))) {x : ℂ | 0 ≤ x.re} :=
      continuous_conj.comp_continuousOn
        (h1.comp continuous_conj.continuousOn fun x hx ↦ by simpa using hx)
    have h3 : ContinuousOn (fun x : ℂ ↦ log (1 + x)) {x : ℂ | 0 ≤ x.re} :=
      ContinuousOn.clog (by fun_prop) hslit'
    exact (h1.add h2).sub (continuousOn_const.mul h3)
  have hMim : ∀ x, (M x).im = arg (W x) - arg (W (conj x)) - K * arg (1 + x) := by
    intro x
    simp [M, log_im, sub_eq_add_neg]
  have hreal : ∀ x : ℝ, 0 ≤ x → (M x).im = 0 := by
    intro x hx
    have : arg (1 + (x : ℂ)) = 0 := by
      rw [← ofReal_one, ← ofReal_add]; exact arg_ofReal_of_nonneg (by linarith)
    rw [hMim, conj_ofReal, this]; ring
  have himag : ∀ y : ℝ, y ≤ 0 → 0 ≤ (M (y * I)).im := by
    intro y hy
    rcases hy.lt_or_eq with hy | rfl
    swap
    · simpa using (hreal 0 le_rfl).ge
    have hcj : conj ((y : ℂ) * I) = ((-y : ℝ) : ℂ) * I := by simp
    have hr' : 0 ≤ (((-y : ℝ) : ℂ) * I).re := by simp
    have hneg : arg (1 + (y : ℂ) * I) = Real.arctan y := by
      have h1 : 0 < (1 + (y : ℂ) * I).re := by simp
      have h2 : Real.tan (arg (1 + (y : ℂ) * I)) = y := by rw [tan_arg]; simp
      have h3 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl h1))
      rw [← Real.arctan_tan h3.1 h3.2, h2]
    rw [hMim, hcj, hneg]
    by_cases hyδ : -y < δ
    · have e : -(((-y : ℝ) : ℂ) * I) = (y : ℂ) * I := by push_cast; ring
      have a1 : 0 ≤ arg (W (y * I)) := by
        rw [arg_nonneg_iff, ← e]; exact h₁ (-y) (by linarith) hyδ
      have a2 := arg_nonpos_of_im_nonpos (hslit _ hr') (h₃ (-y) (by linarith) hyδ)
      have a3 : Real.arctan y ≤ 0 := by
        simpa using Real.arctan_strictMono.monotone hy.le
      nlinarith
    · have a1 := (arg_mem_Ioc (W (y * I))).1
      have a2 := (arg_mem_Ioc (W (((-y : ℝ) : ℂ) * I))).2
      have a3 : Real.arctan y ≤ -Real.arctan δ := by
        rw [← Real.arctan_neg]; exact Real.arctan_strictMono.monotone (by linarith)
      have a4 : K * Real.arctan δ = 2 * π := by rw [hK]; field_simp
      nlinarith
  have hsub : Ioi 0 ×ℂ Iio 0 ⊆ {x : ℂ | 0 < x.re} := fun z hz ↦ (mem_reProdIm.1 hz).1
  have hbd : ∀ z, ‖exp (I * M z)‖ = Real.exp (-(M z).im) := by
    intro z; rw [norm_exp]; simp
  have hquad : ∀ z : ℂ, 0 ≤ z.re → z.im ≤ 0 → 0 ≤ (M z).im := by
    intro z hz hz'
    have := PhragmenLindelof.quadrant_IV (f := fun z ↦ exp (I * M z)) (C := 1) ?_ ?_ ?_ ?_ hz hz'
    · rw [hbd, Real.exp_le_one_iff] at this
      linarith
    · refine ⟨fun z hz ↦ ?_, ?_⟩
      · exact ((hMd z (hsub hz)).const_mul I).cexp.differentiableWithinAt
      · refine ((continuousOn_const.mul hMc).cexp).mono ?_
        rw [← hcl]; exact closure_mono hsub
    · refine ⟨1, one_lt_two, 0, Asymptotics.IsBigO.of_bound (Real.exp (2 * π + K * π)) ?_⟩
      filter_upwards with z
      rw [hbd]
      simp only [zero_mul, Real.exp_zero, norm_one, mul_one, Real.exp_le_exp, hMim]
      have a1 := (arg_mem_Ioc (W z)).1
      have a2 := (arg_mem_Ioc (W (conj z))).2
      have a3 := (arg_mem_Ioc (1 + z)).2
      nlinarith
    · intro x hx
      rw [hbd, hreal x hx]; simp
    · intro y hy
      rw [hbd, Real.exp_le_one_iff]
      linarith [himag y hy]
  have hder : ∀ x : ℝ, 0 < x → HasDerivAt (fun x : ℝ ↦ (M x).re) (deriv M x).re x ∧
      (deriv M x).re ≤ 0 := by
    intro x hx
    have hM := (hMd x (by simpa using hx)).hasDerivAt
    refine ⟨hM.real_of_complex, ?_⟩
    have hline : HasDerivAt (fun y : ℝ ↦ (x : ℂ) - y * I) (-I) (0 : ℝ) := by
      have := ((ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const I).const_sub (x : ℂ)
      simpa using this
    have hM' : HasDerivAt M (deriv M x) ((x : ℂ) - ((0 : ℝ) : ℂ) * I) := by simpa using hM
    have hcomp := (hM'.comp (0 : ℝ) hline)
    have him : HasDerivAt (fun y : ℝ ↦ (M (x - y * I)).im) (-(deriv M x).re) (0 : ℝ) := by
      have := imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp
      simpa [Function.comp_def] using this
    have hge : 0 ≤ -(deriv M x).re := by
      refine ge_of_tendsto him.tendsto_slope_zero_right ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : (0 : ℝ) < t := ht
      have h0 := hreal x hx.le
      have h1 := hquad (x - t * I) (by simpa using hx.le) (by simpa using ht'.le)
      simp only [zero_add, ofReal_zero, zero_mul, sub_zero, h0, smul_eq_mul]
      positivity
    linarith
  have hanti : AntitoneOn (fun x : ℝ ↦ (M x).re) (Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun x hx ↦ (hder x hx).1.continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ioi]
      exact fun x hx ↦ (hder x hx).1.differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      exact fun x hx ↦ (hder x hx).1.deriv ▸ (hder x hx).2
  have hMre : ∀ x : ℝ, 0 < x → (M x).re = 2 * Real.log ‖W x‖ - K * Real.log (1 + x) := by
    intro x hx
    have : log (1 + (x : ℂ)) = ((Real.log (1 + x) : ℝ) : ℂ) := by
      rw [ofReal_log (by linarith)]; push_cast; rfl
    simp only [M, this, conj_ofReal, sub_re, add_re, conj_re, log_re, re_ofReal_mul, ofReal_re]
    ring
  have hfin := hanti (mem_Ioi.2 hx) (mem_Ioi.2 (hx.trans_le hxx)) hxx
  simp only [hMre x hx, hMre x₀ (hx.trans_le hxx)] at hfin
  have : 0 ≤ K * Real.log (1 + x) := mul_nonneg hK0.le (Real.log_nonneg (by linarith))
  linarith

/-- Under the hypotheses of `log_norm_le_of_sector`, with the closed half-plane in the place of the
open one, `w 0 = 0` is possible only for `w = 0`. -/
theorem eq_zero_of_sector {w : ℂ → ℂ} {m δ : ℝ} (hδ : 0 < δ)
    (hw : DiffContOnCl ℂ w {x | 0 < x.re})
    (hre : ∀ x : ℂ, 0 ≤ x.re → 0 ≤ (w x).re - m * (w x).im)
    (h₁ : ∀ τ : ℝ, 0 < τ → τ < δ → 0 ≤ (w (-(τ * I))).im)
    (h₃ : ∀ τ : ℝ, 0 < τ → τ < δ → (w (τ * I)).im ≤ 0)
    (h0 : w 0 = 0) {x₀ : ℝ} (hx₀ : 0 < x₀) : w x₀ = 0 := by
  set C : ℝ := 2 * π / Real.arctan δ * Real.log (1 + x₀)
  have key : ∀ x : ℝ, 0 < x → x ≤ x₀ → ‖w x₀‖ ^ 2 ≤ Real.exp C * ‖w x‖ ^ 2 := by
    intro x hx hxx
    have hε : ∀ ε : ℝ, 0 < ε → ‖w x₀ + ε‖ ^ 2 ≤ Real.exp C * ‖w x + ε‖ ^ 2 := by
      intro ε hε
      have hpos : ∀ x : ℂ, 0 ≤ x.re → 0 < (w x + ε).re - m * (w x + ε).im := by
        intro x hx
        have := hre x hx
        simp only [add_re, ofReal_re, add_im, ofReal_im, add_zero]
        linarith
      have hne : ∀ x : ℝ, 0 ≤ x → 0 < ‖w x + ε‖ := by
        intro x hx
        refine norm_pos_iff.2 fun h ↦ ?_
        have := hpos x (by simpa using hx)
        simp [h] at this
      have := log_norm_le_of_sector (W := fun x ↦ w x + ε) hδ (hw.add_const _) hpos
        (fun τ h h' ↦ by simpa using h₁ τ h h') (fun τ h h' ↦ by simpa using h₃ τ h h') hx hxx
      have h2 : 2 * Real.log ‖w x₀ + ε‖ ≤ C + 2 * Real.log ‖w x + ε‖ := by linarith
      have h3 := Real.exp_le_exp.2 h2
      rw [Real.exp_add, two_mul, two_mul, Real.exp_add, Real.exp_add, Real.exp_log (hne x₀ hx₀.le),
        Real.exp_log (hne x hx.le)] at h3
      simpa [pow_two] using h3
    have hlim : ∀ a : ℂ, Tendsto (fun ε : ℝ ↦ ‖a + ε‖ ^ 2) (𝓝[>] 0) (𝓝 (‖a‖ ^ 2)) := by
      intro a
      have : Continuous fun ε : ℝ ↦ ‖a + ε‖ ^ 2 := by fun_prop
      have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    refine le_of_tendsto_of_tendsto (hlim _) ((hlim _).const_mul _) ?_
    filter_upwards [self_mem_nhdsWithin] with ε h using hε ε h
  have hcl : closure {x : ℂ | 0 < x.re} = {x | 0 ≤ x.re} := closure_setOfPred_lt_re 0
  have hwc : ContinuousOn w {x | 0 ≤ x.re} := hcl ▸ hw.continuousOn
  have hlim : Tendsto (fun x : ℝ ↦ Real.exp C * ‖w x‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] 0) (𝓝[{x : ℂ | 0 ≤ x.re}] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa using (continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      · filter_upwards [self_mem_nhdsWithin] with x hx
        simpa using (le_of_lt hx : (0 : ℝ) ≤ x)
    have h2 := (hwc 0 (by simp)).tendsto.comp h1
    simpa [h0] using (h2.norm.pow 2).const_mul (Real.exp C)
  have hle : ‖w x₀‖ ^ 2 ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioc_mem_nhdsGT hx₀] with x hx using key x hx.1 hx.2
  simpa using hle.antisymm (by positivity)

end Coulomb

end
