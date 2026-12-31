/-
Copyright (c) 2026 Will Cook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Cook
-/
module

public import CoulombFloer.DiskLemmas
public import CoulombFloer.Model
public import CoulombFloer.OneVertex
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Instances.ZMultiples
public import Mathlib.Tactic

/-!
# The argument principle on the closed disk

A function that is continuous on the closed disk, holomorphic in the open disk and without zeros on
the circle turns around `0` along the circle as often as it has zeros, if all zeros are simple. The
function need not be differentiable at the circle, since the boundary of a holomorphic triangle has
corners. If the three arcs of the circle go to three curves in `ℂ*`, each of which is a section of
`log|·|`, the number of turns is determined by the corners. This gives the change of weight along a
triangle, which is used in Section 7 of the paper.

## Main definitions

* `Coulomb.Turns`: the number of turns of a function around `0` along the unit circle.

## Main statements

* `Coulomb.turns_of_simple_zeros`: the number of turns is the number of zeros.
* `Coulomb.turns_eq_of_corners`: the number of turns from the corners of a triangle.
* `Coulomb.wt_eq_add_matterNo`: for one vertex with `d = 1`, a triangle adds one dot for each point
  where it meets the framing divisor.
-/

@[expose] public noncomputable section

open Set
open scoped Real

namespace Coulomb

variable {G : FramedQuiver} {stop : ℝ} {c₁ c₂ c₃ : Config G} {L₁ : Wrapped stop c₁}
  {L₂ : Wrapped stop c₂} {L₃ : Wrapped stop c₃} {D₁₂ D₂₃ D₁₃ : WDiag G} {T : DiskData G}

/-- The point `exp (i t)` of the unit circle. -/
def circ (t : ℝ) : ℂ := Complex.exp (t * Complex.I)

theorem norm_circ (t : ℝ) : ‖circ t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

theorem circ_mem_sphere (t : ℝ) : circ t ∈ Metric.sphere (0 : ℂ) 1 := by simp [norm_circ]

theorem circ_mem_𝔻c (t : ℝ) : circ t ∈ 𝔻c := by simp [𝔻c, norm_circ]

theorem continuous_circ : Continuous circ := by unfold circ; fun_prop

theorem circ_two_pi : circ (2 * π) = circ 0 := by simp [circ]

/-- Along the unit circle, counterclockwise, the function `f` has no zero and turns `n` times
around `0`. -/
def Turns (f : ℂ → ℂ) (n : ℤ) : Prop :=
  ∃ θ : ℝ → ℝ, Continuous θ ∧
    (∀ t, f (circ t) = ‖f (circ t)‖ * Complex.exp (θ t * Complex.I)) ∧
    (∀ t, f (circ t) ≠ 0) ∧ θ (2 * π) - θ 0 = 2 * π * n

theorem Turns.congr {f g : ℂ → ℂ} {n : ℤ} (h : Turns f n) (hg : ∀ t, g (circ t) = f (circ t)) :
    Turns g n := by
  obtain ⟨θ, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨θ, h₁, fun t ↦ by rw [hg, ← h₂], fun t ↦ hg t ▸ h₃ t, h₄⟩

theorem Turns.mul {f g : ℂ → ℂ} {m n : ℤ} (hf : Turns f m) (hg : Turns g n) :
    Turns (fun z ↦ f z * g z) (m + n) := by
  obtain ⟨θ, h₁, h₂, h₃, h₄⟩ := hf
  obtain ⟨φ, k₁, k₂, k₃, k₄⟩ := hg
  refine ⟨fun t ↦ θ t + φ t, h₁.add k₁, fun t ↦ ?_, fun t ↦ mul_ne_zero (h₃ t) (k₃ t), ?_⟩
  · beta_reduce
    conv_lhs => rw [h₂ t, k₂ t]
    rw [norm_mul]
    push_cast
    rw [add_mul, Complex.exp_add]
    ring
  · push_cast
    linarith

/-- The point of the closed disk that is nearest to `z`. -/
def toDisk (z : ℂ) : ℂ := z / (max 1 ‖z‖ : ℝ)

theorem toDisk_mem (z : ℂ) : toDisk z ∈ 𝔻c := by
  have h : 0 < max 1 ‖z‖ := lt_max_of_lt_left one_pos
  simp only [toDisk, 𝔻c, mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos h]
  exact (div_le_one h).2 (le_max_right _ _)

theorem toDisk_circ (t : ℝ) : toDisk (circ t) = circ t := by simp [toDisk, norm_circ]

theorem continuous_toDisk : Continuous toDisk := by
  refine Continuous.div continuous_id (by fun_prop) fun z ↦ ?_
  exact Complex.ofReal_ne_zero.2 (lt_max_of_lt_left one_pos).ne'

/-- A continuous function without zeros on the closed disk does not turn around `0` along the
circle, since its argument is a continuous function on the disk. -/
theorem turns_of_ne_zero {f : ℂ → ℂ} (hf : ContinuousOn f 𝔻c) (h0 : ∀ z ∈ 𝔻c, f z ≠ 0) :
    Turns f 0 := by
  have hc : Continuous fun z ↦ f (toDisk z) := hf.comp_continuous continuous_toDisk toDisk_mem
  have hn : ∀ z, f (toDisk z) ≠ 0 := fun z ↦ h0 _ (toDisk_mem z)
  have hq : Continuous fun z ↦ f (toDisk z) / (‖f (toDisk z)‖ : ℂ) :=
    hc.div (Complex.continuous_ofReal.comp hc.norm) fun z ↦ by simpa using hn z
  have hu : ∀ z, f (toDisk z) / (‖f (toDisk z)‖ : ℂ) ∈ Submonoid.unitSphere ℂ := fun z ↦ by
    simp [Submonoid.unitSphere, hn z]
  let F : C(ℂ, Circle) := ⟨fun z ↦ ⟨_, hu z⟩, hq.subtype_mk hu⟩
  obtain ⟨Θ, ⟨-, hΘ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts F 0
    (Complex.arg (F 0)) (Circle.exp_arg _)
  refine ⟨fun t ↦ Θ (circ t), Θ.continuous.comp continuous_circ, fun t ↦ ?_,
    fun t ↦ h0 _ (circ_mem_𝔻c t), by simp [circ_two_pi]⟩
  have h : (Circle.exp (Θ (circ t)) : ℂ) = f (toDisk (circ t)) / ‖f (toDisk (circ t))‖ :=
    congrArg Subtype.val (congrFun hΘ (circ t))
  rw [Circle.coe_exp, toDisk_circ] at h
  rw [h, mul_div_cancel₀]
  simpa using h0 _ (circ_mem_𝔻c t)

/-- The function `z - z₀`, for `z₀` in the open disk, turns once around `0`. -/
theorem turns_sub {z₀ : ℂ} (h : z₀ ∈ 𝔻) : Turns (fun z ↦ z - z₀) 1 := by
  have hz : ‖z₀‖ < 1 := by simpa [𝔻] using h
  have hs : ∀ t, 1 - z₀ * circ (-t) ∈ Complex.slitPlane := fun t ↦ by
    refine Or.inl ?_
    have := (Complex.re_le_norm (z₀ * circ (-t))).trans_eq (by rw [norm_mul, norm_circ, mul_one])
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have hm : ∀ t, circ t - z₀ = circ t * (1 - z₀ * circ (-t)) := fun t ↦ by
    have : circ t * circ (-t) = 1 := by simp [circ, ← Complex.exp_add]
    linear_combination z₀ * this
  refine ⟨fun t ↦ t + Complex.arg (1 - z₀ * circ (-t)), ?_, fun t ↦ ?_, fun t ↦ ?_, ?_⟩
  · refine continuous_id.add (continuous_iff_continuousAt.2 fun t ↦ ?_)
    refine (Complex.continuousAt_arg (hs t)).comp (f := fun t ↦ 1 - z₀ * circ (-t)) ?_
    exact (continuous_const.sub (continuous_const.mul
      (continuous_circ.comp continuous_neg))).continuousAt
  · beta_reduce
    rw [hm, norm_mul, norm_circ, one_mul]
    push_cast
    rw [add_mul, Complex.exp_add]
    have := Complex.norm_mul_exp_arg_mul_I (1 - z₀ * circ (-t))
    rw [show Complex.exp (t * Complex.I) = circ t from rfl]
    linear_combination (-circ t) * this
  · beta_reduce
    rw [hm]
    exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.slitPlane_ne_zero (hs t))
  · have : circ (-(2 * π)) = circ (-0) := by simp [circ, Complex.exp_neg]
    simp [this]

/-- **The argument principle for simple zeros.** The function `f` is holomorphic in the open disk
and continuous on the closed disk. It turns around `0` along the circle as often as it has zeros in
the open disk. -/
theorem turns_of_simple_zeros {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f 𝔻)
    (h : ∀ z ∈ Metric.sphere (0 : ℂ) 1, f z ≠ 0)
    (hs : ∀ z ∈ 𝔻, f z = 0 → deriv f z ≠ 0) : Turns f {z ∈ 𝔻 | f z = 0}.ncard := by
  have hfin := finite_zeros_of_diffContOnCl hf h
  generalize hn : {z ∈ 𝔻 | f z = 0}.ncard = n
  induction n generalizing f with
  | zero =>
    have he := (ncard_eq_zero hfin).1 hn
    refine turns_of_ne_zero (closure_𝔻 ▸ hf.continuousOn) fun z hz h0 ↦ ?_
    rcases (Metric.mem_closedBall.1 hz).lt_or_eq with h' | h'
    · exact (he ▸ (⟨h', h0⟩ : z ∈ {z ∈ 𝔻 | f z = 0}) : z ∈ (∅ : Set ℂ))
    · exact h z h' h0
  | succ n ih =>
    obtain ⟨z₀, hz₀, h0⟩ : {z ∈ 𝔻 | f z = 0}.Nonempty := by
      rw [← ncard_pos hfin]
      omega
    have hU : 𝔻 ∈ nhds z₀ := isOpen_𝔻.mem_nhds hz₀
    have hd : DifferentiableOn ℂ (dslope f z₀) 𝔻 :=
      (Complex.differentiableOn_dslope hU).2 hf.differentiableOn
    have hm : ∀ z, f z = (z - z₀) * dslope f z₀ z := fun z ↦ by
      have := sub_smul_dslope f z₀ z
      rw [h0, sub_zero, smul_eq_mul] at this
      exact this.symm
    have hne : dslope f z₀ z₀ ≠ 0 := by
      rw [dslope_same]
      exact hs z₀ hz₀ h0
    have hg : DiffContOnCl ℂ (dslope f z₀) 𝔻 := by
      refine ⟨hd, ?_⟩
      exact (continuousOn_dslope (Filter.mem_of_superset hU subset_closure)).2
        ⟨hf.continuousOn, hf.differentiableOn.differentiableAt hU⟩
    have hz : {z ∈ 𝔻 | dslope f z₀ z = 0} = {z ∈ 𝔻 | f z = 0} \ {z₀} := by
      ext z
      constructor
      · rintro ⟨hz, e⟩
        exact ⟨⟨hz, by rw [hm, e, mul_zero]⟩, fun e' ↦ hne ((e' : z = z₀) ▸ e)⟩
      · rintro ⟨⟨hz, e⟩, e'⟩
        rw [hm] at e
        exact ⟨hz, (mul_eq_zero.1 e).resolve_left (sub_ne_zero.2 e')⟩
    have := (turns_sub hz₀).mul (ih hg (fun z hz' e ↦ h z hz' (by rw [hm, e, mul_zero]))
      (fun z hz' e ↦ ?_) (hz ▸ hfin.sdiff) ?_)
    · rw [show ((n + 1 : ℕ) : ℤ) = 1 + n by push_cast; ring]
      exact this.congr fun t ↦ hm _
    · have hd' := (hd.differentiableAt (isOpen_𝔻.mem_nhds hz')).hasDerivAt
      have h₁ := ((hasDerivAt_id z).sub_const z₀).mul hd'
      have h₂ : deriv f z = 1 * dslope f z₀ z + (z - z₀) * deriv (dslope f z₀) z := by
        exact (congrArg (fun F ↦ deriv F z) (funext hm)).trans h₁.deriv
      intro e'
      refine hs z hz' (by rw [hm, e, mul_zero]) ?_
      rw [h₂, e, e', mul_zero, mul_zero, add_zero]
    · rw [hz, ncard_sdiff_singleton_of_mem (show z₀ ∈ {z ∈ 𝔻 | f z = 0} from ⟨hz₀, h0⟩), hn,
        Nat.add_sub_cancel]

/-- A continuous function on an interval whose values are multiples of `2π` is constant. -/
theorem eq_of_forall_mem_zmultiples {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hφ : ContinuousOn φ (Icc a b)) (h : ∀ t ∈ Icc a b, ∃ m : ℤ, φ t = 2 * π * m) : φ a = φ b := by
  refine isPreconnected_Icc.constant_of_mapsTo (T := (AddSubgroup.zmultiples (2 * π) : Set ℝ))
    ⟨inferInstanceAs (DiscreteTopology (AddSubgroup.zmultiples (2 * π)))⟩ hφ (fun t ht ↦ ?_)
    (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
  obtain ⟨m, hm⟩ := h t ht
  exact AddSubgroup.mem_zmultiples_iff.2 ⟨m, by rw [hm, zsmul_eq_mul, mul_comm]⟩

/-- Along an arc that goes to the curve `{exp (r + i h r)}`, the argument of `f` changes by the
change of `h` at `log|f|`. -/
theorem arg_sub_eq {f : ℂ → ℂ} {θ h : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hθ : Continuous θ)
    (hf : ContinuousOn f 𝔻c) (hh : Continuous h) (h0 : ∀ t, f (circ t) ≠ 0)
    (hθf : ∀ t, f (circ t) = ‖f (circ t)‖ * Complex.exp (θ t * Complex.I))
    (hL : ∀ t ∈ Icc a b, ∃ r : ℝ, f (circ t) = Complex.exp (r + h r * Complex.I)) :
    θ b - θ a = h (Real.log ‖f (circ b)‖) - h (Real.log ‖f (circ a)‖) := by
  have hc : Continuous fun t ↦ Real.log ‖f (circ t)‖ :=
    (hf.comp_continuous continuous_circ circ_mem_𝔻c).norm.log fun t ↦ norm_ne_zero_iff.2 (h0 t)
  have := eq_of_forall_mem_zmultiples (φ := fun t ↦ θ t - h (Real.log ‖f (circ t)‖)) hab
    (hθ.sub (hh.comp hc)).continuousOn fun t ht ↦ by
      obtain ⟨r, hr⟩ := hL t ht
      have hn : Real.log ‖f (circ t)‖ = r := by simp [hr, Complex.norm_exp]
      have h₁ : f (circ t) = Complex.exp ((r : ℝ) + θ t * Complex.I) := by
        rw [hθf t, Complex.exp_add, ← Complex.ofReal_exp, ← hn,
          Real.exp_log (norm_pos_iff.2 (h0 t))]
      rw [hn]
      exact (exp_add_mul_I_inj (h₁.symm.trans hr)).2
  beta_reduce at this
  linarith

/-- **The number of turns from the corners.** The three arcs of the circle go to the curves
`{exp (r + i h_k r)}`. At the corners the first curve is `2π w` behind the second one, with
`w = w₁₂, w₂₃` at the inputs and `w = w₁₃` at the output. Then `f` turns `w₁₃ - w₁₂ - w₂₃` times
around `0`. -/
theorem turns_eq_of_corners {f : ℂ → ℂ} {n : ℤ} (hf : ContinuousOn f 𝔻c) (hn : Turns f n)
    {h₁ h₂ h₃ : ℝ → ℝ} (c₁ : Continuous h₁) (c₂ : Continuous h₂) (c₃ : Continuous h₃)
    (a₁ : ∀ z ∈ arc 0 (2 * π / 3), ∃ r : ℝ, f z = Complex.exp (r + h₁ r * Complex.I))
    (a₂ : ∀ z ∈ arc (2 * π / 3) (4 * π / 3), ∃ r : ℝ, f z = Complex.exp (r + h₂ r * Complex.I))
    (a₃ : ∀ z ∈ arc (4 * π / 3) (2 * π), ∃ r : ℝ, f z = Complex.exp (r + h₃ r * Complex.I))
    {r₁₂ r₂₃ r₁₃ : ℝ} {w₁₂ w₂₃ w₁₃ : ℤ}
    (k₁₃ : f (circ 0) = Complex.exp (r₁₃ + h₁ r₁₃ * Complex.I))
    (k₁₂ : f (circ (2 * π / 3)) = Complex.exp (r₁₂ + h₁ r₁₂ * Complex.I))
    (k₂₃ : f (circ (4 * π / 3)) = Complex.exp (r₂₃ + h₂ r₂₃ * Complex.I))
    (e₁₂ : h₁ r₁₂ = h₂ r₁₂ - 2 * π * w₁₂) (e₂₃ : h₂ r₂₃ = h₃ r₂₃ - 2 * π * w₂₃)
    (e₁₃ : h₁ r₁₃ = h₃ r₁₃ - 2 * π * w₁₃) : w₁₃ = w₁₂ + w₂₃ + n := by
  obtain ⟨θ, hθ, hθf, h0, hn⟩ := hn
  have hp := Real.pi_pos
  have b₁ := arg_sub_eq (a := 0) (b := 2 * π / 3) (by linarith) hθ hf c₁ h0 hθf
    fun t ht ↦ a₁ _ ⟨t, ht, rfl⟩
  have b₂ := arg_sub_eq (a := 2 * π / 3) (b := 4 * π / 3) (by linarith) hθ hf c₂ h0 hθf
    fun t ht ↦ a₂ _ ⟨t, ht, rfl⟩
  have b₃ := arg_sub_eq (a := 4 * π / 3) (b := 2 * π) (by linarith) hθ hf c₃ h0 hθf
    fun t ht ↦ a₃ _ ⟨t, ht, rfl⟩
  have hl : ∀ {t r x : ℝ}, f (circ t) = Complex.exp (r + x * Complex.I) →
      Real.log ‖f (circ t)‖ = r := fun h ↦ by simp [h, Complex.norm_exp]
  rw [circ_two_pi, hl k₁₃, hl k₂₃] at b₃
  rw [hl k₁₂, hl k₂₃] at b₂
  rw [hl k₁₂, hl k₁₃] at b₁
  have h : 2 * π * (w₁₃ : ℝ) = 2 * π * (w₁₂ + w₂₃ + n) := by linarith
  exact_mod_cast mul_left_cancel₀ (by positivity) h

/-! ### The weight of a triangle -/

open Polynomial in
/-- **The weight of the output of a triangle**, for one vertex with `d = 1` and any red points. The
output has the dots of the two inputs, and one more dot for each point where the triangle meets the
framing divisor, as in Figure 1(c). The function `u` on the disk is zero exactly at these points, so
its number of turns along the boundary is `T · H_matter`. The corners give the weights, which are
counted in clockwise turns. -/
theorem wt_eq_add_matterNo (hn : G.n = 1) (hd : ∀ i, G.d i = 1)
    (hT : IsTriangle L₁ L₂ L₃ D₁₂ D₂₃ D₁₃ T) (p : Strand G) :
    D₁₃.wt p = D₁₂.wt p + D₂₃.wt (D₁₂.toDiag.act p) + matterNo T := by
  have hi : ∀ i j : Fin G.n, i = j := fun i j ↦ Fin.ext (by omega)
  have hs : ∀ q, q = p := fun q ↦ strand_eq_of_one hn hd q p
  have hQ : ∀ z, T.Q p.1 z = C ((T.Q p.1 z).coeff 0) := fun z ↦ by
    have := (degree_lt_iff_coeff_zero _ _).1 (hd p.1 ▸ hT.degree_lt p.1 z)
    ext k
    rcases k with _ | k
    · simp
    · rw [this _ (by omega), coeff_C_succ]
  have hon : ∀ {c : Config G} {L : Wrapped stop c} {z : ℂ} {ρ r : Strand G → ℝ}, z ∈ 𝔻c →
      T.On z L ρ r → (T.Q p.1 z).coeff 0 = Complex.exp (r p + L.h p (r p) * Complex.I) := by
    intro c L z ρ r hz h
    have h₁ := h.fibre p
    obtain ⟨hm, hN⟩ := hT.monic p.1 z hz
    rw [hQ z, hm.eq_X_add_C (hN.trans (hd _))] at h₁
    have h₂ : (T.Q p.1 z).coeff 0 = L.u r p := by simpa using h₁
    exact h₂
  have harc : ∀ {a b : ℝ} {z : ℂ}, z ∈ arc a b → z ∈ 𝔻c := by
    rintro a b _ ⟨t, -, rfl⟩
    exact circ_mem_𝔻c t
  have hz : ∀ z ∈ 𝔻, matterFn T z = 0 ↔ (T.Q p.1 z).coeff 0 = 0 := fun z hz ↦ by
    have hc := 𝔻_subset_𝔻c hz
    rw [matterFn_eq_zero_iff fun i ↦ (hT.monic i z hc).1]
    constructor
    · rintro (⟨r, hr⟩ | ⟨i, j, ha, -⟩)
      · have := hT.red r z hz hr
        rw [hi (G.redLab r) p.1, hQ z, IsRoot.def, eval_C] at this
        exact this
      · exact absurd (hi i j ▸ ha) (G.irrefl _)
    · intro h0
      obtain ⟨hm, hN⟩ := hT.monic p.1 z hc
      have hy : (T.P p.1 z).IsRoot (-(T.P p.1 z).coeff 0) := by
        conv_lhs => rw [hm.eq_X_add_C (hN.trans (hd _))]
        simp
      rcases hT.zeros p.1 z hz _ hy (by rw [hQ z, h0]; simp) with ⟨r, hr, e⟩ | ⟨j, ha, -⟩
      · exact Or.inl ⟨r, by rwa [hr, ← e]⟩
      · rw [hi j p.1, or_self] at ha
        exact absurd ha (G.irrefl _)
  have hsim : ∀ z ∈ 𝔻, (T.Q p.1 z).coeff 0 = 0 → deriv (fun w ↦ (T.Q p.1 w).coeff 0) z ≠ 0 := by
    have := hT.simple p.1
    simpa [hd] using this
  have hturn := turns_of_simple_zeros (hT.holo p.1 0).2 (fun z hz ↦ ?_) hsim
  · have hset : {z ∈ 𝔻 | (T.Q p.1 z).coeff 0 = 0} = {z ∈ 𝔻 | matterFn T z = 0} :=
      ext fun z ↦ and_congr_right fun h ↦ (hz z h).symm
    rw [hset] at hturn
    obtain ⟨ρ₁₃, r₁₃, o₁₃, m₁₃⟩ := hT.corner₁₃
    obtain ⟨ρ₁₂, r₁₂, o₁₂, m₁₂⟩ := hT.corner₁₂
    obtain ⟨ρ₂₃, r₂₃, o₂₃, m₂₃⟩ := hT.corner₂₃
    have e₁₃ := m₁₃.fibre p
    have e₁₂ := m₁₂.fibre p
    have e₂₃ := m₂₃.fibre p
    rw [hs (Diag.act _ p)] at e₁₃ e₁₂ e₂₃
    have z₁₃ : circ 0 = 1 := by simp [circ]
    have z₁₂ : circ (2 * π / 3) = Complex.exp (2 * π / 3 * Complex.I) := by simp [circ]
    have z₂₃ : circ (4 * π / 3) = Complex.exp (4 * π / 3 * Complex.I) := by simp [circ]
    rw [← z₁₃] at o₁₃
    rw [← z₁₂] at o₁₂
    rw [← z₂₃] at o₂₃
    have := turns_eq_of_corners (closure_𝔻 ▸ (hT.holo p.1 0).2.continuousOn) hturn
      (L₁.contDiff_h p).continuous (L₂.contDiff_h p).continuous (L₃.contDiff_h p).continuous
      (fun z hz ↦ have ⟨_, r, h⟩ := hT.arc₁ z hz; ⟨r p, hon (harc hz) h⟩)
      (fun z hz ↦ have ⟨_, r, h⟩ := hT.arc₂ z hz; ⟨r p, hon (harc hz) h⟩)
      (fun z hz ↦ have ⟨_, r, h⟩ := hT.arc₃ z hz; ⟨r p, hon (harc hz) h⟩)
      (hon (circ_mem_𝔻c _) o₁₃) (hon (circ_mem_𝔻c _) o₁₂) (hon (circ_mem_𝔻c _) o₂₃)
      (w₁₂ := D₁₂.wt p) (w₂₃ := D₂₃.wt p) (w₁₃ := D₁₃.wt p)
      (by exact_mod_cast e₁₂) (by exact_mod_cast e₂₃) (by exact_mod_cast e₁₃)
    rw [hs (Diag.act _ p), matterNo]
    exact_mod_cast this
  · have hc : z ∈ 𝔻c := Metric.sphere_subset_closedBall hz
    obtain h | h | h := mem_arc_of_mem_sphere hz
    · obtain ⟨ρ, r, h⟩ := hT.arc₁ z h
      rw [hon hc h]
      exact Complex.exp_ne_zero _
    · obtain ⟨ρ, r, h⟩ := hT.arc₂ z h
      rw [hon hc h]
      exact Complex.exp_ne_zero _
    · obtain ⟨ρ, r, h⟩ := hT.arc₃ z h
      rw [hon hc h]
      exact Complex.exp_ne_zero _

end Coulomb

end
