/-
Copyright (c) 2026 Will Cook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Cook
-/
module

public import CoulombFloer.DiagramCrossings
public import CoulombFloer.Uniqueness
public import CoulombFloer.Winding
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Local calculations in Sections 5 and 6

The cylinder triangle and winding test are separate from the calculations on the lifts.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Real Topology ContDiff

namespace Coulomb

/-- Opposite signs give existence. Positive derivatives at the zeros ensure uniqueness. -/
theorem existsUnique_of_ends {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (h : ∀ x, f x = 0 → 0 < deriv f x) {a b : ℝ} (hab : a ≤ b)
    (ha : f a ≤ 0) (hb : 0 ≤ f b) : ∃! x, f x = 0 := by
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc hab hf.continuous.continuousOn
    (show (0 : ℝ) ∈ Icc (f a) (f b) from ⟨ha, hb⟩)
  exact ⟨x, hx, fun _ hy ↦ eq_of_zero_of_deriv_pos hf h hy hx⟩

/-- The two possible vertical slices of the open region between three lifts. -/
def liftedRegion (g₁ g₂ g₃ : ℝ → ℝ) (a b : ℝ) : Set (ℝ × ℝ) :=
  {x | (x.1 ∈ Ioo b a ∧ x.2 ∈ Ioo (max (g₁ x.1) (g₃ x.1)) (g₂ x.1)) ∨
    (x.1 ∈ Ioo a b ∧ x.2 ∈ Ioo (g₂ x.1) (min (g₁ x.1) (g₃ x.1)))}

theorem liftedRegion_empty (g₁ g₂ g₃ : ℝ → ℝ) (a : ℝ) : liftedRegion g₁ g₂ g₃ a a = ∅ := by
  simp [liftedRegion]

/-- Boundary values and inputs of a cylinder triangle, in counterclockwise order. -/
def BaseTriangle (g₁ g₂ g₃ : ℝ → ℝ) (x y : ℂ) (f : ℂ → ℂ) : Prop :=
  DiffContOnCl ℂ f 𝔻 ∧ (∀ z ∈ 𝔻c, f z ≠ 0) ∧
  (∀ z ∈ arc 0 (2 * π / 3), f z ∈ argCurve g₁) ∧
  (∀ z ∈ arc (2 * π / 3) (4 * π / 3), f z ∈ argCurve g₂) ∧
  (∀ z ∈ arc (4 * π / 3) (2 * π), f z ∈ argCurve g₃) ∧
  f (Complex.exp (2 * π / 3 * Complex.I)) = x ∧
  f (Complex.exp (4 * π / 3 * Complex.I)) = y

/-- The order on two lifted curves, tested at every translate. -/
def PositiveCurve (g h : ℝ → ℝ) : Prop :=
  ∀ r, ∀ n : ℤ, g r - h r = 2 * π * n → deriv h r < deriv g r

/-- Lemma 5.3 for smooth conical graphs. Equality means equality on the closed disk. -/
def BaseTriangleExistsUnique : Prop :=
  ∀ g₁ g₂ g₃ : ℝ → ℝ,
    (∀ g ∈ ({g₁, g₂, g₃} : Set (ℝ → ℝ)), ContDiff ℝ ∞ g ∧
      ∃ a b R, (∀ r ≤ -R, g r = a) ∧ ∀ r ≥ R, g r = b) →
    PositiveCurve g₁ g₂ → PositiveCurve g₂ g₃ → PositiveCurve g₁ g₃ →
    ∀ x ∈ argCurve g₁ ∩ argCurve g₂, ∀ y ∈ argCurve g₂ ∩ argCurve g₃,
      ∃ f, BaseTriangle g₁ g₂ g₃ x y f ∧
        ∀ f', BaseTriangle g₁ g₂ g₃ x y f' → EqOn f f' 𝔻c

/-- The signs record the order of the two chosen lifts on successive sides. -/
def BigonSigns (a b c : Bool) : Prop := a = c ∧ a ≠ b

theorem bigonSigns_iff (a b c : Bool) : BigonSigns a b c ↔ a ≠ b ∧ b ≠ c := by
  unfold BigonSigns
  cases a <;> cases b <;> cases c <;> decide

/-- The winding assertion for one pair of lifts in the proof of the diagonal test.
The corner signs are the inequalities obtained from the positive crossings. -/
def DiagonalTurns : Prop :=
  ∀ (h : ℂ → ℂ) (a b c : Bool), ContinuousOn h 𝔻c →
    (∀ z ∈ arc 0 (2 * π / 3), (h z).re = 0 → if a then 0 < (h z).im else (h z).im < 0) →
    (∀ z ∈ arc (2 * π / 3) (4 * π / 3), (h z).re = 0 →
      if b then 0 < (h z).im else (h z).im < 0) →
    (∀ z ∈ arc (4 * π / 3) (2 * π), (h z).re = 0 →
      if c then 0 < (h z).im else (h z).im < 0) →
    (a ≠ b → if a then (h (circ (2 * π / 3))).re < 0 else 0 < (h (circ (2 * π / 3))).re) →
    (b ≠ c → if b then (h (circ (4 * π / 3))).re < 0 else 0 < (h (circ (4 * π / 3))).re) →
    (a ≠ c → if a then (h (circ 0)).re < 0 else 0 < (h (circ 0)).re) →
    Turns h (if a = c ∧ a ≠ b then 1 else 0)

/-- The potential of a closed affine embedding. -/
def algebraicPotential {X E : Type*} [NormedAddCommGroup E] (ξ : X → E) (x : X) : ℝ :=
  Real.log (1 + ‖ξ x‖ ^ 2)

/-- The form in local coordinates, on a tangent vector. -/
def liouvilleForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → ℝ) (J : E → E → E) (x v : E) : ℝ :=
  -fderiv ℝ φ x (J x v)

/-- The potential on the divisor complement. -/
def divisorPotential {X : Type*} (φ : X → ℝ) (χ : ℝ → ℝ) (f : X → ℂ) (x : X) : ℝ :=
  φ x + χ (-Real.log ‖f x‖)

theorem divisorPotential_eq {X : Type*} (φ : X → ℝ) {χ : ℝ → ℝ} {f : X → ℂ}
    {ε : ℝ} (hε : 0 < ε) (hχ : ∀ r ≤ Real.log (1 / ε), χ r = 0)
    {x : X} (hx : ε ≤ ‖f x‖) : divisorPotential φ χ f x = φ x := by
  have h := Real.log_le_log hε hx
  rw [divisorPotential, hχ _ (by rw [one_div, Real.log_inv]; linarith), add_zero]

theorem divisorPotential_levels {X : Type*} (φ : X → ℝ) {χ : ℝ → ℝ} {f : X → ℂ}
    {ε : ℝ} (hε : 0 < ε) (hχ : ∀ r ≤ Real.log (1 / ε), χ r = 0)
    {x : X} (hx : ε ≤ ‖f x‖) (C : ℝ) :
    (divisorPotential φ χ f x ≤ C ↔ φ x ≤ C) ∧ (divisorPotential φ χ f x = C ↔ φ x = C) := by
  rw [divisorPotential_eq φ hε hχ hx]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- Coefficient of a single negative logarithmic differential in a normal crossings chart. -/
def logCoeff (k k' b s t : ℝ) : ℝ := (1 - t) * (2 * k + s * b) + 2 * t * k'

/-- A uniform bound on a contributing coordinate. In the second case the cutoff has
reached its positive final slope. -/
theorem logCoeff_lower {k k' b s t ν : ℝ} (hk' : 1 ≤ k') (ht : t ∈ Icc 0 1)
    (h : (1 ≤ k ∧ -1 ≤ s * b) ∨ (k = 0 ∧ s = ν ∧ 1 ≤ b ∧ 0 < ν)) :
    min 1 ν ≤ logCoeff k k' b s t := by
  have h₁ : min 1 ν ≤ 2 * k + s * b := by
    rcases h with ⟨hk, hs⟩ | ⟨hk, hs, hb, hν⟩
    · exact (min_le_left _ _).trans (by linarith)
    · rw [hk, hs, mul_zero, zero_add]
      exact (min_le_right _ _).trans (le_mul_of_one_le_right hν.le hb)
  have h₂ : min 1 ν ≤ 2 * k' := (min_le_left _ _).trans (by linarith)
  unfold logCoeff
  linarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht.2), mul_le_mul_of_nonneg_left h₂ ht.1]

/-- The divergence condition for a chosen minimum speed. -/
def CofinalSpeed (v : ℝ → ℝ) : Prop :=
  Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, v t) atTop atTop

theorem cofinalSpeed_congr {v w : ℝ → ℝ} (h : ∀ t, v t = w t) :
    CofinalSpeed v ↔ CofinalSpeed w := by rw [funext h]

/-- The product cutting out the walls of Section 5.5. The root pairs are ordered. -/
def wallProduct (G : FramedQuiver) (y : Strand G → ℂ) : ℂ :=
  (∏ p : Strand G, ∏ q : Strand G,
    if p.1 = q.1 ∧ p ≠ q then 1 - y p / y q else 1) *
  (∏ p : Strand G, ∏ q : Strand G, if G.arr p.1 q.1 then 1 - y p / y q else 1) *
  ∏ p : Strand G, ∏ r : G.Red, if G.redLab r = p.1 then 1 - G.a r / y p else 1

theorem no_uniform_lower_of_tendsto_zero {v : ℕ → ℝ} (h : Tendsto v atTop (𝓝 0)) :
    ¬ ∃ ε > 0, ∀ n, ε ≤ v n := by
  rintro ⟨ε, hε, hv⟩
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds hε)).exists
  exact (hv n).not_gt hn

/-! ### The two degrees of Section 6 -/

variable {G : FramedQuiver}

/-- The equivariant grading uses the product of the base coordinates of a single label. -/
def vertexProduct (y : Strand G → ℂ) (i : Fin G.n) : ℂ :=
  ∏ a : Fin (G.d i), y ⟨i, a⟩

theorem vertexProduct_ne_zero {y : Strand G → ℂ} (hy : ∀ p, y p ≠ 0) (i : Fin G.n) :
    vertexProduct y i ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hy _

/-- Twice the degree, to keep the two half-integral terms integral. -/
def WDiag.twiceQ (D : WDiag G) (c c' : Config G) : ℤ :=
  2 * (∑ p : Strand G, (D.wt p : ℤ)) - 2 * (D.toDiag.sameCross c c' : ℤ) +
  (∑ x ∈ strandPairs G, if G.arr x.1.1 x.2.1 ∨ G.arr x.2.1 x.1.1 then
    (D.toDiag.cross c c' x.1 x.2 : ℤ) else 0) +
  ∑ p : Strand G, ∑ r : G.Red, if G.redLab r = p.1 then
    (D.toDiag.crossRed c c' p r : ℤ) else 0

/-- Signed passages of one strand through the cut, with the cut in the lower end of
each half-open interval. -/
def Diag.cutCount (D : Diag G) (c c' : Config G) (cut : ℝ) (p : Strand G) : ℤ :=
  level (D.top c' p - cut) - level (c.ang p - cut)

/-- Rule 6, summed over all strands of label i. -/
def Diag.vertexDegree (D : Diag G) (c c' : Config G) (cut : ℝ) (i : Fin G.n) : ℤ :=
  ∑ a : Fin (G.d i), D.cutCount c c' cut ⟨i, a⟩

theorem Diag.cutCount_comp (D E : Diag G) (c₁ c₂ c₃ : Config G) (cut : ℝ) (p : Strand G) :
    (D.comp E).cutCount c₁ c₃ cut p =
      D.cutCount c₁ c₂ cut p + E.cutCount c₂ c₃ cut (D.act p) := by
  unfold cutCount
  rw [top_comp, add_sub_right_comm, level_add_int]
  have h : D.top c₂ p - cut = c₂.ang (D.act p) - cut + 2 * π * D.wind p := by
    unfold top
    ring
  rw [h, level_add_int]
  ring

theorem Diag.vertexDegree_comp (D E : Diag G) (c₁ c₂ c₃ : Config G) (cut : ℝ) (i : Fin G.n) :
    (D.comp E).vertexDegree c₁ c₃ cut i =
      D.vertexDegree c₁ c₂ cut i + E.vertexDegree c₂ c₃ cut i := by
  simp only [vertexDegree, cutCount_comp D E c₁ c₂ c₃, Finset.sum_add_distrib]
  exact congrArg (_ + ·) (Equiv.sum_comp (D.perm i)
    (fun a ↦ E.cutCount c₂ c₃ cut ⟨i, a⟩))

/-- Correction of a change of argument by the two chosen endpoint arguments. -/
def correctedDegree (change start finish : ℝ) : ℝ :=
  (change - finish + start) / (2 * π)

theorem correctedDegree_add (x y a b c : ℝ) :
    correctedDegree x a b + correctedDegree y b c = correctedDegree (x + y) a c := by
  unfold correctedDegree
  ring

theorem correctedDegree_shift (x a b : ℝ) (m n : ℤ) :
    correctedDegree x (a + 2 * π * m) (b + 2 * π * n) =
      correctedDegree x a b + m - n := by
  unfold correctedDegree
  field_simp
  ring

theorem correctedDegree_closed (x a : ℝ) :
    correctedDegree x a a = x / (2 * π) := by simp [correctedDegree]

theorem correctedDegree_half_integral {x a b : ℝ} {m : ℤ} (h : x - b + a = π * m) :
    2 * correctedDegree x a b = m := by
  rw [correctedDegree, h]
  field_simp

theorem sinh_factor (Z : ℂ) :
    1 - Complex.exp (-Z) = Complex.exp (-(Z / 2)) * (2 * Complex.sinh (Z / 2)) := by
  rw [Complex.sinh, mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0), mul_sub,
    ← Complex.exp_add, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
    show -(Z / 2) + -(Z / 2) = -Z by ring]

theorem sinh_pair (Z : ℂ) :
    (1 - Complex.exp Z) * (1 - Complex.exp (-Z)) = -(2 * Complex.sinh (Z / 2)) ^ 2 := by
  have h := sinh_factor (-Z)
  rw [neg_neg, neg_div, neg_neg, Complex.sinh_neg] at h
  rw [h, sinh_factor, mul_mul_mul_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  ring

/-- The single-factor lemma after moving the two ends onto the imaginary axis. A lift in
the right half-plane runs from a lower to a higher interval. The left case is reversed.
The paths must miss the zeros of the hyperbolic sine. -/
def OneFactor : Prop :=
  ∀ (Z : ℝ → ℂ) (θ : ℝ → ℝ), ContinuousOn Z (Icc 0 1) → ContinuousOn θ (Icc 0 1) →
    (Z 0).re = 0 → (Z 1).re = 0 →
    (∀ t ∈ Icc (0 : ℝ) 1, let s := 2 * Complex.sinh (Z t / 2)
      s ≠ 0 ∧ s = ‖s‖ * Complex.exp (θ t * Complex.I)) →
    ((level (Z 0).im ≤ level (Z 1).im ∧ ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (Z t).re) ∨
     (level (Z 1).im ≤ level (Z 0).im ∧ ∀ t ∈ Icc (0 : ℝ) 1, (Z t).re ≤ 0)) →
    θ 1 - θ 0 = π * (level (Z 1).im - level (Z 0).im).natAbs

/-- The scalar kernel in the linearized triangle problem is zero. Only continuity of the
two boundary slopes at the output and their strict order there are needed. -/
theorem regular_triangle_kernel {f : ℂ → ℂ} {a b c : ℂ → ℝ}
    (hf : DiffContOnCl ℂ f 𝔻) (h₀ : f 1 = 0)
    (ha : ContinuousAt a 1) (hc : ContinuousAt c 1) (h : c 1 < a 1)
    (h₁ : ∀ z ∈ arc 0 (2 * π / 3), (f z).im = a z * (f z).re)
    (h₂ : ∀ z ∈ arc (2 * π / 3) (4 * π / 3), (f z).im = b z * (f z).re)
    (h₃ : ∀ z ∈ arc (4 * π / 3) (2 * π), (f z).im = c z * (f z).re) :
    ∀ z ∈ 𝔻c, f z = 0 := by
  obtain ⟨m, hm, hm'⟩ := exists_between h
  apply eq_zero_of_boundary hf h₀ (m := m)
  · intro z hz hz'
    apply Complex.ext
    · exact hz'
    · rcases mem_arc_of_mem_sphere hz with h | h | h
      · simp [h₁ z h, hz']
      · simp [h₂ z h, hz']
      · simp [h₃ z h, hz']
  · filter_upwards [eventually_mem_arc, ha.eventually (lt_mem_nhds hm')] with z hz hs hS him
    rw [h₁ z ((hz hS).1 him), ← sub_mul, mul_assoc]
    exact mul_nonneg (sub_nonneg.mpr hs.le) (mul_self_nonneg _)
  · filter_upwards [eventually_mem_arc, hc.eventually (gt_mem_nhds hm)] with z hz hs hS him
    rw [h₃ z ((hz hS).2 him), ← sub_mul, mul_assoc]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs.le) (mul_self_nonneg _)

/-- The derivative of the cutoff vanishes even at the endpoint of the interval on which
it is constant. -/
theorem cutoff_deriv_zero {χ : ℝ → ℝ} {x t : ℝ} (h : ∀ s ≤ t, χ s = 0)
    (hx : x ≤ t) (hd : DifferentiableAt ℝ χ x) : deriv χ x = 0 := by
  have h₀ : HasDerivWithinAt χ 0 (Iic x) x :=
    (hasDerivAt_const x (0 : ℝ)).hasDerivWithinAt.congr
      (fun s hs ↦ h s (le_trans hs hx)) (h _ hx)
  rw [← hd.derivWithin (uniqueDiffWithinAt_Iic x)]
  exact h₀.derivWithin (uniqueDiffWithinAt_Iic x)

/-- Equality of the two Liouville forms on the common part of their domains. -/
theorem divisorPotential_form {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {χ : ℝ → ℝ} {f : E → ℂ} (J : E → E → E) {x : E} (v : E)
    {ε : ℝ} (hε : 0 < ε) (hχ : ∀ r ≤ Real.log (1 / ε), χ r = 0)
    (hx : ε ≤ ‖f x‖) (hd : DifferentiableAt ℝ χ (-Real.log ‖f x‖))
    (hf : DifferentiableAt ℝ (fun y ↦ -Real.log ‖f y‖) x) (hφ : DifferentiableAt ℝ φ x) :
    liouvilleForm (divisorPotential φ χ f) J x v = liouvilleForm φ J x v := by
  have h := Real.log_le_log hε hx
  have hz := cutoff_deriv_zero hχ (by rw [one_div, Real.log_inv]; linarith) hd
  have hz' := hd.hasDerivAt.comp_hasFDerivAt x hf.hasFDerivAt
  simp only [hz, zero_smul] at hz'
  have hf' : HasFDerivAt (divisorPotential φ χ f) (fderiv ℝ φ x) x := by
    have he : divisorPotential φ χ f = φ + (χ ∘ fun y ↦ -Real.log ‖f y‖) := by
      ext y
      simp [divisorPotential]
    rw [he]
    simpa only [add_zero] using hφ.hasFDerivAt.add hz'
  rw [liouvilleForm, hf'.fderiv, liouvilleForm]

/-! ### The endpoint arguments and the path through a corner -/

/-- The exponent eᵢ. Each incoming strand contributes one, each outgoing strand
subtracts one, and each red point of label i contributes one. -/
def symmetryExponent (G : FramedQuiver) (i : Fin G.n) : ℤ :=
  (∑ r : G.Red, if G.redLab r = i then (1 : ℤ) else 0) +
    (∑ j, if G.arr j i then (G.d j : ℤ) else 0) -
    ∑ j, if G.arr i j then (G.d j : ℤ) else 0

/-- The logarithms on the unwrapped product of rays, with the specified radii. -/
def rayLogs (a : Config G) (ρ : Strand G → ℝ) (p : Strand G) : ℂ :=
  ρ p + a.ang p * Complex.I

/-- Angle measured from the imaginary half-axis in the same half-plane as s(Z).
The endpoint arguments used below have nonzero imaginary part. -/
def endpointAngle (Z : ℂ) : ℝ :=
  let s := 2 * Complex.sinh (Z / 2)
  if 0 < s.im then Complex.arg s - π / 2 else Complex.arg s + π / 2

/-- The endpoint correction A. The arrow is read from q to p. Unordered root pairs
occur with coefficient −2. -/
def endpointA (a : Config G) (ρ : Strand G → ℝ) : ℝ :=
  let Y := rayLogs a ρ
  (∑ p : Strand G, ∑ q : Strand G, if G.arr q.1 p.1 then endpointAngle (Y p - Y q) else 0) +
    (∑ p : Strand G, ∑ r : G.Red, if G.redLab r = p.1 then
      endpointAngle (Y p - (G.redRad r + G.redAng r * Complex.I)) else 0) -
    2 * ∑ x ∈ strandPairs G, if x.1.1 = x.2.1 then endpointAngle (Y x.2 - Y x.1) else 0

/-- The endpoint correction Bᵢ using representatives in [cut,cut+2π). -/
def endpointB (a : Config G) (cut : ℝ) (i : Fin G.n) : ℝ :=
  ∑ j : Fin (G.d i), (a.ang ⟨i, j⟩ - 2 * π * level (a.ang ⟨i, j⟩ - cut))

/-- The corrected q-degree, given the changes of argument of f₀ and of the vertex products
and the logarithmic radii at the two endpoints. -/
def qPathDegree (a b : Config G) (ρ ρ' : Strand G → ℝ) (δ₀ : ℝ) (δ : Fin G.n → ℝ) : ℝ :=
  correctedDegree (δ₀ + (∑ i, symmetryExponent G i * δ i) / 2)
    (endpointA a ρ) (endpointA b ρ')

/-- The equivariant degree for the same choice of cut at the two endpoints. -/
def vertexPathDegree (a b : Config G) (cut : ℝ) (δ : Fin G.n → ℝ) (i : Fin G.n) : ℝ :=
  correctedDegree (δ i) (endpointB a cut i) (endpointB b cut i)

/-- On an endomorphism represented by a closed path the endpoint corrections cancel. -/
theorem pathDegrees_closed (a : Config G) (ρ : Strand G → ℝ) (δ₀ : ℝ) (δ : Fin G.n → ℝ)
    (cut : ℝ) :
    qPathDegree a a ρ ρ δ₀ δ =
      δ₀ / (2 * π) + (∑ i, symmetryExponent G i * (δ i / (2 * π))) / 2 ∧
    ∀ i, vertexPathDegree a a cut δ i = δ i / (2 * π) := by
  constructor
  · rw [qPathDegree, correctedDegree_closed]
    simp only [← mul_div_assoc, ← Finset.sum_div]
    ring
  · intro i
    exact correctedDegree_closed _ _

/-- From time zero to one, interpolate the arguments at unit radius. From one to two,
follow the wrapped graph up to the given logarithmic radius. -/
def cornerLeg (θ : ℝ) (g : ℝ → ℝ) (ρ t : ℝ) : ℂ :=
  if t ≤ 1 then Complex.exp (((1 - t) * θ + t * g 0 : ℝ) * Complex.I)
  else Complex.exp (((t - 1) * ρ : ℝ) + g ((t - 1) * ρ) * Complex.I)

/-- A continuous argument of the given nonzero function changes by δ in four time units. -/
def ArgumentChange (f : ℝ → ℂ) (δ : ℝ) : Prop :=
  ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc 0 4) ∧ θ 4 - θ 0 = δ ∧
    ∀ t ∈ Icc (0 : ℝ) 4, f t ≠ 0 ∧ f t = ‖f t‖ * Complex.exp (θ t * Complex.I)

/-- Part (1) of Proposition 6.0c for the straight isotopies. We follow both copies
to the common point, traversing the second leg backwards. The chart expression for
f₀ is the product of x = uFactor / u. Both ends have logarithmic radii zero. -/
def DiagramPathDegrees (G : FramedQuiver) (stop : ℝ) : Prop :=
  ∀ {a b : Config G} {A : Wrapped stop a} {B : Wrapped stop b}, Positive A B →
    ∀ {D : WDiag G} {ρ r : Strand G → ℝ}, MeetsAt A B D ρ r →
    let y := fun (t : ℝ) (p : Strand G) ↦
      if t ≤ 2 then cornerLeg (a.ang p) (A.g p) (ρ p) t
      else cornerLeg (b.ang (D.act p)) (B.g (D.act p)) (ρ p) (4 - t)
    let u := fun (t : ℝ) (p : Strand G) ↦
      if t ≤ 2 then cornerLeg 0 (A.h p) (r p) t
      else cornerLeg 0 (B.h (D.act p)) (r p) (4 - t)
    ∃ (δ₀ : ℝ) (δ : Fin G.n → ℝ),
      ArgumentChange (fun t ↦ ∏ p, uFactor G (y t) p / u t p) δ₀ ∧
      (∀ i, ArgumentChange (fun t ↦ vertexProduct (y t) i) (δ i)) ∧
      2 * qPathDegree a b 0 0 δ₀ δ = D.twiceQ a b ∧
      ∀ cut i, vertexPathDegree a b cut δ i = D.toDiag.vertexDegree a b cut i

end Coulomb

end
