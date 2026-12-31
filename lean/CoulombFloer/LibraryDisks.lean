/-
Copyright (c) 2026 Will Cook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Cook
-/
module

public import CoulombFloer.LibraryLagrangians
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Pseudoholomorphic
public import SymplecticGeometry.Geometry.Symplectic.Manifold.JHolomorphic
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Symplectic.JHolomorphic.ComplexDifferentiable
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Tactic

/-!
# The disks are pseudoholomorphic

Theorem 3.11 of the paper describes holomorphic disks in `M^×(Γ, d)` by families of polynomials
(`Coulomb.DiskData`). This file relates these families to the pseudoholomorphic maps of Tau Ceti and
to the library FormalCommons/symplectic-geometry. The complex structures are constant: they are
multiplication by `i` on `ℂ` and on `Strand G → ℂ × ℂ`.

The coefficients of `P i` and `Q i` are pseudoholomorphic on the open disk. Away from the matter and
the root divisors the disk has local coordinates `(log y_p, log u_p)`, and they are
pseudoholomorphic as a map to `Strand G → ℂ × ℂ`. By the library, the pull-back of the area form
along a coefficient, and the pull-back of the product Kähler form along the coordinates, are
nonnegative. The product Kähler form is the form for which the lifts of the `T_c^w` are Lagrangian
(`Coulomb.Wrapped.isLagrangianEmbedding_lift`), so this is the positivity of the area of a disk with
boundary on them. The file `LibraryCoordinates` proves that the coordinates exist near every point
of the open disk that is not mapped to a divisor.

## Main definitions

* `Coulomb.stdJ`: multiplication by `i` as a constant smooth almost complex structure.
* `Coulomb.IsLogLift`: a continuous choice of the coordinates `(log y_p, log u_p)` of a family.

## Main statements

* `Coulomb.IsWeakDisk.isPseudoholomorphicOn_coeff_P`,
  `Coulomb.IsWeakDisk.isPseudoholomorphicOn_coeff_Q`: the coefficients are pseudoholomorphic.
* `Coulomb.IsLogLift.isPseudoholomorphicOn`: the logarithmic coordinates are pseudoholomorphic.
* `Coulomb.eval₂_mpullback_areaForm_nonneg`, `Coulomb.IsLogLift.eval₂_mpullback_logForm_nonneg`: the
  pull-backs of the symplectic forms are nonnegative.
-/

@[expose] public noncomputable section

open Set Polynomial TauCeti Filter Topology TopologicalSpace
open scoped Manifold ContDiff Real

namespace Coulomb

/-! ### Holomorphic maps on open subsets of `ℂ` -/

section Holomorphic

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W]

variable (W) in
/-- Multiplication by `i` on `W`, as a constant smooth almost complex structure. -/
def stdJ : SmoothAlmostComplexStructure 𝓘(ℝ, W) W :=
  (AlmostComplexStructure.ofComplexModule W).constSmooth

/-- For the constant structures, pseudoholomorphic means holomorphic. -/
theorem isPseudoholomorphicOn_stdJ_iff {f : ℂ → W} {s : Set ℂ} :
    IsPseudoholomorphicOn (stdJ ℂ) (stdJ W) f s ↔ DifferentiableOn ℂ f s := by
  rename_i _ iℝ _ _ _
  -- the real structure of `W` is the restriction of the complex one
  obtain rfl : iℝ = NormedSpace.complexToReal := by
    ext r x
    exact (IsScalarTower.algebraMap_smul ℂ r x).symm
  exact (isPseudoholomorphicOn_constSmooth_iff _ _ _ _).trans
    isConstStructureJHolomorphicOn_ofComplexModule_iff

/-- A pseudoholomorphic map on an open subset `U` of `ℂ` is smooth as a map on the manifold `U`. -/
theorem contMDiff_restrict {U : Opens ℂ} {f : ℂ → W}
    (hf : IsPseudoholomorphicOn (stdJ ℂ) (stdJ W) f U) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, W) ∞ fun z : U ↦ f z := by
  have : FiniteDimensional ℂ W := FiniteDimensional.right ℝ ℂ W
  have : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  have h : ContDiffOn ℝ ∞ f U :=
    ((isPseudoholomorphicOn_stdJ_iff.1 hf).contDiffOn U.isOpen).restrict_scalars ℝ
  exact h.contMDiffOn.comp_contMDiff contMDiff_subtypeVal fun z ↦ z.property

/-- The restriction to an open set `U` is pseudoholomorphic at every point of the manifold `U`. -/
theorem isPseudoholomorphicAt_restrict {U : Opens ℂ} {f : ℂ → W}
    (hf : IsPseudoholomorphicOn (stdJ ℂ) (stdJ W) f U) (z : U) :
    IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ U) (stdJ W)
      (fun w : U ↦ f w) z := by
  have hz : IsPseudoholomorphicAt (stdJ ℂ) (stdJ W) f z :=
    hf.isPseudoholomorphicAt (U.isOpen.mem_nhds z.property)
  have hi := isPseudoholomorphic_ofComplexManifold_subtype_val (E := ℂ) U
  rw [SmoothAlmostComplexStructure.ofComplexManifold_self_eq_constSmooth] at hi
  exact IsPseudoholomorphicAt.comp (v := f) (u := (Subtype.val : U → ℂ)) hz
    (hi.isPseudoholomorphicAt z)

/-- **Positivity of area.** The pull-back of a constant symplectic form that tames the complex
structure, along a pseudoholomorphic map on an open subset of `ℂ`, is nonnegative on every pair
`(v, i v)`. This is the lemma `Tames.eval₂_mpullback_nonneg` of the library. -/
theorem eval₂_mpullback_nonneg {σ : SymplecticForm W}
    (hσ : σ.Tames (AlmostComplexStructure.ofComplexModule W)) {U : Opens ℂ} {f : ℂ → W}
    (hf : IsPseudoholomorphicOn (stdJ ℂ) (stdJ W) f U) (z : U) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    0 ≤ (SmoothForm.mpullback (fun w : U ↦ f w) (contMDiff_restrict hf) σ.constSmooth).eval₂ z v
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ U z v) :=
  (SymplecticForm.tames_constSmooth_iff.2 hσ).eval₂_mpullback_nonneg
    (isPseudoholomorphicAt_restrict hf z) (contMDiff_restrict hf) v

end Holomorphic

theorem areaForm_apply_I_smul (v : ℂ) : areaForm v (Complex.I • v) = v.re ^ 2 + v.im ^ 2 := by
  simp [pow_two]

/-- The area form of `ℂ` tames multiplication by `i`. -/
theorem tames_areaForm : areaForm.Tames (AlmostComplexStructure.ofComplexModule ℂ) := by
  intro v hv
  rw [AlmostComplexStructure.ofComplexModule_apply, areaForm_apply_I_smul]
  have := Complex.normSq_pos.2 hv
  rw [Complex.normSq_apply] at this
  linarith

/-- The product Kähler form in logarithmic coordinates tames multiplication by `i`. -/
theorem tames_logForm (ι : Type*) [Fintype ι] :
    (logForm ι).Tames (AlmostComplexStructure.ofComplexModule (ι → ℂ × ℂ)) := by
  intro v hv
  rw [AlmostComplexStructure.ofComplexModule_apply, logForm_apply]
  have h (p : ι) : areaForm (v p).1 ((Complex.I • v) p).1 + areaForm (v p).2 ((Complex.I • v) p).2 =
      Complex.normSq (v p).1 + Complex.normSq (v p).2 := by
    rw [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, areaForm_apply_I_smul, areaForm_apply_I_smul,
      Complex.normSq_apply, Complex.normSq_apply]
    ring
  simp_rw [h]
  obtain ⟨p, hp⟩ := Function.ne_iff.1 hv
  refine Finset.sum_pos' (fun q _ ↦ add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
    ⟨p, Finset.mem_univ p, ?_⟩
  by_cases h₁ : (v p).1 = 0
  · have h₂ : (v p).2 ≠ 0 := fun h₂ ↦ hp (Prod.ext h₁ h₂)
    exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.2 h₂)
  · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.2 h₁) (Complex.normSq_nonneg _)

/-- The pull-back of the area form of `ℂ` along a pseudoholomorphic function is nonnegative. -/
theorem eval₂_mpullback_areaForm_nonneg {U : Opens ℂ} {f : ℂ → ℂ}
    (hf : IsPseudoholomorphicOn (stdJ ℂ) (stdJ ℂ) f U) (z : U) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    0 ≤ (SmoothForm.mpullback (fun w : U ↦ f w) (contMDiff_restrict hf)
      areaForm.constSmooth).eval₂ z v
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ U z v) :=
  eval₂_mpullback_nonneg tames_areaForm hf z v

/-! ### The coefficients -/

variable {G : FramedQuiver} {T : DiskData G} {stop : ℝ} {c c₁ c₂ c₃ : Config G}

/-- The coefficients of `P i`, which are the elementary symmetric functions of the `y_{i,α}` up to
sign, are pseudoholomorphic on the open disk. For a triangle (`Coulomb.IsTriangle`) this applies to
`IsTriangle.toIsWeakDisk`. -/
theorem IsWeakDisk.isPseudoholomorphicOn_coeff_P (hT : IsWeakDisk T) (i : Fin G.n) (k : ℕ) :
    IsPseudoholomorphicOn (stdJ ℂ) (stdJ ℂ) (fun z ↦ (T.P i z).coeff k) 𝔻 :=
  isPseudoholomorphicOn_stdJ_iff.2 (hT.holo i k).1.differentiableOn

/-- The coefficients of `Q i` are pseudoholomorphic on the open disk. -/
theorem IsWeakDisk.isPseudoholomorphicOn_coeff_Q (hT : IsWeakDisk T) (i : Fin G.n) (k : ℕ) :
    IsPseudoholomorphicOn (stdJ ℂ) (stdJ ℂ) (fun z ↦ (T.Q i z).coeff k) 𝔻 :=
  isPseudoholomorphicOn_stdJ_iff.2 (hT.holo i k).2.differentiableOn

/-! ### Differentiability of roots, values and logarithms -/

/-- If `F` has a derivative and a zero at `z₀` and `K` is only continuous there, the product has a
derivative at `z₀`. -/
theorem hasDerivAt_mul_of_continuousAt {F K : ℂ → ℂ} {F' z₀ : ℂ} (hF : HasDerivAt F F' z₀)
    (h₀ : F z₀ = 0) (hK : ContinuousAt K z₀) :
    HasDerivAt (fun z ↦ F z * K z) (F' * K z₀) z₀ := by
  rw [hasDerivAt_iff_tendsto_slope] at hF ⊢
  refine (hF.mul (hK.tendsto.mono_left nhdsWithin_le_nhds)).congr fun z ↦ ?_
  simp only [slope_def_field, h₀, zero_mul, sub_zero]
  ring

/-- A continuous logarithm of a holomorphic function is holomorphic. -/
theorem differentiableAt_of_exp {l : ℂ → ℂ} {z₀ : ℂ} (hl : ContinuousAt l z₀)
    (h : DifferentiableAt ℂ (fun z ↦ Complex.exp (l z)) z₀) : DifferentiableAt ℂ l z₀ := by
  have him : ∀ᶠ z in 𝓝 z₀, |(l z - l z₀).im| < π := by
    have : ContinuousAt (fun z ↦ |(l z - l z₀).im|) z₀ :=
      (Complex.continuous_im.continuousAt.comp (hl.sub continuousAt_const)).abs
    exact this.eventually_lt continuousAt_const (by simpa using Real.pi_pos)
  have heq : l =ᶠ[𝓝 z₀] fun z ↦
      l z₀ + Complex.log (Complex.exp (l z) * Complex.exp (-l z₀)) := by
    filter_upwards [him] with z hz
    rw [← Complex.exp_add, ← sub_eq_add_neg, Complex.log_exp (abs_lt.1 hz).1 (abs_lt.1 hz).2.le]
    ring
  refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
  refine (differentiableAt_const _).add ((h.mul_const _).clog ?_)
  rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  exact Complex.one_mem_slitPlane

/-- The value of a family of polynomials of bounded degree with holomorphic coefficients at a
holomorphic argument is holomorphic. -/
theorem differentiableAt_eval {F : ℂ → ℂ[X]} {n : ℕ} {z₀ : ℂ} {y : ℂ → ℂ}
    (hn : ∀ᶠ z in 𝓝 z₀, (F z).natDegree < n)
    (hF : ∀ k, DifferentiableAt ℂ (fun z ↦ (F z).coeff k) z₀) (hy : DifferentiableAt ℂ y z₀) :
    DifferentiableAt ℂ (fun z ↦ (F z).eval (y z)) z₀ := by
  have : (fun z ↦ (F z).eval (y z)) =ᶠ[𝓝 z₀]
      fun z ↦ ∑ k ∈ Finset.range n, (F z).coeff k * y z ^ k := by
    filter_upwards [hn] with z hz using eval_eq_sum_range' hz _
  exact (DifferentiableAt.fun_sum fun k _ ↦ (hF k).mul (hy.pow k)).congr_of_eventuallyEq this

namespace IsWeakDisk

variable (hT : IsWeakDisk T) {z₀ : ℂ} (hz : z₀ ∈ 𝔻)
include hT hz

theorem eventually_natDegree_P (i : Fin G.n) : ∀ᶠ z in 𝓝 z₀, (T.P i z).natDegree < G.d i + 1 := by
  filter_upwards [isOpen_𝔻.mem_nhds hz] with z h
  rw [(hT.monic i z (𝔻_subset_𝔻c h)).2]
  exact Nat.lt_succ_self _

theorem differentiableAt_coeff_P (i : Fin G.n) (k : ℕ) :
    DifferentiableAt ℂ (fun z ↦ (T.P i z).coeff k) z₀ :=
  (hT.holo i k).1.differentiableAt isOpen_𝔻 hz

/-- At a holomorphic argument the values of `(P i)'` are holomorphic. -/
theorem differentiableAt_eval_derivative (i : Fin G.n) {y : ℂ → ℂ} (hy : DifferentiableAt ℂ y z₀) :
    DifferentiableAt ℂ (fun z ↦ (T.P i z).derivative.eval (y z)) z₀ := by
  refine differentiableAt_eval (n := G.d i + 1) ?_ (fun k ↦ ?_) hy
  · filter_upwards [hT.eventually_natDegree_P hz i] with z h
    exact ((natDegree_derivative_le _).trans (Nat.sub_le _ _)).trans_lt h
  · simp_rw [coeff_derivative]
    exact (hT.differentiableAt_coeff_P hz i (k + 1)).mul_const _

/-- At a holomorphic argument the values of `Q i` are holomorphic. -/
theorem differentiableAt_eval_Q (i : Fin G.n) {y : ℂ → ℂ} (hy : DifferentiableAt ℂ y z₀) :
    DifferentiableAt ℂ (fun z ↦ (T.Q i z).eval (y z)) z₀ := by
  refine differentiableAt_eval (n := G.d i + 1) (.of_forall fun z ↦ ?_)
    (fun k ↦ (hT.holo i k).2.differentiableAt isOpen_𝔻 hz) hy
  exact Nat.lt_succ_of_le (natDegree_le_of_degree_le (hT.degree_lt i z).le)

/-- **The coordinates `y_p` are holomorphic** where they are continuous and `y_p ≠ y_q` for strands
of equal label. -/
theorem differentiableAt_y {u y : ℂ → Strand G → ℂ} (hy : ∀ p, ContinuousAt (fun z ↦ y z p) z₀)
    (h : ∀ᶠ z in 𝓝 z₀, T.AtPoint z (u z) (y z)) (hr : rootFn T z₀ ≠ 0) (p : Strand G) :
    DifferentiableAt ℂ (fun z ↦ y z p) z₀ := by
  obtain ⟨i, α⟩ := p
  -- the value of `P i z` at the fixed point `y z₀ ⟨i, α⟩`, and its factor away from `α`
  let F : ℂ → ℂ := fun z ↦ (T.P i z).eval (y z₀ ⟨i, α⟩)
  let H : ℂ → ℂ := fun z ↦ ∏ β ∈ Finset.univ.erase α, (y z₀ ⟨i, α⟩ - y z ⟨i, β⟩)
  have hFH : ∀ᶠ z in 𝓝 z₀, F z = (y z₀ ⟨i, α⟩ - y z ⟨i, α⟩) * H z := by
    filter_upwards [h] with z hz'
    simp only [F, H, hz'.base, eval_prod, eval_sub, eval_X, eval_C]
    exact (Finset.mul_prod_erase _ _ (Finset.mem_univ α)).symm
  have hH : ContinuousAt H z₀ :=
    tendsto_finsetProd _ fun β _ ↦ (continuousAt_const.sub (hy ⟨i, β⟩)).tendsto
  have hH₀ : H z₀ ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun β hβ e ↦ hr ?_
    refine h.self_of_nhds.rootFn_eq_zero_iff.2 ⟨⟨i, α⟩, ⟨i, β⟩, fun e' ↦ ?_, rfl, sub_eq_zero.1 e⟩
    exact (Finset.mem_erase.1 hβ).1 (by simpa using e'.symm)
  have hF : DifferentiableAt ℂ F z₀ := differentiableAt_eval (hT.eventually_natDegree_P hz i)
    (hT.differentiableAt_coeff_P hz i) (differentiableAt_const _)
  have hF₀ : F z₀ = 0 := by rw [hFH.self_of_nhds, sub_self, zero_mul]
  have hmain := (hasDerivAt_mul_of_continuousAt hF.hasDerivAt hF₀ (hH.inv₀ hH₀)).differentiableAt
  refine ((differentiableAt_const (y z₀ ⟨i, α⟩)).sub hmain).congr_of_eventuallyEq ?_
  filter_upwards [hFH, hH.eventually_ne hH₀] with z h₁ h₂
  change _ = y z₀ ⟨i, α⟩ - F z * (H z)⁻¹
  rw [h₁, mul_inv_cancel_right₀ h₂]
  ring

/-- **The coordinates `u_p` are holomorphic** where the `y_q` are continuous and `y_p ≠ y_q` for
strands of equal label. -/
theorem differentiableAt_u {u y : ℂ → Strand G → ℂ} (hy : ∀ p, ContinuousAt (fun z ↦ y z p) z₀)
    (h : ∀ᶠ z in 𝓝 z₀, T.AtPoint z (u z) (y z)) (hr : rootFn T z₀ ≠ 0) (p : Strand G) :
    DifferentiableAt ℂ (fun z ↦ u z p) z₀ := by
  have hyp := hT.differentiableAt_y hz hy h hr p
  have hP := hT.differentiableAt_eval_derivative hz p.1 hyp
  have hP₀ : (T.P p.1 z₀).derivative.eval (y z₀ p) ≠ 0 := fun e ↦ hr <|
    (rootFn_eq_zero_iff h.self_of_nhds.monic).2
      ⟨p.1, y z₀ p, (h.self_of_nhds.isRoot_iff _ _).2 ⟨p.2, rfl⟩, e⟩
  refine ((hT.differentiableAt_eval_Q hz p.1 hyp).div hP hP₀).congr_of_eventuallyEq ?_
  filter_upwards [h, hP.continuousAt.eventually_ne hP₀] with z h₁ h₂
  rw [Pi.div_apply, h₁.fibre p, mul_div_cancel_right₀ _ h₂]

end IsWeakDisk

/-! ### The logarithmic coordinates -/

/-- On `U` the map `w` is a continuous choice of the coordinates `(log y_p, log u_p)` of the family
`T`, and no two `y_p` with the same label are equal. Where the disk lies on a wrapped version `L` of
`T_c`, the values of `Coulomb.Wrapped.lift` are such coordinates. -/
structure IsLogLift (T : DiskData G) (U : Set ℂ) (w : ℂ → Strand G → ℂ × ℂ) : Prop where
  continuousOn : ContinuousOn w U
  atPoint : ∀ z ∈ U, T.AtPoint z (fun p ↦ Complex.exp (w z p).2) (fun p ↦ Complex.exp (w z p).1)
  rootFn_ne_zero : ∀ z ∈ U, rootFn T z ≠ 0

/-- The family lies on `L` at `z` exactly if a point of the lift of `L` gives its logarithmic
coordinates. -/
theorem exists_on_iff_exists_lift (L : Wrapped stop c) (z : ℂ) :
    (∃ ρ r, T.On z L ρ r) ↔ ∃ x ∈ range L.lift,
      T.AtPoint z (fun p ↦ Complex.exp (x p).2) (fun p ↦ Complex.exp (x p).1) := by
  constructor
  · rintro ⟨ρ, r, h⟩
    exact ⟨_, ⟨fun p ↦ (ρ p, r p), rfl⟩, h⟩
  · rintro ⟨_, ⟨x, rfl⟩, h⟩
    exact ⟨fun p ↦ (x p).1, fun p ↦ (x p).2, h⟩

/-- **The disks are pseudoholomorphic in the coordinates `(log y_p, log u_p)`**, for the constant
complex structures. -/
theorem IsLogLift.isPseudoholomorphicOn (hT : IsWeakDisk T) {U : Opens ℂ} (hU : (U : Set ℂ) ⊆ 𝔻)
    {w : ℂ → Strand G → ℂ × ℂ} (hw : IsLogLift T U w) :
    IsPseudoholomorphicOn (stdJ ℂ) (stdJ (Strand G → ℂ × ℂ)) w U := by
  refine isPseudoholomorphicOn_stdJ_iff.2 fun z hz ↦ DifferentiableAt.differentiableWithinAt ?_
  have hU' : (U : Set ℂ) ∈ 𝓝 z := U.isOpen.mem_nhds hz
  have hc (p : Strand G) : ContinuousAt (fun x ↦ w x p) z :=
    (continuous_apply p).continuousAt.comp (hw.continuousOn.continuousAt hU')
  have hy (p : Strand G) : ContinuousAt (fun x ↦ Complex.exp (w x p).1) z := (hc p).fst.cexp
  have hA : ∀ᶠ x in 𝓝 z, T.AtPoint x (fun p ↦ Complex.exp (w x p).2)
      (fun p ↦ Complex.exp (w x p).1) := by
    filter_upwards [hU'] with x hx using hw.atPoint x hx
  have hr := hw.rootFn_ne_zero z hz
  exact differentiableAt_pi.2 fun p ↦
    (differentiableAt_of_exp (hc p).fst (hT.differentiableAt_y (hU hz) hy hA hr p)).prodMk
      (differentiableAt_of_exp (hc p).snd (hT.differentiableAt_u (hU hz) hy hA hr p))

/-- **The pull-back of the product Kähler form along a disk is nonnegative.** This is the form for
which the lifts of the `T_c^w` are Lagrangian. -/
theorem IsLogLift.eval₂_mpullback_logForm_nonneg (hT : IsWeakDisk T) {U : Opens ℂ}
    (hU : (U : Set ℂ) ⊆ 𝔻) {w : ℂ → Strand G → ℂ × ℂ} (hw : IsLogLift T U w) (z : U)
    (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    0 ≤ (SmoothForm.mpullback (fun x : U ↦ w x)
      (contMDiff_restrict (hw.isPseudoholomorphicOn hT hU)) (logForm (Strand G)).constSmooth).eval₂
        z v (SmoothAlmostComplexStructure.ofComplexManifold ℂ U z v) :=
  eval₂_mpullback_nonneg (tames_logForm _) (hw.isPseudoholomorphicOn hT hU) z v

end Coulomb

end
