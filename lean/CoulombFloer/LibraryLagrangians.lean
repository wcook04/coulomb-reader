/-
Copyright (c) 2026 Will Cook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Cook
-/
module

public import CoulombFloer.DiskLemmas
public import SymplecticGeometry.Geometry.Symplectic.Lagrangian.ImmersionRange
public import TauCeti.Geometry.Manifold.Immersion.Differential
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Basic
public import TauCeti.Geometry.Symplectic.Prod.Basic
public import TauCeti.Geometry.Symplectic.Standard.Compatible
public import TauCeti.Geometry.Symplectic.SymplecticTransport
public import Mathlib.Tactic

/-!
# The wrapped versions of `T_c` are Lagrangian

In Section 1.2 the paper notes that the `T_c` are Lagrangian for the natural product Kähler form
on `T^∨ × T_O`. This file proves the statement for every wrapped version `L` of `T_c`
(`Coulomb.Wrapped`), with the notion of a Lagrangian embedding of Tau Ceti, on which the library
FormalCommons/symplectic-geometry rests.

In the logarithmic coordinates `log y_p`, `log u_p` the product Kähler form is constant: it is the
sum over `p` of the area forms in `log y_p` and in `log u_p`. The wrapped version `L` lifts to the
product of the graphs `{ρ + i g_p(ρ)}` and `{r + i h_p(r)}`. The lift is a Lagrangian embedding, and
its image is the range of an injective Lagrangian immersion in the sense of the library.

## Main definitions

* `Coulomb.areaForm`: the area form of `ℂ`.
* `Coulomb.logForm`: the product form on `Strand G → ℂ × ℂ`.
* `Coulomb.graphCurve`: the curve `ρ + i g(ρ)` in `ℂ`.
* `Coulomb.Wrapped.lift`: the lift of a wrapped version to the logarithmic coordinates.

## Main statements

* `Coulomb.Wrapped.isLagrangianEmbedding_g`, `Coulomb.Wrapped.isLagrangianEmbedding_h`: each curve
  is a Lagrangian embedding.
* `Coulomb.Wrapped.isLagrangianEmbedding_lift`: the lift is a Lagrangian embedding.
* `Coulomb.Wrapped.isInjectiveLagrangianImmersionRange_lift`: its image satisfies the predicate of
  the library.
-/

@[expose] public noncomputable section

open Set Module TauCeti
open scoped Manifold ContDiff Real

namespace Coulomb

/-! ### The forms -/

/-- The area form of `ℂ`: the standard symplectic form of `ℝ × ℝ` in the coordinates `re`, `im`. For
`z = log y` it is the form `d log|y| ∧ d arg y` of the cylinder `ℂ*`. -/
def areaForm : SymplecticForm ℂ :=
  (stdSymplecticForm (V := ℝ)).transport Complex.equivRealProdLm.symm

@[simp]
theorem areaForm_apply (v w : ℂ) : areaForm v w = v.re * w.im - v.im * w.re := by
  simp [areaForm, mul_comm]

/-- The sum of the area forms over all coordinates of `ι → ℂ × ℂ`. -/
def logForm (ι : Type*) [Fintype ι] : SymplecticForm (ι → ℂ × ℂ) where
  toBilinForm := ∑ p, (areaForm.prod areaForm).toBilinForm.compl₁₂
    (LinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ × ℂ) p) (LinearMap.proj p)
  isAlt v := by simp [LinearMap.sum_apply]
  nondegenerate := by
    classical
    have key (v w : ι → ℂ × ℂ) (p : ι) (x : ℂ × ℂ) (hw : w = Pi.single p x) :
        ∑ q, (areaForm.prod areaForm) (v q) (w q) = (areaForm.prod areaForm) (v p) x ∧
        ∑ q, (areaForm.prod areaForm) (w q) (v q) = (areaForm.prod areaForm) x (v p) := by
      subst hw
      constructor <;>
      · rw [Finset.sum_eq_single p (fun q _ hq ↦ by simp [Pi.single_eq_of_ne hq]) (by simp)]
        simp
    refine ⟨fun v hv ↦ funext fun p ↦ ?_, fun v hv ↦ funext fun p ↦ ?_⟩
    · refine (areaForm.prod areaForm).separatingLeft _ fun x ↦ ?_
      refine (key v _ p x rfl).1.symm.trans ?_
      simpa [LinearMap.sum_apply] using hv (Pi.single p x)
    · refine (areaForm.prod areaForm).separatingRight _ fun x ↦ ?_
      refine (key v _ p x rfl).2.symm.trans ?_
      simpa [LinearMap.sum_apply] using hv (Pi.single p x)

theorem logForm_apply {ι : Type*} [Fintype ι] (v w : ι → ℂ × ℂ) :
    logForm ι v w = ∑ p, (areaForm (v p).1 (w p).1 + areaForm (v p).2 (w p).2) := by
  simp [logForm, LinearMap.sum_apply]

/-! ### Embeddings with a linear left inverse -/

section Embedding

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {f : E → F}

/-- A smooth map between vector spaces with a continuous linear left inverse is a smooth
embedding. -/
theorem isSmoothEmbedding_of_leftInverse (hf : ContDiff ℝ ∞ f) (P : F →L[ℝ] E)
    (hP : Function.LeftInverse P f) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f := by
  refine ⟨hf.contMDiff.isImmersion_of_injective_mfderiv (by simp) fun x ↦ ?_,
    .of_leftInverse hP P.continuous hf.continuous⟩
  rw [mfderiv_eq_fderiv]
  have h : P.comp (fderiv ℝ f x) = ContinuousLinearMap.id ℝ E := by
    have h₁ := (P.hasFDerivAt (x := f x)).comp x (hf.differentiable (by simp) x).hasFDerivAt
    rw [show ⇑P ∘ f = id from hP.comp_eq_id] at h₁
    exact h₁.unique (hasFDerivAt_id x)
  exact Function.LeftInverse.injective (g := P) fun v ↦ DFunLike.congr_fun h v

/-- A smooth map into a symplectic vector space is a Lagrangian embedding if it has a continuous
linear left inverse, if the symplectic form vanishes on the image of each derivative, and if the
dimension of the space is twice that of the source. -/
theorem isLagrangianEmbedding_of_leftInverse (σ : SymplecticForm F) (hf : ContDiff ℝ ∞ f)
    (P : F →L[ℝ] E) (hP : Function.LeftInverse P f)
    (hσ : ∀ x v w, σ (fderiv ℝ f x v) (fderiv ℝ f x w) = 0)
    (hdim : 2 * finrank ℝ E = finrank ℝ F) :
    (SymplecticForm.isNondegenerate_constSmooth σ).IsLagrangianEmbedding 𝓘(ℝ, E) f := by
  refine SmoothTwoForm.IsNondegenerate.IsIsotropicMap.isLagrangianEmbedding_of_finrank ?_
    (isSmoothEmbedding_of_leftInverse hf P hP) hdim
  rw [SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff]
  intro x v w
  rw [mfderiv_eq_fderiv]
  exact (SymplecticForm.constSmooth_apply σ _ _ _).trans (hσ x v w)

end Embedding

/-! ### The curves -/

/-- The curve `ρ ↦ ρ + i g(ρ)` in `ℂ`, the graph of `g`. -/
def graphCurve (g : ℝ → ℝ) (ρ : ℝ) : ℂ := ρ + g ρ * Complex.I

@[simp] theorem graphCurve_re (g : ℝ → ℝ) (ρ : ℝ) : (graphCurve g ρ).re = ρ := by simp [graphCurve]

@[simp] theorem graphCurve_im (g : ℝ → ℝ) (ρ : ℝ) : (graphCurve g ρ).im = g ρ := by
  simp [graphCurve]

theorem contDiff_graphCurve {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (graphCurve g) :=
  Complex.ofRealCLM.contDiff.add ((Complex.ofRealCLM.contDiff.comp hg).mul contDiff_const)

/-- The graph of a smooth function is a Lagrangian embedding of the line into `ℂ` with its area
form. -/
theorem isLagrangianEmbedding_graphCurve {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    (SymplecticForm.isNondegenerate_constSmooth areaForm).IsLagrangianEmbedding 𝓘(ℝ, ℝ)
      (graphCurve g) :=
  SmoothTwoForm.IsNondegenerate.isLagrangianEmbedding_of_finrank_eq_one
    (isSmoothEmbedding_of_leftInverse (contDiff_graphCurve hg) Complex.reCLM (graphCurve_re g))
    (finrank_self ℝ) Complex.finrank_real_complex

variable {G : FramedQuiver} {stop : ℝ} {c : Config G}

namespace Wrapped

/-- The factor of `T_c^w` in the cylinder `ℂ*_y` of the strand `p`, in the coordinate `log y_p`, is
a Lagrangian embedding (Section 5.3). -/
theorem isLagrangianEmbedding_g (L : Wrapped stop c) (p : Strand G) :
    (SymplecticForm.isNondegenerate_constSmooth areaForm).IsLagrangianEmbedding 𝓘(ℝ, ℝ)
      (graphCurve (L.g p)) :=
  isLagrangianEmbedding_graphCurve (L.contDiff_g p)

/-- The factor of `T_c^w` in the cylinder `ℂ*_u` of the strand `p`, in the coordinate `log u_p`, is
a Lagrangian embedding (Section 5.3). -/
theorem isLagrangianEmbedding_h (L : Wrapped stop c) (p : Strand G) :
    (SymplecticForm.isNondegenerate_constSmooth areaForm).IsLagrangianEmbedding 𝓘(ℝ, ℝ)
      (graphCurve (L.h p)) :=
  isLagrangianEmbedding_graphCurve (L.contDiff_h p)

/-! ### The product over all strands -/

/-- The lift of `T_c^w` to the logarithmic coordinates. The point with `log|y_p| = (x p).1` and
`log|u_p| = (x p).2` goes to `(log y_p, log u_p)`, where the arguments are those recorded by
`L`. -/
def lift (L : Wrapped stop c) (x : Strand G → ℝ × ℝ) (p : Strand G) : ℂ × ℂ :=
  (graphCurve (L.g p) (x p).1, graphCurve (L.h p) (x p).2)

/-- The exponentials of the coordinates of the lift are the coordinates `y_p`, `u_p` of the point of
`T_c^w`. -/
theorem exp_lift (L : Wrapped stop c) (x : Strand G → ℝ × ℝ) (p : Strand G) :
    Complex.exp (L.lift x p).1 = L.y (fun q ↦ (x q).1) p ∧
      Complex.exp (L.lift x p).2 = L.u (fun q ↦ (x q).2) p :=
  ⟨rfl, rfl⟩

/-- The lift lies over the set `T_O` of Definition 1.1, on which the product Kähler form is
considered. -/
theorem exp_lift_mem_TO (L : Wrapped stop c) (x : Strand G → ℝ × ℝ) :
    (fun p ↦ Complex.exp (L.lift x p).1) ∈ TO G := by
  change L.y (fun q ↦ (x q).1) ∈ TO G
  refine ⟨fun p ↦ Complex.exp_ne_zero _, fun p q hpq hl h ↦ hpq (L.eq_of_y_eq (.inl hl) h).1,
    fun p q ha h ↦ ?_, fun p r hr ↦ L.y_ne_red _ hr⟩
  obtain rfl := (L.eq_of_y_eq (.inr (.inl ha)) h).1
  exact G.irrefl _ ha

theorem contDiff_lift (L : Wrapped stop c) : ContDiff ℝ ∞ L.lift :=
  contDiff_pi.2 fun p ↦
    ((contDiff_graphCurve (L.contDiff_g p)).comp (contDiff_fst.comp (contDiff_apply ℝ _ p))).prodMk
      ((contDiff_graphCurve (L.contDiff_h p)).comp (contDiff_snd.comp (contDiff_apply ℝ _ p)))

/-- The real parts of all coordinates, the left inverse of `lift`. -/
def reCoords (ι : Type*) [Fintype ι] : (ι → ℂ × ℂ) →L[ℝ] (ι → ℝ × ℝ) :=
  ContinuousLinearMap.pi fun p ↦
    (Complex.reCLM.prodMap Complex.reCLM).comp (ContinuousLinearMap.proj p)

theorem reCoords_lift (L : Wrapped stop c) :
    Function.LeftInverse (reCoords (Strand G)) L.lift := fun x ↦ by
  ext p <;> simp [reCoords, lift]

/-- The two components of the derivative of the lift at the strand `p` are multiples of one vector
each, which depends on the point only. -/
theorem fderiv_lift (L : Wrapped stop c) (x v : Strand G → ℝ × ℝ) (p : Strand G) :
    fderiv ℝ L.lift x v p =
      ((v p).1 • deriv (graphCurve (L.g p)) (x p).1,
        (v p).2 • deriv (graphCurve (L.h p)) (x p).2) := by
  have h₁ := ((contDiff_graphCurve (L.contDiff_g p)).differentiable (by simp) (x p).1).hasDerivAt
  have h₂ := ((contDiff_graphCurve (L.contDiff_h p)).differentiable (by simp) (x p).2).hasDerivAt
  have hp : HasFDerivAt (fun y : Strand G → ℝ × ℝ ↦ y p) (ContinuousLinearMap.proj p) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Strand G ↦ ℝ × ℝ) p).hasFDerivAt
  have h := (h₁.hasFDerivAt.comp x hp.fst).prodMk (h₂.hasFDerivAt.comp x hp.snd)
  have h' := (hasFDerivAt_pi'.1 (L.contDiff_lift.differentiable (by simp) x).hasFDerivAt) p
  have := DFunLike.congr_fun (h'.unique h) v
  simpa using this

/-- **The wrapped versions of `T_c` are Lagrangian** for the product Kähler form (stated in
Section 1.2): the lift to the logarithmic coordinates is a Lagrangian embedding. -/
theorem isLagrangianEmbedding_lift (L : Wrapped stop c) :
    (SymplecticForm.isNondegenerate_constSmooth (logForm (Strand G))).IsLagrangianEmbedding
      𝓘(ℝ, Strand G → ℝ × ℝ) L.lift := by
  refine isLagrangianEmbedding_of_leftInverse _ L.contDiff_lift (reCoords _) L.reCoords_lift
    (fun x v w ↦ ?_) ?_
  · rw [logForm_apply]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [L.fderiv_lift, L.fderiv_lift]
    simp only [areaForm_apply, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    ring
  · simp [finrank_pi_fintype, finrank_prod, Complex.finrank_real_complex]
    ring

/-- The image of the lift of `T_c^w` is the range of an injective Lagrangian immersion, in the sense
of the library FormalCommons/symplectic-geometry. Its dimension is `2 ∑ d_i`. -/
theorem isInjectiveLagrangianImmersionRange_lift (L : Wrapped stop c) :
    (SymplecticForm.isNondegenerate_constSmooth
      (logForm (Strand G))).IsInjectiveLagrangianImmersionRange.{0}
        (2 * ∑ i, G.d i) (range L.lift) := by
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin (2 * ∑ i, G.d i))) =
      finrank ℝ (Strand G → ℝ × ℝ) := by
    simp [finrank_pi_fintype, finrank_prod, mul_comm]
  let e := ContinuousLinearEquiv.ofFinrankEq hdim
  have hinj : Function.Injective (L.lift ∘ e) := L.reCoords_lift.injective.comp e.injective
  rw [← e.surjective.range_comp L.lift]
  refine SmoothTwoForm.IsNondegenerate.isInjectiveLagrangianImmersionRange_range ?_ hinj
  have hL := L.isLagrangianEmbedding_lift
  have himm : Manifold.IsImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * ∑ i, G.d i)))
      𝓘(ℝ, Strand G → ℂ × ℂ) ∞ (L.lift ∘ e) :=
    (isSmoothEmbedding_of_leftInverse (L.contDiff_lift.comp e.contDiff)
      ((e.symm : _ →L[ℝ] _).comp (reCoords _)) fun x ↦ by
        simp [L.reCoords_lift (e x)]).isImmersion
  exact SmoothTwoForm.IsNondegenerate.isLagrangianImmersion_iff.2 ⟨himm,
    (SmoothTwoForm.IsNondegenerate.isLagrangianMap_comp_diffeomorph_iff
      e.toDiffeomorph (by simp)).2 hL.isLagrangianMap⟩

end Wrapped

end Coulomb

end
