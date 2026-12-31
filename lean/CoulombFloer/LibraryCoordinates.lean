/-
Copyright (c) 2026 Will Cook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Cook
-/
module

public import CoulombFloer.LibraryDisks
public import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Tactic

/-!
# Logarithmic coordinates of a disk exist away from the divisors

The file `LibraryDisks` proves that the logarithmic coordinates `(log y_p, log u_p)` of a disk are
pseudoholomorphic wherever they are chosen continuously. Here such a choice is constructed near
every point of the open disk that is not mapped to a matter or a root divisor: the roots of `P i z`
are simple there, the implicit function theorem gives them as holomorphic functions of `z`, and
`y_p` and `u_p` have no zeros. So the open disk without the finitely many points on the divisors is
covered by open sets to which `Coulomb.IsLogLift.isPseudoholomorphicOn` applies.

## Main statements

* `Coulomb.IsWeakDisk.exists_isLogLift`: the logarithmic coordinates exist locally.
* `Coulomb.IsWeakDisk.exists_isPseudoholomorphicOn`: near such a point the disk is a
  pseudoholomorphic map to `Strand G → ℂ × ℂ`, in logarithmic coordinates.
-/

@[expose] public noncomputable section

open Set Polynomial TauCeti Filter Topology TopologicalSpace
open scoped ContDiff Real

namespace Coulomb

/-- A monic polynomial over `ℂ` is a product of linear factors, numbered by `Fin d`. -/
theorem exists_eq_prod_X_sub_C {P : ℂ[X]} {d : ℕ} (hP : P.Monic) (hd : P.natDegree = d) :
    ∃ y : Fin d → ℂ, P = ∏ α, (X - C (y α)) := by
  have hl : P.roots.toList.length = d := by
    rw [Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree, hd]
  subst hl
  refine ⟨fun α ↦ P.roots.toList[α.val], ?_⟩
  rw [Fin.prod_univ_fun_getElem P.roots.toList fun a ↦ X - C a, ← Multiset.prod_coe,
    ← Multiset.map_coe, Multiset.coe_toList]
  exact (IsAlgClosed.splits P).eq_prod_roots_of_monic hP

/-- A monic polynomial of degree `d` with `d` different roots `y α` is the product of the
`X - y α`. -/
theorem eq_prod_X_sub_C {P : ℂ[X]} {d : ℕ} (hP : P.Monic) (hd : P.natDegree = d) {y : Fin d → ℂ}
    (hy : Function.Injective y) (h : ∀ α, P.IsRoot (y α)) : P = ∏ α, (X - C (y α)) := by
  have hm : (∏ α, (X - C (y α))).Monic := monic_prod_X_sub_C _ _
  have hdeg : P.degree = d := by rw [degree_eq_natDegree hP.ne_zero, hd]
  refine eq_of_degree_le_of_eval_index_eq (v := y) Finset.univ hy.injOn (by simp [hdeg]) ?_
    (hP.leadingCoeff.trans hm.leadingCoeff.symm) fun α _ ↦ ?_
  · rw [hdeg, degree_eq_natDegree hm.ne_zero, natDegree_finsetProd_X_sub_C_eq_card]
    simp
  · rw [(h α).eq_zero, eval_prod]
    exact (Finset.prod_eq_zero (Finset.mem_univ α) (by simp)).symm

/-- Near a point where it is not zero, a continuous function has a continuous logarithm. -/
theorem exists_eventually_exp_eq {f : ℂ → ℂ} {z₀ : ℂ} (hf : ∀ᶠ z in 𝓝 z₀, ContinuousAt f z)
    (h₀ : f z₀ ≠ 0) : ∃ l : ℂ → ℂ, ∀ᶠ z in 𝓝 z₀, ContinuousAt l z ∧ Complex.exp (l z) = f z := by
  have hs : ∀ᶠ z in 𝓝 z₀, f z / f z₀ ∈ Complex.slitPlane :=
    (hf.self_of_nhds.div_const (f z₀)).eventually_mem
      (Complex.isOpen_slitPlane.mem_nhds (by simp [h₀]))
  refine ⟨fun z ↦ Complex.log (f z / f z₀) + Complex.log (f z₀), ?_⟩
  filter_upwards [hf, hs] with z h₁ h₂
  exact ⟨((h₁.div_const _).clog h₂).add continuousAt_const, by
    rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero h₂), Complex.exp_log h₀,
      div_mul_cancel₀ _ h₀]⟩

variable {G : FramedQuiver} {T : DiskData G} {z₀ : ℂ}

namespace IsWeakDisk

/-- A simple root of `P i z₀` extends to a holomorphic family of roots of `P i z`. -/
theorem exists_root (hT : IsWeakDisk T) (hz : z₀ ∈ 𝔻) (i : Fin G.n) {y₀ : ℂ}
    (h₀ : (T.P i z₀).IsRoot y₀) (h₁ : (T.P i z₀).derivative.eval y₀ ≠ 0) :
    ∃ y : ℂ → ℂ, y z₀ = y₀ ∧ ContDiffAt ℂ 1 y z₀ ∧ ∀ᶠ z in 𝓝 z₀, (T.P i z).IsRoot (y z) := by
  -- the function `(z, t) ↦ P i z (t)`, written as a finite sum
  let f : ℂ × ℂ → ℂ := fun q ↦ ∑ k ∈ Finset.range (G.d i + 1), (T.P i q.1).coeff k * q.2 ^ k
  have hf (z : ℂ) (hz' : (T.P i z).natDegree < G.d i + 1) (t : ℂ) : f (z, t) = (T.P i z).eval t :=
    (eval_eq_sum_range' hz' t).symm
  have hn := hT.eventually_natDegree_P hz i
  have hsm : ContDiffAt ℂ 1 f (z₀, y₀) := by
    refine ContDiffAt.sum fun k _ ↦ ContDiffAt.mul ?_ (contDiffAt_snd.pow k)
    exact (((hT.holo i k).1.differentiableOn.contDiffOn isOpen_𝔻).contDiffAt
      (isOpen_𝔻.mem_nhds hz)).comp (z₀, y₀) contDiffAt_fst
  have hA : HasFDerivAt (fun t ↦ f (z₀, t))
      ((ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ h₁) : ℂ ≃L[ℂ] ℂ) : ℂ →L[ℂ] ℂ) y₀ := by
    simp_rw [hf z₀ hn.self_of_nhds]
    convert ((T.P i z₀).hasDerivAt y₀).hasFDerivAt using 1
    ext
    simp
  obtain ⟨y, hy₀, hy, hroot, -⟩ := hsm.exists_contDiffAt_zero_continuation one_ne_zero
    ((hf z₀ hn.self_of_nhds y₀).trans h₀) hA ⟨_, rfl⟩
  refine ⟨y, hy₀, hy, ?_⟩
  filter_upwards [hroot, hn] with z h h'
  exact (hf z h' (y z)).symm.trans h

/-- **The logarithmic coordinates exist** near every point of the open disk that a weak disk does
not send to a matter or a root divisor. -/
theorem exists_isLogLift (hT : IsWeakDisk T) (hz : z₀ ∈ 𝔻) (h : matterFn T z₀ * rootFn T z₀ ≠ 0) :
    ∃ U : Opens ℂ, z₀ ∈ U ∧ (U : Set ℂ) ⊆ 𝔻 ∧ ∃ w, IsLogLift T U w := by
  obtain ⟨hm, hr⟩ := mul_ne_zero_iff.1 h
  have hmon (z : ℂ) (hz' : z ∈ 𝔻) (i : Fin G.n) := hT.monic i z (𝔻_subset_𝔻c hz')
  choose y₀ hy₀ using fun i ↦ exists_eq_prod_X_sub_C (hmon z₀ hz i).1 (hmon z₀ hz i).2
  have hroot (p : Strand G) : (T.P p.1 z₀).IsRoot (y₀ p.1 p.2) := by
    rw [hy₀, IsRoot.def, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ p.2) (by simp)
  have hsimple (p : Strand G) : (T.P p.1 z₀).derivative.eval (y₀ p.1 p.2) ≠ 0 := fun e ↦
    hr ((rootFn_eq_zero_iff fun i ↦ (hmon z₀ hz i).1).2 ⟨p.1, _, hroot p, e⟩)
  have hA₀ : T.AtPoint z₀
      (fun p ↦ (T.Q p.1 z₀).eval (y₀ p.1 p.2) / (T.P p.1 z₀).derivative.eval (y₀ p.1 p.2))
      (fun p ↦ y₀ p.1 p.2) := ⟨hy₀, fun p ↦ (div_mul_cancel₀ _ (hsimple p)).symm⟩
  have hinj (p q : Strand G) (hpq : p ≠ q) (hl : p.1 = q.1) : y₀ p.1 p.2 ≠ y₀ q.1 q.2 := fun e ↦
    hr (hA₀.rootFn_eq_zero_iff.2 ⟨p, q, hpq, hl, e⟩)
  -- the coordinates `y_p` and `u_p`
  choose y hy₁ hy₂ hy₃ using fun p : Strand G ↦ hT.exists_root hz p.1 (hroot p) (hsimple p)
  let u (p : Strand G) (z : ℂ) : ℂ := (T.Q p.1 z).eval (y p z) / (T.P p.1 z).derivative.eval (y p z)
  have hyd (p : Strand G) : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ (y p) z := by
    filter_upwards [(hy₂ p).eventually (by simp)] with z hz' using hz'.differentiableAt one_ne_zero
  have hP (p : Strand G) : ∀ᶠ z in 𝓝 z₀, (T.P p.1 z).derivative.eval (y p z) ≠ 0 :=
    (hT.differentiableAt_eval_derivative hz p.1 (hyd p).self_of_nhds).continuousAt.eventually_ne
      (by rw [hy₁]; exact hsimple p)
  have hD : ∀ᶠ z in 𝓝 z₀, z ∈ 𝔻 := isOpen_𝔻.mem_nhds hz
  have huc (p : Strand G) : ∀ᶠ z in 𝓝 z₀, ContinuousAt (u p) z := by
    filter_upwards [hD, hyd p, hP p] with z h₁ h₂ h₃
    exact (hT.differentiableAt_eval_Q h₁ p.1 h₂).continuousAt.div
      (hT.differentiableAt_eval_derivative h₁ p.1 h₂).continuousAt h₃
  have hy0 (p : Strand G) : y p z₀ ≠ 0 := fun e ↦ by
    refine hT.eval_zero p.1 z₀ (𝔻_subset_𝔻c hz) ?_
    have := hroot p
    rwa [← hy₁, e] at this
  have hu0 (p : Strand G) : u p z₀ ≠ 0 := by
    refine div_ne_zero (fun e ↦ hm ?_) (by rw [hy₁]; exact hsimple p)
    rw [hy₁] at e
    refine (matterFn_eq_zero_iff fun i ↦ (hmon z₀ hz i).1).2 ?_
    obtain ⟨r, hr', e'⟩ | ⟨j, hj | hj, e'⟩ := hT.zeros p.1 z₀ hz _ (hroot p) e
    · exact .inl ⟨r, by rw [hr', ← e']; exact hroot p⟩
    · exact .inr ⟨p.1, j, hj, _, hroot p, e'⟩
    · exact .inr ⟨j, p.1, hj, _, e', hroot p⟩
  choose a ha using fun p : Strand G ↦
    exists_eventually_exp_eq ((hyd p).mono fun _ h ↦ h.continuousAt) (hy0 p)
  choose b hb using fun p : Strand G ↦ exists_eventually_exp_eq (huc p) (hu0 p)
  have hne : ∀ᶠ z in 𝓝 z₀, ∀ p q : Strand G, p ≠ q → p.1 = q.1 → y p z ≠ y q z := by
    refine eventually_all.2 fun p ↦ eventually_all.2 fun q ↦ ?_
    by_cases hpq : p ≠ q ∧ p.1 = q.1
    · filter_upwards [((hyd p).self_of_nhds.continuousAt.sub
        (hyd q).self_of_nhds.continuousAt).eventually_ne (sub_ne_zero.2
          (by rw [hy₁, hy₁]; exact hinj p q hpq.1 hpq.2))] with z h _ _ using sub_ne_zero.1 h
    · exact .of_forall fun z h h' ↦ absurd ⟨h, h'⟩ hpq
  obtain ⟨U, hU, hUo, hzU⟩ := eventually_nhds_iff.1 (hD.and (hne.and ((eventually_all.2 ha).and
    ((eventually_all.2 hb).and ((eventually_all.2 hy₃).and (eventually_all.2 hP))))))
  have hat (z : ℂ) (hz' : z ∈ U) : T.AtPoint z (fun p ↦ Complex.exp (b p z))
      (fun p ↦ Complex.exp (a p z)) := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hU z hz'
    refine ⟨fun i ↦ ?_, fun p ↦ ?_⟩
    · simp only [(h₃ _).2]
      refine eq_prod_X_sub_C (hmon z h₁ i).1 (hmon z h₁ i).2 (fun α β e ↦ ?_) fun α ↦ h₅ ⟨i, α⟩
      by_contra hαβ
      exact h₂ ⟨i, α⟩ ⟨i, β⟩ (by simpa using hαβ) rfl e
    · simp only [(h₃ _).2, (h₄ _).2]
      exact (div_mul_cancel₀ _ (h₆ p)).symm
  refine ⟨⟨U, hUo⟩, hzU, fun z hz' ↦ (hU z hz').1, fun z p ↦ (a p z, b p z), ?_, hat, ?_⟩
  · intro z hz'
    obtain ⟨-, -, h₃, h₄, -⟩ := hU z hz'
    exact (continuousAt_pi.2 fun p ↦ (h₃ p).1.prodMk (h₄ p).1).continuousWithinAt
  · intro z hz' e
    obtain ⟨p, q, hpq, hl, e'⟩ := (hat z hz').rootFn_eq_zero_iff.1 e
    obtain ⟨-, h₂, h₃, -⟩ := hU z hz'
    exact h₂ p q hpq hl (by rwa [(h₃ p).2, (h₃ q).2] at e')

/-- **The disks are pseudoholomorphic.** Near every point of the open disk that is not mapped to a
matter or a root divisor, a weak disk is given in the coordinates `(log y_p, log u_p)` by a
pseudoholomorphic map for the constant complex structures. -/
theorem exists_isPseudoholomorphicOn (hT : IsWeakDisk T) (hz : z₀ ∈ 𝔻)
    (h : matterFn T z₀ * rootFn T z₀ ≠ 0) :
    ∃ U : Opens ℂ, z₀ ∈ U ∧ (U : Set ℂ) ⊆ 𝔻 ∧ ∃ w, IsLogLift T U w ∧
      IsPseudoholomorphicOn (stdJ ℂ) (stdJ (Strand G → ℂ × ℂ)) w U := by
  obtain ⟨U, hzU, hU, w, hw⟩ := hT.exists_isLogLift hz h
  exact ⟨U, hzU, hU, w, hw, hw.isPseudoholomorphicOn hT hU⟩

end IsWeakDisk

end Coulomb

end
