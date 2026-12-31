/-
Copyright (c) 2026 Will Cook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Cook
-/
module

public import CoulombFloer.Disk
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Tactic

/-!
# Lemmas on the families of polynomials that describe disks

The first part concerns a point of `T/W` and the pair of polynomials `P = ∏ (t - y_α)`,
`Q (y_α) = u_α P' (y_α)`. The sum of the `u_α` is a coefficient of `Q`, so the superpotential
`W = ∑ u_p` has no pole at the root divisor. The functions `matterFn` and `rootFn` are zero exactly
on the walls that Section 3.4 removes from `T`.

The second part concerns weak triangles. A wrapped Lagrangian lies over `T_O`, so a weak triangle
does not meet the divisors on the boundary of the disk, and by the identity theorem it meets them
in finitely many points. The coordinates of a boundary point are determined by the polynomials.

## Main statements

* `Coulomb.superpotential`, `Coulomb.DiskData.AtPoint.sum_u_eq`: the sum of the `u_p`.
* `Coulomb.matterFn_eq_zero_iff`, `Coulomb.rootFn_eq_zero_iff`: the zero loci.
* `Coulomb.DiskData.On.eq_of_on`: the coordinates of a boundary point are unique.
* `Coulomb.IsWeakTriangle.finite_zeros`: a weak triangle meets the divisors in finitely many points.
-/

@[expose] public noncomputable section

open Polynomial Set
open scoped Real

namespace Coulomb

variable {G : FramedQuiver} {stop : ℝ} {c c₁ c₂ c₃ : Config G}

/-! ### Polynomials in one variable -/

/-- For pairwise distinct `y_α` and a polynomial `Q` of degree less than `d`, the sum of the values
`Q (y_α) / P' (y_α)` with `P = ∏ (t - y_α)` is the coefficient of `t ^ (d - 1)` in `Q`. -/
theorem superpotential {d : ℕ} {y : Fin d → ℂ} (hy : Function.Injective y) {Q : ℂ[X]}
    (hQ : Q.degree < d) :
    ∑ α, Q.eval (y α) / (∏ β, (X - C (y β))).derivative.eval (y α) = Q.coeff (d - 1) := by
  have h := Lagrange.coeff_eq_sum (s := Finset.univ) (v := y) hy.injOn (P := Q) (by simpa using hQ)
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [h]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have h' := Lagrange.eval_nodal_derivative_eval_node_eq (s := Finset.univ) (v := y)
    (Finset.mem_univ α)
  rw [Lagrange.eval_nodal] at h'
  rw [← h', Lagrange.nodal]

/-- The derivative of `∏ (t - y_α)` does not vanish at `y_α` if the `y_α` are distinct. -/
theorem eval_derivative_prod_ne_zero {d : ℕ} {y : Fin d → ℂ} (hy : Function.Injective y)
    (α : Fin d) : (∏ β, (X - C (y β))).derivative.eval (y α) ≠ 0 := by
  have h := Lagrange.eval_nodal_derivative_eval_node_eq (s := Finset.univ) (v := y)
    (Finset.mem_univ α)
  rw [Lagrange.eval_nodal, Lagrange.nodal] at h
  rw [h, Finset.prod_ne_zero_iff]
  exact fun β hβ ↦ sub_ne_zero.2 fun e ↦ (Finset.mem_erase.1 hβ).1 (hy e).symm

/-- The resultant over `ℂ` of a monic polynomial and a second polynomial is zero exactly if they
have a common root. -/
theorem resultant_eq_zero_iff_exists_isRoot {P Q : ℂ[X]} (hP : P.Monic) :
    P.resultant Q = 0 ↔ ∃ y, P.IsRoot y ∧ Q.IsRoot y := by
  rw [resultant_eq_zero_iff, and_iff_right (Or.inl hP.ne_zero),
    isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
  simp [IsRoot.def, not_or]

/-- The discriminant of a monic polynomial over `ℂ` is zero exactly if there is a multiple root. -/
theorem discr_eq_zero_iff_exists_isRoot {P : ℂ[X]} (hP : P.Monic) :
    P.discr = 0 ↔ ∃ y, P.IsRoot y ∧ P.derivative.IsRoot y := by
  obtain h0 | h0 := Nat.eq_zero_or_pos P.natDegree
  · rw [eq_one_of_monic_natDegree_zero hP h0, ← C_1, discr_C]
    simp
  have h := resultant_deriv (natDegree_pos_iff_degree_pos.1 h0)
  rw [← natDegree_derivative, hP.leadingCoeff, mul_one] at h
  rw [← resultant_eq_zero_iff_exists_isRoot hP, h, mul_eq_zero, or_iff_right]
  exact pow_ne_zero _ (by norm_num)

/-! ### The zero loci of the equations of the divisors -/

/-- `matterFn` is zero exactly if the disk meets a matter divisor: a root of `P i` is the red point
`a_r` with label `i`, or `P i` and `P j` have a common root for an arrow `(i) → (j)`. -/
theorem matterFn_eq_zero_iff {T : DiskData G} {z : ℂ} (hT : ∀ i, (T.P i z).Monic) :
    matterFn T z = 0 ↔ (∃ r, (T.P (G.redLab r) z).IsRoot (G.a r)) ∨
      ∃ i j, G.arr i j ∧ ∃ y, (T.P i z).IsRoot y ∧ (T.P j z).IsRoot y := by
  rw [matterFn, mul_eq_zero, Finset.prod_eq_zero_iff, Finset.prod_eq_zero_iff]
  refine or_congr (by simp [IsRoot.def]) ⟨?_, ?_⟩
  · rintro ⟨x, -, hx⟩
    split_ifs at hx with ha
    · exact ⟨x.1, x.2, ha, (resultant_eq_zero_iff_exists_isRoot (hT _)).1 hx⟩
    · exact absurd hx one_ne_zero
  · rintro ⟨i, j, ha, hy⟩
    refine ⟨(i, j), Finset.mem_univ _, ?_⟩
    rw [ite_eq_left ha]
    exact (resultant_eq_zero_iff_exists_isRoot (hT _)).2 hy

/-- `rootFn` is zero exactly if the disk meets the root divisor: some `P i` has a multiple root. -/
theorem rootFn_eq_zero_iff {T : DiskData G} {z : ℂ} (hT : ∀ i, (T.P i z).Monic) :
    rootFn T z = 0 ↔ ∃ i y, (T.P i z).IsRoot y ∧ (T.P i z).derivative.IsRoot y := by
  simp [rootFn, Finset.prod_eq_zero_iff, discr_eq_zero_iff_exists_isRoot (hT _)]

namespace DiskData.AtPoint

variable {T : DiskData G} {z : ℂ} {u y : Strand G → ℂ}

theorem monic (h : T.AtPoint z u y) (i : Fin G.n) : (T.P i z).Monic := by
  rw [h.base]
  exact monic_prod_X_sub_C _ _

theorem isRoot_iff (h : T.AtPoint z u y) (i : Fin G.n) (x : ℂ) :
    (T.P i z).IsRoot x ↔ ∃ α, x = y ⟨i, α⟩ := by
  rw [h.base, IsRoot.def, eval_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

/-- In coordinates, `matterFn` is zero exactly on the walls `y_p = a_r` and `y_p = y_q`, for `r`
with the label of `p` and for an arrow from the label of `p` to the label of `q`. -/
theorem matterFn_eq_zero_iff (h : T.AtPoint z u y) :
    matterFn T z = 0 ↔ (∃ p r, G.redLab r = p.1 ∧ y p = G.a r) ∨
      ∃ p q, G.arr p.1 q.1 ∧ y p = y q := by
  rw [Coulomb.matterFn_eq_zero_iff h.monic]
  simp only [h.isRoot_iff]
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨r, α, hr⟩
    exact ⟨⟨_, α⟩, r, rfl, hr.symm⟩
  · rintro ⟨⟨i, α⟩, r, rfl, hr⟩
    exact ⟨r, α, hr.symm⟩
  · rintro ⟨i, j, ha, _, ⟨α, rfl⟩, β, hβ⟩
    exact ⟨⟨i, α⟩, ⟨j, β⟩, ha, hβ⟩
  · rintro ⟨⟨i, α⟩, ⟨j, β⟩, ha, e⟩
    exact ⟨i, j, ha, _, ⟨α, rfl⟩, β, e⟩

/-- In coordinates, `rootFn` is zero exactly if two coordinates `y_p`, `y_q` with the same label are
equal. -/
theorem rootFn_eq_zero_iff (h : T.AtPoint z u y) :
    rootFn T z = 0 ↔ ∃ p q, p ≠ q ∧ p.1 = q.1 ∧ y p = y q := by
  rw [Coulomb.rootFn_eq_zero_iff h.monic]
  constructor
  · rintro ⟨i, x, hx, hx'⟩
    obtain ⟨α, rfl⟩ := (h.isRoot_iff i x).1 hx
    by_contra! hne
    rw [h.base] at hx'
    refine eval_derivative_prod_ne_zero (y := fun β ↦ y ⟨i, β⟩) (fun β γ e ↦ ?_) α hx'
    by_contra hβ
    exact hne ⟨i, β⟩ ⟨i, γ⟩ (by simpa using hβ) rfl e
  · rintro ⟨⟨i, α⟩, ⟨j, β⟩, hne, hl, e⟩
    obtain rfl : i = j := hl
    have hαβ : α ≠ β := fun e' ↦ hne (by rw [e'])
    refine ⟨i, y ⟨i, α⟩, (h.isRoot_iff _ _).2 ⟨α, rfl⟩, ?_⟩
    have hP : T.P i z = (X - C (y ⟨i, α⟩)) * ((X - C (y ⟨i, α⟩)) *
        ∏ γ ∈ (Finset.univ.erase α).erase β, (X - C (y ⟨i, γ⟩))) := by
      rw [h.base, ← Finset.mul_prod_erase _ _ (Finset.mem_univ α),
        ← Finset.mul_prod_erase (Finset.univ.erase α) _
          (Finset.mem_erase.2 ⟨hαβ.symm, Finset.mem_univ β⟩), ← e]
    rw [hP]
    simp [IsRoot.def, derivative_mul]

/-- The sum of the coordinates `u_{i,α}` over `α` is the coefficient of `t ^ (d i - 1)` in `Q i`,
at a point where the `y_{i,α}` are distinct. -/
theorem sum_u (h : T.AtPoint z u y) (i : Fin G.n)
    (hy : Function.Injective fun α ↦ y ⟨i, α⟩) (hQ : (T.Q i z).degree < G.d i) :
    ∑ α, u ⟨i, α⟩ = (T.Q i z).coeff (G.d i - 1) := by
  rw [← superpotential hy hQ]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hf := h.fibre ⟨i, α⟩
  rw [h.base] at hf
  exact (eq_div_iff (eval_derivative_prod_ne_zero hy α)).2 hf.symm

/-- **The superpotential** `W = ∑ u_p` of Theorem 1.2 on a family of pairs: it is the sum of the
coefficients of `t ^ (d i - 1)` in `Q i`. These are holomorphic functions on a weak disk, so that
`W` has no pole where the disk meets the root divisor. -/
theorem sum_u_eq (h : T.AtPoint z u y) (hy : rootFn T z ≠ 0)
    (hQ : ∀ i, (T.Q i z).degree < G.d i) :
    ∑ p, u p = ∑ i, (T.Q i z).coeff (G.d i - 1) := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ h.sum_u i (fun α β e ↦ ?_) (hQ i)
  by_contra hne
  exact hy (h.rootFn_eq_zero_iff.2 ⟨⟨i, α⟩, ⟨i, β⟩, by simpa using hne, rfl, e⟩)

end DiskData.AtPoint

/-! ### Points of a wrapped Lagrangian -/

/-- Equal values of `exp (a + i b)` have equal `a`, and the `b` differ by a multiple of `2π`. -/
theorem exp_add_mul_I_inj {a b a' b' : ℝ}
    (h : Complex.exp (a + b * Complex.I) = Complex.exp (a' + b' * Complex.I)) :
    a = a' ∧ ∃ m : ℤ, b - b' = 2 * π * m := by
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h₁ : a = a' := by simpa using congrArg Complex.re hm
  have h₂ : b = b' + m * (2 * π) := by simpa using congrArg Complex.im hm
  exact ⟨h₁, m, by linarith⟩

/-- The Lagrangian `T_c^w` lies over `T_O`: two coordinates `y_p` with linked labels are
different. -/
theorem Wrapped.eq_of_y_eq (L : Wrapped stop c) {ρ ρ' : Strand G → ℝ} {p q : Strand G}
    (hl : Linked p.1 q.1) (h : L.y ρ p = L.y ρ' q) : p = q ∧ ρ p = ρ' q := by
  obtain ⟨hρ, m, hm⟩ := exp_add_mul_I_inj h
  refine ⟨?_, hρ⟩
  by_contra hne
  rw [← hρ] at hm
  exact (L.avoids_strand p q hne hl (ρ p)).1 m hm

/-- The Lagrangian `T_c^w` lies over `T_O`: a coordinate `y_p` is different from the red points
with the label of `p`. -/
theorem Wrapped.y_ne_red (L : Wrapped stop c) (ρ : Strand G → ℝ) {p : Strand G} {r : G.Red}
    (hl : G.redLab r = p.1) : L.y ρ p ≠ G.a r := by
  intro h
  obtain ⟨hρ, m, hm⟩ := exp_add_mul_I_inj h
  rw [hρ] at hm
  exact (L.avoids_red p r hl).1 m hm

namespace DiskData.On

variable {T : DiskData G} {z : ℂ} {L : Wrapped stop c} {ρ r ρ' r' : Strand G → ℝ}

/-- Where a family lies on a wrapped Lagrangian it does not meet a matter divisor. -/
theorem matterFn_ne_zero (h : T.On z L ρ r) : matterFn T z ≠ 0 := by
  rw [Ne, DiskData.AtPoint.matterFn_eq_zero_iff h]
  rintro (⟨p, s, hl, e⟩ | ⟨p, q, ha, e⟩)
  · exact L.y_ne_red ρ hl e
  · obtain rfl := (L.eq_of_y_eq (Or.inr (Or.inl ha)) e).1
    exact G.irrefl _ ha

/-- Where a family lies on a wrapped Lagrangian it does not meet the root divisor. -/
theorem rootFn_ne_zero (h : T.On z L ρ r) : rootFn T z ≠ 0 := by
  rw [Ne, DiskData.AtPoint.rootFn_eq_zero_iff h]
  rintro ⟨p, q, hne, hl, e⟩
  exact hne (L.eq_of_y_eq (Or.inl hl) e).1

/-- The coordinates `(ρ, r)` of a point of a wrapped Lagrangian are determined by the pair of
polynomials. So a pair of polynomials is one point of the Lagrangian, although the strands of `c`
are numbered. -/
theorem eq_of_on (h : T.On z L ρ r) (h' : T.On z L ρ' r') : ρ = ρ' ∧ r = r' := by
  have hy : ∀ p, ρ p = ρ' p := fun p ↦ by
    obtain ⟨α, hα⟩ := (DiskData.AtPoint.isRoot_iff h' p.1 (L.y ρ p)).1
      ((DiskData.AtPoint.isRoot_iff h p.1 _).2 ⟨p.2, rfl⟩)
    obtain ⟨e, e'⟩ := L.eq_of_y_eq (p := p) (q := ⟨p.1, α⟩) (Or.inl rfl) hα
    rwa [← e] at e'
  obtain rfl : ρ = ρ' := funext hy
  refine ⟨rfl, funext fun p ↦ ?_⟩
  have hne : (T.P p.1 z).derivative.eval (L.y ρ p) ≠ 0 := by
    rw [h.base]
    refine eval_derivative_prod_ne_zero (y := fun β ↦ L.y ρ ⟨p.1, β⟩) (fun β γ e ↦ ?_) p.2
    simpa using (L.eq_of_y_eq (p := ⟨p.1, β⟩) (q := ⟨p.1, γ⟩) (Or.inl rfl) e).1
  exact (exp_add_mul_I_inj (mul_right_cancel₀ hne ((h.fibre p).symm.trans (h'.fibre p)))).1

end DiskData.On

/-! ### Holomorphic dependence on the point of the disk -/

theorem closure_𝔻 : closure 𝔻 = 𝔻c := closure_ball 0 one_ne_zero

theorem isOpen_𝔻 : IsOpen 𝔻 := Metric.isOpen_ball

theorem 𝔻_subset_𝔻c : 𝔻 ⊆ 𝔻c := Metric.ball_subset_closedBall

section DiffContOnCl

variable {s : Set ℂ} {f g : ℂ → ℂ}

theorem diffContOnCl_congr (hf : DiffContOnCl ℂ f s) (h : EqOn g f (closure s)) :
    DiffContOnCl ℂ g s :=
  ⟨hf.differentiableOn.congr fun _ hz ↦ h (subset_closure hz), hf.continuousOn.congr h⟩

theorem diffContOnCl_mul (hf : DiffContOnCl ℂ f s) (hg : DiffContOnCl ℂ g s) :
    DiffContOnCl ℂ (fun z ↦ f z * g z) s :=
  hf.smul hg

theorem diffContOnCl_finsetSum {ι : Type*} (t : Finset ι) {f : ι → ℂ → ℂ}
    (hf : ∀ i ∈ t, DiffContOnCl ℂ (f i) s) : DiffContOnCl ℂ (fun z ↦ ∑ i ∈ t, f i z) s :=
  ⟨DifferentiableOn.fun_sum fun i hi ↦ (hf i hi).differentiableOn,
    continuousOn_finsetSum _ fun i hi ↦ (hf i hi).continuousOn⟩

theorem diffContOnCl_finsetProd {ι : Type*} (t : Finset ι) {f : ι → ℂ → ℂ}
    (hf : ∀ i ∈ t, DiffContOnCl ℂ (f i) s) : DiffContOnCl ℂ (fun z ↦ ∏ i ∈ t, f i z) s :=
  ⟨DifferentiableOn.fun_finsetProd fun i hi ↦ (hf i hi).differentiableOn,
    continuousOn_finsetProd _ fun i hi ↦ (hf i hi).continuousOn⟩

/-- The resultant, at fixed degrees, of two families with holomorphic coefficients. -/
theorem diffContOnCl_resultant {P Q : ℂ → ℂ[X]} (m n : ℕ)
    (hP : ∀ k, DiffContOnCl ℂ (fun z ↦ (P z).coeff k) s)
    (hQ : ∀ k, DiffContOnCl ℂ (fun z ↦ (Q z).coeff k) s) :
    DiffContOnCl ℂ (fun z ↦ (P z).resultant (Q z) m n) s := by
  simp only [resultant, Matrix.det_apply', sylvester, Matrix.of_apply]
  refine diffContOnCl_finsetSum _ fun σ _ ↦ diffContOnCl_mul diffContOnCl_const
    (diffContOnCl_finsetProd _ fun j _ ↦ ?_)
  induction j using Fin.addCases with
  | left j =>
    simp only [Fin.addCases_left]
    split_ifs
    exacts [hQ _, diffContOnCl_const]
  | right j =>
    simp only [Fin.addCases_right]
    split_ifs
    exacts [hP _, diffContOnCl_const]

end DiffContOnCl

namespace IsWeakDisk

variable {T : DiskData G}

/-- The equation of the matter divisors is holomorphic along a weak disk. -/
theorem diffContOnCl_matterFn (hT : IsWeakDisk T) : DiffContOnCl ℂ (matterFn T) 𝔻 := by
  refine diffContOnCl_mul (diffContOnCl_finsetProd _ fun r _ ↦ ?_)
    (diffContOnCl_finsetProd _ fun x _ ↦ ?_)
  · refine diffContOnCl_congr (diffContOnCl_finsetSum (Finset.range (G.d (G.redLab r) + 1))
      fun k _ ↦ (hT.holo (G.redLab r) k).1.smul_const (G.a r ^ k)) fun z hz ↦ ?_
    rw [closure_𝔻] at hz
    simp only [eval_eq_sum_range, (hT.monic _ z hz).2, smul_eq_mul]
  · split_ifs
    · refine diffContOnCl_congr (diffContOnCl_resultant (G.d x.1) (G.d x.2)
        (fun k ↦ (hT.holo x.1 k).1) fun k ↦ (hT.holo x.2 k).1) fun z hz ↦ ?_
      rw [closure_𝔻] at hz
      simp only [(hT.monic _ z hz).2]
    · exact diffContOnCl_const

/-- The equation of the root divisor is holomorphic along a weak disk. -/
theorem diffContOnCl_rootFn (hT : IsWeakDisk T) : DiffContOnCl ℂ (rootFn T) 𝔻 := by
  refine diffContOnCl_finsetProd _ fun i _ ↦ ?_
  obtain h0 | h0 := Nat.eq_zero_or_pos (G.d i)
  · refine diffContOnCl_congr (diffContOnCl_const (c := 1)) fun z hz ↦ ?_
    rw [closure_𝔻] at hz
    obtain ⟨hm, hd⟩ := hT.monic i z hz
    simp only [eq_one_of_monic_natDegree_zero hm (hd.trans h0)]
    rw [← C_1, discr_C]
  · refine diffContOnCl_congr ((diffContOnCl_const
      (c := ((-1) ^ (G.d i * (G.d i - 1) / 2) : ℂ))).smul
      (diffContOnCl_resultant (G.d i) (G.d i - 1) (fun k ↦ (hT.holo i k).1)
        (Q := fun z ↦ (T.P i z).derivative) fun k ↦ ?_)) fun z hz ↦ ?_
    · simp only [coeff_derivative]
      exact (hT.holo i (k + 1)).1.smul_const _
    · rw [closure_𝔻] at hz
      obtain ⟨hm, hd⟩ := hT.monic i z hz
      have h := resultant_deriv (natDegree_pos_iff_degree_pos.1 (hd ▸ h0))
      rw [hd, hm.leadingCoeff, mul_one] at h
      simp only [h, smul_eq_mul, ← mul_assoc, ← mul_pow]
      simp

end IsWeakDisk

/-- A function that is holomorphic in the open disk, continuous on the closed disk and without zeros
on the circle has finitely many zeros. -/
theorem finite_zeros_of_diffContOnCl {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f 𝔻)
    (h : ∀ z ∈ Metric.sphere (0 : ℂ) 1, f z ≠ 0) : {z ∈ 𝔻 | f z = 0}.Finite := by
  by_contra hinf
  have hc : ContinuousOn f 𝔻c := closure_𝔻 ▸ hf.continuousOn
  obtain ⟨z₀, hz₀, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
    (isCompact_closedBall (0 : ℂ) 1) fun z hz ↦ 𝔻_subset_𝔻c hz.1
  rw [accPt_iff_frequently_nhdsNE] at hacc
  have h0 : f z₀ = 0 := by
    have hcl : IsClosed (𝔻c ∩ f ⁻¹' {0}) :=
      hc.preimage_isClosed_of_isClosed Metric.isClosed_closedBall isClosed_singleton
    have : z₀ ∈ closure (𝔻c ∩ f ⁻¹' {0}) :=
      mem_closure_iff_frequently.2 ((hacc.filter_mono nhdsWithin_le_nhds).mono
        fun z hz ↦ ⟨𝔻_subset_𝔻c hz.1, hz.2⟩)
    exact (hcl.closure_eq ▸ this).2
  have hz : z₀ ∈ 𝔻 := by
    rcases (Metric.mem_closedBall.1 hz₀).lt_or_eq with h' | h'
    · exact h'
    · exact absurd h0 (h z₀ h')
  have he : EqOn f 0 𝔻 :=
    (hf.differentiableOn.analyticOnNhd isOpen_𝔻).eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected hz (hacc.mono fun z hz ↦ hz.2)
  have he' : EqOn f 0 𝔻c := he.of_subset_closure hc continuousOn_const 𝔻_subset_𝔻c
    closure_𝔻.ge
  exact h 1 (by simp) (he' (by simp [𝔻c]))

/-- Each point of the circle lies on one of the three arcs of a triangle. -/
theorem mem_arc_of_mem_sphere {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    z ∈ arc 0 (2 * π / 3) ∨ z ∈ arc (2 * π / 3) (4 * π / 3) ∨ z ∈ arc (4 * π / 3) (2 * π) := by
  obtain ⟨t, h0, h1, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 2 * π ∧ Complex.exp (t * Complex.I) = z := by
    have hz' : Complex.exp (z.arg * Complex.I) = z := by
      have := Complex.norm_mul_exp_arg_mul_I z
      rwa [mem_sphere_zero_iff_norm.1 hz, Complex.ofReal_one, one_mul] at this
    obtain ⟨h₁, h₂⟩ := Complex.arg_mem_Ioc z
    obtain h | h := le_total 0 z.arg
    · exact ⟨z.arg, h, by linarith [Real.pi_pos], hz'⟩
    · refine ⟨z.arg + 2 * π, by linarith [Real.pi_pos], by linarith, ?_⟩
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, hz']
  obtain h | h := le_total t (2 * π / 3)
  · exact Or.inl ⟨t, ⟨h0, h⟩, rfl⟩
  obtain h' | h' := le_total t (4 * π / 3)
  · exact Or.inr (Or.inl ⟨t, ⟨h, h'⟩, rfl⟩)
  · exact Or.inr (Or.inr ⟨t, ⟨h', h1⟩, rfl⟩)

namespace IsWeakTriangle

variable {L₁ : Wrapped stop c₁} {L₂ : Wrapped stop c₂} {L₃ : Wrapped stop c₃} {T : DiskData G}

/-- A weak triangle does not meet the divisors on the boundary of the disk. -/
theorem ne_zero_of_mem_sphere (hT : IsWeakTriangle L₁ L₂ L₃ T) {z : ℂ}
    (hz : z ∈ Metric.sphere (0 : ℂ) 1) : matterFn T z ≠ 0 ∧ rootFn T z ≠ 0 := by
  obtain h | h | h := mem_arc_of_mem_sphere hz
  · obtain ⟨ρ, r, h⟩ := hT.arc₁ z h
    exact ⟨h.matterFn_ne_zero, h.rootFn_ne_zero⟩
  · obtain ⟨ρ, r, h⟩ := hT.arc₂ z h
    exact ⟨h.matterFn_ne_zero, h.rootFn_ne_zero⟩
  · obtain ⟨ρ, r, h⟩ := hT.arc₃ z h
    exact ⟨h.matterFn_ne_zero, h.rootFn_ne_zero⟩

/-- A weak triangle meets the matter divisors in finitely many points and the root divisor in
finitely many points, so that the intersection numbers of Section 7 and Section 8 are numbers of
points of finite sets. -/
theorem finite_zeros (hT : IsWeakTriangle L₁ L₂ L₃ T) :
    {z ∈ 𝔻 | matterFn T z = 0}.Finite ∧ {z ∈ 𝔻 | rootFn T z = 0}.Finite :=
  ⟨finite_zeros_of_diffContOnCl hT.diffContOnCl_matterFn fun _ hz ↦ (hT.ne_zero_of_mem_sphere hz).1,
    finite_zeros_of_diffContOnCl hT.diffContOnCl_rootFn fun _ hz ↦ (hT.ne_zero_of_mem_sphere hz).2⟩

/-- The points over arrows `(i) → (j)` at which `u` is zero on the strand of label `(i)` are
finitely many. Their number gives the sign of a triangle. -/
theorem finite_tail (hT : IsWeakTriangle L₁ L₂ L₃ T) :
    {z ∈ 𝔻 | ∃ i j y, G.arr i j ∧ (T.P i z).IsRoot y ∧ (T.P j z).IsRoot y ∧
      (T.Q i z).IsRoot y}.Finite := by
  refine hT.finite_zeros.1.subset ?_
  rintro z ⟨hz, i, j, y, ha, hi, hj, -⟩
  exact ⟨hz, (matterFn_eq_zero_iff fun k ↦ (hT.monic k z (𝔻_subset_𝔻c hz)).1).2
    (Or.inr ⟨i, j, ha, y, hi, hj⟩)⟩

end IsWeakTriangle

end Coulomb

end
