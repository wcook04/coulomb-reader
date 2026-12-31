/-
Copyright (c) 2026 Will Cook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Cook
-/
module

public import CoulombFloer.DiagramCrossings
public import CoulombFloer.DiskExamples
public import CoulombFloer.KLRWLift
public import CoulombFloer.OneVertex
public import CoulombFloer.Statement
public import CoulombFloer.Winding
public import Mathlib.Tactic

/-!
# Small cases of the statements

Three checks of the definitions that the main theorem uses.

*Coefficients.* The product of taut diagrams with the coefficients of `Coulomb.Stage2`, for one and
for two strands: one strand without red points, one strand and one red point, two strands of equal
label, and two strands whose labels are joined by an arrow. The results are those of Figure 1(a),
(b), (c) at `η = 1`.

*Weights.* For one vertex with `d = 1` every holomorphic triangle adds one dot for each point where
it meets the framing divisor. This is `Coulomb.wt_eq_add_matterNo`, which uses the triangle itself,
by the argument principle for the coordinate `u`. With counterclockwise turns in the definition of
the weight the sign would be the opposite one, and the count of triangles would not agree with
Figure 1(c).

*No strands.* If all `d i` are `0`, there is one configuration, one diagram and one triangle, and
the conclusion of the main theorem is proved, for all red points and all coefficients.

## Main statements

* `Coulomb.stage2Coeff_oneVertex`, `Coulomb.stage2Coeff_oneRed`,
  `Coulomb.stage2Coeff_eq_zero_of_same`, `Coulomb.stage2Coeff_oneArrow`: the coefficients.
* `Coulomb.mainTheoremFor_of_d_eq_zero`: the main theorem if all `d i` are `0`.
-/

@[expose] public noncomputable section

open CategoryTheory Polynomial Set
open scoped Real

namespace Coulomb

variable {G : FramedQuiver} {stop : ℝ}

/-! ### Tables of coefficients -/

section Coefficients

/-- The strands go back to their places, with the winding numbers `w` and the weights `a`. -/
def windDiag (w : Strand G → ℤ) (a : Strand G → ℕ) : WDiag G := ⟨⟨fun _ ↦ 1, w⟩, a⟩

theorem windDiag_act (w : Strand G → ℤ) (a : Strand G → ℕ) (p : Strand G) :
    (windDiag w a).toDiag.act p = p := rfl

theorem windDiag_comp (w w' : Strand G → ℤ) (a a' : Strand G → ℕ) :
    (windDiag w a).toDiag.comp (windDiag w' a').toDiag = (windDiag (w + w') 0).toDiag :=
  Diag.ext (funext fun _ ↦ mul_one _) rfl

/-- Two strands of `windDiag w a` cross as often as their winding numbers differ. -/
theorem windDiag_cross (w : Strand G → ℤ) (a : Strand G → ℕ) (c : Config G) (p q : Strand G) :
    (windDiag w a).toDiag.cross c c p q = (w p - w q).natAbs := by
  have h : (windDiag w a).toDiag.top c p - (windDiag w a).toDiag.top c q =
      c.ang p - c.ang q + 2 * π * ((w p - w q : ℤ) : ℝ) := by
    simp only [Diag.top, windDiag_act]
    simp only [windDiag]
    push_cast
    ring
  rw [Diag.cross, h, level_add_int, add_sub_cancel_left]

/-- The bigons of two strands that wind and then unwind. -/
theorem windDiag_bigon (w : Strand G → ℤ) (a a' : Strand G → ℕ) (c : Config G) (p q : Strand G) :
    bigon (windDiag w a).toDiag (windDiag (-w) a').toDiag c c c p q = (w p - w q).natAbs := by
  rw [bigon, windDiag_comp]
  simp only [windDiag_act, windDiag_cross, Pi.neg_apply, Pi.add_apply]
  omega

/-- **Figure 1(a).** If two strands of equal label wind around each other and back, the product of
the diagrams is `0` at `ħ = 0`. This is the case `d = (2)`, and also two strands of equal label in
any other diagram. -/
theorem stage2Coeff_eq_zero_of_same (c : Config G) (w : Strand G → ℤ) (a a' : Strand G → ℕ)
    (D : WDiag G) {p q : Strand G} (hl : p.1 = q.1) (hw : w p ≠ w q) :
    stage2Coeff c c c (windDiag w a) (windDiag (-w) a') D = 0 := by
  refine ite_eq_right fun h ↦ hw ?_
  have := h.2 p q (fun e ↦ hw (by rw [e])) hl
  rw [windDiag_bigon] at this
  omega

/-- For one vertex with `d = 2`: the strand `0` winds once around the cylinder and back, and the
strand `1` does not move. -/
example (c : Config (oneVertex 2)) (D : WDiag (oneVertex 2)) :
    stage2Coeff c c c (windDiag (fun p ↦ if p.2.val = 0 then 1 else 0) 0)
      (windDiag (-fun p ↦ if p.2.val = 0 then 1 else 0) 0) D = 0 :=
  stage2Coeff_eq_zero_of_same (G := oneVertex 2) c _ _ _ D
    (p := ⟨(0 : Fin 1), (0 : Fin 2)⟩) (q := ⟨(0 : Fin 1), (1 : Fin 2)⟩) rfl (by simp)

/-- If no factor of Figure 1(b) occurs and each strand has `b p` bigons with red strands of its
label, the product is one diagram, with `b p` more dots on the strand `p`. -/
theorem stage2Coeff_of_bigonPoly {c₁ c₂ c₃ : Config G} {D₁₂ D₂₃ : WDiag G} (D₁₃ : WDiag G)
    (h : NoRootBigon D₁₂.toDiag D₂₃.toDiag c₁ c₂ c₃) {b : Strand G → ℕ}
    (hb : bigonPoly D₁₂.toDiag D₂₃.toDiag c₁ c₂ c₃ =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm b) 1)
    [Decidable (D₁₃.toDiag = D₁₂.toDiag.comp D₂₃.toDiag ∧
      ∀ p, D₁₃.wt p = D₁₂.wt p + D₂₃.wt (D₁₂.toDiag.act p) + b p)] :
    stage2Coeff c₁ c₂ c₃ D₁₂ D₂₃ D₁₃ =
      if D₁₃.toDiag = D₁₂.toDiag.comp D₂₃.toDiag ∧
        ∀ p, D₁₃.wt p = D₁₂.wt p + D₂₃.wt (D₁₂.toDiag.act p) + b p then 1 else 0 := by
  classical
  by_cases h₁ : D₁₃.toDiag = D₁₂.toDiag.comp D₂₃.toDiag
  · have h₂ : (Finsupp.equivFunOnFinite.symm D₁₃.wt =
        Finsupp.equivFunOnFinite.symm (fun p ↦ D₁₂.wt p + D₂₃.wt (D₁₂.toDiag.act p)) +
          Finsupp.equivFunOnFinite.symm b) ↔
        ∀ p, D₁₃.wt p = D₁₂.wt p + D₂₃.wt (D₁₂.toDiag.act p) + b p := by
      simp only [Finsupp.ext_iff, FunLike.coe_add, Pi.add_apply,
        Finsupp.equivFunOnFinite_symm_apply_apply]
    rw [stage2Coeff, ite_eq_left ⟨h₁, h⟩, hb, MvPolynomial.monomial_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial]
    simp only [h₂, h₁, true_and]
  · rw [stage2Coeff, ite_eq_right fun e ↦ h₁ e.1, ite_eq_right fun e ↦ h₁ e.1]

/-- **One strand and no red point.** Winding numbers and weights are added. -/
theorem stage2Coeff_oneVertex (c₁ c₂ c₃ : Config (oneVertex 1))
    (D₁₂ D₂₃ D₁₃ : WDiag (oneVertex 1)) [Decidable (D₁₃.toDiag = D₁₂.toDiag.comp D₂₃.toDiag ∧
      ∀ p, D₁₃.wt p = D₁₂.wt p + D₂₃.wt (D₁₂.toDiag.act p))] :
    stage2Coeff c₁ c₂ c₃ D₁₂ D₂₃ D₁₃ =
      if D₁₃.toDiag = D₁₂.toDiag.comp D₂₃.toDiag ∧
        ∀ p, D₁₃.wt p = D₁₂.wt p + D₂₃.wt (D₁₂.toDiag.act p) then 1 else 0 := by
  refine stage2Coeff_of_bigonPoly (b := fun _ ↦ 0) D₁₃
    (fun p q h ↦ absurd (strand_eq_of_one (G := oneVertex 1) rfl (fun _ ↦ rfl) p q) h) ?_
  have h : Finsupp.equivFunOnFinite.symm (fun _ : Strand (oneVertex 1) ↦ 0) = 0 := by
    ext; rfl
  rw [h, bigonPoly, MvPolynomial.monomial_zero', map_one]
  have h₁ : Strand (oneVertex 1) → (oneVertex 1).Red → False := fun _ r ↦ Empty.elim r
  have h₂ : ∀ i j, ¬ (oneVertex 1).arr i j := fun _ _ h ↦ h
  simp only [h₂, ite_false, Finset.prod_const_one, mul_one]
  exact Finset.prod_eq_one fun p _ ↦ Finset.prod_eq_one fun r _ ↦ (h₁ p r).elim

/-- For one strand and the red point at the angle `0`, the red strand is crossed as often as the
strand winds. -/
theorem oneRed_crossRed (D : Diag oneRed) (c c' : Config oneRed) (p : Strand oneRed)
    (r : oneRed.Red) : D.crossRed c c' p r = (D.wind p).natAbs := by
  have h : ∀ (c : Config oneRed) (q : Strand oneRed), level (c.ang q) = 0 := fun c q ↦ by
    obtain ⟨h₀, h₁⟩ := c.ang_mem q
    rw [level, Int.floor_eq_zero_iff]
    exact ⟨by positivity, (div_lt_one (by positivity)).2 h₁⟩
  have h0 : oneRed.redAng r = 0 := rfl
  rw [Diag.crossRed, h0, sub_zero, sub_zero, Diag.top, level_add_int, h, h, zero_add, sub_zero]

/-- **Figure 1(c).** One strand and one red point of its label, at the angle `0`. If the strand
winds `a` times and then `b` times, the product has `(|a| + |b| - |a + b|) / 2` more dots than the
factors. -/
theorem stage2Coeff_oneRed (c₁ c₂ c₃ : Config oneRed) (D₁₂ D₂₃ D₁₃ : WDiag oneRed)
    [Decidable (D₁₃.toDiag = D₁₂.toDiag.comp D₂₃.toDiag ∧
      ∀ p, D₁₃.wt p = D₁₂.wt p + D₂₃.wt (D₁₂.toDiag.act p) +
        ((D₁₂.wind p).natAbs + (D₂₃.wind (D₁₂.toDiag.act p)).natAbs -
          (D₁₂.wind p + D₂₃.wind (D₁₂.toDiag.act p)).natAbs) / 2)] :
    stage2Coeff c₁ c₂ c₃ D₁₂ D₂₃ D₁₃ =
      if D₁₃.toDiag = D₁₂.toDiag.comp D₂₃.toDiag ∧
        ∀ p, D₁₃.wt p = D₁₂.wt p + D₂₃.wt (D₁₂.toDiag.act p) +
          ((D₁₂.wind p).natAbs + (D₂₃.wind (D₁₂.toDiag.act p)).natAbs -
            (D₁₂.wind p + D₂₃.wind (D₁₂.toDiag.act p)).natAbs) / 2 then 1 else 0 := by
  have hs : ∀ p q : Strand oneRed, p = q := strand_eq_of_one (G := oneRed) rfl fun _ ↦ rfl
  refine stage2Coeff_of_bigonPoly (b := fun p ↦ ((D₁₂.wind p).natAbs +
    (D₂₃.wind (D₁₂.toDiag.act p)).natAbs -
      (D₁₂.wind p + D₂₃.wind (D₁₂.toDiag.act p)).natAbs) / 2) D₁₃
    (fun p q h ↦ absurd (hs p q) h) ?_
  let p₀ : Strand oneRed := ⟨(0 : Fin 1), (0 : Fin 1)⟩
  have : Unique (Strand oneRed) := ⟨⟨p₀⟩, fun q ↦ hs q p₀⟩
  have hr : ∀ f : oneRed.Red → MvPolynomial (Strand oneRed) ℤ, ∏ r, f r = f () := fun f ↦
    Fintype.prod_unique (ι := Unit) f
  simp only [bigonPoly, ite_false, Finset.prod_const_one, mul_one,
    Fintype.prod_unique, hr, bigonRed, oneRed_crossRed]
  rw [ite_eq_left (Subsingleton.elim (α := Fin 1) _ _), MvPolynomial.X_pow_eq_monomial]
  refine congrArg (fun b ↦ MvPolynomial.monomial b (1 : ℤ)) (Finsupp.ext fun p ↦ ?_)
  obtain rfl := Unique.eq_default p
  simp [Diag.comp]

/-- One bigon with the red strand: the strand winds once around the cylinder and back. The product
is one dot. -/
example (c : Config oneRed) :
    stage2Coeff c c c (windDiag (fun _ ↦ 1) 0) (windDiag (fun _ ↦ -1) 0)
        (windDiag 0 fun _ ↦ 1) = 1 ∧
      stage2Coeff c c c (windDiag (fun _ ↦ 1) 0) (windDiag (fun _ ↦ -1) 0) (windDiag 0 0) = 0 := by
  classical
  constructor
  · rw [stage2Coeff_oneRed]
    refine ite_eq_left ⟨?_, fun p ↦ ?_⟩
    · rw [windDiag_comp]; rfl
    · simp [windDiag]
  · rw [stage2Coeff_oneRed]
    refine ite_eq_right fun h ↦ ?_
    simpa [windDiag] using h.2 ⟨(0 : Fin 1), (0 : Fin 1)⟩

/-- The coefficients of `(X h - X t) ^ k` in two variables. -/
theorem coeff_sub_pow {σ : Type} {h t : σ} (hne : h ≠ t) (hσ : ∀ s, s = h ∨ s = t) (k : ℕ)
    (a : σ →₀ ℕ) : ((MvPolynomial.X h - MvPolynomial.X t : MvPolynomial σ ℤ) ^ k).coeff a =
      if a h + a t = k then (-1) ^ a t * (k.choose (a t) : ℤ) else 0 := by
  classical
  have hm : ∀ m, (-MvPolynomial.X t : MvPolynomial σ ℤ) ^ m * MvPolynomial.X h ^ (k - m) *
      (k.choose m : MvPolynomial σ ℤ) = MvPolynomial.monomial
        (Finsupp.single t m + Finsupp.single h (k - m)) ((-1) ^ m * (k.choose m : ℤ)) := fun m ↦ by
    have h₁ : (-1 : MvPolynomial σ ℤ) ^ m = MvPolynomial.C ((-1) ^ m) := by simp
    have h₂ : (k.choose m : MvPolynomial σ ℤ) = MvPolynomial.C (k.choose m : ℤ) := by simp
    rw [neg_pow, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, h₁, h₂,
      MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial,
      mul_comm _ (MvPolynomial.C _), MvPolynomial.C_mul_monomial]
    congr 1
    ring
  have hc : ∀ m, a = Finsupp.single t m + Finsupp.single h (k - m) ↔ a t = m ∧ a h = k - m :=
    fun m ↦ by
      constructor
      · rintro rfl
        simp [hne, hne.symm]
      · rintro ⟨h₁, h₂⟩
        ext s
        rcases hσ s with rfl | rfl
        · simp [h₂, hne]
        · simp [h₁, hne.symm]
  rw [sub_eq_neg_add, add_pow, MvPolynomial.coeff_sum]
  simp only [hm, MvPolynomial.coeff_monomial, hc]
  split_ifs with hk
  · rw [Finset.sum_eq_single (a t) (fun m _ hm' ↦ ite_eq_right fun e ↦ hm' e.1.symm)
      fun e ↦ absurd (Finset.mem_range.2 (by omega)) e]
    exact ite_eq_left ⟨rfl, by omega⟩
  · refine Finset.sum_eq_zero fun m hm' ↦ ite_eq_right fun e ↦ hk ?_
    have := Finset.mem_range.1 hm'
    omega

/-- The strand at the tail of the arrow `(0) → (1)`. -/
def tailS : Strand oneArrow := ⟨(0 : Fin 2), (0 : Fin 1)⟩

/-- The strand at the head of the arrow `(0) → (1)`. -/
def headS : Strand oneArrow := ⟨(1 : Fin 2), (0 : Fin 1)⟩

theorem headS_ne_tailS : headS ≠ tailS := fun h ↦
  absurd (congrArg (fun p : Strand oneArrow ↦ p.1) h) (by simp [headS, tailS])

theorem eq_headS_or_tailS (p : Strand oneArrow) : p = headS ∨ p = tailS := by
  obtain ⟨i, α⟩ := p
  obtain rfl : α = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  rcases (by decide : ∀ i : Fin 2, i = 1 ∨ i = 0) i with rfl | rfl
  exacts [Or.inl rfl, Or.inr rfl]

/-- **Figure 1(b).** The quiver `(0) → (1)` with `d = (1, 1)`. The two strands wind around each
other and back, which makes `k = |w_head - w_tail|` bigons. The product is `(y_head - y_tail) ^ k`:
the table shows its coefficients. -/
theorem stage2Coeff_oneArrow (c : Config oneArrow) (w : Strand oneArrow → ℤ)
    (a : Strand oneArrow → ℕ) :
    stage2Coeff c c c (windDiag w 0) (windDiag (-w) 0) (windDiag 0 a) =
      if a headS + a tailS = (w headS - w tailS).natAbs then
        (-1) ^ a tailS * ((w headS - w tailS).natAbs.choose (a tailS) : ℤ) else 0 := by
  classical
  have h₁ : (windDiag 0 a).toDiag =
      (windDiag w 0).toDiag.comp (windDiag (-w) 0).toDiag := by
    rw [windDiag_comp, add_neg_cancel]; rfl
  have h₂ : NoRootBigon (windDiag w 0).toDiag (windDiag (-w) 0).toDiag c c c := fun p q hpq hl ↦ by
    rcases eq_headS_or_tailS p with rfl | rfl <;> rcases eq_headS_or_tailS q with rfl | rfl
    · exact absurd rfl hpq
    · exact absurd hl (by simp [headS, tailS])
    · exact absurd hl (by simp [headS, tailS])
    · exact absurd rfl hpq
  have hu : (Finset.univ : Finset (Strand oneArrow)) = {headS, tailS} := by
    ext p
    simpa using eq_headS_or_tailS p
  have h₃ : bigonPoly (windDiag w 0).toDiag (windDiag (-w) 0).toDiag c c c =
      (MvPolynomial.X headS - MvPolynomial.X tailS) ^ (w headS - w tailS).natAbs := by
    have hr : ∀ f : oneArrow.Red → MvPolynomial (Strand oneArrow) ℤ, ∏ r, f r = 1 := fun f ↦
      Fintype.prod_empty (ι := Empty) f
    have e₁ : oneArrow.arr tailS.1 headS.1 := ⟨rfl, rfl⟩
    have e₂ : ¬ oneArrow.arr headS.1 tailS.1 := oneArrow.asymm _ _ e₁
    have e₃ := oneArrow.irrefl
    simp only [bigonPoly, hr, one_mul, windDiag_bigon, hu,
      Finset.prod_pair headS_ne_tailS]
    rw [ite_eq_right (e₃ _), ite_eq_left e₁, ite_eq_right e₂, ite_eq_right (e₃ _)]
    ring
  have h₄ : (Finsupp.equivFunOnFinite.symm fun p : Strand oneArrow ↦
      (windDiag w 0).wt p + (windDiag (-w) 0).wt ((windDiag w 0).toDiag.act p)) = 0 := by
    ext; rfl
  rw [stage2Coeff, ite_eq_left ⟨h₁, h₂⟩, h₃, h₄, MvPolynomial.monomial_zero', map_one, one_mul,
    coeff_sub_pow headS_ne_tailS eq_headS_or_tailS]
  rfl

open Classical in
/-- The weights with `m` dots on the head strand and `n` dots on the tail strand. -/
def headTail (m n : ℕ) : Strand oneArrow → ℕ := fun p ↦ if p = headS then m else n

open Classical in
/-- The head strand winds `k` times, and the tail strand does not move. -/
def headWinds (k : ℤ) : Strand oneArrow → ℤ := fun p ↦ if p = headS then k else 0

/-- The table for the winding number `k`, with `m` dots on the head and `n` dots on the tail. -/
theorem stage2Coeff_headWinds (c : Config oneArrow) (k : ℤ) (m n : ℕ) :
    stage2Coeff c c c (windDiag (headWinds k) 0) (windDiag (-headWinds k) 0)
      (windDiag 0 (headTail m n)) =
      if m + n = k.natAbs then (-1) ^ n * (k.natAbs.choose n : ℤ) else 0 := by
  rw [stage2Coeff_oneArrow]
  simp [headTail, headWinds, headS_ne_tailS.symm]

/-- One bigon: the coefficient of the dot on the head is `1`, that of the dot on the tail is `-1`,
and the diagram without dots does not occur. -/
example (c : Config oneArrow) :
    let f m n := stage2Coeff c c c (windDiag (headWinds 1) 0) (windDiag (-headWinds 1) 0)
      (windDiag 0 (headTail m n))
    f 1 0 = 1 ∧ f 0 1 = -1 ∧ f 0 0 = 0 := by
  simp [stage2Coeff_headWinds]

/-- Two bigons: the coefficients are `1`, `-2`, `1`. -/
example (c : Config oneArrow) :
    let f m n := stage2Coeff c c c (windDiag (headWinds 2) 0) (windDiag (-headWinds 2) 0)
      (windDiag 0 (headTail m n))
    f 2 0 = 1 ∧ f 1 1 = -2 ∧ f 0 2 = 1 := by
  simp [stage2Coeff_headWinds]

end Coefficients

/-! ### The sign of the weight -/

section Weight

/-- One strand and one red point: a triangle that passes over the red point once adds one dot. -/
example {c₁ c₂ c₃ : Config oneRed} {L₁ : Wrapped stop c₁} {L₂ : Wrapped stop c₂}
    {L₃ : Wrapped stop c₃} {D₁₂ D₂₃ D₁₃ : WDiag oneRed} {T : DiskData oneRed}
    (hT : IsTriangle L₁ L₂ L₃ D₁₂ D₂₃ D₁₃ T) (h : matterNo T = 1) (p : Strand oneRed) :
    D₁₃.wt p = D₁₂.wt p + D₂₃.wt (D₁₂.toDiag.act p) + 1 :=
  h ▸ wt_eq_add_matterNo (G := oneRed) rfl (fun _ ↦ rfl) hT p

end Weight

/-! ### Dimension vector zero -/

section NoStrands

/-- Without strands there is one configuration. -/
instance [IsEmpty (Strand G)] : Subsingleton (Config G) :=
  ⟨fun _ _ ↦ Config.ext (Subsingleton.elim _ _)⟩

/-- Without strands there is one diagram. -/
instance [IsEmpty (Strand G)] : Unique (WDiag G) where
  default := WDiag.one
  uniq _ := WDiag.ext (funext fun i ↦ Equiv.ext fun α ↦ isEmptyElim (⟨i, α⟩ : Strand G))
    (Subsingleton.elim _ _) (Subsingleton.elim _ _)

instance [IsEmpty (Strand G)] : Subsingleton (Diag G) :=
  ⟨fun _ _ ↦ Diag.ext (funext fun i ↦ Equiv.ext fun α ↦ isEmptyElim (⟨i, α⟩ : Strand G))
    (Subsingleton.elim _ _)⟩

/-- Without strands the Lagrangian is a point, and it is its only wrapped version. -/
instance [IsEmpty (Strand G)] (c : Config G) : Unique (Wrapped stop c) where
  default :=
    { g := isEmptyElim
      h := isEmptyElim
      contDiff_g := isEmptyElim
      contDiff_h := isEmptyElim
      conical := isEmptyElim
      avoids_strand := isEmptyElim
      avoids_red := isEmptyElim }
  uniq L := by
    obtain ⟨g, h, _, _, _, _, _⟩ := L
    obtain rfl : g = isEmptyElim := Subsingleton.elim _ _
    obtain rfl : h = isEmptyElim := Subsingleton.elim _ _
    rfl

open Classical in
/-- The disk for `d = 0`: `P i = 1` and `Q i = 0`. -/
def pointDisk (G : FramedQuiver) : DiskData G where
  P _ z := if z ∈ 𝔻c then 1 else 0
  Q _ _ := 0

theorem isEmpty_strand (hd : ∀ i, G.d i = 0) : IsEmpty (Strand G) :=
  ⟨fun p ↦ (Fin.cast (hd p.1) p.2).elim0⟩

theorem pointDisk_P {z : ℂ} (hz : z ∈ 𝔻c) (i : Fin G.n) : (pointDisk G).P i z = 1 :=
  ite_eq_left hz

variable {c c' c₁ c₂ c₃ : Config G}

theorem eq_zero_of_degree_lt_d (hd : ∀ i, G.d i = 0) {i : Fin G.n} {P : ℂ[X]}
    (h : P.degree < G.d i) : P = 0 := by
  rw [hd] at h
  exact degree_eq_bot.1 (Nat.WithBot.lt_zero_iff.1 h)

/-- For `d = 0` there is one weak disk. -/
theorem IsWeakDisk.eq_pointDisk (hd : ∀ i, G.d i = 0) {T : DiskData G} (hT : IsWeakDisk T) :
    T = pointDisk G := by
  refine DiskData.ext (funext fun i ↦ funext fun z ↦ ?_)
    (funext fun i ↦ funext fun z ↦ eq_zero_of_degree_lt_d hd (hT.degree_lt i z))
  by_cases hz : z ∈ 𝔻c
  · rw [pointDisk_P hz]
    obtain ⟨hm, hN⟩ := hT.monic i z hz
    exact eq_one_of_monic_natDegree_zero hm (hN.trans (hd i))
  · rw [(hT.off i z hz).1]
    exact (ite_eq_right hz).symm

theorem isWeakDisk_pointDisk (hd : ∀ i, G.d i = 0) : IsWeakDisk (pointDisk G) where
  off _ _ hz := ⟨ite_eq_right hz, rfl⟩
  monic i z hz := by
    rw [pointDisk_P hz, hd]
    exact ⟨monic_one, natDegree_one⟩
  eval_zero i z hz := by simp [pointDisk_P hz]
  degree_lt i z := by
    rw [hd]
    exact degree_zero.trans_lt (WithBot.bot_lt_coe 0)
  holo i k := by
    refine ⟨diffContOnCl_congr (diffContOnCl_const (c := (1 : ℂ[X]).coeff k)) fun z hz ↦ ?_,
      diffContOnCl_const (c := (0 : ℂ[X]).coeff k)⟩
    rw [closure_𝔻] at hz
    simp only [pointDisk_P hz]
  zeros i z hz y hy := by
    rw [pointDisk_P (𝔻_subset_𝔻c hz)] at hy
    simp at hy

theorem matterFn_pointDisk {z : ℂ} (hz : z ∈ 𝔻c) : matterFn (pointDisk G) z = 1 := by
  simp [matterFn, pointDisk_P hz]

theorem rootFn_pointDisk {z : ℂ} (hz : z ∈ 𝔻c) : rootFn (pointDisk G) z = 1 :=
  Finset.prod_eq_one fun i _ ↦ by rw [pointDisk_P hz, ← C_1, discr_C]

theorem isTransverse_pointDisk : IsTransverse (pointDisk G) := fun z hz h ↦ by
  rw [matterFn_pointDisk (𝔻_subset_𝔻c hz), rootFn_pointDisk (𝔻_subset_𝔻c hz)] at h
  simp at h

/-- The constant disk has no intersection with a divisor. -/
theorem numbers_pointDisk : matterNo (pointDisk G) = 0 ∧ rootNo (pointDisk G) = 0 ∧
    tailNo (pointDisk G) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [matterNo, show {z ∈ 𝔻 | matterFn (pointDisk G) z = 0} = ∅ from
      eq_empty_of_forall_notMem fun z hz ↦ ?_, ncard_empty]
    exact one_ne_zero ((matterFn_pointDisk (𝔻_subset_𝔻c hz.1)).symm.trans hz.2)
  · rw [rootNo, show {z ∈ 𝔻 | rootFn (pointDisk G) z = 0} = ∅ from
      eq_empty_of_forall_notMem fun z hz ↦ ?_, ncard_empty]
    exact one_ne_zero ((rootFn_pointDisk (𝔻_subset_𝔻c hz.1)).symm.trans hz.2)
  · rw [tailNo]
    refine (congrArg ncard (eq_empty_of_forall_notMem ?_)).trans (ncard_empty _)
    rintro z ⟨hz, i, j, y, -, hy, -⟩
    rw [pointDisk_P (𝔻_subset_𝔻c hz)] at hy
    simp at hy

theorem pointDisk_on [IsEmpty (Strand G)] {z : ℂ} (hz : z ∈ 𝔻c)
    (L : Wrapped stop c) (ρ r : Strand G → ℝ) : (pointDisk G).On z L ρ r where
  base i := by
    have : IsEmpty (Fin (G.d i)) := ⟨fun α ↦ isEmptyElim (⟨i, α⟩ : Strand G)⟩
    rw [pointDisk_P hz, Finset.univ_eq_empty, Finset.prod_empty]
  fibre := isEmptyElim

theorem arc_subset_𝔻c (a b : ℝ) : arc a b ⊆ 𝔻c := by
  rintro _ ⟨t, -, rfl⟩
  exact circ_mem_𝔻c t

/-- For `d = 0` the constant disk is the only triangle. -/
theorem triangles_eq [IsEmpty (Strand G)] (hd : ∀ i, G.d i = 0) (L₁ : Wrapped stop c₁)
    (L₂ : Wrapped stop c₂) (L₃ : Wrapped stop c₃) (D₁₂ D₂₃ D₁₃ : WDiag G) :
    Triangles L₁ L₂ L₃ D₁₂ D₂₃ D₁₃ = {pointDisk G} := by
  refine Subset.antisymm (fun T hT ↦ hT.toIsWeakDisk.eq_pointDisk hd) ?_
  rintro _ rfl
  have hm : ∀ {c c' : Config G} (L : Wrapped stop c) (L' : Wrapped stop c') (D : WDiag G),
      MeetsAt L L' D isEmptyElim isEmptyElim := fun _ _ _ ↦ ⟨isEmptyElim, isEmptyElim⟩
  have hr : ∀ z ∈ 𝔻, ∀ i y, ¬ ((pointDisk G).P i z).IsRoot y := fun z hz i y hy ↦ by
    rw [pointDisk_P (𝔻_subset_𝔻c hz)] at hy
    simp at hy
  exact
    { isWeakDisk_pointDisk hd with
      arc₁ := fun z hz ↦ ⟨isEmptyElim, isEmptyElim, pointDisk_on (arc_subset_𝔻c _ _ hz) _ _ _⟩
      arc₂ := fun z hz ↦ ⟨isEmptyElim, isEmptyElim, pointDisk_on (arc_subset_𝔻c _ _ hz) _ _ _⟩
      arc₃ := fun z hz ↦ ⟨isEmptyElim, isEmptyElim, pointDisk_on (arc_subset_𝔻c _ _ hz) _ _ _⟩
      red := fun r z hz h ↦ absurd h (hr z hz _ _)
      internal := fun i j _ z hz y h ↦ absurd h (hr z hz _ _)
      simple := fun i z _ h ↦ by simp [hd] at h
      transverse := isTransverse_pointDisk
      corner₁₃ := ⟨_, _, pointDisk_on (by simp [𝔻c]) _ _ _, hm _ _ _⟩
      corner₁₂ := ⟨_, _, pointDisk_on (by simp [𝔻c, Complex.norm_exp]) _ _ _, hm _ _ _⟩
      corner₂₃ := ⟨_, _, pointDisk_on (by simp [𝔻c, Complex.norm_exp]) _ _ _, hm _ _ _⟩ }

/-- For `d = 0` all triples of Lagrangians are regular. -/
theorem regularTriple [IsEmpty (Strand G)] (hd : ∀ i, G.d i = 0) (L₁ : Wrapped stop c₁)
    (L₂ : Wrapped stop c₂) (L₃ : Wrapped stop c₃) : RegularTriple L₁ L₂ L₃ := by
  have hp : ∀ {c c' : Config G} (L : Wrapped stop c) (L' : Wrapped stop c'), RegularPair L L' :=
    fun L L' ↦ ⟨⟨isEmptyElim, isEmptyElim, isEmptyElim⟩, fun T hT i z hz ↦ by
      rw [hT.1.eq_pointDisk hd, pointDisk_P hz, pointDisk_P (by simp [𝔻c])]
      exact ⟨rfl, rfl⟩⟩
  refine ⟨hp _ _, hp _ _, hp _ _, fun T hT ↦ ?_, fun _ _ _ T _ V hV ↦ ?_⟩
  · rw [hT.toIsWeakDisk.eq_pointDisk hd]
    exact isTransverse_pointDisk
  · exact DiskData.ext
      (funext fun i ↦ funext fun z ↦ eq_zero_of_degree_lt_d hd (hV.degree_lt i z).1)
      (funext fun i ↦ funext fun z ↦ eq_zero_of_degree_lt_d hd (hV.degree_lt i z).2)

variable {R : Type} [CommRing R] (η ħ : R)

/-- For `d = 0` the count of triangles is `1`. -/
theorem muCoeff_eq_one [IsEmpty (Strand G)] (hd : ∀ i, G.d i = 0) (ε : RootSign G stop)
    (L₁ : Wrapped stop c₁) (L₂ : Wrapped stop c₂) (L₃ : Wrapped stop c₃)
    (D₁₂ D₂₃ D₁₃ : WDiag G) : muCoeff η ħ ε L₁ L₂ L₃ D₁₂ D₂₃ D₁₃ = 1 := by
  obtain ⟨h₁, h₂, h₃⟩ := numbers_pointDisk (G := G)
  rw [muCoeff, triangles_eq hd, finsum_mem_singleton, h₁, h₂, h₃, ε.val_eq_one _ _ _ _ h₂]
  simp

theorem totalCross_eq_zero [IsEmpty (Strand G)] (D : Diag G) (c c' : Config G) :
    D.totalCross c c' = 0 := by
  simp [Diag.totalCross, Finset.eq_empty_of_isEmpty (strandPairs G)]

/-- Without strands every chain of elementary diagrams is taut. -/
theorem isTaut_of_isEmpty [IsEmpty (Strand G)] {c c' : Config G} (w : Word c c') :
    w.IsTaut Diag.one 0 := by
  refine Paths.induction (V := Config G) (P := fun {a b} w ↦
    Word.IsTaut (c := a) (c' := b) w Diag.one 0) (Word.IsTaut.nil _) ?_ w
  intro u v v' p q hp
  cases q with
  | dot p => exact isEmptyElim p
  | move E h =>
    have := Word.IsTaut.cons _ _ E 0 h hp (by simp only [totalCross_eq_zero])
    rwa [Subsingleton.elim (Diag.one.comp E) Diag.one, totalCross_eq_zero, add_zero] at this

/-- Without strands all chains between two configurations represent the same morphism. -/
theorem cls_eq_of_isEmpty [IsEmpty (Strand G)] {c c' : Config G} (w w' : Word c c') :
    cls R η ħ w = cls R η ħ w' := by
  have h := functor_map_rel R η ħ (Rel.isotopy w w' Diag.one 0 (Nat.zero_le _)
    (isTaut_of_isEmpty w) (isTaut_of_isEmpty w') fun ⟨p, _⟩ ↦ isEmptyElim p)
  rw [Functor.map_sub, sub_eq_zero] at h
  exact h

/-- Without strands the morphisms of the KLRW category are free: the functor that sends each chain
to the identity of `R` satisfies the relations. -/
theorem eq_zero_of_smul_cls [IsEmpty (Strand G)] {c c' : Config G} (w : Word c c') {a : R}
    (h : a • cls R η ħ w = 0) : a = 0 := by
  let F : Paths (Config G) ⥤ ModuleCat.{0} R :=
    (CategoryTheory.Functor.const _).obj (ModuleCat.of R R)
  have hF : ∀ {c c' : Config G} (ρ : fobj R c ⟶ fobj R c'), Rel R η ħ ρ →
      (linExt R F).map ρ = 0 := by
    intro c c' ρ hρ
    cases hρ with
    | isotopy w w' =>
      rw [Functor.map_sub, linExt_word, linExt_word]
      exact sub_self _
    | dot_dot p => exact isEmptyElim p
    | dot_slide D h p => exact isEmptyElim p
    | dot_right D h i α => exact isEmptyElim (⟨i, α⟩ : Strand G)
    | dot_left D h i α => exact isEmptyElim (⟨i, α⟩ : Strand G)
    | bigon_same D E h h' p => exact isEmptyElim p
    | bigon_adj D E h h' p => exact isEmptyElim p
    | bigon_far D E h h' p => exact isEmptyElim p
    | bigon_red D E h h' p => exact isEmptyElim p
    | bigon_red_far D E h h' p => exact isEmptyElim p
    | braid_adj D E h h' w w' i α => exact isEmptyElim (⟨i, α⟩ : Strand G)
    | braid_red D E h h' w w' i α => exact isEmptyElim (⟨i, α⟩ : Strand G)
  have h₁ := congrArg (KLRW.lift R η ħ F hF).map h
  rw [Functor.map_smul, KLRW.lift_cls, Functor.map_zero] at h₁
  have h₂ := congrArg (fun f : ModuleCat.of R R ⟶ ModuleCat.of R R ↦ f.hom 1) h₁
  have h₃ : a • (1 : R) = 0 := h₂
  simpa using h₃

/-- **The main theorem if all `d i` are `0`**, for all red points, stops and coefficients. There is
one object, its endomorphism ring is `R`, and the only triangle is the constant
disk `P = 1`, `Q = 0`. So the conclusion of Theorem 1.7, in the form of `Coulomb.MainTheoremFor`,
can be satisfied, and the values of the definitions for `d i = 0` are the right ones. -/
theorem mainTheoremFor_of_d_eq_zero (hd : ∀ i, G.d i = 0) (stop : ℝ) :
    MainTheoremFor R η ħ G stop := by
  have := isEmpty_strand hd
  have h0 : ∀ (D : Diag G) (c c' : Config G), D.totalCross c c' ≤ 1 := fun D c c' ↦ by
    rw [totalCross_eq_zero]
    exact Nat.zero_le _
  have hI : ∀ {c c' : Config G} (L : Wrapped stop c) (L' : Wrapped stop c') (D : WDiag G),
      IsGenerator L L' D := fun _ _ _ ↦
    ⟨⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩, isEmptyElim⟩
  let Φ : ∀ {c c' : Config G}, Wrapped stop c → Wrapped stop c' → WDiag G →
      (klrwObj R η ħ c ⟶ klrwObj R η ħ c') := fun {c c'} _ _ D ↦
    cls R η ħ (moveW (c := c) (c' := c') D.toDiag (h0 _ _ _))
  have hΦ : ∀ {c c' : Config G} (L : Wrapped stop c) (L' : Wrapped stop c') (D : WDiag G)
      (w : Word c c'), Φ L L' D = cls R η ħ w := fun _ _ _ w ↦ cls_eq_of_isEmpty η ħ _ w
  have hli : ∀ {c c' : Config G} (L : Wrapped stop c) (L' : Wrapped stop c'),
      LinearIndependent R (Φ L L') := fun L L' ↦ by
    refine linearIndependent_iff.2 fun l hl ↦ Finsupp.ext fun D ↦ ?_
    obtain rfl := Unique.eq_default D
    rw [Finsupp.linearCombination_unique] at hl
    exact eq_zero_of_smul_cls η ħ _ hl
  have hspan : ∀ {c c' : Config G} (L : Wrapped stop c) (L' : Wrapped stop c')
      (f : klrwObj R η ħ c ⟶ klrwObj R η ħ c'),
      f ∈ Submodule.span R (Φ L L' '' {D | IsGenerator L L' D}) :=
    fun {c c'} L L' f ↦ by
      have hf : f ∈ Submodule.span R (range fun w : Word c c' ↦ cls R η ħ w) := by
        rw [span_cls]
        exact Submodule.mem_top
      refine Submodule.span_mono ?_ hf
      rintro _ ⟨w, rfl⟩
      exact ⟨WDiag.one, hI L L' _, hΦ L L' _ w⟩
  refine ⟨⟨fun _ _ _ _ ↦ 1, fun _ _ _ _ _ ↦ rfl⟩, Φ, ⟨?_, ?_, ?_, ?_⟩, ?_, hli⟩
  · intro c₁ c₂ c₃ L₁ L₂ L₃ _ D₁₂ D₂₃ _ _
    refine ⟨?_, fun D _ ↦ hI L₁ L₃ D, ?_⟩
    · refine (finite_singleton (WDiag.one, pointDisk G)).subset ?_
      rintro ⟨D, T⟩ hT
      change T ∈ Triangles _ _ _ _ _ _ at hT
      rw [triangles_eq hd] at hT
      exact Prod.ext (Subsingleton.elim _ _) hT
    · rw [finsum_unique, muCoeff_eq_one η ħ hd, one_smul]
      exact (cls_comp R η ħ _ _).symm.trans (hΦ L₁ L₃ _ _).symm
  · intro c L L' _ _
    exact (hΦ L L' _ (𝟙 _)).trans (cls_nil R η ħ c)
  · intro c₁ c₂ c₃ s s'
    exact ⟨default, default, default, regularTriple hd _ _ _,
      fun f _ ↦ hspan default default f, fun f _ ↦ hspan default default f⟩
  · rintro c c' ⟨L, L', v, hv⟩ ⟨M, M', v', hv'⟩ _ _ h
    obtain rfl := Subsingleton.elim L M
    obtain rfl := Subsingleton.elim L' M'
    obtain rfl : v = v' := hli L L' h
    exact .refl _
  · intro c c' L L' D w _
    beta_reduce
    rw [hΦ L L' D w, sub_self]
    exact Submodule.zero_mem _

/-- The case of Theorem 1.7 over `ℂ[η, ħ]` for one vertex with `d = 0`. -/
example (stop : ℝ) :
    MainTheoremFor (Coef ℂ) (MvPolynomial.X 0) (MvPolynomial.X 1) (oneVertex 0) stop :=
  mainTheoremFor_of_d_eq_zero _ _ (fun _ ↦ rfl) stop

end NoStrands

end Coulomb

end
