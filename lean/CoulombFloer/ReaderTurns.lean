/-
Copyright (c) 2026 Will Cook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Cook
-/
module

public import CoulombFloer.ReaderCylinder

/-!
# Polynomial normal forms and the limits of a single wrapping

In Example 1.7b a pair of opposite turns can be replaced by a dot with coefficient η.
The first part proves uniqueness of the resulting expansion in the polynomial quotient.
The second part concerns arbitrary quivers with a black point. A fixed pair of wrappings
misses sufficiently high windings. The larger-span theorem assumes the comparison with the
diagram category and proves that a larger span of maps can be attained at another pair.

The third part computes the winding and dot count at the output of a given triangle.
The fourth shows how to read the highest crossing coefficients of a sum of diagrams.
Under the unproved main statement, those coefficients agree for cochains related
by continuation, even when several strands have the same label.
-/

@[expose] public noncomputable section

open CategoryTheory Set

namespace Coulomb

universe v u

/-! ### Normal forms for the polynomial presentation in the one-red-point example -/

section TurnBasis

open MvPolynomial

variable {R : Type} [CommRing R]

/-- Variables 0, 1 and 2 stand for the positive turn, the negative turn and the dot. -/
def turnMonomial (R : Type) [CommRing R] (p q n : ℕ) : MvPolynomial (Fin 3) R :=
  X 0 ^ p * X 1 ^ q * X 2 ^ n

/-- One monomial per winding and dot count. At winding zero this is just a power of the dot. -/
def reducedTurn (R : Type) [CommRing R] (kn : ℤ × ℕ) : MvPolynomial (Fin 3) R :=
  turnMonomial R kn.1.toNat (-kn.1).toNat kn.2

/-- The contribution of a single exponent vector to the winding and dot coefficients. -/
def turnVector (η : R) (d : Fin 3 →₀ ℕ) : (ℤ × ℕ) →₀ R :=
  η ^ min (d 0) (d 1) • Finsupp.single ((d 0 : ℤ) - d 1, d 2 + min (d 0) (d 1)) 1

/-- Collect the coefficients of the reduced monomials after cancelling opposite turns. -/
def reduceTurns (η : R) : MvPolynomial (Fin 3) R →ₗ[R] ((ℤ × ℕ) →₀ R) :=
  Finsupp.linearCombination R (turnVector η) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

/-- Every pair of opposite turns supplies one dot and a factor of η. -/
theorem reduceTurns_monomial (η : R) (p q n : ℕ) :
    reduceTurns η (turnMonomial R p q n) =
      η ^ min p q • Finsupp.single ((p : ℤ) - q, n + min p q) 1 := by
  rw [turnMonomial, X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial,
    monomial_mul_monomial, monomial_mul_monomial, one_mul, one_mul]
  change Finsupp.linearCombination R (turnVector η)
    (Finsupp.single (Finsupp.single 0 p + Finsupp.single 1 q + Finsupp.single 2 n) 1) = _
  rw [Finsupp.linearCombination_single, one_smul]
  simp [turnVector]

private theorem turn_induction {P : MvPolynomial (Fin 3) R → Prop}
    (f : MvPolynomial (Fin 3) R)
    (term : ∀ (p q n : ℕ) (r : R), P (r • turnMonomial R p q n))
    (add : ∀ f g, P f → P g → P (f + g)) : P f := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => exact add f g hf hg
  | monomial d r =>
    have e : Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) + Finsupp.single 2 (d 2) = d := by
      ext i
      fin_cases i <;> simp
    simpa only [turnMonomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul,
      smul_monomial, smul_eq_mul, mul_one, e] using term (d 0) (d 1) (d 2) r

private theorem reduceTurns_reduced (η : R) (a : (ℤ × ℕ) →₀ R) :
    reduceTurns η (Finsupp.linearCombination R (reducedTurn R) a) = a := by
  induction a using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | single kn r =>
    rcases kn with ⟨k, n⟩
    have hm : min k.toNat (-k).toNat = 0 := by omega
    have hk : (k.toNat : ℤ) - (-k).toNat = k := by omega
    rw [Finsupp.linearCombination_single, map_smul]
    change r • reduceTurns η (turnMonomial R k.toNat (-k).toNat n) = _
    rw [reduceTurns_monomial, hm, hk, pow_zero, one_smul, add_zero, Finsupp.smul_single_one]

private theorem reduceTurns_relation (η : R) (f : MvPolynomial (Fin 3) R) :
    reduceTurns η ((X 0 * X 1 - C η * X 2) * f) = 0 := by
  induction f using turn_induction with
  | add f g hf hg => rw [mul_add, map_add, hf, hg, add_zero]
  | term p q n r =>
    have h₁ : X 0 * X 1 * turnMonomial R p q n = turnMonomial R (p+1) (q+1) n := by
      simp only [turnMonomial, pow_succ]
      ring
    have h₂ : C η * X 2 * turnMonomial R p q n = η • turnMonomial R p q (n+1) := by
      rw [smul_eq_C_mul]
      simp only [turnMonomial, pow_succ]
      ring
    have hm : min (p+1) (q+1) = min p q + 1 := by omega
    have hk : ((↑(p+1) : ℤ) - ↑(q+1 : ℕ)) = (p : ℤ) - q := by omega
    have hn : n + (min p q + 1) = n + 1 + min p q := by omega
    rw [mul_smul_comm, map_smul, sub_mul, h₁, h₂, map_sub, map_smul, reduceTurns_monomial,
      reduceTurns_monomial, hm, hk, hn, smul_smul, pow_succ', sub_self, smul_zero]

private theorem turnMonomial_dvd (η : R) (p q n : ℕ) :
    X 0 * X 1 - C η * X 2 ∣ turnMonomial R p q n -
      η ^ min p q • reducedTurn R ((p : ℤ) - q, n + min p q) := by
  let a := ((p : ℤ) - q).toNat
  let b := (-((p : ℤ) - q)).toNat
  let m := min p q
  have hp : a + m = p := by unfold a m; omega
  have hq : b + m = q := by unfold b m; omega
  have h₁ : turnMonomial R a b n * (X 0 * X 1) ^ m = turnMonomial R p q n := by
    rw [← hp, ← hq]
    simp only [turnMonomial, pow_add, mul_pow]
    ring
  have h₂ : turnMonomial R a b n * (C η * X 2) ^ m = η ^ m • turnMonomial R a b (n + m) := by
    rw [smul_eq_C_mul, C_pow]
    simp only [turnMonomial, pow_add, mul_pow]
    ring
  have h := dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow (X 0 * X 1) (C η * X 2) m)
    (turnMonomial R a b n)
  rw [mul_sub, h₁, h₂] at h
  exact h

/-- In the presentation R[v₊,v₋,δ]/(v₊v₋ − ηδ), every polynomial has a unique
finite expansion in the reduced monomials indexed by winding and dot count.
Divisibility expresses equality modulo the relation. This includes η = 0. -/
theorem reduced_turn_basis (η : R) (f : MvPolynomial (Fin 3) R) :
    ∃! a : (ℤ × ℕ) →₀ R, X 0 * X 1 - C η * X 2 ∣
      f - Finsupp.linearCombination R (reducedTurn R) a := by
  refine ⟨reduceTurns η f, ?_, ?_⟩
  · dsimp only
    induction f using turn_induction with
    | term p q n r =>
      rw [map_smul, map_smul, ← smul_sub, smul_eq_C_mul, reduceTurns_monomial, map_smul,
        Finsupp.linearCombination_single, one_smul]
      exact dvd_mul_of_dvd_right (turnMonomial_dvd η p q n) _
    | add f g hf hg =>
      rw [map_add, map_add, add_sub_add_comm]
      exact dvd_add hf hg
  · rintro a ⟨g, hg⟩
    have h := congrArg (reduceTurns η) hg
    rw [map_sub, reduceTurns_reduced, reduceTurns_relation, sub_eq_zero] at h
    exact h.symm

end TurnBasis

/-! ### Diagrams and maps missing from a fixed pair of wrappings -/

section FiniteStages

variable {G : FramedQuiver} {stop : ℝ} {c c' : Config G}
  {R : Type} [CommRing R] {η ħ : R}

/-- With a black point, every fixed pair misses all sufficiently high simultaneous windings.
This bound needs no hypothesis on signs, triangle counts or smoothness of the Coulomb branch. -/
theorem highWindings_miss (p : Strand G) (L : Wrapped stop c) (L' : Wrapped stop c') :
    ∃ B : ℤ, ∀ k : ℤ, B < k → ¬ IsInter L L' (windDiag (fun _ ↦ k) 0) := by
  obtain ⟨B, hB⟩ := ((isInter_finite L L').image (fun D ↦ D.wind p)).bddAbove
  exact ⟨B, fun k hk hD ↦ hk.not_ge (hB ⟨windDiag (fun _ ↦ k) 0, hD, rfl⟩)⟩

/-- In KLRW over a domain with both parameters nonzero, even the span of all intersection
labels misses the high windings. Each label may be corrected by terms with fewer crossings
of equally labelled strands. The conclusion also applies to the uncorrected taut classes. -/
theorem highWindings_outside_span [IsDomain R] (hη : η ≠ 0) (hħ : ħ ≠ 0)
    (p : Strand G) (L : Wrapped stop c) (L' : Wrapped stop c')
    (Φ : WDiag G → (klrwObj R η ħ c ⟶ klrwObj R η ħ c'))
    (h : ∀ D : WDiag G, ∃ w : Word c c', w.Represents D ∧
      Φ D - cls R η ħ w ∈ crossLT R η ħ c c' (D.toDiag.sameCross c c')) :
    ∃ B : ℤ, ∀ k : ℤ, B < k →
      Φ (windDiag (fun _ ↦ k) 0) ∉ Submodule.span R (Φ '' {D | IsInter L L' D}) := by
  obtain ⟨B, hB⟩ := highWindings_miss p L L'
  exact ⟨B, fun k hk ↦ (linearIndependent_of_sub_mem hη hħ Φ h).notMem_span_image
    (show windDiag (fun _ ↦ k) 0 ∉ {D | IsInter L L' D} from hB k hk)⟩

/-- At fixed endpoints any regular pair of wrappings can be replaced by a regular pair whose
generators span a strictly larger space of morphisms. This assumes the unproved statement
`MainTheoremFor` and a target model with signs realized by the KLRW category. The inclusion
concerns the spans in the target category. It does not prescribe an isotopy between the two
pairs. -/
theorem MainTheoremFor.exists_larger_stage [Nontrivial R] (h : MainTheoremFor R η ħ G stop)
    (p : Strand G) :
    ∃ ε : RootSign G stop, ε.IsRealized η ħ ∧
      ∀ (𝓕 : Type u) [Category.{v} 𝓕] [Preadditive 𝓕] [Linear R 𝓕] (T : Config G → 𝓕)
      (ι : ∀ {a b : Config G}, Wrapped stop a → Wrapped stop b → WDiag G → (T a ⟶ T b)),
      IsWrappedModel η ħ ε T ι →
        ∀ {a b : Config G} (L : Wrapped stop a) (L' : Wrapped stop b), RegularPair L L' →
          ∃ (K : Wrapped stop a) (K' : Wrapped stop b), RegularPair K K' ∧
            Submodule.span R (ι L L' '' {D | IsGenerator L L' D}) <
              Submodule.span R (ι K K' '' {D | IsGenerator K K' D}) := by
  classical
  obtain ⟨ε, Φ, hΦ, _, hi⟩ := h
  refine ⟨ε, ⟨Φ, hΦ⟩, ?_⟩
  intro 𝓕 _ _ _ T ι hι a b L L' hL
  obtain ⟨B, hB⟩ := highWindings_miss p L L'
  let D : WDiag G := windDiag (fun _ ↦ B + 1) 0
  have hD : ¬ IsInter L L' D := hB (B + 1) (by omega)
  let e := hι.homEquiv hΦ a b
  obtain ⟨f, hf⟩ := e.surjective (Φ L L' D)
  let S := ι L L' '' {E | IsGenerator L L' E}
  have hout : f ∉ Submodule.span R S := by
    let V := Submodule.span R (Φ L L' '' {E | IsGenerator L L' E})
    have hle : Submodule.span R S ≤ V.comap e.toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨E, hE, rfl⟩
      change hι.homEquiv hΦ a b (ι L L' E) ∈ V
      rw [hι.homEquiv_inter hΦ hL hE]
      exact Submodule.subset_span ⟨E, hE, rfl⟩
    intro hm
    have he : e f ∈ V := hle hm
    rw [hf] at he
    exact (hi L L').notMem_span_image
      (show D ∉ {E | IsGenerator L L' E} from fun hE ↦ hD hE.inter) he
  have hS : S.Finite :=
    ((isInter_finite L L').subset (show {E | IsGenerator L L' E} ⊆ _ from
      fun _ hE ↦ hE.inter)).image _
  obtain ⟨K, K', _, hK, hs, _⟩ := hι.exists_rep a b b (insert f hS.toFinset) ∅
  refine ⟨K, K', hK.pair₁₂, lt_of_le_not_ge (Submodule.span_le.2 ?_) ?_⟩
  · intro g hg
    exact hs g (Finset.mem_insert_of_mem (hS.mem_toFinset.mpr hg))
  · intro hle
    exact hout (hle (hs f (Finset.mem_insert_self _ _)))

end FiniteStages

/-! ### The base winding and the dot count of a triangle -/

section TriangleTurns

open scoped Real

variable {G : FramedQuiver} {stop : ℝ} {c₁ c₂ c₃ : Config G}
  {L₁ : Wrapped stop c₁} {L₂ : Wrapped stop c₂} {L₃ : Wrapped stop c₃}
  {D₁₂ D₂₃ D₁₃ : WDiag G} {T : DiskData G}

/-- At a vertex with just one black point, its base coordinate is a nonvanishing
function on the disk. Its boundary has winding zero, so the two input windings
add to the output winding. Other vertices may have several black points. -/
theorem IsTriangle.wind_add_of_single (hT : IsTriangle L₁ L₂ L₃ D₁₂ D₂₃ D₁₃ T)
    (p : Strand G) (hd : G.d p.1 = 1) :
    D₁₃.wind p = D₁₂.wind p + D₂₃.wind p := by
  have hp (q : Fin (G.d p.1)) : q = p.2 := by
    apply Fin.ext
    have := q.isLt
    have := p.2.isLt
    omega
  have ha (D : Diag G) : D.act p = p := by
    unfold Diag.act
    rw [hp (D.perm p.1 p.2)]
  have hu : (Finset.univ : Finset (Fin (G.d p.1))) = {p.2} :=
    Finset.ext fun q ↦ by simp [hp q]
  let y := fun z ↦ -(T.P p.1 z).coeff 0
  have hc : ContinuousOn (fun z ↦ (T.P p.1 z).coeff 0) 𝔻c :=
    closure_𝔻 ▸ (hT.holo p.1 0).1.continuousOn
  have hy : ContinuousOn y 𝔻c := hc.neg
  have hturn : Turns y 0 := turns_of_ne_zero hy fun z hz ↦ by
    dsimp only [y]
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact neg_ne_zero.mpr (hT.eval_zero p.1 z hz)
  have hon {c : Config G} {L : Wrapped stop c} {z : ℂ} {ρ r : Strand G → ℝ}
      (h : T.On z L ρ r) :
      y z = Complex.exp (ρ p + L.g p (ρ p) * Complex.I) := by
    change -(T.P p.1 z).coeff 0 = L.y ρ p
    rw [h.base p.1, hu, Finset.prod_singleton, Polynomial.coeff_zero_eq_eval_zero]
    simp
  have corner {a b : Config G} {A : Wrapped stop a} {B : Wrapped stop b}
      {D : WDiag G} {ρ r : Strand G → ℝ} (h : MeetsAt A B D ρ r) :
      A.g p (ρ p) = B.g p (ρ p) - 2 * π * (↑(-D.wind p) : ℝ) := by
    simpa only [ha, Int.cast_neg, mul_neg, sub_neg_eq_add] using h.base p
  obtain ⟨_, _, o₁₃, m₁₃⟩ := hT.corner₁₃
  obtain ⟨_, _, o₁₂, m₁₂⟩ := hT.corner₁₂
  obtain ⟨_, _, o₂₃, m₂₃⟩ := hT.corner₂₃
  have z₁₃ : circ 0 = 1 := by simp [circ]
  have z₁₂ : circ (2 * π / 3) = Complex.exp (2 * π / 3 * Complex.I) := by simp [circ]
  have z₂₃ : circ (4 * π / 3) = Complex.exp (4 * π / 3 * Complex.I) := by simp [circ]
  rw [← z₁₃] at o₁₃
  rw [← z₁₂] at o₁₂
  rw [← z₂₃] at o₂₃
  have hj := turns_eq_of_corners hy hturn
    (L₁.contDiff_g p).continuous (L₂.contDiff_g p).continuous (L₃.contDiff_g p).continuous
    (fun z hz ↦ have ⟨ρ, _, h⟩ := hT.arc₁ z hz; ⟨ρ p, hon h⟩)
    (fun z hz ↦ have ⟨ρ, _, h⟩ := hT.arc₂ z hz; ⟨ρ p, hon h⟩)
    (fun z hz ↦ have ⟨ρ, _, h⟩ := hT.arc₃ z hz; ⟨ρ p, hon h⟩)
    (hon o₁₃) (hon o₁₂) (hon o₂₃)
    (w₁₂ := -D₁₂.wind p) (w₂₃ := -D₂₃.wind p) (w₁₃ := -D₁₃.wind p)
    (corner m₁₂) (corner m₂₃) (corner m₁₃)
  omega

/-- The output label in Example 1.7b, allowing any number of red points.
Given a triangle, its base windings add and each meeting with the matter
divisor adds one dot. This does not assert that a triangle exists. -/
theorem IsTriangle.oneStrand_output (hT : IsTriangle L₁ L₂ L₃ D₁₂ D₂₃ D₁₃ T)
    (hn : G.n = 1) (hd : ∀ i, G.d i = 1) (p : Strand G) :
    (D₁₃.wind p, D₁₃.wt p) =
      (D₁₂.wind p + D₂₃.wind p, D₁₂.wt p + D₂₃.wt p + matterNo T) := by
  have hw := wt_eq_add_matterNo hn hd hT p
  rw [strand_eq_of_one hn hd (D₁₂.toDiag.act p) p] at hw
  exact Prod.ext (hT.wind_add_of_single p (hd p.1)) hw

end TriangleTurns

/-! ### Leading coefficients under continuation -/

section LeadingCoefficients

variable {G : FramedQuiver} {stop : ℝ} {c c' : Config G}
  {R : Type} [CommRing R] [IsDomain R] {η ħ : R}

/-- A sum of classes represented by taut diagrams up to lower terms cannot
drop below its highest crossing degree. More precisely, if every term has
degree at most that of D₀ but the sum has smaller degree, the coefficient
of D₀ must vanish. No spanning theorem for the diagrams is needed. -/
theorem topCoeff_eq_zero_of_mem_crossLT (hη : η ≠ 0) (hħ : ħ ≠ 0)
    (Φ : WDiag G → (klrwObj R η ħ c ⟶ klrwObj R η ħ c'))
    (h : ∀ D : WDiag G, ∃ w : Word c c', w.Represents D ∧
      Φ D - cls R η ħ w ∈ crossLT R η ħ c c' (D.toDiag.sameCross c c'))
    (a : WDiag G →₀ R) (D₀ : WDiag G)
    (hmax : ∀ D ∈ a.support, D.toDiag.sameCross c c' ≤ D₀.toDiag.sameCross c c')
    (h₀ : Finsupp.linearCombination R Φ a ∈ crossLT R η ħ c c' (D₀.toDiag.sameCross c c')) :
    a D₀ = 0 := by
  classical
  choose w hw h using h
  by_contra ha₀
  have hs₀ := Finsupp.mem_support_iff.mpr ha₀
  obtain ⟨l, hl, -⟩ := (hw D₀).exists_lead (strandVar R) (algebraMap R _ η) (algebraMap R _ ħ)
  have hu := leadProd_ne_zero (strandVar_injective R) (strandVar_ne_zero R)
    (algebraMap_strandField_ne_zero R hη) (algebraMap_strandField_ne_zero R hħ) hl
  have h₁ := apply_eq_zero_of_mem_low (X := D₀.toDiag)
    (repHom_mem_low (strandVar R) (strandVar_injective R) h₀) le_rfl
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at h₁
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    sum_apply, smul_apply] at h₁
  have h₂ : ∀ D ∈ a.support, a D • repHom (strandVar R) (strandVar_injective R) η ħ c c' (Φ D)
      (vec Diag.one) D₀.toDiag = algebraMap (MvPolynomial (Strand G) R) (StrandField R G)
        (if D.toDiag = D₀.toDiag then
          .monomial (Finsupp.equivFunOnFinite.symm D.wt) (a D) else 0) *
        leadProd (strandVar R) (algebraMap R _ η) (algebraMap R _ ħ) l := by
    intro D hD
    have h₃ := hmax D hD
    have h₄ := apply_eq_zero_of_mem_low
      (repHom_mem_low (strandVar R) (strandVar_injective R) (h D)) h₃
    rw [map_sub, LinearMap.sub_apply, sub_apply, sub_eq_zero, repHom_cls] at h₄
    rw [h₄, (hw D).apply_eq _ _ _ h₃ hl]
    split_ifs
    · rw [dotMonomial_strandVar, Algebra.smul_def, algebraMap_strandField, ← mul_assoc, ← map_mul,
        MvPolynomial.C_mul_monomial, mul_one]
    · rw [smul_zero, map_zero, zero_mul]
  rw [Finset.sum_congr rfl h₂, ← Finset.sum_mul, ← map_sum] at h₁
  have h₃ := (map_eq_zero_iff _ (algebraMap_polynomial_injective R)).1
    ((mul_eq_zero.1 h₁).resolve_right hu)
  have h₄ := congrArg (MvPolynomial.lcoeff (R := R) (Finsupp.equivFunOnFinite.symm D₀.wt)) h₃
  rw [map_sum, map_zero, Finset.sum_eq_single_of_mem D₀ hs₀] at h₄
  · apply ha₀
    simpa [MvPolynomial.lcoeff, MvPolynomial.coeff_monomial] using h₄
  · intro D _ hD
    split_ifs with e
    · have hwt : Finsupp.equivFunOnFinite.symm D₀.wt ≠ Finsupp.equivFunOnFinite.symm D.wt := by
        intro e'
        have hwt' := Finsupp.equivFunOnFinite.symm.injective e'
        rcases D with ⟨D, k⟩
        rcases D₀ with ⟨D₀, k₀⟩
        simp only at e hwt'
        exact hD (by rw [e, hwt'])
      simp [MvPolynomial.lcoeff, MvPolynomial.coeff_monomial, hwt]
    · exact map_zero _

/-- Assume the unproved comparison of Theorem 1.7, over a domain with
both parameters nonzero. For signs with which the KLRW category is a wrapped model,
any two cochains related by continuation in either direction agree in
the highest crossing degree present in either. Lower terms may change.
Only crossings of black strands of the same label count here. -/
theorem MainTheoremFor.continuation_topCoeff (h : MainTheoremFor R η ħ G stop)
    (hη : η ≠ 0) (hħ : ħ ≠ 0) :
    ∃ ε : RootSign G stop, ε.IsRealized η ħ ∧ ∀ {c c' : Config G} (x y : Cochain R stop c c'),
      Relation.EqvGen (ContStep η ħ ε) x y → ∀ k : ℕ,
      (∀ D ∈ x.val.support, D.toDiag.sameCross c c' ≤ k) →
      (∀ D ∈ y.val.support, D.toDiag.sameCross c c' ≤ k) →
      ∀ D : WDiag G, D.toDiag.sameCross c c' = k → x.val D = y.val D := by
  classical
  obtain ⟨ε, Φ, hm, hlead, -⟩ := h
  refine ⟨ε, ⟨Φ, hm⟩, ?_⟩
  intro c c' x y hxy k hx hy D₀ hD₀
  have he := Cochain.eval_eq_of_eqvGen hm hxy
  change Finsupp.linearCombination R (Φ x.fst x.snd) x.val =
    Finsupp.linearCombination R (Φ y.fst y.snd) y.val at he
  have lead (D : WDiag G) : ∃ w : Word c c', w.Represents D ∧
      Φ x.fst x.snd D - cls R η ħ w ∈ crossLT R η ħ c c' (D.toDiag.sameCross c c') := by
    obtain ⟨w, hw⟩ := exists_represents c c' D
    exact ⟨w, hw, hlead x.fst x.snd D w hw⟩
  apply sub_eq_zero.mp
  change (x.val - y.val) D₀ = 0
  apply topCoeff_eq_zero_of_mem_crossLT hη hħ _ lead
  · intro D hD
    rw [hD₀]
    by_cases hDx : D ∈ x.val.support
    · exact hx D hDx
    apply hy D
    by_contra hDy
    apply Finsupp.mem_support_iff.mp hD
    rw [sub_apply, Finsupp.notMem_support_iff.mp hDx,
      Finsupp.notMem_support_iff.mp hDy, sub_zero]
  · rw [hD₀, map_sub, he, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
      Finsupp.sum, Finsupp.sum, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun D hD ↦ ?_
    rw [← smul_sub]
    apply Submodule.smul_mem
    have incl : crossLT R η ħ c c' (D.toDiag.sameCross c c') ≤ crossLT R η ħ c c' k := by
      refine Submodule.span_mono ?_
      rintro _ ⟨w, j, hj, hw, rfl⟩
      exact ⟨w, j, lt_of_lt_of_le hj (hy D hD), hw, rfl⟩
    obtain ⟨w, hw⟩ := exists_represents c c' D
    have hsub := Submodule.sub_mem _ (hlead y.fst y.snd D w hw) (hlead x.fst x.snd D w hw)
    rw [sub_sub_sub_cancel_right] at hsub
    exact incl hsub

end LeadingCoefficients

end Coulomb

end
