/-
Copyright (c) 2026 Will Cook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Cook
-/
module

public import CoulombFloer.CoulombRing
public import Mathlib.RingTheory.Localization.AsSubring
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.Tactic

/-!
# One vertex, and the potential as a regular function

Two tests of the ring `Coulomb.coulombRing` of functions of `M^×(Γ, d)`. For one vertex with `d = 1`
it is the ring of Laurent polynomials in `x` and `y`, and it is smooth over the complex numbers, so
the smoothness hypothesis of Theorem 1.7 can be satisfied. For every framed quiver the potential
`W = ∑ u_p` of Theorem 1.2 lies in the ring: its poles at the root walls cancel in pairs, and the
poles of `x_p⁻¹` at the walls of the arrows are cancelled by the zeros of `x_p u_p`.

## Main results

* `Coulomb.coulombRing_eq_laurentRing`, `Coulomb.coulombRing_smooth_of_isEmpty`: the ring without
  walls (Example 3.1).
* `Coulomb.coulombRing_eq_adjoin_of_one`, `Coulomb.coulombRing_smooth_of_one`: one vertex, `d = 1`.
* `Coulomb.superW_mem`: the potential is a regular function (Theorem 1.2).
* `Coulomb.superW_oneVertex_two`: the potential for one vertex with `d = 2` (Example 3.4).
-/

@[expose] public noncomputable section

namespace Coulomb

variable (G : FramedQuiver)

/-! ### The coordinates -/

theorem xVar_ne_zero (p : Strand G) : xVar G p ≠ 0 := by
  simp [xVar, MvPolynomial.X_ne_zero]

theorem yVar_ne_zero (p : Strand G) : yVar G p ≠ 0 := by
  simp [yVar, MvPolynomial.X_ne_zero]

variable {G} in
/-- Two differences of coordinates `y` agree only if the strands agree in order. -/
theorem yVar_sub_eq {a b c d : Strand G} (hab : a ≠ b)
    (h : yVar G a - yVar G b = yVar G c - yVar G d) : c = a ∧ d = b := by
  classical
  have h' : (MvPolynomial.X (Sum.inr a) - MvPolynomial.X (Sum.inr b) :
      MvPolynomial (Strand G ⊕ Strand G) ℂ) =
      MvPolynomial.X (Sum.inr c) - MvPolynomial.X (Sum.inr d) := by
    apply IsFractionRing.injective (MvPolynomial (Strand G ⊕ Strand G) ℂ) (RatFun G)
    rw [map_sub, map_sub]
    exact h
  have ev (s : Strand G) := congrArg (MvPolynomial.eval (Sum.elim (fun _ ↦ (0 : ℂ))
    (fun t ↦ if t = s then 1 else 0))) h'
  simp only [map_sub, MvPolynomial.eval_X, Sum.elim_inr] at ev
  have ha := ev a
  have hb := ev b
  rw [ite_eq_left rfl, ite_eq_right hab.symm] at ha
  rw [ite_eq_left rfl, ite_eq_right hab] at hb
  constructor
  · by_contra hc
    rw [ite_eq_right hc] at ha
    split_ifs at ha <;> norm_num at ha
  · by_contra hd
    rw [ite_eq_right hd] at hb
    split_ifs at hb <;> norm_num at hb

variable {G} in
theorem yVar_sub_ne_zero {a b : Strand G} (hab : a ≠ b) : yVar G a - yVar G b ≠ 0 := by
  intro h
  exact hab (yVar_sub_eq (c := a) (d := a) hab (by rw [h, sub_self])).2

variable {G} in
@[simp] theorem weylAct_xVar (σ : Weyl G) (p : Strand G) :
    weylAct G σ (xVar G p) = xVar G (Weyl.act σ p) := by
  simp [weylAct, xVar]

variable {G} in
@[simp] theorem weylAct_yVar (σ : Weyl G) (p : Strand G) :
    weylAct G σ (yVar G p) = yVar G (Weyl.act σ p) := by
  simp [weylAct, yVar]

/-! ### The ring without walls -/

/-- The Laurent polynomials in all `x_p` and `y_p`: the functions on `T^∨ × T`. -/
def laurentRing : Subalgebra ℂ (RatFun G) :=
  Algebra.adjoin ℂ {f | ∃ p, f = xVar G p ∨ f = (xVar G p)⁻¹ ∨ f = yVar G p ∨ f = (yVar G p)⁻¹}

/-- Without walls the ring of functions consists of all Laurent polynomials (Example 3.1). There is
no wall if every `d_i` is at most 1 and no arrow joins two vertices with `d_i = 1`. The group `W`
is then trivial. -/
theorem coulombRing_eq_laurentRing [IsEmpty (Wall G)] : coulombRing G = laurentRing G := by
  have hact (σ : Weyl G) (p : Strand G) : Weyl.act σ p = p := by
    by_contra h
    exact IsEmpty.false (Wall.root (Weyl.act σ p) p h rfl)
  have hW (σ : Weyl G) : (weylAct G σ : RatFun G →ₐ[ℂ] RatFun G) = AlgHom.id ℂ _ := by
    have h1 : Equiv.sumCongr (Weyl.act σ) (Weyl.act σ) = Equiv.refl _ := by
      ext p
      rcases p with p | p <;> simp [hact]
    refine AlgHom.ext fun f ↦ ?_
    obtain ⟨a, b, rfl⟩ :=
      IsLocalization.exists_mk'_eq (nonZeroDivisors (MvPolynomial (Strand G ⊕ Strand G) ℂ)) f
    rw [IsFractionRing.mk'_eq_div]
    simp [weylAct, h1]
  have hE : {f : RatFun G | ∃ H : Wall G, f = H.eqn⁻¹} = ∅ := by
    ext f
    simp
  unfold coulombRing openRing
  rw [hE, Set.union_empty, iInf_of_empty (ι := Wall G), inf_top_eq, laurentRing, inf_eq_right]
  refine le_iInf fun σ ↦ ?_
  rw [hW σ, AlgHom.equalizer_same]
  exact le_top

/-- The product of all coordinates `x_p` and `y_p`. -/
def coordProd : MvPolynomial (Strand G ⊕ Strand G) ℂ := ∏ v, MvPolynomial.X v

theorem coordProd_ne_zero : coordProd G ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun v _ ↦ MvPolynomial.X_ne_zero v

theorem powers_coordProd_le : Submonoid.powers (coordProd G) ≤
    nonZeroDivisors (MvPolynomial (Strand G ⊕ Strand G) ℂ) :=
  powers_le_nonZeroDivisors_of_noZeroDivisors (coordProd_ne_zero G)

/-- The localization of the polynomial ring at the product of the coordinates, as a subring of the
field of rational functions. -/
def laurentHom : Localization (Submonoid.powers (coordProd G)) →ₐ[ℂ] RatFun G :=
  (Localization.mapToFractionRing (RatFun G) (Submonoid.powers (coordProd G))
    (Localization (Submonoid.powers (coordProd G))) (powers_coordProd_le G)).restrictScalars ℂ

theorem laurentHom_injective : Function.Injective (laurentHom G) := by
  refine (IsLocalization.lift_injective_iff (S := Localization (Submonoid.powers (coordProd G)))
    (Localization.map_isUnit_of_le (RatFun G) _ (powers_coordProd_le G))).2 fun a b ↦ ?_
  exact ⟨fun h ↦ congrArg _ (IsLocalization.injective _ (powers_coordProd_le G) h),
    fun h ↦ congrArg _ (IsFractionRing.injective _ (RatFun G) h)⟩

theorem mem_laurentHom_range (f : RatFun G) : f ∈ (laurentHom G).range ↔
    ∃ a s, s ∈ Submonoid.powers (coordProd G) ∧
      f = algebraMap (MvPolynomial (Strand G ⊕ Strand G) ℂ) _ a * (algebraMap _ _ s)⁻¹ := by
  have h := Localization.subalgebra.mem_range_mapToFractionRing_iff_ofField (RatFun G) _
    (powers_coordProd_le G) (Localization (Submonoid.powers (coordProd G))) f
  rw [AlgHom.mem_range] at h ⊢
  simpa only [laurentHom, AlgHom.restrictScalars_apply, exists_prop] using h

/-- The image of the localization is the ring of Laurent polynomials. -/
theorem laurentHom_range : (laurentHom G).range = laurentRing G := by
  classical
  have hmem (v : Strand G ⊕ Strand G) :
      algebraMap (MvPolynomial (Strand G ⊕ Strand G) ℂ) (RatFun G) (MvPolynomial.X v) ∈
          laurentRing G ∧
        (algebraMap (MvPolynomial (Strand G ⊕ Strand G) ℂ) (RatFun G) (MvPolynomial.X v))⁻¹ ∈
          laurentRing G := by
    rcases v with p | p
    · exact ⟨Algebra.subset_adjoin ⟨p, Or.inl rfl⟩, Algebra.subset_adjoin ⟨p, Or.inr (Or.inl rfl)⟩⟩
    · exact ⟨Algebra.subset_adjoin ⟨p, Or.inr (Or.inr (Or.inl rfl))⟩,
        Algebra.subset_adjoin ⟨p, Or.inr (Or.inr (Or.inr rfl))⟩⟩
  have hinv (v : Strand G ⊕ Strand G) :
      algebraMap (MvPolynomial (Strand G ⊕ Strand G) ℂ) (RatFun G) (MvPolynomial.X v) ∈
          (laurentHom G).range ∧
        (algebraMap (MvPolynomial (Strand G ⊕ Strand G) ℂ) (RatFun G) (MvPolynomial.X v))⁻¹ ∈
          (laurentHom G).range := by
    refine ⟨(mem_laurentHom_range G _).2 ⟨MvPolynomial.X v, 1, one_mem _, by simp⟩,
      (mem_laurentHom_range G _).2 ⟨∏ w ∈ Finset.univ.erase v, MvPolynomial.X w, coordProd G,
        Submonoid.mem_powers _, ?_⟩⟩
    have h0 (w : Strand G ⊕ Strand G) :
        algebraMap (MvPolynomial (Strand G ⊕ Strand G) ℂ) (RatFun G) (MvPolynomial.X w) ≠ 0 := by
      simp [MvPolynomial.X_ne_zero]
    rw [coordProd, ← Finset.mul_prod_erase _ _ (Finset.mem_univ v), map_mul, map_prod]
    have := Finset.prod_ne_zero_iff.mpr fun w (_ : w ∈ Finset.univ.erase v) ↦ h0 w
    field_simp [h0 v]
  apply le_antisymm
  · intro f hf
    obtain ⟨a, s, ⟨n, rfl⟩, rfl⟩ := (mem_laurentHom_range G _).1 hf
    clear hf
    refine mul_mem ?_ ?_
    · induction a using MvPolynomial.induction_on with
      | C c => exact (laurentRing G).algebraMap_mem c
      | add a b ha hb => rw [map_add]; exact add_mem ha hb
      | mul_X a v ha => rw [map_mul]; exact mul_mem ha (hmem v).1
    · simp only [coordProd, map_pow, map_prod, ← inv_pow, ← Finset.prod_inv_distrib]
      exact pow_mem (prod_mem fun v _ ↦ (hmem v).2) n
  · refine Algebra.adjoin_le ?_
    rintro f ⟨p, rfl | rfl | rfl | rfl⟩
    exacts [(hinv (Sum.inl p)).1, (hinv (Sum.inl p)).2, (hinv (Sum.inr p)).1, (hinv (Sum.inr p)).2]

/-- The torus `T^∨ × T` is smooth. -/
theorem laurentRing_smooth : Algebra.Smooth ℂ (laurentRing G) := by
  have : Algebra.Smooth (MvPolynomial (Strand G ⊕ Strand G) ℂ)
      (Localization (Submonoid.powers (coordProd G))) :=
    Algebra.Smooth.of_isLocalization_Away (coordProd G)
  have : Algebra.Smooth ℂ (MvPolynomial (Strand G ⊕ Strand G) ℂ) := ⟨inferInstance, inferInstance⟩
  have : Algebra.Smooth ℂ (Localization (Submonoid.powers (coordProd G))) :=
    Algebra.Smooth.comp ℂ (MvPolynomial (Strand G ⊕ Strand G) ℂ) _
  rw [← laurentHom_range]
  exact Algebra.Smooth.of_equiv (AlgEquiv.ofInjective _ (laurentHom_injective G))

/-- Without walls the space `M^×(Γ, d)` is smooth. -/
theorem coulombRing_smooth_of_isEmpty [IsEmpty (Wall G)] : Algebra.Smooth ℂ (coulombRing G) := by
  rw [coulombRing_eq_laurentRing]
  exact laurentRing_smooth G

/-! ### One vertex with `d = 1` -/

variable {G} in
/-- One vertex of dimension 1 has a single strand. -/
theorem strand_eq_of_one (hn : G.n = 1) (hd : ∀ i, G.d i = 1) (p q : Strand G) : p = q := by
  have : Subsingleton (Fin G.n) := by rw [hn]; infer_instance
  have (i : Fin G.n) : Subsingleton (Fin (G.d i)) := by rw [hd i]; infer_instance
  obtain ⟨i, α⟩ := p
  obtain ⟨j, β⟩ := q
  obtain rfl := Subsingleton.elim i j
  rw [Subsingleton.elim α β]

/-- One vertex of dimension 1 has no wall. -/
theorem isEmpty_wall_of_one (hn : G.n = 1) (hd : ∀ i, G.d i = 1) : IsEmpty (Wall G) := by
  refine ⟨fun H ↦ ?_⟩
  rcases H with ⟨p, q, ne, _⟩ | ⟨t, h, e⟩
  · exact ne (strand_eq_of_one hn hd p q)
  · exact G.irrefl _ (strand_eq_of_one hn hd t h ▸ e)

/-- Example 3.1: for one vertex with `d = 1` the ring of functions is generated by `x^{±1}` and
`y^{±1}`. There may be any number of red points. -/
theorem coulombRing_eq_adjoin_of_one (hn : G.n = 1) (hd : ∀ i, G.d i = 1) (p : Strand G) :
    coulombRing G =
      Algebra.adjoin ℂ {xVar G p, (xVar G p)⁻¹, yVar G p, (yVar G p)⁻¹} := by
  have := isEmpty_wall_of_one G hn hd
  rw [coulombRing_eq_laurentRing, laurentRing]
  congr 1
  ext f
  constructor
  · rintro ⟨q, h⟩
    rw [strand_eq_of_one hn hd q p] at h
    exact h
  · exact fun h ↦ ⟨p, h⟩

/-- For one vertex with `d = 1` the space `M^×(Γ, d) = ℂ* × ℂ*` is smooth over the complex numbers,
which is the hypothesis of Theorem 1.7. -/
theorem coulombRing_smooth_of_one (hn : G.n = 1) (hd : ∀ i, G.d i = 1) :
    Algebra.Smooth ℂ (coulombRing G) :=
  have := isEmpty_wall_of_one G hn hd
  coulombRing_smooth_of_isEmpty G

/-- One vertex of dimension `d`, without red points. -/
def oneVertex (d : ℕ) : FramedQuiver where
  n := 1
  arr _ _ := False
  irrefl _ h := h
  asymm _ _ h := h.elim
  d _ := d
  Red := Empty
  redLab := Empty.elim
  redAng := Empty.elim
  redRad := Empty.elim
  redAng_mem r := r.elim
  redAng_inj r := r.elim

/-- The hypothesis of Theorem 1.7 is satisfied for one vertex with `d = 1`. -/
theorem oneVertex_smooth : Algebra.Smooth ℂ (coulombRing (oneVertex 1)) :=
  coulombRing_smooth_of_one _ rfl fun _ ↦ rfl

/-! ### The potential: invariance and regularity away from the walls -/

/-- The factor of `uRat G p` from the arrows into the vertex of `p`. -/
def matterProd (p : Strand G) : RatFun G :=
  ∏ q : Strand G, if G.arr q.1 p.1 then 1 - yVar G q / yVar G p else 1

/-- The factor of `uRat G p` from the red points with the label of `p`. -/
def redProd (p : Strand G) : RatFun G :=
  ∏ r : G.Red, if G.redLab r = p.1 then 1 - algebraMap ℂ (RatFun G) (G.a r) / yVar G p else 1

/-- The denominator of `uRat G p`, from the other strands with the label of `p`. -/
def rootProd (p : Strand G) : RatFun G :=
  ∏ q : Strand G, if q.1 = p.1 ∧ q ≠ p then 1 - yVar G p / yVar G q else 1

theorem uRat_eq (p : Strand G) :
    uRat G p = (xVar G p)⁻¹ * (matterProd G p * redProd G p / rootProd G p) := rfl

variable {G}

/-- An element of `W` sends the function `u_p` to the function `u` of the permuted strand. -/
theorem weylAct_uRat (σ : Weyl G) (p : Strand G) :
    weylAct G σ (uRat G p) = uRat G (Weyl.act σ p) := by
  have h1 (q : Strand G) : (Weyl.act σ q).1 = q.1 := rfl
  have hm : weylAct G σ (matterProd G p) = matterProd G (Weyl.act σ p) := by
    unfold matterProd
    rw [map_prod]
    refine Fintype.prod_equiv (Weyl.act σ) _ _ fun q ↦ ?_
    simp only [apply_ite (weylAct G σ), map_sub, map_div₀, map_one, weylAct_yVar, h1]
  have hr : weylAct G σ (redProd G p) = redProd G (Weyl.act σ p) := by
    unfold redProd
    rw [map_prod]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    simp only [apply_ite (weylAct G σ), map_sub, map_div₀, map_one, weylAct_yVar, h1,
      AlgEquiv.commutes]
  have ho : weylAct G σ (rootProd G p) = rootProd G (Weyl.act σ p) := by
    unfold rootProd
    rw [map_prod]
    refine Fintype.prod_equiv (Weyl.act σ) _ _ fun q ↦ ?_
    simp only [apply_ite (weylAct G σ), map_sub, map_div₀, map_one, weylAct_yVar, h1, ne_eq,
      EmbeddingLike.apply_eq_iff_eq]
  rw [uRat_eq, uRat_eq, map_mul, map_inv₀, map_div₀, map_mul, hm, hr, ho, weylAct_xVar]

/-- The potential is invariant under `W`, which permutes the functions `u_p`. -/
theorem weylAct_superW (σ : Weyl G) : weylAct G σ (superW G) = superW G := by
  unfold superW
  rw [map_sum]
  exact Fintype.sum_equiv (Weyl.act σ) _ _ (weylAct_uRat σ)

section Subalgebra

variable {L : Subalgebra ℂ (RatFun G)}

theorem one_sub_div_inv_mem (hy : ∀ p, yVar G p ∈ L) {p q : Strand G} (hpq : p ≠ q)
    (h : (yVar G p - yVar G q)⁻¹ ∈ L) : (1 - yVar G p / yVar G q)⁻¹ ∈ L := by
  have e : (1 - yVar G p / yVar G q)⁻¹ = -(yVar G q * (yVar G p - yVar G q)⁻¹) := by
    have h1 := yVar_ne_zero G q
    have h2 := yVar_sub_ne_zero hpq
    have h3 := yVar_sub_ne_zero hpq.symm
    rw [one_sub_div h1, inv_div]
    field_simp
    ring
  rw [e]
  exact neg_mem (mul_mem (hy q) h)

theorem redProd_mem (hy' : ∀ p, (yVar G p)⁻¹ ∈ L) (p : Strand G) : redProd G p ∈ L := by
  refine prod_mem fun r _ ↦ ?_
  split_ifs
  · rw [div_eq_mul_inv]
    exact sub_mem (one_mem _) (mul_mem (L.algebraMap_mem _) (hy' p))
  · exact one_mem _

theorem matterProd_mem (hy : ∀ p, yVar G p ∈ L) (hy' : ∀ p, (yVar G p)⁻¹ ∈ L) (p : Strand G) :
    matterProd G p ∈ L := by
  refine prod_mem fun q _ ↦ ?_
  split_ifs
  · rw [div_eq_mul_inv]
    exact sub_mem (one_mem _) (mul_mem (hy q) (hy' p))
  · exact one_mem _

theorem rootProd_inv_mem (hy : ∀ p, yVar G p ∈ L) (p : Strand G)
    (h : ∀ q, q.1 = p.1 → p ≠ q → (yVar G p - yVar G q)⁻¹ ∈ L) : (rootProd G p)⁻¹ ∈ L := by
  unfold rootProd
  rw [← Finset.prod_inv_distrib]
  refine prod_mem fun q _ ↦ ?_
  split_ifs with hq
  · exact one_sub_div_inv_mem hy hq.2.symm (h q hq.1 hq.2.symm)
  · rw [inv_one]
    exact one_mem _

/-- `u_p` lies in every subring that contains `x_p⁻¹`, the coordinates `y^{±1}` and the inverses of
the equations of the root walls through `p`. -/
theorem uRat_mem (hy : ∀ p, yVar G p ∈ L) (hy' : ∀ p, (yVar G p)⁻¹ ∈ L) (p : Strand G)
    (hx : (xVar G p)⁻¹ ∈ L)
    (h : ∀ q, q.1 = p.1 → p ≠ q → (yVar G p - yVar G q)⁻¹ ∈ L) : uRat G p ∈ L := by
  rw [uRat_eq, div_eq_mul_inv]
  exact mul_mem hx (mul_mem (mul_mem (matterProd_mem hy hy' p) (redProd_mem hy' p))
    (rootProd_inv_mem hy p h))

end Subalgebra

/-- The potential is regular away from the walls. -/
theorem superW_mem_openRing : superW G ∈ openRing G := by
  refine sum_mem fun p _ ↦ uRat_mem (fun q ↦ ?_) (fun q ↦ ?_) p ?_ fun q hq hpq ↦ ?_
  · exact Algebra.subset_adjoin (Or.inl ⟨q, Or.inr (Or.inr (Or.inl rfl))⟩)
  · exact Algebra.subset_adjoin (Or.inl ⟨q, Or.inr (Or.inr (Or.inr rfl))⟩)
  · exact Algebra.subset_adjoin (Or.inl ⟨p, Or.inr (Or.inl rfl)⟩)
  · exact Algebra.subset_adjoin (Or.inr ⟨.root p q hpq hq.symm, rfl⟩)

/-! ### The potential at a wall -/

theorem Wall.yVar_mem (H : Wall G) (p : Strand G) : yVar G p ∈ H.localRing :=
  Algebra.subset_adjoin (Or.inl (Or.inr ⟨p, Or.inl rfl⟩))

theorem Wall.yVar_inv_mem (H : Wall G) (p : Strand G) : (yVar G p)⁻¹ ∈ H.localRing :=
  Algebra.subset_adjoin (Or.inl (Or.inr ⟨p, Or.inr rfl⟩))

theorem Wall.gens_mem (H : Wall G) {f : RatFun G} (hf : f ∈ H.gens) : f ∈ H.localRing :=
  Algebra.subset_adjoin (Or.inl (Or.inl hf))

/-- The equations of the other walls are invertible in the local ring of a wall. -/
theorem Wall.inv_mem (H : Wall G) {p q : Strand G} (hq : q.1 = p.1) (hpq : p ≠ q)
    (h : yVar G p - yVar G q ≠ H.eqn) (h' : yVar G p - yVar G q ≠ -H.eqn) :
    (yVar G p - yVar G q)⁻¹ ∈ H.localRing :=
  Algebra.subset_adjoin (Or.inr ⟨.root p q hpq hq.symm, h, h', rfl⟩)

/-- At the wall of an arrow every `u_p` is regular. The pole of `x_h⁻¹` at the head `h` of the
arrow is cancelled by the factor `1 - y_t / y_h`. -/
theorem uRat_mem_matter (t h : Strand G) (e : G.arr t.1 h.1) (p : Strand G) :
    uRat G p ∈ (Wall.matter t h e).localRing := by
  classical
  set H := Wall.matter t h e with hH
  have hroot (q : Strand G) (hq : q.1 = p.1) (hpq : p ≠ q) :
      (yVar G p - yVar G q)⁻¹ ∈ H.localRing := by
    refine H.inv_mem hq hpq (fun h1 ↦ ?_) (fun h1 ↦ ?_)
    · obtain ⟨rfl, rfl⟩ := yVar_sub_eq hpq h1
      exact G.irrefl _ (hq ▸ e)
    · rw [hH, Wall.eqn, neg_sub] at h1
      obtain ⟨rfl, rfl⟩ := yVar_sub_eq hpq h1
      exact G.irrefl _ (hq ▸ e)
  by_cases hp : p = h
  · subst hp
    have e1 : matterProd G p = (1 - yVar G t / yVar G p) *
        ∏ q ∈ Finset.univ.erase t, if G.arr q.1 p.1 then 1 - yVar G q / yVar G p else 1 := by
      rw [matterProd, ← Finset.mul_prod_erase _ _ (Finset.mem_univ t), ite_eq_left e]
    have e2 : uRat G p = (xVar G p)⁻¹ * (1 - yVar G t / yVar G p) *
        ((∏ q ∈ Finset.univ.erase t, if G.arr q.1 p.1 then 1 - yVar G q / yVar G p else 1) *
          redProd G p * (rootProd G p)⁻¹) := by
      rw [uRat_eq, e1]
      ring
    rw [e2]
    refine mul_mem (H.gens_mem (Or.inr (Or.inr (Or.inl rfl)))) (mul_mem (mul_mem ?_
      (redProd_mem H.yVar_inv_mem p)) (rootProd_inv_mem H.yVar_mem p hroot))
    refine prod_mem fun q _ ↦ ?_
    split_ifs
    · rw [div_eq_mul_inv]
      exact sub_mem (one_mem _) (mul_mem (H.yVar_mem q) (H.yVar_inv_mem p))
    · exact one_mem _
  · refine uRat_mem H.yVar_mem H.yVar_inv_mem p (H.gens_mem ?_) hroot
    by_cases hpt : p = t
    · subst hpt
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inl ⟨p, hpt, hp, Or.inr rfl⟩

/-- `f` and `g` lie in `L` and agree modulo `δ`. -/
def CongrMod (L : Subalgebra ℂ (RatFun G)) (δ f g : RatFun G) : Prop :=
  f ∈ L ∧ g ∈ L ∧ (f - g) / δ ∈ L

theorem CongrMod.refl {L : Subalgebra ℂ (RatFun G)} {δ f : RatFun G} (h : f ∈ L) :
    CongrMod L δ f f := ⟨h, h, by simp⟩

theorem CongrMod.mul {L : Subalgebra ℂ (RatFun G)} {δ f g f' g' : RatFun G}
    (h : CongrMod L δ f g) (h' : CongrMod L δ f' g') : CongrMod L δ (f * f') (g * g') := by
  refine ⟨mul_mem h.1 h'.1, mul_mem h.2.1 h'.2.1, ?_⟩
  have e : (f * f' - g * g') / δ = f * ((f' - g') / δ) + (f - g) / δ * g' := by ring
  rw [e]
  exact add_mem (mul_mem h.1 h'.2.2) (mul_mem h.2.2 h'.2.1)

theorem CongrMod.prod {ι : Type*} {L : Subalgebra ℂ (RatFun G)} {δ : RatFun G} (s : Finset ι)
    {f g : ι → RatFun G} (h : ∀ i, CongrMod L δ (f i) (g i)) :
    CongrMod L δ (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CongrMod.refl (one_mem L)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i).mul ih

/-- The part of `x_p u_p` without its pole at the root wall `y_a = y_b`, for `p = a` and `z = y_a`
or for `p = b` and `z = y_b`. -/
def regPart (a b : Strand G) (z : RatFun G) : RatFun G :=
  (∏ q : Strand G, if G.arr q.1 a.1 then 1 - yVar G q / z else 1) *
    (∏ r : G.Red, if G.redLab r = a.1 then 1 - algebraMap ℂ (RatFun G) (G.a r) / z else 1) *
    ∏ q : Strand G, if q.1 = a.1 ∧ q ≠ a ∧ q ≠ b then (1 - z / yVar G q)⁻¹ else 1

/-- At the root wall `y_a = y_b`, the function `u_a` is a regular part times a simple pole. -/
theorem uRat_left {a b : Strand G} (hab : a ≠ b) (hl : a.1 = b.1) :
    uRat G a = (xVar G a)⁻¹ * (regPart a b (yVar G a) / (1 - yVar G a / yVar G b)) := by
  classical
  have e : rootProd G a = (1 - yVar G a / yVar G b) *
      ∏ q : Strand G, if q.1 = a.1 ∧ q ≠ a ∧ q ≠ b then 1 - yVar G a / yVar G q else 1 := by
    rw [rootProd, ← Finset.mul_prod_erase _ _ (Finset.mem_univ b),
      ← Finset.mul_prod_erase (f := fun q ↦ if q.1 = a.1 ∧ q ≠ a ∧ q ≠ b then _ else _) _
        (Finset.mem_univ b), ite_eq_left ⟨hl.symm, hab.symm⟩, ite_eq_right (by simp), one_mul]
    congr 1
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    simp [Finset.ne_of_mem_erase hq]
  rw [uRat_eq, e, regPart, matterProd, redProd, div_mul_eq_div_div_swap, div_eq_mul_inv _
    (∏ q : Strand G, _), ← Finset.prod_inv_distrib]
  simp only [apply_ite Inv.inv, inv_one]

/-- At the root wall `y_a = y_b`, the function `u_b` is a regular part times a simple pole. -/
theorem uRat_right {a b : Strand G} (hab : a ≠ b) (hl : a.1 = b.1) :
    uRat G b = (xVar G b)⁻¹ * (regPart a b (yVar G b) / (1 - yVar G b / yVar G a)) := by
  have e : regPart a b (yVar G b) = regPart b a (yVar G b) := by
    simp only [regPart, hl, and_comm (a := _ ≠ a)]
  rw [e]
  exact uRat_left hab.symm hl.symm

/-- The regular parts of `u_a` and `u_b` agree on the root wall `y_a = y_b`. -/
theorem congrMod_regPart {L : Subalgebra ℂ (RatFun G)} (hy : ∀ p, yVar G p ∈ L)
    (hy' : ∀ p, (yVar G p)⁻¹ ∈ L) {a b : Strand G} (hab : a ≠ b)
    (h : ∀ p, p = a ∨ p = b → ∀ q, q.1 = a.1 → q ≠ a → q ≠ b → (yVar G p - yVar G q)⁻¹ ∈ L) :
    CongrMod L (yVar G a - yVar G b) (regPart a b (yVar G a)) (regPart a b (yVar G b)) := by
  have ha := yVar_ne_zero G a
  have hb := yVar_ne_zero G b
  have hδ := yVar_sub_ne_zero hab
  have key (c : RatFun G) (hc : c ∈ L) :
      CongrMod L (yVar G a - yVar G b) (1 - c / yVar G a) (1 - c / yVar G b) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [div_eq_mul_inv]
      exact sub_mem (one_mem _) (mul_mem hc (hy' a))
    · rw [div_eq_mul_inv]
      exact sub_mem (one_mem _) (mul_mem hc (hy' b))
    · have e : (1 - c / yVar G a - (1 - c / yVar G b)) / (yVar G a - yVar G b) =
          c * (yVar G a)⁻¹ * (yVar G b)⁻¹ := by
        field_simp
        ring
      rw [e]
      exact mul_mem (mul_mem hc (hy' a)) (hy' b)
  refine ((CongrMod.prod _ fun q ↦ ?_).mul (CongrMod.prod _ fun r ↦ ?_)).mul
    (CongrMod.prod _ fun q ↦ ?_)
  · split_ifs
    · exact key _ (hy q)
    · exact .refl (one_mem _)
  · split_ifs
    · exact key _ (L.algebraMap_mem _)
    · exact .refl (one_mem _)
  · split_ifs with hq
    · obtain ⟨hl, hqa, hqb⟩ := hq
      have h1 := one_sub_div_inv_mem hy hqa.symm (h a (Or.inl rfl) q hl hqa hqb)
      have h2 := one_sub_div_inv_mem hy hqb.symm (h b (Or.inr rfl) q hl hqa hqb)
      refine ⟨h1, h2, ?_⟩
      have hq0 := yVar_ne_zero G q
      have h3 := yVar_sub_ne_zero hqa
      have h4 := yVar_sub_ne_zero hqb
      have e : ((1 - yVar G a / yVar G q)⁻¹ - (1 - yVar G b / yVar G q)⁻¹) /
          (yVar G a - yVar G b) =
          (yVar G q)⁻¹ * (1 - yVar G a / yVar G q)⁻¹ * (1 - yVar G b / yVar G q)⁻¹ := by
        rw [one_sub_div hq0, one_sub_div hq0]
        field_simp
        ring
      rw [e]
      exact mul_mem (mul_mem (hy' q) h1) h2
    · exact .refl (one_mem _)

/-- The two poles at a root wall cancel in `u_a + u_b`. -/
theorem uRat_add_mem_root (a b : Strand G) (hab : a ≠ b) (hl : a.1 = b.1) :
    uRat G a + uRat G b ∈ (Wall.root a b hab hl).localRing := by
  set H := Wall.root a b hab hl with hH
  have hreg := congrMod_regPart H.yVar_mem H.yVar_inv_mem hab fun p hp q hq hqa hqb ↦ by
    have hpq : p ≠ q := by
      rintro rfl
      exact hp.elim hqa hqb
    have hqp : q.1 = p.1 := by
      rcases hp with rfl | rfl
      · exact hq
      · exact hq.trans hl
    refine H.inv_mem hqp hpq (fun h1 ↦ ?_) (fun h1 ↦ ?_)
    · exact hqb (yVar_sub_eq hpq h1).2.symm
    · rw [hH, Wall.eqn, neg_sub] at h1
      exact hqa (yVar_sub_eq hpq h1).2.symm
  obtain ⟨hA, hB, hD⟩ := hreg
  have hx (s : Strand G) : (xVar G s)⁻¹ ∈ H.localRing := H.gens_mem (Or.inl ⟨s, Or.inr rfl⟩)
  have hg : (xVar G a / xVar G b - 1) / (yVar G a / yVar G b - 1) ∈ H.localRing :=
    H.gens_mem (Or.inr rfl)
  have hya := yVar_ne_zero G a
  have hyb := yVar_ne_zero G b
  have hxa := xVar_ne_zero G a
  have hxb := xVar_ne_zero G b
  have hδ := yVar_sub_ne_zero hab
  rw [uRat_left hab hl, uRat_right hab hl]
  generalize regPart a b (yVar G a) = A at *
  generalize regPart a b (yVar G b) = B at *
  have e : (xVar G a)⁻¹ * (A / (1 - yVar G a / yVar G b)) +
      (xVar G b)⁻¹ * (B / (1 - yVar G b / yVar G a)) =
      (xVar G b)⁻¹ * B - yVar G b * (xVar G b)⁻¹ * ((A - B) / (yVar G a - yVar G b)) +
        A * (xVar G a)⁻¹ * ((xVar G a / xVar G b - 1) / (yVar G a / yVar G b - 1)) := by
    rw [one_sub_div hyb, one_sub_div hya, div_sub_one hyb, div_sub_one hxb,
      ← neg_sub (yVar G a) (yVar G b)]
    field_simp
    ring
  rw [e]
  exact add_mem (sub_mem (mul_mem (hx b) hB) (mul_mem (mul_mem (H.yVar_mem b) (hx b)) hD))
    (mul_mem (mul_mem hA (hx a)) hg)

/-- The potential is regular at a root wall. -/
theorem superW_mem_root (a b : Strand G) (hab : a ≠ b) (hl : a.1 = b.1) :
    superW G ∈ (Wall.root a b hab hl).localRing := by
  classical
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩
  rw [superW, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ hb,
    ← add_assoc]
  refine add_mem (uRat_add_mem_root a b hab hl) (sum_mem fun s hs ↦ ?_)
  obtain ⟨hsb, hsa, -⟩ : s ≠ b ∧ s ≠ a ∧ True := by simpa using hs
  refine uRat_mem (Wall.yVar_mem _) (Wall.yVar_inv_mem _) s
    (Wall.gens_mem _ (Or.inl ⟨s, Or.inr rfl⟩)) fun q hq hsq ↦ ?_
  refine Wall.inv_mem _ hq hsq (fun h1 ↦ ?_) (fun h1 ↦ ?_)
  · exact hsa (yVar_sub_eq hsq h1).1.symm
  · rw [Wall.eqn, neg_sub] at h1
    exact hsb (yVar_sub_eq hsq h1).1.symm

variable (G) in
/-- The potential `W = ∑ u_p` of Theorem 1.2 is a regular function on `M^×(Γ, d)`, for every framed
quiver: it lies in the ring `coulombRing G`. -/
theorem superW_mem : superW G ∈ coulombRing G := by
  refine ⟨⟨?_, superW_mem_openRing⟩, ?_⟩
  · refine (Algebra.mem_iInf).2 fun σ ↦ ?_
    exact weylAct_superW σ
  · refine (Algebra.mem_iInf).2 fun H ↦ ?_
    rcases H with ⟨a, b, hab, hl⟩ | ⟨t, h, e⟩
    · exact superW_mem_root a b hab hl
    · exact sum_mem fun p _ ↦ uRat_mem_matter t h e p

/-- The potential for one vertex with `d = 2` and no red points: the function `r_{[-1, 0]}` of
Example 3.4. Each summand has a pole at `y_1 = y_2`, and by `superW_mem` the sum has none. -/
theorem superW_oneVertex_two (p q : Strand (oneVertex 2)) (hpq : p ≠ q) :
    superW (oneVertex 2) =
      (xVar _ p)⁻¹ / (1 - yVar _ p / yVar _ q) + (xVar _ q)⁻¹ / (1 - yVar _ q / yVar _ p) := by
  classical
  have hu : (Finset.univ : Finset (Strand (oneVertex 2))) = {p, q} := by
    symm
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair hpq]
    exact (Fintype.card_sigma (α := fun _ : Fin 1 ↦ Fin 2)).symm
  have hl (a b : Strand (oneVertex 2)) : a.1 = b.1 := Subsingleton.elim (α := Fin 1) _ _
  have harr (a b : Strand (oneVertex 2)) : ¬ (oneVertex 2).arr a.1 b.1 := fun h ↦ h
  have hred (a : Strand (oneVertex 2)) : redProd (oneVertex 2) a = 1 :=
    Finset.prod_eq_one fun r _ ↦ Empty.elim r
  have hmat (a : Strand (oneVertex 2)) : matterProd (oneVertex 2) a = 1 :=
    Finset.prod_eq_one fun b _ ↦ ite_eq_right (harr b a)
  rw [superW, hu, Finset.sum_pair hpq]
  simp only [uRat_eq, hred, hmat, rootProd, hu, Finset.prod_pair hpq]
  simp [hl p q, hpq, hpq.symm, div_eq_mul_inv]

end Coulomb

end
