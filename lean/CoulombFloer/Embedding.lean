/-
Copyright (c) 2026 Will Cook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Cook
-/
module

public import CoulombFloer.Statement
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.Tactic

/-!
# The embedding of the KLRW category

Theorem 1.7 of the paper says that the cylindrical KLRW category embeds in the Fukaya category of
`M^×(Γ, d)`, and that a configuration `c` goes to the Lagrangian `T_c`. This file derives the
embedding from the main theorem in the form `Coulomb.MainTheoremFor`: there is a full and faithful
linear functor from the KLRW category to every linear category whose morphisms and products are
computed by the weighted counts of triangles (`Coulomb.IsWrappedModel`) with the signs of the main
theorem.

The argument is formal. Two wrapped models for the same signs have the same cochains, the same
continuation maps and the same products of cochains, so their morphisms correspond to each other:
two morphisms correspond if one cochain on a regular pair represents both.

## Main definitions

* `Coulomb.cochainMul`: the product of Floer cochains on a triple of Lagrangians.
* `Coulomb.Matches`: two morphisms of two models are represented by one cochain.
* `Coulomb.IsWrappedModel.homEquiv`: the linear bijection between the morphisms of two models.
* `Coulomb.IsWrappedModel.embedding`: the functor from the KLRW category to a wrapped model.
* `Coulomb.RootSign.IsRealized`: with these signs the KLRW category is a wrapped model.

## Main statements

* `Coulomb.Cochain.eval_eq_of_step`: a continuation map does not change the morphism that a cochain
  represents.
* `Coulomb.IsWrappedModel.homEquiv_comp`, `Coulomb.IsWrappedModel.homEquiv_id`,
  `Coulomb.IsWrappedModel.homEquiv_inter`: the bijection respects composition and identities, and it
  sends the class of a generator to the class of the same generator.
* `Coulomb.exists_embedding`: if the KLRW category is a wrapped model, it embeds in every other one.
* `Coulomb.MainTheoremFor.embeds`, `Coulomb.mainTheorem_embeds`: the embedding of Theorem 1.7,
  derived from the main theorem.
* `Coulomb.IsWrappedModel.eqvGen_zero`: a category without nonzero morphisms is a wrapped model only
  if continuation maps relate every cochain to zero.
-/

@[expose] public noncomputable section

open CategoryTheory Set
open scoped Real

namespace Coulomb

variable {G : FramedQuiver} {stop : ℝ} {R : Type} [CommRing R] {η ħ : R}
  {ε : RootSign G stop} {c c' c₁ c₂ c₃ : Config G}

section Product

variable {L₁ : Wrapped stop c₁} {L₂ : Wrapped stop c₂} {L₃ : Wrapped stop c₃}

/-- A diagram that occurs in a product of intersection points is the output of a triangle. -/
theorem nonempty_of_muCoeff_ne_zero {D₁₂ D₂₃ D₁₃ : WDiag G}
    (h : muCoeff η ħ ε L₁ L₂ L₃ D₁₂ D₂₃ D₁₃ ≠ 0) :
    (Triangles L₁ L₂ L₃ D₁₂ D₂₃ D₁₃).Nonempty := by
  obtain ⟨T, hT, -⟩ := exists_ne_zero_of_finsum_mem_ne_zero h
  exact ⟨T, hT⟩

variable (η ħ ε L₁ L₂ L₃) in
open Classical in
/-- The product `μ₂(D₂₃, D₁₂)` of two intersection points as a cochain. If infinitely many diagrams
occur in the product, which does not happen for a regular triple in a wrapped model, the value is
`0`. -/
def muCochain (D₁₂ D₂₃ : WDiag G) : WDiag G →₀ R :=
  if h : (Function.support (muCoeff η ħ ε L₁ L₂ L₃ D₁₂ D₂₃)).Finite then
    Finsupp.ofSupportFinite _ h else 0

variable (η ħ ε L₁ L₂ L₃) in
/-- The product of Floer cochains on a triple of Lagrangians, the bilinear extension of the products
of intersection points (Section 5.4 and Section 8). -/
def cochainMul (a b : WDiag G →₀ R) : WDiag G →₀ R :=
  a.sum fun D r ↦ b.sum fun E s ↦ (r * s) • muCochain η ħ ε L₁ L₂ L₃ D E

theorem cochainMul_single_left (D : WDiag G) (b : WDiag G →₀ R) :
    cochainMul η ħ ε L₁ L₂ L₃ (Finsupp.single D 1) b =
      b.sum fun E s ↦ s • muCochain η ħ ε L₁ L₂ L₃ D E := by
  simp [cochainMul, Finsupp.sum_single_index]

theorem cochainMul_single_right (a : WDiag G →₀ R) (E : WDiag G) :
    cochainMul η ħ ε L₁ L₂ L₃ a (Finsupp.single E 1) =
      a.sum fun D r ↦ r • muCochain η ħ ε L₁ L₂ L₃ D E := by
  simp [cochainMul, Finsupp.sum_single_index]

end Product

universe v u v' u'

variable {𝓔 : Type u'} [Category.{v'} 𝓔] [Preadditive 𝓔] [Linear R 𝓔]
  {𝓕 : Type u} [Category.{v} 𝓕] [Preadditive 𝓕] [Linear R 𝓕]
  {S : Config G → 𝓔} {T : Config G → 𝓕}
  {Φ : ∀ {c c' : Config G}, Wrapped stop c → Wrapped stop c' → WDiag G → (S c ⟶ S c')}
  {ι : ∀ {c c' : Config G}, Wrapped stop c → Wrapped stop c' → WDiag G → (T c ⟶ T c')}

section Model

variable {L₁ : Wrapped stop c₁} {L₂ : Wrapped stop c₂} {L₃ : Wrapped stop c₃}

/-- For a regular triple in a wrapped model only finitely many diagrams occur in a product. -/
theorem IsWrappedModel.finite_support (h : IsWrappedModel η ħ ε T ι)
    (hL : RegularTriple L₁ L₂ L₃) {D₁₂ D₂₃ : WDiag G} (h₁₂ : IsGenerator L₁ L₂ D₁₂)
    (h₂₃ : IsGenerator L₂ L₃ D₂₃) :
    (Function.support (muCoeff η ħ ε L₁ L₂ L₃ D₁₂ D₂₃)).Finite := by
  refine ((h.mul L₁ L₂ L₃ hL D₁₂ D₂₃ h₁₂ h₂₃).1.image Prod.fst).subset fun D hD ↦ ?_
  obtain ⟨A, hA, -⟩ := exists_ne_zero_of_finsum_mem_ne_zero hD
  exact ⟨(D, A), hA, rfl⟩

theorem IsWrappedModel.muCochain_apply (h : IsWrappedModel η ħ ε T ι)
    (hL : RegularTriple L₁ L₂ L₃) {D₁₂ D₂₃ : WDiag G} (h₁₂ : IsGenerator L₁ L₂ D₁₂)
    (h₂₃ : IsGenerator L₂ L₃ D₂₃) (E : WDiag G) :
    muCochain η ħ ε L₁ L₂ L₃ D₁₂ D₂₃ E = muCoeff η ħ ε L₁ L₂ L₃ D₁₂ D₂₃ E := by
  rw [muCochain, dite_eq_left (h.finite_support hL h₁₂ h₂₃)]
  rfl

theorem IsWrappedModel.muCochain_mem (h : IsWrappedModel η ħ ε T ι)
    (hL : RegularTriple L₁ L₂ L₃) {D₁₂ D₂₃ : WDiag G} (h₁₂ : IsGenerator L₁ L₂ D₁₂)
    (h₂₃ : IsGenerator L₂ L₃ D₂₃) :
    muCochain η ħ ε L₁ L₂ L₃ D₁₂ D₂₃ ∈ Finsupp.supported R R {D | IsGenerator L₁ L₃ D} := by
  refine (Finsupp.mem_supported R _).2 fun E hE ↦ ?_
  rw [Finset.mem_coe, Finsupp.mem_support_iff, h.muCochain_apply hL h₁₂ h₂₃] at hE
  exact (h.mul L₁ L₂ L₃ hL D₁₂ D₂₃ h₁₂ h₂₃).2.1 E (nonempty_of_muCoeff_ne_zero hE)

/-- In a wrapped model the product of cochains is again a combination of generators. -/
theorem IsWrappedModel.cochainMul_mem (h : IsWrappedModel η ħ ε T ι)
    (hL : RegularTriple L₁ L₂ L₃) {a b : WDiag G →₀ R}
    (ha : ∀ D ∈ a.support, IsGenerator L₁ L₂ D) (hb : ∀ D ∈ b.support, IsGenerator L₂ L₃ D) :
    ∀ D ∈ (cochainMul η ħ ε L₁ L₂ L₃ a b).support, IsGenerator L₁ L₃ D := by
  have : cochainMul η ħ ε L₁ L₂ L₃ a b ∈ Finsupp.supported R R {D | IsGenerator L₁ L₃ D} :=
    Submodule.sum_mem _ fun D hD ↦ Submodule.sum_mem _ fun E hE ↦
      Submodule.smul_mem _ _ (h.muCochain_mem hL (ha D hD) (hb E hE))
  exact fun D hD ↦ (Finsupp.mem_supported R _).1 this hD

/-- In a wrapped model the cochain `μ₂(D₂₃, D₁₂)` represents the composite of the classes of the two
intersection points. -/
theorem IsWrappedModel.comp_inter (h : IsWrappedModel η ħ ε T ι)
    (hL : RegularTriple L₁ L₂ L₃) {D₁₂ D₂₃ : WDiag G} (h₁₂ : IsGenerator L₁ L₂ D₁₂)
    (h₂₃ : IsGenerator L₂ L₃ D₂₃) :
    ι L₁ L₂ D₁₂ ≫ ι L₂ L₃ D₂₃ =
      Finsupp.linearCombination R (ι L₁ L₃) (muCochain η ħ ε L₁ L₂ L₃ D₁₂ D₂₃) := by
  rw [(h.mul L₁ L₂ L₃ hL D₁₂ D₂₃ h₁₂ h₂₃).2.2, Finsupp.linearCombination_apply, Finsupp.sum,
    finsum_eq_sum_of_support_subset]
  · exact Finset.sum_congr rfl fun E _ ↦ by rw [h.muCochain_apply hL h₁₂ h₂₃]
  · intro E hE
    rw [Finset.mem_coe, Finsupp.mem_support_iff, h.muCochain_apply hL h₁₂ h₂₃]
    exact fun h0 ↦ hE (by simp [h0])

/-- In a wrapped model the product of cochains on a regular triple represents the composite. -/
theorem IsWrappedModel.comp_eval (h : IsWrappedModel η ħ ε T ι) (hL : RegularTriple L₁ L₂ L₃)
    {a b : WDiag G →₀ R} (ha : ∀ D ∈ a.support, IsGenerator L₁ L₂ D)
    (hb : ∀ D ∈ b.support, IsGenerator L₂ L₃ D) :
    Finsupp.linearCombination R (ι L₁ L₂) a ≫ Finsupp.linearCombination R (ι L₂ L₃) b =
      Finsupp.linearCombination R (ι L₁ L₃) (cochainMul η ħ ε L₁ L₂ L₃ a b) := by
  simp only [cochainMul, Finsupp.sum, map_sum, map_smul]
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum,
    Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun D hD ↦ ?_
  rw [Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun E hE ↦ ?_
  rw [Linear.smul_comp, Linear.comp_smul, smul_smul, h.comp_inter hL (ha D hD) (hb E hE)]

/-- **Continuation maps do not change the class of a cochain.** In a wrapped model two cochains that
are related by one continuation map represent the same morphism, since the continuation element is
the identity (Corollary 7.3). -/
theorem Cochain.eval_eq_of_step (h : IsWrappedModel η ħ ε T ι) {x y : Cochain R stop c c'}
    (hs : ContStep η ħ ε x y) : x.eval ι = y.eval ι := by
  obtain ⟨K, K', w, hw⟩ := y
  cases hs with
  | left hs hL h₁ hv =>
    obtain ⟨L, L', a, ha⟩ := x
    dsimp only at hs hL h₁ hv
    subst hs
    have key : w = cochainMul η ħ ε K L K' (Finsupp.single WDiag.one 1) a := by
      ext E
      rw [cochainMul_single_left, hv, Finsupp.sum_apply]
      exact Finset.sum_congr rfl fun D hD ↦ by
        simp [h.muCochain_apply hL h₁ (ha D hD)]
    have := h.comp_eval hL (a := Finsupp.single WDiag.one 1) (b := a)
      (fun D hD ↦ by
        rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hD)]; exact h₁) ha
    rw [← key, Finsupp.linearCombination_single, one_smul, h.unit K L hL.pair₁₂ h₁,
      Category.id_comp] at this
    exact this
  | right hf hL h₁ hv =>
    obtain ⟨L, L', a, ha⟩ := x
    dsimp only at hf hL h₁ hv
    subst hf
    have key : w = cochainMul η ħ ε K L' K' a (Finsupp.single WDiag.one 1) := by
      ext E
      rw [cochainMul_single_right, hv, Finsupp.sum_apply]
      exact Finset.sum_congr rfl fun D hD ↦ by
        simp [h.muCochain_apply hL (ha D hD) h₁]
    have := h.comp_eval hL (a := a) (b := Finsupp.single WDiag.one 1) ha
      (fun D hD ↦ by
        rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hD)]; exact h₁)
    rw [← key, Finsupp.linearCombination_single, one_smul, h.unit L' K' hL.pair₂₃ h₁,
      Category.comp_id] at this
    exact this

/-- Cochains that are related by a chain of continuation maps and their inverses represent the same
morphism. This is the converse of `IsWrappedModel.detect`. -/
theorem Cochain.eval_eq_of_eqvGen (h : IsWrappedModel η ħ ε T ι) {x y : Cochain R stop c c'}
    (hs : Relation.EqvGen (ContStep η ħ ε) x y) : x.eval ι = y.eval ι := by
  induction hs with
  | rel _ _ h' => exact Cochain.eval_eq_of_step h h'
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- A morphism in the span of the classes of generators is represented by a cochain. -/
theorem exists_cochain_of_mem_span {L : Wrapped stop c} {L' : Wrapped stop c'} {f : T c ⟶ T c'}
    (hf : f ∈ Submodule.span R (ι L L' '' {D | IsGenerator L L' D})) :
    ∃ a : WDiag G →₀ R, (∀ D ∈ a.support, IsGenerator L L' D) ∧
      Finsupp.linearCombination R (ι L L') a = f := by
  obtain ⟨a, ha, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination R).1 hf
  exact ⟨a, fun D hD ↦ (Finsupp.mem_supported R a).1 ha hD, rfl⟩

/-- In a wrapped model finitely many morphisms are represented by cochains on one regular pair. -/
theorem IsWrappedModel.exists_pair (h : IsWrappedModel η ħ ε T ι) (s : Finset (T c ⟶ T c')) :
    ∃ (L : Wrapped stop c) (L' : Wrapped stop c'), RegularPair L L' ∧
      ∀ f ∈ s, ∃ a : WDiag G →₀ R, (∀ D ∈ a.support, IsGenerator L L' D) ∧
        Finsupp.linearCombination R (ι L L') a = f := by
  obtain ⟨L₁, L₂, _, hL, hs, -⟩ := h.exists_rep c c' c' s ∅
  exact ⟨L₁, L₂, hL.pair₁₂, fun f hf ↦ exists_cochain_of_mem_span (hs f hf)⟩

end Model

section Matches

variable (R) in
/-- The morphisms `f` and `g` of two categories with classes of intersection points are represented
by one cochain on a regular pair. -/
def Matches
    (Φ : ∀ {c c' : Config G}, Wrapped stop c → Wrapped stop c' → WDiag G → (S c ⟶ S c'))
    (ι : ∀ {c c' : Config G}, Wrapped stop c → Wrapped stop c' → WDiag G → (T c ⟶ T c'))
    {c c' : Config G} (f : S c ⟶ S c') (g : T c ⟶ T c') : Prop :=
  ∃ x : Cochain R stop c c', RegularPair x.fst x.snd ∧ x.eval Φ = f ∧ x.eval ι = g

theorem Matches.symm {f : S c ⟶ S c'} {g : T c ⟶ T c'} (h : Matches R Φ ι f g) :
    Matches R ι Φ g f := by
  obtain ⟨x, hx, hf, hg⟩ := h
  exact ⟨x, hx, hg, hf⟩

theorem Matches.of_inter {L : Wrapped stop c} {L' : Wrapped stop c'} (hL : RegularPair L L')
    {D : WDiag G} (hD : IsGenerator L L' D) : Matches R Φ ι (Φ L L' D) (ι L L' D) := by
  refine ⟨⟨L, L', Finsupp.single D 1, fun E hE ↦ ?_⟩, hL, ?_, ?_⟩
  · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hE)]
    exact hD
  · simp [Cochain.eval]
  · simp [Cochain.eval]

theorem IsWrappedModel.exists_matches (hΦ : IsWrappedModel η ħ ε S Φ) (f : S c ⟶ S c') :
    ∃ g : T c ⟶ T c', Matches R Φ ι f g := by
  obtain ⟨L, L', hL, h⟩ := hΦ.exists_pair {f}
  obtain ⟨a, ha, hf⟩ := h f (Finset.mem_singleton_self f)
  exact ⟨_, ⟨L, L', a, ha⟩, hL, hf, rfl⟩

/-- A morphism of one wrapped model matches at most one morphism of another, because the
continuation maps are the same in both. -/
theorem Matches.unique (hΦ : IsWrappedModel η ħ ε S Φ) (hι : IsWrappedModel η ħ ε T ι)
    {f : S c ⟶ S c'} {g g' : T c ⟶ T c'} (h : Matches R Φ ι f g) (h' : Matches R Φ ι f g') :
    g = g' := by
  obtain ⟨x, hx, hf, rfl⟩ := h
  obtain ⟨y, hy, hf', rfl⟩ := h'
  exact Cochain.eval_eq_of_eqvGen hι (hΦ.detect x y hx hy (hf.trans hf'.symm))

theorem Matches.add (hΦ : IsWrappedModel η ħ ε S Φ) (hι : IsWrappedModel η ħ ε T ι)
    {f f' : S c ⟶ S c'} {g g' : T c ⟶ T c'} (h : Matches R Φ ι f g) (h' : Matches R Φ ι f' g') :
    Matches R Φ ι (f + f') (g + g') := by
  classical
  obtain ⟨L, L', hL, hs⟩ := hΦ.exists_pair {f, f'}
  obtain ⟨a, ha, hf⟩ := hs f (by simp)
  obtain ⟨b, hb, hf'⟩ := hs f' (by simp)
  have e := h.unique hΦ hι ⟨⟨L, L', a, ha⟩, hL, hf, rfl⟩
  have e' := h'.unique hΦ hι ⟨⟨L, L', b, hb⟩, hL, hf', rfl⟩
  refine ⟨⟨L, L', a + b, fun D hD ↦ ?_⟩, hL, ?_, ?_⟩
  · exact (Finset.mem_union.1 (Finsupp.support_add hD)).elim (ha D) (hb D)
  · rw [← hf, ← hf']
    exact map_add _ _ _
  · rw [e, e']
    exact map_add _ _ _

theorem Matches.smul (r : R) {f : S c ⟶ S c'} {g : T c ⟶ T c'} (h : Matches R Φ ι f g) :
    Matches R Φ ι (r • f) (r • g) := by
  obtain ⟨⟨L, L', a, ha⟩, hL, rfl, rfl⟩ := h
  exact ⟨⟨L, L', r • a, fun D hD ↦ ha D (Finsupp.support_smul hD)⟩, hL, map_smul _ _ _,
    map_smul _ _ _⟩

/-- Composites match, because the products of cochains are the same counts of triangles in both
models. -/
theorem Matches.comp (hΦ : IsWrappedModel η ħ ε S Φ) (hι : IsWrappedModel η ħ ε T ι)
    {f : S c₁ ⟶ S c₂} {f' : S c₂ ⟶ S c₃} {g : T c₁ ⟶ T c₂} {g' : T c₂ ⟶ T c₃}
    (h : Matches R Φ ι f g) (h' : Matches R Φ ι f' g') :
    Matches R Φ ι (f ≫ f') (g ≫ g') := by
  obtain ⟨L₁, L₂, L₃, hL, hs, hs'⟩ := hΦ.exists_rep c₁ c₂ c₃ {f} {f'}
  obtain ⟨a, ha, hf⟩ := exists_cochain_of_mem_span (hs f (Finset.mem_singleton_self f))
  obtain ⟨b, hb, hf'⟩ := exists_cochain_of_mem_span (hs' f' (Finset.mem_singleton_self f'))
  have e := h.unique hΦ hι ⟨⟨L₁, L₂, a, ha⟩, hL.pair₁₂, hf, rfl⟩
  have e' := h'.unique hΦ hι ⟨⟨L₂, L₃, b, hb⟩, hL.pair₂₃, hf', rfl⟩
  refine ⟨⟨L₁, L₃, cochainMul η ħ ε L₁ L₂ L₃ a b, hΦ.cochainMul_mem hL ha hb⟩, hL.pair₁₃, ?_, ?_⟩
  · rw [← hf, ← hf']
    exact (hΦ.comp_eval hL ha hb).symm
  · rw [e, e']
    exact (hι.comp_eval hL ha hb).symm

/-- **Two wrapped models with the same signs have the same morphisms.** The bijection sends the
morphism that a cochain represents in the first model to the morphism that it represents in the
second. -/
def IsWrappedModel.homEquiv (hΦ : IsWrappedModel η ħ ε S Φ) (hι : IsWrappedModel η ħ ε T ι)
    (c c' : Config G) : (S c ⟶ S c') ≃ₗ[R] (T c ⟶ T c') where
  toFun f := (hΦ.exists_matches (ι := ι) f).choose
  invFun g := (hι.exists_matches (ι := Φ) g).choose
  map_add' f f' := (hΦ.exists_matches (f + f')).choose_spec.unique hΦ hι
    ((hΦ.exists_matches f).choose_spec.add hΦ hι (hΦ.exists_matches f').choose_spec)
  map_smul' r f := (hΦ.exists_matches (r • f)).choose_spec.unique hΦ hι
    ((hΦ.exists_matches f).choose_spec.smul r)
  left_inv f := (hι.exists_matches _).choose_spec.unique hι hΦ
    (hΦ.exists_matches f).choose_spec.symm
  right_inv g := (hΦ.exists_matches _).choose_spec.unique hΦ hι
    (hι.exists_matches g).choose_spec.symm

variable (hΦ : IsWrappedModel η ħ ε S Φ) (hι : IsWrappedModel η ħ ε T ι)

theorem IsWrappedModel.matches_homEquiv (f : S c ⟶ S c') :
    Matches R Φ ι f (hΦ.homEquiv hι c c' f) :=
  (hΦ.exists_matches (ι := ι) f).choose_spec

/-- The bijection between the morphisms of two models sends the class of a generator of a regular
pair to the class of the same generator. -/
theorem IsWrappedModel.homEquiv_inter {L : Wrapped stop c} {L' : Wrapped stop c'}
    (hL : RegularPair L L') {D : WDiag G} (hD : IsGenerator L L' D) :
    hΦ.homEquiv hι c c' (Φ L L' D) = ι L L' D :=
  (hΦ.matches_homEquiv hι _).unique hΦ hι (.of_inter hL hD)

theorem IsWrappedModel.homEquiv_comp (f : S c₁ ⟶ S c₂) (f' : S c₂ ⟶ S c₃) :
    hΦ.homEquiv hι c₁ c₃ (f ≫ f') = hΦ.homEquiv hι c₁ c₂ f ≫ hΦ.homEquiv hι c₂ c₃ f' :=
  (hΦ.matches_homEquiv hι _).unique hΦ hι
    ((hΦ.matches_homEquiv hι f).comp hΦ hι (hΦ.matches_homEquiv hι f'))

theorem IsWrappedModel.homEquiv_id (c : Config G) :
    hΦ.homEquiv hι c c (𝟙 (S c)) = 𝟙 (T c) := by
  obtain ⟨f, hf⟩ := (hΦ.homEquiv hι c c).surjective (𝟙 (T c))
  have := hΦ.homEquiv_comp hι (𝟙 (S c)) f
  rwa [Category.id_comp, hf, Category.comp_id, eq_comm] at this

end Matches

section ZeroCategory

/-- The zero cochain on the pair of Lagrangians of `x`. -/
def Cochain.zeroOn (x : Cochain R stop c c') : Cochain R stop c c' :=
  ⟨x.fst, x.snd, 0, by simp⟩

/-- What `IsWrappedModel.detect` excludes: if a category without nonzero morphisms between the `T c`
is a wrapped model, then continuation maps relate every cochain on a regular pair to the zero
cochain. -/
theorem IsWrappedModel.eqvGen_zero [∀ c c', Subsingleton (T c ⟶ T c')]
    (h : IsWrappedModel η ħ ε T ι) (x : Cochain R stop c c') (hx : RegularPair x.fst x.snd) :
    Relation.EqvGen (ContStep η ħ ε) x x.zeroOn :=
  h.detect x x.zeroOn hx hx (Subsingleton.elim _ _)

/-- If one wrapped model has no nonzero morphisms between its objects, then no wrapped model with
the same signs has any. -/
theorem IsWrappedModel.subsingleton_hom [∀ c c', Subsingleton (T c ⟶ T c')]
    (hΦ : IsWrappedModel η ħ ε S Φ) (hι : IsWrappedModel η ħ ε T ι) (c c' : Config G) :
    Subsingleton (S c ⟶ S c') :=
  (hΦ.homEquiv hι c c').toEquiv.subsingleton

end ZeroCategory

section Embedding

/-- The configuration that is an object of the KLRW category. -/
def klrwConfig (X : KLRW R η ħ G) : Config G := X.as

theorem klrwObj_klrwConfig (X : KLRW R η ħ G) : klrwObj R η ħ (klrwConfig X) = X := rfl

variable {Ψ : ∀ {c c' : Config G}, Wrapped stop c → Wrapped stop c' → WDiag G →
    (klrwObj R η ħ c ⟶ klrwObj R η ħ c')}
  (hΨ : IsWrappedModel η ħ ε (klrwObj R η ħ) Ψ) (hι : IsWrappedModel η ħ ε T ι)

/-- The functor from the KLRW category to a wrapped model `T`, if the KLRW category is a wrapped
model for the same signs. It sends `c` to `T c`. -/
def IsWrappedModel.embedding : KLRW R η ħ G ⥤ 𝓕 where
  obj X := T (klrwConfig X)
  map {X Y} f := hΨ.homEquiv hι (klrwConfig X) (klrwConfig Y) f
  map_id X := hΨ.homEquiv_id hι (klrwConfig X)
  map_comp f g := hΨ.homEquiv_comp hι f g

theorem IsWrappedModel.embedding_obj (c : Config G) :
    (hΨ.embedding hι).obj (klrwObj R η ħ c) = T c := rfl

/-- The embedding sends the class of a generator of a regular pair in the KLRW category to the class
of the same generator in the wrapped model. -/
theorem IsWrappedModel.embedding_map_inter {L : Wrapped stop c} {L' : Wrapped stop c'}
    (hL : RegularPair L L') {D : WDiag G} (hD : IsGenerator L L' D) :
    (hΨ.embedding hι).map (Ψ L L' D) = ι L L' D :=
  hΨ.homEquiv_inter hι hL hD

instance IsWrappedModel.embedding_additive : (hΨ.embedding hι).Additive where
  map_add {X Y f g} := map_add (hΨ.homEquiv hι (klrwConfig X) (klrwConfig Y)) f g

instance IsWrappedModel.embedding_linear : (hΨ.embedding hι).Linear R where
  map_smul {X Y} f r := map_smul (hΨ.homEquiv hι (klrwConfig X) (klrwConfig Y)) r f

instance IsWrappedModel.embedding_full : (hΨ.embedding hι).Full where
  map_surjective {X Y} := (hΨ.homEquiv hι (klrwConfig X) (klrwConfig Y)).surjective

instance IsWrappedModel.embedding_faithful : (hΨ.embedding hι).Faithful where
  map_injective {X Y} _ _ h := (hΨ.homEquiv hι (klrwConfig X) (klrwConfig Y)).injective h

include hΨ hι in
/-- If the KLRW category is a wrapped model, there is a full and faithful linear functor from it to
every wrapped model with the same signs, and `c` goes to `T c`. -/
theorem exists_embedding :
    ∃ F : KLRW R η ħ G ⥤ 𝓕, F.Additive ∧ F.Linear R ∧ F.Full ∧ F.Faithful ∧
      ∀ c, F.obj (klrwObj R η ħ c) = T c :=
  ⟨hΨ.embedding hι, inferInstance, inferInstance, inferInstance, inferInstance, fun _ ↦ rfl⟩

end Embedding

/-- With the signs `ε` the KLRW category is a wrapped model: for some classes `Φ L L' D` of the
intersection points its composition is given by the weighted counts of triangles, in which the
triangles that meet the root divisor have the signs `ε`. This is clause (1) of
`Coulomb.MainTheoremFor`. -/
def RootSign.IsRealized (η ħ : R) (ε : RootSign G stop) : Prop :=
  ∃ Φ : ∀ {c c' : Config G}, Wrapped stop c → Wrapped stop c' → WDiag G →
      (klrwObj R η ħ c ⟶ klrwObj R η ħ c'),
    IsWrappedModel η ħ ε (klrwObj R η ħ) Φ

/-- **The embedding, derived from the main theorem** (Theorem 1.7). There are signs `ε` with which
the KLRW category is a wrapped model. For every linear category `𝓕` in which objects `T c` form a
wrapped model with the same signs, there is a full and faithful linear functor from the KLRW
category to `𝓕` that sends `c` to `T c`. The hypothesis `h` is the main theorem for the given data,
which is not proved here. -/
theorem MainTheoremFor.embeds (h : MainTheoremFor R η ħ G stop) :
    ∃ ε : RootSign G stop, ε.IsRealized η ħ ∧
      ∀ (𝓕 : Type u) [Category.{v} 𝓕] [Preadditive 𝓕] [Linear R 𝓕] (T : Config G → 𝓕)
        (ι : ∀ {c c' : Config G}, Wrapped stop c → Wrapped stop c' → WDiag G → (T c ⟶ T c')),
        IsWrappedModel η ħ ε T ι →
          ∃ F : KLRW R η ħ G ⥤ 𝓕, F.Additive ∧ F.Linear R ∧ F.Full ∧ F.Faithful ∧
            ∀ c, F.obj (klrwObj R η ħ c) = T c := by
  obtain ⟨ε, Φ, hΦ, -, -⟩ := h
  exact ⟨ε, ⟨Φ, hΦ⟩, fun 𝓕 _ _ _ T ι hι ↦ exists_embedding hΦ hι⟩

/-- **The embedding of Theorem 1.7** over `ℂ[η, ħ]`, derived from `MainTheorem`, which is a
hypothesis and is not proved here. The signs `ε` are signs with which the KLRW category is a wrapped
model. If the partially wrapped Fukaya category of `(M^×(Γ, d), W)` stands in the place of `𝓕`, this
is the sentence of the paper. That this category satisfies `IsWrappedModel` for these signs is not a
statement of this development. -/
theorem mainTheorem_embeds (h : MainTheorem) (G : FramedQuiver)
    (hG : Algebra.Smooth ℂ (coulombRing G)) (stop : ℝ) (hs : stop ∈ Ioo 0 (2 * π)) :
    ∃ ε : RootSign G stop,
      ε.IsRealized (R := Coef ℂ) (MvPolynomial.X 0) (MvPolynomial.X 1) ∧
      ∀ (𝓕 : Type u) [Category.{v} 𝓕] [Preadditive 𝓕] [Linear (Coef ℂ) 𝓕] (T : Config G → 𝓕)
        (ι : ∀ {c c' : Config G}, Wrapped stop c → Wrapped stop c' → WDiag G → (T c ⟶ T c')),
        IsWrappedModel (R := Coef ℂ) (MvPolynomial.X 0) (MvPolynomial.X 1) ε T ι →
          ∃ F : KLRW (Coef ℂ) (MvPolynomial.X 0) (MvPolynomial.X 1) G ⥤ 𝓕,
            F.Additive ∧ F.Linear (Coef ℂ) ∧ F.Full ∧ F.Faithful ∧
            ∀ c, F.obj (klrwObj (Coef ℂ) (MvPolynomial.X 0) (MvPolynomial.X 1) c) = T c :=
  (h G hG stop hs).embeds

end Coulomb

end
