/-
Copyright (c) 2026 Will Cook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Cook
-/
module

public import CoulombFloer.KLRW

/-!
# The universal property of the KLRW category

A linear functor on the KLRW category is the same as a functor on the chains of elementary diagrams
(Definition 4.7) whose linear extension sends each relation of Figure 1 to zero. The target may be
any linear category, in any universes. Mathlib's `CategoryTheory.Free.lift` asks for a target in the
universes of the source, which excludes a category of modules, so the linear extension is defined
here again.

## Main definitions

* `Coulomb.linExt`: the linear extension of a functor to the free linear category.
* `Coulomb.chainEval`: the same for a functor on chains, as a linear map on morphisms.
* `Coulomb.clsFunctor`: the functor from chains to the KLRW category; on morphisms it is `cls`.
* `Coulomb.chainFunctor`: a functor on chains, from its values on the elementary diagrams.
* `Coulomb.KLRW.lift`: the linear functor on the KLRW category that extends a functor on chains.

## Main statements

* `Coulomb.cls_nil`, `Coulomb.cls_comp`: the classes of chains are compatible with composition.
* `Coulomb.crossLT_zero`: the crossing number filtration starts at zero.
* `Coulomb.functor_map_rel`: the relations hold in the KLRW category.
* `Coulomb.span_cls`: the classes of chains span the morphisms.
* `Coulomb.KLRW.lift_cls`, `Coulomb.KLRW.existsUnique_lift`: the universal property.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Coulomb

universe v₁ u₁ v u

section LinExt

variable (R : Type) [CommRing R] {C : Type u₁} [Category.{v₁} C]
  {𝓓 : Type u} [Category.{v} 𝓓] [Preadditive 𝓓] [Linear R 𝓓]

/-- An object of the free linear category as an object of `C`. -/
def unfree (X : Free R C) : C := X

/-- A morphism of the free linear category is a linear combination of morphisms of `C`. -/
theorem free_mem_span {X Y : C}
    (f : (Free.embedding R C).obj X ⟶ (Free.embedding R C).obj Y) :
    f ∈ Submodule.span R (Set.range fun f' : X ⟶ Y ↦ (Free.embedding R C).map f') := by
  have h : Submodule.span R (Set.range fun f' : X ⟶ Y ↦ Finsupp.single f' (1 : R)) = ⊤ := by
    simpa using (Finsupp.basisSingleOne (R := R) (ι := X ⟶ Y)).span_eq
  exact h.ge Submodule.mem_top

/-- The linear extension of the functor `F` on the morphisms from `X` to `Y`. -/
def linExtHom (F : C ⥤ 𝓓) (X Y : C) :
    ((Free.embedding R C).obj X ⟶ (Free.embedding R C).obj Y) →ₗ[R] (F.obj X ⟶ F.obj Y) :=
  Finsupp.linearCombination R fun f : X ⟶ Y ↦ F.map f

theorem linExtHom_embedding (F : C ⥤ 𝓓) {X Y : C} (f : X ⟶ Y) :
    linExtHom R F X Y ((Free.embedding R C).map f) = F.map f :=
  (Finsupp.linearCombination_single R (1 : R) f).trans (one_smul R _)

theorem linExtHom_comp (F : C ⥤ 𝓓) {X Y Z : C}
    (f : (Free.embedding R C).obj X ⟶ (Free.embedding R C).obj Y)
    (g : (Free.embedding R C).obj Y ⟶ (Free.embedding R C).obj Z) :
    linExtHom R F X Z (f ≫ g) = linExtHom R F X Y f ≫ linExtHom R F Y Z g := by
  induction free_mem_span R f using Submodule.span_induction with
  | zero => simp
  | add f₁ f₂ _ _ h₁ h₂ =>
    rw [Preadditive.add_comp, map_add, h₁, h₂, map_add, Preadditive.add_comp]
  | smul r f _ h => rw [Linear.smul_comp, map_smul, h, map_smul, Linear.smul_comp]
  | mem f hf =>
    obtain ⟨f, rfl⟩ := hf
    induction free_mem_span R g using Submodule.span_induction with
    | zero => rw [Limits.comp_zero, map_zero, map_zero, Limits.comp_zero]
    | add g₁ g₂ _ _ h₁ h₂ =>
      rw [Preadditive.comp_add, map_add, h₁, h₂, map_add, Preadditive.comp_add]
    | smul r g _ h => rw [Linear.comp_smul, map_smul, h, map_smul, Linear.comp_smul]
    | mem g hg =>
      obtain ⟨g, rfl⟩ := hg
      change linExtHom R F X Z ((Free.embedding R C).map f ≫ (Free.embedding R C).map g) =
        linExtHom R F X Y ((Free.embedding R C).map f) ≫
          linExtHom R F Y Z ((Free.embedding R C).map g)
      rw [← Functor.map_comp, linExtHom_embedding, linExtHom_embedding, linExtHom_embedding,
        F.map_comp]

/-- The linear extension of the functor `F` to the free linear category on `C`. -/
def linExt (F : C ⥤ 𝓓) : Free R C ⥤ 𝓓 where
  obj X := F.obj (unfree R X)
  map {X Y} f := linExtHom R F (unfree R X) (unfree R Y) f
  map_id X := (linExtHom_embedding R F (𝟙 (unfree R X))).trans (F.map_id _)
  map_comp f g := linExtHom_comp R F f g

instance linExt_additive (F : C ⥤ 𝓓) : (linExt R F).Additive where
  map_add {X Y f g} := map_add (linExtHom R F (unfree R X) (unfree R Y)) f g

instance linExt_linear (F : C ⥤ 𝓓) : (linExt R F).Linear R where
  map_smul {X Y} f r := map_smul (linExtHom R F (unfree R X) (unfree R Y)) r f

theorem linExt_embedding (F : C ⥤ 𝓓) {X Y : C} (f : X ⟶ Y) :
    (linExt R F).map ((Free.embedding R C).map f) = F.map f :=
  linExtHom_embedding R F f

end LinExt

variable {G : FramedQuiver}

section Classes

variable (R : Type) [CommRing R] (η ħ : R)

/-- The empty chain represents the identity. -/
theorem cls_nil (c : Config G) :
    cls R η ħ (𝟙 ((Paths.of (Config G)).obj c)) = 𝟙 (klrwObj R η ħ c) :=
  (congrArg _ ((Free.embedding R (Paths (Config G))).map_id _)).trans
    ((CategoryTheory.Quotient.functor (klrwRel R η ħ G)).map_id _)

/-- A chain `v` with a chain `w` on top of it represents the composite of the two classes. -/
theorem cls_comp {c c' c'' : Config G} (v : Word c c') (w : Word c' c'') :
    cls R η ħ (v ≫ w) = cls R η ħ v ≫ cls R η ħ w :=
  (congrArg _ ((Free.embedding R (Paths (Config G))).map_comp v w)).trans
    ((CategoryTheory.Quotient.functor (klrwRel R η ħ G)).map_comp _ _)

/-- No diagram has fewer than zero crossings, so the crossing number filtration starts at zero. -/
theorem crossLT_zero (c c' : Config G) : crossLT R η ħ c c' 0 = ⊥ := by
  refine Submodule.span_eq_bot.2 ?_
  rintro _ ⟨_, j, hj, _⟩
  exact absurd hj (Nat.not_lt_zero j)

/-- The functor from chains of elementary diagrams to the KLRW category. -/
def clsFunctor (G : FramedQuiver) : Paths (Config G) ⥤ KLRW R η ħ G :=
  Free.embedding R (Paths (Config G)) ⋙ CategoryTheory.Quotient.functor (klrwRel R η ħ G)

theorem clsFunctor_map {c c' : Config G} (w : Word c c') :
    (clsFunctor R η ħ G).map w = cls R η ħ w := rfl

/-- Each relation of Figure 1 holds in the KLRW category. -/
theorem functor_map_rel {c c' : Config G} {ρ : fobj R c ⟶ fobj R c'} (h : Rel R η ħ ρ) :
    (CategoryTheory.Quotient.functor (klrwRel R η ħ G)).map ρ = 0 := by
  rw [← (CategoryTheory.Quotient.functor (klrwRel R η ħ G)).map_zero]
  refine CategoryTheory.Quotient.sound _ ?_
  change ρ - 0 ∈ relIdeal R η ħ _ _
  rw [sub_zero]
  exact Submodule.subset_span ⟨c, c', 𝟙 _, ρ, 𝟙 _, h, by simp⟩

/-- The morphisms of the KLRW category are the linear combinations of classes of chains. -/
theorem span_cls (c c' : Config G) :
    Submodule.span R (Set.range fun w : Word c c' ↦ cls R η ħ w) = ⊤ := by
  refine eq_top_iff.2 fun f _ ↦ ?_
  obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor (klrwRel R η ħ G)).map_surjective f
  have h := Submodule.mem_map_of_mem
    (f := (CategoryTheory.Quotient.functor (klrwRel R η ħ G)).mapLinearMap R)
    (free_mem_span R (C := Paths (Config G)) (X := (Paths.of (Config G)).obj c)
      (Y := (Paths.of (Config G)).obj c') f)
  rw [Submodule.map_span, ← Set.range_comp] at h
  exact h

end Classes

section Chains

variable {𝓓 : Type u} [Category.{v} 𝓓]

/-- The value on one elementary diagram, from the values on dots and on diagrams without dots. -/
def genMap {obj : Config G → 𝓓} (dot : ∀ c : Config G, Strand G → (obj c ⟶ obj c))
    (move : ∀ {c c' : Config G} (D : Diag G), D.totalCross c c' ≤ 1 → (obj c ⟶ obj c')) :
    ∀ {c c' : Config G}, Gen c c' → (obj c ⟶ obj c')
  | _, _, .dot c p => dot c p
  | _, _, .move D h => move D h

/-- The functor on chains with given values on configurations, on dots and on the elementary
diagrams without dots. -/
def chainFunctor (obj : Config G → 𝓓) (dot : ∀ c : Config G, Strand G → (obj c ⟶ obj c))
    (move : ∀ {c c' : Config G} (D : Diag G), D.totalCross c c' ≤ 1 → (obj c ⟶ obj c')) :
    Paths (Config G) ⥤ 𝓓 :=
  Paths.lift
    { obj := obj
      map := fun g ↦ genMap dot move g }

variable (obj : Config G → 𝓓) (dot : ∀ c : Config G, Strand G → (obj c ⟶ obj c))
  (move : ∀ {c c' : Config G} (D : Diag G), D.totalCross c c' ≤ 1 → (obj c ⟶ obj c'))

theorem chainFunctor_dotW (c : Config G) (p : Strand G) :
    (chainFunctor obj dot move).map (dotW c p) = dot c p :=
  Category.id_comp (dot c p)

theorem chainFunctor_moveW {c c' : Config G} (D : Diag G) (h : D.totalCross c c' ≤ 1) :
    (chainFunctor obj dot move).map (moveW D h) = move D h :=
  Category.id_comp (move D h : obj c ⟶ obj c')

end Chains

section Lift

variable (R : Type) [CommRing R] (η ħ : R)
  {𝓓 : Type u} [Category.{v} 𝓓] [Preadditive 𝓓] [Linear R 𝓓]

/-- The linear extension of a functor on chains has the given value on a single chain. -/
theorem linExt_word (F : Paths (Config G) ⥤ 𝓓) {c c' : Config G} (w : Word c c') :
    (linExt R F).map (word R w) = F.map w :=
  linExt_embedding R F w

/-- The linear extension of a functor on chains, as a linear map between modules of morphisms. After
rewriting with `linExt_map`, the lemmas `map_sub`, `map_smul` and `chainEval_word` turn the
hypothesis of `KLRW.lift` into equations between morphisms of `𝓓`. -/
def chainEval (F : Paths (Config G) ⥤ 𝓓) (c c' : Config G) : (fobj R c ⟶ fobj R c') →ₗ[R]
    (F.obj ((Paths.of (Config G)).obj c) ⟶ F.obj ((Paths.of (Config G)).obj c')) :=
  linExtHom R F ((Paths.of (Config G)).obj c) ((Paths.of (Config G)).obj c')

theorem linExt_map (F : Paths (Config G) ⥤ 𝓓) {c c' : Config G} (ρ : fobj R c ⟶ fobj R c') :
    (linExt R F).map ρ = chainEval R F c c' ρ := rfl

theorem chainEval_word (F : Paths (Config G) ⥤ 𝓓) {c c' : Config G} (w : Word c c') :
    chainEval R F c c' (word R w) = F.map w :=
  linExt_embedding R F w

variable {R η ħ} in
/-- If a linear extension kills the relations, it kills the ideal that they generate. -/
theorem linExt_map_eq_zero {F : Paths (Config G) ⥤ 𝓓}
    (hF : ∀ {c c' : Config G} (ρ : fobj R c ⟶ fobj R c'), Rel R η ħ ρ → (linExt R F).map ρ = 0)
    {X Y : FreeElem R G} {f : X ⟶ Y} (hf : f ∈ relIdeal R η ħ X Y) :
    (linExt R F).map f = 0 := by
  induction hf using Submodule.span_induction with
  | zero => exact (linExt R F).map_zero _ _
  | add f g _ _ hf hg => rw [Functor.map_add, hf, hg, add_zero]
  | smul r f _ hf => rw [Functor.map_smul, hf, smul_zero]
  | mem f hf =>
    obtain ⟨c, c', a, ρ, b, hρ, rfl⟩ := hf
    rw [Functor.map_comp, Functor.map_comp, hF ρ hρ, Limits.zero_comp, Limits.comp_zero]

/-- The universal property of the KLRW category: a functor on chains whose linear extension sends
each relation of Figure 1 to zero gives a functor on the KLRW category. -/
def KLRW.lift (F : Paths (Config G) ⥤ 𝓓)
    (hF : ∀ {c c' : Config G} (ρ : fobj R c ⟶ fobj R c'), Rel R η ħ ρ → (linExt R F).map ρ = 0) :
    KLRW R η ħ G ⥤ 𝓓 :=
  CategoryTheory.Quotient.lift (klrwRel R η ħ G) (linExt R F) fun _ _ f g h ↦ by
    have := linExt_map_eq_zero hF h
    rwa [Functor.map_sub, sub_eq_zero] at this

variable (F : Paths (Config G) ⥤ 𝓓)
  (hF : ∀ {c c' : Config G} (ρ : fobj R c ⟶ fobj R c'), Rel R η ħ ρ → (linExt R F).map ρ = 0)

theorem KLRW.lift_obj (c : Config G) :
    (KLRW.lift R η ħ F hF).obj (klrwObj R η ħ c) = F.obj ((Paths.of (Config G)).obj c) := rfl

/-- The lift has the given value on the class of a chain. -/
theorem KLRW.lift_cls {c c' : Config G} (w : Word c c') :
    (KLRW.lift R η ħ F hF).map (cls R η ħ w) = F.map w :=
  linExt_word R F w

theorem KLRW.clsFunctor_comp_lift : clsFunctor R η ħ G ⋙ KLRW.lift R η ħ F hF = F :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ w ↦
    (linExt_word R F w).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

instance KLRW.lift_additive : (KLRW.lift R η ħ F hF).Additive where
  map_add {X Y f g} := by
    obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor (klrwRel R η ħ G)).map_surjective f
    obtain ⟨g, rfl⟩ := (CategoryTheory.Quotient.functor (klrwRel R η ħ G)).map_surjective g
    rw [← Functor.map_add]
    exact (linExt R F).map_add

instance KLRW.lift_linear : (KLRW.lift R η ħ F hF).Linear R where
  map_smul {X Y} f r := by
    obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor (klrwRel R η ħ G)).map_surjective f
    rw [← Functor.map_smul]
    exact (linExt R F).map_smul r f

variable {R η ħ}

/-- Two linear functors on the KLRW category are equal if they agree on the classes of chains. -/
theorem KLRW.functor_ext {Φ Ψ : KLRW R η ħ G ⥤ 𝓓} [Φ.Additive] [Φ.Linear R] [Ψ.Additive]
    [Ψ.Linear R] (h : clsFunctor R η ħ G ⋙ Φ = clsFunctor R η ħ G ⋙ Ψ) : Φ = Ψ := by
  refine CategoryTheory.Functor.ext (fun X ↦ CategoryTheory.Functor.congr_obj h X.as) ?_
  rintro ⟨c⟩ ⟨c'⟩ f
  have h₀ := CategoryTheory.Functor.congr_obj h c
  have h₁ := (CategoryTheory.Functor.congr_obj h c').symm
  have key : (Φ.mapLinearMap R : (klrwObj R η ħ c ⟶ klrwObj R η ħ c') →ₗ[R] _) =
      (Linear.leftComp R _ (eqToHom h₀)).comp
        ((Linear.rightComp R _ (eqToHom h₁)).comp (Ψ.mapLinearMap R)) :=
    LinearMap.ext_on_range (span_cls R η ħ c c') fun w ↦ CategoryTheory.Functor.congr_hom h w
  exact LinearMap.congr_fun key f

/-- A linear functor on the KLRW category sends the relations to zero, so the hypothesis of
`KLRW.lift` is necessary. -/
theorem KLRW.linExt_map_rel (Φ : KLRW R η ħ G ⥤ 𝓓) [Φ.Additive] [Φ.Linear R] {c c' : Config G}
    {ρ : fobj R c ⟶ fobj R c'} (h : Rel R η ħ ρ) :
    (linExt R (clsFunctor R η ħ G ⋙ Φ)).map ρ = 0 := by
  have key : ((linExt R (clsFunctor R η ħ G ⋙ Φ)).mapLinearMap R :
      (fobj R c ⟶ fobj R c') →ₗ[R] _) = (Φ.mapLinearMap R).comp
        ((CategoryTheory.Quotient.functor (klrwRel R η ħ G)).mapLinearMap R) :=
    LinearMap.ext_on_range (v := fun w : Word c c' ↦ word R w)
      (eq_top_iff.2 fun f _ ↦ free_mem_span R (C := Paths (Config G)) f)
      fun w ↦ linExt_word R _ w
  refine (LinearMap.congr_fun key ρ).trans ?_
  exact (congrArg Φ.map (functor_map_rel R η ħ h)).trans (Φ.map_zero _ _)

include hF in
/-- The universal property: exactly one linear functor on the KLRW category extends `F`. -/
theorem KLRW.existsUnique_lift :
    ∃! Φ : KLRW R η ħ G ⥤ 𝓓, (Φ.Additive ∧ Φ.Linear R) ∧ clsFunctor R η ħ G ⋙ Φ = F := by
  refine ⟨KLRW.lift R η ħ F hF, ⟨⟨inferInstance, inferInstance⟩,
    KLRW.clsFunctor_comp_lift R η ħ F hF⟩, ?_⟩
  rintro Φ ⟨⟨_, _⟩, h⟩
  exact KLRW.functor_ext (h.trans (KLRW.clsFunctor_comp_lift R η ħ F hF).symm)

end Lift

end Coulomb

end
