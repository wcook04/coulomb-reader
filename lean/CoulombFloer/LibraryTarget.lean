/-
Copyright (c) 2026 Will Cook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Cook
-/
module

public import CoulombFloer.Embedding
public import TauCeti.CategoryTheory.AInfinity.HomotopyCategory

/-!
# The embedding into the homotopy category of an `A∞` category

Theorem 1.7 of the paper embeds the cylindrical KLRW category in a Fukaya category. A Fukaya
category is an `A∞` category, and the embedding is a functor to its cohomology in degree `0`, where
all Floer cochains of the `T_c` lie. This file states the embedding with the `A∞` categories of Tau
Ceti, on which the library FormalCommons/symplectic-geometry rests: the target is the homotopy
category `TauCeti.AInfinityHomotopyCategory 𝒜 h𝒜` of a cohomologically unital `A∞` category `𝒜` over
`R`.

The hypothesis on `𝒜` is `Coulomb.IsWrappedModel`: in the homotopy category the classes of the
intersection points compose by the weighted counts of triangles. That the partially wrapped Fukaya
category of `(M^×(Γ, d), W)` is such an `𝒜` is not a statement of this development.

## Main statements

* `Coulomb.exists_embedding_homotopyCategory`: if the KLRW category is a wrapped model, it embeds in
  the homotopy category of every `𝒜` as above.
* `Coulomb.MainTheoremFor.embeds_homotopyCategory`,
  `Coulomb.mainTheorem_embeds_homotopyCategory`: the embedding of Theorem 1.7, derived from the main
  theorem, with closed morphisms of `𝒜` in the place of the intersection points.
-/

@[expose] public noncomputable section

open CategoryTheory Set TauCeti
open scoped Real

namespace Coulomb

universe u v

variable {G : FramedQuiver} {stop : ℝ} {R : Type} [CommRing R] {η ħ : R} {ε : RootSign G stop}

section Model

variable {C : Type u} [GradedLinearQuiver.{u, v, 0} R C] {𝒜 : AInfinityCategory R C}
  {h𝒜 : 𝒜.CohomologicallyUnital}

/-- Let the objects `T c` of a cohomologically unital `A∞` category `𝒜` form a wrapped model in its
homotopy category, with the classes `ι L L' D` of the intersection points. If the KLRW category is a
wrapped model with the classes `Ψ` for the same signs, there is a full and faithful linear functor
from it to the homotopy category of `𝒜`. It sends `c` to `T c`, and the class of an intersection
point of a regular pair to the class of the same point. -/
theorem exists_embedding_homotopyCategory
    {Ψ : ∀ {c c' : Config G}, Wrapped stop c → Wrapped stop c' → WDiag G →
      (klrwObj R η ħ c ⟶ klrwObj R η ħ c')}
    (hΨ : IsWrappedModel η ħ ε (klrwObj R η ħ) Ψ) {T : Config G → C}
    {ι : ∀ {c c' : Config G}, Wrapped stop c → Wrapped stop c' → WDiag G →
      (AInfinityHomotopyCategory.of (𝒞 := 𝒜) (h𝒞 := h𝒜) (T c) ⟶ .of (T c'))}
    (hι : IsWrappedModel η ħ ε (fun c ↦ AInfinityHomotopyCategory.of (T c)) ι) :
    ∃ F : KLRW R η ħ G ⥤ AInfinityHomotopyCategory 𝒜 h𝒜,
      F.Additive ∧ F.Linear R ∧ F.Full ∧ F.Faithful ∧
      ∃ h : ∀ c, F.obj (klrwObj R η ħ c) = .of (T c),
        ∀ {c c' : Config G} (L : Wrapped stop c) (L' : Wrapped stop c') (D : WDiag G),
          RegularPair L L' → IsGenerator L L' D →
            F.map (Ψ L L' D) = eqToHom (h c) ≫ ι L L' D ≫ eqToHom (h c').symm :=
  ⟨hΨ.embedding hι, inferInstance, inferInstance, inferInstance, inferInstance, fun _ ↦ rfl,
    fun _ _ _ hL hD ↦
      (hΨ.embedding_map_inter hι hL hD).trans <| (Category.id_comp _).symm.trans <|
        congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm⟩

end Model

/-- **The embedding of Theorem 1.7 into an `A∞` category**, for one quiver, one stop and one choice
of coefficients. The hypothesis `h` is the main theorem for these data, which is not proved here. It
gives signs with which the KLRW category is a wrapped model, and all models below have these signs.
Let `𝒜` be a cohomologically unital `A∞` category over `R` with objects `T c` and closed morphisms
`x L L' D` of degree `0`, the intersection points of `L` and `L'`, whose classes form a wrapped
model in the homotopy category. Then the KLRW category has a full and faithful linear functor to
this homotopy category that sends `c` to `T c`. -/
theorem MainTheoremFor.embeds_homotopyCategory (h : MainTheoremFor R η ħ G stop) :
    ∃ ε : RootSign G stop, ε.IsRealized η ħ ∧ ∀ (C : Type u) [GradedLinearQuiver.{u, v, 0} R C]
      (𝒜 : AInfinityCategory R C) (h𝒜 : 𝒜.CohomologicallyUnital) (T : Config G → C)
      (x : ∀ {c c' : Config G}, Wrapped stop c → Wrapped stop c' → WDiag G →
        GradedLinearQuiver.homModule (R := R) (T c) (T c'))
      (hx : ∀ {c c' : Config G} (L : Wrapped stop c) (L' : Wrapped stop c') (D : WDiag G),
        x L L' D ∈ 𝒜.homCyclesZero (T c) (T c')),
      IsWrappedModel η ħ ε (fun c ↦ AInfinityHomotopyCategory.of (𝒞 := 𝒜) (h𝒞 := h𝒜) (T c))
        (fun L L' D ↦ AInfinityHomotopyCategory.homOf (x L L' D) (hx L L' D)) →
        ∃ F : KLRW R η ħ G ⥤ AInfinityHomotopyCategory 𝒜 h𝒜,
          F.Additive ∧ F.Linear R ∧ F.Full ∧ F.Faithful ∧
          ∀ c, F.obj (klrwObj R η ħ c) = .of (T c) := by
  obtain ⟨ε, hε, H⟩ := h.embeds
  exact ⟨ε, hε, fun C _ 𝒜 h𝒜 T x hx hT ↦ H (AInfinityHomotopyCategory 𝒜 h𝒜) (fun c ↦ .of (T c))
    (fun L L' D ↦ AInfinityHomotopyCategory.homOf (x L L' D) (hx L L' D)) hT⟩

/-- **The embedding of Theorem 1.7 into an `A∞` category** over `ℂ[η, ħ]`, derived from
`MainTheorem`, which is a hypothesis and is not proved here. In the theorem of the paper `𝒜` is the
partially wrapped Fukaya category of `(M^×(Γ, d), W)`. -/
theorem mainTheorem_embeds_homotopyCategory (h : MainTheorem) (G : FramedQuiver)
    (hG : Algebra.Smooth ℂ (coulombRing G)) (stop : ℝ) (hs : stop ∈ Ioo 0 (2 * π)) :
    ∃ ε : RootSign G stop,
      ε.IsRealized (R := Coef ℂ) (MvPolynomial.X 0) (MvPolynomial.X 1) ∧
      ∀ (C : Type u) [GradedLinearQuiver.{u, v, 0} (Coef ℂ) C]
      (𝒜 : AInfinityCategory (Coef ℂ) C) (h𝒜 : 𝒜.CohomologicallyUnital) (T : Config G → C)
      (x : ∀ {c c' : Config G}, Wrapped stop c → Wrapped stop c' → WDiag G →
        GradedLinearQuiver.homModule (R := Coef ℂ) (T c) (T c'))
      (hx : ∀ {c c' : Config G} (L : Wrapped stop c) (L' : Wrapped stop c') (D : WDiag G),
        x L L' D ∈ 𝒜.homCyclesZero (T c) (T c')),
      IsWrappedModel (R := Coef ℂ) (MvPolynomial.X 0) (MvPolynomial.X 1) ε
        (fun c ↦ AInfinityHomotopyCategory.of (𝒞 := 𝒜) (h𝒞 := h𝒜) (T c))
        (fun L L' D ↦ AInfinityHomotopyCategory.homOf (x L L' D) (hx L L' D)) →
        ∃ F : KLRW (Coef ℂ) (MvPolynomial.X 0) (MvPolynomial.X 1) G ⥤
            AInfinityHomotopyCategory 𝒜 h𝒜,
          F.Additive ∧ F.Linear (Coef ℂ) ∧ F.Full ∧ F.Faithful ∧
          ∀ c, F.obj (klrwObj (Coef ℂ) (MvPolynomial.X 0) (MvPolynomial.X 1) c) = .of (T c) :=
  (h G hG stop hs).embeds_homotopyCategory

end Coulomb

end
