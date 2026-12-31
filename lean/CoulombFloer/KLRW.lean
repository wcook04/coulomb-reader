/-
Copyright (c) 2026 Will Cook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Cook
-/
module

public import CoulombFloer.Diagram
public import Mathlib.CategoryTheory.Quotient.Linear
public import Mathlib.CategoryTheory.Quotient.Preadditive
public import Mathlib.CategoryTheory.PathCategory.Basic
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.MvPolynomial.Basic

/-!
# The cylindrical KLRW category

Section 4 of the paper: strand diagrams with dots on the cylinder, modulo the relations of Figure 1.
The category is presented by the elementary diagrams of Definition 4.6. Its morphisms are linear
combinations of chains of elementary diagrams (Definition 4.7), modulo the two-sided ideal that the
relations generate.

A composite `v ≫ w` is the diagram with `v` at the bottom and `w` at the top, which the paper writes
as `w ∘ v`. The argument on the circle increases to the left.

## Main definitions

* `Coulomb.Gen`, `Coulomb.Word`: elementary diagrams and their chains.
* `Coulomb.FreeElem`: the free linear category on the chains.
* `Coulomb.Word.IsTaut`: a chain without dots draws a given taut diagram, without a bigon.
* `Coulomb.Rel`: the relations, those of Figure 1 and the isotopies.
* `Coulomb.KLRW`: the category, with its preadditive and linear structure.
* `Coulomb.cls`: the morphism that a chain represents.
* `Coulomb.crossLT`: the crossing number filtration.
* `Coulomb.Word.Represents`: a chain draws a given weighted taut diagram, with the dots at the
  bottom.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Coulomb

variable {G : FramedQuiver}

/-- The elementary diagrams of Definition 4.6: vertical strands with one dot, or a diagram without
dots that has at most one crossing of any type. -/
inductive Gen : Config G → Config G → Type
  /-- Vertical strands, with one dot on the strand `p`. -/
  | dot (c : Config G) (p : Strand G) : Gen c c
  /-- The diagram `D`, which has at most one crossing. -/
  | move {c c' : Config G} (D : Diag G) (h : D.totalCross c c' ≤ 1) : Gen c c'

/-- The quiver of elementary diagrams. Its vertices are the configurations of black points. -/
instance configQuiver : Quiver (Config G) := ⟨Gen⟩

/-- A chain of elementary diagrams from `c` at the bottom to `c'` at the top (Definition 4.7). -/
abbrev Word (c c' : Config G) := (Paths.of (Config G)).obj c ⟶ (Paths.of (Config G)).obj c'

/-- The ring `ℂ[η, ħ]` of Section 4, and its analogue over `K`; `η` is `X 0` and `ħ` is `X 1`. -/
abbrev Coef (K : Type) [CommRing K] := MvPolynomial (Fin 2) K

/-- The chain that consists of one dot on the strand `p`. -/
def dotW (c : Config G) (p : Strand G) : Word c c := (Paths.of (Config G)).map (Gen.dot c p)

/-- The chain that consists of one elementary diagram without dots. -/
def moveW {c c' : Config G} (D : Diag G) (h : D.totalCross c c' ≤ 1) : Word c c' :=
  (Paths.of (Config G)).map (Gen.move D h)

variable (R : Type) [CommRing R]

/-- The category `FreeElem` of Definition 4.7, over `R`: the morphisms are the linear combinations
of chains of elementary diagrams, and no relation holds between the chains. -/
abbrev FreeElem (G : FramedQuiver) := Free R (Paths (Config G))

/-- A configuration as an object of `FreeElem`. -/
def fobj (c : Config G) : FreeElem R G := Free.of R ((Paths.of (Config G)).obj c)

/-- A chain as a morphism of `FreeElem`. -/
def word {c c' : Config G} (w : Word c c') : fobj R c ⟶ fobj R c' :=
  (Free.embedding R (Paths (Config G))).map w

/-- The chain `w` has no dots, it draws the diagram `D`, it has `k` crossings of any type, and no
two strands form a bigon. The last condition says that crossing numbers add up at every step, since
a bigon would be lost when the diagram is straightened. -/
inductive Word.IsTaut : ∀ {c c' : Config G}, Word c c' → Diag G → ℕ → Prop
  | nil (c : Config G) : Word.IsTaut (𝟙 ((Paths.of (Config G)).obj c)) Diag.one 0
  | cons {c c' c'' : Config G} (w : Word c c') (D E : Diag G) (k : ℕ)
      (h : E.totalCross c' c'' ≤ 1) : Word.IsTaut w D k →
      (D.comp E).totalCross c c'' = D.totalCross c c' + E.totalCross c' c'' →
      Word.IsTaut (w ≫ moveW E h) (D.comp E) (k + E.totalCross c' c'')

/-- The triples of Figure 1(d), (e): two strands `p`, `q` of label `(i)` cross each other, and a
strand `s` that starts and ends between them crosses both. Here `s` has a label adjacent to `(i)`,
or it is a red strand `[i]`. The strand `p` goes from left to right across `s` and `q`, and `q` goes
from right to left across `s`. If `s` starts on one side of both `p` and `q`, the braid relation has
no correction term, and the triple is not special. -/
def Diag.Special (D : Diag G) (c c' : Config G) : Prop :=
  ∃ p q, p ≠ q ∧ p.1 = q.1 ∧ D.CrossesRight c c' p q ∧
    ((∃ s, (G.arr s.1 p.1 ∨ G.arr p.1 s.1) ∧
        D.CrossesRight c c' p s ∧ D.CrossesRight c c' s q) ∨
     (∃ r, G.redLab r = p.1 ∧
        level (D.top c' p - G.redAng r) = level (c.ang p - G.redAng r) - 1 ∧
        level (D.top c' q - G.redAng r) = level (c.ang q - G.redAng r) + 1))

variable (η ħ : R)

/-- The KLRW relations. Each constructor gives a morphism of `FreeElem` that is set to zero. In a
composite `v ≫ w`, `v` is the lower diagram. A letter in brackets refers to Figure 1. The relations
without a letter are not drawn there, since the figure shows the nontrivial relations only. -/
inductive Rel : ∀ {c c' : Config G}, (fobj R c ⟶ fobj R c') → Prop
  /-- Isotopy, and the braid relation for the triples not in (d), (e). A diagram with at most two
  crossings is never special. -/
  | isotopy {c c' : Config G} (w w' : Word c c') (D : Diag G) (k : ℕ) (hk : k ≤ 3)
      (h : w.IsTaut D k) (h' : w'.IsTaut D k) (hs : ¬ D.Special c c') : Rel (word R w - word R w')
  /-- Dots on two strands can exchange their heights. -/
  | dot_dot (c : Config G) (p q : Strand G) :
      Rel (word R (dotW c p ≫ dotW c q) - word R (dotW c q ≫ dotW c p))
  /-- A dot on `p` moves along `p` through a diagram in which `p` crosses no strand of its own
  label. -/
  | dot_slide {c c' : Config G} (D : Diag G) (h : D.totalCross c c' ≤ 1)
      (p : Strand G)
      (hp : ∀ q, q ≠ p → q.1 = p.1 → D.cross c c' p q = 0) :
      Rel (word R (dotW c p ≫ moveW (c' := c') D h) - word R (moveW D h ≫ dotW c' (D.act p)))
  /-- (g): the dot on the strand that goes from left to right. -/
  | dot_right {c c' : Config G} (D : Diag G)
      (h : D.totalCross c c' ≤ 1) (i : Fin G.n) (α β : Fin (G.d i)) (hαβ : α ≠ β)
      (hc : D.CrossesRight c c' ⟨i, α⟩ ⟨i, β⟩)
      (h' : (D.resolve c i α β).totalCross c c' ≤ 1) :
      Rel (word R (dotW c ⟨i, α⟩ ≫ moveW (c' := c') D h)
        - word R (moveW D h ≫ dotW c' (D.act ⟨i, α⟩))
        - ħ • word R (moveW (D.resolve c i α β) h'))
  /-- (f): the dot on the strand that goes from right to left. -/
  | dot_left {c c' : Config G} (D : Diag G)
      (h : D.totalCross c c' ≤ 1) (i : Fin G.n) (α β : Fin (G.d i)) (hαβ : α ≠ β)
      (hc : D.CrossesRight c c' ⟨i, α⟩ ⟨i, β⟩)
      (h' : (D.resolve c i α β).totalCross c c' ≤ 1) :
      Rel (word R (moveW (c := c) D h ≫ dotW c' (D.act ⟨i, β⟩))
        - word R (dotW c ⟨i, β⟩ ≫ moveW D h)
        - ħ • word R (moveW (D.resolve c i α β) h'))
  /-- (a): a bigon between two strands of equal label is zero. -/
  | bigon_same {c c' c'' : Config G} (D E : Diag G)
      (h : D.totalCross c c' ≤ 1) (h' : E.totalCross c' c'' ≤ 1)
      (p q : Strand G) (hpq : p ≠ q) (hl : p.1 = q.1)
      (hD : D.cross c c' p q = 1) (h0 : (D.comp E).totalCross c c'' = 0) :
      Rel (word R (moveW (c := c) (c' := c') D h ≫ moveW (c' := c'') E h'))
  /-- (b), with `p` at the head of the arrow. The case of the caption is included, since `p` and `q`
  may stand in either order. -/
  | bigon_adj {c c' c'' : Config G} (D E : Diag G)
      (h : D.totalCross c c' ≤ 1) (h' : E.totalCross c' c'' ≤ 1)
      (p q : Strand G) (hl : G.arr q.1 p.1)
      (hD : D.cross c c' p q = 1) (h0 : (D.comp E).totalCross c c'' = 0)
      (h'' : (D.comp E).totalCross c c'' ≤ 1) :
      Rel (word R (moveW (c := c) (c' := c') D h ≫ moveW (c' := c'') E h')
        - η • (word R (dotW c p ≫ moveW (D.comp E) h'')
          - word R (dotW c q ≫ moveW (D.comp E) h'')))
  /-- A bigon between strands of different labels without an arrow is removed. -/
  | bigon_far {c c' c'' : Config G} (D E : Diag G)
      (h : D.totalCross c c' ≤ 1) (h' : E.totalCross c' c'' ≤ 1)
      (p q : Strand G) (hpq : p.1 ≠ q.1)
      (hl : ¬ G.arr q.1 p.1) (hl' : ¬ G.arr p.1 q.1) (hD : D.cross c c' p q = 1)
      (h0 : (D.comp E).totalCross c c'' = 0)
      (h'' : (D.comp E).totalCross c c'' ≤ 1) :
      Rel (word R (moveW (c := c) (c' := c') D h ≫ moveW (c' := c'') E h')
        - word R (moveW (D.comp E) h''))
  /-- (c): a bigon between a strand `(i)` and a red strand `[i]`. -/
  | bigon_red {c c' c'' : Config G} (D E : Diag G)
      (h : D.totalCross c c' ≤ 1) (h' : E.totalCross c' c'' ≤ 1)
      (p : Strand G) (r : G.Red) (hl : G.redLab r = p.1)
      (hD : D.crossRed c c' p r = 1) (h0 : (D.comp E).totalCross c c'' = 0)
      (h'' : (D.comp E).totalCross c c'' ≤ 1) :
      Rel (word R (moveW (c := c) (c' := c') D h ≫ moveW (c' := c'') E h')
        - η • word R (dotW c p ≫ moveW (D.comp E) h''))
  /-- A bigon between a black strand and a red strand of a different label is removed. -/
  | bigon_red_far {c c' c'' : Config G} (D E : Diag G)
      (h : D.totalCross c c' ≤ 1) (h' : E.totalCross c' c'' ≤ 1)
      (p : Strand G) (r : G.Red)
      (hl : G.redLab r ≠ p.1) (hD : D.crossRed c c' p r = 1)
      (h0 : (D.comp E).totalCross c c'' = 0)
      (h'' : (D.comp E).totalCross c c'' ≤ 1) :
      Rel (word R (moveW (c := c) (c' := c') D h ≫ moveW (c' := c'') E h')
        - word R (moveW (D.comp E) h''))
  /-- (d) and the caption. The strand `(i, α)` starts on the left. In the first word it crosses the
  adjacent strand `s` first, and in the second word `(i, β)` crosses `s` first. -/
  | braid_adj {c c₁ c₂ c' : Config G} (D E : Diag G)
      (h : D.totalCross c c₁ ≤ 1) (h' : E.totalCross c c₂ ≤ 1)
      (w : Word c₁ c') (w' : Word c₂ c')
      (i : Fin G.n) (α β : Fin (G.d i)) (hαβ : α ≠ β) (s : Strand G)
      (hs : G.arr s.1 i ∨ G.arr i s.1)
      (F : Diag G) (hw : Word.IsTaut (moveW D h ≫ w) F 3)
      (hw' : Word.IsTaut (moveW E h' ≫ w') F 3) (hc : F.CrossesRight c c' ⟨i, α⟩ ⟨i, β⟩)
      (hD : D.cross c c₁ ⟨i, α⟩ s = 1) (hE : E.cross c c₂ ⟨i, β⟩ s = 1)
      (h'' : (F.resolve c i α β).totalCross c c' ≤ 1) :
      Rel (word R (moveW D h ≫ w) - word R (moveW E h' ≫ w')
        - ((if G.arr s.1 i then 1 else -1) * η * ħ) •
          word R (moveW (F.resolve c i α β) h''))
  /-- (e): the same with a red strand `[i]` in the place of `s`. -/
  | braid_red {c c₁ c₂ c' : Config G} (D E : Diag G)
      (h : D.totalCross c c₁ ≤ 1) (h' : E.totalCross c c₂ ≤ 1)
      (w : Word c₁ c') (w' : Word c₂ c')
      (i : Fin G.n) (α β : Fin (G.d i)) (hαβ : α ≠ β) (r : G.Red) (hs : G.redLab r = i)
      (F : Diag G) (hw : Word.IsTaut (moveW D h ≫ w) F 3)
      (hw' : Word.IsTaut (moveW E h' ≫ w') F 3) (hc : F.CrossesRight c c' ⟨i, α⟩ ⟨i, β⟩)
      (hD : D.crossRed c c₁ ⟨i, α⟩ r = 1) (hE : E.crossRed c c₂ ⟨i, β⟩ r = 1)
      (h'' : (F.resolve c i α β).totalCross c c' ≤ 1) :
      Rel (word R (moveW D h ≫ w) - word R (moveW E h' ≫ w')
        - (η * ħ) •
          word R (moveW (F.resolve c i α β) h''))

/-- The two-sided ideal of `FreeElem` that the relations generate. -/
def relIdeal (X Y : FreeElem R G) : Submodule R (X ⟶ Y) :=
  Submodule.span R {f | ∃ (c c' : Config G) (a : X ⟶ fobj R c)
    (ρ : fobj R c ⟶ fobj R c') (b : fobj R c' ⟶ Y), Rel R η ħ ρ ∧ f = a ≫ ρ ≫ b}

theorem comp_mem_relIdeal {X Y Z : FreeElem R G} (e : X ⟶ Y) {f : Y ⟶ Z}
    (hf : f ∈ relIdeal R η ħ Y Z) : e ≫ f ∈ relIdeal R η ħ X Z := by
  have h : relIdeal R η ħ Y Z ≤ (relIdeal R η ħ X Z).comap (Linear.leftComp R Z e) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨c, c', a, ρ, b, hρ, rfl⟩
    exact Submodule.subset_span ⟨c, c', e ≫ a, ρ, b, hρ, by simp⟩
  exact h hf

theorem mem_relIdeal_comp {X Y Z : FreeElem R G} {f : X ⟶ Y} (e : Y ⟶ Z)
    (hf : f ∈ relIdeal R η ħ X Y) : f ≫ e ∈ relIdeal R η ħ X Z := by
  have h : relIdeal R η ħ X Y ≤ (relIdeal R η ħ X Z).comap (Linear.rightComp R X e) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨c, c', a, ρ, b, hρ, rfl⟩
    exact Submodule.subset_span ⟨c, c', a, ρ, b ≫ e, hρ, by simp⟩
  exact h hf

/-- Two morphisms of `FreeElem` are identified if their difference lies in the ideal of the
relations. -/
def klrwRel (G : FramedQuiver) : HomRel (FreeElem R G) :=
  fun X Y f g ↦ f - g ∈ relIdeal R η ħ X Y

instance klrwRel_congruence : Congruence (klrwRel R η ħ G) where
  equivalence :=
    { refl := fun f ↦ by simp [klrwRel]
      symm := fun {f g} h ↦ by
        have := Submodule.neg_mem _ h
        rwa [neg_sub] at this
      trans := fun {f g k} h h' ↦ by
        have := Submodule.add_mem _ h h'
        rwa [sub_add_sub_cancel] at this }
  comp_left := fun {_ _ _} e {_ _} h ↦ by
    have := comp_mem_relIdeal R η ħ e h
    rwa [Preadditive.comp_sub] at this
  comp_right := fun {_ _ _ _ _} e h ↦ by
    have := mem_relIdeal_comp R η ħ e h
    rwa [Preadditive.sub_comp] at this

theorem klrwRel_add ⦃X Y : FreeElem R G⦄ (f₁ f₂ g₁ g₂ : X ⟶ Y) (hf : klrwRel R η ħ G f₁ f₂)
    (hg : klrwRel R η ħ G g₁ g₂) : klrwRel R η ħ G (f₁ + g₁) (f₂ + g₂) := by
  have := Submodule.add_mem _ hf hg
  rwa [sub_add_sub_comm] at this

theorem klrwRel_smul (a : R) ⦃X Y : FreeElem R G⦄ (f₁ f₂ : X ⟶ Y) (h : klrwRel R η ħ G f₁ f₂) :
    klrwRel R η ħ G (a • f₁) (a • f₂) := by
  have := Submodule.smul_mem _ a h
  rwa [smul_sub] at this

/-- The cylindrical KLRW category of Section 1 and Section 4, for the data `G` and over the ring `R`
with the parameters `η` and `ħ`. The paper takes `R = ℂ[η, ħ]`. -/
abbrev KLRW (G : FramedQuiver) := CategoryTheory.Quotient (klrwRel R η ħ G)

instance klrwPreadditive : Preadditive (KLRW R η ħ G) :=
  CategoryTheory.Quotient.preadditive _ (klrwRel_add R η ħ)

instance klrwFunctor_additive :
    (CategoryTheory.Quotient.functor (klrwRel R η ħ G)).Additive :=
  CategoryTheory.Quotient.functor_additive _ (klrwRel_add R η ħ)

instance klrwLinear : Linear R (KLRW R η ħ G) :=
  CategoryTheory.Quotient.linear R _ (klrwRel_smul R η ħ)

instance klrwFunctor_linear :
    (CategoryTheory.Quotient.functor (klrwRel R η ħ G)).Linear R :=
  CategoryTheory.Quotient.linear_functor R _ (klrwRel_smul R η ħ)

/-- A configuration as an object of the KLRW category. -/
def klrwObj (c : Config G) : KLRW R η ħ G :=
  (CategoryTheory.Quotient.functor (klrwRel R η ħ G)).obj (fobj R c)

/-- The morphism of the KLRW category that a chain of elementary diagrams represents. -/
def cls {c c' : Config G} (w : Word c c') : klrwObj R η ħ c ⟶ klrwObj R η ħ c' :=
  (CategoryTheory.Quotient.functor (klrwRel R η ħ G)).map (word R w)

/-- The chain `w` has at most `k` crossings of black strands with equal labels. -/
inductive Word.CrossLE : ∀ {c c' : Config G}, Word c c' → ℕ → Prop
  | nil (c : Config G) (k : ℕ) : Word.CrossLE (𝟙 ((Paths.of (Config G)).obj c)) k
  | dot {c c' : Config G} (w : Word c c') (p : Strand G) (k : ℕ) :
      Word.CrossLE w k → Word.CrossLE (w ≫ dotW c' p) k
  | move {c c' c'' : Config G} (w : Word c c') (E : Diag G) (h : E.totalCross c' c'' ≤ 1)
      (k : ℕ) : Word.CrossLE w k → Word.CrossLE (w ≫ moveW E h) (k + E.sameCross c' c'')

/-- The span of the diagrams with fewer than `k` crossings of equal label. This is the step `k - 1`
of the crossing number filtration in Section 4, and it is `0` for `k = 0`. -/
def crossLT (c c' : Config G) (k : ℕ) : Submodule R (klrwObj R η ħ c ⟶ klrwObj R η ħ c') :=
  Submodule.span R {f | ∃ (w : Word c c') (j : ℕ), j < k ∧ w.CrossLE j ∧ f = cls R η ħ w}

/-- The chain of dots in which the strand `p` carries `wt p` dots. -/
def dotsW (c : Config G) (wt : Strand G → ℕ) : Word c c :=
  ((Finset.univ : Finset (Strand G)).toList.flatMap fun p ↦ List.replicate (wt p) p).foldr
    (fun p w ↦ dotW c p ≫ w) (𝟙 _)

/-- The chain `w` draws the weighted taut diagram `D` of Definition 4.2, with all dots at the
bottom, as in the proof of Proposition 4.5. -/
def Word.Represents {c c' : Config G} (w : Word c c') (D : WDiag G) : Prop :=
  ∃ v : Word c c', v.IsTaut D.toDiag (D.toDiag.totalCross c c') ∧ w = dotsW c D.wt ≫ v

end Coulomb

end
