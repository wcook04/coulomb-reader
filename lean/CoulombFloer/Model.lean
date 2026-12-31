/-
Copyright (c) 2026 Will Cook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Cook
-/
module

public import CoulombFloer.Regular
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Logic.Relation

/-!
# The wrapped Floer category as a structure

The composition of the paper counts holomorphic triangles with the weight
`η^{D · H_matter} ħ^{D · H_root}` (Section 7 and Section 8), and the morphisms of the partially
wrapped Fukaya category are the colimit of Floer cochains over the wrappings of the Lagrangians
(Section 5.3 and the proof of Theorem 5.12). This file defines the weighted counts, and it says what
it means for a linear category with objects `T c` to be computed in this way.

All intersection points of `T_c^w > T_{c'}^w` have degree `0`. So the Floer cochains have no
differential, and the counts of triangles are the only structure that is needed here.

## Main definitions

* `Coulomb.matterNo`, `Coulomb.rootNo`: the intersection numbers of a disk with the divisors.
* `Coulomb.tailNo`, `Coulomb.RootSign`: the signs of the triangles.
* `Coulomb.muCoeff`: the weighted count of triangles.
* `Coulomb.WDiag.size`, `Coulomb.IsGenerator`: the intersection points that generate the Floer
  cochains, and how far the Lagrangians have to be wrapped for them.
* `Coulomb.Cochain`, `Coulomb.ContStep`: Floer cochains and continuation maps.
* `Coulomb.IsWrappedModel`: a linear category is the wrapped Floer category of the `T_c`.
-/

@[expose] public noncomputable section

open CategoryTheory Set

namespace Coulomb

variable {G : FramedQuiver} {stop : ℝ}

/-- The intersection number `D · H_matter` of Section 7, for a transverse weak disk: the number of
points of the open disk that lie on a framing or an internal matter divisor. For a weak disk with
boundary on wrapped Lagrangians there are finitely many such points, since the function `matterFn`
has no zero on the unit circle. (For an infinite set `ncard` would be `0`.) -/
def matterNo (T : DiskData G) : ℕ := {z ∈ 𝔻 | matterFn T z = 0}.ncard

/-- The intersection number `D · H_root` of Section 8, for a transverse weak disk: the number of
points of the open disk that lie on the root divisor. -/
def rootNo (T : DiskData G) : ℕ := {z ∈ 𝔻 | rootFn T z = 0}.ncard

/-- The number of points of the open disk that lie on the divisor of an arrow `(i) → (j)` and where
`u` is zero on the strand at the tail `(i)`. The sign `(-1)^tailNo` is that of the second term of
Figure 1(b), the dot on the strand at the tail. -/
def tailNo (T : DiskData G) : ℕ :=
  {z ∈ 𝔻 | ∃ i j y, G.arr i j ∧ (T.P i z).IsRoot y ∧ (T.P j z).IsRoot y ∧
    (T.Q i z).IsRoot y}.ncard

/-- A choice of signs for the disks that meet the root divisor. In Section 8.3 these signs depend on
a choice of orientations, which the paper does not fix. Here every such disk has a sign of its own,
and no relation between the signs of different disks is required. A disk that misses the root
divisor gets no free sign. -/
structure RootSign (G : FramedQuiver) (stop : ℝ) where
  /-- The sign of a disk with boundary on three given Lagrangians. -/
  val : ∀ {c₁ c₂ c₃ : Config G}, Wrapped stop c₁ → Wrapped stop c₂ → Wrapped stop c₃ →
    DiskData G → ℤˣ
  val_eq_one : ∀ {c₁ c₂ c₃ : Config G} (L₁ : Wrapped stop c₁) (L₂ : Wrapped stop c₂)
    (L₃ : Wrapped stop c₃) (T : DiskData G), rootNo T = 0 → val L₁ L₂ L₃ T = 1

variable {R : Type} [CommRing R] (η ħ : R)

/-- The coefficient of `D₁₃` in the composition `μ₂(D₂₃, D₁₂)`: every triangle `T` counts with
the weight `± η^{T · H_matter} ħ^{T · H_root}` of Section 8. It is used for regular triples. There
`IsWrappedModel.mul` asserts that the set of triangles is finite. (For an infinite support the sum
would be `0`.) -/
def muCoeff (ε : RootSign G stop) {c₁ c₂ c₃ : Config G} (L₁ : Wrapped stop c₁)
    (L₂ : Wrapped stop c₂) (L₃ : Wrapped stop c₃) (D₁₂ D₂₃ D₁₃ : WDiag G) : R :=
  ∑ᶠ T ∈ Triangles L₁ L₂ L₃ D₁₂ D₂₃ D₁₃,
    (((ε.val L₁ L₂ L₃ T : ℤ) * (-1) ^ tailNo T : ℤ) : R) * η ^ matterNo T * ħ ^ rootNo T

/-- The identity diagram with all weights `0`. The intersection point with this diagram, of two
wrapped versions of the same `T_c`, is the continuation element of Corollary 7.3. -/
def WDiag.one : WDiag G := ⟨Diag.one, 0⟩

/-- The number of dots of a weighted diagram plus the number of its crossings. No triangle has an
output of larger size than its two inputs together. On the branched cover of the disk `u` has one
zero over every matter point and one pole over every root point (Theorem 3.11). So a matter point
adds one dot and removes two crossings, and a root point removes one dot and one crossing. -/
def WDiag.size (D : WDiag G) (c c' : Config G) : ℕ :=
  (∑ p, D.wt p) + D.toDiag.totalCross c c'

/-- The intersection point `D` of `L` and `L'` is used as a generator of the Floer cochains: near
`u = 0` the Lagrangian `L` is wrapped so far relative to `L'` that for any two strands of equal
label all weights up to `D.size` occur in `ℂ*_u`. After sufficient wrapping this holds for every
diagram, so the condition does not change the limit. It is needed for two reasons.
* A triangle that meets a matter divisor has an output with more dots than its inputs. If this
  output is not an intersection point of the two Lagrangians, the count misses a term of the
  product.
* Near a branch point of the cover two strands of equal label can exchange dots. If one of them then
  has more dots than the wrapping allows, a sequence of triangles can leave every compact set
  towards `u = 0`, and the count can depend on the position of the Lagrangians. -/
structure IsGenerator {c c' : Config G} (L : Wrapped stop c) (L' : Wrapped stop c') (D : WDiag G) :
    Prop where
  inter : IsInter L L' D
  room : ∀ p q, p.1 = q.1 → ∀ᶠ r in Filter.atBot,
    L.h p r - L'.h q r < -(2 * Real.pi * D.size c c')

/-- A Floer cochain of degree `0` between a wrapped version of `T_c` and one of `T_{c'}`: a linear
combination of the intersection points that are generators, which are named by their diagrams
(Proposition 5.10). -/
structure Cochain (R : Type) [CommRing R] (stop : ℝ) (c c' : Config G) where
  /-- The wrapped version of `T_c`. -/
  fst : Wrapped stop c
  /-- The wrapped version of `T_{c'}`. -/
  snd : Wrapped stop c'
  /-- The coefficients. -/
  val : WDiag G →₀ R
  supp : ∀ D ∈ val.support, IsGenerator fst snd D

/-- The cochain `y` is the image of `x` under one continuation map: the product with the
intersection point `WDiag.one`, on the left or on the right, computed by a regular triple (Corollary
7.3 and the proof of Corollary 8.3). In `left` the first Lagrangian is wrapped further, and in
`right` the second Lagrangian is wrapped back. -/
inductive ContStep (ε : RootSign G stop) {c c' : Config G} :
    Cochain R stop c c' → Cochain R stop c c' → Prop
  /-- The first Lagrangian is replaced by a larger one. -/
  | left (x y : Cochain R stop c c') (hs : y.snd = x.snd) (h : RegularTriple y.fst x.fst x.snd)
      (h₁ : IsGenerator y.fst x.fst WDiag.one)
      (hv : ∀ E, y.val E =
        x.val.sum fun D a ↦ a * muCoeff η ħ ε y.fst x.fst x.snd WDiag.one D E) :
      ContStep ε x y
  /-- The second Lagrangian is replaced by a smaller one. -/
  | right (x y : Cochain R stop c c') (hf : y.fst = x.fst) (h : RegularTriple x.fst x.snd y.snd)
      (h₁ : IsGenerator x.snd y.snd WDiag.one)
      (hv : ∀ E, y.val E =
        x.val.sum fun D a ↦ a * muCoeff η ħ ε x.fst x.snd y.snd D WDiag.one E) :
      ContStep ε x y

universe v u

variable {𝓕 : Type u} [Category.{v} 𝓕] [Preadditive 𝓕] [Linear R 𝓕]

/-- The morphism that a cochain represents, when `ι L L' D` is the class of the intersection point
`D` of `L` and `L'`. -/
def Cochain.eval {T : Config G → 𝓕}
    (ι : ∀ {c c' : Config G}, Wrapped stop c → Wrapped stop c' → WDiag G → (T c ⟶ T c'))
    {c c' : Config G} (x : Cochain R stop c c') : T c ⟶ T c' :=
  Finsupp.linearCombination R (ι x.fst x.snd) x.val

/-- The full subcategory of `𝓕` on the objects `T c` is the wrapped Floer category of the `T_c` in
degree `0`, with the composition computed by weighted counts of holomorphic triangles. Here
`ι L L' D` is the class of the generator `D` of the cochains of `L` and `L'`; its values at other
diagrams and at pairs that are not regular are not restricted. A composite `f ≫ g` is the paper's
`g ∘ f`.

* `mul`: for a regular triple there are finitely many triangles with two given generators as inputs,
  their outputs are generators, and composition is their count (Section 5.4 and Section 8).
* `unit`: the continuation element is the identity.
* `exists_rep`: finitely many morphisms are represented by cochains on one regular triple. In
  particular regular triples exist.
* `detect`: two cochains on regular pairs that represent the same morphism are related by
  continuation maps.

The last two fields say that `Hom (T c, T c')` is the colimit of the Floer cochains over the
wrappings, as in the proof of Theorem 5.12. No field asserts a product that is not a count, and
diagrams occur only as the names of intersection points. -/
structure IsWrappedModel (ε : RootSign G stop) (T : Config G → 𝓕)
    (ι : ∀ {c c' : Config G}, Wrapped stop c → Wrapped stop c' → WDiag G → (T c ⟶ T c')) :
    Prop where
  mul : ∀ {c₁ c₂ c₃ : Config G} (L₁ : Wrapped stop c₁) (L₂ : Wrapped stop c₂)
    (L₃ : Wrapped stop c₃), RegularTriple L₁ L₂ L₃ →
    ∀ D₁₂ D₂₃, IsGenerator L₁ L₂ D₁₂ → IsGenerator L₂ L₃ D₂₃ →
      {x : WDiag G × DiskData G | x.2 ∈ Triangles L₁ L₂ L₃ D₁₂ D₂₃ x.1}.Finite ∧
      (∀ D₁₃, (Triangles L₁ L₂ L₃ D₁₂ D₂₃ D₁₃).Nonempty → IsGenerator L₁ L₃ D₁₃) ∧
      ι L₁ L₂ D₁₂ ≫ ι L₂ L₃ D₂₃ =
        ∑ᶠ D₁₃, muCoeff η ħ ε L₁ L₂ L₃ D₁₂ D₂₃ D₁₃ • ι L₁ L₃ D₁₃
  unit : ∀ {c : Config G} (L L' : Wrapped stop c), RegularPair L L' →
    IsGenerator L L' WDiag.one → ι L L' WDiag.one = 𝟙 (T c)
  exists_rep : ∀ (c₁ c₂ c₃ : Config G) (s : Finset (T c₁ ⟶ T c₂)) (s' : Finset (T c₂ ⟶ T c₃)),
    ∃ (L₁ : Wrapped stop c₁) (L₂ : Wrapped stop c₂) (L₃ : Wrapped stop c₃),
      RegularTriple L₁ L₂ L₃ ∧
      (∀ f ∈ s, f ∈ Submodule.span R (ι L₁ L₂ '' {D | IsGenerator L₁ L₂ D})) ∧
      ∀ f ∈ s', f ∈ Submodule.span R (ι L₂ L₃ '' {D | IsGenerator L₂ L₃ D})
  detect : ∀ {c c' : Config G} (x y : Cochain R stop c c'),
    RegularPair x.fst x.snd → RegularPair y.fst y.snd →
    x.eval ι = y.eval ι → Relation.EqvGen (ContStep η ħ ε) x y

end Coulomb

end
