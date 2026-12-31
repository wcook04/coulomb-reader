/-
Copyright (c) 2026 Will Cook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Cook
-/
module

public import CoulombFloer.Basis
public import CoulombFloer.Embedding
public import CoulombFloer.Generators
public import CoulombFloer.ReaderCalculus
public import CoulombFloer.ReaderEarly
public import CoulombFloer.Tests
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Cylinder triangles and the categories in Sections 5 and 7

The target categories and the classes of intersections in them are inputs. The comparison
theorem assumes a wrapped model on both sides. It does not construct a Fukaya category.
-/

@[expose] public noncomputable section

open CategoryTheory Set
open scoped Real Topology ContDiff

namespace Coulomb

universe v u

section Comparison

variable {G : FramedQuiver} {stop : ℝ} {R : Type} [CommRing R] {η ħ : R}
  {𝓕 : Type u} [Category.{v} 𝓕] [Preadditive 𝓕]

variable (R η ħ) in
/-- A full and faithful linear functor sends configurations to the specified objects and a
word representing the diagram of a generator to its intersection class. The equalities of
objects transport the source and target of the morphism. -/
def DiagramEmbedding [Linear R 𝓕] (T : Config G → 𝓕)
    (ι : ∀ {c c' : Config G}, Wrapped stop c → Wrapped stop c' → WDiag G → (T c ⟶ T c')) :
    Prop :=
  ∃ F : KLRW R η ħ G ⥤ 𝓕, F.Additive ∧ F.Linear R ∧ F.Full ∧ F.Faithful ∧
    ∃ e : ∀ c, F.obj (klrwObj R η ħ c) = T c,
      ∀ {c c' : Config G} (L : Wrapped stop c) (L' : Wrapped stop c'), RegularPair L L' →
        ∀ D, IsGenerator L L' D → ∀ w : Word c c', w.Represents D →
          F.map (cls R η ħ w) = eqToHom (e c) ≫ ι L L' D ≫ eqToHom (e c').symm

/-- If both sides compute the same wrapped model and the source sends each generator to
its uncorrected diagram, the comparison functor respects the diagram classes. -/
theorem diagramEmbedding_of_model [Linear R 𝓕] {ε : RootSign G stop} {T : Config G → 𝓕}
    {ι : ∀ {c c' : Config G}, Wrapped stop c → Wrapped stop c' → WDiag G → (T c ⟶ T c')}
    {Ψ : ∀ {c c' : Config G}, Wrapped stop c → Wrapped stop c' → WDiag G →
      (klrwObj R η ħ c ⟶ klrwObj R η ħ c')}
    (hΨ : IsWrappedModel η ħ ε (klrwObj R η ħ) Ψ) (hι : IsWrappedModel η ħ ε T ι)
    (hcls : ∀ {c c' : Config G} (L : Wrapped stop c) (L' : Wrapped stop c'), RegularPair L L' →
      ∀ D, IsGenerator L L' D → ∀ w : Word c c', w.Represents D → Ψ L L' D = cls R η ħ w) :
    DiagramEmbedding R η ħ T ι := by
  refine ⟨hΨ.embedding hι, inferInstance, inferInstance, inferInstance, inferInstance,
    fun _ ↦ rfl, ?_⟩
  intro c c' L L' hL D hD w hw
  rw [← hcls L L' hL D hD w hw]
  change _ = 𝟙 (T c) ≫ ι L L' D ≫ 𝟙 (T c')
  rw [Category.id_comp, Category.comp_id]
  exact hΨ.embedding_map_inter hι hL hD

/-- Theorem 5.12 for supplied objects and classes on the complement of all divisors.
The identification of the geometric category with this model is unproved. -/
def OpenTorusEmbedding [Linear ℂ 𝓕] (T : Config G → 𝓕)
    (ι : ∀ {c c' : Config G}, Wrapped stop c → Wrapped stop c' → WDiag G → (T c ⟶ T c')) :
    Prop := DiagramEmbedding ℂ 0 0 T ι

/-- Theorem 7.1 for supplied objects and classes on the complement of the root divisor.
The coefficient variable records intersections with matter. -/
def RootComplementEmbedding [Linear (Polynomial ℂ) 𝓕] (T : Config G → 𝓕)
    (ι : ∀ {c c' : Config G}, Wrapped stop c → Wrapped stop c' → WDiag G → (T c ⟶ T c')) :
    Prop := DiagramEmbedding (Polynomial ℂ) Polynomial.X 0 T ι

/-- On degree-zero inputs the degree of the kth operation is 2 − k. In a space
concentrated in degree zero only the binary operation can have nonzero output. -/
theorem operation_zero_of_degree {E : Type*} [AddCommGroup E] [Module ℂ E]
    (graded : ℤ → Submodule ℂ E) (h : ∀ i, i ≠ 0 → graded i = ⊥)
    {k : ℕ} (hk : k ≠ 2) {x : E} (hx : x ∈ graded (2 - k)) : x = 0 := by
  rw [h _ (by omega)] at hx
  simpa using hx

end Comparison

section Contact

variable {X : Type*} {A B : Set X} {P Q : Set (X → ℝ)}
  {L : ℝ → Set X} {a b : ℝ → X → ℝ}

/-- The allowed functions are boundary multipliers, represented by arbitrary extensions
off the boundary. On A a multiplier must stay positive. -/
def BoundaryCofinality (A : Set X) (P : Set (X → ℝ)) (L : ℝ → Set X)
    (a : ℝ → X → ℝ) : Prop :=
  ∃ φ ∈ P, (∀ x ∈ A, 0 < φ x) ∧ ∃ v : ℝ → ℝ,
    (∀ t ≥ 0, IsLeast ((fun x ↦ φ x * a t x) '' L t) (v t)) ∧ CofinalSpeed v

/-- Restrict a positive extension from A to B. This hypothesis records the extension
step for the chosen class of multipliers, for instance smooth functions. -/
def ExtendsMultiplier (A B : Set X) (P Q : Set (X → ℝ)) : Prop :=
  ∀ φ ∈ P, (∀ x ∈ A, 0 < φ x) → ∃ ψ ∈ Q, (∀ x ∈ B, 0 < ψ x) ∧ EqOn φ ψ A

/-- Extension preserves the entire function of minimum speeds when the boundary family
lies on A and the two contact forms agree along it. -/
theorem transfer_minimum_speed (he : ExtendsMultiplier A B P Q)
    (hA : ∀ t ≥ 0, L t ⊆ A) (hab : ∀ t ≥ 0, EqOn (a t) (b t) (L t))
    {φ : X → ℝ} (hφ : φ ∈ P) (hp : ∀ x ∈ A, 0 < φ x) {v : ℝ → ℝ}
    (hm : ∀ t ≥ 0, IsLeast ((fun x ↦ φ x * a t x) '' L t) (v t)) :
    ∃ ψ ∈ Q, (∀ x ∈ B, 0 < ψ x) ∧
      ∀ t ≥ 0, IsLeast ((fun x ↦ ψ x * b t x) '' L t) (v t) := by
  obtain ⟨ψ, hψ, hq, h⟩ := he φ hφ hp
  refine ⟨ψ, hψ, hq, fun t ht ↦ ?_⟩
  have h' : EqOn (fun x ↦ φ x * a t x) (fun x ↦ ψ x * b t x) (L t) :=
    fun _ hx ↦ congrArg₂ (· * ·) (h (hA t ht hx)) (hab t ht hx)
  rw [← h'.image_eq]
  exact hm t ht

/-- The criterion of Section 5.5 transfers in both directions under the common-boundary
and extension hypotheses. No assertion about the existence of an isotopy is needed. -/
theorem boundaryCofinality_iff (he : ExtendsMultiplier A B P Q)
    (he' : ExtendsMultiplier B A Q P) (hA : ∀ t ≥ 0, L t ⊆ A) (hB : ∀ t ≥ 0, L t ⊆ B)
    (hab : ∀ t ≥ 0, EqOn (a t) (b t) (L t)) :
    BoundaryCofinality A P L a ↔ BoundaryCofinality B Q L b := by
  constructor
  · rintro ⟨φ, hφ, hp, v, hm, hv⟩
    obtain ⟨ψ, hψ, hq, h⟩ := transfer_minimum_speed he hA hab hφ hp hm
    exact ⟨ψ, hψ, hq, v, h, hv⟩
  · rintro ⟨ψ, hψ, hq, v, hm, hv⟩
    obtain ⟨φ, hφ, hp, h⟩ :=
      transfer_minimum_speed he' hB (fun t ht ↦ (hab t ht).symm) hψ hq hm
    exact ⟨φ, hφ, hp, v, h, hv⟩

end Contact

section Cylinder

/-- The initial angle specifies the lift during the wrapping. The linear isotopy of
graphs from this constant angle to g fixes the same lift. -/
structure CylinderSection where
  angle : ℝ
  angle_mem : angle ∈ Ico 0 (2 * π)
  g : ℝ → ℝ
  smooth : ContDiff ℝ ∞ g
  conical : ∃ a b R, (∀ r ≤ -R, g r = a) ∧ ∀ r ≥ R, g r = b

/-- The integer is the winding of the path between the two initial rays. -/
def CylinderCorner (A B : CylinderSection) (n : ℤ) (r : ℝ) : Prop :=
  A.g r - B.g r = 2 * π * n

/-- The diagram of a positive intersection determines the logarithm of its modulus. -/
theorem cylinderCorner_unique {A B : CylinderSection} (h : PositiveCurve A.g B.g)
    {n : ℤ} {r s : ℝ} (hr : CylinderCorner A B n r) (hs : CylinderCorner A B n s) :
    r = s := by
  have ha := A.smooth.differentiable (by simp)
  have hb := B.smooth.differentiable (by simp)
  refine eq_of_zero_of_deriv_pos (f := fun x ↦ A.g x - B.g x - 2 * π * n)
    ((ha.sub hb).sub_const _) (fun x hx ↦ ?_) (sub_eq_zero.mpr hr) (sub_eq_zero.mpr hs)
  rw [deriv_sub_const, deriv_fun_sub (ha x) (hb x)]
  exact sub_pos.mpr (h x n (sub_eq_zero.mp hx))

/-- A triangle has prescribed inputs at the two listed logarithmic radii.
The output is the value at 1. -/
def CylinderTriangle (A B C : CylinderSection) (r s : ℝ) (f : ℂ → ℂ) : Prop :=
  BaseTriangle A.g B.g C.g (Complex.exp (r + A.g r * Complex.I))
    (Complex.exp (s + B.g s * Complex.I)) f

/-- Exactly one closed disk satisfies P, and its output satisfies Q.
Values of an extension outside the closed disk are irrelevant. -/
def SingleDisk {E : Type*} (P Q : (ℂ → E) → Prop) : Prop :=
  ∃ f, P f ∧ Q f ∧ ∀ f', P f' → EqOn f f' 𝔻c

/-- The two possible counts in (20). Surviving disks have the positive sign of
Remark 5.3a. The statement is about the unsigned geometric count. -/
def DiskCount {E : Type*} (P Q : (ℂ → E) → Prop) (lost : Prop) : Prop :=
  (lost → ¬ ∃ f, P f) ∧ (¬ lost → SingleDisk P Q)

/-- Lemma 5.4, in addition to injectivity proved in cylinderCorner_unique.
The output winding is the sum of the input windings. -/
def CylinderComposition : Prop :=
  ∀ A B C : CylinderSection, PositiveCurve A.g B.g → PositiveCurve B.g C.g →
    PositiveCurve A.g C.g → ∀ n m r s, CylinderCorner A B n r → CylinderCorner B C m s →
      SingleDisk (CylinderTriangle A B C r s)
        (fun f ↦ CylinderCorner A C (n + m) (Real.log ‖f 1‖))

/-- Relative to one translate of the other strand, compare the two lifted angles
at the start, the common endpoint and the end of the concatenation. -/
def DoubleCross (a b c : ℝ) : Prop :=
  ∃ n : ℤ, BigonSigns (decide (2 * π * n < a)) (decide (2 * π * n < b))
    (decide (2 * π * n < c))

/-- The straight isotopy at the radius of the red point stays in one component
of the complement of its angular translates. -/
def AvoidsPuncture (A : CylinderSection) (ρ θ : ℝ) : Prop :=
  (∀ n : ℤ, A.angle - θ ≠ 2 * π * n) ∧ SameSide (A.g ρ - θ) (A.angle - θ)

/-- Lemma 5.8. The puncture is exp(ρ + iθ), and all its possible lifts enter
the crossing test. This statement is unproved. -/
def RedComposition : Prop :=
  ∀ (A B C : CylinderSection) (ρ θ : ℝ),
    AvoidsPuncture A ρ θ → AvoidsPuncture B ρ θ → AvoidsPuncture C ρ θ →
    PositiveCurve A.g B.g → PositiveCurve B.g C.g → PositiveCurve A.g C.g →
    ∀ n m r s, CylinderCorner A B n r → CylinderCorner B C m s →
      ∀ f, CylinderTriangle A B C r s f →
        ((∃ z ∈ 𝔻c, f z = Complex.exp (ρ + θ * Complex.I)) ↔
          DoubleCross (A.angle - θ) (B.angle + 2 * π * n - θ)
            (C.angle + 2 * π * (n + m : ℤ) - θ))

/-- Removing a divisor keeps the unique disk exactly when the intersection test
is negative. -/
theorem SingleDisk.remove {E : Type*} {P Q : (ℂ → E) → Prop} {lost : Prop}
    (h : SingleDisk P Q) (hits : (ℂ → E) → Prop) (test : ∀ f, P f → (hits f ↔ lost)) :
    DiskCount (fun f ↦ P f ∧ ¬ hits f) Q lost := by
  obtain ⟨f, hf, hq, hu⟩ := h
  exact ⟨fun hl ⟨g, hg, hg'⟩ ↦ hg' ((test g hg).2 hl), fun hl ↦
    ⟨f, ⟨hf, mt (test f hf).1 hl⟩, hq, fun g hg ↦ hu g hg.1⟩⟩

/-- The punctured-cylinder product from the one-cylinder and red-point statements. -/
theorem red_disk_count (hc : CylinderComposition) (hr : RedComposition)
    {A B C : CylinderSection} {ρ θ : ℝ}
    (ha : AvoidsPuncture A ρ θ) (hb : AvoidsPuncture B ρ θ) (hd : AvoidsPuncture C ρ θ)
    (h : PositiveCurve A.g B.g) (k : PositiveCurve B.g C.g) (l : PositiveCurve A.g C.g)
    {n m : ℤ} {r s : ℝ} (hx : CylinderCorner A B n r) (hy : CylinderCorner B C m s) :
    DiskCount (fun f ↦ CylinderTriangle A B C r s f ∧
      ¬ ∃ z ∈ 𝔻c, f z = Complex.exp (ρ + θ * Complex.I))
      (fun f ↦ CylinderCorner A C (n + m) (Real.log ‖f 1‖))
      (DoubleCross (A.angle - θ) (B.angle + 2 * π * n - θ)
        (C.angle + 2 * π * (n + m : ℤ) - θ)) :=
  (hc A B C h k l n m r s hx hy).remove _ (hr A B C ρ θ ha hb hd h k l n m r s hx hy)

end Cylinder

section TwoStrands

/-- A choice of numbering for the two factors. -/
abbrev CylinderPair := Fin 2 → CylinderSection

/-- The angles are distinct and the two factors remain disjoint throughout the
straight isotopy. Quantifying over both orderings allows renumbering. -/
def DisjointPair (A : CylinderPair) : Prop :=
  ∀ i j, i ≠ j → (A i).angle ≠ (A j).angle ∧
    ∀ r, SameSide ((A i).g r - (A j).g r) ((A i).angle - (A j).angle)

/-- Positivity for ordered factors. -/
def PositivePair (A B : CylinderPair) : Prop := ∀ i, PositiveCurve (A i).g (B i).g

/-- The two lifted intersections that give one ordered intersection. -/
def PairCorner (A B : CylinderPair) (n : Fin 2 → ℤ) (r : Fin 2 → ℝ) : Prop :=
  ∀ i, CylinderCorner (A i) (B i) (n i) (r i)

/-- The two winds together determine the intersection. -/
theorem pairCorner_unique {A B : CylinderPair} (h : PositivePair A B)
    {n : Fin 2 → ℤ} {r s : Fin 2 → ℝ} (hr : PairCorner A B n r) (hs : PairCorner A B n s) :
    r = s :=
  funext fun i ↦ cylinderCorner_unique (h i) (hr i) (hs i)

/-- The two coordinates have the same domain with the same three marked points. -/
def PairTriangle (A B C : CylinderPair) (r s : Fin 2 → ℝ) (f : ℂ → Fin 2 → ℂ) : Prop :=
  ∀ i, CylinderTriangle (A i) (B i) (C i) (r i) (s i) (fun z ↦ f z i)

/-- Lemma 5.5 for the unrestricted product. -/
def ProductComposition : Prop :=
  ∀ A B : CylinderPair, PositivePair A B →
    (∀ n r s, PairCorner A B n r → PairCorner A B n s → r = s) ∧
    ∀ C, PositivePair B C → PositivePair A C →
      ∀ n m r s, PairCorner A B n r → PairCorner B C m s →
        SingleDisk (PairTriangle A B C r s)
          (fun f ↦ PairCorner A C (n + m) (fun i ↦ Real.log ‖f 1 i‖))

/-- Taking products needs no extra choice of a parametrization of the triangle. -/
theorem productComposition_of_cylinder (hc : CylinderComposition) : ProductComposition := by
  intro A B h
  refine ⟨fun _ _ _ ↦ pairCorner_unique h, ?_⟩
  intro C k l n m r s hx hy
  have H := fun i ↦ hc (A i) (B i) (C i) (h i) (k i) (l i) (n i) (m i) (r i) (s i)
    (hx i) (hy i)
  unfold SingleDisk at H
  choose f hf hq hu using H
  exact ⟨fun z i ↦ f i z, hf, hq, fun g hg z hz ↦
    funext fun i ↦ hu i (fun t ↦ g t i) (hg i) hz⟩

/-- Difference of the two angles at one end, after translating by the winding
of each incoming strand. -/
def liftedSeparation (A : CylinderPair) (n : Fin 2 → ℤ) : ℝ :=
  ((A 0).angle + 2 * π * n 0) - ((A 1).angle + 2 * π * n 1)

/-- A pair of lifted strands crosses in each input. The same relative translate
must be used at all three ends. -/
def PairBigon (A B C : CylinderPair) (n m : Fin 2 → ℤ) : Prop :=
  DoubleCross (liftedSeparation A 0) (liftedSeparation B n) (liftedSeparation C (n + m))

/-- The intersection test in Lemma 5.7. -/
def DiagonalCriterion : Prop :=
  ∀ A B C : CylinderPair, DisjointPair A → DisjointPair B → DisjointPair C →
    PositivePair A B → PositivePair B C → PositivePair A C →
    ∀ n m r s, PairCorner A B n r → PairCorner B C m s →
      ∀ f, PairTriangle A B C r s f →
        ((∃ z ∈ 𝔻c, f z 0 = f z 1) ↔ PairBigon A B C n m)

/-- Count only maps that avoid the diagonal. A surviving map has the taut output
with the prescribed winding numbers. -/
def PairProduct (A B C : CylinderPair) (n m : Fin 2 → ℤ) (r s : Fin 2 → ℝ) : Prop :=
  DiskCount (fun f ↦ PairTriangle A B C r s f ∧ ¬ ∃ z ∈ 𝔻c, f z 0 = f z 1)
    (fun f ↦ PairCorner A C (n + m) (fun i ↦ Real.log ‖f 1 i‖)) (PairBigon A B C n m)

/-- Lemma 5.6. Injectivity and the count in the ordered complement of the diagonal. -/
def PairComposition : Prop :=
  ∀ A B : CylinderPair, DisjointPair A → DisjointPair B → PositivePair A B →
    (∀ n r s, PairCorner A B n r → PairCorner A B n s → r = s) ∧
    ∀ C, DisjointPair C → PositivePair B C → PositivePair A C →
      ∀ n m r s, PairCorner A B n r → PairCorner B C m s → PairProduct A B C n m r s

/-- The product rule (20) follows from the one-cylinder count and the diagonal test. -/
theorem pairComposition_of_diagonal (hc : CylinderComposition) (hd : DiagonalCriterion) :
    PairComposition := by
  intro A B ha hb h
  obtain ⟨hi, hp⟩ := productComposition_of_cylinder hc A B h
  refine ⟨hi, ?_⟩
  intro C ht k l n m r s hx hy
  exact (hp C k l n m r s hx hy).remove _ (hd A B C ha hb ht h k l n m r s hx hy)

end TwoStrands

section Unordered

/-- In the quotient either matching of the two strands can occur. -/
def PositiveUnordered (A B : CylinderPair) : Prop :=
  ∀ i j, PositiveCurve (A i).g (B j).g

/-- Lemma 5.9 after fixing a numbering at the source. Each intersection records
the matching σ and two windings. For a second matching τ the output matching is
τ ∘ σ and the winding of strand i is n i + m (σ i). The identification of quotient
triangles with these lifted maps is a separate covering-space argument. -/
def UnorderedComposition : Prop :=
  ∀ A B : CylinderPair, DisjointPair A → DisjointPair B → PositiveUnordered A B →
    ∀ σ : Equiv.Perm (Fin 2),
      (∀ n r s, PairCorner A (B ∘ σ) n r → PairCorner A (B ∘ σ) n s → r = s) ∧
      ∀ C, DisjointPair C → PositiveUnordered B C → PositiveUnordered A C →
        ∀ (τ : Equiv.Perm (Fin 2)) n m r s, PairCorner A (B ∘ σ) n r →
          PairCorner B (C ∘ τ) m s →
          PairProduct A (B ∘ σ) (C ∘ σ.trans τ) n (m ∘ σ) r (s ∘ σ)

/-- Every choice of numbering preserves separation during the isotopy. -/
theorem DisjointPair.permute {A : CylinderPair} (h : DisjointPair A)
    (σ : Equiv.Perm (Fin 2)) : DisjointPair (A ∘ σ) :=
  fun i j hij ↦ h (σ i) (σ j) (σ.injective.ne hij)

/-- The two choices of matching reduce to ordered products. -/
theorem unorderedComposition_of_pair (hp : PairComposition) : UnorderedComposition := by
  intro A B ha hb h σ
  obtain ⟨hi, hx⟩ := hp A (B ∘ σ) ha (hb.permute σ) (fun i ↦ h i (σ i))
  refine ⟨hi, ?_⟩
  intro C hc k l τ n m r s hr hs
  exact hx (C ∘ σ.trans τ) (hc.permute (σ.trans τ))
    (fun i ↦ k (σ i) (τ (σ i))) (fun i ↦ l i (τ (σ i))) n (m ∘ σ) r (s ∘ σ)
    hr (fun i ↦ hs (σ i))

end Unordered

section Endpoints

open Filter

/-- In a product intersection, disjoint y-curves with the same label force the
matching of the factors, even before consulting the u-coordinates. -/
theorem unique_matching {G : FramedQuiver} {B : Strand G → Set ℂ}
    (hB : ∀ i j : Strand G, i.1 = j.1 → i ≠ j → Disjoint (B i) (B j))
    {y : Strand G → ℂ} {σ τ : Weyl G}
    (hσ : ∀ p, y p ∈ B (Weyl.act σ p)) (hτ : ∀ p, y p ∈ B (Weyl.act τ p)) :
    σ = τ := by
  funext i
  apply Equiv.ext
  intro j
  have e : Weyl.act σ ⟨i, j⟩ = Weyl.act τ ⟨i, j⟩ := by
    by_contra he
    exact Set.disjoint_left.mp (hB (Weyl.act σ ⟨i, j⟩) (Weyl.act τ ⟨i, j⟩) rfl he)
      (hσ ⟨i, j⟩) (hτ ⟨i, j⟩)
  exact eq_of_heq (Sigma.mk.inj e).2

/-- The phase difference divided by π lies strictly between −1 and 1. -/
theorem slope_degree {a b : ℝ} (h : a ≠ b) :
    ⌊(Real.arctan b - Real.arctan a) / π⌋ + 1 = if b < a then (0 : ℤ) else 1 := by
  have ha := Real.arctan_lt_pi_div_two a
  have hb := Real.neg_pi_div_two_lt_arctan b
  have hc := Real.arctan_lt_pi_div_two b
  have hd := Real.neg_pi_div_two_lt_arctan a
  split
  · rename_i hba
    have _he := Real.arctan_strictMono hba
    rw [← eq_sub_iff_add_eq, Int.floor_eq_iff, le_div_iff₀ Real.pi_pos,
      div_lt_iff₀ Real.pi_pos]
    norm_num
    constructor <;> linarith
  · rename_i hab
    have _he := Real.arctan_strictMono (lt_of_le_of_ne (le_of_not_gt hab) h)
    rw [← eq_sub_iff_add_eq, Int.floor_eq_iff, le_div_iff₀ Real.pi_pos,
      div_lt_iff₀ Real.pi_pos]
    norm_num
    constructor <;> linarith

/-- The deformation argument gives one nonzero scalar for two short steps and
their composite. The constant triangle makes this scalar idempotent. -/
theorem continuation_scalar {x : ℂ} (hx : x ≠ 0) (h : x = x ^ 2) : x = 1 := by
  apply mul_left_cancel₀ hx
  rw [mul_one, ← sq, ← h]

/-- The exact open interval in the range test of Proposition 5.10.
An endpoint cannot be attained at a crossing, since the ends are constant. -/
theorem curveRange_iff {f : ℝ → ℝ} (hf : Differentiable ℝ f) {a b t : ℝ}
    (ha : ∀ᶠ x in atBot, f x = a) (hb : ∀ᶠ x in atTop, f x = b)
    (h : ∀ x, f x = t → 0 < deriv f x) : (∃ x, f x = t) ↔ a < t ∧ t < b := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨u, hu, hux⟩ := (ha.and (eventually_lt_atBot x)).exists
    obtain ⟨v, hv, hxv⟩ := (hb.and (eventually_gt_atTop x)).exists
    constructor
    · have hl := neg_of_zero_of_deriv_pos (f := fun y ↦ f y - t) (hf.sub_const _)
        (fun y hy ↦ by rw [deriv_sub_const]; exact h y (sub_eq_zero.mp hy))
        (sub_eq_zero.mpr hx) hux
      linarith
    · have hr := neg_of_zero_of_deriv_pos (f := fun y ↦ t - f (-y))
        (differentiable_const _ |>.sub (hf.comp differentiable_neg))
        (fun y hy ↦ by
          rw [deriv_const_sub, deriv_comp_neg, neg_neg]
          exact h _ (sub_eq_zero.mp hy).symm)
        (a := -x) (by simp [hx]) (neg_lt_neg hxv)
      rw [neg_neg, hv] at hr
      linarith
  · rintro ⟨hl, hr⟩
    obtain ⟨u, hu⟩ := ha.exists
    obtain ⟨v, hv, huv⟩ := (hb.and (eventually_ge_atTop u)).exists
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc huv hf.continuous.continuousOn
      (show t ∈ Icc (f u) (f v) from ⟨hu.symm ▸ hl.le, hv.symm ▸ hr.le⟩)
    exact ⟨x, hx⟩

end Endpoints

section Cofinality

open Filter

variable {G : FramedQuiver} {stop : ℝ} {c c' : Config G}

/-- A sequence of positive wrappings as in Section 5.3. The monotonicities
record the directions of motion of the two ends under the positive isotopy. -/
structure CofinalWrapping (stop : ℝ) (c : Config G) where
  /-- The wrapped copy at stage `n`. -/
  L : ℕ → Wrapped stop c
  /-- A later copy is wrapped further than an earlier one. -/
  positive : ∀ m n, m < n → Positive (L n) (L m)
  /-- The angle of the curve in the base at its end `y = 0`. -/
  g₀ : Strand G → ℕ → ℝ
  /-- The angle of the curve in the base at its end `y = ∞`. -/
  g₁ : Strand G → ℕ → ℝ
  /-- The angle of the curve in the fibre at its end `u = 0`. -/
  h₀ : Strand G → ℕ → ℝ
  /-- The angle of the curve in the fibre at its end `u = ∞`. -/
  h₁ : Strand G → ℕ → ℝ
  /-- Near the ends at `0` the angles are constant. -/
  left : ∀ p n, ∀ᶠ r in atBot, (L n).g p r = g₀ p n ∧ (L n).h p r = h₀ p n
  /-- Near the ends at `∞` the angles are constant. -/
  right : ∀ p n, ∀ᶠ r in atTop, (L n).g p r = g₁ p n ∧ (L n).h p r = h₁ p n
  /-- In the base both ends turn without bound, in opposite directions. -/
  base : ∀ p, Antitone (g₀ p) ∧ Monotone (g₁ p) ∧
    Tendsto (g₀ p) atTop atBot ∧ Tendsto (g₁ p) atTop atTop
  /-- In the fibre the end at `0` turns without bound, and the end at `∞` tends to the stop. -/
  fibre : ∀ p, Antitone (h₀ p) ∧ Monotone (h₁ p) ∧
    Tendsto (h₀ p) atTop atBot ∧ Tendsto (h₁ p) atTop (𝓝 stop)

variable (S : CofinalWrapping stop c) (hs : stop ∈ Ioo 0 (2 * π))

/-- A diagram occurs exactly when its base and fibre levels are strictly
between the respective end angles on every strand. -/
theorem CofinalWrapping.range_iff (n : ℕ) (hp : Positive (S.L n) (Wrapped.straight hs c'))
    (D : WDiag G) :
    IsInter (S.L n) (Wrapped.straight hs c') D ↔
      ∀ p, c'.ang (D.act p) + 2 * π * D.wind p ∈ Ioo (S.g₀ p n) (S.g₁ p n) ∧
        -(2 * π * D.wt p) ∈ Ioo (S.h₀ p n) (S.h₁ p n) := by
  have hg (p : Strand G) := curveRange_iff ((S.L n).differentiable_g p)
    ((S.left p n).mono fun _ h ↦ h.1) ((S.right p n).mono fun _ h ↦ h.1)
    (t := c'.ang (D.act p) + 2 * π * D.wind p) (fun r hr ↦ by
      have h := hp.base p (D.act p) rfl r (D.wind p) (by
        change (S.L n).g p r - c'.ang (D.act p) = _
        linarith)
      simpa [Wrapped.straight] using h)
  have hh (p : Strand G) := curveRange_iff ((S.L n).differentiable_h p)
    ((S.left p n).mono fun _ h ↦ h.2) ((S.right p n).mono fun _ h ↦ h.2)
    (t := -(2 * π * D.wt p)) (fun r hr ↦ by
      have h := hp.fibre p (D.act p) rfl r (-(D.wt p : ℤ)) (by
        change (S.L n).h p r - 0 = _
        push_cast
        linarith)
      simpa [Wrapped.straight] using h)
  constructor
  · rintro ⟨ρ, r, h⟩ p
    exact ⟨(hg p).mp ⟨ρ p, h.base p⟩, (hh p).mp ⟨r p, by
      simpa [Wrapped.straight] using h.fibre p⟩⟩
  · intro h
    choose ρ hρ using fun p ↦ (hg p).mpr (h p).1
    choose r hr using fun p ↦ (hh p).mpr (h p).2
    exact ⟨ρ, r, hρ, fun p ↦ by simpa [Wrapped.straight] using hr p⟩

/-- The images increase and exhaust all diagrams along this very sequence.
A single stage works for all strands because their set is finite. -/
theorem CofinalWrapping.exhausts (hp : ∀ n, Positive (S.L n) (Wrapped.straight hs c'))
    (D : WDiag G) :
    (∀ m n, m ≤ n → IsInter (S.L m) (Wrapped.straight hs c') D →
      IsInter (S.L n) (Wrapped.straight hs c') D) ∧
    ∀ᶠ n in atTop, IsInter (S.L n) (Wrapped.straight hs c') D := by
  constructor
  · intro m n hmn h
    rw [S.range_iff hs m (hp m)] at h
    rw [S.range_iff hs n (hp n)]
    intro p
    obtain ⟨⟨a, b⟩, d, e⟩ := h p
    exact ⟨⟨lt_of_le_of_lt ((S.base p).1 hmn) a, lt_of_lt_of_le b ((S.base p).2.1 hmn)⟩,
      lt_of_le_of_lt ((S.fibre p).1 hmn) d, lt_of_lt_of_le e ((S.fibre p).2.1 hmn)⟩
  · simp_rw [fun n ↦ S.range_iff hs n (hp n)]
    refine eventually_all.2 fun p ↦ ?_
    have h : -(2 * π * D.wt p) < stop :=
      lt_of_le_of_lt (neg_nonpos.mpr (by positivity)) hs.1
    exact ((S.base p).2.2.1.eventually (eventually_lt_atBot _)
      |>.and ((S.base p).2.2.2.eventually (eventually_gt_atTop _))).and
      ((S.fibre p).2.2.1.eventually (eventually_lt_atBot _)
        |>.and ((S.fibre p).2.2.2.eventually (Ioi_mem_nhds h)))

end Cofinality

section ThreeCurves

/-- If the two lifts differ by at most five radians, their coincidence downstairs
is already a coincidence of these lifts. -/
theorem noTurn_of_le_five {x : ℝ} {n : ℤ} (hx : |x| ≤ 5) (h : x = 2 * π * n) :
    n = 0 := by
  have hπ := Real.pi_gt_three
  obtain ⟨hl, hr⟩ := abs_le.mp hx
  rcases lt_trichotomy n 0 with hn | hn | hn
  · have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    nlinarith
  · exact hn
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith

/-- In the middle range the value of the cutoff determines both the radius and
the slope of the graph. -/
theorem cutoff_middle {χ : ℝ → ℝ} (hm : Monotone χ)
    (hi : ∀ r, |r| ≤ 2 → χ r = r) {r : ℝ} (h : |χ r| < 2) :
    χ r = r ∧ deriv χ r = 1 := by
  obtain ⟨hl, hr⟩ := abs_lt.mp h
  have hl' : -2 < r := by
    by_contra! e
    linarith [hm e, hi (-2) (by norm_num)]
  have hr' : r < 2 := by
    by_contra! e
    linarith [hm e, hi 2 (by norm_num)]
  have he : χ =ᶠ[𝓝 r] id := by
    filter_upwards [Ioo_mem_nhds hl' hr'] with x hx
    exact hi _ (abs_lt.mpr hx).le
  exact ⟨he.eq_of_nhds, by rw [he.deriv_eq, deriv_id]⟩

/-- The three intersections of the cutoff example, including positivity for
every translate and exclusion of any other intersection. -/
theorem three_curve_crossings {χ : ℝ → ℝ} (hm : Monotone χ)
    (hi : ∀ r, |r| ≤ 2 → χ r = r) (hb : ∀ r, |χ r| ≤ 5 / 2) :
    PositiveCurve χ (fun _ ↦ 1) ∧ PositiveCurve (fun _ ↦ 1) (fun r ↦ -χ r) ∧
    PositiveCurve χ (fun r ↦ -χ r) ∧
    ∀ (r : ℝ) (n : ℤ), (χ r - 1 = 2 * π * n ↔ r = 1 ∧ n = 0) ∧
      (1 - -χ r = 2 * π * n ↔ r = -1 ∧ n = 0) ∧
      (χ r - -χ r = 2 * π * n ↔ r = 0 ∧ n = 0) := by
  have key (r : ℝ) (n : ℤ) (e : χ r - 1 = 2 * π * n ∨
      1 - -χ r = 2 * π * n ∨ χ r - -χ r = 2 * π * n) :
      n = 0 ∧ χ r = r ∧ deriv χ r = 1 := by
    obtain ⟨hl, hr⟩ := abs_le.mp (hb r)
    have hn : n = 0 := by
      rcases e with e | e | e <;> exact noTurn_of_le_five (abs_le.mpr (by constructor <;>
        linarith)) e
    subst n
    simp only [Int.cast_zero, mul_zero] at e
    exact ⟨rfl, cutoff_middle hm hi (abs_lt.mpr (by
      rcases e with e | e | e <;> constructor <;> linarith))⟩
  refine ⟨fun r n e ↦ ?_, fun r n e ↦ ?_, fun r n e ↦ ?_, fun r n ↦ ?_⟩
  · simp [(key r n (.inl e)).2.2]
  · simp [(key r n (.inr (.inl e))).2.2]
  · simp [(key r n (.inr (.inr e))).2.2]
  · refine ⟨⟨fun e ↦ ?_, ?_⟩, ⟨fun e ↦ ?_, ?_⟩, ⟨fun e ↦ ?_, ?_⟩⟩
    · obtain ⟨rfl, hr, -⟩ := key r n (.inl e)
      simp [hr] at e
      exact ⟨by linarith, rfl⟩
    · rintro ⟨rfl, rfl⟩
      simp [hi 1 (by norm_num)]
    · obtain ⟨rfl, hr, -⟩ := key r n (.inr (.inl e))
      simp [hr] at e
      exact ⟨by linarith, rfl⟩
    · rintro ⟨rfl, rfl⟩
      simp [hi (-1) (by norm_num)]
    · obtain ⟨rfl, hr, -⟩ := key r n (.inr (.inr e))
      simp [hr] at e
      exact ⟨by linarith, rfl⟩
    · rintro ⟨rfl, rfl⟩
      simp [hi 0 (by norm_num)]

/-- The precise open region bounded by the three chosen graph segments. -/
theorem three_curve_region {χ : ℝ → ℝ} (hi : ∀ r, |r| ≤ 2 → χ r = r) :
    liftedRegion χ (fun _ ↦ 1) (fun r ↦ -χ r) 1 (-1) =
      {x : ℝ × ℝ | |x.1| < x.2 ∧ x.2 < 1} := by
  ext x
  simp only [liftedRegion, mem_ofPred_eq, mem_Ioo]
  constructor
  · rintro (⟨⟨hl, hr⟩, hx, hy⟩ | ⟨⟨hl, hr⟩, -⟩)
    · rw [hi _ (by rw [abs_le]; constructor <;> linarith), ← abs_eq_max_neg] at hx
      exact ⟨hx, hy⟩
    · linarith
  · rintro ⟨hx, hy⟩
    have h := hx.trans hy
    left
    rw [hi _ (h.le.trans (by norm_num)), ← abs_eq_max_neg]
    exact ⟨abs_lt.mp h, hx, hy⟩

end ThreeCurves

section Isotopies

open Filter

/-- A wrapped version with its isotopy, in ordered logarithmic coordinates. The
graphs at each time have constant ends, avoid every excluded locus and respect the
stop by the definition of Wrapped. The two joint smoothness conditions refer to
extensions of the angle functions on the closed strip of times and radii. -/
structure WrappingIsotopy {G : FramedQuiver} {stop : ℝ} {c : Config G}
    (L : Wrapped stop c) where
  path : Icc (0 : ℝ) 1 → Wrapped stop c
  starts : ∀ p r, (path ⟨0, left_mem_Icc.mpr zero_le_one⟩).g p r = c.ang p ∧
    (path ⟨0, left_mem_Icc.mpr zero_le_one⟩).h p r = 0
  ends : path ⟨1, right_mem_Icc.mpr zero_le_one⟩ = L
  smooth : ∀ p, ∃ g h : ℝ × ℝ → ℝ,
    ContDiffOn ℝ ∞ g (Icc 0 1 ×ˢ univ) ∧ ContDiffOn ℝ ∞ h (Icc 0 1 ×ˢ univ) ∧
      ∀ (t : Icc (0 : ℝ) 1) r, g (t, r) = (path t).g p r ∧ h (t, r) = (path t).h p r
  left : ∀ s t : Icc (0 : ℝ) 1, s ≤ t → ∀ p, ∀ᶠ r in atBot,
    (path t).g p r ≤ (path s).g p r ∧ (path t).h p r ≤ (path s).h p r
  right : ∀ s t : Icc (0 : ℝ) 1, s ≤ t → ∀ p, ∀ᶠ r in atTop,
    (path s).g p r ≤ (path t).g p r ∧ (path s).h p r ≤ (path t).h p r

/-- Linear interpolation of two differences in the same open strip cannot hit
a translate of the forbidden angle. This works at a red radius or at a common
radius of two black points. -/
theorem SameSide.interpolate {x y x₀ t : ℝ} (hx : SameSide x x₀) (hy : SameSide y x₀)
    (ht : t ∈ Icc (0 : ℝ) 1) : SameSide ((1 - t) * x + t * y) x₀ := by
  rw [sameSide_iff] at hx hy ⊢
  exact convex_Ioo _ _ hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)

end Isotopies

section IntegerLevels

open Filter

/-- The positive end offset is less than one full turn. -/
theorem level_below_end {b : ℝ} (hb : b ∈ Ioo 0 (2 * π)) (k n : ℤ) :
    2 * π * k < 2 * π * n + b ↔ k ≤ n := by
  have hp : 0 < 2 * π := by positivity
  constructor
  · intro h
    by_contra! hnk
    have hk : (n : ℝ) + 1 ≤ k := by exact_mod_cast (show n + 1 ≤ k by omega)
    linarith [mul_le_mul_of_nonneg_left hk hp.le, hb.2]
  · intro h
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by exact_mod_cast h) hp.le)
      (lt_add_of_pos_right _ hb.1)

/-- The one-strand example. Subtract the initial angles first. The input
functions are the two rotations with the indicated values at the four ends.
The strict derivative hypotheses are positivity at every possible crossing. -/
theorem one_strand_range {g h : ℝ → ℝ} {N : ℕ} {b d : ℝ}
    (hb : b ∈ Ioo 0 (2 * π)) (hd : d ∈ Ioo 0 (2 * π))
    (hg : Differentiable ℝ g) (hh : Differentiable ℝ h)
    (pg : ∀ r, ∀ k : ℤ, g r = 2 * π * k → 0 < deriv g r)
    (ph : ∀ r, ∀ n : ℤ, h r = -(2 * π * n) → 0 < deriv h r)
    (gl : ∀ᶠ r in atBot, g r = -(2 * π * N + b))
    (gr : ∀ᶠ r in atTop, g r = 2 * π * N + b)
    (hl : ∀ᶠ r in atBot, h r = -(2 * π * N + d))
    (hr : ∀ᶠ r in atTop, h r = d) (k n : ℤ) :
    (∃! p : ℝ × ℝ, g p.1 = 2 * π * k ∧ h p.2 = -(2 * π * n)) ↔
      |k| ≤ N ∧ 0 ≤ n ∧ n ≤ N := by
  have eg := curveRange_iff hg gl gr (fun r ↦ pg r k)
  have eh := curveRange_iff hh hl hr (fun r ↦ ph r n)
  have kg : -(2 * π * N + b) < 2 * π * k ↔ -k ≤ (N : ℤ) := by
    rw [← level_below_end hb]
    push_cast
    constructor <;> intro e <;> linarith
  have kg' := level_below_end hb k N
  have nh : -(2 * π * N + d) < -(2 * π * n) ↔ n ≤ (N : ℤ) := by
    rw [neg_lt_neg_iff, ← level_below_end hd]
    simp
  have nh' : -(2 * π * n) < d ↔ 0 ≤ n := by
    simpa using level_below_end hd (-n) 0
  push_cast at kg'
  rw [kg, kg'] at eg
  rw [nh, nh'] at eh
  constructor
  · rintro ⟨⟨r, s⟩, ⟨hg', hh'⟩, -⟩
    have a := eg.mp ⟨r, hg'⟩
    have b' := eh.mp ⟨s, hh'⟩
    exact ⟨abs_le.mpr ⟨by omega, a.2⟩, b'.2, b'.1⟩
  · rintro ⟨hk, hn, hn'⟩
    obtain ⟨hl', hr'⟩ := abs_le.mp hk
    obtain ⟨r, her⟩ := eg.mpr ⟨by omega, hr'⟩
    obtain ⟨s, hes⟩ := eh.mpr ⟨hn', hn⟩
    refine ⟨(r, s), ⟨her, hes⟩, ?_⟩
    rintro ⟨r', s'⟩ ⟨her', hes'⟩
    exact Prod.ext
      (eq_of_zero_of_deriv_pos (hg.sub_const _) (fun t ht ↦ by
        rw [deriv_sub_const]; exact pg _ k (sub_eq_zero.mp ht))
        (sub_eq_zero.mpr her') (sub_eq_zero.mpr her))
      (eq_of_zero_of_deriv_pos (hh.sub_const _) (fun t ht ↦ by
        rw [deriv_sub_const]; exact ph _ n (sub_eq_zero.mp ht))
        (sub_eq_zero.mpr hes') (sub_eq_zero.mpr hes))

end IntegerLevels

section Divisor

/-- Actual boundary inclusion for the two sublevel sets in Lemma 5.13. The
nonnegative cutoff makes the new domain a subset of the old one, while its
vanishing keeps all old boundary points away from the indicated tube. -/
theorem divisor_boundary {X : Type*} [TopologicalSpace X] {φ : X → ℝ}
    (hφ : Continuous φ) {χ : ℝ → ℝ} (hn : ∀ t, 0 ≤ χ t) {ε : ℝ}
    (hε : 0 < ε) (hχ : ∀ t ≤ Real.log (1 / ε), χ t = 0)
    (f : X → ℂ) (C : ℝ) :
    frontier {x | φ x ≤ C} ∩ {x | ε ≤ ‖f x‖} ⊆
      frontier {x | f x ≠ 0 ∧ divisorPotential φ χ f x ≤ C} := by
  have hsub : {x | f x ≠ 0 ∧ divisorPotential φ χ f x ≤ C} ⊆ {x | φ x ≤ C} := by
    rintro x ⟨-, hx⟩
    exact le_trans (le_add_of_nonneg_right (hn _)) hx
  rintro x ⟨hx, he⟩
  have hm : φ x ≤ C := frontier_subset_iff_isClosed.mpr
    (isClosed_le hφ continuous_const) hx
  have he' : ε ≤ ‖f x‖ := he
  have hf : f x ≠ 0 := norm_pos_iff.mp (hε.trans_le he')
  have hh : x ∈ {x | f x ≠ 0 ∧ divisorPotential φ χ f x ≤ C} :=
    ⟨hf, (divisorPotential_levels φ hε hχ he' C).1.mpr hm⟩
  exact ⟨subset_closure hh, fun h ↦ hx.2 (interior_mono hsub h)⟩

/-- The potential interpolating from the chosen one on the complement to the
modified potential coming from the whole space. -/
def divisorPath {X : Type*} (ψ φ : X → ℝ) (χ : ℝ → ℝ) (f : X → ℂ) (t : ℝ) (x : X) :
    ℝ := (1 - t) * ψ x + t * divisorPotential φ χ f x

/-- In local coordinates the forms interpolate linearly. At the final time
they agree with the original form outside the tube. This does not assert
completeness of the structures or a uniform critical value bound. -/
theorem divisorPath_forms {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ φ : E → ℝ} {χ : ℝ → ℝ} {f : E → ℂ} (J : E → E → E) {x : E} (v : E)
    {ε : ℝ} (hε : 0 < ε) (hχ : ∀ r ≤ Real.log (1 / ε), χ r = 0)
    (hx : ε ≤ ‖f x‖) (hd : DifferentiableAt ℝ χ (-Real.log ‖f x‖))
    (hf : DifferentiableAt ℝ (fun y ↦ -Real.log ‖f y‖) x)
    (hψ : DifferentiableAt ℝ ψ x) (hφ : DifferentiableAt ℝ φ x) :
    (∀ t, liouvilleForm (divisorPath ψ φ χ f t) J x v =
      (1 - t) * liouvilleForm ψ J x v + t * liouvilleForm φ J x v) ∧
    liouvilleForm (divisorPath ψ φ χ f 0) J x v = liouvilleForm ψ J x v ∧
    liouvilleForm (divisorPath ψ φ χ f 1) J x v = liouvilleForm φ J x v := by
  have H : DifferentiableAt ℝ (divisorPotential φ χ f) x :=
    hφ.add (hd.comp x hf)
  have eq (t : ℝ) : liouvilleForm (divisorPath ψ φ χ f t) J x v =
      (1 - t) * liouvilleForm ψ J x v + t * liouvilleForm φ J x v := by
    rw [← divisorPotential_form J v hε hχ hx hd hf hφ]
    unfold liouvilleForm divisorPath
    rw [fderiv_fun_add (hψ.const_mul _) (H.const_mul _), fderiv_const_mul hψ,
      fderiv_const_mul H]
    simp [add_comm]
  exact ⟨eq, by simpa using eq 0, by simpa using eq 1⟩

end Divisor

section Signs

/-- Continuous slopes on the three arcs, with the earlier slope larger than the
later slope at each common endpoint. -/
def triangleSlopes : Set (Fin 3 → ℂ → ℝ) :=
  {g | ContinuousOn (g 0) (arc 0 (2 * π / 3)) ∧
    ContinuousOn (g 1) (arc (2 * π / 3) (4 * π / 3)) ∧
    ContinuousOn (g 2) (arc (4 * π / 3) (2 * π)) ∧
    g 1 (circ (2 * π / 3)) < g 0 (circ (2 * π / 3)) ∧
    g 2 (circ (4 * π / 3)) < g 1 (circ (4 * π / 3)) ∧ g 2 1 < g 0 1}

/-- The boundary conditions of the linearized triangle problem vary in a convex set. -/
theorem triangleSlopes_convex : Convex ℝ triangleSlopes := by
  intro g hg h hh a b ha hb hab
  have key {x y u v : ℝ} (hx : x < y) (hu : u < v) :
      a * x + b * u < a * y + b * v := by
    rcases ha.eq_or_lt with h₀ | ha'
    · subst a
      have hb' : 0 < b := by linarith
      simpa using mul_lt_mul_of_pos_left hu hb'
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha')
        (mul_le_mul_of_nonneg_left hu.le hb)
  obtain ⟨g₀, g₁, g₂, g₀₁, g₁₂, g₀₂⟩ := hg
  obtain ⟨h₀, h₁, h₂, h₀₁, h₁₂, h₀₂⟩ := hh
  exact ⟨(g₀.const_mul a).add (h₀.const_mul b), (g₁.const_mul a).add (h₁.const_mul b),
    (g₂.const_mul a).add (h₂.const_mul b), key g₀₁ h₀₁, key g₁₂ h₁₂, key g₀₂ h₀₂⟩

/-- Continuity of the sign is an assumption. Constructing a coherent orientation
and proving this continuity are analytic inputs, independent of convexity. -/
theorem triangleSign_constant {ε : (Fin 3 → ℂ → ℝ) → ℝ}
    (hc : ∀ g ∈ triangleSlopes, ∀ h ∈ triangleSlopes,
      ContinuousOn (fun t : ℝ ↦ ε ((1 - t) • g + t • h)) (Icc 0 1))
    (hs : ∀ g ∈ triangleSlopes, ε g ∈ ({-1, 1} : Set ℝ))
    {g h : Fin 3 → ℂ → ℝ} (hg : g ∈ triangleSlopes) (hh : h ∈ triangleSlopes) :
    ε g = ε h := by
  have key {p q : Fin 3 → ℂ → ℝ} (hp : p ∈ triangleSlopes) (hq : q ∈ triangleSlopes)
      (h₁ : ε p = -1) (h₂ : ε q = 1) : False := by
    have h₀ : (0 : ℝ) ∈ Icc (ε p) (ε q) := by rw [h₁, h₂]; constructor <;> norm_num
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc zero_le_one (hc p hp q hq)
      (show (0 : ℝ) ∈ Icc (ε ((1 - (0 : ℝ)) • p + (0 : ℝ) • q))
        (ε ((1 - (1 : ℝ)) • p + (1 : ℝ) • q)) by simpa using h₀)
    have := hs _ (triangleSlopes_convex hp hq (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _))
    norm_num [he] at this
  rcases hs g hg with hg' | hg' <;> rcases hs h hh with hh' | hh'
  · exact hg'.trans hh'.symm
  · exact (key hg hh hg' hh').elim
  · exact (key hh hg hh' hg').elim
  · exact Eq.trans (show ε g = 1 from hg') (show ε h = 1 from hh').symm

end Signs

/-- Example 1.7b, extended to opposite windings. At ħ = 0 each cancelled
pair of red crossings adds one dot and one factor of the variable η.
The formula concerns diagram coefficients, independently of disk counts. -/
theorem hbarZeroCoeff_oppositeTurns (c d e : Config oneRed) (D E F : WDiag oneRed)
    (p : Strand oneRed) (k l : ℕ) (hk : D.wind p = k) (hl : E.wind p = -(l : ℤ)) :
    hbarZeroCoeff c d e D E F =
      if F.wind p = (k : ℤ) - l ∧ F.wt p = D.wt p + E.wt p + min k l
      then Polynomial.X ^ min k l else 0 := by
  classical
  have hs (q : Strand oneRed) : q = p := strand_eq_of_one (G := oneRed) rfl (fun _ ↦ rfl) q p
  have ha : D.toDiag.act p = p := hs _
  have pairs :
      ((D.wind p).natAbs + (E.wind p).natAbs - (D.wind p + E.wind p).natAbs) / 2 =
        min k l := by
    rw [hk, hl]
    omega
  have hm : matterBigons c d e D E = min k l := by
    have hu : (Finset.univ : Finset (Strand oneRed)) = {p} :=
      Finset.ext fun q ↦ by rw [Finset.mem_singleton, hs q]; simp
    have hr : (Finset.univ : Finset oneRed.Red) = {()} :=
      Finset.ext fun r ↦ by cases r; simp
    have hlabel : oneRed.redLab () = p.1 := Subsingleton.elim (α := Fin 1) _ _
    simp only [matterBigons, hu, hr, Finset.sum_singleton, ite_eq_left hlabel,
      ite_eq_right (oneRed.irrefl p.1), add_zero, bigonRed, oneRed_crossRed]
    change ((D.wind p).natAbs + (E.wind (D.toDiag.act p)).natAbs -
      (D.wind p + E.wind (D.toDiag.act p)).natAbs) / 2 = min k l
    rw [ha, pairs]
  have hw : F.toDiag = D.toDiag.comp E.toDiag ↔ F.wind p = (k : ℤ) - l := by
    have hc : (D.toDiag.comp E.toDiag).wind p = (k : ℤ) - l := by
      change D.wind p + E.wind (D.toDiag.act p) = _
      rw [ha, hk, hl, sub_eq_add_neg]
    constructor
    · intro h
      rw [h, hc]
    · intro h
      apply Diag.ext
      · funext i
        apply Equiv.ext
        intro j
        exact Subsingleton.elim (α := Fin 1) _ _
      · funext q
        rw [hs q, h, hc]
  have hall (P : Strand oneRed → Prop) : (∀ q, P q) ↔ P p :=
    ⟨fun h ↦ h p, fun h q ↦ by rw [hs q]; exact h⟩
  rw [hbarZeroCoeff, hm, stage2Coeff_oneRed]
  simp only [hw, hall, ha, pairs]
  by_cases h : F.wind p = (k : ℤ) - l ∧ F.wt p = D.wt p + E.wt p + min k l <;> simp [h]

section OneStrandStages

open Filter

variable {G : FramedQuiver} {stop : ℝ} {c : Config G} {S : CofinalWrapping stop c}
  {hs : stop ∈ Ioo 0 (2 * π)} {N : ℕ}

/-- The end angles from the two cutoff functions of Section 5.3 at a positive
integer stage. Only the end values and positive order against the original rays
are needed. The functions between the ends need not have a prescribed form. -/
def CofinalWrapping.StandardStage (S : CofinalWrapping stop c) (hs : stop ∈ Ioo 0 (2 * π))
    (p : Strand G) (N : ℕ) : Prop :=
  Positive (S.L N) (Wrapped.straight hs c) ∧
    ∃ b e : ℝ, b ∈ Ioo 0 (2 * π) ∧ e ∈ Ioo 0 stop ∧
      S.g₀ p N = c.ang p - (2 * π * N + b) ∧ S.g₁ p N = c.ang p + (2 * π * N + b) ∧
      S.h₀ p N = -(2 * π * N + e) ∧ S.h₁ p N = e

private theorem stage_level {b : ℝ} (hb : b ∈ Ioo 0 (2 * π)) (k : ℤ) (N : ℕ) :
    2 * π * k < 2 * π * N + b ↔ k ≤ (N : ℤ) := by
  constructor
  · intro h
    by_contra! h'
    have h₁ : (N : ℝ) + 1 ≤ k := by exact_mod_cast (show (N : ℤ) + 1 ≤ k by omega)
    linarith only [h, hb.2, mul_le_mul_of_nonneg_left h₁ Real.two_pi_pos.le]
  · intro h
    have h₁ : (k : ℝ) ≤ N := by exact_mod_cast h
    linarith only [hb.1, mul_le_mul_of_nonneg_left h₁ Real.two_pi_pos.le]

private theorem stage_dots {e : ℝ} (he : e ∈ Ioo 0 (2 * π)) (n N : ℕ) :
    -(2 * π * N + e) < -(2 * π * n) ↔ n ≤ N := by
  simpa only [neg_lt_neg_iff, Int.cast_natCast, Int.ofNat_le] using stage_level he n N

/-- Against the straight rays, the base admits both signs of winding and the
fibre admits just the clockwise turns. Each admissible diagram has unique
log radii by `isInter_unique`. -/
theorem CofinalWrapping.inter_oneStrand (hn : G.n = 1) (hd : ∀ i, G.d i = 1) (p : Strand G)
    (h : S.StandardStage hs p N) (D : WDiag G) :
    IsInter (S.L N) (Wrapped.straight hs c) D ↔
      (D.wind p).natAbs ≤ N ∧ D.wt p ≤ N := by
  obtain ⟨hp, b, e, hb, he, h₀, h₁, h₂, h₃⟩ := h
  rw [S.range_iff hs N hp]
  have ha := stage_level hb (-D.wind p) N
  rw [Int.cast_neg] at ha
  have hbase : c.ang (D.act p) + 2 * π * D.wind p ∈ Ioo (S.g₀ p N) (S.g₁ p N) ↔
      (D.wind p).natAbs ≤ N := by
    rw [h₀, h₁, strand_eq_of_one hn hd (D.act p) p, mem_Ioo, add_lt_add_iff_left,
      stage_level hb, show (D.wind p).natAbs ≤ N ↔
        -D.wind p ≤ (N : ℤ) ∧ D.wind p ≤ (N : ℤ) by omega, ← ha]
    exact and_congr_left' (by constructor <;> intro h <;> linarith)
  have hf : -(2 * π * D.wt p) ∈ Ioo (S.h₀ p N) (S.h₁ p N) ↔ D.wt p ≤ N := by
    rw [h₂, h₃, mem_Ioo, stage_dots ⟨he.1, he.2.trans hs.2⟩]
    exact and_iff_left (lt_of_le_of_lt (neg_nonpos.mpr (by positivity)) he.1)
  rw [← hbase, ← hf]
  exact ⟨fun h ↦ h p, fun h q ↦ (strand_eq_of_one hn hd p q) ▸ h⟩

/-- At the same black configuration a complete turn crosses the unique red
strand once, wherever the red point lies. No pair of black strands occurs. -/
theorem WDiag.size_oneStrand (hn : G.n = 1) (hd : ∀ i, G.d i = 1) (p : Strand G)
    [Subsingleton G.Red] (r : G.Red) (D : WDiag G) (c : Config G) :
    D.size c c = D.wt p + (D.wind p).natAbs := by
  classical
  have hp : (Finset.univ : Finset (Strand G)) = {p} :=
    Finset.ext fun q ↦ by rw [Finset.mem_singleton, strand_eq_of_one hn hd q p]; simp
  have hr : (Finset.univ : Finset G.Red) = {r} :=
    Finset.ext fun s ↦ by rw [Finset.mem_singleton, Subsingleton.elim s r]; simp
  have hpair : strandPairs G = ∅ := by
    ext ⟨q, s⟩
    rw [strand_eq_of_one hn hd q s]
    simp [strandPairs]
  rw [WDiag.size, Diag.totalCross, hpair, Finset.sum_empty, zero_add, hp,
    Finset.sum_singleton, Finset.sum_singleton, hr, Finset.sum_singleton,
    Diag.crossRed, Diag.top, strand_eq_of_one hn hd (D.act p) p,
    add_sub_right_comm, level_add_int, add_sub_cancel_left]

/-- The cochain model imposes a further condition near the lower end of the
fibre. It must have room for as many dots as the full size of the diagram. -/
theorem CofinalWrapping.generator_oneStrand (hn : G.n = 1) (hd : ∀ i, G.d i = 1)
    (p : Strand G) [Subsingleton G.Red] (r : G.Red) (h : S.StandardStage hs p N)
    (D : WDiag G) :
    IsGenerator (S.L N) (Wrapped.straight hs c) D ↔ D.wt p + (D.wind p).natAbs ≤ N := by
  have hi := CofinalWrapping.inter_oneStrand hn hd p h D
  obtain ⟨-, _, e, -, he, -, -, h₂, -⟩ := h
  have hroom : S.h₀ p N < -(2 * π * D.size c c) ↔ D.wt p + (D.wind p).natAbs ≤ N := by
    rw [h₂, stage_dots ⟨he.1, he.2.trans hs.2⟩, WDiag.size_oneStrand hn hd p r]
  constructor
  · intro hdg
    obtain ⟨x, hx, hxr⟩ := ((S.left p N).and (hdg.room p p rfl)).exists
    change (S.L N).h p x - 0 < _ at hxr
    rwa [sub_zero, hx.2, hroom] at hxr
  · intro h
    refine ⟨hi.mpr (by omega), fun q s _ ↦ ?_⟩
    rw [strand_eq_of_one hn hd q p]
    filter_upwards [S.left p N] with x hx
    change (S.L N).h p x - 0 < _
    rwa [sub_zero, hx.2, hroom]

private def stageRectangle (N : ℕ) :
    {a : ℤ × ℕ // a.1.natAbs ≤ N ∧ a.2 ≤ N} ≃ Fin (2 * N + 1) × Fin (N + 1) where
  toFun a := (⟨(a.val.1 + N).toNat, by have := a.property; omega⟩,
    ⟨a.val.2, by have := a.property; omega⟩)
  invFun a := ⟨((a.1.val : ℤ) - N, a.2.val), by dsimp; omega⟩
  left_inv a := by
    have := a.property
    apply Subtype.ext
    apply Prod.ext <;> dsimp
    omega
  right_inv a := by
    apply Prod.ext <;> apply Fin.ext <;> dsimp
    omega

/-- A pair of nonnegative integers encodes signed winding by their difference
and dots by their minimum. Their maximum is the size. -/
private def stageSquare (N : ℕ) :
    {a : ℤ × ℕ // a.2 + a.1.natAbs ≤ N} ≃ Fin (N + 1) × Fin (N + 1) where
  toFun a := (⟨a.val.2 + a.val.1.toNat, by have := a.property; omega⟩,
    ⟨a.val.2 + (-a.val.1).toNat, by have := a.property; omega⟩)
  invFun a := ⟨((a.1.val : ℤ) - a.2.val, min a.1.val a.2.val), by dsimp; omega⟩
  left_inv a := by
    apply Subtype.ext
    apply Prod.ext <;> dsimp <;> omega
  right_inv a := by
    apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega

/-- For one black and one red point the standard ends yield a rectangle of
intersection labels. The labels admitted by the cochain model form a smaller set. -/
theorem CofinalWrapping.stage_counts (hn : G.n = 1) (hd : ∀ i, G.d i = 1)
    (p : Strand G) [Subsingleton G.Red] (r : G.Red) (h : S.StandardStage hs p N) :
    Nat.card {D // IsInter (S.L N) (Wrapped.straight hs c) D} = (2 * N + 1) * (N + 1) ∧
    Nat.card {D // IsGenerator (S.L N) (Wrapped.straight hs c) D} = (N + 1) * (N + 1) := by
  constructor
  · have e : {D // IsInter (S.L N) (Wrapped.straight hs c) D} ≃
        {a : ℤ × ℕ // a.1.natAbs ≤ N ∧ a.2 ≤ N} :=
      (oneStrandEquiv hn hd p).subtypeEquiv (CofinalWrapping.inter_oneStrand hn hd p h)
    rw [Nat.card_congr (e.trans (stageRectangle N)), Nat.card_eq_fintype_card,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  · have e : {D // IsGenerator (S.L N) (Wrapped.straight hs c) D} ≃
        {a : ℤ × ℕ // a.2 + a.1.natAbs ≤ N} :=
      (oneStrandEquiv hn hd p).subtypeEquiv (CofinalWrapping.generator_oneStrand hn hd p r h)
    rw [Nat.card_congr (e.trans (stageSquare N)), Nat.card_eq_fintype_card,
      Fintype.card_prod, Fintype.card_fin]

/-- All six labels from stage one persist at stage two and now satisfy the
extra room condition. The inclusion preserves diagrams, without identifying
the log radii or computing an analytic continuation map. -/
theorem CofinalWrapping.six_to_fifteen (hn : G.n = 1) (hd : ∀ i, G.d i = 1)
    (p : Strand G) [Subsingleton G.Red] (r : G.Red)
    (h₁ : S.StandardStage hs p 1) (h₂ : S.StandardStage hs p 2) :
    Nat.card {D // IsInter (S.L 1) (Wrapped.straight hs c) D} = 6 ∧
    Nat.card {D // IsInter (S.L 2) (Wrapped.straight hs c) D} = 15 ∧
    Nat.card {D // IsGenerator (S.L 1) (Wrapped.straight hs c) D} = 4 ∧
    Nat.card {D // IsGenerator (S.L 2) (Wrapped.straight hs c) D} = 9 ∧
    ∃ f : {D // IsInter (S.L 1) (Wrapped.straight hs c) D} ↪
      {D // IsInter (S.L 2) (Wrapped.straight hs c) D},
      ∀ D, (f D).val = D.val ∧ IsGenerator (S.L 2) (Wrapped.straight hs c) D.val := by
  obtain ⟨hi, hg⟩ := CofinalWrapping.stage_counts hn hd p r h₁
  obtain ⟨hi', hg'⟩ := CofinalWrapping.stage_counts hn hd p r h₂
  have grow (D : {D // IsInter (S.L 1) (Wrapped.straight hs c) D}) :
      IsGenerator (S.L 2) (Wrapped.straight hs c) D.val := by
    have := (CofinalWrapping.inter_oneStrand hn hd p h₁ _).mp D.property
    exact (CofinalWrapping.generator_oneStrand hn hd p r h₂ _).mpr (by omega)
  exact ⟨hi, hi', hg, hg', ⟨fun D ↦ ⟨D.val, (grow D).inter⟩,
    fun _ _ h ↦ Subtype.ext (congrArg
      (fun x : {D // IsInter (S.L 2) (Wrapped.straight hs c) D} ↦ x.val) h)⟩,
    fun D ↦ ⟨rfl, grow D⟩⟩

end OneStrandStages


/-- With at most one black point per vertex, no two distinct black strands
have the same label. Red crossings do not enter this filtration. -/
theorem Diag.sameCross_eq_zero_of_le_one {G : FramedQuiver} (hd : ∀ i, G.d i ≤ 1)
    (D : Diag G) (c c' : Config G) : D.sameCross c c' = 0 := by
  unfold Diag.sameCross
  apply Finset.sum_eq_zero
  intro x hx
  obtain ⟨hp, he⟩ := Finset.mem_filter.mp hx
  rcases (Finset.mem_filter.mp hp).2 with h | ⟨_, h⟩
  · exact (h.ne he).elim
  · have := lt_of_lt_of_le x.2.2.isLt (hd x.2.1)
    omega

/-- Continuation in Example 1.7b, also for several vertices with at most one
black point each. Assume the main theorem for these data. There are signs with
which the KLRW category is a wrapped model, and for them two cochains on regular
pairs represent the same class under continuation exactly when their coefficients
agree on every diagram. A chain may traverse a continuation step in either direction. -/
theorem MainTheoremFor.continuation_iff_of_le_one {G : FramedQuiver}
    {R : Type} [CommRing R] {η ħ : R} {stop : ℝ}
    (h : MainTheoremFor R η ħ G stop) (hd : ∀ i, G.d i ≤ 1) :
    ∃ ε : RootSign G stop, ε.IsRealized η ħ ∧ ∀ {c c' : Config G} (x y : Cochain R stop c c'),
      RegularPair x.fst x.snd → RegularPair y.fst y.snd →
        (Relation.EqvGen (ContStep η ħ ε) x y ↔ x.val = y.val) := by
  obtain ⟨ε, Φ, hm, hlead, hi⟩ := h
  refine ⟨ε, ⟨Φ, hm⟩, ?_⟩
  intro c c' x y hx hy
  have hxy : Φ y.fst y.snd = Φ x.fst x.snd := by
    funext D
    obtain ⟨w, hw⟩ := exists_represents c c' D
    have same (L : Wrapped stop c) (L' : Wrapped stop c') :
        Φ L L' D = cls R η ħ w := by
      have hc := hlead L L' D w hw
      rw [Diag.sameCross_eq_zero_of_le_one hd, crossLT_zero, Submodule.mem_bot,
        sub_eq_zero] at hc
      exact hc
    exact (same y.fst y.snd).trans (same x.fst x.snd).symm
  constructor
  · intro hrel
    have he := Cochain.eval_eq_of_eqvGen hm hrel
    change Finsupp.linearCombination R (Φ x.fst x.snd) x.val =
      Finsupp.linearCombination R (Φ y.fst y.snd) y.val at he
    rw [hxy] at he
    have hinj : Function.Injective (Finsupp.linearCombination R (Φ x.fst x.snd)) :=
      hi x.fst x.snd
    exact hinj he
  · intro he
    apply hm.detect x y hx hy
    change Finsupp.linearCombination R (Φ x.fst x.snd) x.val =
      Finsupp.linearCombination R (Φ y.fst y.snd) y.val
    rw [hxy, he]

/-! ### Two ways to exchange two black points on the cylinder -/

section CylinderMoves

variable {G : FramedQuiver} {c : Config G}
variable {R : Type} [CommRing R] (η ħ : R)

private theorem taut_single_move {D : Diag G} (h : D.totalCross c c ≤ 1) :
    Word.IsTaut (moveW D h) D (D.totalCross c c) := by
  have ht := Word.IsTaut.cons _ Diag.one D 0 h (.nil c) (by simp)
  simpa only [Category.id_comp, Diag.one_comp, zero_add] using ht

private theorem taut_identity {w : Word c c} (h : w.IsTaut Diag.one 0) :
    cls R η ħ w = 𝟙 (klrwObj R η ħ c) := by
  have hn : ¬ Diag.one.Special c c := by
    rintro ⟨p, q, _, _, hq, _⟩
    simpa using hq.cross_eq_one
  have he := functor_map_rel R η ħ (Rel.isotopy w _ Diag.one 0 (by decide) h (.nil c) hn)
  rw [Functor.map_sub, sub_eq_zero] at he
  exact he.trans (cls_nil R η ħ c)

private theorem vertical_move {D : Diag G} {h : D.totalCross c c ≤ 1} (he : D = Diag.one) :
    cls R η ħ (moveW D h) = 𝟙 (klrwObj R η ħ c) := by
  subst D
  apply taut_identity
  simpa only [Diag.totalCross_one] using taut_single_move h

/-- A pair of crossing-free moves with opposite paths composes to the identity
in the diagram category over any coefficient ring. -/
theorem cls_cancel_moves {D E : Diag G} (h : D.totalCross c c = 0)
    (k : E.totalCross c c = 0) (he : D.comp E = Diag.one) :
    cls R η ħ (moveW D (h.trans_le (Nat.zero_le 1))) ≫
      cls R η ħ (moveW E (k.trans_le (Nat.zero_le 1))) = 𝟙 (klrwObj R η ħ c) := by
  rw [← cls_comp]
  apply taut_identity
  have hh := taut_single_move (h.trans_le (Nat.zero_le 1))
  have ht := Word.IsTaut.cons _ D E _ (k.trans_le (Nat.zero_le 1)) hh (by simp [he, h, k])
  simpa only [he, h, k, add_zero] using ht

/-- On any crossing-free move the dot follows the strand, even across the cut. -/
theorem cls_slide_of_zero_cross {D : Diag G} (h : D.totalCross c c = 0) (p : Strand G) :
    let f := cls R η ħ (moveW D (h.trans_le (Nat.zero_le 1)))
    cls R η ħ (dotW c p) ≫ f = f ≫ cls R η ħ (dotW c (D.act p)) := by
  have he := functor_map_rel R η ħ (Rel.dot_slide D (h.trans_le (Nat.zero_le 1)) p
    fun q _ _ ↦ Nat.eq_zero_of_le_zero ((D.cross_le_totalCross c c p q).trans_eq h))
  rw [Functor.map_sub, sub_eq_zero] at he
  dsimp only
  rw [← cls_comp, ← cls_comp]
  exact he

/-- The two points have the same label. The larger angle is on the left. -/
def exchangeLeft : Strand (oneVertex 2) := ⟨(0 : Fin 1), (0 : Fin 2)⟩

/-- The second point of the two-strand configuration. -/
def exchangeRight : Strand (oneVertex 2) := ⟨(0 : Fin 1), (1 : Fin 2)⟩

/-- Exchange the two endpoints, lifting their new angles by m and n full turns.
The swap within the cut interval has (m,n) = (0,0). For antipodal points a
positive half turn has (m,n) = (1,0) and the reverse has (m,n) = (0,−1). -/
def cylinderExchange (m n : ℤ) : Diag (oneVertex 2) :=
  ⟨fun _ ↦ Equiv.swap (0 : Fin 2) (1 : Fin 2),
    fun p ↦ if p.2.val = 0 then m else n⟩

private theorem two_black_cross (D : Diag (oneVertex 2)) (a : Config (oneVertex 2)) :
    D.totalCross a a = D.cross a a exchangeLeft exchangeRight := by
  have hp : strandPairs (oneVertex 2) = {(exchangeLeft, exchangeRight)} := by decide
  have he : IsEmpty (oneVertex 2).Red := inferInstanceAs (IsEmpty Empty)
  simp [Diag.totalCross, hp]

variable {a : Config (oneVertex 2)} (ha : a.ang exchangeRight < a.ang exchangeLeft)

private theorem exchange_level (h : a.ang exchangeRight < a.ang exchangeLeft) :
    level (a.ang exchangeLeft - a.ang exchangeRight) = 0 := by
  rw [level, Int.floor_eq_zero_iff]
  exact ⟨div_nonneg (sub_nonneg.mpr h.le) Real.two_pi_pos.le,
    (div_lt_one Real.two_pi_pos).2
      ((sub_le_self _ (a.ang_mem exchangeRight).1).trans_lt (a.ang_mem exchangeLeft).2)⟩

include ha in
theorem cylinderExchange_signed (m n : ℤ) :
    (cylinderExchange m n).signed a a exchangeLeft exchangeRight = m - n - 1 := by
  have ht : (cylinderExchange m n).top a exchangeLeft -
      (cylinderExchange m n).top a exchangeRight =
      -(a.ang exchangeLeft - a.ang exchangeRight) + 2 * π * (m - n : ℤ) := by
    change a.ang exchangeRight + 2 * π * m - (a.ang exchangeLeft + 2 * π * n) = _
    push_cast
    ring
  have hne : exchangeLeft ≠ exchangeRight := by decide
  rw [Diag.signed, ht, level_add_int, level_neg (a.ang_sub_ne hne), exchange_level ha]
  omega

include ha in
/-- The winding difference is one for each of the two crossing-free exchanges.
Without the extra turn the difference of the lifted angles drops by one level. -/
theorem cylinderExchange_cross (m n : ℤ) :
    (cylinderExchange m n).totalCross a a = (m - n - 1).natAbs := by
  rw [two_black_cross, ← Diag.natAbs_signed, cylinderExchange_signed ha]

private theorem exchange_reverse (m n : ℤ) :
    (cylinderExchange m n).comp (cylinderExchange (-n) (-m)) = Diag.one := by
  apply Diag.ext
  · funext i
    apply Equiv.ext
    change ∀ j : Fin 2, Equiv.swap 0 1 (Equiv.swap 0 1 j) = j
    decide
  · funext p
    rcases (show ∀ q : Strand (oneVertex 2), q = exchangeLeft ∨ q = exchangeRight by decide) p
        with rfl | rfl
    · exact add_neg_cancel m
    · exact add_neg_cancel n

private theorem exchange_resolved (h : a.ang exchangeRight < a.ang exchangeLeft) :
    (cylinderExchange 0 0).resolve a (0 : Fin 1) (0 : Fin 2) (1 : Fin 2) = Diag.one := by
  unfold Diag.resolve
  rw [show level (a.ang ⟨(0 : Fin 1), (0 : Fin 2)⟩ -
    a.ang ⟨(0 : Fin 1), (1 : Fin 2)⟩) = 0 from exchange_level h]
  apply Diag.ext
  · funext i
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i _
    apply Equiv.ext
    change ∀ j : Fin 2, Equiv.swap 0 1 (Equiv.swap 0 1 j) = j
    decide
  · apply funext
    decide

private theorem exchange_correction (h : a.ang exchangeRight < a.ang exchangeLeft)
    (hs : (cylinderExchange 0 0).totalCross a a ≤ 1) :
    let s := cls R η ħ (moveW (cylinderExchange 0 0) hs)
    (cls R η ħ (dotW a exchangeLeft) ≫ s) - (s ≫ cls R η ħ (dotW a exchangeRight)) =
      ħ • 𝟙 (klrwObj R η ħ a) := by
  have hc : (cylinderExchange 0 0).CrossesRight a a exchangeLeft exchangeRight :=
    Diag.crossesRight_iff.2 (by rw [cylinderExchange_signed h]; rfl)
  have he := exchange_resolved h
  have hr := functor_map_rel R η ħ (Rel.dot_right (cylinderExchange 0 0) hs (0 : Fin 1)
    (0 : Fin 2) (1 : Fin 2) (show (0 : Fin 2) ≠ 1 by decide) hc (by simp [he]))
  rw [Functor.map_sub, Functor.map_sub, Functor.map_smul, sub_eq_zero] at hr
  dsimp only
  rw [← cls_comp, ← cls_comp, ← vertical_move η ħ (c := a) (h := by simp [he]) he]
  exact hr

/-- Two exchanges of the same black points in the KLRW category. A positive
half turn of antipodal points is reversed by the negative half turn and
transports both dots. Exchanging them inside the cut interval instead gives
a square-zero morphism and a correction of ħ times the identity when the
left dot crosses from bottom to top. The same formulas hold for arbitrary
positions with the indicated order and the same choices of lifts. -/
theorem two_black_exchanges (h : a.ang exchangeRight < a.ang exchangeLeft) :
    let ρ := cls R η ħ (moveW (cylinderExchange 1 0)
      ((cylinderExchange_cross h 1 0).trans_le (by decide)))
    let ρ' := cls R η ħ (moveW (cylinderExchange 0 (-1))
      ((cylinderExchange_cross h 0 (-1)).trans_le (by decide)))
    let s := cls R η ħ (moveW (cylinderExchange 0 0)
      ((cylinderExchange_cross h 0 0).trans_le (by decide)))
    let x := cls R η ħ (dotW a exchangeLeft)
    let y := cls R η ħ (dotW a exchangeRight)
    ρ ≫ ρ' = 𝟙 _ ∧ ρ' ≫ ρ = 𝟙 _ ∧ x ≫ ρ = ρ ≫ y ∧ y ≫ ρ = ρ ≫ x ∧
      s ≫ s = 0 ∧ (x ≫ s) - (s ≫ y) = ħ • 𝟙 (klrwObj R η ħ a) := by
  have hρ : (cylinderExchange 1 0).totalCross a a = 0 := cylinderExchange_cross h 1 0
  have hi : (cylinderExchange 0 (-1)).totalCross a a = 0 := cylinderExchange_cross h 0 (-1)
  have hs : (cylinderExchange 0 0).totalCross a a ≤ 1 :=
    (cylinderExchange_cross h 0 0).trans_le (by decide)
  have ht : (cylinderExchange 0 0).cross a a exchangeLeft exchangeRight = 1 := by
    rw [← two_black_cross, cylinderExchange_cross h]
    rfl
  refine ⟨cls_cancel_moves η ħ hρ hi (by simpa using exchange_reverse 1 0),
    cls_cancel_moves η ħ hi hρ (by simpa using exchange_reverse 0 (-1)),
    cls_slide_of_zero_cross η ħ hρ exchangeLeft, cls_slide_of_zero_cross η ħ hρ exchangeRight,
    ?_, exchange_correction η ħ h hs⟩
  have hd : (cylinderExchange 0 0).comp (cylinderExchange 0 0) = Diag.one := by
    simpa using exchange_reverse 0 0
  have hr := functor_map_rel R η ħ (Rel.bigon_same _ _ hs hs exchangeLeft exchangeRight
    (by decide) rfl ht (by simp [hd]))
  rw [← cls_comp]
  exact hr

end CylinderMoves

/-! ### One turn and its reverse with a matching red point -/

section RedTurns

/-- The black point goes around the cylinder k times. The red point stays at angle zero. -/
def redWinding (k : ℤ) : Diag oneRed := (windDiag (G := oneRed) (fun _ ↦ k) 0).toDiag

theorem redWinding_cross (a : Config oneRed) (k : ℤ) :
    (redWinding k).totalCross a a = k.natAbs := by
  have hp : strandPairs oneRed = ∅ := by decide
  have hu : (Finset.univ : Finset (Strand oneRed)) =
      {⟨(0 : Fin 1), (0 : Fin 1)⟩} := by decide
  have ht : ∀ f : oneRed.Red → ℕ, ∑ r, f r = f () := fun f ↦ Fintype.sum_unique (ι := Unit) f
  simp only [Diag.totalCross, hp, Finset.sum_empty, hu, Finset.sum_singleton, ht,
    oneRed_crossRed, zero_add]
  rfl

/-- Example 1.7b in the diagram category, over any coefficient ring. The
two undotted turns of opposite signs, in either order, compose to η times
one dot on the vertical strand. This uses the red bigon relation. -/
theorem cls_oppositeRedTurns {R : Type} [CommRing R] (η ħ : R)
    (a : Config oneRed) (p : Strand oneRed) (k : ℤ) (hk : k.natAbs = 1) :
    cls R η ħ (moveW (redWinding k) ((redWinding_cross a k).trans hk).le) ≫
      cls R η ħ (moveW (redWinding (-k))
        ((redWinding_cross a (-k)).trans ((Int.natAbs_neg k).trans hk)).le) =
      η • cls R η ħ (dotW a p) := by
  have hv : (redWinding k).comp (redWinding (-k)) = Diag.one := by
    apply Diag.ext
    · funext i
      exact one_mul (1 : Equiv.Perm (Fin (oneRed.d i)))
    · funext _q
      exact add_neg_cancel k
  have hd := ((redWinding_cross a k).trans hk).le
  have he := ((redWinding_cross a (-k)).trans ((Int.natAbs_neg k).trans hk)).le
  have h0 : ((redWinding k).comp (redWinding (-k))).totalCross a a = 0 := by simp [hv]
  have hred : (redWinding k).crossRed a a p () = 1 := by rw [oneRed_crossRed]; exact hk
  have hr := functor_map_rel R η ħ (Rel.bigon_red _ _ hd he p ()
    (Subsingleton.elim (α := Fin 1) _ _) hred h0 (h0.trans_le (Nat.zero_le 1)))
  rw [Functor.map_sub, Functor.map_smul, sub_eq_zero] at hr
  rw [← cls_comp]
  refine Eq.trans hr ?_
  change η • cls R η ħ (dotW a p ≫ moveW _ (h0.trans_le (Nat.zero_le 1))) = _
  rw [cls_comp, vertical_move η ħ hv, Category.comp_id]

end RedTurns

end Coulomb

end
