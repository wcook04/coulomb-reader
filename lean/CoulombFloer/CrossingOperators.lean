/-
Copyright (c) 2026 Will Cook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Cook
-/
module

public import CoulombFloer.StrandLevels
public import CoulombFloer.Reflections
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Tactic

/-!
# The operators of the elementary diagrams

Lemma 4.10 of the paper implies that the weighted taut diagrams are linearly independent in the KLRW
category. Here this is proved with a representation, which is an addition of this development and
does not occur in the paper. The KLRW category acts on the vector space with the basis of all taut
diagrams `X` that start at a fixed configuration, over a field that contains one variable for each
strand. An elementary diagram `D` sends `X` to a combination of straightened concatenations. The
coefficients depend on the variables of the strands of `X`, and a red strand has the variable `0`.

* A dot on a strand multiplies `X` by the variable of this strand.
* A crossing of two strands `p`, `q` of equal label, with `p` going from left to right, sends `X` to
  `ħ / (y_p - y_q)` times the sum of the concatenation and the resolved concatenation.
* A crossing of two strands that are joined by an arrow, with the head of the arrow going from right
  to left, sends `X` to `η (y_head - y_tail)` times the concatenation.
* Every other crossing sends `X` to the concatenation.

This file has the operators for crossings that are moved to the bottom of the diagram, and the
identities behind the relations of Figure 1.

## Main definitions

* `Coulomb.Diag.val`: the variable of a strand.
* `Coulomb.transl`: straightened concatenation with a diagram, as a linear map.
* `Coulomb.mulOp`: multiplication of each basis vector by a scalar.
* `Coulomb.crossOp`: the operator of a crossing at the bottom of the diagram.

## Main statements

* `Coulomb.crossOp_comm`: crossings without a common strand commute.
* `Coulomb.crossOp_triangle`: the braid relation.
* `Coulomb.crossOp_triangle_special`: the braid relation with the correction of Figure 1(d), (e).
-/

@[expose] public noncomputable section

namespace Coulomb

variable {G : FramedQuiver}

/-- There is an arrow from the label of `u` to the label of `v` in the framed quiver: an arrow of
`G`, or the arrow from a red strand `[i]` to a strand `(i)`. -/
def Pt.Arrow : Pt G → Pt G → Prop
  | .inl p, .inl q => G.arr p.1 q.1
  | .inr r, .inl q => G.redLab r = q.1
  | _, .inr _ => False

/-- The strands `u` and `v` are black and have the same label. -/
def Pt.Same : Pt G → Pt G → Prop
  | .inl p, .inl q => q.1 = p.1
  | _, _ => False

theorem Pt.Same.exists_eq {u v : Pt G} (h : Pt.Same u v) :
    ∃ p q : Strand G, u = .inl p ∧ v = .inl q ∧ q.1 = p.1 := by
  rcases u with p | r <;> rcases v with q | s
  · exact ⟨p, q, rfl, rfl, h⟩
  all_goals exact h.elim

theorem Pt.Same.symm {u v : Pt G} (huv : Pt.Same u v) : Pt.Same v u := by
  obtain ⟨p, q, rfl, rfl, h⟩ := huv.exists_eq
  exact Eq.symm h

theorem Pt.Same.trans {u v w : Pt G} (huv : Pt.Same u v) (h' : Pt.Same v w) : Pt.Same u w := by
  obtain ⟨p, q, rfl, rfl, h⟩ := huv.exists_eq
  obtain ⟨p', q', hp, rfl, h'⟩ := h'.exists_eq
  cases hp
  exact Eq.trans h' h

theorem Pt.Same.not_arrow {u v : Pt G} (huv : Pt.Same u v) : ¬ Pt.Arrow u v := by
  obtain ⟨p, q, rfl, rfl, h⟩ := huv.exists_eq
  intro h'
  change G.arr p.1 q.1 at h'
  rw [h] at h'
  exact G.irrefl _ h'

theorem Pt.Same.arrow_left {u v : Pt G} (huv : Pt.Same u v) (w : Pt G) :
    Pt.Arrow u w ↔ Pt.Arrow v w := by
  obtain ⟨p, q, rfl, rfl, h⟩ := huv.exists_eq
  rcases w with s | r
  · change G.arr p.1 s.1 ↔ G.arr q.1 s.1
    rw [h]
  · exact Iff.rfl

theorem Pt.Same.arrow_right {u v : Pt G} (huv : Pt.Same u v) (w : Pt G) :
    Pt.Arrow w u ↔ Pt.Arrow w v := by
  obtain ⟨p, q, rfl, rfl, h⟩ := huv.exists_eq
  rcases w with s | r
  · change G.arr s.1 p.1 ↔ G.arr s.1 q.1
    rw [h]
  · change G.redLab r = p.1 ↔ G.redLab r = q.1
    rw [h]

variable {K : Type} [Field K] (y : Strand G → K) (η ħ : K)

/-- The variable of the strand of `X` that ends at `u`. It is `0` for a red strand. -/
def Diag.val (X : Diag G) : Pt G → K
  | .inl p => y ⟨p.1, (X.perm p.1).symm p.2⟩
  | .inr _ => 0

theorem Diag.val_comp (X E : Diag G) (u : Pt G) :
    (X.comp E).val y (E.actPt u) = X.val y u := by
  rcases u with p | r
  · have h : ((X.comp E).perm p.1).symm (E.perm p.1 p.2) = (X.perm p.1).symm p.2 := by
      change (X.perm p.1).symm ((E.perm p.1).symm (E.perm p.1 p.2)) = _
      rw [Equiv.symm_apply_apply]
    change y ⟨p.1, ((X.comp E).perm p.1).symm (E.perm p.1 p.2)⟩ = _
    rw [h]
    rfl
  · rfl

theorem Diag.val_one (u : Strand G) : (one : Diag G).val y (.inl u) = y u := rfl

variable {y} in
theorem Diag.val_ne (hy : Function.Injective y) (X : Diag G) {p q : Strand G} (h : p ≠ q) :
    X.val y (.inl p) - X.val y (.inl q) ≠ 0 := by
  intro h'
  have h₁ := hy (sub_eq_zero.1 h')
  obtain ⟨i, α⟩ := p
  obtain ⟨j, β⟩ := q
  obtain rfl : i = j := congrArg Sigma.fst h₁
  have h₂ := eq_of_heq (Sigma.mk.inj h₁).2
  exact h (congrArg _ ((X.perm i).symm.injective h₂))

theorem Diag.val_reflect (X : Diag G) {p q : Strand G} (h : q.1 = p.1) (k : ℤ) (s : Strand G) :
    (X.comp (reflect p q k)).val y (.inl s) = X.val y (.inl (Equiv.swap p q s)) := by
  have := X.val_comp y (reflect p q k) (.inl (Equiv.swap p q s))
  rwa [actPt_inl, reflect_act h, Equiv.swap_apply_self] at this

theorem Diag.val_reflect_of_ne (X : Diag G) {p q : Strand G} (h : q.1 = p.1) (k : ℤ) {u : Pt G}
    (h₁ : u ≠ .inl p) (h₂ : u ≠ .inl q) :
    (X.comp (reflect p q k)).val y u = X.val y u := by
  rcases u with s | r
  · rw [X.val_reflect y h, Equiv.swap_apply_of_ne_of_ne]
    · exact fun h ↦ h₁ (congrArg _ h)
    · exact fun h ↦ h₂ (congrArg _ h)
  · rfl

/-- The vector space with the basis of all taut diagrams. -/
abbrev DiagSpace (G : FramedQuiver) (K : Type) [Field K] := Diag G →₀ K

/-- The basis vector of a diagram. -/
def vec (X : Diag G) : DiagSpace G K := Finsupp.single X 1

/-- The linear map with given values on the basis vectors. -/
def ofVec (f : Diag G → DiagSpace G K) : DiagSpace G K →ₗ[K] DiagSpace G K :=
  Finsupp.linearCombination K f

@[simp] theorem ofVec_vec (f : Diag G → DiagSpace G K) (X : Diag G) : ofVec f (vec X) = f X := by
  simp [ofVec, vec]

theorem linearMap_ext_vec {f g : DiagSpace G K →ₗ[K] DiagSpace G K}
    (h : ∀ X, f (vec X) = g (vec X)) : f = g :=
  Finsupp.lhom_ext' fun X ↦ LinearMap.ext_ring (h X)

/-- Concatenation with `D` on top, followed by straightening. -/
def transl (D : Diag G) : DiagSpace G K →ₗ[K] DiagSpace G K := ofVec fun X ↦ vec (X.comp D)

@[simp] theorem transl_vec (D X : Diag G) :
    transl D (vec X : DiagSpace G K) = vec (X.comp D) := ofVec_vec _ _

/-- The operator that multiplies the basis vector of `X` by `f X`. -/
def mulOp (f : Diag G → K) : DiagSpace G K →ₗ[K] DiagSpace G K := ofVec fun X ↦ f X • vec X

@[simp] theorem mulOp_vec (f : Diag G → K) (X : Diag G) : mulOp f (vec X) = f X • vec X :=
  ofVec_vec _ _

open Classical in
/-- The scalar of a crossing of two strands with different labels. It is `η (y_head - y_tail)` if
the labels are joined by an arrow and the strand at the head goes from right to left. -/
def crossCoef (e : Crossing (Pt G)) (X : Diag G) : K :=
  if Pt.Arrow e.fst e.snd then η * (X.val y e.snd - X.val y e.fst) else 1

/-- The operator of a crossing of two strands of equal label, moved to the bottom. -/
def reflectOp (p q : Strand G) (k : ℤ) : DiagSpace G K →ₗ[K] DiagSpace G K :=
  ofVec fun X ↦ (ħ * (X.val y (.inl p) - X.val y (.inl q))⁻¹) •
    (vec X + vec (X.comp (.reflect p q k)))

/-- The operator of a crossing, moved to the bottom of the diagram. -/
def crossOp (e : Crossing (Pt G)) : DiagSpace G K →ₗ[K] DiagSpace G K :=
  match e.fst, e.snd with
  | .inl p, .inl q => if q.1 = p.1 then reflectOp y ħ p q e.lift else mulOp (crossCoef y η e)
  | _, _ => mulOp (crossCoef y η e)

theorem crossOp_same {p q : Strand G} (h : q.1 = p.1) (k : ℤ) :
    crossOp y η ħ ⟨.inl p, .inl q, k⟩ = reflectOp y ħ p q k := ite_eq_left h

theorem crossOp_of_not_same {e : Crossing (Pt G)} (h : ¬ Pt.Same e.fst e.snd) :
    crossOp y η ħ e = mulOp (crossCoef y η e) := by
  obtain ⟨u, v, k⟩ := e
  rcases u with p | r <;> rcases v with q | s
  · exact ite_eq_right h
  all_goals rfl

@[simp] theorem reflectOp_vec (p q : Strand G) (k : ℤ) (X : Diag G) :
    reflectOp y ħ p q k (vec X) = (ħ * (X.val y (.inl p) - X.val y (.inl q))⁻¹) •
      (vec X + vec (X.comp (.reflect p q k))) := ofVec_vec _ _

theorem crossCoef_reflect {p q : Strand G} (h : q.1 = p.1) (k : ℤ) {e : Crossing (Pt G)}
    (h₁ : e.fst ≠ .inl p) (h₂ : e.fst ≠ .inl q) (h₃ : e.snd ≠ .inl p) (h₄ : e.snd ≠ .inl q)
    (X : Diag G) : crossCoef y η e (X.comp (.reflect p q k)) = crossCoef y η e X := by
  unfold crossCoef
  rw [X.val_reflect_of_ne y h k h₁ h₂, X.val_reflect_of_ne y h k h₃ h₄]

/-- Multiplication by `f` commutes with a crossing of `p` and `q` if `f` does not change under the
exchange of the two strands. -/
theorem mulOp_reflectOp {f : Diag G → K} {p q : Strand G} {k : ℤ}
    (hf : ∀ X, f (X.comp (.reflect p q k)) = f X) :
    mulOp f ∘ₗ reflectOp y ħ p q k = reflectOp y ħ p q k ∘ₗ mulOp f := by
  refine linearMap_ext_vec fun X ↦ ?_
  simp only [LinearMap.comp_apply, reflectOp_vec, mulOp_vec, map_smul, map_add, hf]
  module

/-- Crossings without a common strand commute. -/
theorem crossOp_comm {e f : Crossing (Pt G)} (h : e.Disjoint f) :
    crossOp y η ħ f ∘ₗ crossOp y η ħ e = crossOp y η ħ e ∘ₗ crossOp y η ħ f := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  by_cases he : Pt.Same e.fst e.snd <;> by_cases hf : Pt.Same f.fst f.snd
  · obtain ⟨u, v, k⟩ := e
    obtain ⟨u', v', k'⟩ := f
    obtain ⟨p, q, rfl, rfl, h⟩ := he.exists_eq
    obtain ⟨p', q', rfl, rfl, h'⟩ := hf.exists_eq
    simp only [ne_eq, Sum.inl.injEq] at h₁ h₂ h₃ h₄
    rw [crossOp_same y η ħ h, crossOp_same y η ħ h']
    refine linearMap_ext_vec fun X ↦ ?_
    have a₁ : ∀ s, s ≠ p → s ≠ q →
        (X.comp (.reflect p q k)).val y (.inl s) = X.val y (.inl s) := fun s hs hs' ↦
      X.val_reflect_of_ne y h k (by simpa using hs) (by simpa using hs')
    have a₂ : ∀ s, s ≠ p' → s ≠ q' →
        (X.comp (.reflect p' q' k')).val y (.inl s) = X.val y (.inl s) := fun s hs hs' ↦
      X.val_reflect_of_ne y h' k' (by simpa using hs) (by simpa using hs')
    simp only [LinearMap.comp_apply, reflectOp_vec, map_smul, map_add,
      a₁ p' (Ne.symm h₁) (Ne.symm h₃), a₁ q' (Ne.symm h₂) (Ne.symm h₄), a₂ p h₁ h₂, a₂ q h₃ h₄,
      Diag.comp_assoc, Diag.reflect_comm h h' h₁ h₂ h₃ h₄ k k']
    module
  · obtain ⟨u, v, k⟩ := e
    obtain ⟨p, q, rfl, rfl, h⟩ := he.exists_eq
    rw [crossOp_same y η ħ h, crossOp_of_not_same y η ħ hf]
    exact mulOp_reflectOp y ħ
      (crossCoef_reflect y η h k (Ne.symm h₁) (Ne.symm h₃) (Ne.symm h₂) (Ne.symm h₄))
  · obtain ⟨u, v, k⟩ := f
    obtain ⟨p, q, rfl, rfl, h⟩ := hf.exists_eq
    rw [crossOp_same y η ħ h, crossOp_of_not_same y η ħ he]
    exact (mulOp_reflectOp y ħ (crossCoef_reflect y η h k h₁ h₂ h₃ h₄)).symm
  · rw [crossOp_of_not_same y η ħ he, crossOp_of_not_same y η ħ hf]
    refine linearMap_ext_vec fun X ↦ ?_
    simp only [LinearMap.comp_apply, mulOp_vec, map_smul]
    module

/-- The braid relation for three strands of equal label. -/
theorem reflectOp_triangle (hy : Function.Injective y) {a b c : Strand G} (hab : b.1 = a.1)
    (hac : c.1 = a.1) (h₁ : a ≠ b) (h₂ : b ≠ c) (h₃ : a ≠ c) (m n : ℤ) :
    reflectOp y ħ b c n ∘ₗ reflectOp y ħ a c (m + n) ∘ₗ reflectOp y ħ a b m =
      reflectOp y ħ a b m ∘ₗ reflectOp y ħ a c (m + n) ∘ₗ reflectOp y ħ b c n := by
  have hbc := hac.trans hab.symm
  have e₁ := Diag.reflect_triangle₁ hab hac h₁ h₂ h₃ m n
  have e₂ := Diag.reflect_triangle₂ hab hac h₁ h₂ h₃ m n
  have a₁ := Diag.reflect_reflect hab h₁ m
  have b₁ := Diag.reflect_reflect hbc h₂ n
  have v₁ : ∀ Y : Diag G, (Y.comp (.reflect a b m)).val y (.inl a) = Y.val y (.inl b) ∧
      (Y.comp (.reflect a b m)).val y (.inl b) = Y.val y (.inl a) ∧
      (Y.comp (.reflect a b m)).val y (.inl c) = Y.val y (.inl c) := fun Y ↦ by
    simp only [Y.val_reflect y hab, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne h₃.symm h₂.symm, and_self]
  have v₂ : ∀ Y : Diag G, (Y.comp (.reflect b c n)).val y (.inl a) = Y.val y (.inl a) ∧
      (Y.comp (.reflect b c n)).val y (.inl b) = Y.val y (.inl c) ∧
      (Y.comp (.reflect b c n)).val y (.inl c) = Y.val y (.inl b) := fun Y ↦ by
    simp only [Y.val_reflect y hbc, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne h₁ h₃, and_self]
  have v₃ : ∀ Y : Diag G, (Y.comp (.reflect a c (m + n))).val y (.inl a) = Y.val y (.inl c) ∧
      (Y.comp (.reflect a c (m + n))).val y (.inl b) = Y.val y (.inl b) ∧
      (Y.comp (.reflect a c (m + n))).val y (.inl c) = Y.val y (.inl a) := fun Y ↦ by
    simp only [Y.val_reflect y hac, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne h₁.symm h₂, and_self]
  refine linearMap_ext_vec fun X ↦ ?_
  simp only [LinearMap.comp_apply, reflectOp_vec, map_smul, map_add, v₁, v₂, v₃]
  simp only [Diag.comp_assoc]
  generalize Diag.reflect a b m = A at *
  generalize Diag.reflect b c n = B at *
  generalize Diag.reflect a c (m + n) = C at *
  have e₃ : C = A.comp (B.comp A) := by rw [← e₁, ← Diag.comp_assoc, a₁, Diag.one_comp]
  have e₄ : C = B.comp (A.comp B) := by
    rw [← Diag.comp_assoc, ← e₂, Diag.comp_assoc, b₁, Diag.comp_one]
  have e₅ : C.comp A = A.comp B := by
    rw [e₃, Diag.comp_assoc, Diag.comp_assoc, a₁, Diag.comp_one]
  have e₆ : B.comp C = A.comp B := by rw [e₄, ← Diag.comp_assoc, b₁, Diag.one_comp]
  rw [e₁, e₂, e₅, e₆, ← e₃, ← e₄]
  have x₁ := X.val_ne hy h₁
  have x₂ := X.val_ne hy h₂
  have x₃ := X.val_ne hy h₃
  have x₄ := X.val_ne hy h₁.symm
  have x₅ := X.val_ne hy h₂.symm
  have x₆ := X.val_ne hy h₃.symm
  generalize X.val y (.inl a) = a' at *
  generalize X.val y (.inl b) = b' at *
  generalize X.val y (.inl c) = c' at *
  match_scalars <;> field_simp <;> ring

/-- The two orders of the crossings of three strands, if the outer strands have the same label and
the strand between them has another label. The difference is the correction in Figure 1(d), (e). -/
theorem crossOp_triangle_special (hy : Function.Injective y) {a c : Strand G} {b : Pt G}
    (hac : c.1 = a.1) (h : a ≠ c) (hab : ¬ Pt.Same (.inl a) b) (m n : ℤ) (κ : K)
    (hκ : (Pt.Arrow b (.inl c) ∧ ¬ Pt.Arrow (.inl a) b ∧ κ = η * ħ) ∨
      (Pt.Arrow (.inl a) b ∧ ¬ Pt.Arrow b (.inl c) ∧ κ = -(η * ħ)) ∨
      (¬ Pt.Arrow (.inl a) b ∧ ¬ Pt.Arrow b (.inl c) ∧ κ = 0)) :
    crossOp y η ħ ⟨b, .inl c, n⟩ ∘ₗ crossOp y η ħ ⟨.inl a, .inl c, m + n⟩ ∘ₗ
        crossOp y η ħ ⟨.inl a, b, m⟩ =
      crossOp y η ħ ⟨.inl a, b, m⟩ ∘ₗ crossOp y η ħ ⟨.inl a, .inl c, m + n⟩ ∘ₗ
        crossOp y η ħ ⟨b, .inl c, n⟩ + κ • transl (.reflect a c (m + n)) := by
  have hs : Pt.Same (.inl a : Pt G) (.inl c) := hac
  have hbc : ¬ Pt.Same b (.inl c) := fun h ↦ hab (hs.trans h.symm)
  have ha : b ≠ .inl a := by
    rintro rfl
    exact hab rfl
  have hc : b ≠ .inl c := by
    rintro rfl
    exact hbc rfl
  rw [crossOp_of_not_same y η ħ (e := ⟨.inl a, b, m⟩) hab,
    crossOp_of_not_same y η ħ (e := ⟨b, .inl c, n⟩) hbc, crossOp_same y η ħ hac]
  refine linearMap_ext_vec fun X ↦ ?_
  simp only [LinearMap.comp_apply, reflectOp_vec, mulOp_vec, map_smul, map_add, crossCoef,
    LinearMap.add_apply, LinearMap.smul_apply, transl_vec, X.val_reflect y hac,
    X.val_reflect_of_ne y hac _ ha hc, Equiv.swap_apply_left, Equiv.swap_apply_right]
  have x₁ := X.val_ne hy h
  generalize X.val y (.inl a) = a' at *
  generalize X.val y (.inl c) = c' at *
  generalize X.val y b = b' at *
  rcases hκ with ⟨k₁, k₂, rfl⟩ | ⟨k₁, k₂, rfl⟩ | ⟨k₁, k₂, rfl⟩ <;>
    simp only [k₁, k₂, ite_true, ite_false] <;> match_scalars <;> field_simp <;> ring

/-- The braid relation for the triples that are not in Figure 1(d), (e). -/
theorem crossOp_triangle (hy : Function.Injective y) {a b c : Pt G} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) (m n : ℤ)
    (h : Pt.Same a c → ¬ Pt.Same a b → ¬ Pt.Arrow a b ∧ ¬ Pt.Arrow b c) :
    crossOp y η ħ ⟨b, c, n⟩ ∘ₗ crossOp y η ħ ⟨a, c, m + n⟩ ∘ₗ crossOp y η ħ ⟨a, b, m⟩ =
      crossOp y η ħ ⟨a, b, m⟩ ∘ₗ crossOp y η ħ ⟨a, c, m + n⟩ ∘ₗ crossOp y η ħ ⟨b, c, n⟩ := by
  by_cases h₁ : Pt.Same a b
  · by_cases h₂ : Pt.Same b c
    · obtain ⟨a, b, rfl, rfl, e₁⟩ := h₁.exists_eq
      obtain ⟨b', c, hb, rfl, e₂⟩ := h₂.exists_eq
      cases hb
      rw [crossOp_same y η ħ e₁, crossOp_same y η ħ e₂, crossOp_same y η ħ (e₂.trans e₁)]
      simp only [ne_eq, Sum.inl.injEq] at hab hbc hac
      exact reflectOp_triangle y ħ hy e₁ (e₂.trans e₁) hab hbc hac m n
    · have h₃ : ¬ Pt.Same a c := fun h ↦ h₂ (h₁.symm.trans h)
      have h₄ := h₁.arrow_left c
      obtain ⟨a, b, rfl, rfl, e₁⟩ := h₁.exists_eq
      rw [crossOp_same y η ħ e₁, crossOp_of_not_same y η ħ (e := ⟨.inl b, c, n⟩) h₂,
        crossOp_of_not_same y η ħ (e := ⟨.inl a, c, m + n⟩) h₃]
      refine linearMap_ext_vec fun X ↦ ?_
      simp only [LinearMap.comp_apply, reflectOp_vec, mulOp_vec, map_smul, map_add, crossCoef,
        X.val_reflect y e₁, X.val_reflect_of_ne y e₁ _ hac.symm hbc.symm, Equiv.swap_apply_left,
        Equiv.swap_apply_right]
      by_cases h₅ : Pt.Arrow (.inl a) c
      · simp only [h₅, h₄.1 h₅, ite_true]
        module
      · simp only [h₅, mt h₄.2 h₅, ite_false]
        module
  · by_cases h₂ : Pt.Same b c
    · have h₃ : ¬ Pt.Same a c := fun h ↦ h₁ (h.trans h₂.symm)
      have h₄ := h₂.arrow_right a
      obtain ⟨b, c, rfl, rfl, e₂⟩ := h₂.exists_eq
      rw [crossOp_same y η ħ e₂, crossOp_of_not_same y η ħ (e := ⟨a, .inl b, m⟩) h₁,
        crossOp_of_not_same y η ħ (e := ⟨a, .inl c, m + n⟩) h₃]
      refine linearMap_ext_vec fun X ↦ ?_
      simp only [LinearMap.comp_apply, reflectOp_vec, mulOp_vec, map_smul, map_add, crossCoef,
        X.val_reflect y e₂, X.val_reflect_of_ne y e₂ _ hab hac, Equiv.swap_apply_left,
        Equiv.swap_apply_right]
      by_cases h₅ : Pt.Arrow a (.inl b)
      · simp only [h₅, h₄.1 h₅, ite_true]
        module
      · simp only [h₅, mt h₄.2 h₅, ite_false]
        module
    · by_cases h₃ : Pt.Same a c
      · obtain ⟨h₄, h₅⟩ := h h₃ h₁
        obtain ⟨a, c, rfl, rfl, e₃⟩ := h₃.exists_eq
        have := crossOp_triangle_special y η ħ hy e₃ (fun h ↦ hac (congrArg _ h)) h₁ m n 0
          (.inr (.inr ⟨h₄, h₅, rfl⟩))
        rwa [zero_smul, add_zero] at this
      · rw [crossOp_of_not_same y η ħ (e := ⟨a, b, m⟩) h₁,
          crossOp_of_not_same y η ħ (e := ⟨b, c, n⟩) h₂,
          crossOp_of_not_same y η ħ (e := ⟨a, c, m + n⟩) h₃]
        refine linearMap_ext_vec fun X ↦ ?_
        simp only [LinearMap.comp_apply, mulOp_vec, map_smul]
        module

/-- Two strands of equal label that cross and cross back give `0`, as in Figure 1(a). -/
theorem reflectOp_reflectOp {p q : Strand G} (h : q.1 = p.1) (hpq : p ≠ q) (k : ℤ) :
    reflectOp y ħ q p (-k) ∘ₗ reflectOp y ħ p q k = 0 := by
  refine linearMap_ext_vec fun X ↦ ?_
  simp only [LinearMap.comp_apply, reflectOp_vec, map_smul, map_add, X.val_reflect y h,
    Equiv.swap_apply_left, Equiv.swap_apply_right, Diag.reflect_symm h hpq, Diag.comp_assoc,
    Diag.reflect_reflect h hpq, Diag.comp_one, LinearMap.zero_apply]
  rw [← neg_sub (X.val y (.inl p)), inv_neg]
  module

/-- Moving a dot through a crossing of equal labels, for the strand that goes from left to right.
This is Figure 1(g). -/
theorem reflectOp_dot_right (hy : Function.Injective y) {p q : Strand G} (h : q.1 = p.1)
    (hpq : p ≠ q) (k : ℤ) :
    reflectOp y ħ p q k ∘ₗ mulOp (fun X ↦ X.val y (.inl p)) =
      mulOp (fun X ↦ X.val y (.inl p)) ∘ₗ reflectOp y ħ p q k + ħ • transl (.reflect p q k) := by
  refine linearMap_ext_vec fun X ↦ ?_
  simp only [LinearMap.comp_apply, reflectOp_vec, mulOp_vec, map_smul, map_add, X.val_reflect y h,
    Equiv.swap_apply_left, LinearMap.add_apply, LinearMap.smul_apply, transl_vec]
  have := X.val_ne hy hpq
  match_scalars
  · field_simp
  · field_simp
    ring

/-- The same for the strand that goes from right to left, as in Figure 1(f). -/
theorem reflectOp_dot_left (hy : Function.Injective y) {p q : Strand G} (h : q.1 = p.1)
    (hpq : p ≠ q) (k : ℤ) :
    mulOp (fun X ↦ X.val y (.inl q)) ∘ₗ reflectOp y ħ p q k =
      reflectOp y ħ p q k ∘ₗ mulOp (fun X ↦ X.val y (.inl q)) + ħ • transl (.reflect p q k) := by
  refine linearMap_ext_vec fun X ↦ ?_
  simp only [LinearMap.comp_apply, reflectOp_vec, mulOp_vec, map_smul, map_add, X.val_reflect y h,
    Equiv.swap_apply_right, LinearMap.add_apply, LinearMap.smul_apply, transl_vec]
  have := X.val_ne hy hpq
  match_scalars
  · field_simp
  · field_simp
    ring

end Coulomb

end
