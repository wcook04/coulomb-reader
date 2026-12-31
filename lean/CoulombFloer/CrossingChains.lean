/-
Copyright (c) 2026 Will Cook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Cook
-/
module

public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Tactic

/-!
# Chains of crossings

Combinatorics for the triple-point moves in Figure 1 of the paper. The crossings of a taut strand
diagram on the cylinder are recorded as a list. The levels of the differences of the arguments at
the two ends determine the members of this list. If two such lists have at most three members and
the same ends, then they differ by exchanges of crossings without a common strand, or they are the
two orders in which three strands can cross each other.

## Main definitions

* `Coulomb.Crossing`: a crossing of a strand with a lift of another strand.
* `Coulomb.IsLevel`, `Coulomb.IsStep`, `Coulomb.Chain`: levels, one crossing, and a list of
  crossings without bigons.
* `Coulomb.triangle`: the three crossings of three strands.

## Main statements

* `Coulomb.Chain.mem_iff`: which crossings occur in a chain.
* `Coulomb.Chain.exists_triangle`: two crossings with a common strand that occur in both orders.
* `Coulomb.Chain.eq_triangle_of_head`: the two orders in Figure 1(d), (e).
* `Coulomb.Chain.foldl_eq`: operators along two chains with the same ends agree.
-/

@[expose] public noncomputable section

open List

namespace Coulomb

/-- A crossing of two strands on the universal cover of the cylinder: `fst` goes from left
to right across the lift `snd + 2π lift`. -/
@[ext] structure Crossing (ι : Type) where
  /-- The strand that goes from left to right. -/
  fst : ι
  /-- The strand that goes from right to left. -/
  snd : ι
  /-- The number of the lift of `snd` that is crossed. -/
  lift : ℤ

section Chains
variable {ι : Type}

/-- The properties of the levels of the differences `x u - x v` of real numbers, if these are not
multiples of `2π` for `u ≠ v`. -/
structure IsLevel (L : ι → ι → ℤ) : Prop where
  swap : ∀ u v, u ≠ v → L v u = -L u v - 1
  add_le : ∀ u v w, L u v + L v w ≤ L u w
  le_add : ∀ u v w, L u w ≤ L u v + L v w + 1

/-- The levels `L'` arise from the levels `L` by the crossing `e`. -/
structure IsStep (L L' : ι → ι → ℤ) (e : Crossing ι) : Prop where
  ne : e.fst ≠ e.snd
  before : L e.fst e.snd = e.lift
  after : L' e.fst e.snd = e.lift - 1
  other : ∀ u v, u ≠ v → ¬ (u = e.fst ∧ v = e.snd) → ¬ (u = e.snd ∧ v = e.fst) →
    L' u v = L u v

/-- The list `l` of crossings leads from the levels `L₀` to other levels, and every two strands
cross in one direction only. This is the list of crossings of a taut diagram, from the bottom to
the top. -/
inductive Chain (L₀ : ι → ι → ℤ) : List (Crossing ι) → (ι → ι → ℤ) → Prop
  | nil : Chain L₀ [] L₀
  | snoc {l : List (Crossing ι)} {L L' : ι → ι → ℤ} (e : Crossing ι) : Chain L₀ l L →
      IsLevel L' → IsStep L L' e → e.lift ≤ L₀ e.fst e.snd → Chain L₀ (l ++ [e]) L'

variable {L₀ L₁ : ι → ι → ℤ} {l l' : List (Crossing ι)}

theorem Chain.isLevel (h₀ : IsLevel L₀) (h : Chain L₀ l L₁) : IsLevel L₁ := by
  cases h with
  | nil => exact h₀
  | snoc e _ h _ _ => exact h

/-- The crossings of a chain are determined by the levels at its two ends. -/
theorem Chain.mem_iff (h₀ : IsLevel L₀) (h : Chain L₀ l L₁) (e : Crossing ι)
    (he : e.fst ≠ e.snd) :
    e ∈ l ↔ L₁ e.fst e.snd < e.lift ∧ e.lift ≤ L₀ e.fst e.snd := by
  induction h with
  | nil => simp
  | @snoc l L L' f h hL' hs hf ih =>
    have hL := h.isLevel h₀
    obtain ⟨u, v, k⟩ := e
    obtain ⟨a, b, n⟩ := f
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hs
    simp only at *
    rw [List.mem_append, ih, List.mem_singleton, Crossing.mk.injEq]
    by_cases hab : u = a ∧ v = b
    · obtain ⟨rfl, rfl⟩ := hab
      simp only [true_and]
      omega
    · by_cases hba : u = b ∧ v = a
      · obtain ⟨rfl, rfl⟩ := hba
        have h₅ := hL.swap v u h₁
        have h₆ := hL'.swap v u h₁
        have h₇ := h₀.swap v u h₁
        constructor
        · rintro (h | ⟨h, -, -⟩)
          · omega
          · exact absurd h.symm h₁
        · omega
      · rw [h₄ u v he hab hba]
        constructor
        · rintro (h | ⟨rfl, rfl, -⟩)
          · exact h
          · exact absurd ⟨rfl, rfl⟩ hab
        · exact Or.inl

theorem Chain.ne (h : Chain L₀ l L₁) : ∀ e ∈ l, e.fst ≠ e.snd := by
  induction h with
  | nil => simp
  | snoc e _ _ hs _ ih =>
    intro f hf
    rcases List.mem_append.1 hf with hf | hf
    · exact ih f hf
    · rw [List.mem_singleton.1 hf]
      exact hs.ne

theorem Chain.nodup (h₀ : IsLevel L₀) (h : Chain L₀ l L₁) : l.Nodup := by
  induction h with
  | nil => simp
  | snoc e h _ hs _ ih =>
    refine List.nodup_append.2 ⟨ih, by simp, ?_⟩
    rintro f hf g hg rfl
    rw [List.mem_singleton.1 hg] at hf
    have := (h.mem_iff h₀ e hs.ne).1 hf
    have := hs.before
    omega

theorem Chain.split (h : Chain L₀ l L₁) : ∀ l₁ l₂, l = l₁ ++ l₂ →
    ∃ L, Chain L₀ l₁ L := by
  induction h with
  | nil =>
    intro l₁ l₂ h
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 h.symm
    exact ⟨_, .nil⟩
  | snoc e h hL' hs he ih =>
    intro l₁ l₂ hl
    rcases List.eq_nil_or_concat l₂ with rfl | ⟨t, f, rfl⟩
    · rw [List.append_nil] at hl
      subst hl
      exact ⟨_, .snoc e h hL' hs he⟩
    · rw [List.concat_eq_append, ← List.append_assoc] at hl
      exact ih l₁ t (List.append_inj_left' hl rfl)

/-- The levels after the first part of a chain: the crossings of this part have been passed, and the
others have not. -/
theorem Chain.exists_between (h₀ : IsLevel L₀) (h : Chain L₀ l L₁) {l₁ l₂ : List (Crossing ι)}
    (hl : l = l₁ ++ l₂) : ∃ L, Chain L₀ l₁ L ∧ (∀ e ∈ l₁, L e.fst e.snd < e.lift) ∧
      ∀ e ∈ l₂, e.lift ≤ L e.fst e.snd := by
  obtain ⟨L, hL⟩ := h.split l₁ l₂ hl
  refine ⟨L, hL, fun e he ↦ ((hL.mem_iff h₀ e (hL.ne e he)).1 he).1, fun e he ↦ ?_⟩
  have hn := h.ne e (hl ▸ List.mem_append_right _ he)
  have h₁ := (h.mem_iff h₀ e hn).1 (hl ▸ List.mem_append_right _ he)
  by_contra hc
  have h₂ := (hL.mem_iff h₀ e hn).2 ⟨not_le.1 hc, h₁.2⟩
  have hd := h.nodup h₀
  rw [hl] at hd
  exact (List.nodup_append.1 hd).2.2 e h₂ e he rfl

theorem Chain.exists_between' (h₀ : IsLevel L₀) (h : Chain L₀ l L₁) {e f : Crossing ι}
    (hl : [e, f] <+ l) : ∃ l₁ L, l₁ ⊆ l ∧ Chain L₀ l₁ L ∧ L e.fst e.snd < e.lift ∧
      f.lift ≤ L f.fst f.snd := by
  obtain ⟨l₁, l₂, hl, he, hf⟩ := List.cons_sublist_iff.1 hl
  obtain ⟨L, hL, h₁, h₂⟩ := h.exists_between h₀ hl
  exact ⟨l₁, L, hl ▸ List.subset_append_left _ _, hL, h₁ e he, h₂ f (List.singleton_sublist.1 hf)⟩

/-- The crossings of three strands, each two of which cross once. -/
def triangle (a b c : ι) (m n : ℤ) : List (Crossing ι) := [⟨a, b, m⟩, ⟨a, c, m + n⟩, ⟨b, c, n⟩]

/-- If `a` crosses `b` and `b` crosses `c`, then `a` crosses `c` between these two crossings. -/
theorem Chain.eq_triangle (h₀ : IsLevel L₀) (h : Chain L₀ l L₁) (hl : l.length ≤ 3)
    {a b c : ι} {m n : ℤ} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h₁ : ⟨a, b, m⟩ ∈ l) (h₂ : ⟨b, c, n⟩ ∈ l) :
    l = triangle a b c m n ∨ l = (triangle a b c m n).reverse := by
  have h₃ : (⟨a, c, m + n⟩ : Crossing ι) ∈ l := by
    rw [h.mem_iff h₀ _ hac]
    rw [h.mem_iff h₀ _ hab] at h₁
    rw [h.mem_iff h₀ _ hbc] at h₂
    have := h₀.add_le a b c
    have := (h.isLevel h₀).le_add a b c
    simp only at *
    omega
  have h₁₂ : (⟨a, b, m⟩ : Crossing ι) ≠ ⟨b, c, n⟩ := fun h ↦ hab (congrArg Crossing.fst h)
  have h₁₃ : (⟨a, b, m⟩ : Crossing ι) ≠ ⟨a, c, m + n⟩ := fun h ↦ hbc (congrArg Crossing.snd h)
  have h₂₃ : (⟨b, c, n⟩ : Crossing ι) ≠ ⟨a, c, m + n⟩ :=
    fun h ↦ hab (congrArg Crossing.fst h).symm
  have hs : ∀ l₁ l₂, l = l₁ ++ l₂ → (⟨a, c, m + n⟩ ∈ l₁ → ⟨a, b, m⟩ ∈ l₂ → ⟨b, c, n⟩ ∉ l₂) ∧
      (⟨a, c, m + n⟩ ∈ l₂ → ⟨a, b, m⟩ ∈ l₁ → ⟨b, c, n⟩ ∉ l₁) := by
    intro l₁ l₂ hl
    obtain ⟨L, hL', h₅, h₆⟩ := h.exists_between h₀ hl
    have hL := hL'.isLevel h₀
    have := hL.add_le a b c
    have := hL.le_add a b c
    constructor
    · intro x y z
      have := h₅ _ x
      have := h₆ _ y
      have := h₆ _ z
      simp only at *
      omega
    · intro x y z
      have := h₆ _ x
      have := h₅ _ y
      have := h₅ _ z
      simp only at *
      omega
  unfold triangle
  generalize (⟨a, b, m⟩ : Crossing ι) = x at *
  generalize (⟨b, c, n⟩ : Crossing ι) = y at *
  generalize (⟨a, c, m + n⟩ : Crossing ι) = z at *
  clear h
  match l, hl with
  | [], _ => simp at h₁
  | [p], _ => simp_all
  | [p, q], _ => grind
  | [p, q, r], _ =>
    have h₄ := hs [p] [q, r] rfl
    have h₅ := hs [p, q] [r] rfl
    clear hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂ h₃ h₄ h₅
    rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;>
      first
      | exact absurd rfl h₁₂
      | (rcases h₃ with rfl | rfl | rfl <;> simp_all)

/-- The crossings `e` and `f` have no strand in common. -/
def Crossing.Disjoint (e f : Crossing ι) : Prop :=
  e.fst ≠ f.fst ∧ e.fst ≠ f.snd ∧ e.snd ≠ f.fst ∧ e.snd ≠ f.snd

/-- If two crossings with a common strand occur in different orders in two chains of at most three
crossings with the same ends, then both chains are the crossings of three strands. -/
theorem Chain.exists_triangle (h₀ : IsLevel L₀) (h : Chain L₀ l L₁) (h' : Chain L₀ l' L₁)
    (hl : l.length ≤ 3) (hl' : l'.length ≤ 3) {e f : Crossing ι} (he : [e, f] <+ l)
    (hf : [f, e] <+ l') (hd : ¬ e.Disjoint f) :
    ∃ a b c m n, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      (l = triangle a b c m n ∨ l = (triangle a b c m n).reverse) ∧
      (l' = triangle a b c m n ∨ l' = (triangle a b c m n).reverse) := by
  have key : ∀ a b c m n, a ≠ b → b ≠ c → a ≠ c → ⟨a, b, m⟩ ∈ l → ⟨b, c, n⟩ ∈ l →
      ∃ a b c m n, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      (l = triangle a b c m n ∨ l = (triangle a b c m n).reverse) ∧
      (l' = triangle a b c m n ∨ l' = (triangle a b c m n).reverse) := by
    intro a b c m n hab hbc hac h₁ h₂
    refine ⟨a, b, c, m, n, hab, hbc, hac, h.eq_triangle h₀ hl hab hbc hac h₁ h₂,
      h'.eq_triangle h₀ hl' hab hbc hac ?_ ?_⟩
    · rw [h'.mem_iff h₀ _ hab]
      exact (h.mem_iff h₀ _ hab).1 h₁
    · rw [h'.mem_iff h₀ _ hbc]
      exact (h.mem_iff h₀ _ hbc).1 h₂
  have hL₁ := h.isLevel h₀
  have he₀ : e ∈ l := he.subset (by simp)
  have hf₀ : f ∈ l := he.subset (by simp)
  have hne := h.ne e he₀
  have hnf := h.ne f hf₀
  have he₁ := (h.mem_iff h₀ e hne).1 he₀
  have hf₁ := (h.mem_iff h₀ f hnf).1 hf₀
  obtain ⟨l₁, L, hs, hL, h₁, h₂⟩ := h.exists_between' h₀ he
  obtain ⟨l₁', L', hs', hL', h₁', h₂'⟩ := h'.exists_between' h₀ hf
  have mid : ∀ a b m, a ≠ b → (L a b < m ∧ m ≤ L' a b ∨ L' a b < m ∧ m ≤ L a b) →
      (⟨a, b, m⟩ : Crossing ι) ∈ l ∨ (⟨b, a, -m⟩ : Crossing ι) ∈ l := by
    intro a b m hab hm
    have h₃ : ∀ e ∈ l', e ∈ l := fun e he ↦
      (h.mem_iff h₀ e (h'.ne e he)).2 ((h'.mem_iff h₀ e (h'.ne e he)).1 he)
    have h₄ := h₀.swap a b hab
    have h₅ := (hL.isLevel h₀).swap a b hab
    have h₆ := (hL'.isLevel h₀).swap a b hab
    by_cases hc : m ≤ L₀ a b
    · left
      rcases hm with hm | hm
      · exact hs ((hL.mem_iff h₀ _ hab).2 ⟨hm.1, hc⟩)
      · exact h₃ _ (hs' ((hL'.mem_iff h₀ _ hab).2 ⟨hm.1, hc⟩))
    · right
      rcases hm with hm | hm
      · refine h₃ _ (hs' ((hL'.mem_iff h₀ _ hab.symm).2 ?_))
        simp only
        omega
      · refine hs ((hL.mem_iff h₀ _ hab.symm).2 ?_)
        simp only
        omega
  replace hL := hL.isLevel h₀
  replace hL' := hL'.isLevel h₀
  obtain ⟨u, v, k⟩ := e
  obtain ⟨u', v', k'⟩ := f
  simp only [Crossing.Disjoint] at *
  by_cases h₃ : u = u'
  · subst h₃
    by_cases h₄ : v = v'
    · subst h₄
      omega
    have := hL.le_add u v v'
    have := hL'.add_le u v v'
    rcases mid v v' (k' - k) h₄ (by omega) with h₅ | h₅
    · exact key u v v' k (k' - k) hne h₄ hnf he₀ h₅
    · exact key u v' v k' (-(k' - k)) hnf (Ne.symm h₄) hne hf₀ h₅
  by_cases h₄ : v = v'
  · subst h₄
    have := hL.add_le u u' v
    have := hL'.le_add u u' v
    rcases mid u u' (k - k') h₃ (by omega) with h₅ | h₅
    · exact key u u' v (k - k') k' h₃ hnf hne h₅ hf₀
    · exact key u' u v (-(k - k')) k (Ne.symm h₃) hne hnf h₅ he₀
  by_cases h₅ : v = u'
  · subst h₅
    by_cases h₆ : u = v'
    · subst h₆
      have := h₀.swap u v hne
      have := hL₁.swap u v hne
      omega
    exact key u v v' k k' hne hnf h₆ he₀ hf₀
  · have h₆ : u = v' := by tauto
    subst h₆
    exact key u' u v k' k hnf hne (Ne.symm h₅) hf₀ he₀

theorem Chain.lev_eq (h₀ : IsLevel L₀) (h : Chain L₀ l L₁) {a b : ι} {m : ℤ} (hab : a ≠ b)
    (hm : ⟨a, b, m⟩ ∈ l) (hu : ∀ m', ⟨a, b, m'⟩ ∈ l → m' = m) :
    L₀ a b = m ∧ L₁ a b = m - 1 := by
  have h₁ := (h.mem_iff h₀ _ hab).1 hm
  simp only at h₁
  have h₂ := hu (L₀ a b) ((h.mem_iff h₀ _ hab).2 ⟨by simp only; omega, le_rfl⟩)
  have h₃ := hu (L₁ a b + 1) ((h.mem_iff h₀ _ hab).2 (by simp only; omega))
  omega

/-- The action of a list of operators, the first member first. If two lists have the same members,
and any two members that stand in different orders commute, then the lists act in the same way. -/
theorem foldl_eq_of_comm {V E : Type*} (f : V → E → V) : ∀ {l l' : List E}, l.Nodup → l ~ l' →
    (∀ e e', [e, e'] <+ l → [e', e] <+ l' → ∀ v, f (f v e) e' = f (f v e') e) →
    ∀ v, l.foldl f v = l'.foldl f v := by
  intro l l'
  induction l' generalizing l with
  | nil =>
    intro _ hp _ v
    rw [hp.eq_nil]
  | cons x t ih =>
    intro hn hp hc v
    obtain ⟨a, b, rfl⟩ := List.append_of_mem (hp.mem_iff.2 List.mem_cons_self)
    have hp' : a ++ b ~ t := (List.perm_middle.symm.trans hp).cons_inv
    have hn' : (x :: (a ++ b)).Nodup := List.perm_middle.nodup_iff.1 hn
    have hx : ∀ a' : List E, (∀ y ∈ a', ∀ v, f (f v y) x = f (f v x) y) →
        ∀ v, f (a'.foldl f v) x = a'.foldl f (f v x) := by
      intro a'
      induction a' with
      | nil => exact fun _ _ ↦ rfl
      | cons z s ih =>
        intro h v
        rw [List.foldl_cons, List.foldl_cons, ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy),
          h z List.mem_cons_self]
    have h₁ : ∀ y ∈ a, ∀ v, f (f v y) x = f (f v x) y := by
      intro y hy
      refine hc y x ?_ ?_
      · exact (List.singleton_sublist.2 hy).append (List.singleton_sublist.2 List.mem_cons_self)
      · exact (List.singleton_sublist.2 (hp'.mem_iff.1 (List.mem_append_left _ hy))).cons_cons x
    rw [List.foldl_append, List.foldl_cons, hx a h₁, ← List.foldl_append, List.foldl_cons]
    refine ih (List.nodup_cons.1 hn').2 hp' (fun e e' h h' ↦ ?_) _
    exact hc e e' (h.trans ((List.Sublist.refl a).append (List.sublist_cons_self x b)))
      (h'.trans (List.sublist_cons_self x t))

/-- Operators for the crossings, applied along two chains of at most three crossings with the same
ends, give the same result if operators of disjoint crossings commute and if the braid relation
holds for every three strands that occur. -/
theorem Chain.foldl_eq {V : Type*} (f : V → Crossing ι → V) (h₀ : IsLevel L₀)
    (h : Chain L₀ l L₁) (h' : Chain L₀ l' L₁) (hl : l.length ≤ 3) (hl' : l'.length ≤ 3)
    (hf : ∀ e e', e.Disjoint e' → ∀ v, f (f v e) e' = f (f v e') e)
    (ht : ∀ a b c m n, a ≠ b → b ≠ c → a ≠ c → L₀ a b = m ∧ L₁ a b = m - 1 →
      L₀ a c = m + n ∧ L₁ a c = m + n - 1 → L₀ b c = n ∧ L₁ b c = n - 1 →
      ∀ v, (triangle a b c m n).foldl f v =
        (triangle a b c m n).reverse.foldl f v) (v : V) :
    l.foldl f v = l'.foldl f v := by
  by_cases hd : ∀ e e', [e, e'] <+ l → [e', e] <+ l' → e.Disjoint e'
  · refine foldl_eq_of_comm f (h.nodup h₀) ?_ (fun e e' h₁ h₂ ↦ hf e e' (hd e e' h₁ h₂)) v
    rw [List.perm_ext_iff_of_nodup (h.nodup h₀) (h'.nodup h₀)]
    exact fun e ↦ ⟨fun he ↦ (h'.mem_iff h₀ e (h.ne e he)).2 ((h.mem_iff h₀ e (h.ne e he)).1 he),
      fun he ↦ (h.mem_iff h₀ e (h'.ne e he)).2 ((h'.mem_iff h₀ e (h'.ne e he)).1 he)⟩
  · push Not at hd
    obtain ⟨e, e', h₁, h₂, h₃⟩ := hd
    obtain ⟨a, b, c, m, n, hab, hbc, hac, h₄, h₅⟩ := h.exists_triangle h₀ h' hl hl' h₁ h₂ h₃
    have h₆ := ht a b c m n hab hbc hac
      (h.lev_eq h₀ hab (by rcases h₄ with rfl | rfl <;> simp [triangle])
        (by rcases h₄ with rfl | rfl <;> simp [triangle, hbc]))
      (h.lev_eq h₀ hac (by rcases h₄ with rfl | rfl <;> simp [triangle])
        (by rcases h₄ with rfl | rfl <;> simp [triangle, hab, hbc.symm]))
      (h.lev_eq h₀ hbc (by rcases h₄ with rfl | rfl <;> simp [triangle])
        (by rcases h₄ with rfl | rfl <;> simp [triangle, hab.symm])) v
    rcases h₄ with rfl | rfl <;> rcases h₅ with rfl | rfl
    · rfl
    · exact h₆
    · exact h₆.symm
    · rfl

/-- Figure 1(d), (e): in a chain of three crossings `a` crosses `c`. If the first crossing is that
of `a` and `b`, and in another chain with the same ends the first crossing is that of `c` and `b`,
then `b` lies between `a` and `c`, and the two chains are the two orders of the crossings. -/
theorem Chain.eq_triangle_of_head (h₀ : IsLevel L₀) {e e' : Crossing ι} (h : Chain L₀ (e :: l) L₁)
    (h' : Chain L₀ (e' :: l') L₁) (hl : (e :: l).length ≤ 3) (hl' : (e' :: l').length ≤ 3)
    {a b c : ι} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (hk : L₁ a c = L₀ a c - 1)
    (he : e.fst = a ∧ e.snd = b ∨ e.fst = b ∧ e.snd = a)
    (he' : e'.fst = c ∧ e'.snd = b ∨ e'.fst = b ∧ e'.snd = c) :
    ∃ m n, m + n = L₀ a c ∧ e :: l = triangle a b c m n ∧
      e' :: l' = (triangle a b c m n).reverse := by
  have tr : ∀ f, f ∈ e :: l ↔ f ∈ e' :: l' := fun f ↦
    ⟨fun hf ↦ (h'.mem_iff h₀ f (h.ne f hf)).2 ((h.mem_iff h₀ f (h.ne f hf)).1 hf),
      fun hf ↦ (h.mem_iff h₀ f (h'.ne f hf)).2 ((h'.mem_iff h₀ f (h'.ne f hf)).1 hf)⟩
  have hm : (⟨a, c, L₀ a c⟩ : Crossing ι) ∈ e :: l :=
    (h.mem_iff h₀ _ hac).2 (by simp only; omega)
  have hm' := (tr _).1 hm
  have m₁ : e ∈ e :: l := List.mem_cons_self
  have m₂ : e' ∈ e' :: l' := List.mem_cons_self
  have m₃ := (tr _).2 m₂
  have m₄ := (tr _).1 m₁
  obtain ⟨u, v, m⟩ := e
  obtain ⟨u', v', n⟩ := e'
  simp only at he he'
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- `a` crosses `b` and `c` crosses `b`
    rcases h.eq_triangle h₀ hl hac hbc.symm hab hm m₃ with h₁ | h₁ <;>
      simp [triangle, hbc, hac] at h₁
  · -- `a` crosses `b` and `b` crosses `c`
    have key := h.eq_triangle h₀ hl hab hbc hac m₁ m₃
    have key' := h'.eq_triangle h₀ hl' hab hbc hac m₄ m₂
    have h₂ : (⟨u, v', m + n⟩ : Crossing ι) ∈ (⟨u, u', m⟩ :: l) := by
      rcases key with h₁ | h₁ <;> rw [h₁] <;> simp [triangle]
    have h₃ := (h.mem_iff h₀ _ hac).1 h₂
    simp only at h₃
    refine ⟨m, n, by omega, ?_, ?_⟩
    · rcases key with h₁ | h₁
      · exact h₁
      · simp [triangle, hab] at h₁
    · rcases key' with h₁ | h₁
      · simp [triangle, hab.symm] at h₁
      · exact h₁
  · -- `b` crosses `a` and `c` crosses `b`
    have h₂ := h.eq_triangle h₀ hl hbc.symm hab.symm hac.symm m₃ m₁
    have h₃ : (⟨u', v, n + m⟩ : Crossing ι) ∈ (⟨v', v, m⟩ :: l) := by
      rcases h₂ with h₁ | h₁ <;> rw [h₁] <;> simp [triangle]
    have h₄ := (h.mem_iff h₀ _ hac.symm).1 h₃
    have h₅ := h₀.swap _ _ hac
    have h₆ := (h.isLevel h₀).swap _ _ hac
    simp only at h₄
    omega
  · -- `b` crosses `a` and `b` crosses `c`
    rcases h'.eq_triangle h₀ hl' hab.symm hac hbc m₄ hm' with h₁ | h₁ <;>
      simp [triangle, hab.symm, hac.symm] at h₁

end Chains
end Coulomb

end
