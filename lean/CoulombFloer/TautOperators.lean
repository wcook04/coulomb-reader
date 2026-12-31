/-
Copyright (c) 2026 Will Cook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Cook
-/
module

public import CoulombFloer.KLRW
public import CoulombFloer.DiagramLaws
public import CoulombFloer.CrossingOperators

/-!
# The operators of taut chains

A chain of elementary diagrams without dots that draws a taut diagram acts by the operators of its
crossings, moved to the bottom, followed by concatenation with the diagram. The crossings form a
chain of levels, which is determined by the diagram up to the order of its members.

## Main definitions

* `Coulomb.moveOp`: the operator of a diagram with at most one crossing.
* `Coulomb.pathOp`: the operator of a chain of elementary diagrams.
* `Coulomb.pathDiag`, `Coulomb.pathCross`: the diagram that a chain draws, and the number of its
  crossings.

## Main statements

* `Coulomb.pathOp_transl`: the operator of a taut chain.
* `Coulomb.pathOp_eq_of_isTaut`: chains for the same taut diagram with at most three crossings have
  the same operator, if the diagram is not special. This is the triple-point move.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Coulomb

variable {G : FramedQuiver} {K : Type} [Field K] (y : Strand G → K) (η ħ : K)

/-! ### One elementary diagram -/

theorem transl_transl (D E : Diag G) (v : DiagSpace G K) :
    transl E (transl D v) = transl (D.comp E) v := by
  have h : transl E ∘ₗ transl D = (transl (D.comp E) : DiagSpace G K →ₗ[K] _) :=
    linearMap_ext_vec fun X ↦ by simp [Diag.comp_assoc]
  exact LinearMap.congr_fun h v

@[simp] theorem transl_one (v : DiagSpace G K) : transl Diag.one v = v := by
  have h : transl Diag.one = (LinearMap.id : DiagSpace G K →ₗ[K] _) :=
    linearMap_ext_vec fun X ↦ by simp
  exact LinearMap.congr_fun h v

/-- The operator of a crossing moves through a diagram. -/
theorem crossOp_transl (P : Diag G) {u v : Pt G} (huv : u ≠ v) (k : ℤ) (x : DiagSpace G K) :
    crossOp y η ħ ⟨P.actPt u, P.actPt v, k⟩ (transl P x) =
      transl P (crossOp y η ħ ⟨u, v, k + P.windPt u - P.windPt v⟩ x) := by
  suffices h : crossOp y η ħ ⟨P.actPt u, P.actPt v, k⟩ ∘ₗ transl P =
      transl P ∘ₗ crossOp y η ħ ⟨u, v, k + P.windPt u - P.windPt v⟩ from LinearMap.congr_fun h x
  refine linearMap_ext_vec fun X ↦ ?_
  by_cases h : Pt.Same u v
  · obtain ⟨p, q, rfl, rfl, h'⟩ := h.exists_eq
    have hpq : p ≠ q := fun e ↦ huv (congrArg _ e)
    have h₁ := X.val_comp y P (.inl p)
    have h₂ := X.val_comp y P (.inl q)
    simp only [Diag.actPt_inl] at h₁ h₂
    simp only [Diag.actPt_inl, Diag.windPt_inl]
    rw [crossOp_same y η ħ h', crossOp_same y η ħ (by exact h')]
    simp only [LinearMap.comp_apply, transl_vec, reflectOp_vec, map_smul, map_add, h₁, h₂,
      Diag.comp_assoc, P.comp_reflect h' hpq]
  · have h' : ¬ Pt.Same (P.actPt u) (P.actPt v) := by
      rcases u with p | r <;> rcases v with q | s <;> exact h
    have ha : Pt.Arrow (P.actPt u) (P.actPt v) ↔ Pt.Arrow u v := by
      rcases u with p | r <;> rcases v with q | s <;> exact Iff.rfl
    rw [crossOp_of_not_same y η ħ (e := ⟨u, v, _⟩) h,
      crossOp_of_not_same y η ħ (e := ⟨P.actPt u, P.actPt v, k⟩) h']
    simp only [LinearMap.comp_apply, transl_vec, mulOp_vec, map_smul, crossCoef, X.val_comp y P]
    by_cases h₁ : Pt.Arrow u v
    · simp only [h₁, ha.2 h₁, ite_true]
    · simp only [h₁, mt ha.1 h₁, ite_false]

open Classical in
/-- The operator of a diagram with at most one crossing: the operator of the crossing, followed by
concatenation. -/
def moveOp (c c' : Config G) (D : Diag G) : DiagSpace G K →ₗ[K] DiagSpace G K :=
  if h : ∃ x : Pt G × Pt G, x.1 ≠ x.2 ∧ D.lev c' x.1 x.2 = c.lev x.1 x.2 - 1 then
    transl D ∘ₗ crossOp y η ħ ⟨h.choose.1, h.choose.2, c.lev h.choose.1 h.choose.2⟩
  else transl D

variable {c c' : Config G}

theorem moveOp_of_totalCross {D : Diag G} (h : D.totalCross c c' = 0) :
    moveOp y η ħ c c' D = transl D := by
  refine dite_eq_right ?_
  rintro ⟨⟨u, v⟩, -, h₁⟩
  have h₂ := D.crossPt_le c c' u v
  simp only [Diag.crossPt] at h₁ h₂
  omega

theorem moveOp_of_lev {D : Diag G} (h : D.totalCross c c' ≤ 1) {u v : Pt G} (huv : u ≠ v)
    (h' : D.lev c' u v = c.lev u v - 1) :
    moveOp y η ħ c c' D = transl D ∘ₗ crossOp y η ħ ⟨u, v, c.lev u v⟩ := by
  have hx : ∃ x : Pt G × Pt G, x.1 ≠ x.2 ∧ D.lev c' x.1 x.2 = c.lev x.1 x.2 - 1 :=
    ⟨(u, v), huv, h'⟩
  have h₁ := hx.choose_spec
  have h₂ : hx.choose = (u, v) := by
    generalize hx.choose = x at h₁
    obtain ⟨u', v'⟩ := x
    simp only at h₁
    have h₃ := c.isLevel.swap u v huv
    have h₄ := (D.isLevel c').swap u v huv
    by_contra hne
    rw [Prod.mk.injEq] at hne
    by_cases hs : u' = v ∧ v' = u
    · obtain ⟨rfl, rfl⟩ := hs
      omega
    · have := D.crossPt_add_crossPt_le c c' hne hs huv h₁.1
      simp only [Diag.crossPt] at this
      omega
  unfold moveOp
  rw [dite_eq_left hx, h₂]

/-- The same after a diagram `P`, with the crossing moved to the bottom of `P`. -/
theorem moveOp_transl {c'' : Config G} (P : Diag G) {D : Diag G} (h : D.totalCross c' c'' ≤ 1)
    {u v : Pt G} (huv : u ≠ v)
    (h' : D.lev c'' (P.actPt u) (P.actPt v) = c'.lev (P.actPt u) (P.actPt v) - 1)
    (x : DiagSpace G K) : moveOp y η ħ c' c'' D (transl P x) =
      transl (P.comp D) (crossOp y η ħ ⟨u, v, P.lev c' u v⟩ x) := by
  rw [moveOp_of_lev y η ħ h (P.actPt_injective.ne huv) h', LinearMap.comp_apply,
    crossOp_transl y η ħ P huv, transl_transl]
  rfl

/-! ### Chains of elementary diagrams -/

/-- The operator of an elementary diagram. -/
def genOp : ∀ {c c' : Config G}, Gen c c' → DiagSpace G K →ₗ[K] DiagSpace G K
  | _, _, .dot _ p => mulOp fun X ↦ X.val y (.inl p)
  | c, c', .move D _ => moveOp y η ħ c c' D

/-- The operator of a chain of elementary diagrams. -/
def pathOp {c c' : Config G} (w : Quiver.Path c c') : DiagSpace G K →ₗ[K] DiagSpace G K :=
  Quiver.Path.rec (motive := fun _ _ ↦ DiagSpace G K →ₗ[K] DiagSpace G K) LinearMap.id
    (fun _ g f ↦ genOp y η ħ g ∘ₗ f) w

/-- The diagram of an elementary diagram, without its dot. -/
def genDiag : ∀ {c c' : Config G}, Gen c c' → Diag G
  | _, _, .dot _ _ => Diag.one
  | _, _, .move D _ => D

/-- The taut diagram that a chain draws after straightening, without its dots. -/
def pathDiag {c c' : Config G} (w : Quiver.Path c c') : Diag G :=
  Quiver.Path.rec (motive := fun _ _ ↦ Diag G) Diag.one (fun _ g D ↦ D.comp (genDiag g)) w

/-- The number of all crossings of a chain. -/
def pathCross {c c' : Config G} (w : Quiver.Path c c') : ℕ :=
  Quiver.Path.rec (motive := fun _ _ ↦ ℕ) 0
    (fun {c' c''} _ g n ↦ n + (genDiag g).totalCross c' c'') w

/-- An elementary diagram that is not a dot. -/
def IsMove : ∀ {c c' : Config G}, Gen c c' → Prop
  | _, _, .dot _ _ => False
  | _, _, .move _ _ => True

/-- A chain without dots. -/
def Dotless {c c' : Config G} (w : Quiver.Path c c') : Prop :=
  Quiver.Path.rec (motive := fun _ _ ↦ Prop) True (fun _ g P ↦ P ∧ IsMove g) w

theorem pathOp_comp {c c' c'' : Config G} (v : Quiver.Path c c') (w : Quiver.Path c' c'') :
    pathOp y η ħ (v.comp w) = pathOp y η ħ w ∘ₗ pathOp y η ħ v := by
  induction w with
  | nil => rfl
  | cons w g ih =>
    change genOp y η ħ g ∘ₗ pathOp y η ħ (v.comp w) = _
    rw [ih]
    rfl

theorem pathDiag_comp {c c' c'' : Config G} (v : Quiver.Path c c') (w : Quiver.Path c' c'') :
    pathDiag (v.comp w) = (pathDiag v).comp (pathDiag w) := by
  induction w with
  | nil => exact (Diag.comp_one _).symm
  | cons w g ih =>
    change (pathDiag (v.comp w)).comp (genDiag g) = _
    rw [ih, Diag.comp_assoc]
    rfl

theorem pathCross_comp {c c' c'' : Config G} (v : Quiver.Path c c') (w : Quiver.Path c' c'') :
    pathCross (v.comp w) = pathCross v + pathCross w := by
  induction w with
  | nil => rfl
  | cons w g ih =>
    change pathCross (v.comp w) + _ = _
    rw [ih, add_assoc]
    rfl

theorem dotless_comp {c c' c'' : Config G} (v : Quiver.Path c c') (w : Quiver.Path c' c'') :
    Dotless (v.comp w) ↔ Dotless v ∧ Dotless w := by
  induction w with
  | nil => exact (and_iff_left trivial).symm
  | cons w g ih => exact (and_congr_left' ih).trans and_assoc

theorem totalCross_pathDiag_le (w : Quiver.Path c c') :
    (pathDiag w).totalCross c c' ≤ pathCross w := by
  induction w with
  | nil => exact (Diag.totalCross_one c).le
  | cons w g ih =>
    exact ((pathDiag w).totalCross_comp_le (genDiag g) _ _ _).trans (Nat.add_le_add_right ih _)

/-- What it means that a chain draws a taut diagram. -/
theorem Word.IsTaut.path {w : Word c c'} {D : Diag G} {k : ℕ} (h : w.IsTaut D k) :
    Dotless w ∧ pathDiag w = D ∧ pathCross w = k ∧ D.totalCross c c' = k := by
  induction h with
  | nil => exact ⟨trivial, rfl, rfl, Diag.totalCross_one _⟩
  | cons w D E k h _ ht ih =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := ih
    refine ⟨⟨h₁, trivial⟩, congrArg (fun D ↦ D.comp E) h₂,
      congrArg (fun n ↦ n + E.totalCross _ _) h₃, ?_⟩
    rw [ht, h₄]

/-- Operators of crossings, applied one after the other. -/
def crossOps (l : List (Crossing (Pt G))) (x : DiagSpace G K) : DiagSpace G K :=
  l.foldl (fun x e ↦ crossOp y η ħ e x) x

/-- A chain without dots and bigons acts by its crossings, moved to the bottom, followed by
concatenation. Here the chain stands on top of a diagram `P`. -/
theorem pathOp_transl {c₀ : Config G} (w : Quiver.Path c c') (hw : Dotless w) (P : Diag G)
    {l : List (Crossing (Pt G))} (hl : Chain c₀.lev l (P.lev c))
    (ht : (P.comp (pathDiag w)).totalCross c₀ c' = P.totalCross c₀ c + pathCross w) :
    ∃ l', l'.length = pathCross w ∧ Chain c₀.lev (l ++ l') ((P.comp (pathDiag w)).lev c') ∧
      ∀ x, pathOp y η ħ w (transl P x) =
        transl (P.comp (pathDiag w)) (crossOps y η ħ l' x) := by
  induction w with
  | nil =>
    refine ⟨[], rfl, ?_, fun x ↦ ?_⟩
    · rw [List.append_nil]
      exact (P.comp_one).symm ▸ hl
    · change transl P x = transl (P.comp Diag.one) x
      rw [Diag.comp_one]
  | @cons c₁ c₂ w g ih =>
    cases g with
    | dot => exact hw.2.elim
    | move E h =>
      set Q := P.comp (pathDiag w) with hQ
      have e₁ : P.comp (pathDiag (w.cons (Gen.move E h))) = Q.comp E :=
        (P.comp_assoc (pathDiag w) E).symm
      have e₂ : pathCross (w.cons (Gen.move E h)) = pathCross w + E.totalCross c₁ c₂ := rfl
      rw [e₁, e₂] at ht
      rw [e₁, e₂]
      have a₁ := Q.totalCross_comp_le E c₀ c₁ c₂
      have a₂ := P.totalCross_comp_le (pathDiag w) c₀ c c₁
      have a₃ := totalCross_pathDiag_le w
      rw [← hQ] at a₂
      obtain ⟨l', h₁, h₂, h₃⟩ := ih hw.1 (by omega)
      have ht' : (Q.comp E).totalCross c₀ c₂ = Q.totalCross c₀ c₁ + E.totalCross c₁ c₂ := by omega
      have e₃ : ∀ x, pathOp y η ħ (w.cons (Gen.move E h)) (transl P x) =
          moveOp y η ħ c₁ c₂ E (transl Q (crossOps y η ħ l' x)) := fun x ↦
        congrArg (moveOp y η ħ c₁ c₂ E) (h₃ x)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h₀ | h₀
      · refine ⟨l', by omega, ?_, fun x ↦ ?_⟩
        · have : (Q.comp E).lev c₂ = Q.lev c₁ := by
            ext u v
            refine Q.lev_comp_of_crossPt E c₁ c₂ ?_
            have := E.crossPt_le c₁ c₂ (Q.actPt u) (Q.actPt v)
            omega
          rwa [this]
        · rw [e₃, moveOp_of_totalCross y η ħ h₀, transl_transl]
      · obtain ⟨u, v, huv, h₄⟩ := Diag.exists_of_totalCross h₀
        obtain ⟨u, rfl⟩ := Q.actPt_bijective.2 u
        obtain ⟨v, rfl⟩ := Q.actPt_bijective.2 v
        replace huv : u ≠ v := fun e ↦ huv (congrArg _ e)
        have h₅ := Q.isStep_comp E h huv h₄
        refine ⟨l' ++ [⟨u, v, Q.lev c₁ u v⟩], ?_, ?_, fun x ↦ ?_⟩
        · rw [List.length_append, h₁, h₀]
          rfl
        · rw [← List.append_assoc]
          exact .snoc _ h₂ ((Q.comp E).isLevel c₂) h₅ (Diag.lev_le_of_taut ht' h₅.after)
        · rw [e₃, moveOp_transl y η ħ Q h huv h₄, crossOps, crossOps, List.foldl_append]
          rfl

theorem chain_nil (c : Config G) : Chain c.lev [] ((Diag.one : Diag G).lev c) := by
  rw [Diag.lev_one]
  exact .nil

/-- The operator of a chain that draws a taut diagram. -/
theorem Word.IsTaut.exists_chain {w : Word c c'} {D : Diag G} {k : ℕ} (h : w.IsTaut D k) :
    ∃ l, l.length = k ∧ Chain c.lev l (D.lev c') ∧
      ∀ x, pathOp y η ħ w x = transl D (crossOps y η ħ l x) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h.path
  obtain ⟨l, a₁, a₂, a₃⟩ :=
    pathOp_transl (c := c) (c' := c') y η ħ w h₁ Diag.one (chain_nil c) (by
      rw [Diag.one_comp, Diag.totalCross_one, h₂, h₃, h₄, zero_add])
  rw [Diag.one_comp, h₂] at a₂ a₃
  exact ⟨l, a₁.trans h₃, a₂, fun x ↦ by simpa using a₃ x⟩

theorem crossesRight_iff_lev {D : Diag G} {p q : Strand G} :
    D.CrossesRight c c' p q ↔ D.lev c' (.inl p) (.inl q) = c.lev (.inl p) (.inl q) - 1 := by
  rw [Diag.lev_inl_inl]
  rfl

/-- Isotopies and the triple-point moves without a correction term: two chains that draw the same
taut diagram with at most three crossings have the same operator, if the diagram does not contain a
triple of Figure 1(d), (e). -/
theorem pathOp_eq_of_isTaut (hy : Function.Injective y) {w w' : Word c c'} {D : Diag G} {k : ℕ}
    (hk : k ≤ 3) (h : w.IsTaut D k) (h' : w'.IsTaut D k) (hs : ¬ D.Special c c') :
    pathOp y η ħ w = pathOp y η ħ w' := by
  obtain ⟨l, h₁, h₂, h₃⟩ := h.exists_chain y η ħ
  obtain ⟨l', h₁', h₂', h₃'⟩ := h'.exists_chain y η ħ
  refine LinearMap.ext fun x ↦ ?_
  rw [h₃, h₃']
  refine congrArg _ (Chain.foldl_eq _ c.isLevel h₂ h₂' (h₁.trans_le hk) (h₁'.trans_le hk)
    (fun e f hd v ↦ LinearMap.congr_fun (crossOp_comm y η ħ hd) v) ?_ x)
  intro a b d m n hab hbd had h₄ h₅ h₆ v
  refine LinearMap.congr_fun (crossOp_triangle y η ħ hy hab hbd had m n fun hs' hs'' ↦ ?_) v
  obtain ⟨p, q, rfl, rfl, hpq⟩ := hs'.exists_eq
  by_contra hc
  refine hs ⟨p, q, fun e ↦ had (congrArg _ e), hpq.symm, crossesRight_iff_lev.2 (by omega), ?_⟩
  rcases b with s | r
  · refine .inl ⟨s, ?_, crossesRight_iff_lev.2 (by omega), crossesRight_iff_lev.2 (by omega)⟩
    have : G.arr p.1 s.1 ∨ G.arr s.1 q.1 := by
      by_contra hc'
      exact hc ⟨fun h ↦ hc' (.inl h), fun h ↦ hc' (.inr h)⟩
    rw [hpq] at this
    exact this.symm
  · refine .inr ⟨r, ?_, ?_, ?_⟩
    · have : G.redLab r = q.1 := by
        by_contra hc'
        exact hc ⟨fun h ↦ h, hc'⟩
      rw [this, hpq]
    · have := D.lev_inl_inr c' p r
      have e : c.lev (.inl p) (.inr r) = level (c.ang p - G.redAng r) := rfl
      omega
    · have := D.lev_inl_inr c' q r
      have e : c.lev (.inl q) (.inr r) = level (c.ang q - G.redAng r) := rfl
      have := c.isLevel.swap _ _ hbd
      have := (D.isLevel c').swap _ _ hbd
      omega

end Coulomb

end
