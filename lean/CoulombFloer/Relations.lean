/-
Copyright (c) 2026 Will Cook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Cook
-/
module

public import CoulombFloer.KLRWLift
public import CoulombFloer.TautOperators

/-!
# The relations of the KLRW category hold for the operators

The operators of the elementary diagrams satisfy the relations of Figure 1. So they define a functor
from the KLRW category to vector spaces.

## Main definitions

* `Coulomb.DiagCat`: the target category; the morphisms are linear maps of the vector space with the
  basis of all taut diagrams.
* `Coulomb.repOver`: the functor, over a field with one element for each strand.

## Main statements

* `Coulomb.dot_right_op`, `Coulomb.dot_left_op`: Figure 1(g), (f).
* `Coulomb.bigon_same_op`, `Coulomb.bigon_scalar_op`: Figure 1(a), and (b), (c).
* `Coulomb.braid_op`: Figure 1(d), (e).
* `Coulomb.pathEval_rel`: all relations hold for the operators.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Coulomb

variable {G : FramedQuiver} {K : Type} [Field K] (y : Strand G → K) (η ħ : K)
  {c c' c'' : Config G}

/-! ### The operators satisfy the relations -/

theorem pathOp_word_comp (v : Word c c') (w : Word c' c'') :
    pathOp y η ħ (v ≫ w) = pathOp y η ħ w ∘ₗ pathOp y η ħ v := pathOp_comp y η ħ v w

theorem pathOp_dotW (c : Config G) (p : Strand G) :
    pathOp y η ħ (dotW c p) = mulOp fun X ↦ X.val y (.inl p) := rfl

theorem pathOp_moveW (D : Diag G) (h : D.totalCross c c' ≤ 1) :
    pathOp y η ħ (moveW D h) = moveOp y η ħ c c' D := rfl

/-- A dot moves along its strand. -/
theorem dot_transl (D : Diag G) (p : Strand G) :
    mulOp (fun X ↦ X.val y (.inl (D.act p))) ∘ₗ transl D =
      transl D ∘ₗ mulOp fun X ↦ X.val y (.inl p) := by
  refine linearMap_ext_vec fun X ↦ ?_
  have := X.val_comp y D (.inl p)
  rw [Diag.actPt_inl] at this
  simp only [LinearMap.comp_apply, transl_vec, mulOp_vec, map_smul, this]

theorem dot_comm (p q : Strand G) :
    mulOp (fun X ↦ X.val y (.inl p)) ∘ₗ mulOp (fun X ↦ X.val y (.inl q)) =
      mulOp (fun X ↦ X.val y (.inl q)) ∘ₗ mulOp fun X ↦ X.val y (.inl p) := by
  refine linearMap_ext_vec fun X ↦ ?_
  simp only [LinearMap.comp_apply, mulOp_vec, map_smul]
  module

/-- A dot moves through a diagram in which its strand crosses no strand of its own label. -/
theorem dot_slide_op {D : Diag G} (h : D.totalCross c c' ≤ 1) {p : Strand G}
    (hp : ∀ q, q ≠ p → q.1 = p.1 → D.cross c c' p q = 0) :
    moveOp y η ħ c c' D ∘ₗ mulOp (fun X ↦ X.val y (.inl p)) =
      mulOp (fun X ↦ X.val y (.inl (D.act p))) ∘ₗ moveOp y η ħ c c' D := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h₀ | h₀
  · rw [moveOp_of_totalCross y η ħ h₀, dot_transl]
  · obtain ⟨u, v, huv, h₄⟩ := Diag.exists_of_totalCross h₀
    rw [moveOp_of_lev y η ħ h huv h₄, ← LinearMap.comp_assoc, dot_transl, LinearMap.comp_assoc,
      LinearMap.comp_assoc]
    congr 1
    by_cases hs : Pt.Same u v
    · obtain ⟨a, b, rfl, rfl, hab⟩ := hs.exists_eq
      have h₅ : D.cross c c' a b ≠ 0 := by
        rw [← D.crossPt_inl_inl, Diag.crossPt]
        omega
      have hpa : p ≠ a := by
        rintro rfl
        exact h₅ (hp b (fun e ↦ huv (congrArg _ e.symm)) hab)
      have hpb : p ≠ b := by
        rintro rfl
        rw [D.cross_comm'] at h₅
        exact h₅ (hp a (fun e ↦ huv (congrArg _ e)) hab.symm)
      rw [crossOp_same y η ħ hab]
      exact (mulOp_reflectOp y ħ fun X ↦ X.val_reflect_of_ne y hab _
        (fun e ↦ hpa (Sum.inl.inj e)) (fun e ↦ hpb (Sum.inl.inj e))).symm
    · rw [crossOp_of_not_same y η ħ (e := ⟨u, v, _⟩) hs]
      refine linearMap_ext_vec fun X ↦ ?_
      simp only [LinearMap.comp_apply, mulOp_vec, map_smul]
      module

theorem transl_reflect_comp (D : Diag G) (c : Config G) (i : Fin G.n) (α β : Fin (G.d i)) :
    transl D ∘ₗ transl (.reflect ⟨i, α⟩ ⟨i, β⟩ (c.lev (.inl ⟨i, α⟩) (.inl ⟨i, β⟩))) =
      (transl (D.resolve c i α β) : DiagSpace G K →ₗ[K] _) := by
  rw [← D.reflect_comp c i α β]
  exact LinearMap.ext fun x ↦ transl_transl _ _ x

/-- Figure 1(g). -/
theorem dot_right_op (hy : Function.Injective y) {D : Diag G} (h : D.totalCross c c' ≤ 1)
    {i : Fin G.n} {α β : Fin (G.d i)} (hαβ : α ≠ β) (hc : D.CrossesRight c c' ⟨i, α⟩ ⟨i, β⟩) :
    moveOp y η ħ c c' D ∘ₗ mulOp (fun X ↦ X.val y (.inl ⟨i, α⟩)) =
      mulOp (fun X ↦ X.val y (.inl (D.act ⟨i, α⟩))) ∘ₗ moveOp y η ħ c c' D +
        ħ • moveOp y η ħ c c' (D.resolve c i α β) := by
  have hne : (⟨i, α⟩ : Strand G) ≠ ⟨i, β⟩ := fun e ↦ hαβ (eq_of_heq (Sigma.mk.inj e).2)
  have h₀ := Diag.resolve_totalCross (le_antisymm h
    (hc.cross_eq_one.symm.trans_le (D.cross_le_totalCross c c' _ _))) hαβ hc
  rw [moveOp_of_totalCross y η ħ h₀, moveOp_of_lev y η ħ h (fun e ↦ hne (Sum.inl.inj e))
    (crossesRight_iff_lev.1 hc),
    crossOp_same y η ħ (p := ⟨i, α⟩) (q := ⟨i, β⟩) rfl, LinearMap.comp_assoc,
    reflectOp_dot_right y ħ hy (p := ⟨i, α⟩) (q := ⟨i, β⟩) rfl hne,
    ← LinearMap.comp_assoc, dot_transl, LinearMap.comp_add,
    LinearMap.comp_smul, transl_reflect_comp, LinearMap.comp_assoc]

/-- Figure 1(f). -/
theorem dot_left_op (hy : Function.Injective y) {D : Diag G} (h : D.totalCross c c' ≤ 1)
    {i : Fin G.n} {α β : Fin (G.d i)} (hαβ : α ≠ β) (hc : D.CrossesRight c c' ⟨i, α⟩ ⟨i, β⟩) :
    mulOp (fun X ↦ X.val y (.inl (D.act ⟨i, β⟩))) ∘ₗ moveOp y η ħ c c' D =
      moveOp y η ħ c c' D ∘ₗ mulOp (fun X ↦ X.val y (.inl ⟨i, β⟩)) +
        ħ • moveOp y η ħ c c' (D.resolve c i α β) := by
  have hne : (⟨i, α⟩ : Strand G) ≠ ⟨i, β⟩ := fun e ↦ hαβ (eq_of_heq (Sigma.mk.inj e).2)
  have h₀ := Diag.resolve_totalCross (le_antisymm h
    (hc.cross_eq_one.symm.trans_le (D.cross_le_totalCross c c' _ _))) hαβ hc
  rw [moveOp_of_totalCross y η ħ h₀, moveOp_of_lev y η ħ h (fun e ↦ hne (Sum.inl.inj e))
    (crossesRight_iff_lev.1 hc),
    crossOp_same y η ħ (p := ⟨i, α⟩) (q := ⟨i, β⟩) rfl, ← LinearMap.comp_assoc, dot_transl,
    LinearMap.comp_assoc, reflectOp_dot_left y ħ hy (p := ⟨i, α⟩) (q := ⟨i, β⟩) rfl hne,
    LinearMap.comp_add,
    LinearMap.comp_smul, transl_reflect_comp, LinearMap.comp_assoc]

/-- Two strands that cross once cross in one of the two directions. -/
theorem lev_of_crossPt {D : Diag G} {u v : Pt G} (h : D.crossPt c c' u v = 1) :
    u ≠ v ∧ (D.lev c' u v = c.lev u v - 1 ∨ D.lev c' v u = c.lev v u - 1) := by
  have huv : u ≠ v := by
    rintro rfl
    simp [Diag.crossPt, Diag.lev, Config.lev, level_zero] at h
  have h₁ := c.isLevel.swap u v huv
  have h₂ := (D.isLevel c').swap u v huv
  unfold Diag.crossPt at h
  exact ⟨huv, by omega⟩

/-- A bigon: two strands cross and cross back. -/
theorem bigon_op {D E : Diag G} (h : D.totalCross c c' ≤ 1) (h' : E.totalCross c' c'' ≤ 1)
    (h0 : (D.comp E).totalCross c c'' = 0) {u v : Pt G} (huv : u ≠ v)
    (hD : D.lev c' u v = c.lev u v - 1) :
    moveOp y η ħ c' c'' E ∘ₗ moveOp y η ħ c c' D = transl (D.comp E) ∘ₗ
      crossOp y η ħ ⟨v, u, -c.lev u v⟩ ∘ₗ crossOp y η ħ ⟨u, v, c.lev u v⟩ := by
  have h₁ := (D.comp E).crossPt_le c c'' v u
  have h₂ := D.lev_comp E c'' v u
  have h₃ : D.lev c' v u = c'.lev (D.actPt v) (D.actPt u) + D.windPt v - D.windPt u := rfl
  have h₄ := (D.isLevel c').swap u v huv
  have h₅ := c.isLevel.swap u v huv
  have h₆ : D.lev c' v u = -c.lev u v := by omega
  simp only [Diag.crossPt] at h₁
  rw [moveOp_of_lev y η ħ h huv hD]
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.comp_apply]
  rw [moveOp_transl y η ħ D h' huv.symm (by omega), h₆]

/-- Figure 1(a). -/
theorem bigon_same_op {D E : Diag G} (h : D.totalCross c c' ≤ 1) (h' : E.totalCross c' c'' ≤ 1)
    (h0 : (D.comp E).totalCross c c'' = 0) {p q : Strand G} (hl : p.1 = q.1)
    (hD : D.cross c c' p q = 1) :
    moveOp y η ħ c' c'' E ∘ₗ moveOp y η ħ c c' D = 0 := by
  rw [← D.crossPt_inl_inl] at hD
  obtain ⟨hne, hD | hD⟩ := lev_of_crossPt hD
  · rw [bigon_op y η ħ h h' h0 hne hD, crossOp_same y η ħ hl, crossOp_same y η ħ hl.symm,
      reflectOp_reflectOp y ħ hl.symm (fun e ↦ hne (congrArg _ e)), LinearMap.comp_zero]
  · rw [bigon_op y η ħ h h' h0 hne.symm hD, crossOp_same y η ħ hl, crossOp_same y η ħ hl.symm,
      reflectOp_reflectOp y ħ hl (fun e ↦ hne (congrArg _ e.symm)), LinearMap.comp_zero]

/-- A bigon between strands with different labels, or with a red strand. -/
theorem bigon_scalar_op {D E : Diag G} (h : D.totalCross c c' ≤ 1) (h' : E.totalCross c' c'' ≤ 1)
    (h0 : (D.comp E).totalCross c c'' = 0) {u v : Pt G} (hs : ¬ Pt.Same u v)
    (hD : D.crossPt c c' u v = 1) :
    moveOp y η ħ c' c'' E ∘ₗ moveOp y η ħ c c' D = transl (D.comp E) ∘ₗ
      mulOp fun X ↦ crossCoef y η ⟨u, v, 0⟩ X * crossCoef y η ⟨v, u, 0⟩ X := by
  obtain ⟨hne, hD | hD⟩ := lev_of_crossPt hD
  · rw [bigon_op y η ħ h h' h0 hne hD, crossOp_of_not_same y η ħ (e := ⟨u, v, _⟩) hs,
      crossOp_of_not_same y η ħ (e := ⟨v, u, _⟩) fun e ↦ hs e.symm]
    congr 1
    refine linearMap_ext_vec fun X ↦ ?_
    simp only [LinearMap.comp_apply, mulOp_vec, map_smul, smul_smul]
    rfl
  · rw [bigon_op y η ħ h h' h0 hne.symm hD, crossOp_of_not_same y η ħ (e := ⟨u, v, _⟩) hs,
      crossOp_of_not_same y η ħ (e := ⟨v, u, _⟩) fun e ↦ hs e.symm]
    congr 1
    refine linearMap_ext_vec fun X ↦ ?_
    simp only [LinearMap.comp_apply, mulOp_vec, map_smul, smul_smul]
    rw [mul_comm]
    rfl

/-- The first crossing of a chain that draws a taut diagram. -/
theorem exists_head {c₁ : Config G} {D : Diag G} (h : D.totalCross c c₁ ≤ 1) (w : Word c₁ c')
    {F : Diag G} {k : ℕ} (hw : Word.IsTaut (moveW D h ≫ w) F k) {u v : Pt G}
    (hD : D.crossPt c c₁ u v = 1) :
    ∃ e l, (e :: l).length = k ∧ Chain c.lev (e :: l) (F.lev c') ∧
      (e.fst = u ∧ e.snd = v ∨ e.fst = v ∧ e.snd = u) ∧
      ∀ x, pathOp y η ħ (moveW D h ≫ w) x = transl F (crossOps y η ħ (e :: l) x) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hw.path
  have a₁ : D.totalCross c c₁ = 1 :=
    le_antisymm h (hD.symm.trans_le (D.crossPt_le c c₁ u v))
  have h₁' : Dotless (c := c₁) (c' := c') w := ((dotless_comp _ _).1 h₁).2
  have h₂' : D.comp (pathDiag (c := c₁) (c' := c') w) = F := by
    rw [← h₂]
    refine Eq.trans ?_ (pathDiag_comp (c := c) (c' := c₁) (c'' := c') (moveW D h) w).symm
    exact congrArg (fun D' : Diag G ↦ D'.comp (pathDiag (c := c₁) (c' := c') w))
      (Diag.one_comp D).symm
  have h₃' : 1 + pathCross (c := c₁) (c' := c') w = k := by
    rw [← h₃, ← a₁]
    refine Eq.trans ?_ (pathCross_comp (c := c) (c' := c₁) (c'' := c') (moveW D h) w).symm
    exact congrArg (fun n ↦ n + pathCross (c := c₁) (c' := c') w) (zero_add _).symm
  obtain ⟨hne, hlev⟩ := lev_of_crossPt hD
  have e₁ : ∀ a : Pt G, (Diag.one : Diag G).actPt a = a := by rintro (p | r) <;> rfl
  have key : ∀ a b, a ≠ b → D.lev c₁ a b = c.lev a b - 1 → ∃ l,
      (⟨a, b, c.lev a b⟩ :: l : List (Crossing (Pt G))).length = k ∧
      Chain c.lev (⟨a, b, c.lev a b⟩ :: l) (F.lev c') ∧
      ∀ x, pathOp y η ħ (moveW D h ≫ w) x =
        transl F (crossOps y η ħ (⟨a, b, c.lev a b⟩ :: l) x) := by
    intro a b hab hl
    have hs := Diag.isStep_comp Diag.one D h hab (by rwa [e₁, e₁])
    rw [Diag.one_comp, Diag.lev_one] at hs
    have hc : Chain c.lev [⟨a, b, c.lev a b⟩] (D.lev c₁) :=
      .snoc _ .nil (D.isLevel c₁) hs le_rfl
    obtain ⟨l, b₁, b₂, b₃⟩ := pathOp_transl (c := c₁) (c' := c') y η ħ w h₁' D hc (by
      rw [h₂', a₁, h₃', h₄])
    rw [h₂'] at b₂ b₃
    refine ⟨l, ?_, b₂, fun x ↦ ?_⟩
    · rw [List.length_cons, b₁, add_comm]
      exact h₃'
    · rw [pathOp_word_comp, pathOp_moveW, moveOp_of_lev y η ħ h hab hl]
      exact b₃ _
  rcases hlev with hl | hl
  · obtain ⟨l, b₁, b₂, b₃⟩ := key u v hne hl
    exact ⟨_, l, b₁, b₂, .inl ⟨rfl, rfl⟩, b₃⟩
  · obtain ⟨l, b₁, b₂, b₃⟩ := key v u hne.symm hl
    exact ⟨_, l, b₁, b₂, .inr ⟨rfl, rfl⟩, b₃⟩

/-- The parts of a taut chain that begins with the elementary diagram `D`. -/
theorem Word.IsTaut.split {c₁ : Config G} {D : Diag G} {h : D.totalCross c c₁ ≤ 1}
    {w : Word c₁ c'} {F : Diag G} {k : ℕ} (hw : Word.IsTaut (moveW D h ≫ w) F k) :
    ∃ D', D.comp D' = F ∧ F.totalCross c c' = D.totalCross c c₁ + D'.totalCross c₁ c' ∧
      F.totalCross c c' = k := by
  obtain ⟨-, h₂, h₃, h₄⟩ := hw.path
  have h₂' : D.comp (pathDiag (c := c₁) (c' := c') w) = F := by
    rw [← h₂]
    refine Eq.trans ?_ (pathDiag_comp (c := c) (c' := c₁) (c'' := c') (moveW D h) w).symm
    exact congrArg (fun D' : Diag G ↦ D'.comp (pathDiag (c := c₁) (c' := c') w))
      (Diag.one_comp D).symm
  have h₃' : D.totalCross c c₁ + pathCross (c := c₁) (c' := c') w = k := by
    rw [← h₃]
    refine Eq.trans ?_ (pathCross_comp (c := c) (c' := c₁) (c'' := c') (moveW D h) w).symm
    exact congrArg (fun n ↦ n + pathCross (c := c₁) (c' := c') w) (zero_add _).symm
  have h₅ := totalCross_pathDiag_le (c := c₁) (c' := c') w
  have h₆ := D.totalCross_comp_le (pathDiag (c := c₁) (c' := c') w) c c₁ c'
  rw [h₂'] at h₆
  exact ⟨_, h₂', by omega, h₄⟩

/-- The corrected diagram in Figure 1(d) has no crossings. -/
theorem resolve_totalCross_of_isTaut {c₁ c₂ : Config G} {D E F : Diag G}
    (h : D.totalCross c c₁ ≤ 1) (h' : E.totalCross c c₂ ≤ 1) {w : Word c₁ c'} {w' : Word c₂ c'}
    (hw : Word.IsTaut (moveW D h ≫ w) F 3) (hw' : Word.IsTaut (moveW E h' ≫ w') F 3)
    {i : Fin G.n} {α β : Fin (G.d i)} (hαβ : α ≠ β) {s : Strand G} (hs : s.1 ≠ i)
    (hc : F.CrossesRight c c' ⟨i, α⟩ ⟨i, β⟩) (hD : D.cross c c₁ ⟨i, α⟩ s = 1)
    (hE : E.cross c c₂ ⟨i, β⟩ s = 1) : (F.resolve c i α β).totalCross c c' = 0 := by
  obtain ⟨D', a₁, a₂, a₃⟩ := hw.split
  obtain ⟨E', b₁, b₂, -⟩ := hw'.split
  exact Diag.resolve_totalCross_triple a₁ b₁ a₂ b₂ a₃ h h' hαβ hs hc hD hE

/-- The corrected diagram in Figure 1(e) has no crossings. -/
theorem resolve_totalCross_of_isTaut_red {c₁ c₂ : Config G} {D E F : Diag G}
    (h : D.totalCross c c₁ ≤ 1) (h' : E.totalCross c c₂ ≤ 1) {w : Word c₁ c'} {w' : Word c₂ c'}
    (hw : Word.IsTaut (moveW D h ≫ w) F 3) (hw' : Word.IsTaut (moveW E h' ≫ w') F 3)
    {i : Fin G.n} {α β : Fin (G.d i)} (hαβ : α ≠ β) {r : G.Red}
    (hc : F.CrossesRight c c' ⟨i, α⟩ ⟨i, β⟩) (hD : D.crossRed c c₁ ⟨i, α⟩ r = 1)
    (hE : E.crossRed c c₂ ⟨i, β⟩ r = 1) : (F.resolve c i α β).totalCross c c' = 0 := by
  obtain ⟨D', a₁, a₂, a₃⟩ := hw.split
  obtain ⟨E', b₁, b₂, -⟩ := hw'.split
  exact Diag.resolve_totalCross_triple_red a₁ b₁ a₂ b₂ a₃ h h' hαβ hc hD hE

/-- Figure 1(d), (e): the two orders of the crossings of `(i, α)`, `(i, β)` and a strand `s` of
another label, which may be red. -/
theorem braid_op (hy : Function.Injective y) {c₁ c₂ : Config G} {D E F : Diag G}
    (h : D.totalCross c c₁ ≤ 1) (h' : E.totalCross c c₂ ≤ 1) (w : Word c₁ c') (w' : Word c₂ c')
    {i : Fin G.n} {α β : Fin (G.d i)} (hαβ : α ≠ β) {s : Pt G}
    (hs : ¬ Pt.Same (.inl ⟨i, α⟩) s) (hw : Word.IsTaut (moveW D h ≫ w) F 3)
    (hw' : Word.IsTaut (moveW E h' ≫ w') F 3) (hc : F.CrossesRight c c' ⟨i, α⟩ ⟨i, β⟩)
    (hD : D.crossPt c c₁ (.inl ⟨i, α⟩) s = 1) (hE : E.crossPt c c₂ (.inl ⟨i, β⟩) s = 1) (κ : K)
    (hκ : (Pt.Arrow s (.inl ⟨i, β⟩) ∧ ¬ Pt.Arrow (.inl ⟨i, α⟩) s ∧ κ = η * ħ) ∨
      (Pt.Arrow (.inl ⟨i, α⟩) s ∧ ¬ Pt.Arrow s (.inl ⟨i, β⟩) ∧ κ = -(η * ħ)) ∨
      (¬ Pt.Arrow (.inl ⟨i, α⟩) s ∧ ¬ Pt.Arrow s (.inl ⟨i, β⟩) ∧ κ = 0)) :
    pathOp y η ħ (moveW D h ≫ w) =
      pathOp y η ħ (moveW E h' ≫ w') + κ • transl (F.resolve c i α β) := by
  have hne : (⟨i, α⟩ : Strand G) ≠ ⟨i, β⟩ := fun e ↦ hαβ (eq_of_heq (Sigma.mk.inj e).2)
  obtain ⟨e, l, a₁, a₂, a₃, a₄⟩ := exists_head y η ħ h w hw hD
  obtain ⟨e', l', b₁, b₂, b₃, b₄⟩ := exists_head y η ħ h' w' hw' hE
  obtain ⟨m, n, hmn, r₁, r₂⟩ := a₂.eq_triangle_of_head c.isLevel b₂ a₁.le b₁.le
    (lev_of_crossPt hD).1 (lev_of_crossPt hE).1.symm (fun e ↦ hne (Sum.inl.inj e))
    (crossesRight_iff_lev.1 hc) a₃ b₃
  rw [← transl_reflect_comp, ← hmn]
  refine LinearMap.ext fun x ↦ ?_
  rw [a₄, r₁, LinearMap.add_apply, b₄, r₂]
  have := LinearMap.congr_fun (crossOp_triangle_special y η ħ hy (a := ⟨i, α⟩) (c := ⟨i, β⟩) rfl
    hne hs m n κ hκ) x
  refine (congrArg (transl F) this).trans ?_
  rw [LinearMap.add_apply, map_add, LinearMap.smul_apply, map_smul]
  rfl

/-! ### The functor -/

/-- The target of the representation: the objects are the configurations, and the morphisms are the
linear maps between vector spaces with the basis of all taut diagrams. -/
structure DiagCat (G : FramedQuiver) (K : Type) where
  /-- The configuration. -/
  conf : Config G

instance : Category (DiagCat G K) where
  Hom _ _ := DiagSpace G K →ₗ[K] DiagSpace G K
  id _ := LinearMap.id
  comp f g := g ∘ₗ f

instance : Preadditive (DiagCat G K) where
  homGroup _ _ := inferInstanceAs (AddCommGroup (DiagSpace G K →ₗ[K] DiagSpace G K))
  add_comp _ _ _ f f' g := LinearMap.comp_add f f' g
  comp_add _ _ _ f g g' := LinearMap.add_comp f g' g

variable (R : Type) [CommRing R] [Algebra R K]

theorem comp_smul_tower (r : R) (f g : DiagSpace G K →ₗ[K] DiagSpace G K) :
    g ∘ₗ (r • f) = r • g ∘ₗ f := LinearMap.ext fun x ↦ g.map_smul_of_tower r (f x)

instance : Linear R (DiagCat G K) where
  homModule _ _ := inferInstanceAs (Module R (DiagSpace G K →ₗ[K] DiagSpace G K))
  smul_comp _ _ _ r f g := comp_smul_tower R r f g
  comp_smul _ _ _ _ _ _ := rfl

/-- The operators as a functor on the chains of elementary diagrams. -/
def pathRep : Paths (Config G) ⥤ DiagCat G K :=
  chainFunctor DiagCat.mk (fun _ p ↦ mulOp fun X ↦ X.val y (.inl p))
    fun {c c'} D _ ↦ moveOp y η ħ c c' D

theorem pathRep_map (w : Quiver.Path c c') :
    (pathRep y η ħ).map (X := (Paths.of (Config G)).obj c) (Y := (Paths.of (Config G)).obj c') w =
      pathOp y η ħ w := by
  induction w with
  | nil => rfl
  | cons w g ih =>
    refine Eq.trans ?_ (congrArg (fun f ↦ genOp y η ħ g ∘ₗ f) ih)
    cases g <;> rfl

/-- The operator of a linear combination of chains. -/
def pathEval (c c' : Config G) :
    (fobj R c ⟶ fobj R c') →ₗ[R] (DiagSpace G K →ₗ[K] DiagSpace G K) :=
  chainEval R (pathRep y η ħ) c c'

theorem pathEval_word (w : Word c c') : pathEval y η ħ R c c' (word R w) = pathOp y η ħ w :=
  (chainEval_word R (pathRep y η ħ) w).trans (pathRep_map y η ħ w)

variable {R} in
/-- The relations of Figure 1 hold for the operators. -/
theorem pathEval_rel (hy : Function.Injective y) (η ħ : R) {ρ : fobj R c ⟶ fobj R c'}
    (h : Rel R η ħ ρ) :
    pathEval y (algebraMap R K η) (algebraMap R K ħ) R c c' ρ = 0 := by
  have hsm : ∀ (r : R) (f : DiagSpace G K →ₗ[K] DiagSpace G K), r • f = algebraMap R K r • f :=
    fun r f ↦ (algebraMap_smul K r f).symm
  have h0 : ∀ {c c' : Config G} {D : Diag G}, D.totalCross c c' = 0 →
      moveOp y (algebraMap R K η) (algebraMap R K ħ) c c' D = transl D :=
    fun h ↦ moveOp_of_totalCross _ _ _ h
  cases h with
  | isotopy w w' D k hk h h' hs =>
    rw [map_sub, pathEval_word, pathEval_word, sub_eq_zero]
    exact pathOp_eq_of_isTaut y _ _ hy hk h h' hs
  | dot_dot p q =>
    simp only [map_sub, pathEval_word, pathOp_word_comp, pathOp_dotW]
    rw [dot_comm, sub_self]
  | dot_slide D h p hp =>
    simp only [map_sub, pathEval_word, pathOp_word_comp, pathOp_dotW, pathOp_moveW]
    rw [dot_slide_op y _ _ h hp, sub_self]
  | dot_right D h i α β hαβ hc h' =>
    simp only [map_sub, map_smul, pathEval_word, pathOp_word_comp, pathOp_dotW, pathOp_moveW, hsm]
    rw [dot_right_op y _ _ hy h hαβ hc]
    abel
  | dot_left D h i α β hαβ hc h' =>
    simp only [map_sub, map_smul, pathEval_word, pathOp_word_comp, pathOp_dotW, pathOp_moveW, hsm]
    rw [dot_left_op y _ _ hy h hαβ hc]
    abel
  | bigon_same D E h h' p q hpq hl hD h0' =>
    simp only [pathEval_word, pathOp_word_comp, pathOp_moveW]
    exact bigon_same_op y _ _ h h' h0' hl hD
  | bigon_adj D E h h' p q hl hD h0' h'' =>
    simp only [map_sub, map_smul, pathEval_word, pathOp_word_comp, pathOp_dotW, pathOp_moveW, hsm]
    rw [h0 h0', bigon_scalar_op y _ _ h h' h0' (u := .inl p) (v := .inl q)
      (fun e ↦ e.symm.not_arrow hl) (D.crossPt_inl_inl _ _ p q ▸ hD), sub_eq_zero]
    refine linearMap_ext_vec fun X ↦ ?_
    have h₁ : Pt.Arrow (.inl q : Pt G) (.inl p) := hl
    have h₂ : ¬ Pt.Arrow (.inl p : Pt G) (.inl q) := G.asymm _ _ hl
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sub_apply, mulOp_vec, map_smul,
      crossCoef, h₁, h₂, ite_true, ite_false]
    module
  | bigon_far D E h h' p q hpq hl hl' hD h0' h'' =>
    simp only [map_sub, pathEval_word, pathOp_word_comp, pathOp_moveW]
    rw [h0 h0', bigon_scalar_op y _ _ h h' h0' (u := .inl p) (v := .inl q)
      (fun e ↦ hpq (Eq.symm e)) (D.crossPt_inl_inl _ _ p q ▸ hD), sub_eq_zero]
    refine linearMap_ext_vec fun X ↦ ?_
    have h₁ : ¬ Pt.Arrow (.inl q : Pt G) (.inl p) := hl
    have h₂ : ¬ Pt.Arrow (.inl p : Pt G) (.inl q) := hl'
    simp only [LinearMap.comp_apply, mulOp_vec, map_smul, crossCoef, h₁, h₂, ite_false]
    module
  | bigon_red D E h h' p r hl hD h0' h'' =>
    simp only [map_sub, map_smul, pathEval_word, pathOp_word_comp, pathOp_dotW, pathOp_moveW, hsm]
    rw [h0 h0', bigon_scalar_op y _ _ h h' h0' (u := .inl p) (v := .inr r)
      (fun e ↦ e) (D.crossPt_inl_inr _ _ p r ▸ hD), sub_eq_zero]
    refine linearMap_ext_vec fun X ↦ ?_
    have h₁ : Pt.Arrow (.inr r : Pt G) (.inl p) := hl
    have h₂ : ¬ Pt.Arrow (.inl p : Pt G) (.inr r) := fun e ↦ e
    have h₃ : X.val y (.inr r) = 0 := rfl
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, mulOp_vec, map_smul,
      crossCoef, h₁, h₂, h₃, ite_true, ite_false]
    module
  | bigon_red_far D E h h' p r hl hD h0' h'' =>
    simp only [map_sub, pathEval_word, pathOp_word_comp, pathOp_moveW]
    rw [h0 h0', bigon_scalar_op y _ _ h h' h0' (u := .inl p) (v := .inr r)
      (fun e ↦ e) (D.crossPt_inl_inr _ _ p r ▸ hD), sub_eq_zero]
    refine linearMap_ext_vec fun X ↦ ?_
    have h₁ : ¬ Pt.Arrow (.inr r : Pt G) (.inl p) := hl
    have h₂ : ¬ Pt.Arrow (.inl p : Pt G) (.inr r) := fun e ↦ e
    simp only [LinearMap.comp_apply, mulOp_vec, map_smul, crossCoef, h₁, h₂, ite_false]
    module
  | braid_adj D E h h' w w' i α β hαβ s hs F hw hw' hc hD hE h'' =>
    have hsi : s.1 ≠ i := by
      rintro rfl
      exact hs.elim (G.irrefl _) (G.irrefl _)
    have hres : (F.resolve _ i α β).totalCross _ _ = 0 :=
      resolve_totalCross_of_isTaut h h' hw hw' hαβ hsi hc hD hE
    simp only [map_sub, map_smul, pathEval_word, pathOp_moveW, hsm]
    rw [h0 hres, braid_op y _ _ hy h h' w w' hαβ (s := .inl s) hsi hw hw' hc
      (D.crossPt_inl_inl _ _ _ s ▸ hD) (E.crossPt_inl_inl _ _ _ s ▸ hE)
      (algebraMap R K ((if G.arr s.1 i then 1 else -1) * η * ħ)) ?_]
    · abel
    · by_cases ha : G.arr s.1 i
      · exact .inl ⟨ha, G.asymm _ _ ha, by simp [ha]⟩
      · exact .inr (.inl ⟨hs.resolve_left ha, ha, by simp [ha]⟩)
  | braid_red D E h h' w w' i α β hαβ r hs F hw hw' hc hD hE h'' =>
    have hres : (F.resolve _ i α β).totalCross _ _ = 0 :=
      resolve_totalCross_of_isTaut_red h h' hw hw' hαβ hc hD hE
    simp only [map_sub, map_smul, pathEval_word, pathOp_moveW, hsm]
    rw [h0 hres, braid_op y _ _ hy h h' w w' hαβ (s := .inr r) (fun e ↦ e) hw hw' hc
      (D.crossPt_inl_inr _ _ _ r ▸ hD) (E.crossPt_inl_inr _ _ _ r ▸ hE)
      (algebraMap R K (η * ħ)) (.inl ⟨hs, fun e ↦ e, by simp⟩)]
    abel

variable {R} in
/-- The representation of the KLRW category over a field `K` with one element for each strand. -/
def repOver (hy : Function.Injective y) (η ħ : R) : KLRW R η ħ G ⥤ DiagCat G K :=
  KLRW.lift R η ħ (pathRep y (algebraMap R K η) (algebraMap R K ħ))
    fun _ h ↦ pathEval_rel y hy η ħ h

variable {R} in
theorem repOver_cls (hy : Function.Injective y) (η ħ : R) (w : Word c c') :
    (repOver y hy η ħ).map (cls R η ħ w) = pathOp y (algebraMap R K η) (algebraMap R K ħ) w :=
  (KLRW.lift_cls R η ħ _ _ w).trans (pathRep_map y _ _ w)

instance repOver_additive (hy : Function.Injective y) (η ħ : R) : (repOver y hy η ħ).Additive :=
  KLRW.lift_additive R η ħ _ _

instance repOver_linear (hy : Function.Injective y) (η ħ : R) : (repOver y hy η ħ).Linear R :=
  KLRW.lift_linear R η ħ _ _

variable {R} in
/-- The representation as a linear map on the morphisms between two configurations. -/
def repHom (hy : Function.Injective y) (η ħ : R) (c c' : Config G) :
    (klrwObj R η ħ c ⟶ klrwObj R η ħ c') →ₗ[R] (DiagSpace G K →ₗ[K] DiagSpace G K) :=
  (repOver y hy η ħ).mapLinearMap R

variable {R} in
theorem repHom_cls (hy : Function.Injective y) (η ħ : R) (w : Word c c') :
    repHom y hy η ħ c c' (cls R η ħ w) =
      pathOp y (algebraMap R K η) (algebraMap R K ħ) w := repOver_cls y hy η ħ w

end Coulomb

end
