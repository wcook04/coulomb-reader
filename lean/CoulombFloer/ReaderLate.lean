/-
Copyright (c) 2026 Will Cook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Cook
-/
module

public import CoulombFloer.Embedding
public import CoulombFloer.Generators
public import Mathlib.Analysis.Real.Pi.Bounds
public import CoulombFloer.ReaderCalculus
public import CoulombFloer.ReaderEarly
public import CoulombFloer.ReaderCylinder
public import CoulombFloer.Tests
public import CoulombFloer.LastCrossing
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Winding numbers, triangle counts and the crossing filtration

Example 1.7b starts from a loop, so its winding number is a signed integer. The upper ends of
both curves lie in the same open interval of length one turn. Together with the direction of
crossing this forces the sign used in the definition of a weighted diagram.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Real ContDiff

namespace Coulomb

variable {G : FramedQuiver} {stop : ℝ} {c c' : Config G}

/-- Example 1.7b, also for pairs of strands in larger quivers. If the difference of the lifted
arguments of the two fibre curves is `-2π n` at an intersection, then `n` is nonnegative. -/
theorem Positive.clockwise_nonneg {L : Wrapped stop c} {L' : Wrapped stop c'}
    (hL : Positive L L') {p q : Strand G} (hpq : p.1 = q.1) {r : ℝ} {n : ℤ}
    (hr : L.h p r - L'.h q r = -(2 * π * n)) : 0 ≤ n := by
  let f := fun x ↦ L.h p x - L'.h q x + 2 * π * n
  have hf : Differentiable ℝ f :=
    ((L.differentiable_h p).sub (L'.differentiable_h q)).add_const _
  have hz : f r = 0 := by unfold f; linarith
  have hs : ∀ x, f x = 0 → 0 < deriv f x := by
    intro x hx
    unfold f at hx ⊢
    have := hL.fibre p q hpq x (-n) (by push_cast; linarith)
    rw [deriv_add_const, deriv_fun_sub (L.differentiable_h p x) (L'.differentiable_h q x)]
    linarith
  obtain ⟨R, _, _, _, a, ha, _, hR⟩ := L.conical p
  obtain ⟨S, _, _, _, b, hb, _, hS⟩ := L'.conical q
  let t := max r (max R S)
  have ht : t ∈ Icc r t := ⟨le_max_left _ _, le_rfl⟩
  have hpos : 0 ≤ f t := by
    have := image_le_of_deriv_right_lt_deriv_boundary (f := fun x ↦ - f x)
      (f' := fun x ↦ - deriv f x) (a := r) (b := t) (B := fun _ ↦ 0) (B' := fun _ ↦ 0)
      hf.continuous.neg.continuousOn (fun x _ ↦ (hf x).hasDerivAt.neg.hasDerivWithinAt)
      (by simp [hz]) (fun x ↦ hasDerivAt_const x 0)
      (fun x _ hx ↦ by simpa using hs x (by simpa using hx)) ht
    simpa using this
  unfold f at hpos
  rw [(hR t (le_trans (le_max_left _ _) (le_max_right _ _))).2,
    (hS t (le_trans (le_max_right _ _) (le_max_right _ _))).2] at hpos
  by_contra! hn
  have hneg : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
  linarith [ha.2, hb.1, mul_le_mul_of_nonneg_left hneg (by positivity : 0 ≤ 2 * π)]

/-! ### Section 7.1. The coefficient of a taut product -/

open Classical in
/-- When the concatenation is taut, straightening gives just one term. The dots of the
second diagram have to be read at the upper ends of the first one. -/
theorem stage2Coeff_taut {c₁ c₂ c₃ : Config G} {D E : WDiag G} (F : WDiag G)
    (h : (D.toDiag.comp E.toDiag).totalCross c₁ c₃ =
      D.toDiag.totalCross c₁ c₂ + E.toDiag.totalCross c₂ c₃) :
    stage2Coeff c₁ c₂ c₃ D E F =
      if F.toDiag = D.toDiag.comp E.toDiag ∧
        ∀ p, F.wt p = D.wt p + E.wt (D.act p) then 1 else 0 := by
  obtain ⟨hb, hr⟩ := (Diag.totalCross_comp_eq_iff _ _ _ _ _).mp h
  have h₀ : ∀ p q, bigon D.toDiag E.toDiag c₁ c₂ c₃ p q = 0 := by
    intro p q
    by_cases hp : p = q
    · simp [bigon, hp]
    · exact hb p q hp
  refine stage2Coeff_of_bigonPoly (b := fun _ ↦ 0) F (fun p q _ _ ↦ h₀ p q) ?_
  have hzero : Finsupp.equivFunOnFinite.symm (fun _ : Strand G ↦ 0) = 0 := by
    ext
    rfl
  rw [hzero, MvPolynomial.monomial_zero', map_one]
  simp [bigonPoly, h₀, hr]

open Classical in
theorem stage2Coeff_one_left (c₁ c₂ : Config G) (D E : WDiag G) :
    stage2Coeff c₁ c₁ c₂ WDiag.one D E = if E = D then 1 else 0 := by
  rw [stage2Coeff_taut _ (by simp [WDiag.one])]
  simp [WDiag.one, WDiag.ext_iff, Diag.ext_iff, funext_iff, and_assoc]

open Classical in
theorem stage2Coeff_one_right (c₁ c₂ : Config G) (D E : WDiag G) :
    stage2Coeff c₁ c₂ c₂ D WDiag.one E = if E = D then 1 else 0 := by
  rw [stage2Coeff_taut _ (by simp [WDiag.one])]
  simp [WDiag.one, WDiag.ext_iff, Diag.ext_iff, funext_iff, and_assoc]

/-- Each sheet over the disk carries one base and one fibre function. The two inputs
fix the points of the base triangles. The polynomial identity specifies all sheets
simultaneously and identifies their coordinates with those of the given disk. -/
def TriangleSheets {c₁ c₂ c₃ : Config G} (L₁ : Wrapped stop c₁) (L₂ : Wrapped stop c₂)
    (L₃ : Wrapped stop c₃)
    (D E : WDiag G) (T : DiskData G) (y u : Strand G → ℂ → ℂ) : Prop :=
  ∃ ρ₁₂ r₁₂ ρ₂₃ r₂₃ : Strand G → ℝ,
    MeetsAt L₁ L₂ D ρ₁₂ r₁₂ ∧ MeetsAt L₂ L₃ E ρ₂₃ r₂₃ ∧
    (∀ z ∈ 𝔻c, T.AtPoint z (fun p ↦ u p z) (fun p ↦ y p z)) ∧
    ∀ p : Strand G, let q := D.act p
      BaseTriangle (L₁.g p) (L₂.g q) (L₃.g (E.act q))
        (L₁.y ρ₁₂ p) (L₂.y ρ₂₃ q) (y p) ∧
      DiffContOnCl ℂ (u p) 𝔻 ∧ u p (circ (2 * π / 3)) = L₁.u r₁₂ p ∧
      u p (circ (4 * π / 3)) = L₂.u r₂₃ q ∧
      (∀ z ∈ arc 0 (2 * π / 3), u p z ∈ argCurve (L₁.h p)) ∧
      (∀ z ∈ arc (2 * π / 3) (4 * π / 3), u p z ∈ argCurve (L₂.h q)) ∧
      (∀ z ∈ arc (4 * π / 3) (2 * π), u p z ∈ argCurve (L₃.h (E.act q)))

/-- Lemma 7.1a in the polynomial model. The triangles in this model are transverse,
so zeros of the matter factors are counted without multiplicity. -/
def UnbranchedTriangleLaw (G : FramedQuiver) (stop : ℝ) : Prop :=
  ∀ {a b d : Config G} {L₁ : Wrapped stop a} {L₂ : Wrapped stop b} {L₃ : Wrapped stop d},
    Positive L₁ L₂ → Positive L₂ L₃ → Positive L₁ L₃ →
    ∀ {D E F : WDiag G} {T : DiskData G}, IsTriangle L₁ L₂ L₃ D E F T → rootNo T = 0 →
    F.toDiag = D.toDiag.comp E.toDiag ∧ matterNo T = matterBigons a b d D E ∧
    ∃ y u, TriangleSheets L₁ L₂ L₃ D E T y u ∧
      (matterNo T ≤ 1 → ∀ p, F.wt p =
        D.wt p + E.wt (D.act p) + {z ∈ 𝔻 | u p z = 0}.ncard)

/-- The weighted diagram before any bigon factors are inserted. -/
def WDiag.join (D E : WDiag G) : WDiag G :=
  ⟨D.toDiag.comp E.toDiag, fun p ↦ D.wt p + E.wt (D.act p)⟩

open Classical in
/-- Proposition 7.2 with the stronger geometric conclusion from its proof. The taut
composite occurs as an intersection point and has exactly one triangle, which misses
the matter divisor. There are no other outputs in the complement of the root divisor. -/
def TautTriangleProduct (G : FramedQuiver) (stop : ℝ) : Prop :=
  ∀ {a b d : Config G} {L₁ : Wrapped stop a} {L₂ : Wrapped stop b} {L₃ : Wrapped stop d},
    Positive L₁ L₂ → Positive L₂ L₃ → Positive L₁ L₃ →
    ∀ {D E : WDiag G}, IsInter L₁ L₂ D → IsInter L₂ L₃ E →
    (D.toDiag.comp E.toDiag).totalCross a d = D.toDiag.totalCross a b + E.toDiag.totalCross b d →
    IsInter L₁ L₃ (D.join E) ∧
      (∀ F, {T ∈ Triangles L₁ L₂ L₃ D E F | rootNo T = 0}.encard =
        if F = D.join E then 1 else 0) ∧
      ∀ F T, IsTriangle L₁ L₂ L₃ D E F T → rootNo T = 0 → matterNo T = 0

/-- A taut pair has no matter bigons. -/
theorem matterBigons_taut {a b d : Config G} {D E : WDiag G}
    (h : (D.toDiag.comp E.toDiag).totalCross a d =
      D.toDiag.totalCross a b + E.toDiag.totalCross b d) :
    matterBigons a b d D E = 0 := by
  obtain ⟨hb, hr⟩ := (Diag.totalCross_comp_eq_iff _ _ _ _ _).mp h
  have h₀ : ∀ p q, bigon D.toDiag E.toDiag a b d p q = 0 := by
    intro p q
    by_cases hp : p = q
    · simp [bigon, hp]
    · exact hb p q hp
  simp [matterBigons, h₀, hr]

/-- Under Lemma 7.1a, any triangle over a taut concatenation that misses the root
divisor also misses the matter divisor. -/
theorem UnbranchedTriangleLaw.avoids_matter (h : UnbranchedTriangleLaw G stop)
    {a b d : Config G} {L₁ : Wrapped stop a} {L₂ : Wrapped stop b} {L₃ : Wrapped stop d}
    (h₁₂ : Positive L₁ L₂) (h₂₃ : Positive L₂ L₃) (h₁₃ : Positive L₁ L₃)
    {D E F : WDiag G} {T : DiskData G} (hT : IsTriangle L₁ L₂ L₃ D E F T) (hr : rootNo T = 0)
    (ht : (D.toDiag.comp E.toDiag).totalCross a d =
      D.toDiag.totalCross a b + E.toDiag.totalCross b d) : matterNo T = 0 :=
  (h h₁₂ h₂₃ h₁₃ hT hr).2.1.trans (matterBigons_taut ht)

/-! ### Section 7.2.2. A single prescribed zero -/

/-- A weighted intersection of two lifted fibre curves. The radius coordinate is logarithmic. -/
def FibreCorner (g h : ℝ → ℝ) (w : ℕ) (u : ℂ) : Prop :=
  ∃ r : ℝ, u = Complex.exp (r + g r * Complex.I) ∧ g r = h r - 2 * π * w

/-- The boundary value problem with two given inputs and one prescribed simple zero. -/
def OneZeroMap (g₁ g₂ g₃ : ℝ → ℝ) (x y s : ℂ) (u : ℂ → ℂ) : Prop :=
  DiffContOnCl ℂ u 𝔻 ∧ (∀ z ∈ 𝔻, u z = 0 ↔ z = s) ∧ deriv u s ≠ 0 ∧
  (∀ z ∈ arc 0 (2 * π / 3), u z ∈ argCurve g₁) ∧
  (∀ z ∈ arc (2 * π / 3) (4 * π / 3), u z ∈ argCurve g₂) ∧
  (∀ z ∈ arc (4 * π / 3) (2 * π), u z ∈ argCurve g₃) ∧
  u (circ (2 * π / 3)) = x ∧ u (circ (4 * π / 3)) = y

/-- A solution exists exactly when the required output corner exists. Every solution has
this weight there, and two solutions agree throughout the closed disk. -/
def FibreTriangleOneZero (G : FramedQuiver) : Prop :=
  ∀ (stop : ℝ) (c₁ c₂ c₃ : Config G)
    (L₁ : Wrapped stop c₁) (L₂ : Wrapped stop c₂) (L₃ : Wrapped stop c₃),
    Positive L₁ L₂ → Positive L₂ L₃ → Positive L₁ L₃ →
    ∀ p q r : Strand G, p.1 = q.1 → q.1 = r.1 → ∀ w v : ℕ, ∀ x y : ℂ,
    FibreCorner (L₁.h p) (L₂.h q) w x → FibreCorner (L₂.h q) (L₃.h r) v y →
    ∀ s ∈ 𝔻,
      let maps := OneZeroMap (L₁.h p) (L₂.h q) (L₃.h r) x y s
      let output := FibreCorner (L₁.h p) (L₃.h r) (w + v + 1)
      ((∃ u, maps u) ↔ ∃ z, output z) ∧
      ∀ u, maps u → output (u 1) ∧ ∀ u', maps u' → EqOn u u' 𝔻c

/-- Integrating the lower bound obtained from Harnack's inequality in the half-plane case
rules out a bounded imaginary part along the imaginary axis. -/
theorem powerLaw_unbounded {f : ℝ → ℝ} {C a : ℝ} (hC : 0 < C) (ha : a < 1)
    (hf : ∀ t ≥ 1, DifferentiableAt ℝ f t) (h : ∀ t ≥ 1, C * t ^ (-a) ≤ deriv f t) :
    ¬ ∃ M, ∀ t ≥ 1, f t ≤ M := by
  let k := C / (1 - a)
  have hk : 0 < k := div_pos hC (sub_pos.mpr ha)
  let g := fun t : ℝ ↦ f t - k * t ^ (1 - a)
  have hd : ∀ t ≥ 1, HasDerivAt g (deriv f t - C * t ^ (-a)) t := by
    intro t ht
    have hp := (Real.hasDerivAt_rpow_const (x := t) (p := 1 - a)
      (Or.inl (by linarith))).const_mul k
    rw [← mul_assoc, show k * (1 - a) = C from div_mul_cancel₀ _ (by linarith),
      show 1 - a - 1 = -a by ring] at hp
    exact (hf t ht).hasDerivAt.sub hp
  have hm : MonotoneOn g (Ici 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t ↦ deriv f t - C * t ^ (-a))
      (convex_Ici _) (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ sub_nonneg.mpr (h t (interior_subset ht)))
  rintro ⟨M, hM⟩
  obtain ⟨t, ht, ht'⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((tendsto_rpow_atTop (sub_pos.mpr ha)).eventually
      (eventually_gt_atTop ((M - g 1) / k)))).exists
  have hn : g 1 ≤ f t - k * t ^ (1 - a) := hm le_rfl ht ht
  change (M - g 1) / k < t ^ (1 - a) at ht'
  linarith [(div_lt_iff₀ hk).mp ht', hM t ht]

/-- When the first displacement is positive, one can choose the two positive slopes
independently of the sign of the second displacement. -/
theorem positive_slopes {x : ℝ} (hx : 0 < x) (y : ℝ) :
    ∃ l m : ℝ, 0 < l ∧ 0 < m ∧ l * x + m * y = 2 * π := by
  by_cases hy : 0 < y
  · refine ⟨π / x, π / y, by positivity, by positivity, ?_⟩
    rw [div_mul_cancel₀ _ hx.ne', div_mul_cancel₀ _ hy.ne']
    ring
  · refine ⟨(2 * π - y) / x, 1, div_pos (by linarith [Real.pi_pos]) hx, one_pos, ?_⟩
    rw [div_mul_cancel₀ _ hx.ne']
    ring

/-- The possible triples of corner radii for linear differences of lifted angles. -/
theorem slopeTriple_iff (x y z : ℝ) :
    z < max x y ↔ ∃ l m : ℝ, 0 < l ∧ 0 < m ∧ l * (x - z) + m * (y - z) = 2 * π := by
  constructor
  · intro hz
    rcases lt_max_iff.mp hz with hx | hy
    · exact positive_slopes (sub_pos.mpr hx) (y - z)
    · obtain ⟨m, l, hm, hl, h⟩ := positive_slopes (sub_pos.mpr hy) (x - z)
      exact ⟨l, m, hl, hm, by rwa [add_comm]⟩
  · rintro ⟨l, m, hl, hm, h⟩
    by_contra! hz
    obtain ⟨hx, hy⟩ := max_le_iff.mp hz
    linarith [Real.pi_pos, mul_nonpos_of_nonneg_of_nonpos hl.le (sub_nonpos.mpr hx),
      mul_nonpos_of_nonneg_of_nonpos hm.le (sub_nonpos.mpr hy)]

/-! ### Section 8.1. Filtration by crossings of equal labels -/

variable {R : Type} [CommRing R] {c₁ c₂ c₃ : Config G}

/-- Crossings at the vertex i. The pairs indexing the sum are unordered. -/
def Diag.vertexCross (D : Diag G) (c d : Config G) (i : Fin G.n) : ℕ :=
  ∑ x ∈ strandPairs G, if x.1.1 = i ∧ x.2.1 = i then D.cross c d x.1 x.2 else 0

theorem Diag.sum_vertexCross (D : Diag G) (c d : Config G) :
    ∑ i, D.vertexCross c d i = D.sameCross c d := by
  unfold vertexCross
  rw [Finset.sum_comm, sameCross_eq]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single x.1.1]
  · simp [eq_comm]
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

/-- The filtration on finite sums of diagrams before passing to cohomology. -/
def CrossFiltration (c d : Config G) (k : ℕ) (x : WDiag G →₀ R) : Prop :=
  ∀ D ∈ x.support, D.toDiag.sameCross c d ≤ k

/-- The simultaneous bounds at all vertices. -/
def VertexFiltration (c d : Config G) (k : Fin G.n → ℕ) (x : WDiag G →₀ R) : Prop :=
  ∀ D ∈ x.support, ∀ i, D.toDiag.vertexCross c d i ≤ k i

theorem VertexFiltration.total {k : Fin G.n → ℕ} {x : WDiag G →₀ R}
    (h : VertexFiltration c₁ c₂ k x) : CrossFiltration c₁ c₂ (∑ i, k i) x := by
  intro D hD
  rw [← Diag.sum_vertexCross]
  exact Finset.sum_le_sum fun i _ ↦ h D hD i

/-- The number of distinct zeros of the i-th discriminant in the open disk.
Multiplicities are one under the transversality assumption in IsTriangle. -/
def vertexRootNo (T : DiskData G) (i : Fin G.n) : ℕ :=
  {z ∈ 𝔻 | (T.P i z).discr = 0}.ncard

/-- The assertion of the root-count lemma for transverse triangles, summed over labels. -/
def RootCount (G : FramedQuiver) (stop : ℝ) : Prop :=
  ∀ {a b d : Config G} {L₁ : Wrapped stop a} {L₂ : Wrapped stop b} {L₃ : Wrapped stop d},
    Positive L₁ L₂ → Positive L₂ L₃ → Positive L₁ L₃ →
    ∀ {D E F : WDiag G} {T : DiskData G}, IsTriangle L₁ L₂ L₃ D E F T →
      rootNo T + F.toDiag.sameCross a d =
        D.toDiag.sameCross a b + E.toDiag.sameCross b d

/-- The assertion for a single label, with the corresponding discriminant. -/
def VertexRootCount (G : FramedQuiver) (stop : ℝ) : Prop :=
  ∀ {a b d : Config G} {L₁ : Wrapped stop a} {L₂ : Wrapped stop b} {L₃ : Wrapped stop d},
    Positive L₁ L₂ → Positive L₂ L₃ → Positive L₁ L₃ →
    ∀ {D E F : WDiag G} {T : DiskData G}, IsTriangle L₁ L₂ L₃ D E F T →
    ∀ i, vertexRootNo T i + F.toDiag.vertexCross a d i =
      D.toDiag.vertexCross a b i + E.toDiag.vertexCross b d i

variable {η ħ : R} {ε : RootSign G stop}
  {L₁ : Wrapped stop c₁} {L₂ : Wrapped stop c₂} {L₃ : Wrapped stop c₃}
  {D E F : WDiag G}

theorem RootCount.filtered (h : RootCount G stop) (h₁₂ : Positive L₁ L₂)
    (h₂₃ : Positive L₂ L₃) (h₁₃ : Positive L₁ L₃)
    (hm : muCoeff η ħ ε L₁ L₂ L₃ D E F ≠ 0) :
    F.toDiag.sameCross c₁ c₃ ≤ D.toDiag.sameCross c₁ c₂ + E.toDiag.sameCross c₂ c₃ := by
  obtain ⟨T, hT⟩ := nonempty_of_muCoeff_ne_zero hm
  rw [← h h₁₂ h₂₃ h₁₃ hT]
  exact Nat.le_add_left _ _

theorem VertexRootCount.filtered (h : VertexRootCount G stop) (h₁₂ : Positive L₁ L₂)
    (h₂₃ : Positive L₂ L₃) (h₁₃ : Positive L₁ L₃)
    (hm : muCoeff η ħ ε L₁ L₂ L₃ D E F ≠ 0) (i : Fin G.n) :
    F.toDiag.vertexCross c₁ c₃ i ≤
      D.toDiag.vertexCross c₁ c₂ i + E.toDiag.vertexCross c₂ c₃ i := by
  obtain ⟨T, hT⟩ := nonempty_of_muCoeff_ne_zero hm
  rw [← h h₁₂ h₂₃ h₁₃ hT i]
  exact Nat.le_add_left _ _

/-- Equality in the filtration bound picks out precisely the triangles counted
in the complement of the root divisor. -/
theorem RootCount.top_iff (h : RootCount G stop) (h₁₂ : Positive L₁ L₂)
    (h₂₃ : Positive L₂ L₃) (h₁₃ : Positive L₁ L₃) {T : DiskData G}
    (hT : IsTriangle L₁ L₂ L₃ D E F T) :
    F.toDiag.sameCross c₁ c₃ = D.toDiag.sameCross c₁ c₂ + E.toDiag.sameCross c₂ c₃ ↔
      rootNo T = 0 := by
  have := h h₁₂ h₂₃ h₁₃ hT
  omega

/-! ### Section 8.2. Continuation on the two sides -/

open Classical in
/-- In the count model both elementary continuation maps leave this generator fixed.
We quantify over the regular triples used by ContStep. -/
def RobustDiagram (η ħ : R) (ε : RootSign G stop) (a b : Config G) (D : WDiag G) : Prop :=
  (∀ (A A' : Wrapped stop a) (B : Wrapped stop b), RegularTriple A' A B →
    IsGenerator A' A WDiag.one → IsGenerator A B D → IsGenerator A' B D ∧
    ∀ E, muCoeff η ħ ε A' A B WDiag.one D E = if E = D then 1 else 0) ∧
  (∀ (A : Wrapped stop a) (B B' : Wrapped stop b), RegularTriple A B B' →
    IsGenerator A B D → IsGenerator B B' WDiag.one → IsGenerator A B' D ∧
    ∀ E, muCoeff η ħ ε A B B' D WDiag.one E = if E = D then 1 else 0)

/-- The robustness assertion for elementary diagrams with specified signs. -/
def ElementaryRobust (η ħ : R) (ε : RootSign G stop) : Prop :=
  ∀ a b : Config G, ∀ D, IsElementary a b D → RobustDiagram η ħ ε a b D

/-- A competitor in the same multidegree with a strictly smaller crossing vector. -/
def LowerCompetitor (a b : Config G) (cut : ℝ) (D E : WDiag G) : Prop :=
  E.twiceQ a b = D.twiceQ a b ∧
  (∀ i, E.toDiag.vertexDegree a b cut i = D.toDiag.vertexDegree a b cut i) ∧
  (∀ i, E.toDiag.vertexCross a b i ≤ D.toDiag.vertexCross a b i) ∧
  ∃ i, E.toDiag.vertexCross a b i < D.toDiag.vertexCross a b i

theorem LowerCompetitor.strict {cut : ℝ} (h : LowerCompetitor c₁ c₂ cut D E) :
    E.toDiag.sameCross c₁ c₂ < D.toDiag.sameCross c₁ c₂ := by
  rw [← Diag.sum_vertexCross, ← Diag.sum_vertexCross]
  obtain ⟨_, _, hle, i, hi⟩ := h
  exact Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨i, Finset.mem_univ _, hi⟩

/-- Only crossings of equal labels contribute negatively to the degree. -/
theorem WDiag.twiceQ_lower (D : WDiag G) (a b : Config G) :
    -(2 * (D.toDiag.sameCross a b : ℤ)) ≤ D.twiceQ a b := by
  unfold twiceQ
  have h₁ := Finset.sum_nonneg (s := strandPairs G)
    (f := fun x ↦ if G.arr x.1.1 x.2.1 ∨ G.arr x.2.1 x.1.1 then
      (D.toDiag.cross a b x.1 x.2 : ℤ) else 0) (fun _ _ ↦ by split <;> simp)
  have h₂ := Finset.sum_nonneg (s := Finset.univ)
    (f := fun p : Strand G ↦ ∑ r : G.Red, if G.redLab r = p.1 then
      (D.toDiag.crossRed a b p r : ℤ) else 0)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split <;> simp)
  linarith [show 0 ≤ ∑ p : Strand G, (D.wt p : ℤ) by positivity]

/-- The positive contribution from all interacting crossings of different kinds
cannot exceed the number of crossings of different labels or with red strands. -/
theorem WDiag.twiceQ_upper (D : WDiag G) (a b : Config G) (h : D.wt = 0) :
    D.twiceQ a b + 3 * D.toDiag.sameCross a b ≤ (D.toDiag.totalCross a b : ℤ) := by
  have h₁ : (∑ x ∈ strandPairs G, if G.arr x.1.1 x.2.1 ∨ G.arr x.2.1 x.1.1 then
      (D.toDiag.cross a b x.1 x.2 : ℤ) else 0) + D.toDiag.sameCross a b ≤
      ∑ x ∈ strandPairs G, (D.toDiag.cross a b x.1 x.2 : ℤ) := by
    rw [Diag.sameCross_eq, Nat.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases hx : x.1.1 = x.2.1
    · simp [hx, G.irrefl]
    · simp only [ite_eq_right hx, Nat.cast_zero, add_zero]
      split <;> simp
  have h₂ : (∑ p : Strand G, ∑ r : G.Red, if G.redLab r = p.1 then
      (D.toDiag.crossRed a b p r : ℤ) else 0) ≤
      ∑ p : Strand G, ∑ r : G.Red, (D.toDiag.crossRed a b p r : ℤ) := by
    exact Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ by split <;> simp
  simp only [twiceQ, h, Pi.zero_apply, Nat.cast_zero, Finset.sum_const_zero,
    Diag.totalCross, Nat.cast_add, Nat.cast_sum]
  linarith

/-- The degree argument of Proposition 8.7. -/
theorem no_lower_elementary {cut : ℝ} (h : IsElementary c₁ c₂ D) :
    ¬ LowerCompetitor c₁ c₂ cut D E := by
  intro he
  have hl := he.strict
  rcases h with ⟨rfl, hd, _⟩ | ⟨h₁, h₂⟩
  · simp [hd] at hl
  · have hq := E.twiceQ_lower c₁ c₂
    rw [he.1] at hq
    have := D.twiceQ_upper c₁ c₂ h₂
    omega

/-- The criterion for robustness, in the coefficient model for the given sign choice. -/
def RobustnessCriterion (η ħ : R) (ε : RootSign G stop) (cut : ℝ) : Prop :=
  ∀ (a b : Config G) (D : WDiag G), (∀ E, ¬ LowerCompetitor a b cut D E) →
    RobustDiagram η ħ ε a b D

theorem RobustnessCriterion.elementary {cut : ℝ} (h : RobustnessCriterion η ħ ε cut) :
    ElementaryRobust η ħ ε :=
  fun a b D hD ↦ h a b D fun _ ↦ no_lower_elementary hD

/-- Vanishing in the diagram module below the filtration bound of Lemma 8.7a. -/
theorem zero_of_low_degree {k : ℕ} {q : ℤ} {x : WDiag G →₀ R}
    (hf : CrossFiltration c₁ c₂ k x) (hq : ∀ D ∈ x.support, D.twiceQ c₁ c₂ = q)
    (hl : q < -(2 * (k : ℤ))) : x = 0 := by
  ext D
  by_contra hn
  have hs := Finsupp.mem_support_iff.mpr hn
  have := hf D hs
  have he := hq D hs
  have h := D.twiceQ_lower c₁ c₂
  omega

open CategoryTheory in
/-- The two equations of the dot-crossing proposition, in a linear category.
Dots at the source and the target are distinguished. The morphism e is the resolution.
One sign applies to both equations. -/
def DotCrossingSigns {C : Type*} [Category C] [Preadditive C] [Linear R C]
    {P Q : C} (ħ : R) (s e : P ⟶ Q) (t₁ t₂ : P ⟶ P) (u₁ u₂ : Q ⟶ Q) : Prop :=
  ∃ ε : ℤˣ, (s ≫ u₁) - (t₂ ≫ s) = (((ε : ℤ) : R) * ħ) • e ∧
    (t₁ ≫ s) - (s ≫ u₂) = (((ε : ℤ) : R) * ħ) • e

/-! ### Grading and winding assertions for the count model -/

/-- The part of Proposition 6.0c about products. We impose the two equalities on each
transverse triangle. They then also hold for every term of the signed count. -/
def TriangleDegrees (G : FramedQuiver) (stop : ℝ) : Prop :=
  ∀ {a b d : Config G} {A : Wrapped stop a} {B : Wrapped stop b} {C : Wrapped stop d},
    Positive A B → Positive B C → Positive A C →
    ∀ {D E F : WDiag G} {T : DiskData G}, IsTriangle A B C D E F T →
      F.twiceQ a d = D.twiceQ a b + E.twiceQ b d ∧
      ∀ cut i, F.toDiag.vertexDegree a d cut i =
        D.toDiag.vertexDegree a b cut i + E.toDiag.vertexDegree b d cut i

theorem TriangleDegrees.of_muCoeff (h : TriangleDegrees G stop) (h₁₂ : Positive L₁ L₂)
    (h₂₃ : Positive L₂ L₃) (h₁₃ : Positive L₁ L₃)
    (hm : muCoeff η ħ ε L₁ L₂ L₃ D E F ≠ 0) :
    F.twiceQ c₁ c₃ = D.twiceQ c₁ c₂ + E.twiceQ c₂ c₃ ∧
      ∀ cut i, F.toDiag.vertexDegree c₁ c₃ cut i =
        D.toDiag.vertexDegree c₁ c₂ cut i + E.toDiag.vertexDegree c₂ c₃ cut i := by
  obtain ⟨_, hT⟩ := nonempty_of_muCoeff_ne_zero hm
  exact h h₁₂ h₂₃ h₁₃ hT

/-- The ordered product h_i on the chart with labelled base coordinates. -/
def rootRatio (y : Strand G → ℂ) (i : Fin G.n) : ℂ :=
  ∏ a : Fin (G.d i), ∏ b : Fin (G.d i), if a = b then 1 else 1 - y ⟨i, a⟩ / y ⟨i, b⟩

/-- In the path through a corner the first argument runs up to the point along the first
wrapped copy. The second runs from the point back to the unit torus on the second copy.
The second copy is indexed by the original strands. -/
def vertexPath (L : Wrapped stop c) (L' : Wrapped stop c') (D : WDiag G)
    (ρ : Strand G → ℝ) (i : Fin G.n) (t : ℝ) : ℂ :=
  rootRatio (fun p ↦
    if t ≤ 1 then Complex.exp (t * ρ p + L.g p (t * ρ p) * Complex.I)
    else Complex.exp ((2 - t) * ρ p + L'.g (D.act p) ((2 - t) * ρ p) * Complex.I)) i

/-- The winding assertion of Lemma 8.1b for the straight paths in logarithmic radii.
The chosen argument starts at zero and ends at the prescribed whole number of turns. -/
def VertexTurns (G : FramedQuiver) (stop : ℝ) : Prop :=
  ∀ {a b : Config G} {A : Wrapped stop a} {B : Wrapped stop b}, Positive A B →
    ∀ {D : WDiag G} {ρ r : Strand G → ℝ}, MeetsAt A B D ρ r →
    ∀ i, let h := vertexPath A B D ρ i
      ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc 0 2) ∧ θ 0 = 0 ∧
        θ 2 = 2 * π * D.toDiag.vertexCross a b i ∧
        ∀ t ∈ Icc (0 : ℝ) 2, h t ≠ 0 ∧ h t = ‖h t‖ * Complex.exp (θ t * Complex.I)

/-- The triangle bound extends by bilinearity to arbitrary cochains. -/
theorem RootCount.cochain_filtered (h : RootCount G stop) (h₁₂ : Positive L₁ L₂)
    (h₂₃ : Positive L₂ L₃) (h₁₃ : Positive L₁ L₃)
    {k l : ℕ} {x y : WDiag G →₀ R} (hx : CrossFiltration c₁ c₂ k x)
    (hy : CrossFiltration c₂ c₃ l y) :
    CrossFiltration c₁ c₃ (k + l) (cochainMul η ħ ε L₁ L₂ L₃ x y) := by
  let S := {F : WDiag G | F.toDiag.sameCross c₁ c₃ ≤ k + l}
  have hxy : cochainMul η ħ ε L₁ L₂ L₃ x y ∈ Finsupp.supported R R S := by
    refine Submodule.sum_mem _ fun D hD ↦ Submodule.sum_mem _ fun E hE ↦
      Submodule.smul_mem _ _ ?_
    refine (Finsupp.mem_supported R _).2 fun F hF ↦ ?_
    rw [Finset.mem_coe, Finsupp.mem_support_iff, muCochain] at hF
    split at hF
    · exact (h.filtered h₁₂ h₂₃ h₁₃ hF).trans (Nat.add_le_add (hx D hD) (hy E hE))
    · exact (hF rfl).elim
  exact fun _ hF ↦ (Finsupp.mem_supported R _).1 hxy hF

/-- Proposition 7.2 follows from the count away from both divisors and the matter
intersection formula of Lemma 7.1a. -/
theorem UnbranchedTriangleLaw.taut (h : UnbranchedTriangleLaw G stop)
    (hs : Stage1 G stop) : TautTriangleProduct G stop := by
  classical
  intro a b d A B C h₁₂ h₂₃ h₁₃ D E hd he ht
  have ha := fun F T (hT : IsTriangle A B C D E F T) (hR : rootNo T = 0) ↦
    h.avoids_matter h₁₂ h₂₃ h₁₃ hT hR ht
  obtain ⟨hb, hr⟩ := (Diag.totalCross_comp_eq_iff _ _ _ _ _).mp ht
  have hb' : ∀ p q, bigon D.toDiag E.toDiag a b d p q = 0 := by
    intro p q
    by_cases hp : p = q
    · simp [bigon, hp]
    · exact hb p q hp
  have hc : ∀ F, {T ∈ Triangles A B C D E F | rootNo T = 0}.encard =
      if F = D.join E then 1 else 0 := by
    intro F
    have hh : {T ∈ Triangles A B C D E F | rootNo T = 0} =
        {T ∈ Triangles A B C D E F | matterNo T = 0 ∧ rootNo T = 0} :=
      Set.ext fun T ↦ ⟨fun hT ↦ ⟨hT.1, ha F T hT.1 hT.2, hT.2⟩, fun hT ↦ ⟨hT.1, hT.2.2⟩⟩
    rw [hh, hs a b d A B C h₁₂ h₂₃ h₁₃ D E F hd he]
    simp [NoRootBigon, hb', hr, WDiag.join, WDiag.ext_iff, Diag.ext_iff, funext_iff, and_assoc]
  refine ⟨?_, hc, ha⟩
  have hcard := hc (D.join E)
  rw [ite_eq_left rfl, Set.encard_eq_one] at hcard
  obtain ⟨T, hT⟩ := hcard
  have hmem : T ∈ {T ∈ Triangles A B C D E (D.join E) | rootNo T = 0} := by simp [hT]
  obtain ⟨ρ, r, _, hm⟩ := hmem.1.corner₁₃
  exact ⟨ρ, r, hm⟩

/-! ### Classes of intersection points in a supplied linear category -/

open CategoryTheory

universe v u

section Classes

variable {𝓕 : Type u} [Category.{v} 𝓕] [Preadditive 𝓕]
  (T : Config G → 𝓕)
  (ι : ∀ {a b : Config G}, Wrapped stop a → Wrapped stop b → WDiag G → (T a ⟶ T b))

/-- Corollary 7.4. In the root complement an intersection class is the basis vector
of its uncorrected diagram, independently of the representatives. -/
def RootComplementBasis [Linear (Polynomial ℂ) 𝓕] : Prop :=
  ∀ a b : Config G, ∃ e : (T a ⟶ T b) ≃ₗ[Polynomial ℂ] (WDiag G →₀ Polynomial ℂ),
    ∀ (A : Wrapped stop a) (B : Wrapped stop b), RegularPair A B →
    ∀ D, IsGenerator A B D → e (ι A B D) = Finsupp.single D 1

variable [Linear (Coef ℂ) 𝓕]

/-- The classes spanned by generators with strictly fewer than k crossings.
The paper's step of index k is therefore hwLT at k + 1. -/
def hwLT (a b : Config G) (k : ℕ) : Submodule (Coef ℂ) (T a ⟶ T b) :=
  Submodule.span (Coef ℂ) {x | ∃ (A : Wrapped stop a) (B : Wrapped stop b),
    RegularPair A B ∧ ∃ D, IsGenerator A B D ∧ D.toDiag.sameCross a b < k ∧ x = ι A B D}

/-- Corollary 8.3. The class of a diagram has a canonical name modulo lower terms. -/
def GradedWrappedBasis : Prop :=
  ∀ (a b : Config G) (k : ℕ),
    let L := hwLT T ι a b k
    let U := hwLT T ι a b (k + 1)
    let P := {D : WDiag G // D.toDiag.sameCross a b = k}
    ∃ e : (↥U ⧸ L.comap U.subtype) ≃ₗ[Coef ℂ] (P →₀ Coef ℂ),
      ∀ (A : Wrapped stop a) (B : Wrapped stop b), RegularPair A B →
      ∀ D : P, IsGenerator A B D.val →
        ∃ h : ι A B D.val ∈ U, e ((L.comap U.subtype).mkQ ⟨_, h⟩) = Finsupp.single D 1

/-- Lemma 8.3a, including the filtration of the identities. -/
def FilteredWrapped : Prop :=
  (∀ (a b d : Config G) (k l : ℕ) (x : T a ⟶ T b) (y : T b ⟶ T d),
    x ∈ hwLT T ι a b (k + 1) → y ∈ hwLT T ι b d (l + 1) →
    x ≫ y ∈ hwLT T ι a d (k + l + 1)) ∧ ∀ a, 𝟙 (T a) ∈ hwLT T ι a a 1

/-- The associated graded of the supplied model, expressed by the same symbol maps
as GradedPresentation in Section 4.4. Their kernels are the preceding filtration
steps, and their images decompose the morphisms at ħ = 0 over both variables. -/
def GradedWrappedPresentation : Prop :=
  let Y := klrwObj (Coef ℂ) (MvPolynomial.X 0) 0 (G := G)
  let V := hwLT T ι
  ∃ σ : ∀ (a b : Config G) (k : ℕ), ↥(V a b (k + 1)) →ₗ[Coef ℂ] (Y a ⟶ Y b),
    (∀ a b k f, σ a b k f = 0 ↔ f.val ∈ V a b k) ∧
    (∀ (a b : Config G) (f : Y a ⟶ Y b), ∃! g : ℕ → (Y a ⟶ Y b),
      (Function.support g).Finite ∧ (∀ k, g k ∈ LinearMap.range (σ a b k)) ∧
      ∑ᶠ k, g k = f) ∧
    (∀ a b d k l (f : V a b (k + 1)) (g : V b d (l + 1)),
      ∃ h : f.val ≫ g.val ∈ V a d (k + l + 1),
        σ a d (k + l) ⟨_, h⟩ = σ a b k f ≫ σ b d l g) ∧
    ∀ a b (A : Wrapped stop a) (B : Wrapped stop b), RegularPair A B →
    ∀ D, IsGenerator A B D → ∀ w : Word a b, w.Represents D →
      let k := D.toDiag.sameCross a b
      ∃ h : ι A B D ∈ V a b (k + 1),
        σ a b k ⟨_, h⟩ = cls (Coef ℂ) (MvPolynomial.X 0) 0 w

end Classes

/-! ### Order of the strands in the absence of equal-label crossings -/

/-- Counting the passages at one vertex is independent of the cut for endomorphisms.
For general source and target it differs from the winding sum by two endpoint terms. -/
theorem Diag.vertexDegree_eq (D : Diag G) (a b : Config G) (cut : ℝ) (i : Fin G.n) :
    D.vertexDegree a b cut i = (∑ j : Fin (G.d i), D.wind ⟨i, j⟩) +
      (∑ j : Fin (G.d i), level (b.ang ⟨i, j⟩ - cut)) -
      (∑ j : Fin (G.d i), level (a.ang ⟨i, j⟩ - cut)) := by
  have h : ∀ p, D.cutCount a b cut p =
      D.wind p + level (b.ang (D.act p) - cut) - level (a.ang p - cut) := by
    intro p
    rw [cutCount, top, add_sub_right_comm, level_add_int, add_comm]
  simp only [vertexDegree, h, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [← Equiv.sum_comp (D.perm i) (fun j ↦ level (b.ang ⟨i, j⟩ - cut))]
  rfl

/-- A crossing-free diagram at one label preserves every pairwise level at that label. -/
theorem Diag.level_eq_of_sameCross_zero {D : Diag G} {a b : Config G}
    (h : D.sameCross a b = 0) (p q : Strand G) (hpq : p.1 = q.1) :
    level (D.top b p - D.top b q) = level (a.ang p - a.ang q) := by
  rw [sameCross_eq] at h
  have h₀ := two_mul_sum_strandPairs
    (fun x y ↦ if x.1 = y.1 then D.cross a b x y else 0)
    (fun x y ↦ by simp only [eq_comm (a := x.1), D.cross_comm' a b x y]) (fun x ↦ by simp)
  rw [h, mul_zero, eq_comm] at h₀
  simp only [Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies] at h₀
  have hz : D.cross a b p q = 0 := by simpa [hpq] using h₀ p q
  unfold cross at hz
  omega

/-- At a fixed vertex, summing the levels of a lifted endpoint relative to all target
points measures the number of places by which the strands have shifted in cyclic order. -/
theorem Diag.endpoint_levels {D : Diag G} {a b : Config G} (h : D.sameCross a b = 0)
    (i : Fin G.n) (j : Fin (G.d i)) :
    (∑ k : Fin (G.d i), level (D.top b ⟨i, j⟩ - b.ang ⟨i, k⟩)) =
      (∑ k : Fin (G.d i), level (a.ang ⟨i, j⟩ - a.ang ⟨i, k⟩)) +
        ∑ k : Fin (G.d i), D.wind ⟨i, k⟩ := by
  rw [← Equiv.sum_comp (D.perm i) (fun k ↦ level (D.top b ⟨i, j⟩ - b.ang ⟨i, k⟩)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← level_eq_of_sameCross_zero h ⟨i, j⟩ ⟨i, k⟩ rfl, ← level_add_int]
  congr 1
  change _ = D.top b ⟨i, j⟩ - (b.ang ⟨i, D.perm i k⟩ + _) + _
  ring

/-- The endpoint level sum jumps at every possible lifted endpoint. -/
theorem Diag.endpoint_levels_strict (D : Diag G) (b : Config G) (i : Fin G.n)
    (j : Fin (G.d i)) {x : ℝ} (h : x < D.top b ⟨i, j⟩) :
    (∑ k : Fin (G.d i), level (x - b.ang ⟨i, k⟩)) <
      ∑ k : Fin (G.d i), level (D.top b ⟨i, j⟩ - b.ang ⟨i, k⟩) := by
  refine Finset.sum_lt_sum (fun k _ ↦ Int.floor_mono
    (div_le_div_of_nonneg_right (sub_le_sub h.le le_rfl) Real.two_pi_pos.le))
    ⟨D.perm i j, Finset.mem_univ _, ?_⟩
  have e : D.top b ⟨i, j⟩ - b.ang ⟨i, D.perm i j⟩ = 0 + 2 * π * D.wind ⟨i, j⟩ := by
    unfold top act
    ring
  rw [e, level_add_int, level_zero, zero_add, level, Int.floor_lt, div_lt_iff₀ Real.two_pi_pos]
  unfold top act at h
  linarith

/-- The equivariant degrees uniquely determine the underlying diagram without
equal-label crossings. This is the uniqueness assertion in Lemma 8.7a(2). -/
theorem Diag.eq_of_vertexDegree {D E : Diag G} {a b : Config G} {cut : ℝ}
    (hd : D.sameCross a b = 0) (he : E.sameCross a b = 0)
    (hw : ∀ i, D.vertexDegree a b cut i = E.vertexDegree a b cut i) : D = E := by
  have htop : ∀ p, D.top b p = E.top b p := by
    rintro ⟨i, j⟩
    have h := hw i
    rw [vertexDegree_eq, vertexDegree_eq, sub_left_inj, add_left_inj] at h
    have H := endpoint_levels hd i j
    rw [h, ← endpoint_levels he i j] at H
    exact le_antisymm (not_lt.mp fun h' ↦ (endpoint_levels_strict D b i j h').ne H.symm)
      (not_lt.mp fun h' ↦ (endpoint_levels_strict E b i j h').ne H)
  have hact : ∀ p, D.act p = E.act p := by
    intro p
    by_contra hne
    apply b.ang_sub_ne hne (E.wind p - D.wind p)
    push_cast
    have h := htop p
    unfold top at h
    linarith
  apply Diag.ext
  · funext i
    apply Equiv.ext
    intro j
    have h := hact ⟨i, j⟩
    simpa [act] using h
  · funext p
    have h := htop p
    rw [top, top, hact, add_right_inj, mul_right_inj' Real.two_pi_pos.ne'] at h
    exact_mod_cast h

/-- At a fixed underlying diagram every added dot raises twice the degree by two. -/
theorem WDiag.twiceQ_of_zero_weight (D E : WDiag G) (a b : Config G)
    (hd : D.toDiag = E.toDiag) (he : E.wt = 0) :
    D.twiceQ a b = E.twiceQ a b + 2 * (∑ p, (D.wt p : ℤ)) := by
  simp only [twiceQ, hd, he, Pi.zero_apply, Nat.cast_zero, Finset.sum_const_zero]
  ring

/-- A degree-zero endomorphism diagram without crossings of equal labels is vertical
and has no dots. This singles out the candidate for the continuation element. -/
theorem WDiag.eq_one_of_degrees {cut : ℝ} (hd : D.toDiag.sameCross c c = 0)
    (hq : D.twiceQ c c = 0) (hv : ∀ i, D.toDiag.vertexDegree c c cut i = 0) :
    D = WDiag.one := by
  have he : D.toDiag = Diag.one :=
    Diag.eq_of_vertexDegree (cut := cut) hd (Diag.sameCross_one c)
      (fun i ↦ by rw [hv, Diag.vertexDegree_eq]; simp [Diag.one])
  have hw : D.wt = 0 := by
    have h := D.twiceQ_of_zero_weight WDiag.one c c he rfl
    have h₀ : (WDiag.one : WDiag G).twiceQ c c = 0 := by simp [twiceQ, WDiag.one]
    rw [hq, h₀, zero_add] at h
    have hs : ∑ p, D.wt p = 0 := by
      exact_mod_cast (show (∑ p, (D.wt p : ℤ)) = 0 by omega)
    funext p
    exact (Finset.sum_eq_zero_iff.mp hs) p (Finset.mem_univ _)
  exact WDiag.ext (congrArg Diag.perm he) (congrArg Diag.wind he) hw

open Classical in
/-- Corollary 7.3 from the root-free triangle assertion. The outer intersection with
the original diagram exists, and the only root-free triangle has that output. -/
theorem TautTriangleProduct.one_left (h : TautTriangleProduct G stop)
    {A A' : Wrapped stop c} {B : Wrapped stop c'}
    (h₁₂ : Positive A' A) (h₂₃ : Positive A B) (h₁₃ : Positive A' B)
    (he : IsInter A' A WDiag.one) (hd : IsInter A B D) :
    IsInter A' B D ∧ ∀ F, {T ∈ Triangles A' A B WDiag.one D F | rootNo T = 0}.encard =
      if F = D then 1 else 0 := by
  obtain ⟨hi, hc, _⟩ := h h₁₂ h₂₃ h₁₃ he hd (by simp [WDiag.one])
  have hD : WDiag.one.join D = D := by
    simp [WDiag.join, WDiag.one]
  simpa only [hD] using And.intro hi hc

/-! ### One-corner disks with moving boundary -/

/-- A positive isotopy of wrapped products, stationary near the ends of the time
interval. The two boundary conditions at the marked point are ordered. -/
structure ContinuationPath (stop : ℝ) (a : Config G) where
  K : ℝ → Wrapped stop a
  base : ∀ p, ContDiff ℝ ∞ (fun x : ℝ × ℝ ↦ (K x.1).g p x.2)
  fibre : ∀ p, ContDiff ℝ ∞ (fun x : ℝ × ℝ ↦ (K x.1).h p x.2)
  stationary : ∃ δ ∈ Ioo (0 : ℝ) π, (∀ t ≤ δ, K t = K 0) ∧
    ∀ t ≥ 2 * π - δ, K t = K (2 * π)
  increasing : ∀ p, ∀ s t : ℝ, s ≤ t → ∀ᶠ r in atTop,
    (K s).g p r ≤ (K t).g p r ∧ (K s).h p r ≤ (K t).h p r ∧
    (K t).g p (-r) ≤ (K s).g p (-r) ∧ (K t).h p (-r) ≤ (K s).h p (-r)
  ordered : Positive (K (2 * π)) (K 0)

/-- The disk leaves its corner on the more wrapped copy and returns along the less
wrapped one. Thus its counterclockwise boundary follows the isotopy in reverse.
We use the same transverse polynomial model as for triangles. -/
def continuationDisks (P : ContinuationPath stop c) (D : WDiag G) : Set (DiskData G) :=
  {T | IsWeakDisk T ∧ IsTransverse T ∧ Lifts T ∧
    (∀ t ∈ Icc (0 : ℝ) (2 * π), ∃ ρ r, T.On (circ t) (P.K (2 * π - t)) ρ r) ∧
    ∃ ρ r, T.On 1 (P.K (2 * π)) ρ r ∧ MeetsAt (P.K (2 * π)) (P.K 0) D ρ r}

/-- Degree preservation on one-corner disks, the continuation part of Proposition 6.0c. -/
def ContinuationDegrees (G : FramedQuiver) (stop : ℝ) : Prop :=
  ∀ (a : Config G) (P : ContinuationPath stop a) (D : WDiag G),
    (continuationDisks P D).Nonempty →
    D.twiceQ a a = 0 ∧ ∀ cut i, D.toDiag.vertexDegree a a cut i = 0

/-- The signed weight, including the tail convention. The sign from orientations
is supplied for each disk. -/
def continuationWeight (η ħ : R) (sign : DiskData G → ℤˣ) (T : DiskData G) : R :=
  (((sign T : ℤ) * (-1) ^ tailNo T : ℤ) : R) * η ^ matterNo T * ħ ^ rootNo T

open Classical in
/-- Lemma 7.3a at a given isotopy and with the supplied orientation signs. The weight
ring is left arbitrary so the same equality can be used after extending coefficients. -/
def RootFreeContinuation (P : ContinuationPath stop c) (η : R)
    (sign : DiskData G → ℤˣ) : Prop :=
  IsInter (P.K (2 * π)) (P.K 0) WDiag.one ∧
  ∀ D, let S := {T ∈ continuationDisks P D | rootNo T = 0}
    S.Finite ∧ (∑ᶠ T ∈ S, continuationWeight η 0 sign T) = if D = WDiag.one then 1 else 0

open Classical in
/-- Lemma 8.2a for the same choices. All disks in the count miss the root divisor.
The coefficient of the identity diagram is one and all other coefficients vanish. -/
def ContinuationElement (P : ContinuationPath stop c) (η ħ : R)
    (sign : DiskData G → ℤˣ) : Prop :=
  IsInter (P.K (2 * π)) (P.K 0) WDiag.one ∧
  ∀ D, let S := continuationDisks P D
    S.Finite ∧ (∀ T ∈ S, rootNo T = 0) ∧
    (∑ᶠ T ∈ S, continuationWeight η ħ sign T) = if D = WDiag.one then 1 else 0

/-- The boundary winding formula summed over the vertices. The minus sign comes from
traversing the output path in reverse. -/
def OneCornerWinding (P : ContinuationPath stop c) : Prop :=
  ∀ D, ∀ T ∈ continuationDisks P D, (rootNo T : ℤ) = -(D.toDiag.sameCross c c : ℤ)

theorem OneCornerWinding.vanish {P : ContinuationPath stop c} (h : OneCornerWinding P)
    {T : DiskData G} (hT : T ∈ continuationDisks P D) :
    rootNo T = 0 ∧ D.toDiag.sameCross c c = 0 := by
  have := h D T hT
  omega

theorem OneCornerWinding.identity {P : ContinuationPath stop c} (h : OneCornerWinding P)
    (hd : ContinuationDegrees G stop) {T : DiskData G} (hT : T ∈ continuationDisks P D) :
    D = WDiag.one := by
  obtain ⟨hq, hv⟩ := hd c P D ⟨T, hT⟩
  exact WDiag.eq_one_of_degrees (h.vanish hT).2 hq (hv 0)

/-- Removing the root divisor does not change the continuation element once the
winding formula is known and both counts use the same signs. -/
theorem OneCornerWinding.continuation {P : ContinuationPath stop c} (h : OneCornerWinding P)
    {sign : DiskData G → ℤˣ} (h₀ : RootFreeContinuation P η sign) :
    ContinuationElement P η ħ sign := by
  classical
  refine ⟨h₀.1, fun D ↦ ?_⟩
  have hs : {T ∈ continuationDisks P D | rootNo T = 0} = continuationDisks P D :=
    Set.ext fun _ ↦ ⟨fun ht ↦ ht.1, fun ht ↦ ⟨ht, (h.vanish ht).1⟩⟩
  have hD := h₀.2 D
  dsimp only at hD ⊢
  rw [hs] at hD
  refine ⟨hD.1, fun _ hT ↦ (h.vanish hT).1, ?_⟩
  rw [← hD.2]
  exact finsum_congr fun T ↦ finsum_congr fun hT ↦ by
    simp [continuationWeight, (h.vanish hT).1]

/-! ### An individual factor on the path of Section 6 -/

/-- One lifted logarithm along a straight isotopy at radius exp s, then along the
wrapped curve to radius exp ρ. The lift at a corner is fixed by MeetsAt.base. -/
def logLeg (θ : ℝ) (g : ℝ → ℝ) (s ρ t : ℝ) : ℂ :=
  if t ≤ 1 then (s : ℂ) + ((1 - t) * θ + t * g s : ℝ) * Complex.I
  else
    let x := (2 - t) * s + (t - 1) * ρ
    (x : ℂ) + g x * Complex.I

/-- Lemma 6.0b on the straight isotopies. Both endpoints can have arbitrary radii.
The returning logarithm uses the full winding, even for a path with identical endpoints.
The two conclusions concern a pair of black strands and a black and a red strand. -/
def FactorTurns (G : FramedQuiver) (stop : ℝ) : Prop :=
  ∀ {a b : Config G} {A : Wrapped stop a} {B : Wrapped stop b}, Positive A B →
    ∀ {D : WDiag G} {ρ r : Strand G → ℝ}, MeetsAt A B D ρ r →
    ∀ s s' : Strand G → ℝ,
      let Y := fun (t : ℝ) (p : Strand G) ↦
        if t ≤ 2 then logLeg (a.ang p) (A.g p) (s p) (ρ p) t
        else logLeg (b.ang (D.act p)) (B.g (D.act p)) (s' (D.act p)) (ρ p) (4 - t) +
          (2 * π * D.wind p : ℝ) * Complex.I
      let change := fun (Z : ℝ → ℂ) (m : ℕ) ↦
        ∃ δ : ℝ, ArgumentChange (fun t ↦ 2 * Complex.sinh (Z t / 2)) δ ∧
          δ - endpointAngle (Z 4) + endpointAngle (Z 0) = π * m
      (∀ p q : Strand G, p ≠ q → Linked p.1 q.1 →
        change (fun t ↦ Y t p - Y t q) (D.toDiag.cross a b p q)) ∧
      ∀ (p : Strand G) (j : G.Red), G.redLab j = p.1 →
        change (fun t ↦ Y t p - (G.redRad j + G.redAng j * Complex.I))
          (D.toDiag.crossRed a b p j)

/-! ### The one-red example in Section 7.2.2 -/

/-- Smooth conical extensions of the six graphs in the table, with the indicated
strict order. The first angle has been increased by a full turn on all three lifts
to put it in the interval used by Config. The red point of oneRed is 1. -/
def OneRedWrappings : Prop :=
  ∀ stop ∈ Ioo (0 : ℝ) (2 * π), ∀ r ∈ Ioo (0 : ℝ) stop,
    ∃ (a : Config oneRed) (A B C : Wrapped stop a), Positive A B ∧ Positive B C ∧
      Positive A C ∧ ∀ p : Strand oneRed, a.ang p = 2 * π - 1 ∧
        (∀ ρ ∈ Icc (-1 : ℝ) 1, A.g p ρ = a.ang p + 6 * π * ρ ∧
          B.g p ρ = a.ang p + 2 * π * ρ ∧ C.g p ρ = a.ang p) ∧
        (∀ σ ∈ Icc (-4 : ℝ) r, A.h p σ = 2 * σ - r ∧ B.h p σ = σ ∧ C.h p σ = 0)

/-- The shifted middle lift intersects the two outer lifts at radii exp(1/2)
and exp(−1). The interval on ρ = 0 straddles the chosen lift of the red point. -/
theorem oneRed_corners :
    (-1 : ℝ) + 6 * π * (1 / 2) = -1 + 2 * π + 2 * π * (1 / 2) ∧
    (-1 : ℝ) + 2 * π + 2 * π * (-1) = -1 ∧
    (∀ n : ℤ, 2 * π * n ∈ Icc (-1 : ℝ) (2 * π - 1) ↔ n = 0) := by
  refine ⟨by ring, by ring, fun n ↦ ?_⟩
  constructor
  · rintro ⟨ha, hb⟩
    rcases lt_trichotomy n 0 with h | h | h
    · have hn : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      nlinarith [Real.pi_gt_three]
    · exact h
    · have hn : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith [Real.pi_gt_three]
  · rintro rfl
    simp only [Int.cast_zero, mul_zero, mem_Icc]
    constructor <;> linarith [Real.pi_gt_three]

/-! ### One crossing in the two-strand example -/

/-- The vertical strand diagram with a dot at p. -/
def WDiag.dot (p : Strand G) : WDiag G :=
  ⟨Diag.one, fun q ↦ if q = p then 1 else 0⟩

/-- The transposition inside an arc that avoids the cut. Number its left end 0
and its right end 1, so the strand named a in the paper starts at 1. -/
def twoSwap : WDiag (oneVertex 2) :=
  WDiag.swap (G := oneVertex 2) (0 : Fin 1) (0 : Fin 2) (1 : Fin 2) 0

/-- A point of the double cover where projection has the form t ↦ z + t².
The inverse fibre coordinate P'/Q has a simple zero in this parameter. -/
def BranchPole (T : DiskData (oneVertex 2)) (z : ℂ) : Prop :=
  let i : Fin (oneVertex 2).n := (0 : Fin 1)
  ∃ y : ℂ → ℂ, AnalyticAt ℂ y 0 ∧ deriv y 0 ≠ 0 ∧
    (∀ᶠ t in nhds (0 : ℂ), (T.P i (z + t ^ 2)).IsRoot (y t)) ∧
    (T.Q i z).eval (y 0) ≠ 0 ∧
    let v := fun t : ℂ ↦
      (T.P i (z + t ^ 2)).derivative.eval (y t) / (T.Q i (z + t ^ 2)).eval (y t)
    v 0 = 0 ∧ deriv v 0 ≠ 0

/-- Example 8.1a, for a transverse polynomial triangle with the specified corners.
The lifted logarithms are exchanged, and the normalized discriminant turns once.
The resulting weight before the orientation sign is ħ. No existence is claimed. -/
def TwoStrandTriangle (stop : ℝ) : Prop :=
  ∀ (a : Config (oneVertex 2)) (A B C : Wrapped stop a),
    Positive A B → Positive B C → Positive A C →
    let i : Fin (oneVertex 2).n := (0 : Fin 1)
    let left : Strand (oneVertex 2) := ⟨i, (0 : Fin 2)⟩
    let right : Strand (oneVertex 2) := ⟨i, (1 : Fin 2)⟩
    a.ang right < a.ang left →
    ∀ T, IsTriangle A B C twoSwap (WDiag.dot left) WDiag.one T →
      (∃ x y : ℝ → ℂ, ContinuousOn x (Icc 0 (2 * π)) ∧ ContinuousOn y (Icc 0 (2 * π)) ∧
        x (2 * π) = y 0 ∧ y (2 * π) = x 0 ∧
        ∀ t ∈ Icc (0 : ℝ) (2 * π), x t ≠ y t ∧ Complex.exp (x t) ≠ Complex.exp (y t) ∧
          (T.P i (circ t)).IsRoot (Complex.exp (x t)) ∧
          (T.P i (circ t)).IsRoot (Complex.exp (y t))) ∧
      Turns (fun z ↦ -(T.P i z).discr / (T.P i z).eval 0) 1 ∧
      matterNo T = 0 ∧ rootNo T = 1 ∧
      ∀ z ∈ 𝔻, rootFn T z = 0 → BranchPole T z

open Classical in
/-- Both products at a single choice of the three wrapped copies. They have the
same dotted leading term. The coefficients a,b refer to the resolution. -/
def DotPairAt {c : Config (oneVertex 2)} (ε : RootSign (oneVertex 2) stop)
    (A B C : Wrapped stop c) (a b : ℤ) : Prop :=
  let left := WDiag.dot (G := oneVertex 2) ⟨(0 : Fin 1), (0 : Fin 2)⟩
  let right := WDiag.dot (G := oneVertex 2) ⟨(0 : Fin 1), (1 : Fin 2)⟩
  let X := right.join twoSwap
  let η : Coef ℂ := MvPolynomial.X 0
  let ħ : Coef ℂ := MvPolynomial.X 1
  let output := fun (k : ℤ) (D : WDiag (oneVertex 2)) ↦
    (if D = X then 1 else 0) + (if D = WDiag.one then (k : Coef ℂ) * ħ else 0)
  RegularTriple A B C ∧ IsGenerator A B twoSwap ∧ IsGenerator B C left ∧
    IsGenerator A B right ∧ IsGenerator B C twoSwap ∧ IsGenerator A C X ∧
    IsGenerator A C WDiag.one ∧
    ∀ D, (Triangles A B C twoSwap left D).Finite ∧ (Triangles A B C right twoSwap D).Finite ∧
      muCoeff η ħ ε A B C twoSwap left D = output a D ∧
      muCoeff η ħ ε A B C right twoSwap D = output b D

/-- Example 8.5a of the detailed version, for a given choice of orientation signs. Two
positions realize the two correction pairs with a common sign, and the dotted crossing
fails the two-sided continuation test. The geometric assertion is not proved here. -/
def DotPositions (ε : RootSign (oneVertex 2) stop) (c : Config (oneVertex 2)) : Prop :=
  let left : Strand (oneVertex 2) := ⟨(0 : Fin 1), (0 : Fin 2)⟩
  let right : Strand (oneVertex 2) := ⟨(0 : Fin 1), (1 : Fin 2)⟩
  c.ang right < c.ang left →
    (∃ e : ℤˣ, (∃ A B C : Wrapped stop c, DotPairAt ε A B C 0 (-(e : ℤ))) ∧
      (∃ A B C : Wrapped stop c, DotPairAt ε A B C (e : ℤ) 0)) ∧
    ¬ RobustDiagram (MvPolynomial.X 0 : Coef ℂ) (MvPolynomial.X 1) ε c c
      ((WDiag.dot right).join twoSwap)

/-- With fixed products the two choices of the correction coefficient give different
classes of the dotted crossing as soon as the correction is nonzero. -/
theorem dottedCrossing_ne {M : Type*} [AddGroup M] {p x x' d : M}
    (hp : p = x) (hp' : p = x' + d) (hd : d ≠ 0) : x ≠ x' := by
  rintro rfl
  exact hd (add_left_cancel (show x + d = x + 0 by rw [← hp', hp, add_zero]))

/-! ### Homogeneous classes and the error in a relation -/

section Degree

variable {𝓕 : Type u} [Category.{v} 𝓕] [Preadditive 𝓕] [Linear (Coef ℂ) 𝓕]
  (T : Config G → 𝓕)
  (ι : ∀ {a b : Config G}, Wrapped stop a → Wrapped stop b → WDiag G → (T a ⟶ T b))

/-- The homogeneous piece with twice the q-degree equal to q and vertex degrees v.
It is formed using all regular representatives, independently of the filtration. -/
def hwDegree (a b : Config G) (cut : ℝ) (q : ℤ) (v : Fin G.n → ℤ) :
    Submodule (Coef ℂ) (T a ⟶ T b) :=
  Submodule.span (Coef ℂ) {x | ∃ (A : Wrapped stop a) (B : Wrapped stop b),
    RegularPair A B ∧ ∃ D, IsGenerator A B D ∧ D.twiceQ a b = q ∧
      D.toDiag.vertexDegree a b cut = v ∧ x = ι A B D}

/-- Lemma 8.7a(1) and (2) in the supplied category. At filtration zero the
scalar conclusion uses the class of the unweighted diagram at every representative. -/
def FilteredDegreeBounds : Prop :=
  ∀ (a b : Config G) (cut : ℝ) (q : ℤ) (v : Fin G.n → ℤ) (x : T a ⟶ T b),
    x ∈ hwDegree T ι a b cut q v →
      let candidates := {D : WDiag G | D.wt = 0 ∧ D.toDiag.sameCross a b = 0 ∧
        D.toDiag.vertexDegree a b cut = v}
      (∀ k : ℕ, x ∈ hwLT T ι a b (k + 1) → q < -(2 * (k : ℤ)) → x = 0) ∧
      candidates.Subsingleton ∧
      (x ∈ hwLT T ι a b 1 →
        (candidates = ∅ → x = 0) ∧
        ∀ D ∈ candidates, (q < D.twiceQ a b → x = 0) ∧
          (q = D.twiceQ a b → ∃ β : Coef ℂ,
            (∃ (A : Wrapped stop a) (B : Wrapped stop b), RegularPair A B ∧ IsGenerator A B D) ∧
            ∀ (A : Wrapped stop a) (B : Wrapped stop b), RegularPair A B →
              IsGenerator A B D → x = β • ι A B D))

/-- Lemma 8.7a(3). The chain functor must agree with the intersection classes
of the elementary generators. Move all terms of the relation to the same side.
Its evaluation in KLRW at ħ = 0 is zero, so the signed sum of the corresponding
products in the wrapped category has filtration strictly below m. -/
def RelationDrops : Prop :=
  ∀ (dot : ∀ a : Config G, Strand G → (T a ⟶ T a))
    (move : ∀ {a b : Config G} (D : Diag G), D.totalCross a b ≤ 1 → (T a ⟶ T b)),
    (∀ (a : Config G) (A B : Wrapped stop a) (p : Strand G), RegularPair A B →
      IsGenerator A B (WDiag.dot p) → dot a p = ι A B (WDiag.dot p)) →
    (∀ (a b : Config G) (A : Wrapped stop a) (B : Wrapped stop b) (D : Diag G)
      (h : D.totalCross a b ≤ 1), RegularPair A B → IsGenerator A B ⟨D, 0⟩ →
        move D h = ι A B ⟨D, 0⟩) →
    ∀ (a b : Config G) (m n : ℕ) (w : Fin n → Word a b) (r : Fin n → Coef ℂ),
      (∀ i, (w i).CrossLE m ∧ ∀ j < m, ¬ (w i).CrossLE j) →
      (∑ i, r i • cls (Coef ℂ) (MvPolynomial.X 0) 0 (w i)) = 0 →
      (∑ i, r i • ((chainFunctor T dot move).map (w i) : T a ⟶ T b)) ∈ hwLT T ι a b m

end Degree

/-! ### Recognition by the two tests of Sections 4.3 and 7.3 -/

/-- Reverse the paths of an unweighted diagram. This reverses the underlying
matching and the winding numbers. It need not invert a morphism in KLRW. -/
def Diag.turnOver (D : Diag G) : Diag G :=
  ⟨fun i ↦ (D.perm i).symm, fun p ↦ -D.wind ⟨p.1, (D.perm p.1).symm p.2⟩⟩

theorem Diag.comp_turnOver (D : Diag G) : D.comp D.turnOver = Diag.one := by
  apply Diag.ext
  · funext i
    apply Equiv.ext
    intro j
    exact (D.perm i).symm_apply_apply j
  · funext p
    simp [Diag.comp, turnOver, Diag.one, Diag.act]

theorem Diag.turnOver_comp (D : Diag G) : D.turnOver.comp D = Diag.one := by
  apply Diag.ext
  · funext i
    apply Equiv.ext
    intro j
    exact (D.perm i).apply_symm_apply j
  · funext p
    simp [Diag.comp, turnOver, Diag.one, Diag.act]

theorem Diag.turnOver_turnOver (D : Diag G) : D.turnOver.turnOver = D := by
  calc
    _ = (D.comp D.turnOver).comp D.turnOver.turnOver := by rw [comp_turnOver, one_comp]
    _ = D := by rw [comp_assoc, comp_turnOver, comp_one]

/-- Reversing both strands negates the change of level. Its absolute value,
the number of crossings, is unchanged. This includes the red strands. -/
theorem Diag.totalCross_turnOver (D : Diag G) (a b : Config G) :
    D.turnOver.totalCross b a = D.totalCross a b := by
  have h : 2 * D.totalCross a b = 2 * D.turnOver.totalCross b a := by
    rw [two_mul_totalCross, two_mul_totalCross]
    refine Fintype.sum_bijective (Prod.map D.actPt D.actPt)
      (D.actPt_bijective.prodMap D.actPt_bijective) _ _ ?_
    rintro ⟨p,q⟩
    change D.crossPt a b p q = D.turnOver.crossPt b a (D.actPt p) (D.actPt q)
    have ht := D.lev_comp D.turnOver a p q
    rw [comp_turnOver, lev_one] at ht
    have hb : D.lev b p q = b.lev (D.actPt p) (D.actPt q) + D.windPt p - D.windPt q := rfl
    unfold crossPt
    omega
  omega

/-- Stacking a diagram with a crossing-free upper piece is always taut. -/
theorem Diag.taut_of_top_zero (D E : Diag G) (a b d : Config G) (h : E.totalCross b d = 0) :
    (D.comp E).totalCross a d = D.totalCross a b + E.totalCross b d := by
  have h₁ := D.totalCross_comp_le E a b d
  have h₂ := (D.comp E).totalCross_comp_le E.turnOver a d b
  rw [comp_assoc, comp_turnOver, comp_one, totalCross_turnOver] at h₂
  omega

/-- If a single upper crossing spoils tautness, straightening loses exactly
two crossings. The old lower diagram is the new one followed tautly by the
reverse crossing. This is the exchange step for the diagram classes. -/
theorem Diag.exchange_top {D E : Diag G} {a b d : Config G} (he : E.totalCross b d ≤ 1)
    (hn : (D.comp E).totalCross a d ≠ D.totalCross a b + E.totalCross b d) :
    E.totalCross b d = 1 ∧ (D.comp E).comp E.turnOver = D ∧
      D.totalCross a b = (D.comp E).totalCross a d + 1 := by
  have h₁ := D.totalCross_comp E a b d
  have h₂ := (D.comp E).totalCross_comp_le E.turnOver a d b
  rw [comp_assoc, comp_turnOver, comp_one, totalCross_turnOver] at h₂
  exact ⟨by omega, by rw [comp_assoc, comp_turnOver, comp_one], by omega⟩

/-- Cut off the bottom crossing in a weighted diagram. The single-crossing
piece is undotted. Relabel the dots of the remainder at the cut. -/
theorem WDiag.exists_first_crossing {D : WDiag G} {a b : Config G}
    (h : D.toDiag.totalCross a b ≠ 0) :
    ∃ (d : Config G) (E F : WDiag G), E.join F = D ∧ E.wt = 0 ∧
      E.toDiag.totalCross a d = 1 ∧ D.toDiag.totalCross a b = F.toDiag.totalCross d b + 1 := by
  have hr : D.toDiag.turnOver.totalCross b a ≠ 0 := by rw [Diag.totalCross_turnOver]; exact h
  obtain ⟨d, X, Y, hXY, hY, hlen⟩ := Diag.exists_last_crossing hr
  have hinv : Y.turnOver.comp X.turnOver = D.toDiag := by
    calc
      _ = D.toDiag.comp (D.toDiag.turnOver.comp (Y.turnOver.comp X.turnOver)) := by
        rw [← Diag.comp_assoc D.toDiag D.toDiag.turnOver, Diag.comp_turnOver, Diag.one_comp]
      _ = D.toDiag := by
        rw [← hXY, Diag.comp_assoc X, ← Diag.comp_assoc Y, Diag.comp_turnOver,
          Diag.one_comp, Diag.comp_turnOver, Diag.comp_one]
  refine ⟨d, ⟨Y.turnOver, 0⟩, ⟨X.turnOver, fun p ↦ D.wt (Y.act p)⟩, ?_, rfl, ?_, ?_⟩
  · apply WDiag.ext (congrArg Diag.perm hinv) (congrArg Diag.wind hinv)
    funext p
    change 0 + D.wt ((Y.turnOver.comp Y).act p) = D.wt p
    rw [Diag.turnOver_comp, Diag.act_one, zero_add]
  · exact (Y.totalCross_turnOver d a).trans hY
  · rw [Diag.totalCross_turnOver, hY] at hlen
    exact hlen.trans (by rw [X.totalCross_turnOver])

/-- At ħ = 0, a bigon between two distinct black strands of the same label
forces every output coefficient to vanish, regardless of the matter factors. -/
theorem hbarZeroCoeff_root_bigon {a b d : Config G} {D E : WDiag G} (F : WDiag G)
    {p q : Strand G} (hpq : p ≠ q) (hl : p.1 = q.1)
    (h : 0 < bigon D.toDiag E.toDiag a b d p q) :
    hbarZeroCoeff a b d D E F = 0 := by
  have hn : ¬ NoRootBigon D.toDiag E.toDiag a b d :=
    fun ht ↦ h.ne' (ht p q hpq hl)
  simp [hbarZeroCoeff, stage2Coeff, hn]

/-- A bilinear composition on the free diagram modules. The two tests of
Proposition 4.8 prescribe coefficients only for elementary pairs and taut stacks. -/
structure TestedComposition (G : FramedQuiver) where
  mul : Config G → Config G → Config G →
    (WDiag G →₀ Polynomial ℂ) →ₗ[Polynomial ℂ]
    (WDiag G →₀ Polynomial ℂ) →ₗ[Polynomial ℂ] (WDiag G →₀ Polynomial ℂ)
  assoc : ∀ a b d e x y z, mul a d e (mul a b d x y) z = mul a b e x (mul b d e y z)
  test : ∀ a b d D E, (IsElementary a b D ∧ IsElementary b d E ∨
      (D.toDiag.comp E.toDiag).totalCross a d =
        D.toDiag.totalCross a b + E.toDiag.totalCross b d) →
    ∀ F, mul a b d (Finsupp.single D 1) (Finsupp.single E 1) F = hbarZeroCoeff a b d D E F

namespace TestedComposition

local notation "δ" => (fun D : WDiag G ↦ Finsupp.single D (1 : Polynomial ℂ))

/-- When no crossings disappear, neither a root nor a matter factor occurs.
The two lists of weights add along the joined strands. -/
theorem taut (μ : TestedComposition G) {a b d : Config G} {D E : WDiag G}
    (h : (D.toDiag.comp E.toDiag).totalCross a d =
      D.toDiag.totalCross a b + E.toDiag.totalCross b d) :
    μ.mul a b d (δ D) (δ E) = δ (D.join E) := by
  classical
  apply Finsupp.ext
  intro F
  rw [μ.test a b d D E (.inr h), hbarZeroCoeff, stage2Coeff_taut F h, matterBigons_taut h,
    pow_zero, mul_one]
  by_cases he : F = D.join E
  · subst F
    simp [WDiag.join]
  · have hn : ¬ (F.toDiag = D.toDiag.comp E.toDiag ∧
        ∀ p, F.wt p = D.wt p + E.wt (D.act p)) :=
      fun hx ↦ he (WDiag.ext (congrArg Diag.perm hx.1)
        (congrArg Diag.wind hx.1) (funext hx.2))
    simp [hn, Ne.symm he]

/-- After a crossing and its reverse, every surviving term is vertical
apart from its weights. The coefficient can itself be a polynomial in η. -/
theorem bigon_support (μ : TestedComposition G) {a b : Config G} {D E F : WDiag G}
    (hd : IsElementary a b D) (he : IsElementary b a E)
    (hi : D.toDiag.comp E.toDiag = Diag.one)
    (hf : F ∈ (μ.mul a b a (δ D) (δ E)).support) : F.toDiag = Diag.one := by
  classical
  by_contra hn
  apply (Finsupp.mem_support_iff.mp hf)
  rw [μ.test a b a D E (.inl ⟨hd, he⟩)]
  simp [hbarZeroCoeff, stage2Coeff, hi, hn]

/-- A linear map on diagram sums is determined on any particular sum
by its values at the diagrams with nonzero coefficients there. -/
theorem on_support (f g : (WDiag G →₀ Polynomial ℂ) →ₗ[Polynomial ℂ] (WDiag G →₀ Polynomial ℂ))
    (x : WDiag G →₀ Polynomial ℂ) (h : ∀ D ∈ x.support, f (δ D) = g (δ D)) :
    f x = g x := by
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun D hD ↦ ?_
  rw [← Finsupp.smul_single_one, map_smul, map_smul, h D hD]

/-- First part of the recognition proof. Even if the lower diagram is
arbitrarily long, an elementary upper piece gives the same product. -/
theorem elementary_top (μ ν : TestedComposition G) {a b d : Config G} (D E : WDiag G)
    (he : IsElementary b d E) :
    μ.mul a b d (δ D) (δ E) = ν.mul a b d (δ D) (δ E) := by
  by_cases ht : (D.toDiag.comp E.toDiag).totalCross a d =
      D.toDiag.totalCross a b + E.toDiag.totalCross b d
  · rw [μ.taut ht, ν.taut ht]
  have hE : E.toDiag.totalCross b d ≤ 1 := by
    rcases he with ⟨rfl, h, _⟩ | h
    · simp [h]
    · exact h.1
  obtain ⟨hone, hmatch, hlen⟩ := Diag.exchange_top hE ht
  let X : WDiag G := ⟨D.toDiag.comp E.toDiag, D.wt⟩
  let Y : WDiag G := ⟨E.toDiag.turnOver, 0⟩
  have hy : Y.toDiag.totalCross d b = 1 := (E.toDiag.totalCross_turnOver b d).trans hone
  have hY : IsElementary d b Y := .inr ⟨hy.le, rfl⟩
  have hj : X.join Y = D := by
    apply WDiag.ext (congrArg Diag.perm hmatch) (congrArg Diag.wind hmatch)
    exact funext fun p ↦ add_zero (D.wt p)
  have hxy : (X.toDiag.comp Y.toDiag).totalCross a b =
      X.toDiag.totalCross a d + Y.toDiag.totalCross d b := by
    rw [hy, show X.toDiag.comp Y.toDiag = D.toDiag from hmatch]
    exact hlen
  have heq : μ.mul d b d (δ Y) (δ E) = ν.mul d b d (δ Y) (δ E) := by
    apply Finsupp.ext
    intro F
    rw [μ.test d b d Y E (.inl ⟨hY, he⟩), ν.test d b d Y E (.inl ⟨hY, he⟩)]
  have hμ := μ.taut hxy
  have hν := ν.taut hxy
  rw [hj] at hμ hν
  conv_lhs => rw [← hμ, μ.assoc]
  conv_rhs => rw [← hν, ν.assoc, ← heq]
  apply on_support
  intro F hf
  have hv := μ.bigon_support hY he E.toDiag.turnOver_comp hf
  have htop := Diag.taut_of_top_zero X.toDiag F.toDiag a d d (by rw [hv, Diag.totalCross_one])
  rw [μ.taut htop, ν.taut htop]

/-- The two local tests determine all products. Cut off the first crossing
of the upper diagram and use associativity. Each term in the intermediate
sum then has the same shorter upper diagram. -/
theorem unique (μ ν : TestedComposition G) (a b d : Config G) (D E : WDiag G) :
    μ.mul a b d (δ D) (δ E) = ν.mul a b d (δ D) (δ E) := by
  suffices ∀ n : ℕ, ∀ b : Config G, ∀ D E : WDiag G, E.toDiag.totalCross b d ≤ n →
      μ.mul a b d (δ D) (δ E) = ν.mul a b d (δ D) (δ E) by
    exact this _ b D E le_rfl
  intro n
  induction n with
  | zero =>
    intro b D E h
    have ht := Diag.taut_of_top_zero D.toDiag E.toDiag a b d (by omega)
    rw [μ.taut ht, ν.taut ht]
  | succ n ih =>
    intro b D E h
    by_cases hz : E.toDiag.totalCross b d = 0
    · exact ih b D E (by omega)
    obtain ⟨c, X, Y, hj, hx, h₁, hlen⟩ := WDiag.exists_first_crossing hz
    have ht : (X.toDiag.comp Y.toDiag).totalCross b d =
        X.toDiag.totalCross b c + Y.toDiag.totalCross c d := by
      change (X.join Y).toDiag.totalCross b d = _
      rw [hj, hlen, h₁, add_comm]
    have hμ := μ.taut ht
    have hν := ν.taut ht
    rw [hj] at hμ hν
    have hstep := μ.elementary_top ν (a := a) D X (.inr ⟨h₁.le, hx⟩)
    conv_lhs => rw [← hμ, ← μ.assoc, hstep]
    conv_rhs => rw [← hν, ← ν.assoc]
    exact on_support ((μ.mul a c d).flip (δ Y)) ((ν.mul a c d).flip (δ Y)) _
      (fun F _ ↦ ih c F Y (by omega))

end TestedComposition

/-! ### Arguments of lifted strands and interpolation of wrappings -/

/-- The difference of two lifted angles stays in its starting interval on a
connected parameter set, as long as the two angles never coincide modulo 2π. -/
theorem sameSide_on_connected {X : Type*} [TopologicalSpace X] {S : Set X}
    (hs : IsPreconnected S) {f : X → ℝ} (hf : ContinuousOn f S)
    (h : ∀ x ∈ S, ∀ n : ℤ, f x ≠ 2 * π * n) {a b : X} (ha : a ∈ S) (hb : b ∈ S) :
    SameSide (f b) (f a) := by
  obtain ⟨lo, hi⟩ := sameSide_iff.mp (show SameSide (f a) (f a) from ⟨h a ha, rfl⟩)
  apply sameSide_iff.mpr
  constructor
  · by_contra! hle
    obtain ⟨x, hx, he⟩ := hs.intermediate_value hb ha hf ⟨hle, lo.le⟩
    exact h x hx _ he
  · by_contra! hle
    obtain ⟨x, hx, he⟩ := hs.intermediate_value ha hb hf ⟨hi.le, hle⟩
    apply h x hx (level (f a) + 1)
    push_cast
    exact he

/-- If a differentiable real function has positive derivative at every zero,
all negative values occur before a given zero and all positive values after it. -/
theorem radius_order {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (h : ∀ x, f x = 0 → 0 < deriv f x) {a b : ℝ} (hb : f b = 0) :
    (f a < 0 → a < b) ∧ (0 < f a → b < a) := by
  constructor
  · intro hneg
    by_contra! hle
    have hpos := image_le_of_deriv_right_lt_deriv_boundary (f := fun x ↦ - f x)
      (f' := fun x ↦ - deriv f x) (a := b) (b := a) (B := fun _ ↦ 0) (B' := fun _ ↦ 0)
      hf.continuous.neg.continuousOn (fun x _ ↦ (hf x).hasDerivAt.neg.hasDerivWithinAt)
      (by simp [hb]) (fun x ↦ hasDerivAt_const x 0)
      (fun x _ hx ↦ by simpa using h x (by simpa using hx)) (show a ∈ Icc b a from ⟨hle, le_rfl⟩)
    linarith
  · intro hpos
    rcases lt_trichotomy a b with ha | ha | ha
    · exact (hpos.not_ge (neg_of_zero_of_deriv_pos hf h hb ha).le).elim
    · exact (hpos.ne' (ha.symm ▸ hb)).elim
    · exact ha

/-- Compare the two lifts of strand b at the radius of strand a. Their
difference at the chosen translate determines the sign of ρb − ρa. -/
theorem lifted_radius_sign {g g' : ℝ → ℝ} (hg : Differentiable ℝ g)
    (hg' : Differentiable ℝ g') (hp : PositiveCurve g g') {n : ℤ} {a b : ℝ}
    (hb : g b = g' b + 2 * π * n) :
    (g a < g' a + 2 * π * n → 0 < b - a) ∧ (g' a + 2 * π * n < g a → b - a < 0) := by
  let f := fun x ↦ g x - g' x - 2 * π * n
  have hf : Differentiable ℝ f := (hg.sub hg').sub_const _
  have ht : ∀ x, f x = 0 → 0 < deriv f x := by
    intro x hx
    unfold f at hx ⊢
    rw [deriv_sub_const, deriv_fun_sub (hg x) (hg' x)]
    exact sub_pos.mpr (hp x n (sub_eq_zero.mp hx))
  have hb' : f b = 0 := by unfold f; linarith
  have hr := radius_order (a := a) hf ht hb'
  exact ⟨fun h ↦ sub_pos.mpr (hr.1 (by unfold f; linarith)),
    fun h ↦ sub_neg.mpr (hr.2 (by unfold f; linarith))⟩

/-- Linear interpolation preserves smoothness, the conical ends, the stop
and avoidance of forbidden coincidences. This does not impose positive order
at every intermediate intersection. -/
def Wrapped.interpolate (L K : Wrapped stop c) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Wrapped stop c where
  g p r := (1 - t) * L.g p r + t * K.g p r
  h p r := (1 - t) * L.h p r + t * K.h p r
  contDiff_g p := (contDiff_const.mul (L.contDiff_g p)).add (contDiff_const.mul (K.contDiff_g p))
  contDiff_h p := (contDiff_const.mul (L.contDiff_h p)).add (contDiff_const.mul (K.contDiff_h p))
  conical p := by
    obtain ⟨A, g₀, g₁, h₀, h₁, ha, hA, hA'⟩ := L.conical p
    obtain ⟨B, u₀, u₁, v₀, v₁, hb, hB, hB'⟩ := K.conical p
    refine ⟨max A B, (1 - t) * g₀ + t * u₀, (1 - t) * g₁ + t * u₁,
      (1 - t) * h₀ + t * v₀, (1 - t) * h₁ + t * v₁, ?_, ?_, ?_⟩
    · have hv := convex_Ioo (stop - 2 * π) stop ha hb (sub_nonneg.mpr ht.2) ht.1
        (sub_add_cancel 1 t)
      simpa only [smul_eq_mul] using hv
    · intro x hx
      obtain ⟨e, f⟩ := hA x (hx.trans (neg_le_neg (le_max_left A B)))
      obtain ⟨e', f'⟩ := hB x (hx.trans (neg_le_neg (le_max_right A B)))
      simp only [e, f, e', f', and_self]
    · intro x hx
      obtain ⟨e, f⟩ := hA' x ((le_max_left A B).trans hx)
      obtain ⟨e', f'⟩ := hB' x ((le_max_right A B).trans hx)
      simp only [e, f, e', f', and_self]
  avoids_strand p q h hl x := by
    convert (L.avoids_strand p q h hl x).interpolate (K.avoids_strand p q h hl x) ht using 1
    ring
  avoids_red p r h := by
    convert (L.avoids_red p r h).interpolate (K.avoids_red p r h) ht using 1
    ring

/-- A vertical undotted intersection of the original pair is common to
every two interpolated copies, at the very same radii. -/
theorem MeetsAt.interpolate {L K : Wrapped stop c} {ρ r : Strand G → ℝ}
    (h : MeetsAt L K WDiag.one ρ r) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    MeetsAt (L.interpolate K hs) (L.interpolate K ht) WDiag.one ρ r := by
  constructor
  · intro p
    have he : L.g p (ρ p) = K.g p (ρ p) := by simpa [WDiag.one, Diag.one, Diag.act] using h.base p
    simp [Wrapped.interpolate, WDiag.one, Diag.one, Diag.act, he]
    ring
  · intro p
    have he : L.h p (r p) = K.h p (r p) := by simpa [WDiag.one, Diag.one, Diag.act] using h.fibre p
    simp [Wrapped.interpolate, WDiag.one, Diag.one, Diag.act, he]
    ring

/-- A bound at the output propagates back along a strip. At any level above
the threshold the derivative must point towards larger values. Below the
negative threshold the derivative must point towards smaller ones. -/
theorem strip_mean_bound {m : ℝ → ℝ} {x b C : ℝ} (hm : Differentiable ℝ m)
    (hx : x ≤ b) (hb : |m b| ≤ C)
    (hpos : ∀ t ∈ Ico x b, C < m t → 0 < deriv m t)
    (hneg : ∀ t ∈ Ico x b, m t < -C → deriv m t < 0) : |m x| ≤ C := by
  rw [abs_le] at hb ⊢
  constructor
  · by_contra! h
    have hle := image_le_of_deriv_right_lt_deriv_boundary (f := m) (a := x) (b := b)
      (f' := deriv m) (B := fun _ ↦ m x) (B' := fun _ ↦ 0) hm.continuous.continuousOn
      (fun t _ ↦ (hm t).hasDerivAt.hasDerivWithinAt) le_rfl (fun t ↦ hasDerivAt_const t _)
      (fun t ht he ↦ hneg t ht (he.trans_lt h))
      (show b ∈ Icc x b from ⟨hx, le_rfl⟩)
    exact h.not_ge (hb.1.trans hle)
  · by_contra! h
    have hle := image_le_of_deriv_right_lt_deriv_boundary (f := fun t ↦ -m t) (a := x) (b := b)
      (f' := fun t ↦ -deriv m t) (B := fun _ ↦ -m x) (B' := fun _ ↦ 0)
      hm.continuous.neg.continuousOn
      (fun t _ ↦ (hm t).hasDerivAt.neg.hasDerivWithinAt) le_rfl (fun t ↦ hasDerivAt_const t _)
      (fun t ht he ↦ neg_neg_of_pos (hpos t ht (by linarith)))
      (show b ∈ Icc x b from ⟨hx, le_rfl⟩)
    linarith [hb.2]

/-! ### Four local calculations for the two-strand relation, Section 8.3 -/

/-- At the chosen root of a monic quadratic the derivative is 2w, where w is
half the difference of the roots. If Q is differentiable at zero and Q(0) ≠ 0,
the reciprocal 2w/Q(w) has a simple zero at w = 0. -/
theorem simple_branch_reciprocal {Q : ℂ → ℂ} (hq : DifferentiableAt ℂ Q 0) (hn : Q 0 ≠ 0) :
    let v := fun w : ℂ ↦ 2 * w / Q w
    v 0 = 0 ∧ deriv v 0 = 2 / Q 0 ∧ deriv v 0 ≠ 0 := by
  have hd : deriv (fun w : ℂ ↦ 2 * w / Q w) 0 = 2 / Q 0 := by
    rw [(((hasDerivAt_id' (0 : ℂ)).const_mul 2).fun_div hq.hasDerivAt hn).deriv]
    field_simp
    ring
  exact ⟨by simp, hd, by rw [hd]; exact div_ne_zero (by norm_num) hn⟩

/-- At the level of weighted diagrams, a dot placed after D at the upper
end of p gives the same weights as a dot placed at p before D. -/
theorem WDiag.join_dot (D : WDiag G) (p : Strand G) :
    D.join (WDiag.dot (D.act p)) = (WDiag.dot p).join D := by
  have h : D.toDiag.comp Diag.one = Diag.one.comp D.toDiag := by simp
  apply WDiag.ext (congrArg Diag.perm h) (congrArg Diag.wind h)
  funext q
  simp [WDiag.join, WDiag.dot, D.toDiag.act_injective.eq_iff, add_comm]

/-- Both positions of the dot give the same weighted crossing. This
concerns the common leading diagram, before any correction term. -/
theorem twoSwap_dot :
    let left : Strand (oneVertex 2) := ⟨(0 : Fin 1), (0 : Fin 2)⟩
    let right : Strand (oneVertex 2) := ⟨(0 : Fin 1), (1 : Fin 2)⟩
    twoSwap.join (WDiag.dot left) = (WDiag.dot right).join twoSwap := by
  intro left right
  have he {H : FramedQuiver} (i : Fin H.n) (α β : Fin (H.d i)) :
      (WDiag.swap (G := H) i α β 0).act ⟨i, β⟩ = ⟨i, α⟩ := by simp [WDiag.swap, Diag.act]
  have h : twoSwap.act right = left := he (H := oneVertex 2) left.1 left.2 right.2
  rw [← h, WDiag.join_dot]

/-- On (3a6b), take positively ordered wrappings. On each, the argument
through 6 exceeds that through 3 by less than one turn at every radius.
The crosswise intersections of weights one and zero have smaller log
radius than either of the original weight-zero outputs. -/
theorem Positive.nodes_below {L K : Wrapped stop c} (hp : Positive L K)
    {p q : Strand G} (hl : p.1 = q.1) {a b r₃ r₆ : ℝ}
    (hoL : ∀ r, L.h p r < L.h q r ∧ L.h q r < L.h p r + 2 * π)
    (hoK : ∀ r, K.h p r < K.h q r ∧ K.h q r < K.h p r + 2 * π)
    (h₃ : L.h p r₃ = K.h p r₃) (h₆ : L.h q r₆ = K.h q r₆)
    (ha : L.h p a = K.h q a - 2 * π) (hb : L.h q b = K.h p b) :
    a < min r₃ r₆ ∧ b < min r₃ r₆ := by
  have A (r : ℝ) (h : K.h q r - 2 * π < L.h p r) : a < r := by
    apply sub_neg.mp
    exact (lifted_radius_sign (a := r) (b := a) (n := -1)
      (L.differentiable_h p) (K.differentiable_h q) (hp.fibre p q hl)
      (by push_cast; linarith)).2 (by push_cast; linarith)
  have B (r : ℝ) (h : K.h p r < L.h q r) : b < r := by
    apply sub_neg.mp
    exact (lifted_radius_sign (a := r) (b := b) (n := 0)
      (L.differentiable_h q) (K.differentiable_h p) (hp.fibre q p hl.symm)
      (by simpa using hb)).2 (by simpa using h)
  exact ⟨lt_min (A _ (by linarith [(hoK r₃).2])) (A _ (by linarith [(hoL r₆).2])),
    lt_min (B _ (by linarith [(hoL r₃).1])) (B _ (by linarith [(hoK r₆).1]))⟩

open Complex in
/-- Take a holomorphic logarithm on a rectangle of height one. If the upper
argument minus the lower one is constantly θ, the vertical mean of log modulus
changes by (b − a)θ on going from a to b. -/
theorem strip_mean_slope {F : ℂ → ℂ} {a b θ : ℝ}
    (hf : DifferentiableOn ℂ F (uIcc a b ×ℂ uIcc 0 1))
    (hθ : ∀ x ∈ uIcc a b, (F (x + I)).im - (F x).im = θ) :
    (∫ t : ℝ in (0 : ℝ)..1, (F (b + t * I)).re) -
      (∫ t : ℝ in (0 : ℝ)..1, (F (a + t * I)).re) = (b - a) * θ := by
  have hc := integral_boundary_rect_eq_zero_of_differentiableOn F a (b + I)
    (by simpa using hf)
  have hv (x : ℝ) (hx : x ∈ uIcc a b) :
      ContinuousOn (fun t : ℝ ↦ F (x + t * I)) (uIcc 0 1) := by
    apply hf.continuousOn.comp (f := fun t : ℝ ↦ (x : ℂ) + t * I)
      (by fun_prop : Continuous (fun t : ℝ ↦ (x : ℂ) + t * I)).continuousOn
    intro t ht
    simpa [mem_reProdIm] using And.intro hx ht
  have hu : ContinuousOn (fun x : ℝ ↦ F (x + I)) (uIcc a b) := by
    apply hf.continuousOn.comp (f := fun x : ℝ ↦ (x : ℂ) + I)
      (by fun_prop : Continuous (fun x : ℝ ↦ (x : ℂ) + I)).continuousOn
    intro x hx
    simpa [mem_reProdIm] using hx
  have hl : ContinuousOn (fun x : ℝ ↦ F x) (uIcc a b) := by
    apply hf.continuousOn.comp continuous_ofReal.continuousOn
    intro x hx
    simpa [mem_reProdIm] using hx
  have hi : (∫ x : ℝ in a..b, F (x + I)).im - (∫ x : ℝ in a..b, F x).im =
      (b - a) * θ := by
    rw [← imCLM_apply, ← imCLM_apply, ← imCLM.intervalIntegral_comp_comm hu.intervalIntegrable,
      ← imCLM.intervalIntegral_comp_comm hl.intervalIntegrable]
    simp only [imCLM_apply]
    have h₁ : ContinuousOn (fun x : ℝ ↦ (F (x + I)).im) (uIcc a b) :=
      continuous_im.comp_continuousOn hu
    have h₀ : ContinuousOn (fun x : ℝ ↦ (F x).im) (uIcc a b) :=
      continuous_im.comp_continuousOn hl
    rw [← intervalIntegral.integral_sub h₁.intervalIntegrable h₀.intervalIntegrable,
      intervalIntegral.integral_congr (f := fun x : ℝ ↦ (F (x + I)).im - (F x).im)
        (g := fun _ ↦ θ) hθ, intervalIntegral.integral_const, smul_eq_mul]
  have hz := congrArg Complex.im hc
  simp [smul_eq_mul, mul_im] at hz
  rw [← hi]
  have ha := reCLM.intervalIntegral_comp_comm (μ := MeasureTheory.volume)
    (hv a left_mem_uIcc).intervalIntegrable
  have hb := reCLM.intervalIntegral_comp_comm (μ := MeasureTheory.volume)
    (hv b right_mem_uIcc).intervalIntegrable
  simp only [reCLM_apply] at ha hb
  rw [ha, hb]
  linarith

end Coulomb

end
