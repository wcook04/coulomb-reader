/-
Copyright (c) 2026 Will Cook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Cook
-/
module

public import CoulombFloer.Concat
public import CoulombFloer.KLRWLift
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import CoulombFloer.OneVertex

/-!
# Calculations and statements for Sections 1 to 4

Example 1.7b of the funnel edition. The potential depends on the red point. The set of
weighted taut diagrams has the same description for any number of red points.
-/

@[expose] public noncomputable section

namespace Coulomb

variable {G : FramedQuiver}

/-- With one black point and one red point, the only factor multiplying the inverse of
the fibre coordinate is the factor from the red point. -/
theorem superW_oneRed (hn : G.n = 1) (hd : ∀ i, G.d i = 1) [Subsingleton G.Red]
    (p : Strand G) (r : G.Red) :
    superW G = (xVar G p)⁻¹ * (1 - algebraMap ℂ (RatFun G) (G.a r) / yVar G p) := by
  classical
  have hs : (Finset.univ : Finset (Strand G)) = {p} :=
    Finset.ext fun q ↦ by rw [Finset.mem_singleton, strand_eq_of_one hn hd q p]; simp
  have hr : (Finset.univ : Finset G.Red) = {r} :=
    Finset.ext fun s ↦ by rw [Finset.mem_singleton, Subsingleton.elim s r]; simp
  have hl : G.redLab r = p.1 := Fin.ext (by omega)
  rw [superW, hs, Finset.sum_singleton, uRat]
  simp [hs, hr, hl, G.irrefl]

/-- In dimension one at a single vertex the winding and dot count classify weighted
taut diagrams. This concerns diagrams, independently of which ones occur at a fixed wrapping. -/
def oneStrandEquiv (hn : G.n = 1) (hd : ∀ i, G.d i = 1) (p : Strand G) :
    WDiag G ≃ ℤ × ℕ where
  toFun D := (D.wind p, D.wt p)
  invFun kn := ⟨⟨fun _ ↦ 1, fun _ ↦ kn.1⟩, fun _ ↦ kn.2⟩
  left_inv D := by
    have (i : Fin G.n) : Subsingleton (Fin (G.d i)) := by rw [hd i]; infer_instance
    exact WDiag.ext (funext fun _ ↦ Equiv.ext fun _ ↦ Subsingleton.elim _ _)
      (funext fun q ↦ congrArg D.wind (strand_eq_of_one hn hd p q))
      (funext fun q ↦ congrArg D.wt (strand_eq_of_one hn hd p q))
  right_inv _ := rfl

/-! ### Characters, lattices and convolution -/

variable {I J K : Type} {R : Type} [Field R]

/-- In dual bases for a split torus, a character evaluated on a cocharacter
gives a power of the parameter with this exponent. -/
def pairing [Fintype I] (ξ c : I → ℤ) : ℤ := ∑ i, ξ i * c i

/-- The minuscule condition for a specified set of roots. -/
def IsMinuscule [Fintype I] (roots : Set (I → ℤ)) (c : I → ℤ) : Prop :=
  ∀ α ∈ roots, pairing α c ∈ ({-1, 0, 1} : Set ℤ)

theorem torus_minuscule [Fintype I] (c : I → ℤ) : IsMinuscule ∅ c :=
  fun _ h ↦ h.elim

/-- On two formal disks, sections in fixed trivializations are related by a
transition element on the punctured disk. Here the regular sections form the set S. -/
def bubbleSections {H V : Type} [Group H] [MulAction H V] (S : Set V) (g : H) :
    Set (V × V) := {s | s.1 ∈ S ∧ s.2 ∈ S ∧ s.1 = g • s.2}

theorem bubble_image {H V : Type} [Group H] [MulAction H V] (S : Set V) (g : H) :
    Prod.fst '' bubbleSections S g = S ∩ (fun s ↦ g • s) '' S := by
  ext v
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha, hb, he⟩, rfl⟩
    exact ⟨ha, b, hb, he.symm⟩
  · rintro ⟨ha, b, hb, rfl⟩
    exact ⟨⟨g • b, b⟩, ⟨ha, hb, rfl⟩, rfl⟩

theorem gauge_change {H V : Type} [Group H] [MulAction H V] (g h : H) (s : V) :
    (g * h⁻¹) • (h • s) = g • s := by rw [mul_smul, inv_smul_smul]

/-- For finite discrete spaces with scalar kernels, push-forward sums over the
middle point. This is the finite analogue of the three-disk correspondence. -/
def kernelConvolution [Fintype J] (A : I → J → R) (B : J → K → R) (i : I) (k : K) : R :=
  ∑ j, A i j * B j k

theorem kernelConvolution_assoc {L : Type} [Fintype J] [Fintype K]
    (A : I → J → R) (B : J → K → R) (C : K → L → R) (i : I) (l : L) :
    kernelConvolution (kernelConvolution A B) C i l =
      kernelConvolution A (kernelConvolution B C) i l := by
  simp only [kernelConvolution, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- The exponent of the intersection of two rank-one lattices. -/
def latticeMeet (a b : ℤ) : ℤ := max a b

theorem latticeMeet_spec (a b n : ℤ) :
    latticeMeet a b ≤ n ↔ a ≤ n ∧ b ≤ n := max_le_iff

/-- Opposite shifts cancel in exactly this many modes. -/
def opposition (a b : ℤ) : ℕ :=
  if a < 0 ∧ 0 < b ∨ b < 0 ∧ 0 < a then min a.natAbs b.natAbs else 0

/-- The first summand is the excess at the middle lattice. The second counts
the missing modes in the push-forward to the two outer lattices. -/
theorem latticeExcess_eq (a b : ℤ) :
    (min (latticeMeet 0 a) (latticeMeet a (a + b)) - a).toNat +
      (latticeMeet (latticeMeet 0 a) (a + b) - latticeMeet 0 (a + b)).toNat =
      opposition a b := by
  unfold latticeMeet opposition
  split <;> omega

theorem negativePart_add (a b : ℤ) :
    (-a).toNat + (-b).toNat = (-(a + b)).toNat + opposition a b := by
  unfold opposition
  split <;> omega

/-- The character of the alternating exterior powers of the dual weight line. -/
def eulerFactor (z : R) : R := 1 - z⁻¹

theorem eulerFactor_ne_zero {z : R} (h : z ≠ 1) : eulerFactor z ≠ 0 := by
  exact sub_ne_zero.mpr fun e ↦ h (inv_eq_one.mp e.symm)

/-- Torus monopole in abelianized coordinates. The arguments are the dual
monomial, weight characters with multiplicity, and their pairings with the coweight. -/
def monopole [Fintype I] (x : R) (z : I → R) (a : I → ℤ) : R :=
  x * ∏ i, eulerFactor (z i) ^ (-(a i)).toNat

/-- The multiplication rule of Proposition 2.4 in the image of abelianization. -/
theorem monopole_mul [Fintype I] (x y : R) (z : I → R) (a b : I → ℤ) :
    monopole x z a * monopole y z b =
      monopole (x * y) z (a + b) * ∏ i, eulerFactor (z i) ^ opposition (a i) (b i) := by
  unfold monopole
  rw [mul_mul_mul_comm, mul_assoc (x * y), ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  simp only [Pi.add_apply, ← pow_add, negativePart_add]

theorem monopole_zero [Fintype I] (z : I → R) : monopole 1 z 0 = 1 := by
  simp [monopole]

theorem monopole_empty (x : R) (z : Empty → R) (a : Empty → ℤ) : monopole x z a = x := by
  simp [monopole]

/-- Separating the weights of a subrepresentation from those of its quotient. -/
theorem remove_matter [Fintype I] [Fintype J] (x : R) (z : I → R) (w : J → R)
    (a : I → ℤ) (b : J → ℤ) :
    monopole x (Sum.elim z w) (Sum.elim a b) =
      monopole x z a * ∏ j, eulerFactor (w j) ^ (-(b j)).toNat := by
  simp [monopole, Fintype.prod_sum_type, mul_assoc]

/-- The tangent weights at a minuscule fixed point have pairing one. -/
def tangentEuler [Fintype J] (roots : J → R) (pairings : J → ℤ) : R :=
  ∏ j, if pairings j = 1 then eulerFactor (roots j) else 1

/-- The fixed-point expression of Proposition 2.8. K indexes distinct orbit
points, I the weights of the representation and J the roots. V is the character
of the bundle on each fibre. The formula is used away from the root walls. -/
def abelianizedMonopole [Fintype I] [Fintype J] [Fintype K]
    (x V : K → R) (z : I → R) (roots : J → R)
    (a : K → I → ℤ) (b : K → J → ℤ) : R :=
  ∑ k, monopole (x k) z (a k) * V k / tangentEuler roots (b k)

/-- The Euler factors for the tangent space to the Grassmannian. The Boolean
selects the quotient (true) or subspace (false) convention. -/
def glTangent [Fintype I] [DecidableEq I] (y : I → R) (s : Finset I) (quotient : Bool) : R :=
  ∏ j ∈ s, ∏ k ∈ sᶜ, if quotient then 1 - y k / y j else 1 - y j / y k

/-- A positive power clearing the denominator suffices to write b in the
localization at the central monopole. Here b is in an ambient field. -/
theorem invert_central (A : Subring R) {r b : R} (hr : r ≠ 0)
    (h : ∃ m : ℕ, r ^ m * b ∈ A) :
    ∃ (a : A) (m : ℕ), b = (a : R) / r ^ m := by
  obtain ⟨m, hm⟩ := h
  exact ⟨⟨_, hm⟩, m, (eq_div_iff (pow_ne_zero m hr)).2 (mul_comm _ _)⟩

/-- If the divided difference exists, its value and the constant coefficient
are unchanged under simultaneous exchange of the two sheets. -/
theorem exchange_coefficients (b c u v d e : R) (hne : u ≠ v)
    (h : b - c = d * (u - v)) (h' : c - b = e * (v - u)) :
    d = e ∧ b - d * u = c - e * v := by
  have hd : d = e := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination -h - h'
  subst e
  exact ⟨rfl, by linear_combination h⟩

/-- The locus of a character wall. -/
def characterWall (χ : I → R) : Set I := {y | χ y = 1}

/-- The smooth part of one divisor with the other divisors removed. -/
def punctured (D singular : J → Set I) (j : J) : Set I :=
  {x | x ∈ D j ∧ x ∉ singular j ∧ ∀ k, k ≠ j → x ∉ D k}

theorem framed_euler (y a : R) : eulerFactor (y / a) = 1 - a / y := by
  rw [eulerFactor, inv_div]

theorem central_product [Fintype I] (x : R) (hx : x ≠ 0) (a y : I → R) :
    x * monopole x⁻¹ (fun i ↦ y i / a i) (fun _ ↦ -1) = ∏ i, (1 - a i / y i) := by
  simp [monopole, hx, framed_euler]

/-- Substitution of u₁ = qz and u₂ = pz in the two-vertex chart. -/
theorem arrow_chart (p q z f : R) (h : p * q * z = f) : q * z * (p * z) = z * f := by
  rw [← h]
  ring

/-- At a ramification point this formula exhibits the factor 1/s.
The equality is on the punctured disk, with X and both sheets nonzero. -/
theorem root_chart {x y₁ y₂ s : ℂ} (hx : x ≠ 0) (hy : y₂ ≠ 0)
    (hs : s ≠ 0) (h : y₁ - y₂ = 2 * s) :
    x⁻¹ * (1 - y₁ / y₂)⁻¹ = -y₂ / (2 * s * x) := by
  have h' : 1 - y₁ / y₂ = -(2 * s) / y₂ := by
    rw [← h]
    field_simp
    ring
  rw [h', inv_div]
  field_simp

/-! ### Rank-one examples -/

/-- In additive rank one with two identical weights, pq = t² is
the determinant equation for a traceless matrix with entries p and -q off the diagonal. -/
theorem additive_cone (p q t : ℂ) :
    p * q = t ^ 2 ↔ Matrix.det !![t, p; -q, -t] = 0 := by
  rw [Matrix.det_fin_two]
  change _ ↔ t * -t - p * -q = 0
  constructor <;> intro h <;> linear_combination h

open scoped Real in
theorem deck_translation (z : ℂ) (n : ℤ) :
    Complex.exp (z + n * (2 * π * Complex.I)) = Complex.exp z :=
  Complex.exp_eq_exp_iff_exists_int.2 ⟨n, rfl⟩

/-- The possible nonnegative vanishing orders in the arrow chart at a simple zero. -/
theorem simple_arrow_orders (i j : ℕ) (h : i + j = 1) :
    i = 1 ∧ j = 0 ∨ i = 0 ∧ j = 1 := by omega

/-! ### Base change and two-sheet calculations -/

open scoped TensorProduct in
/-- On specializing the coefficient ring, the old basis gives a basis over the new
ring. The coefficient of the specialized vector is the specialized coefficient. -/
theorem scalar_extension_basis {A B M : Type} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] (e : Module.Basis I A M) :
    ∃ f : Module.Basis I B (B ⊗[A] M), (∀ i, f i = 1 ⊗ₜ[A] e i) ∧
      ∀ v i, f.repr (1 ⊗ₜ[A] v) i = algebraMap A B (e.repr v i) := by
  refine ⟨e.baseChange B, e.baseChange_apply B, fun v i ↦ ?_⟩
  rw [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]

/-- Clearing the simple denominators in the two terms of (8) for r = 1 and p = 0. -/
theorem two_sheet_numerator (x₁ x₂ y₁ y₂ : R) (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0)
    (hne : y₁ ≠ y₂) :
    (x₁ / (1 - y₂ / y₁) + x₂ / (1 - y₁ / y₂)) * (y₁ - y₂) = y₁ * x₁ - y₂ * x₂ := by
  have hd := sub_ne_zero.mpr hne
  rw [one_sub_div hy₁, one_sub_div hy₂, ← neg_sub y₁ y₂]
  field_simp
  ring

/-- On y ≠ 0 the surface equation may be multiplied by y². The three partial
derivatives of this polynomial vanish on the surface exactly at a repeated root,
with both monopole coordinates zero. -/
theorem two_flavor_singular (p q y a b : R) (hy : y ≠ 0) :
    (p * q * y ^ 2 = (y - a) * (y - b) ∧ q * y ^ 2 = 0 ∧ p * y ^ 2 = 0 ∧
      2 * y * p * q - ((y - a) + (y - b)) = 0) ↔ p = 0 ∧ q = 0 ∧ y = a ∧ y = b := by
  constructor
  · rintro ⟨h, hq, hp, hd⟩
    have hp' := (mul_eq_zero.mp hp).resolve_right (pow_ne_zero 2 hy)
    have hq' := (mul_eq_zero.mp hq).resolve_right (pow_ne_zero 2 hy)
    subst p q
    simp only [mul_zero, zero_mul, zero_sub, neg_eq_zero] at h hd
    refine ⟨rfl, rfl, ?_⟩
    rcases mul_eq_zero.mp h.symm with ha | hb
    · exact ⟨sub_eq_zero.mp ha, sub_eq_zero.mp (by simpa [ha] using hd)⟩
    · exact ⟨sub_eq_zero.mp (by simpa [hb] using hd), sub_eq_zero.mp hb⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    simp

/-- Solving the equation for the fibre W = t in Example 1.7b. For t ≠ 0 this
excludes one value of x in the torus, whereas t = 0 excludes none. -/
theorem one_red_fiber (x y a t : R) (hx : x ≠ 0) (hy : y ≠ 0) (ha : a ≠ 0) :
    x⁻¹ * (1 - a / y) = t ↔ 1 - x * t ≠ 0 ∧ y = a / (1 - x * t) := by
  have e : 1 - a / y = x * t ↔ 1 - x * t = a / y := by
    constructor <;> intro h <;> linear_combination h
  rw [mul_comm, ← div_eq_mul_inv, div_eq_iff hx, mul_comm t x, e, eq_div_iff hy]
  constructor
  · intro h
    have hn : 1 - x * t ≠ 0 := fun e ↦ ha (by rw [← h, e, zero_mul])
    exact ⟨hn, (eq_div_iff hn).2 ((mul_comm _ _).trans h)⟩
  · rintro ⟨hn, h⟩
    exact (mul_comm _ _).trans ((eq_div_iff hn).1 h)

open scoped Real in
/-- The equivariant potential changes by a constant on changing logarithms. -/
theorem deck_shift_potential [Fintype I] (W : ℂ) (Λ z : I → ℂ) (n : I → ℤ) :
    W + ∑ i, Λ i * (z i + n i * (2 * π * Complex.I)) =
      (W + ∑ i, Λ i * z i) + (2 * π * Complex.I) * ∑ i, Λ i * n i := by
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, add_assoc]
  congr 1
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- For (w − a)² − f(z) the discriminant has a simple zero at z = 0 if f
does. With f(z) = z² its derivative at zero vanishes. -/
theorem discriminant_derivative (a : ℂ) {f : ℂ → ℂ} {d : ℂ} (hf : HasDerivAt f d 0) :
    HasDerivAt (fun z ↦ (-2 * a) ^ 2 - 4 * (a ^ 2 - f z)) (4 * d) 0 := by
  have h : (fun z ↦ (-2 * a) ^ 2 - 4 * (a ^ 2 - f z)) = fun z ↦ 4 * f z :=
    funext fun z ↦ by ring
  rw [h]
  exact hf.const_mul 4

/-- A central coweight with no negative pairings contributes just its monomial. -/
theorem positive_monopole [Fintype I] (x : R) (z : I → R) (a : I → ℤ) (ha : ∀ i, 0 ≤ a i) :
    monopole x z a = x := by
  have h (i : I) : (-a i).toNat = 0 := by have := ha i; omega
  simp [monopole, h]

/-- In a square-zero congruence layer, products of first-order corrections vanish. -/
theorem square_zero_layer {A : Type} [Ring A] (a b : A) (hab : a * b = 0) :
    (1 + a) * (1 + b) = 1 + (a + b) := by
  rw [mul_add, mul_one, add_mul, one_mul, hab, add_zero, add_assoc]

/-- Each numerator and denominator factor is a unit away from the indicated walls. -/
theorem uFactor_ne_zero {y : Strand G → ℂ} (hy : y ∈ TO G) (p : Strand G) :
    uFactor G y p ≠ 0 := by
  have h (a b : ℂ) (hb : b ≠ 0) (hne : b ≠ a) : 1 - a / b ≠ 0 := by
    rw [one_sub_div hb]
    exact div_ne_zero (sub_ne_zero.mpr hne) hb
  unfold uFactor
  refine div_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun q _ ↦ ?_)
    (Finset.prod_ne_zero_iff.mpr fun r _ ↦ ?_)) (Finset.prod_ne_zero_iff.mpr fun q _ ↦ ?_)
  · split_ifs with he
    · exact h _ _ (hy.1 p) (hy.2.2.1 q p he).symm
    · exact one_ne_zero
  · split_ifs with he
    · exact h _ _ (hy.1 p) (hy.2.2.2 p r he)
    · exact one_ne_zero
  · split_ifs with he
    · exact h _ _ (hy.1 q) (hy.2.1 q p he.2 he.1)
    · exact one_ne_zero

/-- The change of torus coordinates x ↦ u on the fibre over y is an involution. -/
def uCoordinateEquiv {y : Strand G → ℂ} (hy : y ∈ TO G) :
    (Strand G → ℂˣ) ≃ (Strand G → ℂˣ) where
  toFun x p := Units.mk0 (uFactor G y p) (uFactor_ne_zero hy p) / x p
  invFun u p := Units.mk0 (uFactor G y p) (uFactor_ne_zero hy p) / u p
  left_inv _ := funext fun _ ↦ div_div_cancel _ _
  right_inv _ := funext fun _ ↦ div_div_cancel _ _

/-- The sum over a single vertex is already regular. At a root wall the two
possibly singular terms both occur in the sum, or neither does. -/
theorem vertexSum_mem (i : Fin G.n) :
    (∑ p : Strand G, if p.1 = i then uRat G p else 0) ∈ coulombRing G := by
  classical
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine Algebra.mem_iInf.2 fun σ ↦ ?_
    change weylAct G σ (∑ p : Strand G, if p.1 = i then uRat G p else 0) = _
    rw [map_sum]
    refine Fintype.sum_equiv (Weyl.act σ) _ _ fun p ↦ ?_
    have hl : (Weyl.act σ p).1 = p.1 := rfl
    rw [hl, apply_ite (weylAct G σ), weylAct_uRat, map_zero]
  · refine sum_mem fun p _ ↦ ?_
    split_ifs
    · refine uRat_mem (fun q ↦ ?_) (fun q ↦ ?_) p ?_ fun q hq hpq ↦ ?_
      · exact Algebra.subset_adjoin (Or.inl ⟨q, Or.inr (Or.inr (Or.inl rfl))⟩)
      · exact Algebra.subset_adjoin (Or.inl ⟨q, Or.inr (Or.inr (Or.inr rfl))⟩)
      · exact Algebra.subset_adjoin (Or.inl ⟨p, Or.inr (Or.inl rfl)⟩)
      · exact Algebra.subset_adjoin (Or.inr ⟨.root p q hpq hq.symm, rfl⟩)
    · exact zero_mem _
  · refine Algebra.mem_iInf.2 fun H ↦ ?_
    rcases H with ⟨a, b, hab, hl⟩ | ⟨t, h, e⟩
    · have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ hb,
        ← add_assoc]
      refine add_mem ?_ (sum_mem fun s hs ↦ ?_)
      · rw [hl]
        split_ifs
        · exact uRat_add_mem_root a b hab hl
        · simp
      · split_ifs
        · obtain ⟨hsb, hsa, -⟩ : s ≠ b ∧ s ≠ a ∧ True := by simpa using hs
          refine uRat_mem (Wall.yVar_mem _) (Wall.yVar_inv_mem _) s
            (Wall.gens_mem _ (Or.inl ⟨s, Or.inr rfl⟩)) fun q hq hsq ↦ ?_
          refine Wall.inv_mem _ hq hsq (fun h1 ↦ ?_) (fun h1 ↦ ?_)
          · exact hsa (yVar_sub_eq hsq h1).1.symm
          · rw [Wall.eqn, neg_sub] at h1
            exact hsb (yVar_sub_eq hsq h1).1.symm
        · exact zero_mem _
    · refine sum_mem fun p _ ↦ ?_
      split_ifs
      · exact uRat_mem_matter t h e p
      · exact zero_mem _

/-! ### Taut bases and recognition -/

open CategoryTheory

/-- At both parameters zero, with the normalization of every representative specified. -/
def ZeroBasis (G : FramedQuiver) : Prop :=
  ∀ c d : Config G, ∃ e :
      (klrwObj ℂ 0 0 c ⟶ klrwObj ℂ 0 0 d) ≃ₗ[ℂ] (WDiag G →₀ ℂ),
    ∀ (D : WDiag G) (w : Word c d), w.Represents D →
      e (cls ℂ 0 0 w) = Finsupp.single D 1

/-- The same basis at ħ = 0, keeping η as the polynomial variable. -/
def HbarZeroBasis (G : FramedQuiver) : Prop :=
  ∀ c d : Config G, ∃ e :
      (klrwObj (Polynomial ℂ) Polynomial.X 0 c ⟶ klrwObj (Polynomial ℂ) Polynomial.X 0 d)
        ≃ₗ[Polynomial ℂ] (WDiag G →₀ Polynomial ℂ),
    ∀ (D : WDiag G) (w : Word c d), w.Represents D →
      e (cls (Polynomial ℂ) Polynomial.X 0 w) = Finsupp.single D 1

/-- A vertical diagram with a single dot, or a move with at most one crossing. -/
def IsElementary (c d : Config G) (D : WDiag G) : Prop :=
  (c = d ∧ D.toDiag = Diag.one ∧ ∃ p, ∀ q, D.wt q = if q = p then 1 else 0) ∨
    D.toDiag.totalCross c d ≤ 1 ∧ D.wt = 0

/-- Each bigon of adjacent labels or matching red label contributes one η. -/
def matterBigons (c d e : Config G) (D E : WDiag G) : ℕ :=
  (∑ p : Strand G, ∑ r : G.Red, if G.redLab r = p.1 then
    bigonRed D.toDiag E.toDiag c d e p r else 0) +
  ∑ p : Strand G, ∑ q : Strand G, if G.arr q.1 p.1 then
    bigon D.toDiag E.toDiag c d e p q else 0

/-- The coefficient of F in E after D at ħ = 0 with formal η. -/
def hbarZeroCoeff (c d e : Config G) (D E F : WDiag G) : Polynomial ℂ :=
  (stage2Coeff c d e D E F : Polynomial ℂ) * Polynomial.X ^ matterBigons c d e D E

/-- The two tests of Section 4.3 on an associative bilinear product. -/
def RecognizeHbarZero (G : FramedQuiver) : Prop :=
  ∀ μ : Config G → Config G → Config G →
      (WDiag G →₀ Polynomial ℂ) →ₗ[Polynomial ℂ]
      (WDiag G →₀ Polynomial ℂ) →ₗ[Polynomial ℂ] (WDiag G →₀ Polynomial ℂ),
    (∀ c d e f u v w, μ c e f (μ c d e u v) w = μ c d f u (μ d e f v w)) →
    (∀ c d e D E, (IsElementary c d D ∧ IsElementary d e E ∨
        (D.toDiag.comp E.toDiag).totalCross c e =
          D.toDiag.totalCross c d + E.toDiag.totalCross d e) →
      ∀ F, μ c d e (Finsupp.single D 1) (Finsupp.single E 1) F = hbarZeroCoeff c d e D E F) →
    ∀ c d e D E F,
      μ c d e (Finsupp.single D 1) (Finsupp.single E 1) F = hbarZeroCoeff c d e D E F

/-- The spanning assertion for the filtration over both parameters.
Representatives carry dots at the bottom as in Word.Represents. -/
def FilteredSpanning (G : FramedQuiver) : Prop :=
  ∀ (c d : Config G) (k : ℕ) (w : WDiag G → Word c d), (∀ D, (w D).Represents D) →
    crossLT (Coef ℂ) (MvPolynomial.X 0) (MvPolynomial.X 1) c d (k + 1) =
      Submodule.span (Coef ℂ) {f | ∃ D : WDiag G, D.toDiag.sameCross c d ≤ k ∧
        f = cls (Coef ℂ) (MvPolynomial.X 0) (MvPolynomial.X 1) (w D)}

/-- The piece of degree k is the quotient of the span up through k by the
span strictly below k. Every representative must give the specified basis vector. -/
def GradedPieceBasis (G : FramedQuiver) : Prop :=
  ∀ (c d : Config G) (k : ℕ),
    let L := crossLT (Coef ℂ) (MvPolynomial.X 0) (MvPolynomial.X 1) c d k
    let U := crossLT (Coef ℂ) (MvPolynomial.X 0) (MvPolynomial.X 1) c d (k + 1)
    let P := {D : WDiag G // D.toDiag.sameCross c d = k}
    ∃ e : (↥U ⧸ L.comap U.subtype) ≃ₗ[Coef ℂ] (P →₀ Coef ℂ),
      ∀ (D : P) (w : Word c d), w.Represents D.val →
        ∃ h : cls (Coef ℂ) (MvPolynomial.X 0) (MvPolynomial.X 1) w ∈ U,
          e ((L.comap U.subtype).mkQ ⟨_, h⟩) = Finsupp.single D 1

theorem Word.CrossLE.add {c d : Config G} {v : Word c d} {k : ℕ}
    (hv : v.CrossLE k) (n : ℕ) : v.CrossLE (k + n) := by
  induction hv with
  | nil => exact .nil _ _
  | dot _ _ _ _ ih => exact .dot _ _ _ ih
  | move _ _ h _ _ ih =>
    rw [Nat.add_right_comm]
    exact .move _ _ h _ ih

/-- Stacking two chains adds their upper bounds on crossings of equal labels. -/
theorem Word.CrossLE.comp {c d e : Config G} {v : Word c d} {w : Word d e} {k l : ℕ}
    (hv : v.CrossLE k) (hw : w.CrossLE l) : Word.CrossLE (v ≫ w) (k + l) := by
  induction hw generalizing c k with
  | nil n =>
    rw [Category.comp_id]
    exact hv.add n
  | dot w p _ _ ih =>
    rw [← Category.assoc]
    exact .dot _ p _ (ih hv)
  | move w E h _ _ ih =>
    rw [← Category.assoc, ← Nat.add_assoc]
    exact .move _ E h _ (ih hv)

/-- The filtration of Section 4.4 is compatible with composition, over any
commutative coefficient ring. Step k of the paper is crossLT (k + 1). -/
theorem crossLT_comp {A : Type} [CommRing A] {η ħ : A} {c d e : Config G} {k l : ℕ}
    {f : klrwObj A η ħ c ⟶ klrwObj A η ħ d} {g : klrwObj A η ħ d ⟶ klrwObj A η ħ e}
    (hf : f ∈ crossLT A η ħ c d (k + 1)) (hg : g ∈ crossLT A η ħ d e (l + 1)) :
    f ≫ g ∈ crossLT A η ħ c e (k + l + 1) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨v, i, hi, hv, rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨w, j, hj, hw, rfl⟩ := hg
      exact Submodule.subset_span ⟨v ≫ w, i + j, by omega, hv.comp hw, (cls_comp _ _ _ _ _).symm⟩
    | zero => rw [Limits.comp_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ hx hy => rw [Preadditive.comp_add]; exact Submodule.add_mem _ hx hy
    | smul r _ _ hx => rw [Linear.comp_smul]; exact Submodule.smul_mem _ r hx
  | zero => rw [Limits.zero_comp]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [Preadditive.add_comp]; exact Submodule.add_mem _ hx hy
  | smul r _ _ hx => rw [Linear.smul_comp]; exact Submodule.smul_mem _ r hx

/-- Cancellation in a filtered module follows from cancellation on its leading
classes. The target filtration may be shifted by the degree of the multiplier. -/
theorem filtered_cancellation {A M N : Type} [CommRing A] [AddCommGroup M] [AddCommGroup N]
    [Module A M] [Module A N] (f : M →ₗ[A] N) (U : ℕ → Submodule A M) (V : ℕ → Submodule A N)
    (u₀ : U 0 = ⊥) (u : ∀ x, ∃ k, x ∈ U k)
    (inj : ∀ k x, x ∈ U (k + 1) → f x ∈ V k → x ∈ U k) :
    Function.Injective f := by
  have zero : ∀ k x, x ∈ U k → f x = 0 → x = 0 := by
    intro k
    induction k with
    | zero => simp [u₀]
    | succ k ih =>
      intro x hx hfx
      exact ih x (inj k x hx (hfx.symm ▸ (V k).zero_mem)) hfx
  intro a b hab
  obtain ⟨k, h⟩ := u (a - b)
  exact sub_eq_zero.mp (zero k _ h (by rw [map_sub, hab, sub_self]))

/-- The last step of Lemma 4.12 after the bigons and the free braid have been
evaluated. Here X is the crossing put below the two words L, R. The auxiliary
dots u, u' are both zero for a red strand. Negating η reverses the arrow. -/
theorem forced_braid {A : Type} [CommRing A] {C : Type} [Category C] [Preadditive C]
    [Linear A C] {P Q : C} (η ħ : A) (X : P ⟶ Q) (L R : Q ⟶ Q)
    (τ y₂ y₃ u : P ⟶ P) (u' : Q ⟶ Q)
    (cancel : ∀ f : Q ⟶ Q, X ≫ f = 0 → f = 0)
    (left : X ≫ L = η • ((y₂ - u) ≫ τ ≫ X))
    (right : X ≫ R = η • ((τ ≫ y₃ ≫ X) - (τ ≫ X ≫ u')))
    (slide : u ≫ τ ≫ X = τ ≫ X ≫ u')
    (dot : y₂ ≫ τ - τ ≫ y₃ = ħ • 𝟙 P) :
    L - R = (η * ħ) • 𝟙 Q := by
  apply sub_eq_zero.mp
  apply cancel
  rw [Preadditive.comp_sub, Preadditive.comp_sub, left, right, Preadditive.sub_comp,
    slide, ← smul_sub, sub_sub_sub_cancel_right, ← Category.assoc, ← Category.assoc,
    ← Preadditive.sub_comp, dot, Linear.smul_comp, Category.id_comp, Linear.comp_smul,
    Category.comp_id, mul_smul, sub_self]

/-- For a map on morphism modules, injectivity and surjectivity modulo the
previous step suffice. The indexing starts at the zero submodule. -/
theorem filtered_comparison {A M N : Type} [CommRing A] [AddCommGroup M] [AddCommGroup N]
    [Module A M] [Module A N] (f : M →ₗ[A] N) (U : ℕ → Submodule A M) (V : ℕ → Submodule A N)
    (u₀ : U 0 = ⊥) (v₀ : V 0 = ⊥) (u : ∀ x, ∃ k, x ∈ U k) (v : ∀ y, ∃ k, y ∈ V k)
    (inj : ∀ k x, x ∈ U (k + 1) → f x ∈ V k → x ∈ U k)
    (surj : ∀ k y, y ∈ V (k + 1) → ∃ x ∈ U (k + 1), y - f x ∈ V k) :
    Function.Bijective f := by
  refine ⟨filtered_cancellation f U V u₀ u inj, ?_⟩
  · have lift : ∀ k y, y ∈ V k → ∃ x, f x = y := by
      intro k
      induction k with
      | zero =>
        intro y hy
        rw [v₀, Submodule.mem_bot] at hy
        exact ⟨0, by rw [map_zero, hy]⟩
      | succ k ih =>
        intro y hy
        obtain ⟨x, _, hx⟩ := surj k y hy
        obtain ⟨z, hz⟩ := ih _ hx
        exact ⟨z + x, by rw [map_add, hz, sub_add_cancel]⟩
    intro y
    obtain ⟨k, h⟩ := v y
    exact lift k y h

/-- The comparison on associated graded morphisms yields an equivalence.
The two hypotheses on classes express injectivity and surjectivity modulo
the previous filtration step. Surjectivity on objects suffices. -/
theorem filtered_equivalence {A : Type} [CommRing A] {C D : Type} [Category.{0} C]
    [Category.{0} D] [Preadditive C] [Preadditive D] [Linear A C] [Linear A D]
    (F : C ⥤ D) [F.Additive] [F.Linear A] (obj : Function.Surjective F.obj)
    (U : ∀ X Y : C, ℕ → Submodule A (X ⟶ Y))
    (V : ∀ X Y : C, ℕ → Submodule A (F.obj X ⟶ F.obj Y))
    (u₀ : ∀ X Y, U X Y 0 = ⊥) (v₀ : ∀ X Y, V X Y 0 = ⊥)
    (u : ∀ X Y x, ∃ k, x ∈ U X Y k) (v : ∀ X Y y, ∃ k, y ∈ V X Y k)
    (inj : ∀ X Y k x, x ∈ U X Y (k + 1) → F.map x ∈ V X Y k → x ∈ U X Y k)
    (surj : ∀ X Y k y, y ∈ V X Y (k + 1) → ∃ x ∈ U X Y (k + 1), y - F.map x ∈ V X Y k) :
    F.IsEquivalence := by
  have bij (X Y : C) : Function.Bijective (F.map : (X ⟶ Y) → _) :=
    filtered_comparison (F.mapLinearMap A) (U X Y) (V X Y) (u₀ X Y) (v₀ X Y)
      (u X Y) (v X Y) (inj X Y) (surj X Y)
  refine ⟨⟨fun {X Y} ↦ (bij X Y).injective⟩, ⟨fun {X Y} ↦ (bij X Y).surjective⟩, ⟨?_⟩⟩
  intro Y
  obtain ⟨X, rfl⟩ := obj Y
  exact ⟨X, ⟨Iso.refl _⟩⟩

/-- At each degree the symbol map kills exactly the preceding step. Its
images give a direct sum decomposition of the category with the corrections
set to zero, still over both parameters. Multiplication of symbols is induced
by stacking and the symbol of a chain in its own degree is its class at ħ = 0.
This is the assertion of Proposition 4.10a(1). -/
def GradedPresentation (G : FramedQuiver) : Prop :=
  let η : Coef ℂ := MvPolynomial.X 0
  let ħ : Coef ℂ := MvPolynomial.X 1
  let F := crossLT (Coef ℂ) η ħ (G := G)
  let Y := klrwObj (Coef ℂ) η 0 (G := G)
  ∃ σ : ∀ (c d : Config G) (k : ℕ), ↥(F c d (k + 1)) →ₗ[Coef ℂ] (Y c ⟶ Y d),
    (∀ c d k f, σ c d k f = 0 ↔ f.val ∈ F c d k) ∧
    (∀ (c d : Config G) (f : Y c ⟶ Y d), ∃! g : ℕ → (Y c ⟶ Y d),
      (Function.support g).Finite ∧ (∀ k, g k ∈ LinearMap.range (σ c d k)) ∧
      ∑ᶠ k, g k = f) ∧
    (∀ c d e k l (f : F c d (k + 1)) (g : F d e (l + 1)),
      σ c e (k + l) ⟨f.val ≫ g.val, crossLT_comp f.prop g.prop⟩ =
        σ c d k f ≫ σ d e l g) ∧
    ∀ c d k (w : Word c d), w.CrossLE k → (∀ j < k, ¬w.CrossLE j) →
      ∃ h : cls (Coef ℂ) η ħ w ∈ F c d (k + 1),
        σ c d k ⟨_, h⟩ = cls (Coef ℂ) η 0 w

/-- Proposition 4.10a(2) in the original category and in its specialization
at ħ = 0 over the same coefficient ring. The latter is the associated graded
under the identification asserted by GradedPresentation. -/
def NonzeroDivisorCrossings (G : FramedQuiver) : Prop :=
  ∀ (b : Coef ℂ), b = 0 ∨ b = MvPolynomial.X 1 →
    let η : Coef ℂ := MvPolynomial.X 0
    let Y := klrwObj (Coef ℂ) η b (G := G)
    ∀ (c d : Config G) (D : Diag G) (h : D.totalCross c d ≤ 1),
      ((∃ p q, G.arr q.1 p.1 ∧ D.cross c d p q = 1) ∨
        (∃ p r, G.redLab r = p.1 ∧ D.crossRed c d p r = 1)) →
      let X := cls (Coef ℂ) η b (moveW D h)
      ∀ e : Config G, (∀ f : Y d ⟶ Y e, X ≫ f = 0 → f = 0) ∧
        (∀ f : Y e ⟶ Y c, f ≫ X = 0 → f = 0)

/-- In the expansion by undotted diagrams, multiplying each coefficient
by its own nonzero polynomial cannot kill a nonzero sum. -/
theorem coefficientwise_cancellation {A : Type} [CommRing A] [IsDomain A]
    (g : I →₀ A) (q : I → A) (hq : ∀ i, q i ≠ 0) (h : ∀ i, g i * q i = 0) :
    g = 0 := by
  ext i
  exact (mul_eq_zero.mp (h i)).resolve_right (hq i)

/-- The two commuting actions in the proof of multiplicativity of ab.
The vector e is the class of the fibre over the zero coweight. -/
theorem intertwiner_mul {A B M : Type} [Mul A] [Mul B] (L : B → M → M) (ρ : A → M → M)
    (e : M) (f : A → B) (left : ∀ a b m, L (a * b) m = L a (L b m))
    (right : ∀ a b m, ρ (a * b) m = ρ b (ρ a m))
    (commute : ∀ a b m, L b (ρ a m) = ρ a (L b m))
    (inj : Function.Injective fun b ↦ L b e) (h : ∀ a, L (f a) e = ρ a e) (a b : A) :
    f (a * b) = f a * f b := by
  apply inj
  change L _ e = L _ e
  rw [h, left, h, commute, h, right]

/-! ### Holomorphic germs in the local charts -/

open Filter Topology

/-- Holomorphic germs of equal finite order differ by multiplication by a
holomorphic unit. The equality is local, including at the common zero. -/
theorem unit_multiple_order {f g : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a)
    (hg : AnalyticAt ℂ g a) (hfin : analyticOrderAt g a ≠ ⊤) :
    analyticOrderAt f a = analyticOrderAt g a ↔
      ∃ u : ℂ → ℂ, AnalyticAt ℂ u a ∧ u a ≠ 0 ∧ f =ᶠ[𝓝 a] u * g := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hfin
    obtain ⟨v, hv, hv₀, he⟩ := hf.analyticOrderAt_eq_natCast.1 (h.trans hn.symm)
    obtain ⟨w, hw, hw₀, he'⟩ := hg.analyticOrderAt_eq_natCast.1 hn.symm
    refine ⟨fun z ↦ v z / w z, hv.div hw hw₀, div_ne_zero hv₀ hw₀, ?_⟩
    filter_upwards [he, he', hw.continuousAt.eventually_ne hw₀] with z h₁ h₂ h₃
    rw [Pi.mul_apply, h₁, h₂, smul_eq_mul, smul_eq_mul]
    field_simp
  · rintro ⟨u, hu, h₀, h⟩
    rw [analyticOrderAt_congr h, analyticOrderAt_mul hu hg,
      hu.analyticOrderAt_eq_zero.2 h₀, zero_add]

/-- The internal matter chart with a transverse base curve. Exactly one of the
two functions has a simple zero and the other is a unit. The converse produces
the required nonzero holomorphic factor z in the chart equation. -/
theorem arrow_lift_order {u v f : ℂ → ℂ} {a : ℂ} (hu : AnalyticAt ℂ u a)
    (hv : AnalyticAt ℂ v a) (hf : AnalyticAt ℂ f a) (h : analyticOrderAt f a = 1) :
    (∃ z : ℂ → ℂ, AnalyticAt ℂ z a ∧ z a ≠ 0 ∧ u * v =ᶠ[𝓝 a] z * f) ↔
      (analyticOrderAt u a = 1 ∧ v a ≠ 0) ∨ (u a ≠ 0 ∧ analyticOrderAt v a = 1) := by
  rw [← unit_multiple_order (hu.mul hv) hf (by simp [h]), analyticOrderAt_mul hu hv, h,
    ← hu.analyticOrderAt_eq_zero, ← hv.analyticOrderAt_eq_zero]
  generalize analyticOrderAt u a = i
  generalize analyticOrderAt v a = j
  induction i using ENat.recTopCoe with
  | top => simp
  | coe i =>
    induction j using ENat.recTopCoe with
    | top => simp
    | coe j =>
      norm_cast
      constructor
      · exact simple_arrow_orders i j
      · omega

/-! ### The ring descriptions of Sections 2 and 3

The equivariant K-groups and their abelianization maps are inputs to the following
statements. Equalities of images are taken inside a common field of rational functions,
so the coordinates in the different presentations are identified. The K-theoretic
identifications themselves are not proved here. -/

/-- Proposition 2.5. The inputs x and y enumerate all characters of the dual and
original tori. The last two maps index a root and its coroot by the same index.
The intended group has torsion-free fundamental group. -/
def PureGaugePresentation {A W L : Type} [CommRing A] [Algebra ℂ A] [Algebra ℂ R]
    (ab : A →ₐ[ℂ] R) (act : W → R ≃ₐ[ℂ] R) (x : I → R) (y : J → R)
    (root : L → J) (coroot : L → I) : Prop :=
  let B := Algebra.adjoin ℂ (Set.range x ∪ Set.range y ∪
    Set.range fun α ↦ (x (coroot α) - 1) / (y (root α) - 1))
  Function.Injective ab ∧ ∀ f : R, f ∈ ab.range ↔ f ∈ B ∧ ∀ w, act w f = f

/-- Restriction of a subalgebra of rational functions to the open where all
the given nonzero equations are invertible. -/
def invertEquations [Algebra ℂ R] (A : Subalgebra ℂ R) (eqns : Set R) : Subalgebra ℂ R :=
  A ⊔ Algebra.adjoin ℂ ((fun r ↦ r⁻¹) '' eqns)

/-- Proposition 2.15 as an equality of abelianized coordinate rings. The index
sets I and J enumerate distinct, noncoincident root and matter hyperplanes.
The input rings are the unfolded branch, the pure torus, the pure rank-one
centralizers and the torus with just the weights defining a given matter wall. -/
def OneWallModels [Algebra ℂ R] (eqn : I ⊕ J → R) (A T : Subalgebra ℂ R)
    (root : I → Subalgebra ℂ R) (matter : J → Subalgebra ℂ R) : Prop :=
  let away := fun h ↦ eqn '' {k | k ≠ h}
  invertEquations A (Set.range eqn) = invertEquations T (Set.range eqn) ∧
  (∀ i, invertEquations A (away (.inl i)) = invertEquations (root i) (away (.inl i))) ∧
  ∀ j, invertEquations A (away (.inr j)) = invertEquations (matter j) (away (.inr j))

/-- Proposition 2.11 in abelianized coordinates. The two inputs are the original
ring and the ring for the fixed subspace, embedded by abelianization. The
cocharacter is central with nonnegative weights, and r is its monopole. -/
def CentralLocalization [Algebra ℂ R] (A B : Subalgebra ℂ R) (r : R) : Prop :=
  r ∈ A ∧ r ≠ 0 ∧ invertEquations A {r} = B

/-- Proposition 3.6. The map ab is for the deformed, framed branch with
parameter a. Localization at the central monomial gives the unframed ring,
with the same abelianized coordinates. -/
def RemovingFraming (G : FramedQuiver) {A : Type} [CommRing A] [Algebra ℂ A]
    (ab : A →ₐ[ℂ] RatFun G) : Prop :=
  Function.Injective ab ∧ CentralLocalization ab.range (coulombRing G) (∏ p, xVar G p)

/-- Proposition 3.7. The input r i is the framed monopole of coweight
−e at vertex i. Only the vertices of positive dimension need such a class. -/
def VertexMonopoles (G : FramedQuiver) {A : Type} [CommRing A] [Algebra ℂ A]
    (ab : A →ₐ[ℂ] RatFun G) (r : ∀ i, 0 < G.d i → A) : Prop :=
  ∀ i hi, ab (r i hi) = ∑ p : Strand G, if p.1 = i then uRat G p else 0

/-- Proposition 3.9. The input r is the monopole at the all-ones coweight. -/
def CentralMonopole (G : FramedQuiver) {A : Type} [CommRing A] [Algebra ℂ A]
    (ab : A →ₐ[ℂ] RatFun G) (r : A) : Prop :=
  ab r = ∏ p, xVar G p

/-- Equations of the root, internal matter and framing walls. -/
def allWallEquations (G : FramedQuiver) : Set (RatFun G) :=
  Set.range (Wall.eqn (G := G)) ∪
    {f | ∃ (p : Strand G) (r : G.Red), G.redLab r = p.1 ∧
      f = yVar G p - algebraMap ℂ (RatFun G) (G.a r)}

/-- Functions of y on T_O. Inverting every factor gives the same localization
as inverting the three products of equations in (15) to (17). -/
def baseOnTO (G : FramedQuiver) : Subalgebra ℂ (RatFun G) :=
  invertEquations (Algebra.adjoin ℂ {f | ∃ p, f = yVar G p ∨ f = (yVar G p)⁻¹})
    (allWallEquations G)

/-- The algebra over T_O generated by fibre coordinates and their inverses. -/
def openChart (z : Strand G → RatFun G) : Subalgebra ℂ (RatFun G) :=
  baseOnTO G ⊔ Algebra.adjoin ℂ {f | ∃ p, f = z p ∨ f = (z p)⁻¹}

/-- Proposition 3.10 in abelianized coordinates. The input A is the image of
the unfolded framed ring before restricting to T_O. The central monomial
is invertible on this open. -/
def OpenChartPresentation (G : FramedQuiver) (A : Subalgebra ℂ (RatFun G)) : Prop :=
  let B := invertEquations A (allWallEquations G)
  (∏ p, xVar G p)⁻¹ ∈ B ∧ B = openChart (xVar G) ∧ B = openChart (uRat G)

theorem yVar_sub_frame_ne_zero (p : Strand G) (r : G.Red) :
    yVar G p - algebraMap ℂ (RatFun G) (G.a r) ≠ 0 := by
  intro h
  have he : (MvPolynomial.X (Sum.inr p) : MvPolynomial (Strand G ⊕ Strand G) ℂ) =
      MvPolynomial.C (G.a r) := by
    apply IsFractionRing.injective _ (RatFun G)
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    exact sub_eq_zero.mp h
  have ev := congrArg (MvPolynomial.eval fun _ ↦ (0 : ℂ)) he
  exact G.a_ne_zero r (by simpa using ev.symm)

theorem baseOnTO_inv {f : RatFun G} (h : f ∈ allWallEquations G) : f⁻¹ ∈ baseOnTO G := by
  exact Algebra.mem_sup_right (Algebra.subset_adjoin ⟨f, h, rfl⟩)

/-- Both a factor and its inverse lie in the base algebra when it is the
ratio of the equation of a removed wall to an invertible coordinate. -/
theorem open_euler_unit (v : RatFun G) (p : Strand G) (hv : v ∈ baseOnTO G)
    (h : yVar G p - v ≠ 0) (hi : (yVar G p - v)⁻¹ ∈ baseOnTO G) :
    1 - v / yVar G p ≠ 0 ∧ 1 - v / yVar G p ∈ baseOnTO G ∧
      (1 - v / yVar G p)⁻¹ ∈ baseOnTO G := by
  have hy : yVar G p ∈ baseOnTO G :=
    Algebra.mem_sup_left (Algebra.subset_adjoin ⟨p, Or.inl rfl⟩)
  have hy' : (yVar G p)⁻¹ ∈ baseOnTO G :=
    Algebra.mem_sup_left (Algebra.subset_adjoin ⟨p, Or.inr rfl⟩)
  rw [one_sub_div (yVar_ne_zero G p), inv_div, div_eq_mul_inv, div_eq_mul_inv]
  exact ⟨mul_ne_zero h (inv_ne_zero (yVar_ne_zero G p)), mul_mem (sub_mem hy hv) hy',
    mul_mem hy hi⟩

/-- Each of the three products in x_p u_p is a unit on the open torus. -/
theorem coordinate_factor_unit (p : Strand G) :
    let z := matterProd G p * redProd G p / rootProd G p
    z ≠ 0 ∧ z ∈ baseOnTO G ∧ z⁻¹ ∈ baseOnTO G := by
  let U : RatFun G → Prop := fun z ↦ z ≠ 0 ∧ z ∈ baseOnTO G ∧ z⁻¹ ∈ baseOnTO G
  have one : U 1 := ⟨one_ne_zero, one_mem _, by rw [inv_one]; exact one_mem _⟩
  have prod {ι : Type} [Fintype ι] (f : ι → RatFun G) (h : ∀ i, U (f i)) : U (∏ i, f i) := by
    refine ⟨Finset.prod_ne_zero_iff.mpr (fun i _ ↦ (h i).1),
      prod_mem fun i _ ↦ (h i).2.1, ?_⟩
    rw [← Finset.prod_inv_distrib]
    exact prod_mem fun i _ ↦ (h i).2.2
  have hy (q : Strand G) : yVar G q ∈ baseOnTO G :=
    Algebra.mem_sup_left (Algebra.subset_adjoin ⟨q, Or.inl rfl⟩)
  have m : U (matterProd G p) := by
    refine prod _ fun q ↦ ?_
    split_ifs with e
    · have hne : p ≠ q := by rintro rfl; exact G.irrefl _ e
      refine open_euler_unit _ _ (hy q) (yVar_sub_ne_zero hne) ?_
      have flip : (yVar G p - yVar G q)⁻¹ = -(yVar G q - yVar G p)⁻¹ := by
        apply inv_eq_of_mul_eq_one_right
        rw [mul_neg, ← neg_mul, neg_sub, mul_inv_cancel₀ (yVar_sub_ne_zero hne.symm)]
      rw [flip]
      exact neg_mem (baseOnTO_inv (Or.inl ⟨.matter q p e, rfl⟩))
    · exact one
  have r : U (redProd G p) := by
    refine prod _ fun b ↦ ?_
    split_ifs with e
    · exact open_euler_unit _ _ ((baseOnTO G).algebraMap_mem _) (yVar_sub_frame_ne_zero p b)
        (baseOnTO_inv (Or.inr ⟨p, b, e, rfl⟩))
    · exact one
  have t : U (rootProd G p) := by
    refine prod _ fun q ↦ ?_
    split_ifs with e
    · exact open_euler_unit _ _ (hy p) (yVar_sub_ne_zero e.2)
        (baseOnTO_inv (Or.inl ⟨.root q p e.2 e.1, rfl⟩))
    · exact one
  refine ⟨div_ne_zero (mul_ne_zero m.1 r.1) t.1, ?_, ?_⟩
  · rw [div_eq_mul_inv]
    exact mul_mem (mul_mem m.2.1 r.2.1) t.2.2
  · rw [inv_div, div_eq_mul_inv, mul_inv]
    exact mul_mem t.2.1 (mul_mem m.2.2 r.2.2)

/-- Adjoining the Laurent coordinates z or their reciprocals times units
from the base gives the same subalgebra. -/
theorem openChart_le {z w : Strand G → RatFun G}
    (h : ∀ p, ∃ b ∈ baseOnTO G, b⁻¹ ∈ baseOnTO G ∧ w p = (z p)⁻¹ * b) :
    openChart w ≤ openChart z := by
  refine sup_le le_sup_left (Algebra.adjoin_le ?_)
  rintro _ ⟨p, rfl | rfl⟩
  · obtain ⟨b, hb, _, he⟩ := h p
    rw [he]
    exact mul_mem (Algebra.mem_sup_right (Algebra.subset_adjoin ⟨p, Or.inr rfl⟩))
      (Algebra.mem_sup_left hb)
  · obtain ⟨b, _, hb, he⟩ := h p
    rw [he, mul_inv, inv_inv]
    exact mul_mem (Algebra.mem_sup_right (Algebra.subset_adjoin ⟨p, Or.inl rfl⟩))
      (Algebra.mem_sup_left hb)

/-- The equality of the two explicit rings of Proposition 3.10. -/
theorem openChart_eq (G : FramedQuiver) : openChart (xVar G) = openChart (uRat G) := by
  apply le_antisymm <;> apply openChart_le <;> intro p
  · obtain ⟨hn, hb, hi⟩ := coordinate_factor_unit p
    refine ⟨_, hb, hi, ?_⟩
    rw [uRat_eq, mul_inv, inv_inv, mul_assoc, inv_mul_cancel₀ hn, mul_one]
  · obtain ⟨_, hb, hi⟩ := coordinate_factor_unit p
    exact ⟨_, hb, hi, uRat_eq G p⟩

/-- The kernel of reduction at the origin on units of the formal disk. -/
theorem constant_one_kernel (g : (PowerSeries ℂ)ˣ) :
    PowerSeries.constantCoeff (g : PowerSeries ℂ) = 1 ↔
      ∃ f : PowerSeries ℂ, (g : PowerSeries ℂ) = 1 + PowerSeries.X * f := by
  rw [← sub_eq_zero, ← map_one (PowerSeries.constantCoeff (R := ℂ)), ← map_sub,
    ← PowerSeries.X_dvd_iff]
  exact exists_congr fun f ↦ sub_eq_iff_eq_add'.trans Iff.rfl

/-! ### Monopoles and scalar extension -/

/-- Propositions 2.4 and 2.17. The basis condition rules out additional
relations. The coefficient ring B contains the torus characters and, for the
family, the flavour characters. Each z i is the full character of one weight. -/
def TorusPresentation {B A : Type} [CommRing B] [CommRing A] [Algebra B A]
    [Fintype I] [Fintype J] (r : (I → ℤ) → A) (z : J → Bˣ) (ξ : J → I → ℤ) : Prop :=
  (∃ e : Module.Basis (I → ℤ) B A, ∀ c, e c = r c) ∧ r 0 = 1 ∧
    ∀ c d, r c * r d = r (c + d) * algebraMap B A
      (∏ i, (1 - (↑((z i)⁻¹) : B)) ^ opposition (pairing (ξ i) c) (pairing (ξ i) d))

/-- Proposition 2.6a of the detailed version. The input S is the coefficient ring with the root
equations inverted. A and M are the torus and the group K-modules. -/
def AbelianizationMaps (S : Type) {B A M : Type} [CommRing B] [CommRing A] [Algebra B A]
    [AddCommGroup M] [Module B M] [CommRing S] [Algebra B S] [Algebra B R]
    [Fintype I] [Fintype J] (push : A →ₗ[B] M) (restrict : A →ₐ[B] R)
    (r : (I → ℤ) → A) (x : (I → ℤ) → R) (z : J → R) (ξ : J → I → ℤ) : Prop :=
  Function.Injective restrict ∧
    (∀ c, restrict (r c) = monopole (x c) z (fun j ↦ pairing (ξ j) c)) ∧
    Module.Free B M ∧ Function.Bijective (push.baseChange S)

/-- Proposition 2.8 for one minuscule orbit indexed without repetition by K.
The input r is the dressed class, and V gives the character on each fibre.
The undressed formula takes V constantly one. -/
def MinusculeFormula {A : Type} [CommRing A] [Algebra ℂ A] [Algebra ℂ R]
    [Fintype I] [Fintype J] [Fintype K] (ab : A →ₐ[ℂ] R) (r : A)
    (x V : K → R) (z : I → R) (roots : J → R)
    (a : K → I → ℤ) (b : K → J → ℤ) : Prop :=
  ab r = abelianizedMonopole x V z roots a b

/-- Proposition 2.9. The character of the pth exterior power is the sum of
all squarefree degree-p monomials in the subset of r weights. Q and S are
the two given K-classes, indexed by r and p. -/
def GrassmannianFormula {A : Type} [CommRing A] [Algebra ℂ A] [Algebra ℂ R]
    [Fintype I] [DecidableEq I] (ab : A →ₐ[ℂ] R) (Q S : ℕ → ℕ → A) (x y : I → R) : Prop :=
  ∀ r p : ℕ, 0 < r → r < Fintype.card I → p ≤ r →
    let e := fun J : Finset I ↦ ∑ U ∈ J.powersetCard p, ∏ i ∈ U, y i
    let orbit := (Finset.univ : Finset I).powersetCard r
    ab (Q r p) = (∑ J ∈ orbit, e J / glTangent y J true * ∏ j ∈ J, x j) ∧
    ab (S r p) = (∑ J ∈ orbit, e J / glTangent y J false * ∏ j ∈ J, (x j)⁻¹)

/-- Proposition 2.10. B is the base ring of characters. The algebra map
goes from the ring with all matter to the one with the subrepresentation.
The characters z and pairings ξ are those of the quotient. -/
def MatterRestriction {B A A' : Type} [CommRing B] [CommRing A] [CommRing A']
    [Algebra B A] [Algebra B A'] [Fintype I] [Fintype J]
    (r : (I → ℤ) → A) (r' : (I → ℤ) → A') (z : J → Bˣ) (ξ : J → I → ℤ) : Prop :=
  ∃ q : A →ₐ[B] A', ∀ c, q (r c) = r' c * algebraMap B A'
    (∏ j, (1 - (↑((z j)⁻¹) : B)) ^ (-(pairing (ξ j) c)).toNat)

open scoped TensorProduct in
/-- Lemma 2.12 in coordinate rings. B and S are the invariant and full torus
rings. The map i from the original to the unfolded algebra realizes both the
base change and the inclusion of the invariant subalgebra. -/
def Unfolding (S : Type) {B A M W : Type} [CommRing B] [CommRing S] [CommRing A] [CommRing M]
    [Algebra B S] [Algebra B A] [Algebra B M] [Algebra S M] [IsScalarTower B S M]
    (i : A →ₐ[B] M) (act : W → M ≃ₐ[B] M) : Prop :=
  (∃ e : (S ⊗[B] A) ≃ₐ[S] M, ∀ a, e (1 ⊗ₜ[B] a) = i a) ∧
    Function.Injective i ∧ ∀ m : M, m ∈ i.range ↔ ∀ w, act w m = m

/-! ### Generation and the spectral cover -/

/-- Ordinary generation in Conjecture 1.8. An ambient triangulated category
is supplied with the objects T, a zero object, shifts and the relation saying
that the three objects occur in a distinguished triangle in this order.
Split generation would allow taking retracts as well. -/
def GeneratingFamily {C : Type} [Category C] (T : Config G → C) (zero : C)
    (shift : ℤ → C → C) (triangle : C → C → C → Prop) : Prop :=
  ∀ S : Set C, zero ∈ S → (∀ c, T c ∈ S) →
    (∀ X Y : C, X ∈ S → Nonempty (X ≅ Y) → Y ∈ S) →
    (∀ n X, X ∈ S → shift n X ∈ S) →
    (∀ X Y Z, X ∈ S → Y ∈ S → triangle X Y Z → Z ∈ S) → S = Set.univ

/-- The local polynomial form of the transversality criterion of Lemma 1.3.
A multiple root must be double and unique in its fibre. The base derivative
is then the remaining component of the gradient of the curve equation. -/
def SpectralCurveCriterion : Prop :=
  ∀ (U : Set ℂ) (d : ℕ) (P : ℂ → Polynomial ℂ), IsOpen U →
    (∀ z ∈ U, (P z).Monic ∧ (P z).natDegree = d) →
    (∀ i, DifferentiableOn ℂ (fun z ↦ (P z).coeff i) U) →
    ((∀ z ∈ U, (P z).discr = 0 → deriv (fun t ↦ (P t).discr) z ≠ 0) ↔
      ∀ z ∈ U, ∀ x : ℂ, 2 ≤ (P z).rootMultiplicity x →
        (P z).rootMultiplicity x = 2 ∧ deriv (fun t ↦ (P t).eval x) z ≠ 0 ∧
        ∀ w : ℂ, 2 ≤ (P z).rootMultiplicity w → w = x)

/-- A sheet is identified by its vertex and y-coordinate, even when
coordinates of different vertices coincide. -/
theorem sheet_injective {y : Strand G → ℂ} (hy : y ∈ TO G) :
    Function.Injective fun p : Strand G ↦ (p.1, y p) := by
  intro p q h
  obtain ⟨hl, he⟩ := Prod.mk.inj h
  by_contra hne
  exact hy.2.1 p q hne hl he

/-- The Weyl action is free away from the root walls. -/
theorem weyl_free {y : Strand G → ℂ} (hy : y ∈ TO G) (σ : Weyl G)
    (h : ∀ p, y (Weyl.act σ p) = y p) : σ = 1 := by
  funext i
  apply Equiv.ext
  intro j
  have e : Weyl.act σ ⟨i, j⟩ = ⟨i, j⟩ :=
    sheet_injective hy (Prod.ext rfl (h _))
  exact eq_of_heq (Sigma.mk.inj e).2

/-- Lemma 1.4 over a single base point. Values on the labelled sheets are
precisely the indexed nonzero fibre coordinates. -/
def sheetCoordinates {y : Strand G → ℂ} (hy : y ∈ TO G) :
    (Strand G → ℂˣ) ≃ (Set.range (fun p : Strand G ↦ (p.1, y p)) → ℂˣ) :=
  Equiv.arrowCongr (Equiv.ofInjective _ (sheet_injective hy)) (Equiv.refl _)

/-! ### Composition and descent -/

open Classical in
/-- Lemma 4.4 in the category itself. The straightened diagram carries
the transported sum of the weights. Its class is nonzero. -/
def ZeroProduct (G : FramedQuiver) : Prop :=
  ∀ (c d e : Config G) (D E F : WDiag G) (u : Word c d) (v : Word d e) (w : Word c e),
    u.Represents D → v.Represents E → w.Represents F →
    F.toDiag = D.toDiag.comp E.toDiag →
    (∀ p, F.wt p = D.wt p + E.wt (D.toDiag.act p)) →
    cls ℂ 0 0 w ≠ 0 ∧ cls ℂ 0 0 u ≫ cls ℂ 0 0 v =
      if NoRootBigon D.toDiag E.toDiag c d e ∧ matterBigons c d e D E = 0
      then cls ℂ 0 0 w else 0

/-- Lemma 4.12. Among the defining relations the exceptional braid words
are taut with three crossings on a special triple. Require the relations
supported on all other words, together with cancellation on both sides for
each elementary matter crossing. The conclusion is descent to the quotient. -/
def BraidDescent (G : FramedQuiver) {C : Type} [Category C] [Preadditive C]
    [Linear (Coef ℂ) C] (F : Paths (Config G) ⥤ C) : Prop :=
  let η : Coef ℂ := MvPolynomial.X 0
  let ħ : Coef ℂ := MvPolynomial.X 1
  (∀ c d (ρ : fobj (Coef ℂ) c ⟶ fobj (Coef ℂ) d), Rel (Coef ℂ) η ħ ρ →
    ρ ∈ Submodule.span (Coef ℂ) {v | ∃ w : Word c d, v = word (Coef ℂ) w ∧
      ¬ ∃ D, w.IsTaut D 3 ∧ D.Special c d} → (linExt (Coef ℂ) F).map ρ = 0) →
  (∀ (c d : Config G) (D : Diag G) (h : D.totalCross c d ≤ 1),
    ((∃ p q, G.arr q.1 p.1 ∧ D.cross c d p q = 1) ∨
      (∃ p r, G.redLab r = p.1 ∧ D.crossRed c d p r = 1)) →
    let Y := fun e ↦ F.obj ((Paths.of (Config G)).obj e)
    let X := F.map (moveW D h)
    ∀ e : Config G, (∀ f : Y d ⟶ Y e, X ≫ f = 0 → f = 0) ∧
      (∀ f : Y e ⟶ Y c, f ≫ X = 0 → f = 0)) →
  ∃! Φ : KLRW (Coef ℂ) η ħ G ⥤ C, (Φ.Additive ∧ Φ.Linear (Coef ℂ)) ∧
    clsFunctor (Coef ℂ) η ħ G ⋙ Φ = F

/-- For one fixed lift, n indexes its crossings with the finitely many
relevant translates of a second strand. The parity records whether the
relative order changes. Every excess pair contributes two. -/
theorem lift_crossing_count [Fintype I] (n : I → ℕ) :
    (∑ i, n i) = (∑ i, n i % 2) + 2 * ∑ i, n i / 2 ∧
    ((∑ i, n i) = (∑ i, n i % 2) ↔ ∀ i, n i ≤ 1) := by
  have h : (∑ i, n i) = (∑ i, n i % 2) + 2 * ∑ i, n i / 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by omega
  refine ⟨h, ?_⟩
  rw [h, add_eq_left, mul_eq_zero, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)]
  simp only [Finset.mem_univ, forall_const, OfNat.ofNat_ne_zero, false_or]
  exact forall_congr' fun i ↦ by omega

/-- A dotless chain, recording its class and its actual crossing count
before straightening. In contrast to Word.IsTaut this allows bigons. -/
inductive Word.Draws : ∀ {c d : Config G}, Word c d → Diag G → ℕ → Prop
  | nil (c : Config G) : Word.Draws (𝟙 ((Paths.of (Config G)).obj c)) Diag.one 0
  | cons {c d e : Config G} (w : Word c d) (D E : Diag G) (k : ℕ)
      (h : E.totalCross d e ≤ 1) : Word.Draws w D k →
      Word.Draws (w ≫ moveW E h) (D.comp E) (k + E.totalCross d e)

/-- Replace a taut block of at most three crossings by another of the same
class. If bigons are allowed, a two-crossing return can be erased as well. -/
def LocalMove {c d : Config G} (bigons : Bool) (w w' : Word c d) : Prop :=
  ∃ (a b : Config G) (x : Word c a) (y : Word b d) (v v' : Word a b) (D : Diag G),
    w = x ≫ v ≫ y ∧ w' = x ≫ v' ≫ y ∧
      ((∃ k ≤ 3, v.IsTaut D k ∧ v'.IsTaut D k) ∨
        (bigons = true ∧ v.Draws D 2 ∧ v'.IsTaut D 0))

/-- Parts (1) and (3) of Lemma 4.2b of the detailed version, for chains. With no bigon removals,
two taut chains are connected precisely when their classes agree. -/
def TautReduction (G : FramedQuiver) : Prop :=
  ∀ (c d : Config G) (w : Word c d) (D : Diag G) (k : ℕ),
    (w.Draws D k → ∃ w' : Word c d, w'.IsTaut D (D.totalCross c d) ∧
      Relation.ReflTransGen (LocalMove true) w w') ∧
    (w.IsTaut D k → ∀ (w' : Word c d) (E : Diag G) (l : ℕ), w'.IsTaut E l →
      (Relation.ReflTransGen (LocalMove false) w w' ↔ D = E))

/-- Definition 2.7. For the character lattice this is y^ξ, and for the
cocharacter lattice it is x^λ. Both are basis elements in the group algebra. -/
def latticeCharacter {Λ : Type} (ξ : Λ) : AddMonoidAlgebra ℂ Λ :=
  AddMonoidAlgebra.single ξ 1

theorem latticeCharacter_add {Λ : Type} [AddCommGroup Λ] (ξ η : Λ) :
    latticeCharacter (ξ + η) = latticeCharacter ξ * latticeCharacter η := by
  rw [latticeCharacter, latticeCharacter, latticeCharacter,
    AddMonoidAlgebra.single_mul_single, one_mul]

open scoped TensorProduct in
/-- Definition 2.16 in coordinate rings. The family has coordinate ring A
over the flavour torus with coordinate ring B, and a is evaluation at a point.
This gives the scheme-theoretic fibre, without passing to the reduction. -/
abbrev flavorFiber {B : Type} [CommRing B] [Algebra ℂ B] (A : Type) [CommRing A]
    [Algebra B A] (a : B →ₐ[ℂ] ℂ) : Type :=
  letI := a.toRingHom.toAlgebra
  ℂ ⊗[B] A

open scoped TensorProduct in
/-- Restricting a parameter to the fibre gives its value at the chosen point. -/
theorem flavorFiber_eval {B : Type} [CommRing B] [Algebra ℂ B] (A : Type) [CommRing A]
    [Algebra B A] (a : B →ₐ[ℂ] ℂ) (b : B) :
    letI := a.toRingHom.toAlgebra
    (1 ⊗ₜ[B] algebraMap B A b : flavorFiber A a) = a b ⊗ₜ[B] (1 : A) := by
  let _ := a.toRingHom.toAlgebra
  have h := TensorProduct.smul_tmul (R := B) b (1 : ℂ) (1 : A)
  rw [Algebra.smul_def, mul_one, Algebra.smul_def, mul_one] at h
  exact h.symm

/-- On a sheet disjoint from the local collision, the coordinate change
x ↦ x⁻¹ identifies the allowable functions on either side of condition (0).
The algebraic inversion is pointwise, and the nonvanishing is imposed only on U. -/
def sheetReciprocalEquiv (U : Set ℂ) :
    Equiv.Perm {f : ℂ → ℂ // DifferentiableOn ℂ f U ∧ ∀ z ∈ U, f z ≠ 0} where
  toFun f := ⟨f.val⁻¹, f.property.1.inv f.property.2, fun z hz ↦ inv_ne_zero (f.property.2 z hz)⟩
  invFun f := ⟨f.val⁻¹, f.property.1.inv f.property.2, fun z hz ↦ inv_ne_zero (f.property.2 z hz)⟩
  left_inv f := Subtype.ext (inv_inv f.val)
  right_inv f := Subtype.ext (inv_inv f.val)

/-- Example 3.5. The two Hom weights pair by target minus source.
The only roots exchange the two target coordinates. A noncentral orbit
has two terms, a central one has just one. -/
def twoOneOrbit (x₁ x₂ x y₁ y₂ y : R) (a b n : ℤ) : R :=
  let term := fun {K : Type} [Fintype K] (p q : K → ℤ) ↦
    abelianizedMonopole (fun k ↦ x₁ ^ p k * x₂ ^ q k * x ^ n) (fun _ ↦ 1)
      (fun j : Bool ↦ if j then y₁ / y else y₂ / y)
      (fun j : Bool ↦ if j then y₁ / y₂ else y₂ / y₁)
      (fun k j ↦ if j then p k - n else q k - n)
      (fun k j ↦ if j then p k - q k else q k - p k)
  if a = b then term (fun _ : Unit ↦ a) (fun _ ↦ b)
  else term (fun k : Bool ↦ if k then a else b) (fun k ↦ if k then b else a)

/-- All six images in Example 3.5 by evaluation of the fixed-point sum.
The formula is intended on the torus away from y₁ = y₂. The identities
of field expressions hold even with the convention 0⁻¹ = 0. -/
theorem two_one_images (x₁ x₂ x y₁ y₂ y : R) :
    let r := twoOneOrbit x₁ x₂ x y₁ y₂ y
    r 1 0 0 = x₁ / (1 - y₂ / y₁) + x₂ / (1 - y₁ / y₂) ∧
    r (-1) 0 0 = x₁⁻¹ * (1 - y / y₁) / (1 - y₁ / y₂) +
      x₂⁻¹ * (1 - y / y₂) / (1 - y₂ / y₁) ∧
    r 1 1 0 = x₁ * x₂ ∧
    r (-1) (-1) 0 = (x₁ * x₂)⁻¹ * (1 - y / y₁) * (1 - y / y₂) ∧
    r 0 0 1 = x * (1 - y / y₁) * (1 - y / y₂) ∧
    r 0 0 (-1) = x⁻¹ := by
  simp [twoOneOrbit, abelianizedMonopole, monopole, tangentEuler,
    framed_euler, mul_assoc, mul_left_comm]

/-! ### Reading a coefficient at a fixed point and ordering the sheets -/

/-- In the restriction of a linear combination of point classes at p, all terms
except the one at p vanish. The self-intersection factor there is a unit after
localization. Dividing by it recovers the coefficient, as in Section 2.3. -/
theorem fixed_point_coefficient {S V : Type*} [CommRing S] [AddCommMonoid V] [Module S V]
    [Fintype I] (point : I → V) (c : I → S) (p : I) (res : V →ₗ[S] S)
    (off : ∀ i, i ≠ p → res (point i) = 0) (e : Sˣ) (diag : res (point p) = ↑e) :
    res (∑ i, c i • point i) * ↑(e⁻¹) = c p := by
  classical
  rw [map_sum, Finset.sum_eq_single p]
  · rw [map_smul, smul_eq_mul, diag, mul_assoc, Units.mul_inv, mul_one]
  · intro i _ hi
    rw [map_smul, off i hi, smul_zero]
  · simp

/-- The two tangent characters of the projective line are reciprocal. For
the trivial line bundle the two fixed-point contributions add to one. -/
theorem projective_line_euler_sum (w : R) (hw : w ≠ 0) (hne : w ≠ 1) :
    (eulerFactor w)⁻¹ + (eulerFactor w⁻¹)⁻¹ = 1 := by
  unfold eulerFactor
  rw [inv_inv, show 1 - w⁻¹ = (w - 1) / w by rw [sub_div, div_self hw, one_div],
    inv_div, ← neg_sub w 1, inv_neg, ← one_div (w - 1), ← sub_eq_add_neg, ← sub_div,
    div_self (sub_ne_zero.mpr hne)]

/-- A permutation preserving the base coordinates is trivial if the coordinates
within each vertex are distinct. Unlike membership in TO, this allows an arrow
or framing collision, as required away from the root divisor in Section 3.5. -/
theorem weyl_free_off_roots {y : Strand G → ℂ}
    (sep : ∀ p q : Strand G, p ≠ q → p.1 = q.1 → y p ≠ y q)
    (σ : Weyl G) (h : ∀ p, y (Weyl.act σ p) = y p) : σ = 1 := by
  funext i
  apply Equiv.ext
  intro j
  have e : Weyl.act σ ⟨i, j⟩ = ⟨i, j⟩ := by
    by_contra hne
    exact sep _ _ hne rfl (h _)
  exact eq_of_heq (Sigma.mk.inj e).2

/-! ### Two one-strand calculations from Section 1 -/

/-- One-strand illustration of Remark 1.9 using equation (3). Solve the
logarithmic critical equations for (1 - a/y)/x + A log x + B log y.
The equations include x ≠ 0 and y ≠ 0 and are independent of the log branches. -/
theorem one_red_critical_equations (x y a A B : R) (ha : a ≠ 0)
    (hb : B ≠ 0) (hd : A ≠ B) :
    (x ≠ 0 ∧ y ≠ 0 ∧ (1 - a / y) / x = A ∧ a / (x * y) = -B) ↔
      x = 1 / (A - B) ∧ y = -(a * (A - B)) / B := by
  have hn := sub_ne_zero.mpr hd
  constructor
  · rintro ⟨hx, hy, h₁, h₂⟩
    have h : (1 - a / y) / x + a / (x * y) = 1 / x := by
      field_simp
      ring
    rw [h₁, h₂, ← sub_eq_add_neg] at h
    have ex : x = 1 / (A - B) :=
      (eq_div_iff hn).2 ((mul_comm _ _).trans ((div_eq_iff hx).1 h.symm).symm)
    refine ⟨ex, (eq_div_iff hb).2 ?_⟩
    have e := (div_eq_iff (mul_ne_zero hx hy)).1 h₂
    rw [ex] at e
    field_simp at e
    linear_combination e
  · rintro ⟨rfl, rfl⟩
    refine ⟨div_ne_zero one_ne_zero hn, div_ne_zero (neg_ne_zero.mpr (mul_ne_zero ha hn)) hb,
      ?_, ?_⟩ <;> field_simp
    ring

/-- The reader’s one-strand example for Remark 1.11. At level 1 both axes occur.
At every other level the first coordinate is nonzero and determines the second.
The polynomial calculation includes level zero, which the mirror map excludes. -/
theorem one_strand_mirror_level (p q t : R) :
    1 + p * q = t ↔
      (t = 1 ∧ (p = 0 ∨ q = 0)) ∨ (t ≠ 1 ∧ p ≠ 0 ∧ q = (t - 1) / p) := by
  by_cases ht : t = 1
  · subst t
    simp [mul_eq_zero]
  · have sub : t - 1 ≠ 0 := sub_ne_zero.mpr ht
    have h : 1 + p * q = t ↔ q * p = t - 1 := by
      rw [mul_comm q p, eq_sub_iff_add_eq, add_comm]
    rw [h]
    constructor
    · intro e
      have hp : p ≠ 0 := fun hp ↦ sub (e.symm.trans (by rw [hp, mul_zero]))
      exact Or.inr ⟨ht, hp, (eq_div_iff hp).2 e⟩
    · rintro (⟨rfl, _⟩ | ⟨_, hp, e⟩)
      · exact (ht rfl).elim
      · exact (eq_div_iff hp).1 e

/-- In the abelian case of Remark 1.10, no label admits a permutation
other than the identity. No condition on collisions across an arrow is needed. -/
theorem abelian_weyl (hd : ∀ i, G.d i = 1) (σ : Weyl G) : σ = 1 := by
  funext i
  apply Equiv.ext
  intro p
  have he : ∀ a b : Fin (G.d i), a = b := by
    rw [hd]
    exact fun _ _ ↦ Subsingleton.elim _ _
  exact he _ _

/-- The intermediate line in the reader’s type A₁ example for Remark 1.13.
A nonzero square-zero map in dimension two has the same image and kernel.
Hence exactly one subspace lies between them, and it is a line. -/
theorem intermediate_line {V : Type*} [AddCommGroup V] [Module R V] [Module.Finite R V]
    (two : Module.finrank R V = 2) (f : V →ₗ[R] V) (hf : f ≠ 0)
    (sq : ∀ v, f (f v) = 0) :
    Module.finrank R (LinearMap.range f) = 1 ∧ LinearMap.range f = LinearMap.ker f := by
  have incl : LinearMap.range f ≤ LinearMap.ker f := by
    rintro _ ⟨v, rfl⟩
    exact sq v
  have pos : Module.finrank R (LinearMap.range f) ≠ 0 := by
    intro h
    exact hf (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h))
  have sum := f.finrank_range_add_finrank_ker
  have le := Submodule.finrank_mono incl
  exact ⟨by omega, Submodule.eq_of_le_of_finrank_le incl (by omega)⟩

/-! ### Localization, fixed loci and the descent of the ordered coordinates -/

/-- Section 2.3. Order a finite set of cells with boundary cells first. If every
factor of every diagonal Euler class is a unit, the triangular matrix is invertible. -/
theorem cell_matrix_unit {S : Type} [CommRing S] [Fintype I] [LinearOrder I]
    (M : Matrix I I S) (h : M.IsUpperTriangular) (weights : I → Finset J)
    (factor : I → J → S) (diag : ∀ i, M i i = ∏ j ∈ weights i, factor i j)
    (hu : ∀ i, ∀ j ∈ weights i, IsUnit (factor i j)) : IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular h]
  apply IsUnit.prod_univ_iff.mpr
  intro i
  rw [diag]
  exact IsUnit.prod_iff.mpr (hu i)

/-- A subspace fixed by the diagonal torus is determined by a subset of the
coordinate axes. Doubling one coordinate and subtracting isolates its component. -/
theorem torus_fixed_subspace [Finite I] (V : Submodule ℂ (I → ℂ))
    (stable : ∀ t : I → ℂ, (∀ i, t i ≠ 0) → ∀ x ∈ V, (fun i ↦ t i * x i) ∈ V) :
    ∃ J : Set I, ∀ x : I → ℂ, x ∈ V ↔ ∀ i ∉ J, x i = 0 := by
  classical
  let := Fintype.ofFinite I
  refine ⟨{i | ∃ v ∈ V, v i ≠ 0}, fun x ↦ ⟨?_, ?_⟩⟩
  · intro hx i hi
    exact Classical.byContradiction fun hn ↦ hi ⟨x, hx, hn⟩
  · intro hx
    rw [← Finset.univ_sum_single x]
    apply V.sum_mem
    intro i _
    by_cases h : ∃ v ∈ V, v i ≠ 0
    · obtain ⟨v, hv, hi⟩ := h
      let t : I → ℂ := fun j ↦ if j = i then 2 else 1
      have ht : ∀ j, t j ≠ 0 := by intro j; unfold t; split <;> norm_num
      have he : Pi.single i (x i) = (x i / v i) • ((fun j ↦ t j * v j) - v) := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [t, two_mul, hi]
        · simp [t, hj]
      rw [he]
      exact V.smul_mem _ (V.sub_mem (stable t ht v hv) hv)
    · rw [hx i h]
      simp

/-- On the fixed representation the central cocharacter and its negative pair
to zero with every weight. Injective abelianization detects their inverse relation. -/
theorem fixed_monopole_inverse {A : Type} [CommRing A] [Fintype I] (ab : A →+* R)
    (inj : Function.Injective ab) (r s : A) (x : R) (hx : x ≠ 0) (z : I → R)
    (hr : ab r = monopole x z 0) (hs : ab s = monopole x⁻¹ z 0) : r * s = 1 := by
  apply inj
  rw [map_mul, hr, hs, map_one]
  simp [monopole, hx]

/-- The averaging argument for the invariants in Lemma 2.12. It suffices
to check that orbit sums of a spanning family lie in the proposed image. -/
theorem invariant_in_image {M : Type} [AddCommGroup M] [Module ℂ M] [Fintype I] [Nonempty I]
    (ρ : I → M →ₗ[ℂ] M) (V : Submodule ℂ M) (s : Set M)
    (orbit : ∀ x ∈ s, (∑ i, ρ i x) ∈ V)
    (x : M) (hx : x ∈ Submodule.span ℂ s) (fixed : ∀ i, ρ i x = x) : x ∈ V := by
  have h : ∀ y ∈ Submodule.span ℂ s, (∑ i, ρ i y) ∈ V := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz => exact orbit z hz
    | zero => simp
    | add a b _ _ ha hb =>
      simp only [map_add, Finset.sum_add_distrib]
      exact V.add_mem ha hb
    | smul c z _ hz =>
      simp only [map_smul, ← Finset.smul_sum]
      exact V.smul_mem c hz
  have hsum := h x hx
  simp only [fixed, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ] at hsum
  have hn : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := I)
  exact (V.smul_mem_iff hn).mp hsum

/-- Away from all the removed weight hyperplanes, division recovers each
monopole of the smaller representation from the restriction formula. -/
theorem recover_monopole [Fintype I] [Fintype J] (x : R) (z : I → R) (w : J → R)
    (a : I → ℤ) (b : J → ℤ) (hw : ∀ j, w j ≠ 1) :
    monopole x (Sum.elim z w) (Sum.elim a b) /
      (∏ j, eulerFactor (w j) ^ (-(b j)).toNat) = monopole x z a := by
  rw [remove_matter]
  exact mul_div_cancel_right₀ _ (Finset.prod_ne_zero_iff.mpr fun j _ ↦
    pow_ne_zero _ (eulerFactor_ne_zero (hw j)))

/-- A module killed by one character difference has zero image under any
semilinear map to a module over a ring where that difference is invertible. -/
theorem vanishes_after_localization {A B M N : Type} [CommRing A] [CommRing B]
    [AddCommGroup M] [AddCommGroup N] [Module A M] [Module B N] {φ : A →+* B}
    (f : M →ₛₗ[φ] N) (χ : A) (kills : ∀ v : M, (1 - χ) • v = 0)
    (unit : IsUnit (φ (1 - χ))) : ∀ v, f v = 0 := by
  intro v
  apply unit.smul_eq_zero.mp
  rw [← map_smulₛₗ, kills, map_zero]

/-- Off the matter walls a root operator commuting with the chosen torus
element kills its fixed vectors. In this application Z indexes the zero weights.
The operator sends a vector supported in Z into the other weight spaces. -/
theorem root_operator_on_fixed (Z : Set I) (w : I → R) (off : ∀ i ∉ Z, w i ≠ 1)
    (E : (I → R) →ₗ[R] (I → R))
    (comm : ∀ x i, E (fun j ↦ w j * x j) i = w i * E x i)
    (shift : ∀ x : I → R, (∀ i ∉ Z, x i = 0) → ∀ i ∈ Z, E x i = 0)
    (v : I → R) (fixed : ∀ i, w i * v i = v i) : E v = 0 := by
  have support : ∀ x : I → R, (∀ i, w i * x i = x i) → ∀ i ∉ Z, x i = 0 := by
    intro x hx i hi
    exact (mul_eq_zero.mp (show (w i - 1) * x i = 0 by
      rw [sub_mul, hx, one_mul, sub_self])).resolve_left (sub_ne_zero.mpr (off i hi))
  have hf : ∀ i, w i * E v i = E v i := by
    intro i
    rw [← comm, show (fun j ↦ w j * v j) = v from funext fixed]
  funext i
  by_cases h : i ∈ Z
  · exact shift v (support v fixed) i h
  · exact support (E v) hf i h

/-- The central cocharacter rescales all black coordinates by t. It fixes the
arrow characters and multiplies every framing character by t. -/
theorem central_character_weights (t : R) (ht : t ≠ 0) (y : Strand G → R) (a : G.Red → R) :
    (∀ p q, t * y p / (t * y q) = y p / y q) ∧
    (∀ p r, t * y p / a r = t * (y p / a r)) :=
  ⟨fun _ _ ↦ mul_div_mul_left _ _ ht, fun _ _ ↦ mul_div_assoc _ _ _⟩

open scoped TensorProduct in
/-- Specializing the parameters commutes with inverting r. Here A is the
family over the parameter ring B, L its localization, and S the new base.
The comparison preserves the image of every pure tensor from the family. -/
theorem specialize_and_invert {B A L : Type} [CommRing B] [CommRing A] [CommRing L]
    [Algebra B A] [Algebra B L] [Algebra A L] [IsScalarTower B A L]
    (S : Type) [CommRing S] [Algebra B S] (r : A) [IsLocalization.Away r L] :
    ∃ e : S ⊗[B] L ≃ₐ[S] Localization.Away ((1 : S) ⊗ₜ[B] r),
      ∀ (s : S) (a : A), e (s ⊗ₜ[B] algebraMap A L a) =
        algebraMap (S ⊗[B] A) _ (s ⊗ₜ[B] a) :=
  ⟨IsLocalization.Away.tensorProductEquivTMulRight B S r L, fun _ _ ↦
    IsLocalization.Away.tensorProductEquivTMulRight_tmul ..⟩

/-- At the negative coordinate cocharacter, group incoming and framing
weights together. Their pairings are -1, and outgoing weights have pairing 1.
Only the former contribute to the numerator of the vertex formula. -/
theorem vertex_numerator [Fintype I] [Fintype J] (x y : R) (source : I → R) (target : J → R) :
    monopole x⁻¹ (Sum.elim (fun i ↦ y / source i) (fun j ↦ target j / y))
      (Sum.elim (fun _ ↦ -1) (fun _ ↦ 1)) =
      x⁻¹ * ∏ i, (1 - source i / y) := by
  simp [monopole, Fintype.prod_sum_type, framed_euler]

/-- Two continuous extensions into a Hausdorff space agree at a puncture
if they agree on a punctured neighborhood in a complex coordinate. -/
theorem unique_across_puncture {X : Type} [TopologicalSpace X] [T2Space X]
    {f g : ℂ → X} {p : ℂ} (hf : ContinuousAt f p) (hg : ContinuousAt g p)
    (agree : f =ᶠ[𝓝[≠] p] g) : f p = g p :=
  tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] p)
    hf.continuousWithinAt hg.continuousWithinAt agree

/-- Continuous descent in Section 3.5. Any two orderings above the same point
differ by a permutation. Once we forget the ordering in the target, an
equivariant map on the cover gives a unique continuous map downstairs. -/
theorem descend_orderings {W X Y S T : Type} [SMul W X] [SMul W Y]
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S] [TopologicalSpace T]
    {p : X → S} {q : Y → T} {f : X → Y} (hp : Topology.IsQuotientMap p)
    (orbit : ∀ x x', p x = p x' → ∃ w : W, w • x = x')
    (hq : Continuous q) (forget : ∀ (w : W) y, q (w • y) = q y)
    (hf : Continuous f) (equiv : ∀ (w : W) x, f (w • x) = w • f x) :
    ∃! g : S → T, Continuous g ∧ g ∘ p = q ∘ f := by
  choose lift hl using hp.surjective
  let g := fun s ↦ q (f (lift s))
  have hg : g ∘ p = q ∘ f := by
    funext x
    obtain ⟨w, hw⟩ := orbit x (lift (p x)) (hl (p x)).symm
    change q (f (lift (p x))) = q (f x)
    rw [← hw, equiv, forget]
  refine ⟨g, ⟨hp.continuous_iff.mpr (by rw [hg]; exact hq.comp hf), hg⟩, ?_⟩
  rintro j ⟨_, hj⟩
  funext s
  obtain ⟨x, rfl⟩ := hp.surjective s
  exact congrFun (hj.trans hg.symm) x

/-- In Hausdorff charts, commutation with a sheet exchange extends from
the dense open locus to the points where sheets meet. -/
theorem exchange_on_dense_chart {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {U : Set X} (dense : Dense U) {f : X → Y} {σ : X → X} {τ : Y → Y}
    (hf : Continuous f) (hs : Continuous σ) (ht : Continuous τ)
    (agree : ∀ x ∈ U, f (σ x) = τ (f x)) : ∀ x, f (σ x) = τ (f x) :=
  congrFun (Continuous.ext_on dense (hf.comp hs) (ht.comp hf) agree)

end Coulomb

end
