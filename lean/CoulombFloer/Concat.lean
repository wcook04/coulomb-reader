/-
Copyright (c) 2026 Will Cook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Cook
-/
module

public import CoulombFloer.Diagram
public import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Concatenation of taut diagrams away from the root divisor

The product of two weighted taut diagrams in the KLRW category at `ħ = 0`, which Theorem 7.1 of the
paper compares with counts of disks. At `ħ = 0` dots move freely along the strands, and the braid
relation holds for every three strands. The product is therefore the straightened concatenation,
multiplied by one factor for each bigon that is removed: `0` for two strands of equal label
(Figure 1(a)), and the right-hand side of Figure 1(b) or (c) for strands of adjacent labels and for
a red strand.

## Main definitions

* `Coulomb.NoRootBigon`: no bigon between strands of equal label is removed.
* `Coulomb.bigonPoly`: the product of the factors of Figure 1(b), (c).
* `Coulomb.stage2Coeff`: the coefficients of the product.
-/

@[expose] public noncomputable section

namespace Coulomb

variable {G : FramedQuiver}

/-- No bigon between two black strands of equal label is removed when the concatenation of `D` and
`E` is straightened. Otherwise the product is `0` at `ħ = 0`, by Figure 1(a). -/
def NoRootBigon (D E : Diag G) (c₁ c₂ c₃ : Config G) : Prop :=
  ∀ p q, p ≠ q → p.1 = q.1 → bigon D E c₁ c₂ c₃ p q = 0

/-- The product of the right-hand sides of Figure 1(b), (c) over all bigons, at `η = 1`. The
variable of `p` is a dot on the strand that starts at `p`. In Figure 1(b) the strand at the head of
the arrow has the sign `+`. The polynomial is homogeneous, and its degree is the number of bigons,
which is the power of `η`. -/
def bigonPoly (D E : Diag G) (c₁ c₂ c₃ : Config G) : MvPolynomial (Strand G) ℤ :=
  (∏ p : Strand G, ∏ r : G.Red,
    if G.redLab r = p.1 then MvPolynomial.X p ^ bigonRed D E c₁ c₂ c₃ p r else 1) *
  ∏ p : Strand G, ∏ q : Strand G,
    if G.arr q.1 p.1 then
      (MvPolynomial.X p - MvPolynomial.X q) ^ bigon D E c₁ c₂ c₃ p q else 1

open Classical in
/-- The coefficient of `D₁₃` in the product `D₂₃ ∘ D₁₂` in the KLRW category at `ħ = 0`, `η = 1`:
the case of Theorem 7.1. The weights of `D₂₃` are carried down to the lower ends of the
strands. -/
def stage2Coeff (c₁ c₂ c₃ : Config G) (D₁₂ D₂₃ D₁₃ : WDiag G) : ℤ :=
  if D₁₃.toDiag = D₁₂.toDiag.comp D₂₃.toDiag ∧
      NoRootBigon D₁₂.toDiag D₂₃.toDiag c₁ c₂ c₃ then
    (MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm fun p ↦ D₁₂.wt p + D₂₃.wt (D₁₂.toDiag.act p)) 1 *
      bigonPoly D₁₂.toDiag D₂₃.toDiag c₁ c₂ c₃).coeff (Finsupp.equivFunOnFinite.symm D₁₃.wt)
  else 0

end Coulomb

end
