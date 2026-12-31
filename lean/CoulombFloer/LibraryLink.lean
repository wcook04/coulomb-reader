/-
Copyright (c) 2026 Will Cook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Cook
-/
module

public import CoulombFloer.LibraryCoordinates
public import CoulombFloer.LibraryTarget

/-!
# The link to the library FormalCommons/symplectic-geometry

This file collects the statements that connect the development with the library
FormalCommons/symplectic-geometry and with Tau Ceti, on which the library rests.

* `LibraryLagrangians`: the lift of a wrapped version of `T_c` to the logarithmic coordinates is a
  Lagrangian embedding for the product Kähler form, and its image satisfies the predicate
  `IsInjectiveLagrangianImmersionRange` of the library.
* `LibraryDisks`, `LibraryCoordinates`: the disks of Theorem 3.11 are pseudoholomorphic for the
  constant complex structures, and by the lemma `Tames.eval₂_mpullback_nonneg` of the library the
  pull-back of the product Kähler form along them is nonnegative.
* `LibraryTarget`: the target of the embedding of Theorem 1.7 may be the homotopy category of an
  `A∞` category in the sense of Tau Ceti.
-/
