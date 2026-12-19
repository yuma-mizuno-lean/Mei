/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mei.Algebra.Lie.BCH.Sign.Basic

public import TauCeti.Algebra.Lie.Graded.Sign.Refinement

/-!
# Recovering the middle sign factor from the positive factors
-/

public section

namespace TauCeti.PositiveDegrees

variable {N R L A : Type*} [AddCommMonoid N] [CommRing R] [Algebra ℚ R]
  [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [DecidableEq N] [AddCommGroup A] [LinearOrder A] [IsOrderedAddMonoid A]
  (d : PositiveDegrees N) (ℒ : N → Submodule R L) [GradedLieAlgebra ℒ]
  [IsPositiveGrading d ℒ] (θ φ : N →+ A) (k : ℕ)

/-- The positive factors give the same wall label, with the inverse on the
negative-side factor. No commutativity of the sign subgroups is required. -/
theorem signFactorizationEquiv_pos_inv_mul_eq_middle (ψ : N →+ A)
    (hpos : ∀ n ∈ d.cutoff k \ {0}, SignType.sign (φ n) =
      if θ n = 0 then .pos else SignType.sign (θ n))
    (hneg : ∀ n ∈ d.cutoff k \ {0}, SignType.sign (ψ n) =
      if θ n = 0 then .neg else SignType.sign (θ n))
    (g : d.truncatedGroup ℒ k) :
    ((signFactorizationEquiv d ℒ ψ k).symm g .pos : d.truncatedGroup ℒ k)⁻¹ *
        ((signFactorizationEquiv d ℒ φ k).symm g .pos : d.truncatedGroup ℒ k) =
      ((signFactorizationEquiv d ℒ θ k).symm g .zero : d.truncatedGroup ℒ k) := by
  rw [d.signFactorizationEquiv_symm_of_neg_refinement ℒ g hneg .pos,
    d.signFactorizationEquiv_symm_of_pos_refinement ℒ g hpos .pos]
  exact inv_mul_cancel_left _ _

end TauCeti.PositiveDegrees
