/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.Lie.Graded.Orthogonal
public import Mei.Algebra.Lie.Graded.Truncation.Transition
public import Mei.Algebra.Lie.BCH.Subgroup
public import Mathlib.Basic.Real.Basic

/-!
# Lie algebras orthogonal to dual supports

For a subset `σ` of the real dual of the grading monoid, `orthogonalLieSubalgebra`
is the sum of the homogeneous pieces whose degrees vanish on all of `σ`.
For a positive grading, the degree-zero piece already vanishes, so this is precisely
`g(σ) = ⨁_{n ∈ N⁺, σ ⊆ n⊥} g_n`. In any other model of the real dual, apply the
construction to the evaluation image of the support.

This module adds functoriality under degree-preserving Lie maps and the BCH
transition formula for arbitrary real dual supports.
-/

public section

open TauCeti (orthogonalLieSubalgebra orthogonalLieSubalgebra_def
  le_orthogonalLieSubalgebra)

open TauCeti (PositiveDegrees IsPositiveGrading)

namespace Mei

variable {N R L : Type*} [AddCommMonoid N] [CommRing R]
  [LieRing L] [LieAlgebra R L]

section General

variable (ℒ : N → Submodule R L) [SetLike.GradedBracket ℒ ℒ]

/-- A Lie homomorphism preserving homogeneous degrees preserves orthogonality
to any dual support. Surjectivity on homogeneous pieces is not required. -/
theorem map_orthogonalLieSubalgebra_le {L' : Type*} [LieRing L'] [LieAlgebra R L']
    (ℳ : N → Submodule R L') [SetLike.GradedBracket ℳ ℳ]
    (f : L →ₗ⁅R⁆ L') (hf : ∀ n, ∀ x ∈ ℒ n, f x ∈ ℳ n)
    (σ : Set (N →+ ℝ)) :
    (orthogonalLieSubalgebra ℒ σ).map f ≤ orthogonalLieSubalgebra ℳ σ := by
  rw [LieSubalgebra.map_le_iff_le_comap, orthogonalLieSubalgebra_def]
  apply (TauCeti.supportedLieSubalgebra_le_iff ℒ _ _).mpr
  intro n hn x hx
  apply le_orthogonalLieSubalgebra ℳ _ (hf n x hx)
  simpa only [AddSubsemigroup.mem_iInf, AddSubmonoid.mem_toSubsemigroup,
    AddMonoidHom.mem_mker] using hn

variable [DecidableEq N] [DirectSum.Decomposition ℒ]

/-- Every degree has sign zero at the zero functional. -/
@[simp]
theorem signSubalgebra_zero_zero :
    TauCeti.signSubalgebra ℒ (0 : N →+ ℝ) 0 = ⊤ :=
  TauCeti.signSubalgebra_eq_top_of_sign_eq ℒ _ _ (by simp)

/-- The zero point imposes no condition on degrees. -/
theorem orthogonalLieSubalgebra_singleton_zero :
    orthogonalLieSubalgebra ℒ ({0} : Set (N →+ ℝ)) = ⊤ := by
  simp

end General

variable (ℒ : N → Submodule R L) [DecidableEq N] [GradedLieAlgebra ℒ]
  (d : PositiveDegrees N) [IsPositiveGrading d ℒ]

variable [Algebra ℚ R] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]

/-- The finite orthogonal BCH subgroups map onto one another under truncation. -/
theorem map_bchSubgroup_orthogonalLieSubalgebra (σ : Set (N →+ ℝ))
    {k l : ℕ} (h : k ≤ l) :
    ((orthogonalLieSubalgebra (d.truncatedGrading ℒ l) σ).bchSubgroupOver).map
        (d.truncationMap ℒ h).bchGroupMap =
      (orthogonalLieSubalgebra (d.truncatedGrading ℒ k) σ).bchSubgroupOver := by
  rw [← LieSubalgebra.bchSubgroup_map, d.map_truncationMap_orthogonalLieSubalgebra ℒ σ h]

end Mei
