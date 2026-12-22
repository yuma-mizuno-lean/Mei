/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mei.Algebra.Lie.UniversalEnveloping.CompletedLie

/-!
# Primitive elements of completed enveloping algebras

Transfer the primitive range criterion from the upstream inverse limit to
Mei’s filtration completion via the common finite projections.
-/

public section

open TauCeti.UniversalEnvelopingAlgebra (degreeFiltration)

open TauCeti (PositiveDegrees IsPositiveGrading)

namespace Mei.UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {N R L : Type*} [AddCommMonoid N] [CommRing R] [Algebra ℚ R]
  [LieRing L] [LieAlgebra R L] [DecidableEq N]
  (d : PositiveDegrees N) (ℒ : N → Submodule R L)
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]

local notation "F" => degreeFiltration ℒ d.degree
  (fun n hn => d.eq_bot_of_degree_nonpos ℒ n (le_of_lt hn))

/-- Over a commutative rational algebra, completed primitives are exactly the
canonical images of completed Lie elements. -/
theorem mem_range_completedLieToU_iff_isCompletedPrimitive (u : (F).completion) :
    u ∈ Set.range (completedLieToU d ℒ) ↔
      (F).IsCompletedPrimitive R
        (TauCeti.UniversalEnvelopingAlgebra.degreeFiltration_ideal_le_comap_comul_of_nonneg
          ℒ d.degree (fun n hn => d.eq_bot_of_degree_nonpos ℒ n hn.le)) u := by
  rw [mem_range_completedLieToU_iff,
    ← TauCeti.UniversalEnvelopingAlgebra.mem_range_completedLieToU_iff_isCompletedPrimitive,
    TauCeti.UniversalEnvelopingAlgebra.mem_range_completedLieToU_iff]

end Mei.UniversalEnvelopingAlgebra
