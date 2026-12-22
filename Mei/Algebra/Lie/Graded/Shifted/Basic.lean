/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.Lie.Graded.Shifted.Basic
public import Mei.LinearAlgebra.GradedModule.Shifted.Basic
public import Mei.Algebra.Lie.Filtered.Action

/-!
# Positive Lie actions on shifted coefficient modules

A positively graded Lie algebra preserves the module supported in any translate
`p + P` of its positive monoid. On this module, the action raises relative degree:
a Lie element above cutoff `a` sends coefficients of order `b` to order
`a + b + 1`. Thus the existing filtered Lie representations and their
characteristic-zero exponential actions apply to shifted coefficients.

The relative filtration is `PositiveDegrees.shiftedFiltrationM`; its presentation
on a `LieSubmodule` retains Mathlib's restricted Lie action. The construction uses
`SetLike.GradedBracket.bracket_mem` and the homogeneous decomposition, with no
positivity requirement on the ambient coefficient grading.
-/

public section

open TauCeti (PositiveDegrees IsPositiveGrading)

noncomputable section

namespace TauCeti.PositiveDegrees

open Mei

variable {Γ R L M : Type*} [CommRing R]
  [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M]
  [LieRingModule L M] [DecidableEq Γ]

variable [AddCommGroup Γ]
  (d : PositiveDegrees Γ) (ℒ : Γ → Submodule R L) (ℳ : Γ → Submodule R M)
  [hℒ : DirectSum.Decomposition ℒ] [hpos : IsPositiveGrading d ℒ]
  [hbr : SetLike.GradedBracket ℒ ℳ] (p : Γ) [DirectSum.Decomposition ℳ]

include hℒ hpos hbr

/-- The relative filtration on the shifted Lie module. Its carrier remembers the
restricted action, so filtered-action instances can be inferred. -/
abbrev shiftedLieFiltrationM : ModuleFiltration R (d.shiftedLieSubmodule ℒ ℳ p) :=
  d.shiftedFiltrationM ℳ p

instance shiftedLieFiltrationM_isFiltrationRaising :
    IsFiltrationRaising d ℒ (d.shiftedLieFiltrationM ℒ ℳ p).submodule :=
  d.shiftedLieFiltration_isFiltrationRaising ℒ ℳ p

end TauCeti.PositiveDegrees
