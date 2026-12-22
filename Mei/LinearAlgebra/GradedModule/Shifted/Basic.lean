/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.PositiveDegrees.Shifted
public import Mei.Algebra.PositiveDegrees.Grading
public import Mei.LinearAlgebra.ModuleFiltration.Completion

/-!
# Shifted filtrations as module filtrations

Tau Ceti supplies the shifted support, its grading and its filtration.
Bundle the filtration for Mei's coefficient actions and their completions.
-/

public section

namespace Mei

export TauCeti
  (shiftedSubmodule shiftedSubmodule_def le_shiftedSubmodule shiftedInclusion
   coe_shiftedInclusion shiftedGrading shiftedGrading_def mem_shiftedGrading
   shiftedSubmodule_le_of_sub_mem shiftedSupportInclusion coe_shiftedSupportInclusion
   mem_shiftedSubmodule_iff shiftedSubmodule_isHomogeneous coe_decompose_shiftedGrading
   shiftedGrading_eq_bot)

end Mei

namespace TauCeti.PositiveDegrees

variable {R M Γ : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommGroup Γ] (d : PositiveDegrees Γ) (ℳ : Γ → Submodule R M) (p : Γ)

/-- The shifted filtration bundled with its order and normalization laws. -/
@[expose]
noncomputable def shiftedFiltrationM :
    Mei.ModuleFiltration R (shiftedSubmodule ℳ d.monoid p) where
  submodule := d.shiftedFiltration ℳ p
  antitone := d.shiftedFiltration_antitone ℳ p
  zero_eq_top := d.shiftedFiltration_zero ℳ p

/-- Each relative filtration term restricts the corresponding ambient degree tail. -/
theorem shiftedFiltration_submodule (k : ℕ) :
    (d.shiftedFiltrationM ℳ p).submodule k =
      (TauCeti.DirectSum.degreeTail ℳ (fun q => d.degree (q - p)) k).comap
        (shiftedSubmodule ℳ d.monoid p).subtype :=
  d.shiftedFiltration_def ℳ p k

variable [DecidableEq Γ] [DirectSum.Decomposition ℳ]

/-- Rewrite membership through the bundled filtration. -/
theorem mem_shiftedFiltrationM_iff {k : ℕ} {x : shiftedSubmodule ℳ d.monoid p} :
    x ∈ (d.shiftedFiltrationM ℳ p).submodule k ↔
      ∀ q, d.degree (q - p) < k → (_root_.DirectSum.decompose ℳ (x : M) q : M) = 0 :=
  d.mem_shiftedFiltration_iff ℳ p

/-- Identify the submodule used by the bundled quotient at each cutoff. -/
theorem shiftedFiltrationM_succ (k : ℕ) :
    (d.shiftedFiltrationM ℳ p).submodule (k + 1) =
      d.degreeSubmodule (shiftedGrading ℳ d.monoid p) k :=
  d.shiftedFiltration_succ ℳ p k

end TauCeti.PositiveDegrees

namespace TauCeti.PositiveDegrees

open Mei

variable {R M Γ : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup Γ] (d : TauCeti.PositiveDegrees Γ) (ℳ : Γ → Submodule R M) (p : Γ)

/-- The completed module supported on `p + P`, with completion taken in relative degree. -/
abbrev ShiftedCompletion : Type _ := (d.shiftedFiltrationM ℳ p).completion

end TauCeti.PositiveDegrees
