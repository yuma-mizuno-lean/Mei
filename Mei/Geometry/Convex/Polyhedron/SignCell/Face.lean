/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.Convex.Polyhedron.SignCell.Face
public import Mei.Geometry.Convex.Polyhedron.Face

/-!
# Faces of affine arrangements

Every nonempty convex extreme subset of a weak cell of a finite affine
arrangement is the closure of a realized strict zero-specialization. Thus the
finite family of closures of realized sign cells is closed under nonempty
convex extreme subsets. These are statements about continuous real affine rows;
no rationality assumption or bundled polyhedral-complex structure is introduced.
-/

public section

open TauCeti (SignSpecializes)
open TauCeti.Convex (closure_signCell isConvexPolyhedron_of_mem_realizedSignCellClosures
  isExtreme_inter_of_mem_realizedSignCellClosures realizedSignCellClosures signCell weakSignCell)

namespace IsExtreme


variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [ContinuousAdd V] [ContinuousSMul ℝ V] [Finite ι]

/-- Every nonempty convex extreme subset of a weak arrangement cell is the
closure of a realized strict cell obtained by zero specialization. -/
theorem exists_zeroSpecialization_signCell {g : ι → (V →ᴬ[ℝ] ℝ)}
    {σ : ι → SignType} {F : Set V} (hF : IsExtreme ℝ (weakSignCell g σ) F)
    (hconv : Convex ℝ F) (hne : F.Nonempty) :
    ∃ τ : ι → SignType, SignSpecializes τ σ ∧ (signCell g τ).Nonempty ∧
      F = closure (signCell g τ) := by
  obtain ⟨τ, hτσ, hτ, hF⟩ := hF.exists_zeroSpecialization_weakSignCell hconv hne
  exact ⟨τ, hτσ, hτ, hF.trans (closure_signCell hτ).symm⟩

end IsExtreme

namespace Mei.Convex

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [ContinuousAdd V] [ContinuousSMul ℝ V]

/-- Every nonempty intersection of two members of the finite realized closure
family is again a member of the same family. -/
theorem inter_mem_realizedSignCellClosures [Finite ι]
    {g : ι → (V →ᴬ[ℝ] ℝ)} {P Q : Set V}
    (hP : P ∈ realizedSignCellClosures g) (hQ : Q ∈ realizedSignCellClosures g)
    (hne : (P ∩ Q).Nonempty) : P ∩ Q ∈ realizedSignCellClosures g :=
  (isExtreme_inter_of_mem_realizedSignCellClosures hP hQ).mem_realizedSignCellClosures hP
    ((isConvexPolyhedron_of_mem_realizedSignCellClosures hP).convex.inter
      (isConvexPolyhedron_of_mem_realizedSignCellClosures hQ).convex) hne

end Mei.Convex
