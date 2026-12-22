/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mei.Geometry.ScatteringDiagram.WallSpace.Action

/-!
# Projection of geometric directions

A map of tangent monoids projects directed wall spaces by pulling back integral
normals. The degree monoid, Lie algebra and homogeneous pieces stay fixed. The
contracted-bracket law survives projection, even when the tangent map has a kernel.
Ray subalgebras and completed wall groups agree exactly with those for the pulled
back normal, so this comparison preserves the actual labels at every order.
Wall-annihilating coefficient actions also survive projection.

This construction supplies the algebraic comparison between principal cylinder
walls and their projected walls. We use `DirectedWallSpaces`, its supported-ray
sums and its completed wall groups; no new group or completion is constructed.
-/

public section

open TauCeti (SupportedRay)

open TauCeti (DirectedWallSpaces)

namespace TauCeti

open Mei

namespace DirectedWallSpaces

variable {Γ Λ Λ' R L : Type*} [AddCommGroup Γ]
  [AddCommMonoid Λ] [AddCommMonoid Λ']
  [CommRing R] [LieRing L] [LieAlgebra R L]
  {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L} {d : TauCeti.PositiveDegrees Γ}
  (H : DirectedWallSpaces ρ ℒ) (π : Λ →+ Λ')

variable [DecidableEq Γ] [GradedLieAlgebra ℒ] [TauCeti.IsPositiveGrading d ℒ]

/-- Finite ray logarithms agree under spatial projection. -/
@[simp]
theorem mapTangent_truncatedRayLieSubalgebra (w : SupportedRay d) (m : Λ' →+ ℤ) (k : ℕ) :
    (H.mapTangent π).truncatedRayLieSubalgebra w m k =
      H.truncatedRayLieSubalgebra w (m.comp π) k := by
  ext x
  simp

variable [Algebra ℚ R] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]

/-- Spatial projection preserves the completed wall group as an actual subgroup
of the same completed BCH group, with its original cutoff projections. -/
@[simp]
theorem mapTangent_wallGroupOver (w : SupportedRay d) (m : Λ' →+ ℤ) :
    (H.mapTangent π).wallGroupOver w m = H.wallGroupOver w (m.comp π) := by
  ext g
  simp only [mem_wallGroup, mapTangent_truncatedRayLieSubalgebra]

end DirectedWallSpaces
end TauCeti
