/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

import all TauCeti.Geometry.ScatteringDiagram.DirectedWall.Cylinder
public import Mei.Geometry.ScatteringDiagram.DirectedWall.Basic
public import Mei.Geometry.ScatteringDiagram.WallSpace.Projection
public import Mei.Geometry.Affine.Span

/-!
# Cylinder lifts of directed walls

A wall for projected geometric directions lifts to a wall on the product space:
its support acquires an unrestricted second factor and its normal pulls back
along the first projection. The degree ray, completed label and cutoff orders
are retained. Incomingness and outgoingness are equivalent before and after
lifting, even when the projected degree direction vanishes.

This is the geometric cylinder construction used in the principal realization of
Gross–Hacking–Keel–Kontsevich, *Canonical bases for cluster algebras*, §1 and
Appendix B, arXiv:1411.1394v2. We use `DirectedWallSpaces.mapTangent` for labels,
`RationalAffinePolyhedron.preimage` for supports and
`TauCeti.Toric.IsIntegralLattice.realCharacter_comp` for normals.
-/

public section


open TauCeti (PositiveDegrees IsPositiveGrading)

open TauCeti (DirectedWallSpaces)

noncomputable section

open Set

namespace Mei.DirectedWall

variable {Γ Λ K R L V E : Type*} [AddCommGroup Γ] [AddCommGroup Λ] [AddCommGroup K]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L] [DecidableEq Γ]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ρ : Γ →+ Λ × K} {ℒ : Γ → Submodule R L} {d : PositiveDegrees Γ}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {i : Λ →+ V} {j : K →+ E} {h : TauCeti.Toric.IsIntegralLattice i}
  {H : DirectedWallSpaces ρ ℒ}
  (W : DirectedWall (d := d) h (H.mapTangent (AddMonoidHom.fst Λ K)))
  (h' : TauCeti.Toric.IsIntegralLattice j)

/-- Lift a projected wall to the cylinder over its support, using the original
wall spaces on the product tangent lattice. -/
def cylinder : DirectedWall (d := d) (h.prod h') H :=
  withLabelOver (W.toTauCeti.cylinder h') W.label
    ((H.mapTangent_wallGroupOver (AddMonoidHom.fst Λ K) W.ray W.normal) ▸ W.label_mem)

@[simp]
theorem cylinder_normal : (W.cylinder h').normal = W.normal.comp (AddMonoidHom.fst Λ K) :=
  (rfl)

@[simp]
theorem cylinder_ray : (W.cylinder h').ray = W.ray := (rfl)

@[simp]
theorem cylinder_support : (W.cylinder h').support = W.support ×ˢ (univ : Set E) := (rfl)

@[simp]
theorem cylinder_label : (W.cylinder h').label = W.label := (rfl)

/-- The real cylinder normal is the original real normal composed with projection. -/
theorem realCharacter_cylinder_normal :
    (h.prod h').realCharacter (W.cylinder h').normal =
      (h.realCharacter W.normal).comp (LinearMap.fst ℝ V E) := by
  rw [cylinder_normal]
  exact (h.prod h').realCharacter_comp h (AddMonoidHom.fst Λ K)
    (LinearMap.fst ℝ V E) (fun _ => rfl) W.normal

/-- Projection of the lifted spatial velocity is the original velocity. -/
@[simp]
theorem fst_cylinder_direction : (W.cylinder h').direction.1 = W.direction := by
  simp [direction_def]

/-- Cylinder lifting preserves and reflects incomingness, including zero
projected directions. The unrestricted coordinate creates no recession condition. -/
@[simp]
theorem cylinder_incoming_iff : (W.cylinder h').Incoming ↔ W.Incoming := by
  rw [incoming_iff, incoming_iff]
  exact (W.toTauCeti.cylinder h').incoming_iff.symm.trans
    ((W.toTauCeti.incoming_cylinder_iff h').trans W.toTauCeti.incoming_iff)

/-- Cylinder lifting also preserves and reflects outgoingness. -/
@[simp]
theorem cylinder_outgoing_iff : (W.cylinder h').Outgoing ↔ W.Outgoing := by
  rw [outgoing_iff, outgoing_iff]
  rw [mem_recessionCone, mem_recessionCone, ← incoming_iff, ← incoming_iff]
  exact not_congr (W.cylinder_incoming_iff h')

end Mei.DirectedWall
