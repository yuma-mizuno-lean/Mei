/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

import all TauCeti.Geometry.ScatteringDiagram.DirectedWall.HalfSpace
public import Mei.Geometry.ScatteringDiagram.DirectedWall.Basic

/-!
# Cutting directed walls by half-spaces

Let `W` be a directed wall and `μ` an integral functional with real extension `ℓ`. If some
support point `x` of `W` satisfies `a < ℓ x`, the cut `W.support ∩ {a ≤ ℓ}` is again the support
of a directed wall with the normal, ray and label of `W` (`DirectedWall.cutHalfspace`). It is a
rational-normal polyhedron, and it spans the same affine subspace as `W.support`, because it
contains a strictly feasible point (`AffineMap.affineSpan_inter_le_eq`). For example, cutting a
full affine hyperplane gives a half-hyperplane, and in the plane a half-line.

Incomingness asks that the support be preserved by the geometric degree direction
`v = i(ρ w)`. A cut of an incoming wall is incoming exactly when `μ(ρ w) ≥ 0`
(`DirectedWall.incoming_cutHalfspace_iff`). The condition is necessary for every cut, of an
incoming wall or not: when `μ(ρ w) < 0`, the ray in direction `v` from a strictly feasible point
leaves the half-space (`TauCeti.DirectedWall.nonneg_of_incoming_cutHalfSpace`).
In particular, whether
the cut of an incoming wall is incoming does not depend on the offset `a`.

The directed walls and their incomingness follow Mandel, *Scattering diagrams, theta functions,
and refined tropical curve counts*, Definition 2.2 and Remark 2.3 (arXiv:1503.06183v5), with
affine supports.
-/

public section

open TauCeti (PositiveDegrees IsPositiveGrading)

open TauCeti (DirectedWallSpaces)

noncomputable section

open Set

namespace Mei.DirectedWall

variable {Γ Λ R L V : Type*} [AddCommGroup Γ] [AddCommGroup Λ]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L] [DecidableEq Γ]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L} {d : PositiveDegrees Γ}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {i : Λ →+ V} {h : TauCeti.Toric.IsIntegralLattice i}
  {H : DirectedWallSpaces ρ ℒ} (W : DirectedWall (d := d) h H)

/-- The wall `W` cut by the closed half-space `{x | a ≤ ℓ x}`, where `ℓ` is the real extension
of the integral functional `μ` and some support point lies strictly inside the half-space. The
normal, ray and label are those of `W`. -/
def cutHalfspace (μ : Λ →+ ℤ) (a : ℝ) (hμ : ∃ x ∈ W.support, a < h.realCharacter μ x) :
    DirectedWall (d := d) h H :=
  withLabelOver (W.toTauCeti.cutHalfSpace μ a hμ) W.label W.label_mem

variable (μ : Λ →+ ℤ) (a : ℝ) (hμ : ∃ x ∈ W.support, a < h.realCharacter μ x)

/-- Cutting keeps the normal. -/
@[simp]
theorem cutHalfspace_normal : (W.cutHalfspace μ a hμ).normal = W.normal := (rfl)

/-- Cutting keeps the supported ray. -/
@[simp]
theorem cutHalfspace_ray : (W.cutHalfspace μ a hμ).ray = W.ray := (rfl)

/-- The support of the cut wall is the intersection with the closed half-space. -/
@[simp]
theorem cutHalfspace_support :
    (W.cutHalfspace μ a hμ).support = W.support ∩ {x | a ≤ h.realCharacter μ x} := (rfl)

/-- Cutting keeps the label. -/
@[simp]
theorem cutHalfspace_label : (W.cutHalfspace μ a hμ).label = W.label := (rfl)

/-- A cut of an incoming wall is incoming exactly when the cutting functional is nonnegative on
the degree direction. The offset of the half-space plays no role. -/
theorem incoming_cutHalfspace_iff (hW : W.Incoming) :
    (W.cutHalfspace μ a hμ).Incoming ↔ 0 ≤ μ (ρ W.ray.generator) :=
  (W.cutHalfspace μ a hμ).incoming_iff.trans
    ((W.toTauCeti.cutHalfSpace μ a hμ).incoming_iff.symm.trans
      (W.toTauCeti.incoming_cutHalfSpace_iff μ a hμ
        (W.toTauCeti.incoming_iff.mpr (W.incoming_iff.mp hW))))

end Mei.DirectedWall
