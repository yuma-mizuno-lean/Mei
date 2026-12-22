/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mei.Geometry.ScatteringDiagram.DirectedWall.Basic
import all TauCeti.Geometry.ScatteringDiagram.DirectedWall.Basic

/-!
# Walls supported on full hyperplanes

A nonzero integral normal `m`, a real offset `c`, a tangent supported ray and a label in its
wall group determine an incoming wall on the entire affine hyperplane `{x | ℓ x = c}`, where
`ℓ` is the real extension of `m` (`DirectedWall.ofAffineHyperplane`). The offset zero gives the
walls on the kernel of the real normal. These walls provide full-hyperplane inputs, in particular
the coefficient probe wall and the cylinders over the affine incoming lines of rank-two
polynomial inputs. The geometry comes from Tau Ceti's `DirectedWall.ofAffineHyperplane`.
The original label is retained over the coefficient ring.
-/

public section

open TauCeti (PositiveDegrees IsPositiveGrading SupportedRay)

open TauCeti (DirectedWallSpaces)
noncomputable section

namespace Mei.DirectedWall

variable {Γ Λ R L V : Type*} [AddCommGroup Γ] [AddCommGroup Λ]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L] [DecidableEq Γ]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L} {d : PositiveDegrees Γ}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {i : Λ →+ V} (h : TauCeti.Toric.IsIntegralLattice i)
  (H : DirectedWallSpaces ρ ℒ)

/-- The full affine hyperplane `{x | ℓ x = c}`, `ℓ` the real extension of the integral normal,
with a specified tangent ray and wall-group label. The offset `c` is an arbitrary real number. -/
def ofAffineHyperplane (m : Λ →+ ℤ) (hm : m ≠ 0) (c : ℝ) (w : SupportedRay d)
    (hw : m (ρ w.generator) = 0) (g : H.wallGroupOver w m) : DirectedWall (d := d) h H :=
  withLabelOver (TauCeti.DirectedWall.ofAffineHyperplane h H m hm c w hw
    ⟨_, (H.mem_wallGroupOver_iff _ _ _).mp g.property⟩) g g.property

/-- The normal of an affine hyperplane wall is the given integral normal. -/
@[simp]
theorem ofAffineHyperplane_normal (m : Λ →+ ℤ) (hm : m ≠ 0) (c : ℝ) (w : SupportedRay d)
    (hw : m (ρ w.generator) = 0) (g : H.wallGroupOver w m) :
    (ofAffineHyperplane h H m hm c w hw g).normal = m := (rfl)

/-- The ray of an affine hyperplane wall is the given supported ray. -/
@[simp]
theorem ofAffineHyperplane_ray (m : Λ →+ ℤ) (hm : m ≠ 0) (c : ℝ) (w : SupportedRay d)
    (hw : m (ρ w.generator) = 0) (g : H.wallGroupOver w m) :
    (ofAffineHyperplane h H m hm c w hw g).ray = w := (rfl)

/-- The support of an affine hyperplane wall is the level set `{ℓ = c}`. -/
@[simp]
theorem ofAffineHyperplane_support (m : Λ →+ ℤ) (hm : m ≠ 0) (c : ℝ) (w : SupportedRay d)
    (hw : m (ρ w.generator) = 0) (g : H.wallGroupOver w m) :
    (ofAffineHyperplane h H m hm c w hw g).support = {x | h.realCharacter m x = c} := (rfl)

/-- The label of an affine hyperplane wall is the given wall-group label. -/
@[simp]
theorem ofAffineHyperplane_label (m : Λ →+ ℤ) (hm : m ≠ 0) (c : ℝ) (w : SupportedRay d)
    (hw : m (ρ w.generator) = 0) (g : H.wallGroupOver w m) :
    (ofAffineHyperplane h H m hm c w hw g).label = g := (rfl)

/-- Full affine hyperplanes are incoming: their support is preserved by every tangent
translation, including zero spatial directions. -/
@[simp]
theorem ofAffineHyperplane_incoming (m : Λ →+ ℤ) (hm : m ≠ 0) (c : ℝ) (w : SupportedRay d)
    (hw : m (ρ w.generator) = 0) (g : H.wallGroupOver w m) :
    (ofAffineHyperplane h H m hm c w hw g).Incoming := by
  apply (incoming_iff _).mpr
  exact (TauCeti.DirectedWall.incoming_iff _).mp
    (TauCeti.DirectedWall.incoming_ofAffineHyperplane (h := h) (H := H) m hm c w hw
      ⟨_, (H.mem_wallGroupOver_iff _ _ _).mp g.property⟩)

end Mei.DirectedWall
