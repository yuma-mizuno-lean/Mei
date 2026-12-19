/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Geometry.ScatteringDiagram.KS.Reconstruction.Equiv
import all TauCeti.Geometry.ScatteringDiagram.KS.Reconstruction.Completion
public import Mei.Geometry.ScatteringDiagram.KS.Arrangement
public import Mei.Geometry.ScatteringDiagram.KS.Completion
public import Mei.Geometry.ScatteringDiagram.KS.Chamber
public import Mei.Algebra.PositiveDegrees.Chamber

/-!
# Completed middle-factor reconstruction

The finite middle-factor reconstructions of the projections of a completed BCH
element form a compatible consistent completed diagram. Transport from any allowed
point in the positive chamber to any allowed point in the negative chamber recovers
the original group element, without finite generation of the positive monoid.
This is the reconstruction of Tom Bridgeland,
*Scattering diagrams, Hall algebras and stability conditions*, §3.4,
[arXiv:1603.00416](https://arxiv.org/abs/1603.00416).
-/

public section

open TauCeti (CommonWallComplement)

open TauCeti (KSSpace)

open TauCeti (PositiveDegrees IsPositiveGrading)

noncomputable section

namespace TauCeti.PositiveDegrees

open Mei

open Set Mei.Convex TauCeti.BCHGroup

variable {N V R L : Type*} [AddCommGroup N]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} (d : PositiveDegrees N) (h : TauCeti.Toric.IsIntegralLattice i)
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L] [DecidableEq N]
  (ℒ : N → Submodule R L) [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {k : ℕ}

/-- The completed KS diagram reconstructed from a completed BCH group element. -/
def reconstructOnDual (g : d.completedBCHGroup ℒ) :
    Mei.CompletedDiagram (KSSpace.continuousDual h) d ℒ
      (fun k => d.arrangementComplex h.continuousDual k) where
  diagram k := d.reconstructFinite (KSSpace.continuousDual h) ℒ
        (TauCeti.CompletedGroup.projection k g)
  compatible := by
    intro k x y x' y' p q hv
    rw [TauCeti.KSComplex.toFiniteWallDiagram_pathProduct,
      TauCeti.KSComplex.toFiniteWallDiagram_pathProduct, LieHom.bchGroupMap_eq_map]
    have he := (d.reconstruct (KSSpace.continuousDual h) ℒ g).compatible k p q hv
    erw [TauCeti.KSComplex.pathProduct_truncate, TauCeti.BCHGroup.truncationMap_eq_map] at he
    exact he

/-- Bundling the indexed reconstruction gives the upstream completed diagram. -/
@[simp]
theorem toTauCeti_reconstructOnDual (g : d.completedBCHGroup ℒ) :
    (d.reconstructOnDual h ℒ g).toTauCeti = d.reconstruct (KSSpace.continuousDual h) ℒ g := by
  rfl

/-- At each order, completed reconstruction is the existing finite reconstruction
of the projected group element. -/
@[simp]
theorem reconstruct_diagram (g : d.completedBCHGroup ℒ) (k : ℕ) :
    (d.reconstructOnDual h ℒ g).diagram k =
      d.reconstructFinite (KSSpace.continuousDual h) ℒ
        (TauCeti.CompletedGroup.projection k g) := (rfl)

/-- The reconstructed completed diagram is consistent at every finite order. -/
theorem consistent_reconstruct (g : d.completedBCHGroup ℒ) :
    (d.reconstructOnDual h ℒ g).Consistent := by
  rw [Mei.CompletedDiagram.consistent_iff]
  intro k
  rw [reconstruct_diagram]
  rw [TauCeti.KSComplex.consistent_toFiniteWallDiagram_iff]
  exact d.isConsistent_reconstructFinite (KSSpace.continuousDual h) ℒ
    (TauCeti.CompletedGroup.projection k g)

/-- Transport from any positive chamber point to any negative chamber point
in the reconstructed diagram is its original completed BCH group element.
Finite generation of the positive monoid is not needed. -/
theorem transport_reconstruct_of_mem_chambers (g : d.completedBCHGroup ℒ)
    (x y : Mei.CompletedDiagram.Point (fun k => d.arrangementComplex h.continuousDual k))
    (hx : x.val ∈ d.monoid.positiveChamber i)
    (hy : y.val ∈ d.monoid.negativeChamber i) :
    (d.reconstructOnDual h ℒ g).transport (d.consistent_reconstruct h ℒ g) x y = g := by
  apply d.transport_reconstruct_of_pos_of_neg (KSSpace.continuousDual h) ℒ g (x := x) (y := y)
  · simpa only [KSSpace.continuousDual_evaluation] using
      (AddSubmonoid.mem_positiveChamber d.monoid i).mp hx
  · simpa only [KSSpace.continuousDual_evaluation] using
      (AddSubmonoid.mem_negativeChamber d.monoid i).mp hy

/-- Positive-to-negative degree transport in the reconstructed diagram recovers
its original completed BCH group element. -/
theorem transport_reconstructOnDual (g : d.completedBCHGroup ℒ) :
    (d.reconstructOnDual h ℒ g).transport (d.consistent_reconstruct h ℒ g)
      (d.reconstructOnDual h ℒ g).degreePoint (d.reconstructOnDual h ℒ g).negDegreePoint = g := by
  exact d.transport_reconstruct (KSSpace.continuousDual h) ℒ g

/-- Distinct completed BCH elements reconstruct to distinct completed diagrams. -/
theorem reconstruct_injective : Function.Injective (d.reconstructOnDual h ℒ) := by
  intro g g' he
  have he' :
      (⟨d.reconstructOnDual h ℒ g, d.consistent_reconstruct h ℒ g⟩ :
        {D : Mei.CompletedDiagram (KSSpace.continuousDual h) d ℒ
          (fun k => d.arrangementComplex h.continuousDual k) // D.Consistent}) =
      ⟨d.reconstructOnDual h ℒ g', d.consistent_reconstruct h ℒ g'⟩ := Subtype.ext he
  -- Package each diagram with consistency so transport rewrites dependently.
  have ht := congrArg
    (fun D => D.val.transport D.property D.val.degreePoint D.val.negDegreePoint) he'
  change (d.reconstructOnDual h ℒ g).transport (d.consistent_reconstruct h ℒ g)
      (d.reconstructOnDual h ℒ g).degreePoint (d.reconstructOnDual h ℒ g).negDegreePoint =
    (d.reconstructOnDual h ℒ g').transport (d.consistent_reconstruct h ℒ g')
      (d.reconstructOnDual h ℒ g').degreePoint (d.reconstructOnDual h ℒ g').negDegreePoint at ht
  rwa [d.transport_reconstructOnDual h ℒ g, d.transport_reconstructOnDual h ℒ g'] at ht

end TauCeti.PositiveDegrees
