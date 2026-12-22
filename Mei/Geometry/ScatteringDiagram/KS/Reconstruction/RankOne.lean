/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Geometry.ScatteringDiagram.KS.Reconstruction.RankOne.Basic

public import Mei.Geometry.ScatteringDiagram.KS.Reconstruction.Completion

/-!
# Rank-one reconstruction is a single labelled wall

For any positive grading indexed by `ℤ`, every wall of a bounded-degree arrangement is
`{0}`, and its reconstructed label is the projection of the original completed
group element. A wall occurs exactly when a nonzero allowed degree survives the
cutoff. For the standard nonnegative grading, reconstruction is therefore the single
wall at the origin carrying the original completed label: the wall occurs at every
positive cutoff, and at order zero there are no walls.

This applies in particular to the nonabelian graded Heisenberg algebra: the
geometry has one wall, but its labels need not commute. No abelian-ray hypothesis
is imposed. The construction is the specialization of Bridgeland's reconstruction
(*Scattering diagrams, Hall algebras and stability conditions*, §§3.2–3.4) already
formalized by `PositiveDegrees.reconstructOnDual`. Apply the finite rank-one label
formula at each cutoff.
-/

public section

open TauCeti (PositiveDegrees IsPositiveGrading)

noncomputable section

namespace TauCeti.PositiveDegrees

open Mei

variable {V R L : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : ℤ →+ V} (d : PositiveDegrees ℤ) (h : TauCeti.Toric.IsIntegralLattice i)
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  (ℒ : ℤ → Submodule R L) [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {k : ℕ}

/-- In rank one, the reconstructed wall carries the original completed label,
read through its cutoff projections.
This also applies when the positive monoid omits its primitive ray generator. -/
@[simp↓]
theorem reconstruct_label_int (g : d.completedBCHGroup ℒ)
    (P : (d.arrangementComplex h.continuousDual k).walls) :
    ((d.reconstructOnDual h ℒ g).diagram k).label P = TauCeti.CompletedGroup.projection k g := by
  rw [d.reconstruct_diagram]
  exact d.reconstructFinite_label_of_finrank_eq_one (KSSpace.continuousDual h) ℒ
    h.continuousDual.finrank_eq_one_intDual (TauCeti.CompletedGroup.projection k g) P

end TauCeti.PositiveDegrees
