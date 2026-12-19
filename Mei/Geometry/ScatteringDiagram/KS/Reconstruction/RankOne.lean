/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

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
formalized by `PositiveDegrees.reconstructOnDual`. The proof uses the uniqueness of
`PositiveDegrees.signFactorizationEquiv` in its uniform-sign form.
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
  have hP : (P : Set (V →L[ℝ] ℝ)) = {0} :=
    ((d.mem_arrangementComplex_walls_int_iff h).mp P.property).1
  have hzero : (0 : V →L[ℝ] ℝ) ∈ intrinsicInterior ℝ (P : Set (V →L[ℝ] ℝ)) := by
    simp [hP]
  rw [d.reconstruct_diagram]
  let a : d.truncatedGroup ℒ k := TauCeti.CompletedGroup.projection k g
  -- The tower projection has the concrete truncated BCH carrier; naming it
  -- fixes that identification before applying the finite reconstruction API.
  change (d.reconstructFinite (KSSpace.continuousDual h) ℒ a).label P = a
  rw [d.reconstructFinite_label (KSSpace.continuousDual h) ℒ a P hzero,
    KSSpace.signFactor_of_forall_sign_eq _ _ _ _ (t := .zero) (by intros; simp), ite_eq_left rfl]

end TauCeti.PositiveDegrees
