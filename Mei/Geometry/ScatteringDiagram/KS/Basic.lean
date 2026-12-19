/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mei.Geometry.ScatteringDiagram.KS.Space
public import Mei.Geometry.ScatteringDiagram.KS.Orthogonal
public import Mei.Geometry.ScatteringDiagram.Finite
public import Mei.Algebra.Lie.BCH.Completion
public import TauCeti.Geometry.ScatteringDiagram.KS.Basic

/-!
# Finite graded Kontsevich–Soibelman complexes

We forget the grading of Tau Ceti's `KSComplex` to obtain a finite wall diagram.
Lowering the cutoff relabels this diagram by the BCH transition map, hence
preserves consistency of its geometric path products.
-/

public section

open TauCeti (KSComplex orthogonalLieSubalgebra)

open TauCeti (KSSpace)

open TauCeti (FinitePolyhedralComplex)

open TauCeti (PositiveDegrees IsPositiveGrading)

noncomputable section

open Set Mei.Convex

open Mei

namespace TauCeti.KSComplex

variable {N V R L : Type*} [AddCommGroup N]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L] [DecidableEq N]
  {i : (N →+ ℤ) →+ V} {h : TauCeti.Toric.IsIntegralLattice i}
  {s : KSSpace h} {d : PositiveDegrees N} {ℒ : N → Submodule R L}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {C : FinitePolyhedralComplex h} {k l : ℕ} (D : KSComplex s d ℒ C k)

/-- Evaluation of the coorienting degree vanishes along the wall. -/
theorem evaluation_eq_zero (P : C.walls) (θ : V) (hθ : θ ∈ (P : Set V)) :
    s.evaluation θ (D.degree P) = 0 := by
  rw [← s.normal_apply]
  exact D.normal_eq_zero P θ hθ

/-- Express the KS label condition using scalar restriction of Lie subalgebras. -/
theorem labelSubgroup_eq_bchSubgroupOver (S : Set V) :
    s.labelSubgroup d ℒ S k =
      (orthogonalLieSubalgebra (d.truncatedGrading ℒ k) (s.evaluation '' S)).bchSubgroupOver := by
  ext g
  rw [KSSpace.mem_labelSubgroup_iff_log_mem, LieSubalgebra.mem_bchSubgroupOver]

/-- Each wall label belongs to the orthogonal BCH subgroup. -/
theorem label_mem_orthogonal (P : C.walls) :
    D.label P ∈ (orthogonalLieSubalgebra (d.truncatedGrading ℒ k)
      (s.evaluation '' (P : Set V))).bchSubgroupOver := by
  rw [← labelSubgroup_eq_bchSubgroupOver]
  exact D.label_mem P

/-- Forget the grading while retaining the actual complex, normals and group labels. -/
def toFiniteWallDiagram : FiniteWallDiagram C (d.truncatedGroup ℒ k) where
  normal P := s.normal (D.degree P)
  ker_normal := D.ker_normal
  label := D.label

/-- The underlying coorientation is evaluation at the chosen degree. -/
@[simp]
theorem toFiniteWallDiagram_normal (P : C.walls) :
    D.toFiniteWallDiagram.normal P = s.normal (D.degree P) := (rfl)

/-- Forgetting the grading preserves every label. -/
@[simp]
theorem toFiniteWallDiagram_label (P : C.walls) :
    D.toFiniteWallDiagram.label P = D.label P := (rfl)

/-- Forgetting the grading turns cutoff change into ordinary relabelling. -/
@[simp]
theorem toFiniteWallDiagram_truncate (D : KSComplex s d ℒ C l) (hkl : k ≤ l) :
    (D.truncate hkl).toFiniteWallDiagram =
      D.toFiniteWallDiagram.relabel (d.truncationMap ℒ hkl).bchGroupMap := by
  ext <;> simp [BCHGroup.truncationMap_eq_map, LieHom.bchGroupMap_eq_map]

/-- Cutoff projections preserve consistency of the actual geometric path products. -/
theorem consistent_truncate (D : KSComplex s d ℒ C l) (hkl : k ≤ l)
    (hD : D.toFiniteWallDiagram.Consistent) :
    (D.truncate hkl).toFiniteWallDiagram.Consistent := by
  rw [toFiniteWallDiagram_truncate]
  exact hD.relabel _

/-- Every KS wall normal is positive at the degree point. -/
theorem toFiniteWallDiagram_normal_degreePoint_pos (P : C.walls) :
    0 < D.toFiniteWallDiagram.normal P (s.degreePoint d) :=
  D.normal_degreePoint_pos P

end TauCeti.KSComplex
