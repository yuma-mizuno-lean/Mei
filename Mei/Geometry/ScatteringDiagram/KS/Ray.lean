/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude, Codex
-/
module

public import Mei.Geometry.ScatteringDiagram.KS.Basic
public import Mei.Algebra.Lie.BCH.Ray.Basic
public import TauCeti.Geometry.ScatteringDiagram.KS.Ray

/-! # Supported-ray membership for scalar-restricted BCH subgroups -/

public section

open TauCeti (KSComplex orthogonalLieSubalgebra orthogonalLieSubalgebra_def
  le_orthogonalLieSubalgebra)

open TauCeti (KSSpace)

open TauCeti (FinitePolyhedralComplex)

open TauCeti (PositiveDegrees IsPositiveGrading SupportedRay)

/-- A free lattice has unique division by positive integers. -/
theorem Mei.hasUniqueDiv_of_free {N : Type*} [AddCommGroup N] [Module.Free ℤ N] :
    HasUniqueDiv N := .of_isTorsionFree ℤ N

open Mei

namespace TauCeti.KSComplex

variable {N V R L : Type*} [AddCommGroup N]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L] [DecidableEq N]
  {i : (N →+ ℤ) →+ V} {h : TauCeti.Toric.IsIntegralLattice i}
  {s : KSSpace h} {d : PositiveDegrees N} {ℒ : N → Submodule R L}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {C : FinitePolyhedralComplex h} {k : ℕ} (D : KSComplex s d ℒ C k)

/-- The label group of a wall is the finite supported-ray group of its coorienting degree. -/
theorem bchSubgroup_orthogonalLieSubalgebra_eq [Module.Free ℤ N] (P : C.walls)
    {w : SupportedRay d} (hw : (D.degree P).val ∈ w.rayDegrees) :
    (orthogonalLieSubalgebra (d.truncatedGrading ℒ k) (s.evaluation '' (P : Set
      V))).bchSubgroupOver =
      (TauCeti.rayLieSubalgebra (d.truncatedGrading ℒ k) w).bchSubgroupOver := by
  let : HasUniqueDiv N := Mei.hasUniqueDiv_of_free
  rw [D.orthogonalLieSubalgebra_eq_rayLieSubalgebra _ P hw]

/-- Every wall label lies in the finite supported-ray group of its coorienting degree. -/
theorem label_mem_bchSubgroup_rayLieSubalgebra [Module.Free ℤ N] (P : C.walls)
    {w : SupportedRay d} (hw : (D.degree P).val ∈ w.rayDegrees) :
    D.label P ∈ (TauCeti.rayLieSubalgebra (d.truncatedGrading ℒ k) w).bchSubgroupOver :=
  D.bchSubgroup_orthogonalLieSubalgebra_eq P hw ▸ D.label_mem_orthogonal P

end TauCeti.KSComplex
