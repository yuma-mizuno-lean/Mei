/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mei.Geometry.ScatteringDiagram.KS.Ray
public import TauCeti.Geometry.ScatteringDiagram.KS.Map

/-!
# Coefficient maps of finite KS complexes

A degree-preserving Lie homomorphism maps the labels of a KS complex while
retaining its conical geometry and coorientations. Orthogonal label subgroups
are preserved without injectivity or surjectivity assumptions. The construction
respects identity, composition, cutoff projection and geometric path products,
and sends consistent complexes to consistent complexes.

This uses `GradedLieHom.truncatedMap`, `orthogonalLieSubalgebra`, and the
relabelling API of `FiniteWallDiagram`. It is the coefficient-change construction
for finite conical scattering diagrams; no faithful coefficient action is needed.
-/

public section

open TauCeti (KSComplex)

open TauCeti (KSSpace)

open TauCeti (FinitePolyhedralComplex)

open TauCeti (WallComplement AdmissiblePLPath GradedLieHom)

open TauCeti (PositiveDegrees PositiveDegreeMap IsPositiveGrading SupportedRay)

noncomputable section

open Set Mei.Convex

open Mei

namespace TauCeti.KSComplex

variable {N V R L L' L'' : Type*} [AddCommGroup N]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CommRing R] [Algebra ℚ R]
  [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [LieRing L'] [LieAlgebra R L'] [LieAlgebra ℚ L'] [IsScalarTower ℚ R L']
  [LieRing L''] [LieAlgebra R L''] [LieAlgebra ℚ L''] [IsScalarTower ℚ R L'']
  [DecidableEq N] {i : (N →+ ℤ) →+ V} {h : TauCeti.Toric.IsIntegralLattice i}
  {s : KSSpace h} {d : PositiveDegrees N}
  {ℒ : N → Submodule R L} {ℳ : N → Submodule R L'} {ℋ : N → Submodule R L''}
  [GradedLieAlgebra ℒ] [GradedLieAlgebra ℳ] [GradedLieAlgebra ℋ]
  [IsPositiveGrading d ℒ] [IsPositiveGrading d ℳ] [IsPositiveGrading d ℋ]
  {C : FinitePolyhedralComplex h} {k l : ℕ}

/-- Coefficient change preserves the supported primitive ray of each wall,
including walls whose labels become trivial. -/
@[simp]
theorem map_wallRay [HasUniqueDiv N] (D : KSComplex s d ℒ C k)
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ) (P : C.walls) :
    (D.map f).wallRay P = D.wallRay P := by
  exact SupportedRay.eq_of_mem_rayDegrees
    (by simpa only [map_degree] using (D.map f).degree_mem_wallRay P)
    (D.degree_mem_wallRay P)

/-- Forgetting the grading identifies coefficient change with ordinary relabelling. -/
@[simp]
theorem toMeiDiagram_map (D : KSComplex s d ℒ C k)
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ) :
    (D.map f).toMeiDiagram =
      D.toMeiDiagram.relabel (f.truncatedMap k (by simp)).bchGroupMap := by
  ext <;> simp [LieHom.bchGroupMap_eq_map]

/-- Coefficient change preserves consistency, including when some labels become trivial. -/
theorem consistent_map (D : KSComplex s d ℒ C k)
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ)
    (hD : D.toMeiDiagram.Consistent) : (D.map f).toMeiDiagram.Consistent := by
  rw [toMeiDiagram_map]
  exact hD.relabel _

/-- Coefficient change applies the finite BCH map to the geometric path product. -/
theorem meiPathProduct_map (D : KSComplex s d ℒ C k)
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ)
    {x y : WallComplement (fun P : C.walls => (P : Set V))}
    (p : AdmissiblePLPath x y) :
    (D.map f).toMeiDiagram.pathProduct p =
      (f.truncatedMap (a := k) k (by simp)).bchGroupMap
        (D.toMeiDiagram.pathProduct p) := by
  rw [toMeiDiagram_map, Mei.FiniteWallDiagram.pathProduct_relabel]

end TauCeti.KSComplex
