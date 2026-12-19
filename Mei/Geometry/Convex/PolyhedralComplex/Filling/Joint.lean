/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.JointMeridian
public import Mei.Geometry.Convex.PolyhedralComplex.TriangleReduction

/-!
# Comparing joint meridians with triangular relations

In a convex open region the three vertices determine whether a triangle lies in the
region. Tau Ceti's generation theorem therefore applies to each triangular relation.
-/

public section

open Set

namespace TauCeti.FinitePolyhedralComplex

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : TauCeti.Toric.IsIntegralLattice i}

/-- The three vertices of a joint meridian in a region belong to that region. -/
theorem jointMeridianWords_subset_triangleWords (C : FinitePolyhedralComplex h)
    (ν : C.walls → V →ₗ[ℝ] ℝ) (U : Set V) :
    C.jointMeridianWords ν U ⊆ C.triangleWords ν U := by
  intro g hg
  obtain ⟨_, x, y, z, e, f, r, -, hU, rfl⟩ := C.mem_jointMeridianWords.mp hg
  exact (C.mem_triangleWords ν U _).mpr ⟨x, y, z, e, f, r,
    hU (subset_convexHull ℝ _ (by simp)), hU (subset_convexHull ℝ _ (by simp)),
    hU (subset_convexHull ℝ _ (by simp)), rfl⟩

/-- In a convex open region the joint meridians and all triangular relations
normally generate the same subgroup. -/
theorem normalClosure_jointMeridianWords_eq (C : FinitePolyhedralComplex h)
    (ν : C.walls → V →ₗ[ℝ] ℝ)
    (hν : ∀ P, LinearMap.ker (ν P) = (affineSpan ℝ (P : Set V)).direction)
    {U : Set V} (hUo : IsOpen U) (hU : Convex ℝ U) :
    Subgroup.normalClosure (C.jointMeridianWords ν U) =
      Subgroup.normalClosure (C.triangleWords ν U) := by
  apply le_antisymm (Subgroup.normalClosure_mono (C.jointMeridianWords_subset_triangleWords ν U))
  apply Subgroup.normalClosure_le_normal
  intro g hg
  obtain ⟨x, y, z, e, f, r, hx, hy, hz, rfl⟩ := (C.mem_triangleWords ν U g).mp hg
  apply Quiver.Path.crossingWord_mem_normalClosure_jointMeridianWords
    (fun P => (hν P).le) _ hUo hU
  simp [Quiver.Path.vertices_cons, Quiver.Path.vertices_toPath, hx, hy, hz]

end TauCeti.FinitePolyhedralComplex
