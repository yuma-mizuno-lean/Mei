/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mei.Geometry.Convex.PolyhedralComplex.CrossingWord
public import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Coarsening

/-!
# Covering a coarse wall by fine walls with the same affine span
-/

public section

open Set

namespace TauCeti.FinitePolyhedralComplex

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : TauCeti.Toric.IsIntegralLattice i}
  {C D : FinitePolyhedralComplex h}

/-- Each coarse wall is covered by fine walls contained in it with the same
affine span, including at its boundary points. -/
theorem IsSubdivision.exists_mem_walls_subset_affineSpan_eq (hCD : C.IsSubdivision D)
    (P : D.walls) (x : V)
    (hx : x ∈ (P : Set V)) :
    ∃ Q : C.walls, x ∈ (Q : Set V) ∧ (Q : Set V) ⊆ P ∧
      affineSpan ℝ (Q : Set V) = affineSpan ℝ (P : Set V) := by
  obtain ⟨Q, hQ, hQP, hxQ⟩ := hCD.exists_mem_cellsOfCodimension_subset (k := 1) P.property hx
  exact ⟨⟨Q, hQ⟩, hxQ, hQP, affineSpan_eq_of_walls_subset ⟨Q, hQ⟩ P hQP⟩

end TauCeti.FinitePolyhedralComplex
