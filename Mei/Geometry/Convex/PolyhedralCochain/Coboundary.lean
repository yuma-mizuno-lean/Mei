/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mei.Geometry.Convex.PolyhedralCochain.Facet
public import TauCeti.Geometry.Convex.PolyhedralCochain.Coboundary

/-!
# The signed facet sum of a polyhedral cell

`OrientedCell.cellCoboundary` sends a coefficient to the finite sum of all signed boundary
facets of a cell. The signs are those of `OrientedCell.boundaryFacet`: contraction by an
outward tangent vector gives the negative parent orientation. Thus every geometric facet
appears once, independently of the inequalities used to present the polyhedron. Unbounded
cells and lineality are allowed.

The established cochain coboundary is linear in coefficients, changes sign under orientation
reversal, and commutes with coefficient maps. To compute it on a finite presentation, apply
`PolyhedralCochain.coboundary` to its image under `PolyhedralCochain.ofFinsupp`. The theorem
`PolyhedralCochain.coboundary_ofFinsupp` represents the result by the finite signed facet sum
`PolyhedralCochain.coboundaryPresentation`.
-/

public section

open TauCeti (OrientedCell PolyhedralCochain)

noncomputable section

namespace TauCeti

open Mei

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : TauCeti.Toric.IsIntegralLattice i}
  {R E : Type*} [Ring R] [AddCommGroup E] [Module R E] {k : ℕ}

namespace OrientedCell

/-- There are no facets beyond top codimension, so a point cell has zero coboundary. -/
@[simp]
theorem cellCoboundary_eq_zero_of_finrank_eq (σ : OrientedCell h k)
    (hk : k = Module.finrank ℝ V) : σ.cellCoboundary (R := R) (E := E) = 0 := by
  ext c
  rw [cellCoboundary_apply, σ.boundaryFacets_eq_empty_of_finrank_eq hk,
    Finset.sum_empty, LinearMap.zero_apply]

end OrientedCell

namespace PolyhedralCochain

open Classical in
/-- Every cell with nonzero coefficient in a signed boundary presentation is
an actual boundary facet of a cell with nonzero source coefficient. -/
theorem support_coboundaryPresentation_subset (f : OrientedCell h k →₀ E) :
    (coboundaryPresentation (R := R) f).support ⊆
      f.support.biUnion OrientedCell.boundaryFacets := by
  classical
  intro τ hτ
  rw [← Finsupp.sum_single f] at hτ
  simp only [Finsupp.sum, map_sum, coboundaryPresentation_single] at hτ
  obtain ⟨σ, hσ, hτ⟩ := Finsupp.mem_support_finsetSum τ hτ
  obtain ⟨υ, hυ, hτ⟩ := Finsupp.mem_support_finsetSum τ hτ
  obtain ⟨rfl, _⟩ := (Finsupp.mem_support_single _ _ _).mp hτ
  exact Finset.mem_biUnion.mpr ⟨σ, hσ, hυ⟩

end PolyhedralCochain

end TauCeti
