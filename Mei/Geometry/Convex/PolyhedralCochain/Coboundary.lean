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

The construction is linear in coefficients, changes sign under orientation reversal, and
commutes with coefficient maps. `PolyhedralCochain.coboundaryOfFinsupp` applies this formula
to finite presentations, and `PolyhedralCochain.coboundaryPresentation` records the same
signed facet sum as a finite presentation, so that it can be fed back into the formula.
This is the generator formula only: descent through subdivision relations requires
additional geometric cancellation results. In particular, no coboundary on the quotient of
source presentations is defined here.

The finite assembly uses `TauCeti.IsConvexPolyhedron.finite_setOf_isExposed`,
`OrientedCell.boundaryFacet` and its reversal law, and Mathlib's `Finsupp.lsum`.
-/

public section

open TauCeti (OrientedCell PolyhedralCochain)

noncomputable section

namespace TauCeti

open Mei

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : TauCeti.Toric.IsIntegralLattice i}
  {R E E' : Type*} [Ring R] [AddCommGroup E] [Module R E]
  [AddCommGroup E'] [Module R E'] {k : ℕ}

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

/-- The coboundary of a finite formal sum of cells, viewed as a cochain. -/
def coboundaryOfFinsupp : (OrientedCell h k →₀ E) →ₗ[R] PolyhedralCochain R h E (k + 1) :=
  coboundary.comp ofFinsupp

/-- The coboundary of a finite sum is represented by its signed facet presentation. -/
theorem coboundaryOfFinsupp_eq_ofFinsupp (f : OrientedCell h k →₀ E) :
    coboundaryOfFinsupp (R := R) f = ofFinsupp (coboundaryPresentation (R := R) f) :=
  coboundary_ofFinsupp f

/-- The finite-presentation map has the specified signed facet sum on generators. -/
@[simp]
theorem coboundaryOfFinsupp_single (σ : OrientedCell h k) (c : E) :
    coboundaryOfFinsupp (R := R) (Finsupp.single σ c) = σ.cellCoboundary c :=
  (congrArg (coboundary (R := R)) (ofFinsupp_single σ c)).trans (coboundary_mk σ c)

/-- Coefficient maps commute with the coboundary on arbitrary finite presentations. -/
@[simp]
theorem map_coboundaryOfFinsupp (f : E →ₗ[R] E') (x : OrientedCell h k →₀ E) :
    map f (coboundaryOfFinsupp x) =
      coboundaryOfFinsupp (Finsupp.mapRange.linearMap f x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single σ c => simp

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
