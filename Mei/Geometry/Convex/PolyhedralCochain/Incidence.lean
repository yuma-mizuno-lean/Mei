/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Geometry.Convex.PolyhedralCochain.Subdivision.Incidence
public import Mei.Geometry.Convex.PolyhedralCochain.Cancellation
public import Mei.Geometry.Convex.PolyhedralComplex.Strata

/-!
# Signed facet incidence in a polyhedral complex

Every signed boundary facet of a cell is a cell of codimension one higher.
Distinct, equally oriented cells in a common affine span induce opposite signed
orientations on every common facet. Consequently the two occurrences of that
facet cancel from their signed boundary sums. A signed facet uniquely determines
its equally oriented parent among cells spanning the same affine subspace.
This supplies internal-facet
cancellation for subdivisions whose adjacent cells need not be the two pieces
of a single hyperplane cut.
For fixed parent orientation and affine span, a signed facet determines its
parent uniquely. Mere containment of a facet in a distinct parent forces the
opposite signed incidence; that parent's boundary need not be specified first.

`OrientedCell.boundaryFacet_eq_reverse_of_common_facet` identifies the opposite
signed orientations. The intersection is identified geometrically by
`FinitePolyhedralComplex.inter_eq_of_common_facet`. Arbitrary codimension,
real offsets, unbounded cells, lineality and arbitrary-ring module coefficients
are allowed.
-/

public section

open TauCeti.FinitePolyhedralComplex (mem_cellsOfCodimension)

open TauCeti (OrientedCell PolyhedralCochain)

noncomputable section

open Set Module

namespace TauCeti

open Mei

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : TauCeti.Toric.IsIntegralLattice i} {k : ℕ}

namespace OrientedCell

end OrientedCell

namespace PolyhedralCochain

/-- The signed boundary presentation stays on the same complex, in the next
codimension. Cancellation of repeated facets can only shrink its support. -/
theorem mem_cellsOfCodimension_of_mem_support_coboundaryPresentation
    {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (C : FinitePolyhedralComplex h) (f : OrientedCell h k →₀ E)
    (hf : ∀ σ ∈ f.support, σ.carrier ∈ C.cells)
    {τ : OrientedCell h (k + 1)}
    (hτ : τ ∈ (coboundaryPresentation (R := R) f).support) :
    τ.carrier ∈ C.cellsOfCodimension (k + 1) := by
  classical
  obtain ⟨σ, hσ, hτ⟩ := Finset.mem_biUnion.mp
      (support_coboundaryPresentation_subset f hτ)
  exact σ.mem_cellsOfCodimension_of_mem_boundaryFacets C (hf σ hσ) hτ

end PolyhedralCochain

end TauCeti

namespace TauCeti

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : TauCeti.Toric.IsIntegralLattice i} {k : ℕ}

namespace FinitePolyhedralComplex

open Classical in
/-- The common signed facet cancels from the sum of the boundaries of two
distinct, equally oriented cells of a complex. The other facets retain their
multiplicity, even if some of their supports coincide. -/
theorem cellCoboundary_add_eq_sum_erase (C : FinitePolyhedralComplex h)
    {σ τ : OrientedCell h k} (hσ : σ.carrier ∈ C.cells) (hτ : τ.carrier ∈ C.cells)
    (hne : σ.carrier ≠ τ.carrier)
    (hspan : affineSpan ℝ σ.carrier = affineSpan ℝ τ.carrier)
    (ho : σ.orientation = τ.orientation)
    {υ ω : OrientedCell h (k + 1)} (hυ : υ ∈ σ.boundaryFacets)
    (hω : ω ∈ τ.boundaryFacets) (hc : υ.carrier = ω.carrier)
    {R E : Type*} [Ring R] [AddCommGroup E] [Module R E] (c : E) :
    σ.cellCoboundary (R := R) c + τ.cellCoboundary c =
      (∑ ξ ∈ σ.boundaryFacets.erase υ, PolyhedralCochain.mk ξ c) +
        ∑ ξ ∈ τ.boundaryFacets.erase ω, PolyhedralCochain.mk ξ c := by
  classical
  have he : ω = υ.reverse := by
    simpa only [OrientedCell.reverse_reverse] using congrArg OrientedCell.reverse
      (C.eq_reverse_of_mem_boundaryFacets hσ hτ hne hspan ho hυ hω hc).symm
  subst ω
  exact σ.cellCoboundary_add_eq_sum_erase τ hυ hω c

/-- Among equally oriented cells in one affine span, a signed boundary facet
determines its parent uniquely. Opposite incidences may have different parents. -/
theorem eq_of_mem_boundaryFacets (C : FinitePolyhedralComplex h)
    {σ τ : OrientedCell h k} (hσ : σ.carrier ∈ C.cells) (hτ : τ.carrier ∈ C.cells)
    (hspan : affineSpan ℝ σ.carrier = affineSpan ℝ τ.carrier)
    (ho : σ.orientation = τ.orientation)
    {υ : OrientedCell h (k + 1)} (hυσ : υ ∈ σ.boundaryFacets)
    (hυτ : υ ∈ τ.boundaryFacets) : σ = τ := by
  by_cases hc : σ.carrier = τ.carrier
  · exact OrientedCell.ext hc ho
  · exact (υ.reverse_ne_self
      (C.eq_reverse_of_mem_boundaryFacets hσ hτ hc hspan ho hυσ hυτ rfl).symm).elim

end FinitePolyhedralComplex

end TauCeti
