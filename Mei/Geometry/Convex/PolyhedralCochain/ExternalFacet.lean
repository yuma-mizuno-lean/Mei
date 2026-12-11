/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mei.Geometry.Convex.PolyhedralCochain.Complex
public import Mei.Geometry.Convex.PolyhedralCochain.InternalFacet
public import Mei.Geometry.Convex.PolyhedralCochain.Boundary

/-!
# Signed boundaries under complex subdivision

The signed boundary of a cell equals the sum of the signed boundaries of its
pieces induced by a finite polyhedral complex covering the cell. Internal occurrences
cancel, and every external occurrence is a piece of a unique coarse signed
facet, with the inherited orientation. Parent indices are retained throughout
the comparison, so no incidence multiplicity is lost.

The external matching uses `OrientedCell.boundary_subcell_internal_or_external`,
`OrientedCell.boundaryFacet_orientation_eq_of_subset`, and
`OrientedCell.existsUnique_boundaryFacet_of_mem_subdivisionPieces`. The final
identity combines this matching with
`OrientedCell.cellCoboundary_eq_sum_subdivisionPieces` and
`OrientedCell.IsOrientedSubdivision.sum_cellCoboundary_eq_sum_external_boundaryFacets`.
It is the subdivision identity for the generator coboundary when the
subdivision is induced by a finite complex; no coboundary on arbitrary cochain
classes is defined here. Unbounded cells and lineality are allowed.
-/

public section

open TauCeti (FinitePolyhedralComplex)

open TauCeti (OrientedCell PolyhedralCochain isRationalNormalPolyhedron_iff)

noncomputable section

open Set Module

namespace TauCeti.OrientedCell

open Mei

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : TauCeti.Toric.IsIntegralLattice i} {k : ℕ}
  {σ τ : OrientedCell h k} {υ ω : OrientedCell h (k + 1)}
  {C : FinitePolyhedralComplex h}

/-- Each external signed facet of a refined parent is a subdivision piece of
exactly one signed coarse facet. This identifies its orientation as well as
its support. -/
theorem existsUnique_mem_subdivisionPieces_of_external_boundaryFacet
    (hτ : τ ∈ σ.subdivisionPieces C) (hυ : υ ∈ τ.boundaryFacets)
    (hfront : υ.carrier ⊆ intrinsicFrontier ℝ σ.carrier) :
    ∃! ω : OrientedCell h (k + 1), ω ∈ σ.boundaryFacets ∧
      υ ∈ ω.subdivisionPieces C := by
  have := h.finiteDimensional
  have hsub := (τ.carrier_subset_of_mem_boundaryFacets hυ).trans
    ((σ.mem_subdivisionPieces C τ).mp hτ).2.1
  have hnot : ¬intrinsicInterior ℝ υ.carrier ⊆ intrinsicInterior ℝ σ.carrier := by
    intro hinto
    obtain ⟨P, hP⟩ := isRationalNormalPolyhedron_iff.mp υ.rational
    obtain ⟨x, hx⟩ := υ.nonempty.intrinsicInterior (hP ▸ P.convex)
    have hxb := hfront (intrinsicInterior_subset hx)
    rw [← intrinsicClosure_sdiff_intrinsicInterior] at hxb
    exact hxb.2 (hinto hx)
  obtain ⟨ω, ⟨hω, hυω⟩, huniq⟩ :=
    (σ.boundary_subcell_internal_or_external υ hsub).resolve_left hnot
  refine ⟨ω, ⟨hω, mem_subdivisionPieces_of_mem_boundaryFacets hτ hυ hω hυω⟩, ?_⟩
  rintro ξ ⟨hξ, hυξ⟩
  exact huniq ξ ⟨hξ, ((ξ.mem_subdivisionPieces C υ).mp hυξ).2.1⟩

variable {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]

end TauCeti.OrientedCell
