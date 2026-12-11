/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mei.Geometry.Convex.PolyhedralCochain.Incidence

/-!
# Internal facets of polyhedral subdivisions

An internal facet of a subdivision piece has exactly one other incident piece.
Its signed boundary orientation in that piece is the reverse of its original
orientation. Every facet is therefore either supported on the original cell's
relative boundary or paired with a unique opposite signed occurrence. The
paired occurrences cancel in polyhedral cochains, leaving only facets supported
on the coarse relative boundary in the total signed boundary.

The construction applies to an oriented subdivision whose pieces are cells of
one finite complex, including subdivisions of lower-dimensional cells. It uses
`FinitePolyhedralComplex.eventually_subset_of_mem_intrinsicInterior` to recover incidence
from a short ray across the facet, and
`FinitePolyhedralComplex.eq_reverse_of_mem_boundaryFacets` to determine its sign.
Mathlib's exposed-face maximizers and relative-interior segment theorem provide
the geometric crossing. The finite cancellation uses Mathlib's
`Finset.sum_involution` on parent-facet incidences. No boundedness or absence of
lineality is required.
-/

public section

open TauCeti (FinitePolyhedralComplex)

open TauCeti (OrientedCell PolyhedralCochain isRationalNormalPolyhedron_iff)

noncomputable section

open Set Module Filter Topology

namespace TauCeti.OrientedCell.IsOrientedSubdivision

open Mei

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : TauCeti.Toric.IsIntegralLattice i} {k : ℕ}
  {σ τ : OrientedCell h k} {Q : Finset (OrientedCell h k)}
  {C : FinitePolyhedralComplex h} {υ : OrientedCell h (k + 1)}

variable {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]

open Classical in
/-- All internal facet occurrences cancel from the total signed boundary of a
complex subdivision. The sum retains parent indices, so coincident supports
are counted with their actual incidence multiplicities. -/
theorem sum_internal_boundaryFacets_eq_zero
    (hQ : IsOrientedSubdivision σ Q)
    (hQC : ∀ η ∈ Q, η.carrier ∈ C.cells) (c : E) :
    (∑ τ ∈ Q, ∑ υ ∈ τ.boundaryFacets with
      ¬υ.carrier ⊆ intrinsicFrontier ℝ σ.carrier,
      PolyhedralCochain.mk (R := R) υ c) = 0 := by
  classical
  let S := Q.sigma fun τ => τ.boundaryFacets.filter fun υ =>
    ¬υ.carrier ⊆ intrinsicFrontier ℝ σ.carrier
  have hS (x : Σ _ : OrientedCell h k, OrientedCell h (k + 1)) :
      x ∈ S ↔ x.1 ∈ Q ∧ x.2 ∈ x.1.boundaryFacets ∧
        ¬x.2.carrier ⊆ intrinsicFrontier ℝ σ.carrier := by
    simp only [S, Finset.mem_sigma, Finset.mem_filter]
  rw [Finset.sum_sigma' Q]
  refine PolyhedralCochain.sum_mk_eq_zero_of_existsUnique_reverse (fun x hx => ?_) c
  obtain ⟨hxQ, hxF, hxb⟩ := (hS x).mp hx
  obtain ⟨η, ⟨hη, hne, hr⟩, huniq⟩ :=
    (hQ.carrier_subset_intrinsicFrontier_or_existsUnique_reverse_mem_boundaryFacets
      hQC hxQ hxF).resolve_left hxb
  exact ⟨η, ⟨(hS _).mpr ⟨hη, hr, by simpa only [reverse_carrier] using hxb⟩, hne⟩,
    fun η' ⟨hη', hη'ne⟩ => huniq η' ⟨((hS _).mp hη').1, hη'ne, ((hS _).mp hη').2.1⟩⟩

open Classical in
/-- The total boundary of all subdivision pieces contains only occurrences on
the coarse relative boundary: every internal occurrence cancels with its
unique oppositely oriented neighbor. -/
theorem sum_cellCoboundary_eq_sum_external_boundaryFacets
    (hQ : IsOrientedSubdivision σ Q)
    (hQC : ∀ η ∈ Q, η.carrier ∈ C.cells) (c : E) :
    (∑ τ ∈ Q, τ.cellCoboundary (R := R) c) =
      ∑ τ ∈ Q, ∑ υ ∈ τ.boundaryFacets with
        υ.carrier ⊆ intrinsicFrontier ℝ σ.carrier, PolyhedralCochain.mk υ c := by
  classical
  have hsplit (τ : OrientedCell h k) : τ.cellCoboundary (R := R) c =
      (∑ υ ∈ τ.boundaryFacets with υ.carrier ⊆ intrinsicFrontier ℝ σ.carrier,
        PolyhedralCochain.mk υ c) +
      ∑ υ ∈ τ.boundaryFacets with ¬υ.carrier ⊆ intrinsicFrontier ℝ σ.carrier,
        PolyhedralCochain.mk υ c := by
    rw [cellCoboundary_apply]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, hQ.sum_internal_boundaryFacets_eq_zero hQC c, add_zero]

end TauCeti.OrientedCell.IsOrientedSubdivision
