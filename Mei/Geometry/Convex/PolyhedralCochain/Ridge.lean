/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mei.Geometry.Convex.PolyhedralCochain.Facet
public import Mei.Analysis.Convex.Exposed.Ridge
public import TauCeti.Geometry.Convex.PolyhedralCochain.Ridge

/-!
# Cancellation at a common boundary ridge

An oriented ridge lies in at most two signed boundary facets of a cell.
The two induced ridge orientations are opposite. The incidence and orientation
statements here use the signed boundary and unique partner provided by Tau Ceti.
-/

public section

open TauCeti (OrientedCell)

noncomputable section

open Module Set

namespace TauCeti.OrientedCell

open Mei

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : TauCeti.Toric.IsIntegralLattice i} {k : ℕ}

/-- Taking the signed boundary orientation along two intersecting facets in
opposite orders reverses the resulting oriented ridge. -/
theorem boundaryFacet_boundaryFacet_inter_eq_reverse (σ : OrientedCell h k)
    {F G : Set V} (hF : IsExposed ℝ σ.carrier F) (hG : IsExposed ℝ σ.carrier G)
    (hne : (F ∩ G).Nonempty)
    (hFdim : finrank ℝ (vectorSpan ℝ F) + 1 = finrank ℝ (vectorSpan ℝ σ.carrier))
    (hGdim : finrank ℝ (vectorSpan ℝ G) + 1 = finrank ℝ (vectorSpan ℝ σ.carrier))
    (hRdim : finrank ℝ (vectorSpan ℝ (F ∩ G)) + 1 = finrank ℝ (vectorSpan ℝ F)) :
    let τ := σ.boundaryFacet hF (hne.mono inter_subset_left) hFdim
    let υ := σ.boundaryFacet hG (hne.mono inter_subset_right) hGdim
    let hRF := (hF.inter hG).mono hF.subset inter_subset_left
    let hRG := (hF.inter hG).mono hG.subset inter_subset_right
    τ.boundaryFacet (by simpa only [τ, boundaryFacet_carrier] using hRF) hne
      (by dsimp only [τ]; rw [boundaryFacet_carrier]; exact hRdim) =
      (υ.boundaryFacet (by simpa only [υ, boundaryFacet_carrier] using hRG) hne
      (by dsimp only [υ]; rw [boundaryFacet_carrier]; omega)).reverse := by
  have := h.finiteDimensional
  dsimp only
  apply OrientedCell.ext (by simp only [boundaryFacet_carrier, reverse_carrier])
  simp only [boundaryFacet_orientation_eq_facetOrientation, reverse_orientation]
  simp_rw [boundaryFacet_carrier]
  exact hF.facetOrientation_inter_eq_neg hG hne hFdim hGdim hRdim σ.orientation
    (by simpa only [direction_affineSpan] using σ.isConormal)
    (by
      have hk := σ.finrank_quotient_direction
      rw [direction_affineSpan] at hk
      exact hk)

/-- A ridge of a signed boundary facet has at most one other incident boundary
facet. -/
theorem eq_of_ridge_subset_of_ne (σ : OrientedCell h k)
    {τ υ η : OrientedCell h (k + 1)} (hτ : τ ∈ σ.boundaryFacets)
    (hυ : υ ∈ σ.boundaryFacets) (hη : η ∈ σ.boundaryFacets)
    (hτυ : τ ≠ υ) (hτη : τ ≠ η)
    {r : OrientedCell h (k + 1 + 1)} (hr : r ∈ τ.boundaryFacets)
    (hrυ : r.carrier ⊆ υ.carrier) (hrη : r.carrier ⊆ η.carrier) : υ = η := by
  by_contra hυη
  have hrevυ := σ.reverse_mem_boundaryFacets_of_subset hτ hυ hτυ hr hrυ
  have hrevη := σ.reverse_mem_boundaryFacets_of_subset hτ hη hτη hr hrη
  have hrr := σ.reverse_mem_boundaryFacets_of_subset hυ hη hυη hrevυ
    (by simpa only [reverse_carrier] using hrη)
  rw [reverse_reverse] at hrr
  exact r.reverse_ne_self (η.carrier_injOn_boundaryFacets hrevη hrr (reverse_carrier r))

open Classical in
/-- Every nonempty exposed face of relative codimension two is contained in at
most two signed boundary facets. This includes unbounded faces and lineality;
it does not assert existence of either incident facet. -/
theorem card_boundaryFacets_containing_le_two (σ : OrientedCell h k) {Q : Set V}
    (hQ : IsExposed ℝ σ.carrier Q) (hne : Q.Nonempty)
    (hdim : finrank ℝ (vectorSpan ℝ Q) + 2 =
      finrank ℝ (vectorSpan ℝ σ.carrier)) :
    (σ.boundaryFacets.filter (fun τ => Q ⊆ τ.carrier)).card ≤ 2 := by
  classical
  have := h.finiteDimensional
  by_contra! hcard
  obtain ⟨τ, hτ, υ, hυ, η, hη, hτυ, hτη, hυη⟩ := Finset.two_lt_card.mp hcard
  obtain ⟨hτ, hQτ⟩ := Finset.mem_filter.mp hτ
  obtain ⟨hυ, hQυ⟩ := Finset.mem_filter.mp hυ
  obtain ⟨hη, hQη⟩ := Finset.mem_filter.mp hη
  have hsub := σ.carrier_subset_of_mem_boundaryFacets hτ
  have he : IsExposed ℝ τ.carrier Q := hQ.mono hsub hQτ
  have hd : finrank ℝ (vectorSpan ℝ Q) + 1 =
      finrank ℝ (vectorSpan ℝ τ.carrier) := by
    have hσdim := σ.finrank_direction_add
    have hτdim := τ.finrank_direction_add
    rw [direction_affineSpan] at hσdim hτdim
    omega
  let r := τ.boundaryFacet he hne hd
  have hr : r ∈ τ.boundaryFacets := τ.boundaryFacet_mem_boundaryFacets he hne hd
  exact hυη (σ.eq_of_ridge_subset_of_ne hτ hυ hη hτυ hτη hr
    (by simpa only [r, boundaryFacet_carrier] using hQυ)
    (by simpa only [r, boundaryFacet_carrier] using hQη))

/-- Every signed facet of a boundary facet occurs with reversed orientation
in the boundary of a different facet of the original cell. -/
theorem exists_reverse_mem_boundaryFacets (σ : OrientedCell h k)
    {τ : OrientedCell h (k + 1)} (hτ : τ ∈ σ.boundaryFacets)
    {r : OrientedCell h (k + 1 + 1)} (hr : r ∈ τ.boundaryFacets) :
    ∃ υ ∈ σ.boundaryFacets, υ ≠ τ ∧ r.reverse ∈ υ.boundaryFacets :=
  (σ.existsUnique_reverse_mem_boundaryFacets hτ hr).exists

end TauCeti.OrientedCell
