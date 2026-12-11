/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Geometry.Convex.PolyhedralCochain.Boundary
public import TauCeti.LinearAlgebra.Alternating.Contraction
public import Mei.Geometry.Convex.PolyhedralCochain.Basic
public import Mei.Geometry.Convex.Polyhedron.Rational.Face
public import Mei.Geometry.Convex.Polyhedron.Face.Cut
public import Mei.Analysis.Convex.Exposed.Orientation
public import TauCeti.Analysis.Convex.Exposed.Separation

/-!
# Oriented boundary facets

Every nonempty exposed facet of an oriented rational-normal cell has a canonical
boundary orientation. Contracting it by any outward tangent vector gives the
negative of the parent's conormal orientation. Equivalently, append an outward
conormal to the parent's conormal frame and multiply by `(-1)^(k+1)` for a
parent of codimension `k`. This is the signed generator needed for the
polyhedral coboundary.

The construction uses `IsExposed.facetOrientation`, which extends the outward
covector and forms the signed wedge with the parent's conormal orientation.
The contraction characterization proves independence of the outward vector
and determines the oriented facet uniquely. The comparison theorem
`boundaryFacet_orientation_eq_facetOrientation` identifies it with the general
ordered-field construction `IsExposed.facetOrientation`.
Equally oriented cells induce opposite boundary orientations on a common facet
exposed by opposite functionals, as computed by
`IsExposed.facetOrientation_eq_neg_wedgeCovector`. In particular, the common
slice of a hyperplane cut occurs with opposite orientations in both facet families.
No inner product, boundedness,
salience or full-dimensionality is assumed.

For a half-space cut retaining the cell's codimension,
`carrier_eq_cut_zero_or_inter_boundaryFacet` classifies the supports of every signed facet
of the cut piece: each is the cutting section or the restriction of an original signed
facet. It uses the exposed-face classification `TauCeti.IsConvexPolyhedron.facet_cut_iff`.
-/

public section

open TauCeti (OrientedCell isRationalNormalPolyhedron_iff)

open Module Set

noncomputable section

namespace TauCeti.OrientedCell

open Mei

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : TauCeti.Toric.IsIntegralLattice i} {k : ℕ}

/-- The boundary facet orientation is the canonical signed covector extension of
its parent's orientation. -/
theorem boundaryFacet_orientation_eq_facetOrientation (σ : OrientedCell h k) {F : Set V}
    (hF : IsExposed ℝ σ.carrier F) (hne : F.Nonempty)
    (hdim : finrank ℝ (vectorSpan ℝ F) + 1 = finrank ℝ (vectorSpan ℝ σ.carrier)) :
    letI := h.finiteDimensional
    (σ.boundaryFacet hF hne hdim).orientation =
      hF.facetOrientation hne hdim σ.orientation
        (by simpa only [direction_affineSpan] using σ.isConormal) := by
  have := h.finiteDimensional
  obtain ⟨l, hl⟩ := hF hne
  have hnot : ¬ σ.carrier ⊆ F := by
    intro he
    have := Submodule.finrank_mono (vectorSpan_mono ℝ he)
    omega
  have hlW : ∃ n ∈ vectorSpan ℝ σ.carrier, l n ≠ 0 := by
    simpa only [direction_affineSpan] using l.exists_apply_ne_zero_of_eq_toExposed hl hne hnot
  have hk := (σ.boundaryFacet hF hne hdim).finrank_quotient_direction
  rw [boundaryFacet_carrier, direction_affineSpan] at hk
  rw [σ.boundaryFacet_orientation hF hne hdim l hl,
    hF.facetOrientation_eq_neg_wedgeCovector hne hdim σ.orientation
      (by simpa only [direction_affineSpan] using σ.isConormal) hk l hl hlW]
  exact congrArg Neg.neg (Module.Ray.wedgeCovector_congr _ _ _ _ _ _ _ rfl)

/-- Every outward tangent vector computes the boundary orientation by contraction;
neither its length nor a particular exposing inequality is part of the result. -/
theorem contract_boundaryFacet_outwardNormal (σ : OrientedCell h k) {F : Set V}
    (hF : IsExposed ℝ σ.carrier F) (hne : F.Nonempty)
    (hdim : finrank ℝ (vectorSpan ℝ F) + 1 = finrank ℝ (vectorSpan ℝ σ.carrier))
    (v : vectorSpan ℝ σ.carrier)
    (hv : (v : V) ∉ (affineSpan ℝ (σ.boundaryFacet hF hne hdim).carrier).direction) :
    letI := h.finiteDimensional
    0 < (hF.outwardNormal hne hdim).someVector v →
    (σ.boundaryFacet hF hne hdim).orientation.contract
      (σ.boundaryFacet hF hne hdim).isConormal
      (σ.boundaryFacet hF hne hdim).finrank_quotient_direction v hv = -σ.orientation := by
  have := h.finiteDimensional
  intro hpos
  have hk := (σ.boundaryFacet hF hne hdim).finrank_quotient_direction
  rw [boundaryFacet_carrier, direction_affineSpan] at hk
  have hc := hF.contract_facetOrientation hne hdim σ.orientation
    (by simpa only [direction_affineSpan] using σ.isConormal) hk v hpos
  refine Eq.trans ?_ hc
  exact Module.Ray.contract_congr _ _ _ _ _ _ _ _ _
    (σ.boundaryFacet_orientation_eq_facetOrientation hF hne hdim)

/-- Among cells with the prescribed support, a single outward contraction
characterizes the signed boundary facet. -/
theorem eq_boundaryFacet_iff (σ : OrientedCell h k) {F : Set V}
    (hF : IsExposed ℝ σ.carrier F) (hne : F.Nonempty)
    (hdim : finrank ℝ (vectorSpan ℝ F) + 1 = finrank ℝ (vectorSpan ℝ σ.carrier))
    (τ : OrientedCell h (k + 1)) (hτ : τ.carrier = F)
    (v : vectorSpan ℝ σ.carrier)
    (hv : (v : V) ∉ (affineSpan ℝ τ.carrier).direction) :
    letI := h.finiteDimensional
    0 < (hF.outwardNormal hne hdim).someVector v →
    (τ = σ.boundaryFacet hF hne hdim ↔
      τ.orientation.contract τ.isConormal τ.finrank_quotient_direction v hv =
        -σ.orientation) := by
  have := h.finiteDimensional
  intro hpos
  constructor
  · rintro rfl
    exact σ.contract_boundaryFacet_outwardNormal hF hne hdim v hv hpos
  · intro he
    have hc : τ.carrier = (σ.boundaryFacet hF hne hdim).carrier := by simp [hτ]
    have hp : (σ.boundaryFacet hF hne hdim).orientation.IsConormal
        (affineSpan ℝ τ.carrier).direction := by
      rw [hc]
      exact (σ.boundaryFacet hF hne hdim).isConormal
    have he' := σ.contract_boundaryFacet_outwardNormal hF hne hdim v (by rwa [← hc]) hpos
    have hq : (σ.boundaryFacet hF hne hdim).orientation.contract hp
        τ.finrank_quotient_direction v hv = -σ.orientation := by
      simpa only [hc] using he'
    have ho := (Module.Ray.contract_eq_contract_iff τ.orientation
      (σ.boundaryFacet hF hne hdim).orientation τ.isConormal hp
      τ.finrank_quotient_direction v hv).mp (he.trans hq.symm)
    exact OrientedCell.ext hc ho

/-- Every boundary facet is supported inside its parent cell. -/
theorem carrier_subset_of_mem_boundaryFacets (σ : OrientedCell h k)
    {τ : OrientedCell h (k + 1)} (hτ : τ ∈ σ.boundaryFacets) :
    τ.carrier ⊆ σ.carrier := by
  obtain ⟨F, hF, hne, hdim, rfl⟩ := (σ.mem_boundaryFacets τ).mp hτ
  simpa only [boundaryFacet_carrier] using hF.subset

/-- Every signed facet of a half-space cut retaining the parent's codimension is supported
on the cutting section or on the restriction of an original signed facet. The orientations
of the parent and the cut piece need not agree for this support classification. -/
theorem carrier_eq_cut_zero_or_inter_boundaryFacet (σ τ : OrientedCell h k)
    (g : V →ᴬ[ℝ] ℝ) (hτ : τ.carrier = σ.carrier ∩ {x | g x ≤ 0})
    {υ : OrientedCell h (k + 1)} (hυ : υ ∈ τ.boundaryFacets) :
    υ.carrier = σ.carrier ∩ {x | g x = 0} ∨
      ∃ η ∈ σ.boundaryFacets, υ.carrier = η.carrier ∩ {x | g x ≤ 0} := by
  have := h.finiteDimensional
  obtain ⟨F, hF, hFne, hFdim, hυF⟩ := (τ.mem_boundaryFacets υ).mp hυ
  have hσdim := σ.finrank_direction_add
  have hτdim := τ.finrank_direction_add
  rw [direction_affineSpan] at hσdim hτdim
  have hcut : finrank ℝ (vectorSpan ℝ (σ.carrier ∩ {x | g x ≤ 0})) =
      finrank ℝ (vectorSpan ℝ σ.carrier) := by
    rw [← hτ]
    omega
  have hpoly : TauCeti.IsConvexPolyhedron σ.carrier := σ.rational.isConvexPolyhedron
  have hface : IsExposed ℝ (σ.carrier ∩ {x | g x ≤ 0}) F := by rwa [← hτ]
  rcases (hpoly.facet_cut_iff g hFne hcut (by omega)).mp hface with he | ⟨G, hG, hGdim, he⟩
  · left
    simpa only [hυF, boundaryFacet_carrier] using he
  · right
    have hGne : G.Nonempty := hFne.mono (he ▸ Set.inter_subset_left)
    refine ⟨σ.boundaryFacet hG hGne hGdim,
      σ.boundaryFacet_mem_boundaryFacets hG hGne hGdim, ?_⟩
    simpa only [hυF, boundaryFacet_carrier] using he

/-- Adjacent equally oriented cells spanning the same affine subspace induce
opposite signed boundary orientations on their common facet. -/
theorem boundaryFacet_eq_reverse_of_common_facet (σ τ : OrientedCell h k)
    {F : Set V} (hF : IsExposed ℝ σ.carrier F) (hG : IsExposed ℝ τ.carrier F)
    (hne : F.Nonempty)
    (hdim : finrank ℝ (vectorSpan ℝ F) + 1 = finrank ℝ (vectorSpan ℝ σ.carrier))
    (hspan : affineSpan ℝ σ.carrier = affineSpan ℝ τ.carrier)
    (ho : σ.orientation = τ.orientation) (hinter : σ.carrier ∩ τ.carrier = F) :
    σ.boundaryFacet hF hne hdim =
      (τ.boundaryFacet hG hne (by
        rw [← direction_affineSpan ℝ τ.carrier, ← hspan, direction_affineSpan]
        exact hdim)).reverse := by
  have := h.finiteDimensional
  obtain ⟨P, hP⟩ := isRationalNormalPolyhedron_iff.mp σ.rational
  obtain ⟨Q, hQ⟩ := isRationalNormalPolyhedron_iff.mp τ.rational
  have hdisj : Disjoint (intrinsicInterior ℝ σ.carrier) τ.carrier := by
    refine Set.disjoint_left.mpr fun x hxP hxQ => ?_
    have hxF : x ∈ F := hinter ▸ ⟨intrinsicInterior_subset hxP, hxQ⟩
    have he := hF.eq_of_mem_intrinsicInterior hxF hxP
    rw [he] at hdim
    omega
  obtain ⟨l, hl, hm⟩ := hF.exists_opposite_exposing hG (hP ▸ P.convex) (hQ ▸ Q.convex)
    hne hdim hspan hdisj
  exact σ.boundaryFacet_eq_reverse_of_toExposed τ hF hG hne hdim ho l hl hm

/-- The common slice of a hyperplane cut occurs in both signed facet families,
with opposite orientations, when the two pieces have the same orientation. -/
theorem exists_boundaryFacet_cut_reverse (σ σ₁ σ₂ : OrientedCell h k)
    (l : V →L[ℝ] ℝ) (a : ℝ)
    (hminus : σ₁.carrier = σ.carrier ∩ {x | l x ≤ a})
    (hplus : σ₂.carrier = σ.carrier ∩ {x | a ≤ l x})
    (ho : σ₁.orientation = σ₂.orientation)
    (hne : (σ.carrier ∩ {x | l x = a}).Nonempty)
    (hdim : finrank ℝ (vectorSpan ℝ (σ.carrier ∩ {x | l x = a})) + 1 =
      finrank ℝ (vectorSpan ℝ σ.carrier)) :
    ∃ υ ∈ σ₁.boundaryFacets, υ.carrier = σ.carrier ∩ {x | l x = a} ∧
      υ.reverse ∈ σ₂.boundaryFacets := by
  have := h.finiteDimensional
  have hdminus : vectorSpan ℝ σ₁.carrier = vectorSpan ℝ σ.carrier := by
    simpa only [direction_affineSpan] using
      σ₁.direction_eq_of_subset σ (by rw [hminus]; exact inter_subset_left)
  have hdplus : vectorSpan ℝ σ₂.carrier = vectorSpan ℝ σ.carrier := by
    simpa only [direction_affineSpan] using
      σ₂.direction_eq_of_subset σ (by rw [hplus]; exact inter_subset_left)
  let F := σ.carrier ∩ {x | l x = a}
  have hl : F = l.toExposed σ₁.carrier := by
    rw [hminus, l.toExposed_inter_le σ.carrier a hne]
  have hm : F = (-l).toExposed σ₂.carrier := by
    have hne' : (σ.carrier ∩ {x | (-l) x = -a}).Nonempty := by
      simpa only [neg_apply, neg_inj] using hne
    have he := (-l).toExposed_inter_le σ.carrier (-a) hne'
    simpa only [neg_apply, neg_le_neg_iff, neg_inj, ← hplus] using he.symm
  have hF : IsExposed ℝ σ₁.carrier F := by
    rw [hl]
    exact ContinuousLinearMap.toExposed.isExposed
  have hG : IsExposed ℝ σ₂.carrier F := by
    rw [hm]
    exact ContinuousLinearMap.toExposed.isExposed
  have hdm : finrank ℝ (vectorSpan ℝ F) + 1 = finrank ℝ (vectorSpan ℝ σ₁.carrier) := by
    rw [hdminus]
    exact hdim
  have hdp : finrank ℝ (vectorSpan ℝ F) + 1 = finrank ℝ (vectorSpan ℝ σ₂.carrier) := by
    rw [hdplus]
    exact hdim
  let υ := σ₁.boundaryFacet hF hne hdm
  have hυ : υ ∈ σ₁.boundaryFacets := σ₁.boundaryFacet_mem_boundaryFacets hF hne hdm
  have he : σ₂.boundaryFacet hG hne hdp = υ.reverse := by
    have hr := σ₁.boundaryFacet_eq_reverse_of_toExposed σ₂ hF hG hne hdm
      ho l hl hm
    simpa only [reverse_reverse] using congrArg reverse hr.symm
  have hυr : υ.reverse ∈ σ₂.boundaryFacets := by
    rw [← he]
    exact σ₂.boundaryFacet_mem_boundaryFacets hG hne hdp
  exact ⟨υ, hυ, by simp only [υ, boundaryFacet_carrier, F], hυr⟩

end TauCeti.OrientedCell
