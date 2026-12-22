/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mei.Geometry.Convex.PolyhedralComplex.Strata
public import TauCeti.Geometry.Convex.PolyhedralComplex.AmbientSubdivision
public import Mei.Geometry.Convex.Polyhedron.SignCell.Face
public import TauCeti.Analysis.Convex.Polyhedron.SignCell.Rational
public import Mei.Geometry.Convex.Polyhedron.Rational
public import Mathlib.GroupTheory.CosetCover
public import TauCeti.Analysis.Convex.Polyhedron.SignCell.Interior
public import Mei.Analysis.Convex.Intrinsic
public import Mei.Geometry.Convex.Polyhedron.Boundary

/-!
# Ambient subdivisions by affine arrangements

The closures of realized sign cells of a finite rational-normal affine
arrangement form a finite polyhedral complex covering the ambient space.
Applying this construction to all defining rows of a finite family of presented
polyhedra expresses every input carrier as a union of cells of one complex.
Redundant and constant rows, empty inputs, unbounded cells and lineality are allowed.
Restricting the rows of an arrangement coarsens its complex, each row hyperplane
is a union of cells, and a linear arrangement has conical cells, with lineality
allowed. A row hyperplane with nonzero linear part is moreover covered by walls:
moving off a point of it in a direction avoiding the other row hyperplanes
through that point reaches a sign cell spanning the hyperplane. Conversely, every wall lies
in some row hyperplane.
Each codimension-one input carrier is covered by walls contained in it, and
membership in any input is constant on the relative interior of every cell.

The construction uses the existing realized sign-cell closure family and its
closure under faces. It is therefore extensional in the actual closed cell
carriers rather than retaining duplicate sign assignments as cells.
-/

public section

open TauCeti (FinitePolyhedralComplex)

open TauCeti (RationalAffinePolyhedron)
open TauCeti.Convex (closure_signCell coe_weakSignCellCone exists_zero_sign_of_affineSpan_ne_top
  finite_realizedSignCellClosures intrinsicInterior_closure_signCell
  isConvexPolyhedron_of_mem_realizedSignCellClosures
  isExtreme_inter_of_mem_realizedSignCellClosures
  isRationalNormalPolyhedron_of_mem_realizedSignCellClosures mem_realizedSignCellClosures
  mem_signCell_sign nonempty_of_mem_realizedSignCellClosures realizedSignCellClosures
  sUnion_realizedSignCellClosures signCell weakSignCellCone)

namespace TauCeti.FinitePolyhedralComplex

open Set Mei.Convex Filter Topology

variable {N V ι : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : TauCeti.Toric.IsIntegralLattice i} [Finite ι]

/-- Inputs whose inequalities all vanish at the origin have a conical ambient subdivision,
with lineality allowed. -/
theorem isConical_ambientSubdivision (P : ι → RationalAffinePolyhedron h)
    (hP : ∀ a j, (P a).inequality j 0 = 0) : (ambientSubdivision P).IsConical := by
  let g := fun j : Σ a, Fin (P a).numConstraints => ((P j.1).inequality j.2).contLinear
  have hg : ∀ j, TauCeti.Toric.IsRationalFunctional h (g j).toLinearMap := fun j => by
    rw [ContinuousAffineMap.coe_contLinear_eq_linear]
    exact (P j.1).rational_linear j.2
  have hrow : ∀ j : Σ a, Fin (P a).numConstraints,
      (g j).toContinuousAffineMap = (P j.1).inequality j.2 := fun j => by
    ext x
    simpa [g, hP] using ((P j.1).inequality j.2 : V →ᵃ[ℝ] ℝ).linear_apply_vsub x 0
  have heq : ambientSubdivision P = ofArrangement (fun j => (g j).toContinuousAffineMap) hg := by
    ext Q
    simp only [mem_cells_ambientSubdivision, mem_cells_ofArrangement, hrow]
  rw [heq]
  exact isConical_ofArrangement g hg

private theorem subset_carrier_of_affineSpan_eq_ambientSubdivision
    (P : ι → RationalAffinePolyhedron h) (a : ι) {Q : Set V}
    (hQ : Q ∈ (ambientSubdivision P).cells) {x : V}
    (hxQ : x ∈ Q) (hxP : x ∈ intrinsicInterior ℝ (P a).carrier)
    (hspan : affineSpan ℝ Q = affineSpan ℝ (P a).carrier) :
    Q ⊆ (P a).carrier := by
  intro y hy
  apply RationalAffinePolyhedron.mem_carrier.mpr
  intro m
  by_cases hm : (P a).inequality m x = 0
  · have he : Set.EqOn ((P a).inequality m).toAffineMap (0 : V →ᵃ[ℝ] ℝ)
        (P a).carrier :=
      ((P a).inequality m).toAffineMap.eq_zero_on_of_mem_intrinsicInterior
        (fun v hv => RationalAffinePolyhedron.mem_carrier.mp hv m) hxP hm
    have hyspan : y ∈ affineSpan ℝ (P a).carrier := hspan ▸ subset_affineSpan ℝ Q hy
    exact (AffineMap.eqOn_affineSpan he hyspan).le
  · have hlt := lt_of_le_of_ne
      (RationalAffinePolyhedron.mem_carrier.mp (intrinsicInterior_subset hxP) m) hm
    obtain ⟨τ, hτ, heq⟩ := mem_cells_ambientSubdivision.mp hQ
    have hxw := TauCeti.Convex.mem_weakSignCell.mp (by rwa [heq, closure_signCell hτ] at hxQ)
    have hyw := TauCeti.Convex.mem_weakSignCell.mp (by rwa [heq, closure_signCell hτ] at hy)
    cases hs : τ ⟨a, m⟩ with
    | zero => exact (hlt.ne ((hxw ⟨a, m⟩).1 hs)).elim
    | neg_one => exact (hyw ⟨a, m⟩).2.1 hs
    | one => exact (not_le_of_gt hlt ((hxw ⟨a, m⟩).2.2 hs)).elim

private theorem exists_mem_ambientSubdivision_walls_subset_of_mem_intrinsicInterior
    (P : ι → RationalAffinePolyhedron h) (a : ι)
    (hdim : Module.finrank ℝ (affineSpan ℝ (P a).carrier).direction + 1 =
      Module.finrank ℝ V) {x : V} (hx : x ∈ intrinsicInterior ℝ (P a).carrier) :
    ∃ Q ∈ (ambientSubdivision P).walls, x ∈ Q ∧ Q ⊆ (P a).carrier := by
  let := h.finiteDimensional
  let g := fun j : Σ b, Fin (P b).numConstraints => (P j.1).inequality j.2
  have hxP := intrinsicInterior_subset hx
  have hxnot : x ∉ interior {y | ∀ j, (P a).inequality j y ≤ 0} := by
    intro hxint
    have hpres : (P a).carrier = {y | ∀ j, (P a).inequality j y ≤ 0} :=
      Set.ext fun _ => RationalAffinePolyhedron.mem_carrier
    rw [← hpres] at hxint
    have htop : affineSpan ℝ (P a).carrier = ⊤ :=
      top_unique ((isOpen_interior.affineSpan_eq_top ⟨x, hxint⟩) ▸
        affineSpan_mono ℝ interior_subset)
    exact (affineSpan ℝ (P a).carrier).ne_top_of_finrank_direction_add_one_eq hdim htop
  -- An active nonconstant row cuts out the supporting hyperplane.
  obtain ⟨j, hjx, hj⟩ := exists_nonzero_active_row_of_notMem_interior
    (P a).inequality (RationalAffinePolyhedron.mem_carrier.mp hxP) hxnot
  obtain ⟨Q, hQ, hxQ, hQzero⟩ := exists_mem_ofArrangement_walls_subset_zeroLocus
    g (fun j => (P j.1).rational_linear j.2) (j := ⟨a, j⟩) hj hjx
  have hPzero := ((P a).inequality j).toAffineMap.eq_zero_on_of_mem_intrinsicInterior
    (fun y hy => RationalAffinePolyhedron.mem_carrier.mp hy j) hx hjx
  have hdirP := ((P a).inequality j).toAffineMap.direction_affineSpan_eq_ker_linear
    hj hPzero hdim
  have hdirQ := ((P a).inequality j).toAffineMap.direction_affineSpan_eq_ker_linear
    hj hQzero ((ofArrangement g _).finrank_direction_add_one_of_mem_walls hQ)
  have hspan : affineSpan ℝ Q = affineSpan ℝ (P a).carrier :=
    (AffineSubspace.eq_iff_direction_eq_of_mem (subset_affineSpan ℝ Q hxQ)
      (subset_affineSpan ℝ _ hxP)).mpr (hdirQ.trans hdirP.symm)
  have hQdim := (mem_cellsOfCodimension.mp hQ).2
  have hQcell : Q ∈ (ambientSubdivision P).cells := by
    exact mem_cells_ambientSubdivision.mpr (mem_cells_ofArrangement.mp
      ((ofArrangement g _).mem_cells_of_mem_walls hQ))
  exact ⟨Q, mem_cellsOfCodimension.mpr ⟨hQcell, hQdim⟩, hxQ,
    subset_carrier_of_affineSpan_eq_ambientSubdivision P a hQcell hxQ hx hspan⟩

/-- A codimension-one input is covered by walls contained in that input,
including its boundary points. Redundant and constant inequalities are allowed. -/
theorem exists_mem_ambientSubdivision_walls_subset
    (P : ι → RationalAffinePolyhedron h) (a : ι)
    (hdim : Module.finrank ℝ (affineSpan ℝ (P a).carrier).direction + 1 =
      Module.finrank ℝ V) {x : V} (hx : x ∈ (P a).carrier) :
    ∃ Q ∈ (ambientSubdivision P).walls, x ∈ Q ∧ Q ⊆ (P a).carrier := by
  classical
  let := h.finiteDimensional
  -- Finitely many closed walls cover the relative interior, hence its limiting
  -- boundary points as well. Use a segment from one relative interior point.
  let J := {Q : Set V | Q ∈ (ambientSubdivision P).walls ∧ Q ⊆ (P a).carrier}
  have hJ : J.Finite := (ambientSubdivision P).walls.finite_toSet.subset fun _ hQ => hQ.1
  have hclosed : IsClosed (⋃ Q ∈ J, Q) := hJ.isClosed_biUnion fun Q hQ =>
    ((ambientSubdivision P).isConvexPolyhedron
      ((ambientSubdivision P).mem_cells_of_mem_walls hQ.1)).isClosed
  have hsub : intrinsicInterior ℝ (P a).carrier ⊆ ⋃ Q ∈ J, Q := by
    intro z hz
    obtain ⟨Q, hQ, hzQ, hQP⟩ :=
      exists_mem_ambientSubdivision_walls_subset_of_mem_intrinsicInterior P a hdim hz
    exact mem_iUnion₂.mpr ⟨Q, ⟨hQ, hQP⟩, hzQ⟩
  obtain ⟨z, hz⟩ := Set.Nonempty.intrinsicInterior (P a).convex ⟨x, hx⟩
  have hseg := (P a).convex.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
    hz (subset_intrinsicClosure hx)
  have hxU := (closure_minimal (hseg.trans hsub) hclosed)
    (segment_subset_closure_openSegment (right_mem_segment ℝ z x))
  obtain ⟨Q, hQ, hxQ⟩ := mem_iUnion₂.mp hxU
  exact ⟨Q, hQ.1, hxQ, hQ.2⟩

/-- A codimension-one input carrier is exactly the union of the walls of its
ambient subdivision contained in that carrier. -/
theorem carrier_eq_iUnion_ambientSubdivision_walls
    (P : ι → RationalAffinePolyhedron h) (a : ι)
    (hdim : Module.finrank ℝ (affineSpan ℝ (P a).carrier).direction + 1 =
      Module.finrank ℝ V) :
    (P a).carrier = ⋃ (Q : Set V) (_ : Q ∈ (ambientSubdivision P).walls)
      (_ : Q ⊆ (P a).carrier), Q := by
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · intro hx
    obtain ⟨Q, hQ, hxQ, hQP⟩ := exists_mem_ambientSubdivision_walls_subset P a hdim hx
    exact ⟨Q, hQ, hQP, hxQ⟩
  · rintro ⟨Q, _, hQP, hxQ⟩
    exact hQP hxQ
end TauCeti.FinitePolyhedralComplex
