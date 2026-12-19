/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mei.Geometry.Convex.PolyhedralCochain.Incidence
public import TauCeti.Geometry.Convex.PolyhedralCochain.Stokes.Basic
public import Mei.Geometry.Convex.PolyhedralCochain.Basic

/-!
# Signed boundary pairings at an isolated joint

An isolating triangular meridian of a finite polyhedral complex is a transverse
test for every oriented joint cell, hence for every signed boundary facet of
every wall cell. Its pairing with the signed boundary of a wall presentation
is exactly the sum of the incidences supported on the isolated joint. Each
incidence retains its own conormal sign and its parent's coefficient.

This identifies the boundary side of the comparison between joint holonomy
and central crossing defects. It uses actual geometric meridians, without
requiring a Stokes identity or a coboundary on cochain classes.

The geometric inputs are
`FinitePolyhedralComplex.exists_positive_isolating_joint_triangle` and
`OrientedCell.isWeaklyTransverse_of_isCompl`; the finite sum uses
`PolyhedralCochain.coboundaryPresentation` and
`OrientedCell.intersectionPairing`. No choice of a common orientation on all
joint cells is required.
-/

public section

open TauCeti (OrientedCell PolyhedralCochain)

noncomputable section

open Set Module

namespace TauCeti

open Mei

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : TauCeti.Toric.IsIntegralLattice i}

namespace OrientedCell

variable {k : ℕ}

/-- A simplex complementary to an isolated cell is transverse to every cell
of the same codimension in the complex, regardless of its orientation. -/
theorem isTransverse_of_isolating_simplex (σ : OrientedCell h k)
    (C : FinitePolyhedralComplex h) (hσ : σ.carrier ∈ C.cellsOfCodimension k)
    {J : Set V} (s : Affine.Simplex ℝ V k)
    (hc : IsCompl (affineSpan ℝ J).direction (vectorSpan ℝ (range s.points)))
    (hf : Disjoint (convexHull ℝ (range s.points)) (intrinsicFrontier ℝ J))
    (ho : ∀ Q ∈ C.cellsOfCodimension k, Q ≠ J →
      Disjoint (convexHull ℝ (range s.points)) Q) :
    σ.IsWeaklyTransverse s.points := by
  by_cases he : σ.carrier = J
  · exact σ.isWeaklyTransverse_of_isCompl (he ▸ hc) (he ▸ hf)
  · exact σ.isWeaklyTransverse_of_disjoint (ho σ.carrier hσ he)

end OrientedCell

namespace PolyhedralCochain

variable {k : ℕ} {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]

/-- The signed boundary presentation of cells on a complex is transverse to
an isolating simplex of codimension one higher. Cancellation of repeated
oriented facets in the presentation causes no additional condition. -/
theorem isTransverse_coboundaryPresentation (C : FinitePolyhedralComplex h)
    (f : OrientedCell h k →₀ E) (hfold : ∀ σ ∈ f.support, σ.carrier ∈ C.cells)
    {J : Set V} (s : Affine.Simplex ℝ V (k + 1))
    (hc : IsCompl (affineSpan ℝ J).direction (vectorSpan ℝ (range s.points)))
    (hf : Disjoint (convexHull ℝ (range s.points)) (intrinsicFrontier ℝ J))
    (ho : ∀ Q ∈ C.cellsOfCodimension (k + 1), Q ≠ J →
      Disjoint (convexHull ℝ (range s.points)) Q) :
    ∀ τ ∈ (coboundaryPresentation (R := R) f).support, τ.IsWeaklyTransverse s.points := by
  intro τ hτ
  exact τ.isTransverse_of_isolating_simplex C
    (mem_cellsOfCodimension_of_mem_support_coboundaryPresentation (R := R) C f hfold hτ)
    s hc hf ho

end PolyhedralCochain

end TauCeti
