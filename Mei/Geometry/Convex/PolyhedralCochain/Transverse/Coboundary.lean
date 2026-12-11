/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Geometry.Convex.PolyhedralCochain.Transverse.Coboundary
public import Mei.Geometry.Convex.PolyhedralCochain.Coboundary
public import TauCeti.Geometry.Convex.PolyhedralCochain.Transverse.Basic
public import Mei.Geometry.Convex.PolyhedralCochain.Basic

/-!
# Transverse signed boundaries

The signed boundary of a transverse cell, and the signed boundary of a finite
presentation by transverse cells, are transverse cochains. This follows because
each boundary facet has direction contained in that of its parent cell.
-/

public section

open TauCeti (OrientedCell PolyhedralCochain)

noncomputable section

namespace TauCeti.OrientedCell

open Mei

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : TauCeti.Toric.IsIntegralLattice i} {k : ℕ}
  {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]

end TauCeti.OrientedCell

namespace TauCeti.PolyhedralCochain

open Mei

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : TauCeti.Toric.IsIntegralLattice i}
  {R E : Type*} [Ring R] [AddCommGroup E] [Module R E] {k : ℕ}

/-- The signed facet sum of a finite transverse presentation is transverse.
The transversality condition is imposed only on cells with nonzero coefficient. -/
theorem coboundary_ofFinsupp_mem_transverseSubmodule (v : V)
    (f : OrientedCell h k →₀ E)
    (hf : ∀ σ ∈ f.support, v ∉ (affineSpan ℝ σ.carrier).direction) :
    coboundary (ofFinsupp (R := R) f) ∈ transverseSubmodule v := by
  classical
  rw [← Finsupp.sum_single f]
  simp only [Finsupp.sum, map_sum, ofFinsupp_single, coboundary_mk]
  exact Submodule.sum_mem _ fun σ hσ =>
    σ.cellCoboundary_mem_transverseSubmodule (hf σ hσ) (f σ)

end TauCeti.PolyhedralCochain
