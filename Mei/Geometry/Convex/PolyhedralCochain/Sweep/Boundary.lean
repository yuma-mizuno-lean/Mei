/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Geometry.Convex.PolyhedralCochain.Sweep.Boundary
public import TauCeti.Geometry.Convex.PolyhedralCochain.Transverse.Coboundary
public import Mei.Geometry.Convex.PolyhedralCochain.Coboundary
public import Mei.Geometry.Convex.PolyhedralCochain.Sweep.Map

/-!
# Sweep homotopy for indexed transverse presentations

Sum Tau Ceti's signed boundary identity over an indexed family, allowing
repeated cells with different coefficients.
-/

public section

open TauCeti (OrientedCell PolyhedralCochain)

noncomputable section

namespace TauCeti.PolyhedralCochain

open Mei

variable {N V ι : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : TauCeti.Toric.IsIntegralLattice i}
  {R E : Type*} [Ring R] [AddCommGroup E] [Module R E] {k : ℕ}

/-- The sweep homotopy formula for a finite indexed transverse presentation.
The swept boundary is computed in the transverse submodule; repeated cells keep
their indices and contribute with their original coefficients. -/
theorem coboundary_ofFinsupp_sum_sweep_add_sweep_sum_cellCoboundary [Fintype ι]
    (n : N) (σ : ι → OrientedCell h (k + 1))
    (hn : ∀ j, i n ∉ (affineSpan ℝ (σ j).carrier).direction) (c : ι → E) :
    coboundary (ofFinsupp (R := R) (∑ j, Finsupp.single ((σ j).sweep n (hn j)) (c j))) +
      sweep n (∑ j, (⟨(σ j).cellCoboundary (R := R) (c j),
        (σ j).cellCoboundary_mem_transverseSubmodule (hn j) (c j)⟩ :
        transverseSubmodule (i n))) = -∑ j, mk (σ j) (c j) := by
  classical
  simp only [map_sum, ofFinsupp_single, coboundary_mk]
  rw [← Finset.sum_add_distrib]
  simp only [OrientedCell.cellCoboundary_sweep, sub_add_cancel,
    Finset.sum_neg_distrib]

/-- Sweeping a closed finite indexed transverse presentation gives a signed
boundary equal to the negative source cochain. -/
theorem coboundary_ofFinsupp_sum_sweep_of_coboundary_eq_zero [Fintype ι]
    (n : N) (σ : ι → OrientedCell h (k + 1))
    (hn : ∀ j, i n ∉ (affineSpan ℝ (σ j).carrier).direction) (c : ι → E)
    (hclosed : coboundary (ofFinsupp (R := R) (∑ j, Finsupp.single (σ j) (c j))) = 0) :
    coboundary (ofFinsupp (R := R) (∑ j, Finsupp.single ((σ j).sweep n (hn j)) (c j))) =
      -∑ j, mk (σ j) (c j) := by
  classical
  let ζ : transverseSubmodule (R := R) (h := h) (E := E) (k := k + 2) (i n) :=
    ∑ j, ⟨(σ j).cellCoboundary (c j),
      (σ j).cellCoboundary_mem_transverseSubmodule (hn j) (c j)⟩
  have hboundary : ζ = 0 := by
    apply Subtype.ext
    simpa only [ζ, Submodule.coe_sum, ZeroMemClass.coe_zero, map_sum,
      ofFinsupp_single, coboundary_mk] using hclosed
  have hsum :
      coboundary (ofFinsupp (R := R) (∑ j, Finsupp.single ((σ j).sweep n (hn j)) (c j))) +
        sweep n ζ = -∑ j, mk (σ j) (c j) :=
    coboundary_ofFinsupp_sum_sweep_add_sweep_sum_cellCoboundary n σ hn c
  rw [hboundary, map_zero, add_zero] at hsum
  exact hsum

end TauCeti.PolyhedralCochain
