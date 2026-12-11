/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Geometry.Convex.PolyhedralCochain.Sweep.Cochain
public import TauCeti.Geometry.Convex.PolyhedralCochain.Sweep.Basic
public import Mei.Geometry.Convex.PolyhedralCochain.Basic
public import TauCeti.Analysis.Convex.Sweep.Topology

/-!
# Sweeping oriented subdivisions

Tau Ceti sweeps an oriented subdivision by embedding its original pieces
in the swept cell. The cochain identity below writes the resulting sum over
the original pieces, retaining each coefficient.
-/

public section

open TauCeti (OrientedCell)

noncomputable section

open Module Set

namespace TauCeti.PolyhedralCochain

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : TauCeti.Toric.IsIntegralLattice i} {k : ℕ}
  {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]

/-- Swept generators respect the original subdivision relation, indexed by the
original pieces so that every coefficient occurs exactly once. -/
theorem mk_sweep_eq_sum_of_isOrientedSubdivision
    {σ : OrientedCell h (k + 1)} {Q : Finset (OrientedCell h (k + 1))}
    (hQ : OrientedCell.IsOrientedSubdivision σ Q) (n : N)
    (hn : i n ∉ (affineSpan ℝ σ.carrier).direction) (c : E) :
    mk (R := R) (σ.sweep n hn) c =
      ∑ τ : Q, mk (τ.val.sweep n (by rwa [hQ.direction_eq τ.property])) c := by
  classical
  rw [mk_eq_sum_of_isOrientedSubdivision (hQ.sweep n hn) c, Finset.sum_map,
    Finset.univ_eq_attach Q]
  simp only [OrientedCell.IsOrientedSubdivision.sweepEmbedding_apply]

end TauCeti.PolyhedralCochain
