/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Geometry.Convex.PolyhedralCochain.Sweep.Homotopy
public import TauCeti.Geometry.Convex.PolyhedralCochain.Transverse.Coboundary
public import Mei.Geometry.Convex.PolyhedralCochain.Sweep.Filling

/-!
# The sweep homotopy on polyhedral cochains

For every transverse cochain `C`, negative-ray sweeping satisfies
`d (Sₙ C) + Sₙ (d C) = -C`. Both the coboundary and sweep are operations on the
quotient by orientation and subdivision relations. In particular a transverse
cochain is closed exactly when the negative of its sweep is a primitive. A closed
cochain has a finite filling presentation consisting entirely of outgoing cells.

-/

public section

open TauCeti (OrientedCell PolyhedralCochain)

noncomputable section

namespace TauCeti.PolyhedralCochain

open Mei

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : TauCeti.Toric.IsIntegralLattice i}
  {R E : Type*} [Ring R] [AddCommGroup E] [Module R E] {k : ℕ}

/-- A closed transverse cochain has a finite outgoing presentation of its canonical
sweep. Its coboundary cancels the source, without choosing a source presentation
in the statement or requiring formal cancellation of signed facets. -/
theorem exists_outgoing_sweep_presentation (n : N)
    (C : transverseSubmodule (R := R) (h := h) (E := E) (k := k + 1) (i n))
    (hC : coboundary (C : PolyhedralCochain R h E (k + 1)) = 0) :
    ∃ g : OrientedCell h k →₀ E,
      ofFinsupp (R := R) g = sweep n C ∧
      coboundary (ofFinsupp (R := R) g) = -(C : PolyhedralCochain R h E (k + 1)) ∧
      ∀ τ ∈ g.support, i n ∉ Set.recessionCone ℝ τ.carrier := by
  obtain ⟨g, hg, hout⟩ := exists_outgoing_presentation_sweep n C
  exact ⟨g, hg, by rw [hg, (coboundary_sweep_eq_neg_iff n C).mpr hC], hout⟩

end TauCeti.PolyhedralCochain
