/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Geometry.Convex.PolyhedralCochain.Pairing.Separation
public import Mei.Geometry.Convex.PolyhedralCochain.Separation

/-!
# Signed coefficients on a finite polyhedral complex

A finite presentation supported on cells of a fixed complex may use both
orientations of each cell. Choosing one orientation per cell combines these
contributions by subtracting the coefficient of the reversed orientation.
These signed coefficients determine the cochain, and vanish exactly when it
represents zero.

The grouping is supplied by `PolyhedralCochain.ofFinsupp_eq_sum_sub_reverse`.
-/

public section

open TauCeti (FinitePolyhedralComplex)

open TauCeti (OrientedCell)

noncomputable section

open Set Module

namespace TauCeti.PolyhedralCochain

open Mei

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : TauCeti.Toric.IsIntegralLattice i} {k : ℕ}
  (C : FinitePolyhedralComplex h)
  (σ : C.cellsOfCodimension k → OrientedCell h k)
  (hσ : ∀ Q, (σ Q).carrier = (Q : Set V))

variable {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
  (f : OrientedCell h k →₀ E)
  (hf : ∀ τ ∈ f.support, τ.carrier ∈ C.cells)

include hσ hf

/-- A presentation on a fixed complex represents zero exactly when its two
oriented coefficients agree on every cell. -/
theorem ofFinsupp_eq_zero_iff_eq_reverse :
    ofFinsupp (R := R) f = 0 ↔ ∀ Q, f (σ Q) = f (σ Q).reverse := by
  let := Fintype.ofFinite (C.cellsOfCodimension k)
  have he : (C.cellsOfCodimension k).attach = (Finset.univ : Finset (C.cellsOfCodimension k)) := by
    ext q
    simp
  rw [ofFinsupp_eq_sum_sub_reverse C σ hσ f hf, he]
  exact (sum_mk_eq_zero_iff (R := R) C σ hσ
    (fun Q => f (σ Q) - f (σ Q).reverse)).trans (forall_congr' fun _ => sub_eq_zero)

end TauCeti.PolyhedralCochain
