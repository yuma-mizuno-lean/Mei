/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Geometry.Convex.PolyhedralCochain.Sweep.Cochain
public import Mei.Geometry.Convex.PolyhedralCochain.Subdivision
public import TauCeti.Geometry.Convex.PolyhedralCochain.Transverse.Basic
public import Mei.Geometry.Convex.PolyhedralCochain.Basic

/-!
# Sweeping transverse polyhedral cochains

Negative-ray sweeping defines a linear map from cochains transverse to a lattice
vector to cochains of one lower codimension. It is independent of the finite
presentation: orientation reversal negates the sweep, and the swept pieces of
an oriented subdivision subdivide the swept cell. Coefficient maps commute with
this operation.

The construction descends `OrientedCell.sweep` using `PolyhedralCochain.lift` and
`mk_sweep_eq_sum_of_isOrientedSubdivision`. Its domain is the existing
`transverseSubmodule`, so transversality concerns the cochain rather than a
chosen representative. This is the sweep used to turn transverse obstruction
cochains into wall corrections; the coboundary homotopy identity is not proved here.
-/

public section

open TauCeti (OrientedCell PolyhedralCochain)

noncomputable section

namespace TauCeti.PolyhedralCochain

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : TauCeti.Toric.IsIntegralLattice i}
  {R E : Type*} [Ring R] [AddCommGroup E] [Module R E] {k : ℕ}

/-- The sweep is the unique linear map with the prescribed values on
transverse generators. -/
theorem sweep_unique (n : N)
    (f : transverseSubmodule (R := R) (h := h) (E := E) (k := k + 1) (i n) →ₗ[R]
      PolyhedralCochain R h E k)
    (hf : ∀ (σ : OrientedCell h (k + 1))
      (hn : i n ∉ (affineSpan ℝ σ.carrier).direction) (c : E),
      f ⟨mk σ c, mk_mem_transverseSubmodule (i n) σ hn c⟩ = mk (σ.sweep n hn) c) :
    f = sweep n := by
  apply transverse_hom_ext (i n)
  intro σ hn c
  rw [hf σ hn c, sweep_mk]

section Coefficients

variable {E' : Type*} [AddCommGroup E'] [Module R E']

end Coefficients

end TauCeti.PolyhedralCochain
