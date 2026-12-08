/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Geometry.Convex.PolyhedralCochain.Pairing.ParameterSubdivision
public import Mei.Geometry.Convex.PolyhedralCochain.Basic
public import TauCeti.Geometry.ScatteringDiagram.Path.Subdivision
public import Mei.Geometry.Convex.Polyhedron.AdmissiblePath
public import Mathlib.Combinatorics.Quiver.Path.Weight

/-!
# Subdivision of one-dimensional intersection tests

Splitting a segment at a point outside a wall preserves its intersection
index and hence its coefficient-valued pairing. The new parameter face must miss the
wall: otherwise the two closed subsegments would count the same intersection twice.
The conclusion allows stationary segments missing the wall, real offsets, unbounded
cells and lineality.

Finite subdivisions of admissible polygonal paths therefore preserve the sum of
their segment pairings. This permits an intersection test along a meridian edge to
be evaluated on smaller crossing neighborhoods without changing its value.
Path subdivision uses the existing `Quiver.Path.IsSubdivision` relation.
-/

public section

open TauCeti (OrientedCell)

open TauCeti (WallComplement AdmissiblePLPath)

noncomputable section

open Set

namespace Quiver.Path

open TauCeti.WallComplement

variable {N V ι : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : TauCeti.Toric.IsIntegralLattice i}
  {σ : ι → OrientedCell h 1} {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
  {x y : WallComplement (fun j => (σ j).carrier)}

/-- Finite subdivision by allowed vertices preserves the sum of segment
intersection pairings. The wall family may have repeated cells and simultaneous
coplanar crossings; no choice of coorientations or labels is needed. -/
theorem IsSubdivision.addWeightOfEPs_intersectionPairing_eq
    {p q : AdmissiblePLPath x y} (hpq : p.IsSubdivision q)
    (f : OrientedCell h 1 →₀ E) (hf : ∀ τ ∈ f.support, ∃ j, τ = σ j) :
    q.addWeightOfEPs (fun a b => OrientedCell.intersectionPairing (R := R) ![a.val, b.val] f) =
      p.addWeightOfEPs
        (fun a b => OrientedCell.intersectionPairing (R := R) ![a.val, b.val] f) := by
  induction hpq with
  | refl p => rfl
  | @split a b c e e₁ e₂ t ht hz =>
    simp only [addWeightOfEPs_comp, Quiver.Hom.toPath, addWeightOfEPs_cons,
      addWeightOfEPs_nil, zero_add]
    symm
    refine OrientedCell.intersectionPairing_subdivide f
      (hz ▸ lineMap_mem_segment ℝ _ _ (mem_Icc_of_Ioo ht)) ?_
    intro τ hτ
    obtain ⟨j, rfl⟩ := hf τ hτ
    exact c.notMem j
  | comp hp hq ihp ihq => simp only [addWeightOfEPs_comp, ihp, ihq]
  | trans hpq hqr ihpq ihqr => exact ihqr.trans ihpq

end Quiver.Path
