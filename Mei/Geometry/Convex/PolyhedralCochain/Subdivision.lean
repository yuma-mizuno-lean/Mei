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

Sweeping every piece of an oriented subdivision along a common transverse
lattice vector gives an oriented subdivision of the swept cell. The pieces
retain disjoint relative interiors and inherit the contracted orientation.
Consequently the swept generators satisfy the subdivision relation in
polyhedral cochains. This is the relation needed to descend the transverse
sweep from generators to cochains.

The construction uses `OrientedCell.sweep` for the oriented generators and
`Set.sweep_coordinates_unique` for their supports. Relative interior
disjointness uses the base-point recovery in
`Set.disjoint_intrinsicInterior_sweep`. No boundedness or absence of
lineality is assumed.
-/

public section

open TauCeti (OrientedCell)

noncomputable section

open Module Set

namespace TauCeti.OrientedCell.IsOrientedSubdivision

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : TauCeti.Toric.IsIntegralLattice i} {k : ℕ}
  {σ : OrientedCell h (k + 1)} {Q : Finset (OrientedCell h (k + 1))}

/-- The swept pieces of an oriented subdivision, with the contracted orientations. -/
def sweepPieces (hQ : IsOrientedSubdivision σ Q) (n : N)
    (hn : i n ∉ (affineSpan ℝ σ.carrier).direction) : Finset (OrientedCell h k) := by
  classical
  exact Q.attach.image fun τ => τ.val.sweep n (by rwa [hQ.direction_eq τ.property])

/-- Membership in the swept subdivision is witnessed by an original piece. -/
@[simp]
theorem mem_sweepPieces (hQ : IsOrientedSubdivision σ Q) (n : N)
    (hn : i n ∉ (affineSpan ℝ σ.carrier).direction) (τ : OrientedCell h k) :
    τ ∈ hQ.sweepPieces n hn ↔
      ∃ q : Q, q.val.sweep n (by rwa [hQ.direction_eq q.property]) = τ := by
  classical
  simp [sweepPieces]

/-- Distinct original pieces remain distinct after sweeping. -/
theorem sweep_injective (hQ : IsOrientedSubdivision σ Q) (n : N)
    (hn : i n ∉ (affineSpan ℝ σ.carrier).direction) :
    Function.Injective (fun τ : Q =>
      τ.val.sweep n (by rwa [hQ.direction_eq τ.property])) := by
  intro τ υ he
  have hcarrier : τ.val.carrier = υ.val.carrier :=
    (Set.sweep_eq_sweep_iff_of_subset (by simpa [direction_affineSpan] using hn)
      (hQ.carrier_subset τ.property) (hQ.carrier_subset υ.property)).mp
        (by simpa using congrArg OrientedCell.carrier he)
  apply Subtype.ext
  exact OrientedCell.ext hcarrier
    ((hQ.orientation_eq τ.val τ.property).trans (hQ.orientation_eq υ.val υ.property).symm)

/-- The oriented swept subdivision indexed by the image of the original pieces. -/
theorem sweep_sweepPieces (hQ : IsOrientedSubdivision σ Q) (n : N)
    (hn : i n ∉ (affineSpan ℝ σ.carrier).direction) :
    IsOrientedSubdivision (σ.sweep n hn) (hQ.sweepPieces n hn) := by
  classical
  convert hQ.sweep n hn using 1
  ext τ
  simp only [mem_sweepPieces, Finset.mem_map, Finset.mem_attach, true_and, sweepEmbedding_apply]

end TauCeti.OrientedCell.IsOrientedSubdivision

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
  rw [mk_eq_sum_of_isOrientedSubdivision (hQ.sweep_sweepPieces n hn)]
  simp only [OrientedCell.IsOrientedSubdivision.sweepPieces]
  rw [Finset.sum_image (fun a _ b _ he => hQ.sweep_injective n hn he)]
  simp

end TauCeti.PolyhedralCochain
