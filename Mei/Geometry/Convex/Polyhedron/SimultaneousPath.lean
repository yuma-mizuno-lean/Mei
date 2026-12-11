/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Geometry.ScatteringDiagram.Path.Perturbation
public import Mei.Geometry.Convex.Polyhedron.AdmissiblePath

/-!
# Simultaneously admissible polygonal paths

Admissibility of a segment through a finite closed wall family is open in its
endpoints. For fixed allowed endpoints, the intermediate vertices giving two
admissible segments form an open dense set when the walls are codimension-one
polyhedra. Baire's theorem then gives a dense Gδ set of vertices working for
countably many finite families simultaneously, even when their unions are not
locally finite. All endpoints remain fixed, and the same two-edge geometric
path works at every level.
For countably many allowed vertices, one apex can simultaneously be joined to
all of them by admissible segments.

This develops the endpoint topology of `WallComplement.AdmissibleSegment`,
using the finite-family construction
`TauCeti.exists_mem_open_two_transverse_lineMaps` and Mathlib's
`dense_iInter_of_isOpen`. No preservation of prescribed crossing words is asserted.
-/

public section

open TauCeti (WallComplement AdmissiblePLPath)
open TauCeti.WallComplement

open Set

namespace Mei.Convex

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Admissibility of the two segments through a free vertex is open in that
vertex for finite closed wall families. -/
theorem isOpen_setOf_admissiblePairs [FiniteDimensional ℝ V] [Finite ι]
    (W : ι → Set V) (hclosed : ∀ i, IsClosed (W i)) (x y : V) :
    IsOpen {z | (x, z) ∈ admissiblePairs W ∧ (z, y) ∈ admissiblePairs W} :=
  ((isOpen_admissiblePairs hclosed).preimage
    (continuous_const.prodMk continuous_id)).inter
  ((isOpen_admissiblePairs hclosed).preimage
    (continuous_id.prodMk continuous_const))

/-- Two segments through an intermediate vertex are simultaneously admissible
for a finite polyhedral wall family on a dense set of vertices. -/
theorem dense_setOf_admissiblePairs [Finite ι]
    (W : ι → Set V) (hpoly : ∀ i, TauCeti.IsConvexPolyhedron (W i))
    (hdim : ∀ i, Module.finrank ℝ (affineSpan ℝ (W i)).direction + 1 = Module.finrank ℝ V)
    {x y : V} (hx : ∀ i, x ∉ W i) (hy : ∀ i, y ∉ W i) :
    Dense {z | (x, z) ∈ admissiblePairs W ∧ (z, y) ∈ admissiblePairs W} := by
  refine (TauCeti.dense_common_admissibleSegments (fun _ : Unit => W)
    (fun _ => hpoly) (fun _ => hdim) (fun _ => hx) (fun _ => hy)).mono ?_
  rintro z ⟨hz, h⟩
  exact ⟨mem_admissiblePairs.mpr ⟨hx, hz (), (h ()).1⟩,
    mem_admissiblePairs.mpr ⟨hz (), hy, (h ()).2⟩⟩

/-- Countably many allowed vertices can be reached from one common apex. -/
theorem _root_.TauCeti.WallComplement.exists_mem_open_admissible_spokes_to
    [Finite ι] {κ : Type*} [Countable κ]
    (W : ι → Set V) (hpoly : ∀ i, TauCeti.IsConvexPolyhedron (W i))
    (hdim : ∀ i, Module.finrank ℝ (affineSpan ℝ (W i)).direction + 1 = Module.finrank ℝ V)
    (a : κ → WallComplement W) {U : Set V} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ z : WallComplement W, z.val ∈ U ∧ ∀ j, Nonempty (z ⟶ a j) := by
  obtain ⟨z, hz, h⟩ := WallComplement.exists_mem_open_admissible_spokes hpoly hdim a hU hne
  exact ⟨z, hz, fun j => ⟨⟨(h j).symm⟩⟩⟩

section Simultaneous

variable [FiniteDimensional ℝ V] {J : Type*} {I : J → Type*}
  [∀ j, Finite (I j)] (W : ∀ j, I j → Set V)

/-- For any countable collection of finite closed wall families, the common
admissible intermediate-vertex locus is a Gδ set. -/
theorem isGδ_setOf_forall_admissiblePairs [Countable J]
    (hclosed : ∀ j i, IsClosed (W j i)) (x y : V) :
    IsGδ {z | ∀ j, (x, z) ∈ admissiblePairs (W j) ∧ (z, y) ∈ admissiblePairs (W j)} := by
  simpa only [ofPred_forall] using IsGδ.iInter_of_isOpen
    (fun j => isOpen_setOf_admissiblePairs (W j) (hclosed j) x y)

/-- With endpoints off every wall, countably many finite codimension-one
polyhedral families admit a dense common set of admissible intermediate vertices. -/
theorem dense_setOf_forall_admissiblePairs [Countable J]
    (hpoly : ∀ j i, TauCeti.IsConvexPolyhedron (W j i))
    (hdim : ∀ j i, Module.finrank ℝ (affineSpan ℝ (W j i)).direction + 1 =
      Module.finrank ℝ V)
    {x y : V} (hx : ∀ j i, x ∉ W j i) (hy : ∀ j i, y ∉ W j i) :
    Dense {z | ∀ j, (x, z) ∈ admissiblePairs (W j) ∧ (z, y) ∈ admissiblePairs (W j)} := by
  simpa only [ofPred_forall] using dense_iInter_of_isOpen
    (fun j => isOpen_setOf_admissiblePairs (W j) (fun i => (hpoly j i).isClosed) x y)
    (fun j => dense_setOf_admissiblePairs (W j) (hpoly j) (hdim j) (hx j) (hy j))

/-- There is one geometric two-edge polygonal path admissible for every family,
with its free vertex in any prescribed nonempty open set. Its quiver realizations
at the different levels are exactly the same continuous path. -/
theorem exists_mem_open_simultaneous_paths [Countable J]
    (hpoly : ∀ j i, TauCeti.IsConvexPolyhedron (W j i))
    (hdim : ∀ j i, Module.finrank ℝ (affineSpan ℝ (W j i)).direction + 1 =
      Module.finrank ℝ V)
    {x y : V} (hx : ∀ j i, x ∉ W j i) (hy : ∀ j i, y ∉ W j i)
    {U : Set V} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ z ∈ U, ∀ j,
      ∃ p : AdmissiblePLPath (⟨x, hx j⟩ : WallComplement (W j)) ⟨y, hy j⟩,
        p.length = 2 ∧ p.toContinuousPath =
          ((Path.refl x).trans (Path.segment x z)).trans (Path.segment z y) := by
  obtain ⟨z, hzU, hz⟩ :=
    (dense_setOf_forall_admissiblePairs W hpoly hdim hx hy).inter_open_nonempty U hU hne
  refine ⟨z, hzU, ?_⟩
  intro j
  obtain ⟨_, hzj, hxz⟩ := mem_admissiblePairs.mp (hz j).1
  obtain ⟨_, _, hzy⟩ := mem_admissiblePairs.mp (hz j).2
  exact ⟨((Quiver.Path.nil : AdmissiblePLPath (⟨x, hx j⟩ : WallComplement (W j))
    ⟨x, hx j⟩).cons (PLift.up hxz)).cons (PLift.up hzy), rfl, by simp⟩

end Simultaneous

end Mei.Convex
