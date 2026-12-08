/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mei.Geometry.Convex.PolyhedralComplex.Strata
public import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Word
public import Mei.Geometry.Convex.Polyhedron.AdmissiblePath
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mei.Combinatorics.Quiver.Path

/-!
# Signed crossing words of polyhedral paths

An admissible segment through the walls of a finite polyhedral complex has a
strictly time-ordered list of crossings. Regular-wall uniqueness ensures that
simultaneous crossings cannot occur, even for coplanar cells, so each signed
crossing event is a singleton. Reading the signed wall generators gives a
free-group word; the first crossing is the rightmost factor, so labels acting on
the left compose in traversal order.

Polygonal crossing words respect concatenation and reversal. Coorientations are
linear functionals with kernel the wall direction. Positive rescaling preserves
the word. These words allow arbitrary group-valued wall labels to be evaluated
without imposing relations between distinct walls.

The construction uses Mathlib's `Finset.sort`, `List.prod`, `FreeGroup.of` and
`Quiver.Path`, together with the regular-wall uniqueness theorem for complexes.

The sequence crossing-word formula is adapted from Codex,
[Mei PR #325](https://github.com/yuma-mizuno-lean/Mei/pull/325).
-/

public section

open TauCeti (FinitePolyhedralComplex)

open TauCeti (WallComplement AdmissiblePLPath)

noncomputable section

open Set
open Mei.Convex

namespace TauCeti.FinitePolyhedralComplex

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : TauCeti.Toric.IsIntegralLattice i}
  (C : FinitePolyhedralComplex h)

variable {x y : WallComplement (fun P : C.walls => (P : Set V))}

/-- Crossing time determines the wall of an admissible segment through a complex. -/
theorem crossing_time_injective (e : x ⟶ y) :
    Function.Injective (fun a : WallComplement.crossings x y => a.val.2) := by
  intro a b hab
  have ha := (WallComplement.mem_crossings x y a.val.1 a.val.2).mp a.property
  have hb := (WallComplement.mem_crossings x y b.val.1 b.val.2).mp b.property
  apply Subtype.ext
  apply Prod.ext
  · exact C.eq_of_mem_wall_of_notMem_singularSupport ha.2
      (by simpa only [hab] using hb.2) (e.down.regular _ ha.1)
  · exact hab

/-- A normal whose kernel is the wall direction is nonzero on a crossing velocity. -/
theorem normal_velocity_ne_zero (ν : V →ₗ[ℝ] ℝ) (e : x ⟶ y)
    {a : C.walls × ℝ} (ha : a ∈ C.orderedCrossings e)
    (hν : LinearMap.ker ν = (affineSpan ℝ (a.1 : Set V)).direction) :
    ν (y.val - x.val) ≠ 0 := by
  have ha' := (WallComplement.mem_crossings x y a.1 a.2).mp
    ((C.mem_orderedCrossings e a).mp ha)
  intro hz
  apply e.down.transverse a.1 ⟨a.2, ha'.1, ha'.2⟩
  rw [← hν]
  exact hz

end TauCeti.FinitePolyhedralComplex
namespace Quiver.Path

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : TauCeti.Toric.IsIntegralLattice i}
  {C : TauCeti.FinitePolyhedralComplex h}

variable {x y z : WallComplement (fun P : C.walls => (P : Set V))}

/-- The word along a sequence of edges is the inverse of the increasing-order
product of the inverse edge words, so the first crossing is the rightmost factor. -/
@[simp]
theorem crossingWord_ofSeq
    (x : ℕ → WallComplement (fun P : C.walls => (P : Set V)))
    (e : ∀ j, x j ⟶ x (j + 1)) (n : ℕ) (ν : C.walls → V →ₗ[ℝ] ℝ) :
    (ofSeq x e n).crossingWord ν =
      (((List.range n).map fun j => (C.segmentCrossingWord ν (e j))⁻¹).prod)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih, List.prod_range_succ]

end Quiver.Path
